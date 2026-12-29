"""Fresh authors build plugins, replace each other's libraries and design plugins of their own."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

import bench
from briefs import BRIEFS

GUIDES = ("Plugins", "Stream", "Scalar", "Modules", "Comptime")
EXAMPLES = ("receive.lor", "decode-frame.lorlib")
MODELS = {"opus": "claude-opus-5-6", "sonnet": "claude-sonnet-5-6", "haiku": "claude-haiku-5-5"}
EFFORT = "high"
LIMIT = 20 * 60
REPAIRS = 3
OWN = 3
INTRO = """You write small plugins in Lorenz, a language whose checker proves resource budgets.
The guides and one worked example below are complete copies. You have no tools. Answer in text only.
"""
FORM = """
Reply with only the finished answer in exactly this form, each marker on its own line.

{sections}
=== confidence ===
(your probability that every check passes, as a whole number from 0 to 100)
=== wish ===
(what you wanted to write but could not, because the language does not allow it or the guides do
not say how. Name the construct. Write `nothing` if there was none)
=== end ===
"""
BUILD = """Build this plugin.

<application>
{ask}
</application>

Write two files. `library.lorlib` exports one stream `app` that does the work. Its first parameter is
the destination, the second is the input array{words}. Give it a published
`budget`. `app.lor` imports `library.lorlib` and contains only the plugin declaration, in the form
`plugin app upto {limit} budget steps P width W` and `publish with quota(Calls);`. The client's budget
is a promise to its host, so choose one that other libraries could also meet, without being
wasteful. A return value of 0 rejects the input. Any other value publishes the output.

The files must pass `check`, `compile` and `certify`. The binary is then tested on several hundred
inputs you have not seen, with exactly the steps and cells it asks for.
"""
SWAP = """A plugin is in use, and its library must be replaced. You cannot see the old library, only its
public interface. The client cannot change.

<application>
{ask}
</application>

<file name="app.lor">
{client}</file>

<file name="interface of the old library.lorlib">
{interface}
</file>

Write a new `library.lorlib` from scratch. It must be accepted in place of the old one
(`check --against` and `relink`), and the client with the new library must pass `compile` and
`certify`. The binary is then tested on several hundred inputs you have not seen, with exactly the
steps and cells the unchanged client asks for.
"""
FREE = """Design a plugin of your own that does a small job somebody would really want done, and build it.
Do not repeat the framing example. Aim for the most useful job that the language can express.

Write `library.lorlib`, which exports one stream `app`, and `app.lor`, which imports it and contains
only the plugin declaration with a budget. Also write `examples.txt` with 6 to 20 lines of the form

    INPUT | WORD ARGUMENTS | RESULT

INPUT is a comma-separated list of words, or `-` if empty. WORD ARGUMENTS is the same for the word
parameters. RESULT is `reject`, or `publish` followed by a comma-separated list or `-`. Include a
rejection and the awkward cases. The files must pass `check`, `compile` and `certify`, and the binary
must reproduce every line of `examples.txt`.
"""
PURPOSE = """=== purpose ===
(two or three sentences for a reader who does not know Lorenz: who would use it and for what)
"""


def system():
    names = {g + ".md" for g in GUIDES}

    def local(m):
        path = m[2].partition("#")[0]
        return m[0] if not path or path in names else m[1]

    parts = [INTRO]
    for g in GUIDES:
        text = re.sub(r"\[((?:`[^`]+`|[^\[\]`])+)\]\(([^)]+)\)", local, (bench.ROOT / "docs" / f"{g}.md").read_text())
        parts.append(f'<guide name="{g}.md">\n{text}\n</guide>')
    for name in EXAMPLES:
        parts.append(f'<example name="{name}">\n{(bench.ROOT / "examples/plugins" / name).read_text()}</example>')
    return "\n".join(parts)


def sections(reply):
    marks = list(re.finditer(r"^=== (.+?) ===[ \t]*$", reply, re.M))
    found = {}
    for m, following in zip(marks, [*marks[1:], None]):
        body = reply[m.end():following.start() if following else len(reply)].strip("\n")
        fence = re.fullmatch(r"\s*```[^\n]*\n(.*?)\n?```\s*", body, re.S)
        found[m[1]] = (fence[1] if fence and "\n```" not in fence[1] else body) + "\n"
    return found


def ask(model, guide, prompt):
    command = ["claude", "-p", "--model", MODELS[model], "--effort", EFFORT, "--safe-mode", "--tools", "",
               "--strict-mcp-config", "--setting-sources", "", "--disable-slash-commands",
               "--no-session-persistence", "--system-prompt-file", guide, "--output-format", "json"]
    folder = Path(tempfile.gettempdir()) / "exercise"
    folder.mkdir(exist_ok=True)
    start = time.time()
    try:
        p = subprocess.run(command, input=prompt, cwd=folder, text=True, capture_output=True, timeout=LIMIT)
        out = json.loads(p.stdout)
    except subprocess.TimeoutExpired:
        return "", {"outcome": "timeout", "seconds": LIMIT}
    except json.JSONDecodeError:
        return "", {"outcome": "no answer", "service_error": True}
    use = (out.get("modelUsage") or {}).get(MODELS[model], {})
    return out.get("result") or "", {
        "outcome": out.get("subtype"), "service_error": bool(out.get("is_error")),
        "stop_reason": out.get("stop_reason"), "turns": out.get("num_turns"),
        "seconds": round(time.time() - start), "output_tokens": use.get("outputTokens"),
        "list_cost": round(out.get("total_cost_usd") or 0, 4)}


def csv(text):
    text = text.strip()
    if text == "-":
        return []
    words = [int(w) for w in text.split(",")]
    if any(not 0 <= w < 2**32 for w in words):
        raise ValueError("a word is out of range")
    return words


def mark_free(folder):
    error = bench.build(folder)
    if error:
        return error
    lines = [x for x in (folder / "examples.txt").read_text().splitlines() if x.strip()]
    if not 6 <= len(lines) <= 20:
        return "examples.txt needs 6 to 20 lines"
    runs, want = [], []
    for line in lines:
        try:
            xs, words, result = (part.strip() for part in line.split("|"))
            xs, words = csv(xs), csv(words)
            want.append([1, None] if result == "reject" else [4, csv(result.removeprefix("publish"))])
            runs.append([xs, [*bench.quote(folder, len(xs)), 1, 1, *words]])
        except ValueError as e:
            return f"examples.txt: cannot use the line `{line}`: {e}"
    if [1, None] not in want:
        return "examples.txt needs a rejection"
    for line, w, got in zip(lines, want, bench.execute(folder, runs)):
        if w != got:
            seen = {0: "denied", 1: "reject", 4: f"publish {got[1]}"}.get(got[0], str(got))
            return f"test failed: examples.txt line `{line}`\nobserved: {seen}"
    return None


def session(kind, task, model, number, guide, out, prompt, outputs, mark, given):
    """Run one author with feedback. Return the folder of files that passed, else None."""
    folder = out / kind / model / (task["name"] if task else "own") / str(number)
    done = folder / "result.json"
    if done.exists():
        return folder / "files" if json.loads(done.read_text())["passed"] else None
    folder.mkdir(parents=True, exist_ok=True)
    first, attempts, passed = prompt, [], False
    for attempt in range(1 + REPAIRS):
        for _ in range(3):
            reply, meta = ask(model, guide, prompt)
            if not meta.get("service_error"):
                break
            time.sleep(5 if meta.get("stop_reason") == "refusal" else 30)
        else:
            reason = "blocked by a safeguard" if meta.get("stop_reason") == "refusal" else "service error"
            (folder / "unscored.txt").write_text(f"{reason}\n{reply}\n")
            print(kind, model, folder.parent.name, number, reason, "left unscored", flush=True)
            return None
        (folder / f"reply-{attempt + 1}.txt").write_text(reply)
        parts = sections(reply)
        missing = [n for n in outputs if not parts.get(n, "").strip()]
        files = folder / "files"
        files.mkdir(exist_ok=True)
        for name, body in {**given, **{n: parts[n] for n in outputs if n not in missing}}.items():
            (files / name).write_text(body)
        try:
            error = f"missing section {missing[0]}" if missing else mark(files)
        except (ValueError, subprocess.TimeoutExpired) as e:
            error = str(e)[:1500]
        error = error and error.replace(str(files) + "/", "")
        passed = error is None
        sure = re.search(r"\d+", parts.get("confidence", ""))
        slack = None
        if passed:
            slack = bench.quote(files, 100)
        attempts.append({**meta, "passed": passed, "error": error, "declined": not parts, "quote_at_100": slack,
                         "confidence": int(sure[0]) if sure else None, "wish": parts.get("wish", "").strip()})
        if passed:
            break
        told = ("every test shown to authors passes, but a further hidden test fails. Reread the description"
                if error == "hidden" else error)
        previous = "\n\n".join(f'<file name="{n}">\n{parts.get(n, "(missing)")}</file>' for n in outputs)
        prompt = f"{first}\n\nA previous answer was\n\n{previous}\n\nand the result was\n\n```text\n{told[:3000]}\n```\n\nCorrect it and reply in the same form."
    done.write_text(json.dumps({"kind": kind, "brief": task["name"] if task else "own", "model": MODELS[model],
                                "run": number, "passed": passed, "attempts": attempts}, indent=1) + "\n")
    print(kind, model, task["name"] if task else "own", number, "tries", len(attempts), "PASS" if passed else "FAIL", flush=True)
    return folder / "files" if passed else None


def chain(job):
    task, model, number, guide, out = job
    form = lambda names, more="": FORM.format(sections="\n".join(f"=== {n} ===\n(the whole file)" for n in names) + more)
    if task is None:
        names = ["library.lorlib", "app.lor", "examples.txt"]
        session("own", None, model, number, guide, out, FREE + form(names, "\n" + PURPOSE.strip()), names, mark_free, {})
        return
    words = {0: "", 2: ", and the two word parameters follow"}[task["words"]]
    names = ["library.lorlib", "app.lor"]
    prompt = BUILD.format(ask=task["ask"], words=words, limit=task["limit"]) + form(names)
    built = session("build", task, model, number, guide, out, prompt, names,
                    lambda folder: bench.mark_build(task, folder), {})
    if built is None:
        return
    given = {"app.lor": (built / "app.lor").read_text(), "old.lorlib": (built / "library.lorlib").read_text()}
    prompt = SWAP.format(ask=task["ask"], client=given["app.lor"], interface=bench.interface(built)) + form(names[:1])
    session("swap", task, model, number, guide, out, prompt, names[:1],
            lambda folder: bench.mark_swap(task, folder), given)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--models", nargs="+", default=list(MODELS), choices=MODELS)
    parser.add_argument("--runs", type=int, default=2)
    parser.add_argument("--only", nargs="+", help="brief names, or `own`")
    parser.add_argument("--jobs", type=int, default=8)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    out = args.out.resolve()
    guide = out / "guides.txt"
    guide.write_text(system())
    print(len(guide.read_text()), "characters of guides", flush=True)
    jobs = [(t, m, n, str(guide), out) for n in range(1, args.runs + 1) for t in BRIEFS.values() for m in args.models]
    jobs += [(None, m, n, str(guide), out) for n in range(1, OWN + 1) for m in args.models]
    jobs = [j for j in jobs if not args.only or (j[0]["name"] if j[0] else "own") in args.only]
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(chain, jobs))
