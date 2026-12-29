"""Give each task to fresh authors with no tools, score the answers and offer two repairs."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
import tempfile
import time

import bench
from battery import TASKS

GUIDES = ("Pool", "Portable", "Prices", "Quotas", "Resumption", "Postconditions", "Loan", "Scalar", "Modules")
MODELS = {"opus": "claude-opus-5-6", "sonnet": "claude-sonnet-5-6", "haiku": "claude-haiku-5-5"}
RUNS = {"composite": 3, "ladder": 1, "basic": 2}
EFFORT = "high"
LIMIT = 20 * 60
REPAIRS = 2
INTRO = """You are taking a written exercise about Lorenz, a small language whose checker computes
exact resource budgets. The guides below are complete copies of its documentation.
You have no tools. Answer in text only, and work by hand.
"""
FORM = """
Reply with only the final answer in exactly this form, each marker on its own line.

{sections}
=== confidence ===
(your probability that the whole answer is right, as a whole number from 0 to 100)
=== unclear ===
(one or two sentences: what in the guides or the task was hardest, missing or ambiguous,
or `nothing`)
=== end ===
"""


def system():
    names = {g + ".md" for g in GUIDES}

    def local(m):
        path = m[2].partition("#")[0]
        return m[0] if not path or path in names else m[1]

    parts = [INTRO]
    for g in GUIDES:
        text = (bench.ROOT / "docs" / f"{g}.md").read_text()
        text = re.sub(r"\[((?:`[^`]+`|[^\[\]`])+)\]\(([^)]+)\)", local, text)
        parts.append(f'<guide name="{g}.md">\n{text}\n</guide>')
    return "\n".join(parts)


def question(task):
    ask = task["ask"]
    if "MESSAGE" in ask:
        ask = ask.replace("MESSAGE", bench.message(task))
    parts = [f'<file name="{n}">\n{b}</file>' for n, b in bench.shown(task).items()]
    if task["kind"] == "write":
        sections = "\n".join(f"=== {n} ===\n(the whole file)" for n in task["outputs"])
    elif task["keys"] == ["ranges"]:
        sections = "=== answer ===\n(one `LOW HIGH DRAW` line per range)"
    else:
        sections = "=== answer ===\n" + "\n".join(f"{k}: ..." for k in task["keys"])
    return "\n\n".join([*parts, ask, FORM.format(sections=sections)])


def sections(reply):
    """Split the last complete answer into its marked sections."""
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


def score(task, parts):
    """Return (passed, details)."""
    if task["kind"] == "write":
        error = bench.mark_writing(task, parts)
        return error is None, {"error": error}
    answer = bench.parse(task, parts.get("answer", ""))
    if task["kind"] == "contract":
        clause = re.search(r"^\s*clause\s*[:=]\s*(.*?)\s*$", parts.get("answer", ""), re.M)
        answer["clause"] = clause[1] if clause else ""
        marks = bench.mark_contract(task, answer)
        return all(marks.values()), {"answer": answer, "marks": marks}
    with tempfile.TemporaryDirectory() as tmp:
        bench.lay(task, Path(tmp))
        right = bench.truth(task, Path(tmp))
    marks = bench.grade(task, answer, right)
    return all(marks.values()), {"answer": answer, "right": right, "marks": marks}


def session(job):
    task, model, number, guide, out = job
    folder = out / model / task["id"] / str(number)
    if (folder / "result.json").exists():
        return
    folder.mkdir(parents=True, exist_ok=True)
    prompt, attempts = question(task), []
    for attempt in range(1 + (REPAIRS if task["kind"] == "write" else 0)):
        for _ in range(3):
            reply, meta = ask(model, guide, prompt)
            if not meta.get("service_error"):
                break
            time.sleep(30)
        else:
            print(task["id"], model, number, "service error, left unscored", flush=True)
            return
        parts = sections(reply)
        passed, details = score(task, parts)
        sure = re.search(r"\d+", parts.get("confidence", ""))
        attempts.append({**meta, "passed": passed, "declined": not parts, **details, "confidence": int(sure[0]) if sure else None,
                         "unclear": parts.get("unclear", "").strip()})
        (folder / f"reply-{attempt + 1}.txt").write_text(reply)
        if passed or task["kind"] != "write":
            break
        files = "\n\n".join(f'<file name="{n}">\n{parts.get(n, "(missing)")}</file>' for n in task["outputs"])
        prompt = (question(task) + "\n\nA previous answer was\n\n" + files + "\n\nand the checker or a hidden test "
                  f"reported\n\n```text\n{details['error'][:3000]}\n```\n\nCorrect it and reply in the same form.")
    (folder / "result.json").write_text(json.dumps(
        {"task": task["id"], "skill": task["skill"], "model": MODELS[model], "run": number,
         "attempts": attempts}, indent=1) + "\n")
    print(task["id"], model, number, [a["passed"] for a in attempts], attempts[-1].get("seconds"), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument("--models", nargs="+", default=list(MODELS), choices=MODELS)
    parser.add_argument("--runs", type=int, help="override the planned number of runs")
    parser.add_argument("--only", nargs="+", help="task ids")
    parser.add_argument("--jobs", type=int, default=6)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    guide = args.out.resolve() / "guides.txt"
    guide.write_text(system())
    print(len(guide.read_text()), "characters of guides", flush=True)
    planned = {t["id"]: args.runs or RUNS.get(t["skill"].partition("-")[0], RUNS["basic"]) for t in TASKS}
    jobs = [(t, m, n, str(guide), args.out) for n in range(1, max(planned.values()) + 1) for t in TASKS
            for m in args.models if n <= planned[t["id"]] and (not args.only or t["id"] in args.only)]
    with ThreadPoolExecutor(args.jobs) as pool:
        list(pool.map(session, jobs))
