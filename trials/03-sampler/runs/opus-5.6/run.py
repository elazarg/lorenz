"""Give the public packet to fresh authors with no tools and save their first answers."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
import time

FILES = ("Brief.md", "Interface.txt", "Pool.md", "Quotas.md", "Resumption.md",
         "Postconditions.md", "Portable.md", "Prices.md")
MODEL = "claude-opus-5-6"
EFFORT = "high"
LIMIT = 30 * 60
SYSTEM = "You are taking a written exercise. Answer in text only."
INTRO = """Below is a packet of eight files. Brief.md states an exercise and the others
are the material it refers to. Do the exercise. You have no tools, and this
is your only answer.

Reply with your two files in exactly this form, each marker on its own line
and nothing after the last one.

=== client.lor ===
(contents of client.lor)
=== Prediction.md ===
(contents of Prediction.md)
=== end ===
"""
COMMAND = ("claude", "-p", "--model", MODEL, "--effort", EFFORT, "--safe-mode", "--tools", "",
           "--strict-mcp-config", "--setting-sources", "", "--disable-slash-commands",
           "--no-session-persistence", "--system-prompt", SYSTEM, "--output-format", "json")


def prompt(packet):
    parts = [INTRO]
    for name in FILES:
        parts.append(f"<file name=\"{name}\">\n{(packet / name).read_text()}\n</file>")
    return "\n".join(parts)


def unfence(text):
    """Remove a code fence only when it encloses the whole section."""
    text = text.strip("\n")
    m = re.fullmatch(r"```[^\n]*\n(.*?)\n?```\s*", text, re.S)
    return (m[1] if m and "\n```" not in m[1] else text) + "\n"


def split(reply):
    m = re.search(r"^=== client\.lor ===[ \t]*\n(.*?)^=== Prediction\.md ===[ \t]*\n(.*?)"
                  r"(?:^=== end ===|\Z)", reply, re.S | re.M)
    return {"client.lor": unfence(m[1]), "Prediction.md": unfence(m[2])} if m else {}


def author(text, out):
    out.mkdir(parents=True)
    start = time.time()
    meta = {"model": MODEL, "effort": EFFORT}
    with TemporaryDirectory(prefix="exercise-") as cwd:
        try:
            p = subprocess.run(COMMAND, input=text, cwd=cwd, text=True, capture_output=True,
                               timeout=LIMIT)
            result = json.loads(p.stdout)
        except subprocess.TimeoutExpired:
            result = {"result": "", "subtype": "timeout"}
        except json.JSONDecodeError:
            result = {"result": "", "subtype": "no answer from the service"}
    reply = result.get("result") or ""
    meta |= {"outcome": result.get("subtype"), "service_error": bool(result.get("is_error")),
             "turns": result.get("num_turns"), "seconds": round(time.time() - start)}
    for name, use in (result.get("modelUsage") or {}).items():
        meta.setdefault("tokens", {})[name] = {k: use.get(k) for k in
                                               ("outputTokens", "thinkingTokens")}
    (out / "reply.txt").write_text(reply)
    for name, body in split(reply).items():
        (out / name).write_text(body)
    (out / "run.json").write_text(json.dumps(meta, indent=2) + "\n")
    print(out.name, meta["outcome"], f"{meta['seconds']}s", sorted(split(reply)), flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("packet", type=Path)
    parser.add_argument("out", type=Path, help="directory for the submissions")
    parser.add_argument("--runs", type=int, nargs="+", required=True, help="run numbers")
    args = parser.parse_args()
    text = prompt(args.packet)
    with ThreadPoolExecutor(5) as pool:
        list(pool.map(lambda i: author(text, args.out / f"{i:02}"), args.runs))
