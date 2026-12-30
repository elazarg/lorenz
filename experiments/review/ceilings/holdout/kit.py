"""Prepare one author directory, or two identical independent kits per task."""
from pathlib import Path
import argparse
import shutil

HERE = Path(__file__).resolve().parent
TOOLS = HERE.parent.parent / "suppliers"
TASKS = ("frame", "warehouse")


def prepare(task, work):
    work.mkdir()
    (work / "first").mkdir()
    for name in ("c.mjs", "build.mjs"):
        shutil.copyfile(TOOLS / name, work / name)
    shutil.copyfile(HERE / f"{task}.c", work / "frame.c")
    brief = (HERE / f"{task}.md").read_text() + "\n" + (HERE / "AUTHOR.md").read_text()
    (work / "AUTHOR.md").write_text(brief)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("task", choices=(*TASKS, "all"))
    parser.add_argument("work", type=Path)
    args = parser.parse_args()
    if args.task == "all":
        args.work.mkdir()
        for task in TASKS:
            for seat in (1, 2):
                prepare(task, args.work / f"{task}-{seat}")
    else:
        prepare(args.task, args.work)
