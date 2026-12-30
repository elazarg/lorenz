"""Create a supplier's private working directory from a verified extraction."""
from pathlib import Path
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
METHODS = [
    "Rescan the input for each payment to identify first occurrences and compute each total.",
    "Accumulate totals by searching the rows already produced and updating a match in place.",
    "Remember positions already grouped using a bit set. Sum matches from the input and mark them.",
    "Keep the first one or two distinct payees in local state. Update their totals directly. "
    "Handle all further payees with scans or a table.",
]


def prepare(download, work, seat):
    assert 1 <= seat <= 12
    work.mkdir()
    (work / "first").mkdir()
    (work / "docs").mkdir()
    for name in ["AUTHOR.md", "build.mjs", "frame.c", "c.mjs"]:
        shutil.copyfile(HERE / name, work / name)
    for name in ["Stream.md", "Plugins.md", "PluginScans.md", "PluginRows.md"]:
        text = (download / "docs" / name).read_text()
        if name == "PluginRows.md":
            # Omit the description of the reference algorithm and its commands.
            start = text.index("## Label an output and look up a field")
            end = text.index("## Read and update an individual field", start)
            text = text[:start] + text[end:]
        (work / "docs" / name).write_text(text)
    shutil.copy(download / "lorenz", work / "lorenz")
    name = download / "examples/plugins/allowance-rows.lor"
    shutil.copyfile(name, work / "client.lor")
    public = subprocess.check_output([work / "lorenz", "interface", name.with_suffix(".lorlib")])
    (work / "interface.txt").write_bytes(public)
    method, order = divmod(seat - 1, 2) if seat <= 8 else (seat - 9, seat % 2)
    first = "Lorenz" if order == 0 else "C"
    (work / "TASK.md").write_text(
        f"Read AUTHOR.md. Start with {first}. Write both suppliers.\n\n"
        f"Use this strategy for both. {METHODS[method]}\n")


if __name__ == "__main__":
    prepare(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), int(sys.argv[3]))
