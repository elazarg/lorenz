"""Ensure Lake notices edits to source snapshots embedded by the kernel proofs."""

from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
EMBED = re.compile(r'\binclude_str\s+"([^"]+)"')


def image(proof, name="bytes"):
    """Extract the named hexadecimal ByteArray in a deployment proof."""
    text = (ROOT / "Proofs" / f"{proof}.lean").read_text()
    literal = text.split(f"def {name} : ByteArray := ", 1)[1]
    data = literal.split("[", 1)[1].split("]", 1)[0]
    return bytes(int(word.strip(), 0) for word in data.split(",") if word.strip())


def check(config):
    inputs = {item["name"]: ROOT / item["path"] for item in config["input_file"]}
    # Package.findModule? searches libraries from the end. These libraries
    # use only roots, without further module globs.
    owners = [(root, lib) for lib in reversed(config["lean_lib"])
              for root in lib.get("roots", [lib["name"]])]
    checked = 0
    modules = [ROOT / f for f in ("Lorenz.lean", "Proofs.lean", "Main.lean")]
    for tree in ("Lorenz", "Proofs"):
        modules.extend(sorted((ROOT / tree).rglob("*.lean")))
    for path in modules:
        key = path.relative_to(ROOT)
        mod = ".".join(key.with_suffix("").parts)
        for file in EMBED.findall(path.read_text()):
            lib = next(lib for root, lib in owners if mod == root or mod.startswith(root + "."))
            source = (path.parent / file).resolve()
            deps = [inputs.get(name) for name in lib.get("needs", [])]
            if not source.is_file() or source not in deps:
                raise AssertionError(
                    f"{key} embeds {file} without a matching Lake input for {lib['name']}")
            checked += 1
    if not checked:
        raise AssertionError("no embedded sources were checked")
    return checked


if __name__ == "__main__":
    with (ROOT / "lakefile.toml").open("rb") as cfg:
        print(f"Checked Lake dependencies for {check(tomllib.load(cfg))} embedded sources")
