"""Source requests and profile bookkeeping. No toolchain or device needed."""
from pathlib import Path
from tempfile import TemporaryDirectory

from source import invoke, expect

MAPS = Path("examples/compiler/maps.lorlib")
PROFILE = Path("examples/compiler/small.profile")


def source_tests():
    info = invoke("gpu", MAPS, "triplePlus")
    expect("inputs=1 items=1001 threads=128 groups=8 idle=23", info)
    expect("read_bytes=4004 write_bytes=4004 lorenz_steps<=6006", info)
    expect("pending device vgprs<=4 sgprs<=11", info)
    expect("resident_groups>=4", invoke("gpu", MAPS, "lane"))
    expect("read_bytes=8008", invoke("gpu", MAPS, "shiftWord"))
    expect("@width=128", invoke("comptime", MAPS))
    expect("no GPU request", invoke("gpu", MAPS, "absent", reject=True))
    assert "pending device" not in invoke("interface", MAPS)

    with TemporaryDirectory() as name:
        path = Path(name) / "map.lorlib"
        head = "fn copy(word x) returns word steps infer { return x; }\n"
        spec = "gpu copy { items 9; threads 8; read_bytes <= 36; write_bytes <= 36; lorenz_steps <= 18; }"
        path.write_text(head + spec)
        expect("groups=2 idle=7", invoke("check", path))
        for a, b, msg in [
            ("items 9", "items 0", "positive 32-bit"),
            ("items 9", "items 4294967295", "after rounding"),
            ("items 9;", "", "missing GPU field"),
            ("items 9", "items 9; items 9", "duplicate GPU field"),
            ("threads 8", "threads 1025", "between 1 and 1024"),
            ("threads 8", "threads 0", "between 1 and 1024"),
            ("read_bytes <= 36", "read_bytes <= 35", "read_bytes=36 exceeds 35"),
            ("write_bytes <= 36", "write_bytes <= 35", "write_bytes=36 exceeds 35"),
            ("lorenz_steps <= 18", "lorenz_steps <= 17", "lorenz_steps=18 exceeds 17"),
            ("lorenz_steps <= 18", "resident_groups >= 0", "between 1 and 2"),
            ("lorenz_steps <= 18", "resident_groups >= 3", "between 1 and 2"),
            ("lorenz_steps <= 18", "cycles <= 18", "unknown GPU field"),
            ("lorenz_steps <= 18", "sgprs >= 18", "expected '<='"),
            ("gpu copy", "gpu bad", "unknown GPU word helper"),
            (spec, spec + " " + spec, "duplicate GPU request"),
        ]:
            path.write_text(head + spec.replace(a, b))
            expect(msg, invoke("check", path, reject=True))
        path.write_text("export other;\n" + head +
                        "fn other() returns word steps infer { return 7; }\n" + spec)
        expect("needs exported helper", invoke("check", path, reject=True))
        # The multiplication is in natural numbers even for the largest grid.
        path.write_text(head + "gpu copy { items 4294967295; threads 1; }")
        expect("read_bytes=17179869180", invoke("check", path))
        expect("GPU code object", invoke("gpu", path, "copy", "--inspect", name, reject=True))
        prof = Path(name) / "bad.profile"
        for a, b, msg in [
            ("waves 16", "waves 16; waves 16", "duplicate"),
            ("vgpr_granule 8", "vgpr_granule 0", "positive"),
            ("groups 8;", "", "missing GPU field"),
            ("}", "} trailing", "unexpected tokens"),
        ]:
            prof.write_text(PROFILE.read_text().replace(a, b))
            expect(msg, invoke("gpu", path, "copy", "--inspect", path, "--profile", prof, reject=True))


if __name__ == "__main__":
    source_tests()
    print("Checked GPU requests, static limits, profile parsing and grid overflow")
