"""An unused fallback allowance depends on the provider's actual exit."""
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory
import sys

HERE = Path(__file__).resolve().parent
CLI = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(".lake/build/bin/lorenz")


def ask(*args, has="", error=False):
    result = run([CLI, *map(str, args)], capture_output=True, text=True, timeout=30)
    text = result.stderr if error else result.stdout
    if result.returncode != int(error) or has not in text:
        raise AssertionError((args, result.returncode, result.stderr, result.stdout))
    return text


def probe(root):
    fast, slow = HERE / "fast.lorlib", HERE / "slow.lorlib"
    assert ask("interface", fast) == ask("interface", slow)
    assert ask("price", fast, "offer", 0) == ask("price", slow, "offer", 0)
    ask("check", slow, "--against", fast)
    ask("check", HERE / "funded.lor", has="verified steps=21")
    ask("portable", HERE / "funded.lor", "--header", error=True, has="exceeds step limit 21")
    ask("relink", HERE / "funded.lor", fast, slow, error=True, has="relinked client:")
    attempt = (HERE / "attempt.lorlib").read_text()
    provider, wrapper, client = root / fast.name, root / "attempt.lorlib", root / "client.lor"
    wrapper.write_text(attempt)
    for variant in (fast, slow):
        provider.write_text(variant.read_text())
        ask("price", wrapper, "attempt", 0, has="steps<=31")
        for bit in (0, 1):
            client.write_text(f'''use "attempt.lorlib";
pool {{
  array out;
  call attempt(out, {bit});
  publish out;
}}
''')
            draw = 30 if variant == slow and bit == 0 else 19
            ask("portable", client, "--published", 17, has="steps<=34 cells<=7 frames<=2")
            ask("funding", client, 7, has=f"minimum draw={draw} work={draw}")
            ask("verify", client, draw, 7, 2, "--published", 17, has="published=[[17]]")
            ask("run", client, draw-1, 7, 2, error=True)
            print(f"{variant.stem}, ready={bit}, minimum draw {draw}, portable estimate 34")
    provider.write_text(fast.read_text())
    wrapper.write_text(attempt.replace("  ensures", "  budget steps s + 18 cells 2*s + 6 frames 2 growth 2\n  ensures"))
    ask("check", wrapper, has="cannot prove budget", error=True)


if __name__ == "__main__":
    with TemporaryDirectory() as tmp:
        probe(Path(tmp))
