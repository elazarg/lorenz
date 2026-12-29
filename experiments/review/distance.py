"""Compare the library with independent full-row Levenshtein recurrence."""
from pathlib import Path
from random import Random
import re
from shutil import copyfile
from subprocess import check_output
from tempfile import TemporaryDirectory


ROOT = Path(__file__).resolve().parents[2]
CLI = ROOT / ".lake/build/bin/lorenz"
MAX = (1 << 32) - 1


def oracle(row, text, pattern, substring):
    if len(row) <= len(pattern) or max(len(text), len(pattern)) >= MAX:
        return MAX, row
    active = list(range(len(pattern) + 1))
    best = active[-1]
    for i, x in enumerate(text, 1):
        nxt = [0 if substring else i]
        for j, y in enumerate(pattern, 1):
            nxt.append(min(nxt[-1] + 1, active[j] + 1, active[j-1] + (x != y)))
        active = nxt
        best = min(best, active[-1])
    return (best if substring else active[-1]), active + row[len(active):]


def cases(rng):
    for t in range(5):
        for p in range(5):
            for r in (p, p + 1, p + 4):
                for mode in (0, 1):
                    yield r, t, p, mode, False
    for n in range(13):
        for mode in (0, 1, MAX):
            yield n + 2, n, n, mode, True
    for _ in range(131):
        t, p = rng.randrange(18), rng.randrange(18)
        r = rng.choice([0, p, p + 1, p + 1 + rng.randrange(13), t, t + 1, 2*t + 1])
        yield r, t, p, rng.choice([0, 1, 3, MAX]), False


def check(path, rng, r, t, p, mode, alias):
    def words(n):
        return [rng.choice([0, 1, 2, 42, MAX]) for _ in range(n)]

    text, row = words(t), words(r)
    pattern = text if alias else words(p)
    answer, out = oracle(row, text, pattern, mode)
    lines = ['use "distance.lorlib";', 'pool {']
    arrays = [('row', row), ('text', text)]
    if not alias:
        arrays.append(('pattern', pattern))
    for name, values in arrays:
        lines.append(f'  array {name};')
        lines.extend(f'  push {name} {x};' for x in values)
    ref = 'text' if alias else 'pattern'
    lines.extend(['  word d = 0; array result;',
                  f'  call editDistance(row, text, {ref}, {mode}) into d;',
                  '  push result d; drop d; drop result; drop row; drop text;'])
    if not alias:
        lines.append('  drop pattern;')
    path.write_text('\n'.join(lines) + '\n}\n')
    result = check_output([CLI, 'trace', path, '1000000', '4096', '1'], text=True, timeout=10)
    actual = [list(map(int, x.split(','))) if x else []
              for x in re.findall(r'words=\[([^\]]*)\]', result)]
    expected = [[answer], out, text] + ([] if alias else [pattern])
    assert actual == expected, (mode, row, text, pattern, expected, actual)


def main():
    rng = Random(571)
    inputs = list(cases(rng))
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        copyfile(ROOT / 'lib/distance.lorlib', root / 'distance.lorlib')
        for args in inputs:
            check(root / 'compare.lor', rng, *args)
    print(f'{len(inputs)} results, full scratch rows and reader histories agree')


if __name__ == '__main__':
    main()
