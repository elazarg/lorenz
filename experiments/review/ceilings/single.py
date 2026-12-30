"""Replay the frozen method with just one change to the length policy."""
from argparse import ArgumentParser
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def stage(temp):
    for sub in (HERE, HERE.parent / 'suppliers'):
        for name in ('TASK.sha256', 'SUBMISSIONS.sha256'):
            for line in (sub / name).read_text().splitlines():
                digest, rel = line.split('  ', 1)
                src = (sub / rel).resolve()
                dest = temp / src.relative_to(ROOT)
                data = src.read_bytes()
                if sha256(data).hexdigest() != digest:
                    raise ValueError(f'changed file {rel}')
                dest.parent.mkdir(parents=True, exist_ok=True)
                dest.write_bytes(data)
    work = temp / HERE.relative_to(ROOT)
    path = work / 'analysis.mjs'
    original = path.read_text()
    threshold = 'if (n <= 512)'
    if original.count(threshold) != 1:
        raise ValueError('expected one length policy')
    path.write_text(original.replace(threshold, 'if (n <= 65535)'))
    return work


def run(work, action):
    if action == 'controls':
        subprocess.run(['node', 'controls.mjs'], cwd=work, check=True)
        return
    cmd = ['node', 'score.mjs', 'primary', action]
    with subprocess.Popen(cmd, cwd=work, text=True, stdout=subprocess.PIPE) as child:
        for line in child.stdout:
            result = json.loads(line)
            result['which'] = 'single'
            print(json.dumps(result, separators=(',', ':')), flush=True)
        if child.wait():
            raise SystemExit(child.returncode)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['controls', 'control', 'score'])
    args = parser.parse_args()
    if 'LORENZ' in os.environ:
        os.environ['LORENZ'] = str(Path(os.environ['LORENZ']).resolve())
    with TemporaryDirectory() as tmp:
        run(stage(Path(tmp)), args.action)
