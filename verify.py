"""Reproduce the Lean checks from the distributed proof directory."""
import argparse
import difflib
import hashlib
from pathlib import Path
import subprocess as sp
import sys

ROOT = Path(__file__).resolve().parent


def run(*args, capture=False):
    print('+', *args, flush=True)
    return sp.run(args, cwd=ROOT, check=True, stdout=sp.PIPE if capture else None).stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--offline', action='store_true',
                        help='Skip the cache download when dependencies are already installed.')
    parser.add_argument('--hash-only', action='store_true', help='Check proof inputs only.')
    opts = parser.parse_args()
    manifest = (ROOT / 'PROOF-SHA256SUMS').read_bytes()
    print('SHA-256 of PROOF-SHA256SUMS:', hashlib.sha256(manifest).hexdigest())
    expected = {}
    for line in manifest.decode().splitlines():
        digest, name = line.split('  ', 1)
        if name in expected or Path(name).is_absolute() or '..' in Path(name).parts:
            raise SystemExit('Invalid manifest path: ' + name)
        expected[name] = digest
    actual = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob('*.lean')
              if not set(p.relative_to(ROOT).parts).intersection({'.lake', '.git', '.tools'})}
    actual.update({'lake-manifest.json', 'lakefile.toml', 'lean-toolchain', 'verify.py'})
    if actual != set(expected):
        raise SystemExit('Unexpected or missing files: ' + str(sorted(actual ^ set(expected))))
    for name, digest in expected.items():
        if hashlib.sha256((ROOT / name).read_bytes()).hexdigest() != digest:
            raise SystemExit('Hash mismatch: ' + name)
    print(len(actual), 'proof inputs verified', flush=True)
    if opts.hash_only:
        return
    if not opts.offline:
        # Use the interpreter on macOS to avoid linker incompatibilities.
        if sys.platform == 'darwin':
            run('lake', 'build', 'Cache.Main')
            run('lake', 'env', 'lean', '--run', '.lake/packages/mathlib/Cache/Main.lean', 'get')
        else:
            run('lake', 'exe', 'cache', 'get')
    run('lake', 'build', 'Rigidity.Euclidean3')
    run('lake', 'env', 'lean', 'CheckEuclidean3.lean')
    output = run('lake', 'env', 'lean', 'AuditEuclidean3.lean', capture=True)
    ref = (ROOT / 'euclidean3-audit.log').read_bytes()
    if output != ref:
        print(''.join(difflib.unified_diff(ref.decode().splitlines(True),
                                           output.decode().splitlines(True))))
        raise SystemExit('Audit output differs from the reference.')
    for line in output.decode().splitlines():
        if line.startswith(('Checked ', 'Axioms:', "'Rigidity.E3.global_iff_")):
            print(line)
    print('Statement checks and audit passed.')


if __name__ == '__main__':
    main()
