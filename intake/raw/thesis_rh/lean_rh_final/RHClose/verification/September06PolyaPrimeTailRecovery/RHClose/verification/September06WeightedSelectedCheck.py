"""Serialize one selected cached Lean check; caller must own the compiler lane."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

root = Path(__file__).resolve().parents[2]
parser = argparse.ArgumentParser()
parser.add_argument('source')
parser.add_argument('tag')
parser.add_argument('--memory-mb', type=int, choices=(4096, 6144), default=6144)
parser.add_argument('--no-cache', action='store_true')
args = parser.parse_args()
source = (root / args.source).resolve()
source.relative_to(root / 'RHClose')
if not source.is_file() or source.suffix != '.lean':
    raise ValueError('Expected an existing RHClose Lean source')
if not args.tag.replace('-', '').replace('_', '').isalnum():
    raise ValueError('Use an alphanumeric receipt tag')
prefix = root / 'RHClose/verification' / args.tag
if prefix.with_suffix('.json').exists():
    raise ValueError('Preserve existing receipts; use a fresh tag')
cmd = ['lake', 'env', 'lean', '-j2', '-M' + str(args.memory_mb)]
cache_paths = []
if not args.no_cache:
    target = root / '.lake/build/lib/lean' / source.relative_to(root)
    target.parent.mkdir(parents=True, exist_ok=True)
    cache_paths = [target.with_suffix('.olean'), target.with_suffix('.ilean')]
    cmd += ['-o', str(cache_paths[0]), '-i', str(cache_paths[1])]
cmd.append(str(source.relative_to(root)))
source_hash = hashlib.sha256(source.read_bytes()).hexdigest()
start = time.monotonic()
result = subprocess.run(cmd, cwd=root, env=dict(os.environ, LEAN_NUM_THREADS='2'),
                        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
output = prefix.with_suffix('.out')
output.write_text(result.stdout)
receipt = dict(command=cmd, exit_code=result.returncode,
               seconds=time.monotonic() - start, source_sha256=source_hash,
               output_sha256=hashlib.sha256(output.read_bytes()).hexdigest(),
               dependency_builds=False, lean_num_threads=2,
               memory_limit_mb=args.memory_mb)
if result.returncode == 0:
    receipt['cache_sha256'] = {
        str(p.relative_to(root)): hashlib.sha256(p.read_bytes()).hexdigest()
        for p in cache_paths
    }
prefix.with_suffix('.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt, indent=2))
print(result.stdout)
raise SystemExit(result.returncode)
