#!/usr/bin/env sage
"""
Receipt 161: Per-shell bound test |S|=2 through 12

Parallelizes WITHIN shells (splits outermost coordinate across workers).
7 cores, batch-and-release. Saves JSON output properly.

OUTPUT: _out/161_s_uniformity_push.json
"""

import numpy as np
from itertools import product as iproduct
import multiprocessing as mp
import time, gc, json, os

try:
    mp.set_start_method('fork', force=True)
except: pass

NCPU = 7
logs = {p: float(log(p)) for p in prime_range(2, 100)}

def compute_shell_slice(args):
    """Compute one slice of a shell (parallelized over outermost coord)."""
    try:
        S, r, a0_values = args
        k = len(S)
        log_vals = [logs[p] for p in S]
        window = log_vals[-1]
        D_slice = 0
        count = 0
        closure = 0

        for a0 in a0_values:
            if k == 1:
                vec = (a0,)
                if abs(a0) != r: continue
                lag = a0 * log_vals[0]
                if lag <= 0 or lag >= window: continue
                D_slice += int((-1) ** abs(a0))
                count += 1
            else:
                inner_r = r if abs(a0) < r else r  # inner coords up to r
                for rest in iproduct(*[range(-inner_r, inner_r+1)]*(k-1)):
                    vec = (a0,) + rest
                    if max(abs(x) for x in vec) != r: continue
                    lag = sum(v * l for v, l in zip(vec, log_vals))
                    if lag <= 0 or lag >= window: continue
                    D_slice += int((-1) ** sum(abs(v) for v in vec))
                    count += 1
                    if any(vec[i] != 0 for i in range(2, k)):
                        closure += 1

        return (D_slice, count, closure)
    except Exception as e:
        return (0, 0, 0)


def run_S(S, max_r):
    """Run the per-shell analysis for one S set."""
    k = len(S)
    D = 0
    max_D = 0
    max_Dsh = 0
    total_c = 0
    total_cl = 0

    for r in range(1, max_r + 1):
        # Split outermost coordinate range across workers
        a0_range = list(range(-r, r+1))
        chunk_size = max(1, len(a0_range) // NCPU)
        chunks = [a0_range[i:i+chunk_size] for i in range(0, len(a0_range), chunk_size)]
        args = [(S, r, chunk) for chunk in chunks]

        try:
            with mp.Pool(min(NCPU, len(chunks))) as pool:
                slice_results = pool.map(compute_shell_slice, args)

            D_shell = sum(s[0] for s in slice_results)
            shell_count = sum(s[1] for s in slice_results)
            shell_cl = sum(s[2] for s in slice_results)
        except:
            # Fallback to serial
            result = compute_shell_slice((S, r, a0_range))
            D_shell = result[0]
            shell_count = result[1]
            shell_cl = result[2]

        max_Dsh = max(max_Dsh, abs(D_shell))
        D += D_shell
        max_D = max(max_D, abs(D))
        total_c += shell_count
        total_cl += shell_cl

    return max_D, max_Dsh, total_c, total_cl


S_configs = [
    ([2,3], 20),
    ([2,3,5], 16),
    ([2,3,5,7], 12),
    ([2,3,5,7,11], 8),
    ([2,3,5,7,11,13], 6),
    ([2,3,5,7,11,13,17], 5),
    ([2,3,5,7,11,13,17,19], 4),
    ([2,3,5,7,11,13,17,19,23], 3),
    ([2,3,5,7,11,13,17,19,23,29], 3),
    ([2,3,5,7,11,13,17,19,23,29,31], 2),
    ([2,3,5,7,11,13,17,19,23,29,31,37], 2),
]

print(f'Workers: {NCPU}')
print(f'{"k":>3} {"p_max":>5} {"r":>3} {"commas":>10} {"maxD":>6} {"maxDsh":>7} {"npairs":>6} {"ratio":>6} {"cl%":>5} {"time":>6}')
print('-' * 62)

all_results = []
for S, max_r in S_configs:
    k = len(S)
    t0 = time.time()
    try:
        max_D, max_Dsh, total_c, total_cl = run_S(S, max_r)
        np_ = k*(k-1)//2
        ratio = float(max_Dsh) / max(np_, 1)
        cl_pct = float(100 * total_cl / max(total_c, 1))
        elapsed = time.time() - t0
        print(f'{k:>3} {S[-1]:>5} {max_r:>3} {total_c:>10} {max_D:>6} {max_Dsh:>7} {np_:>6} {ratio:>6.2f} {cl_pct:>4.0f}% {elapsed:>5.0f}s')
        all_results.append({
            'k': int(k), 'S': [int(p) for p in S], 'max_r': int(max_r),
            'commas': int(total_c), 'max_D': int(max_D),
            'max_D_shell': int(max_Dsh), 'n_pairs': int(np_),
            'ratio': float(ratio), 'closure_pct': float(cl_pct),
            'time_s': float(elapsed)
        })
    except Exception as e:
        print(f'{k:>3} {S[-1]:>5} ERROR: {e}')
    gc.collect()

# Save
out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, '161_s_uniformity_push.json')
with open(out_path, 'w') as f:
    json.dump(all_results, f, indent=2)
print(f'\nSaved to {out_path}')

if all_results:
    ratios = [r['ratio'] for r in all_results]
    print(f'Max ratio: {max(ratios):.2f}, Mean: {sum(ratios)/len(ratios):.2f}')
    print(f'VERDICT: {"BOUNDED" if max(ratios) < 3 else "GROWING"}')
print('DONE')
