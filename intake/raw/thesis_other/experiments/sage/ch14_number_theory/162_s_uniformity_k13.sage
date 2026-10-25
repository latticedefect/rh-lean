#!/usr/bin/env sage
"""
Receipt 162: Per-shell bound push to k=14

Extends 161/161b to k=11-14 with an OPTIMIZED inner loop:
the last coordinate is computed from the window condition
(at most one valid integer per partial vector), giving a
(2r+1)x speedup over brute force.

Configurations:
  k=11 at r=3 (push from r=2; test for outer-shell artifacts)
  k=12 at r=3 (push from r=2)
  k=13 at r=2 (NEW)
  k=14 at r=2 (NEW)

REGISTERED TESTS:
  - k=11 r=2 must reproduce 161's result (52/55=0.95)
  - k=11 r=3 tests artifact hypothesis (r=2 may miss outer-shell spikes)
  - Growth law of max|D_shell|/n_pairs through k=14

OUTPUT: _out/162_s_uniformity_k13.json
"""

import multiprocessing as mp
from itertools import product as iproduct
import time, gc, json, os, math

try:
    mp.set_start_method('fork', force=True)
except: pass

NCPU = 7
logs = {p: float(log(p)) for p in prime_range(2, 100)}

def compute_shell_optimized(args):
    """Optimized: solve for last coordinate from window condition."""
    try:
        S, r, a0_values = args
        k = len(S)
        log_vals = [logs[p] for p in S]
        window = log_vals[-1]
        L_last = log_vals[-1]
        log_inner = log_vals[:-1]

        D_slice = 0
        count = 0

        for a0 in a0_values:
            abs_a0 = abs(a0)
            base_partial = a0 * log_inner[0]
            for mid in iproduct(*[range(-r, r+1)]*(k-2)):
                partial = base_partial + sum(m * l for m, l in zip(mid, log_inner[1:]))

                lo = -partial / L_last
                v_last = int(math.ceil(lo))
                if v_last >= lo + 1.0:
                    continue
                if abs(v_last) > r:
                    continue

                max_mid = max((abs(m) for m in mid), default=0)
                max_all = max(abs_a0, max_mid, abs(v_last))
                if max_all != r:
                    continue

                lag = partial + v_last * L_last
                if lag <= 0 or lag >= window:
                    continue

                parity = abs_a0 + sum(abs(m) for m in mid) + abs(v_last)
                D_slice += 1 if parity % 2 == 0 else -1
                count += 1

        return (D_slice, count)
    except Exception as e:
        return (0, 0)

def run_S(S, max_r, label=''):
    k = len(S)
    D = 0; max_D = 0; max_Dsh = 0; total_c = 0
    shell_data = []
    for r in range(1, max_r + 1):
        t_shell = time.time()
        a0_range = list(range(-r, r+1))
        chunk_size = max(1, len(a0_range) // NCPU)
        chunks = [a0_range[i:i+chunk_size] for i in range(0, len(a0_range), chunk_size)]
        args_list = [(S, r, chunk) for chunk in chunks]
        try:
            with mp.Pool(min(NCPU, len(chunks))) as pool:
                results = pool.map(compute_shell_optimized, args_list)
            D_shell = sum(s[0] for s in results)
            shell_count = sum(s[1] for s in results)
        except:
            result = compute_shell_optimized((S, r, a0_range))
            D_shell, shell_count = result
        max_Dsh = max(max_Dsh, abs(D_shell))
        D += D_shell; max_D = max(max_D, abs(D))
        total_c += shell_count
        dt = time.time() - t_shell
        shell_data.append({
            'r': int(r), 'D_shell': int(D_shell),
            'count': int(shell_count), 'time_s': round(dt, 1)
        })
        print(f'    {label} shell {r}/{max_r}: {shell_count:>10} commas, '
              f'D_sh={D_shell:>+7d}, max|Dsh|={max_Dsh:>6} [{dt:.0f}s]', flush=True)
    return max_D, max_Dsh, total_c, shell_data

S_configs = [
    # First: reproduce 161's k=11 r=2 as a consistency check
    ([2,3,5,7,11,13,17,19,23,29,31], 2, 'k11r2-check'),
    # Push k=11 to r=3 (test artifact hypothesis)
    ([2,3,5,7,11,13,17,19,23,29,31], 3, 'k11r3-push'),
    # Push k=12 to r=3
    ([2,3,5,7,11,13,17,19,23,29,31,37], 3, 'k12r3-push'),
    # NEW: k=13 at r=2
    ([2,3,5,7,11,13,17,19,23,29,31,37,41], 2, 'k13r2-new'),
    # NEW: k=14 at r=2
    ([2,3,5,7,11,13,17,19,23,29,31,37,41,43], 2, 'k14r2-new'),
]

print(f'Workers: {NCPU}', flush=True)
print(f'{"label":>14} {"k":>3} {"p_max":>5} {"r":>3} {"commas":>12} '
      f'{"maxD":>7} {"maxDsh":>7} {"npairs":>6} {"ratio":>6} {"time":>8}', flush=True)
print('-' * 78, flush=True)

out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, '162_s_uniformity_k13.json')

all_results = []
for S, max_r, label in S_configs:
    k = len(S)
    t0 = time.time()
    try:
        max_D, max_Dsh, total_c, shell_data = run_S(S, max_r, label)
        np_ = k*(k-1)//2
        ratio = float(max_Dsh) / max(np_, 1)
        elapsed = time.time() - t0
        print(f'{label:>14} {k:>3} {S[-1]:>5} {max_r:>3} {total_c:>12} '
              f'{max_D:>7} {max_Dsh:>7} {np_:>6} {ratio:>6.2f} {elapsed:>7.0f}s', flush=True)
        all_results.append({
            'label': label,
            'k': int(k), 'S': [int(p) for p in S], 'max_r': int(max_r),
            'commas': int(total_c), 'max_D': int(max_D),
            'max_D_shell': int(max_Dsh), 'n_pairs': int(np_),
            'ratio': float(ratio), 'time_s': float(elapsed),
            'shells': shell_data
        })
        # Incremental save after each configuration
        with open(out_path, 'w') as f:
            json.dump(all_results, f, indent=2)
    except Exception as e:
        print(f'{label:>14} {k:>3} {S[-1]:>5} ERROR: {e}', flush=True)
    gc.collect()

print(f'\nFinal save: {out_path}', flush=True)
if all_results:
    ratios = [r['ratio'] for r in all_results]
    print(f'Max ratio: {max(ratios):.2f}, Mean: {sum(ratios)/len(ratios):.2f}', flush=True)
    print('\nSummary table:')
    for r in all_results:
        print(f"  k={r['k']:>2} r={r['max_r']} : maxDsh={r['max_D_shell']:>6}, "
              f"npairs={r['n_pairs']:>3}, ratio={r['ratio']:.2f}", flush=True)
print('DONE', flush=True)
