#!/usr/bin/env sage
"""
Receipt 168: THE RAMANUJAN MIXING ROUTE TO RH

The Brandt graph B_2(167) is a Ramanujan graph:
  - 3-regular, 15 vertices
  - spectral gap delta = 3 - 2*sqrt(2) = 0.172
  - mixing time ~ log(15)/delta ~ 16 steps

If the comma rotation IS a walk on this graph, the walk mixes in
~16 steps regardless of |S|, giving S-uniform cancellation.

TESTS:
  A. Verify the spectral gap and compute the mixing time
  B. The walk mixing: does T_2^k converge to the uniform distribution?
     At what rate? Does the rate match delta?
  C. The comma-to-walk bridge: at |S|=2, does D(H)'s autocorrelation
     decay at the rate delta predicts?
  D. At |S|=3,4,5: does D(H)'s autocorrelation decay at the SAME rate
     (S-independent mixing)?
"""

import math, json, os
import numpy as np

if __name__ == '__main__':

    print("=" * 72)
    print("RECEIPT 168 — RAMANUJAN MIXING ROUTE TO RH")
    print("=" * 72)

    B167 = BrandtModule(167)
    T2 = B167.hecke_matrix(2)
    n = int(B167.dimension())
    q = 2

    evals = sorted([float(e) for e in T2.eigenvalues()], reverse=True)
    photon = evals[0]
    max_cusp = max(abs(ev) for ev in evals if abs(ev - 3.0) > 0.01)
    delta = photon - 2 * math.sqrt(q)
    delta_actual = photon - max_cusp

    # === A. SPECTRAL GAP AND MIXING ===
    print("\n=== A. SPECTRAL GAP ===\n")
    print("  n = %d vertices, q = %d, (q+1)-regular = %d-regular" % (n, q, q+1))
    print("  Spectral gap (Deligne floor): delta = (sqrt(q)-1)^2 = %.6f" % delta)
    print("  Spectral gap (actual): delta = 3 - %.6f = %.6f" % (max_cusp, delta_actual))
    print("  Mixing time ~ log(n)/delta = %.1f / %.3f = %.1f steps" %
          (math.log(n), delta_actual, math.log(n) / delta_actual))
    print("  Mixing time (Deligne): ~ %.1f steps" %
          (math.log(n) / delta))

    # === B. WALK MIXING — T_2^k → uniform ===
    print("\n=== B. WALK MIXING: T_2^k convergence to uniform ===\n")

    T2_np = np.array([[float(T2[i,j]) for j in range(n)] for i in range(n)])
    # Normalize: transition matrix P = T2 / (q+1) = T2 / 3
    P = T2_np / 3.0
    uniform = np.ones(n) / n

    # Start from vertex 0
    v = np.zeros(n)
    v[0] = 1.0

    print("  step  max|P^k e_0 - uniform|  decay_ratio  expected_ratio")
    print("  " + "-" * 60)

    prev_dev = None
    expected_ratio = max_cusp / photon  # lambda_2 / lambda_1

    for k in range(1, 31):
        v = P @ v
        dev = np.max(np.abs(v - uniform))
        ratio = dev / prev_dev if prev_dev and prev_dev > 1e-15 else 0
        print("  %4d  %22.10f  %12.6f  %14.6f" %
              (k, dev, ratio, expected_ratio))
        prev_dev = dev
        if dev < 1e-12:
            print("  ... converged at step %d" % k)
            break

    # === C. COMMA AUTOCORRELATION AT |S|=2 ===
    print("\n=== C. COMMA AUTOCORRELATION AT |S|=2 ===\n")

    ln2 = float(log(2))
    ln3 = float(log(3))
    U = 0.5

    # Build the comma sign sequence ordered by height
    commas2 = []
    for a in range(-100000, 100001):
        b = int(math.floor(-a * ln2/ln3 + U/ln3))
        lag = a * ln2 + b * ln3
        if lag > 0 and lag <= U:
            ht = abs(a)*ln2 + abs(b)*ln3
            sign = 1 if (a + b) % 2 == 0 else -1
            commas2.append((ht, sign))

    commas2.sort()
    signs2 = [s for _, s in commas2]
    N2 = len(signs2)
    print("  %d commas at |S|=2" % N2)

    # Autocorrelation: C(lag) = (1/N) sum sign[i] * sign[i+lag]
    max_lag = min(50, N2 // 10)
    print("\n  lag  autocorrelation   decay_ratio")
    print("  " + "-" * 45)

    signs_arr = np.array(signs2, dtype=float)
    prev_ac = None
    for lag in range(1, max_lag + 1):
        ac = np.mean(signs_arr[:N2-lag] * signs_arr[lag:])
        ratio = abs(ac / prev_ac) if prev_ac and abs(prev_ac) > 1e-10 else 0
        if lag <= 20 or lag % 5 == 0:
            print("  %4d  %16.10f  %12.6f" % (lag, ac, ratio))
        prev_ac = ac

    # === D. COMMA AUTOCORRELATION AT |S|=3 ===
    print("\n=== D. COMMA AUTOCORRELATION AT |S|=3 ===\n")

    primes3 = [2, 3, 5]
    lp3 = [float(log(p)) for p in primes3]

    commas3 = []
    for a in range(-50, 51):
        for b in range(-30, 31):
            lag_ab = a * lp3[0] + b * lp3[1]
            c_val = int(math.floor(-lag_ab / lp3[2] + U / lp3[2]))
            actual_lag = lag_ab + c_val * lp3[2]
            if actual_lag > 0 and actual_lag <= U:
                ht = abs(a)*lp3[0] + abs(b)*lp3[1] + abs(c_val)*lp3[2]
                if ht <= 40:
                    sign = 1 if (a + b + c_val) % 2 == 0 else -1
                    commas3.append((ht, sign))

    commas3.sort()
    signs3 = [s for _, s in commas3]
    N3 = len(signs3)
    print("  %d commas at |S|=3" % N3)

    signs3_arr = np.array(signs3, dtype=float)
    max_lag3 = min(50, N3 // 10)
    print("\n  lag  autocorrelation   decay_ratio")
    print("  " + "-" * 45)

    prev_ac = None
    for lag in range(1, max_lag3 + 1):
        ac = np.mean(signs3_arr[:N3-lag] * signs3_arr[lag:])
        ratio = abs(ac / prev_ac) if prev_ac and abs(prev_ac) > 1e-10 else 0
        if lag <= 20 or lag % 5 == 0:
            print("  %4d  %16.10f  %12.6f" % (lag, ac, ratio))
        prev_ac = ac

    # === E. COMPARISON ===
    print("\n=== E. COMPARISON ===\n")
    print("  Brandt walk decay ratio (lambda_2/lambda_1): %.6f" % expected_ratio)
    print("  = max_cusp / photon = %.6f / %.6f" % (max_cusp, photon))
    print("  Deligne floor ratio: %.6f" % (2*math.sqrt(q) / (q+1)))
    print()
    print("  If comma autocorrelation decays at the SAME rate as the")
    print("  Brandt walk, then the comma discrepancy IS a Brandt walk")
    print("  and the Ramanujan mixing gives S-uniform cancellation.")

    # Save
    results = {
        'n': n, 'q': q,
        'delta_deligne': float(delta),
        'delta_actual': float(delta_actual),
        'mixing_time_deligne': float(math.log(n) / delta),
        'mixing_time_actual': float(math.log(n) / delta_actual),
        'expected_decay_ratio': float(expected_ratio),
    }
    out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
    os.makedirs(out_dir, exist_ok=True)
    with open(os.path.join(out_dir, '168_ramanujan_mixing.json'), 'w') as fp:
        json.dump(results, fp, indent=2)

    print("\nSaved to _out/168_ramanujan_mixing.json")
    print("DONE")
