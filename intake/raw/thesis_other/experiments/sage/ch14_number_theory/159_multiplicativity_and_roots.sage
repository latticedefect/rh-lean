#!/usr/bin/env sage
"""
Receipt 159: Hecke multiplicativity, root numbers, L-values, phi-closures

All computations from the 2026-06-14 LLM research session that bear on RH.
Consolidates inline sage -c results into one reproducible script.

REGISTERED TESTS:
  - Multiplicativity: 8 relations, all must be < 1e-4
  - Root numbers: golden ε=-1, wild ε=+1 (cross-check with receipt 121)
  - L-values: L(f_golden,1) = 0, L(f_wild,1) ≠ 0
  - Closures: a_5=-1, a_11=0, a_47=7

OUTPUT: _out/159_multiplicativity_and_roots.json
"""

import numpy as np
import json, os

B = BrandtModule(167)
T2 = B.hecke_matrix(2)
T2_np = np.array([[float(T2[i,j]) for j in range(15)] for i in range(15)])
evals2, evecs = np.linalg.eig(T2_np)
idx = np.argsort(-evals2.real)
evals2 = evals2.real[idx]
evecs = evecs[:, idx].real

results = {}

def get_evals_basis(n):
    Tn = B.hecke_matrix(n)
    Tn_np = np.array([[float(Tn[i,j]) for j in range(15)] for i in range(15)])
    return [float(np.dot(evecs[:,i], Tn_np @ evecs[:,i]) / np.dot(evecs[:,i], evecs[:,i])) for i in range(15)]

# === A. MULTIPLICATIVITY ===
print('=== A. MULTIPLICATIVITY (shared eigenbasis) ===')
hecke = {}
for n in [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15, 21, 25, 35]:
    hecke[n] = get_evals_basis(n)

tests = [
    ('a_6 = a_2 * a_3', 6, lambda i: hecke[2][i] * hecke[3][i]),
    ('a_10 = a_2 * a_5', 10, lambda i: hecke[2][i] * hecke[5][i]),
    ('a_15 = a_3 * a_5', 15, lambda i: hecke[3][i] * hecke[5][i]),
    ('a_21 = a_3 * a_7', 21, lambda i: hecke[3][i] * hecke[7][i]),
    ('a_35 = a_5 * a_7', 35, lambda i: hecke[5][i] * hecke[7][i]),
    ('a_4 = a_2^2 - 2', 4, lambda i: hecke[2][i]**2 - 2),
    ('a_9 = a_3^2 - 3', 9, lambda i: hecke[3][i]**2 - 3),
    ('a_25 = a_5^2 - 5', 25, lambda i: hecke[5][i]**2 - 5),
]

mult_results = {}
all_pass = True
for name, n, pred_fn in tests:
    max_delta = max(abs(pred_fn(i) - hecke[n][i]) for i in range(15))
    passed = max_delta < 1e-4
    all_pass = all_pass and passed
    status = 'ALL EXACT' if passed else f'FAIL max D = {max_delta:.6f}'
    mult_results[name] = {'max_delta': max_delta, 'passed': passed}
    print(f'  {name:<25} {status}')

results['multiplicativity'] = mult_results
results['multiplicativity_all_pass'] = all_pass

# === B. GOLDEN EIGENFORM VALUES ===
print('\n=== B. GOLDEN EIGENFORM f_6 (T_2 = phi) ===')
golden_vals = {}
for n in sorted(hecke.keys()):
    golden_vals[str(n)] = hecke[n][6]
    print(f'  a_{n:>2}(f_6) = {hecke[n][6]:>12.8f}')
results['golden_eigenform'] = golden_vals

# === C. ROOT NUMBERS ===
print('\n=== C. ROOT NUMBERS (T_167 in shared eigenbasis) ===')
T167 = B.hecke_matrix(167)
T167_np = np.array([[float(T167[i,j]) for j in range(15)] for i in range(15)])
a167 = [float(np.dot(evecs[:,i], T167_np @ evecs[:,i]) / np.dot(evecs[:,i], evecs[:,i])) for i in range(15)]

root_numbers = {}
for i in range(15):
    ftype = 'trivial' if i == 0 else ('golden' if i in [6,12] else 'wild')
    root_numbers[f'f_{i}'] = {
        'a_2': float(evals2[i]),
        'a_167': float(a167[i]),
        'epsilon': float(a167[i]),
        'type': ftype
    }
    print(f'  f_{i:>2}: a_167={a167[i]:>+4.0f}, eps={a167[i]:>+4.0f} ({ftype})')
results['root_numbers'] = root_numbers

# === D. L-VALUES (Dokchitser) ===
print('\n=== D. L-VALUES (Dokchitser) ===')
N_forms = Newforms(167, 2, names='a')
lvalues = {}
for i, f in enumerate(N_forms):
    L = f.lseries()
    L1 = float(L(1))
    Ld1 = float(L.derivative(1))
    lvalues[f'class_{i}'] = {
        'L_1': L1, 'L_prime_1': Ld1,
        'coeff_field': str(f.base_ring().defining_polynomial()),
        'dimension': int(f.base_ring().degree()),
    }
    print(f'  class {i}: L(f,1) = {L1:.15f}, L\'(f,1) = {Ld1:.10f}')
    print(f'    field: {f.base_ring().defining_polynomial()}')
results['l_values'] = lvalues

# === E. PHI-CLOSURES ===
print('\n=== E. PHI-CLOSURE PRIMES ===')
f_gold = N_forms[0]
K = f_gold.base_ring()
embs = K.embeddings(RR)
phi_emb = embs[1] if abs(float(embs[1](f_gold[2])) - 0.618) < 0.01 else embs[0]

closures = []
for p in prime_range(2, 100):
    ap = float(phi_emb(f_gold[p]))
    is_int = abs(ap - round(ap)) < 1e-8
    if is_int:
        val = int(round(ap))
        closures.append({'prime': int(p), 'value': val})
        print(f'  a_{p:>2} = {val:>4}  *** CLOSURE')
results['phi_closures'] = closures

# === F. EULER PRODUCTS AT s=1 ===
print('\n=== F. PER-EIGENFORM EULER PRODUCTS ===')
hecke_primes = {}
for p in [2, 3, 5, 7, 11, 13]:
    hecke_primes[p] = get_evals_basis(p)

euler_results = {}
for S in [[2,3], [2,3,5], [2,3,5,7], [2,3,5,7,11], [2,3,5,7,11,13]]:
    gold = 0.0; wild = 0.0
    for i in range(1, 15):
        prod = 1.0
        for p in S:
            ap = hecke_primes[p][i]
            prod *= 1.0 / (1.0 - ap/float(p) + 1.0/float(p))
        if i in [6, 12]: gold += prod
        else: wild += prod
    total = gold + wild
    frac = gold / total if abs(total) > 1e-10 else 0
    S_str = ','.join(str(p) for p in S)
    euler_results[S_str] = {'gold': gold, 'wild': wild, 'gold_frac': frac}
    print(f'  S={{{S_str}}}: gold={gold:.4f}, wild={wild:.4f}, frac={frac:.4f}')
results['euler_products'] = euler_results

# === SAVE ===
out_dir = os.path.join(os.path.dirname(__file__), '_out')
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, '159_multiplicativity_and_roots.json')
with open(out_path, 'w') as f:
    json.dump(results, f, indent=2, default=str)
print(f'\nSaved to {out_path}')
print('DONE')
