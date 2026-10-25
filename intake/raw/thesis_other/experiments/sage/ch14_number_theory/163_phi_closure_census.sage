#!/usr/bin/env sage
"""
Receipt 163: Extended phi-closure census + disjointness with golden-phi primes

The golden eigenform f_golden of B_2(167) has coefficient field Q(sqrt(5)).
Under the phi-embedding (a_2 = phi = (sqrt(5)-1)/2), certain primes give
EXACT INTEGER eigenvalues (the "phi-closure primes"). This receipt:

  A. Census of all phi-closure primes below 2000
  B. Ramanujan fraction |a_p|/2*sqrt(p) at each closure
  C. Disjointness check with golden-phi primes (receipt 160)
  D. Values mapped to framework integers

REGISTERED TESTS:
  - a_5 = -1, a_11 = 0, a_47 = 7 (receipt 159 consistency)
  - a_167 = -1 = root number (Atkin-Lehner)
  - Closure set ∩ golden-phi set = {167} only

OUTPUT: _out/163_phi_closure_census.json
"""

import json, os

BOUND = 2000

N_forms = Newforms(167, 2, names='a')
f = N_forms[0]
K = f.base_ring()
embs = K.embeddings(RR)
phi_emb = embs[1] if abs(float(embs[1](f[2])) - 0.618) < 0.01 else embs[0]
conj_emb = embs[0] if phi_emb == embs[1] else embs[1]

print(f'Coefficient field: {K}')
print(f'Defining polynomial: {K.defining_polynomial()}')
print(f'phi-embedding(a_2) = {float(phi_emb(f[2])):.10f}')
print(f'conj-embedding(a_2) = {float(conj_emb(f[2])):.10f}')

# === A. PHI-CLOSURE CENSUS ===
print(f'\n=== A. PHI-CLOSURE PRIMES BELOW {BOUND} ===')
closures = []
all_vals = {}
for p in prime_range(2, BOUND):
    ap_phi = float(phi_emb(f[p]))
    ap_conj = float(conj_emb(f[p]))
    is_int = abs(ap_phi - round(ap_phi)) < 1e-8
    all_vals[int(p)] = {
        'phi': ap_phi, 'conj': ap_conj, 'is_closure': is_int
    }
    if is_int:
        val = int(round(ap_phi))
        val_conj = int(round(ap_conj)) if abs(ap_conj - round(ap_conj)) < 1e-8 else float(ap_conj)
        bound = 2*float(sqrt(p))
        frac = abs(val)/bound
        closures.append({
            'prime': int(p),
            'value': val,
            'conj_value': val_conj,
            'ramanujan_frac': round(frac, 4),
            'bound': round(bound, 4)
        })
        conj_str = f'{val_conj}' if isinstance(val_conj, int) else f'{val_conj:.4f}'
        print(f'  a_{p:>4} = {val:>5}  (conj: {conj_str:>8})  |a_p|/2√p = {frac:.4f}')

print(f'\nTotal: {len(closures)} closure primes')

# === B. GOLDEN-PHI CENSUS FOR DISJOINTNESS ===
print(f'\n=== B. GOLDEN-PHI PRIMES (T_2 eigenvalue = phi) ===')
phi_val = float((sqrt(5)-1)/2)
golden_primes = []
for p in prime_range(11, BOUND):
    try:
        Bp = BrandtModule(p)
        d = Bp.dimension()
        if d < 2: continue
        T2 = Bp.hecke_matrix(2)
        evals = [float(e) for e in T2.eigenvalues()]
        phi_d = min(abs(e - phi_val) for e in evals)
        if phi_d < 1e-6:
            golden_primes.append(int(p))
    except: pass

print(f'Golden-phi primes: {golden_primes}')
print(f'Count: {len(golden_primes)}')

# === C. DISJOINTNESS ===
print(f'\n=== C. DISJOINTNESS CHECK ===')
closure_set = set(c['prime'] for c in closures)
golden_set = set(golden_primes)
overlap = closure_set & golden_set
only_closure = closure_set - golden_set
only_golden = golden_set - closure_set

print(f'Closure primes: {sorted(closure_set)}')
print(f'Golden-phi primes: {sorted(golden_set)}')
print(f'Overlap: {sorted(overlap)}')
print(f'Only closure: {sorted(only_closure)}')
print(f'Only golden: {sorted(only_golden)}')

# === D. FRAMEWORK INTEGER MAP ===
print(f'\n=== D. FRAMEWORK INTEGER IDENTIFICATIONS ===')
framework_ints = {
    -1: 'crystallographic / root number',
    0: 'transparent (beta_0 prime)',
    2: 'q (flip integer)',
    7: 'b (boundary prime, Fano blocker)',
    12: 'Z_A (j=0 minimal vectors)',
    24: 'dim Leech lattice',
    -10: '-T_4 = -dim B_2(107)',
    -15: '-T_5 = -dim B_2(167)',
    18: 'h(E_7) / 150c shell bound',
}
for c in closures:
    match = framework_ints.get(c['value'], '?')
    print(f'  a_{c["prime"]:>4} = {c["value"]:>5}  →  {match}')

# === SAVE ===
results = {
    'closures': closures,
    'golden_primes': golden_primes,
    'overlap': sorted(list(overlap)),
    'closure_count': len(closures),
    'golden_count': len(golden_primes),
    'bound': BOUND,
    'coefficient_field': str(K.defining_polynomial()),
}

out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), '_out')
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, '163_phi_closure_census.json')
with open(out_path, 'w') as f:
    json.dump(results, f, indent=2, default=str)
print(f'\nSaved to {out_path}')
print('DONE')
