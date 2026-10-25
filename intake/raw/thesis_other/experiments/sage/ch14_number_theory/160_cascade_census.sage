#!/usr/bin/env sage
"""
Receipt 160: Golden-phi census, cascade embedding, GP pattern, tunneling

Census of all golden-phi primes (where phi = 0.618... is an exact T_2
eigenvalue) up to p=2000. Tests the cascade embedding, GP shell closures,
and tunneling between GP nodes.

OUTPUT: _out/160_cascade_census.json
"""

import numpy as np
import json, os

phi_val = float((sqrt(5)-1)/2)
phi_neg = float(-1/((sqrt(5)-1)/2))

results = {}

# ─── A. Golden-phi census ───
print('=== A. GOLDEN-PHI CENSUS TO p=2000 ===')
golden_primes = []
for p in prime_range(11, 2000):
    try:
        Bp = BrandtModule(p)
        d = Bp.dimension()
        if d < 2: continue
        T2 = Bp.hecke_matrix(2)
        evals = [float(e) for e in T2.eigenvalues()]
        phi_d = min(abs(e - phi_val) for e in evals)
        phi_inv_d = min(abs(e - phi_neg) for e in evals)
        if phi_d < 1e-6:
            gp_match = None
            for k in range(-30, 31):
                gp = k * (3*k - 1) // 2
                if gp == d: gp_match = k; break
            tk = int((-1 + (1 + 8*d)**0.5) / 2)
            is_tri = (tk * (tk+1) // 2 == d)
            golden_primes.append({
                'p': int(p), 'dim': int(d), 'gp': gp_match,
                'triangular': int(tk) if is_tri else None,
                'phi_dist': float(phi_d), 'phi_inv_dist': float(phi_inv_d),
                'eigenvalues': sorted(evals, reverse=True)
            })
            gp_str = f'GP({gp_match})' if gp_match is not None else '-'
            t_str = f'T_{tk}' if is_tri else '-'
            print(f'  p={p:>5} dim={d:>3} {gp_str:>8} {t_str:>5}')
    except: pass

results['golden_primes'] = golden_primes
print(f'\nTotal: {len(golden_primes)}')

# ─── B. Cascade embedding ───
print('\n=== B. CASCADE EMBEDDING {23,67,107,167} ===')
cascade = [23, 67, 107, 167]
cascade_evals = {}
for p in cascade:
    T2 = BrandtModule(p).hecke_matrix(2)
    ev = sorted([float(e) for e in T2.eigenvalues()], reverse=True)
    cascade_evals[p] = ev
    print(f'  p={p} (dim={len(ev)}): {[round(e,4) for e in ev]}')

embedding_tests = []
for p_small, p_big in [(23,67),(23,107),(23,167),(67,107),(67,167),(107,167)]:
    ev_s = cascade_evals[p_small]; ev_b = cascade_evals[p_big]
    exact = sum(1 for e in ev_s if min(abs(eb - e) for eb in ev_b) < 1e-6)
    close = sum(1 for e in ev_s if 1e-6 <= min(abs(eb - e) for eb in ev_b) < 0.3)
    miss = len(ev_s) - exact - close
    embedding_tests.append({
        'from': int(p_small), 'to': int(p_big),
        'exact': exact, 'close': close, 'miss': miss
    })
    print(f'  {p_small} → {p_big}: {exact} exact, {close} close, {miss} miss')

results['cascade_evals'] = {str(p): ev for p, ev in cascade_evals.items()}
results['embedding_tests'] = embedding_tests

# ─── C. Tunneling ───
print('\n=== C. TUNNELING ===')
ev_167 = cascade_evals[167]
tunneling = []
for entry in golden_primes:
    p = entry['p']
    if p <= 167: continue
    ev = entry['eigenvalues']
    exact = sum(1 for e167 in ev_167 if min(abs(e - e167) for e in ev) < 1e-6)
    close = sum(1 for e167 in ev_167 if 1e-6 <= min(abs(e - e167) for e in ev) < 0.3)
    miss = 15 - exact - close
    gp_str = f'GP({entry["gp"]})' if entry['gp'] is not None else 'tunnel'
    tunneling.append({'p': int(p), 'exact': exact, 'close': close, 'miss': miss, 'type': gp_str})
    print(f'  167 → {p:>5} ({gp_str:>8}): {exact} exact, {close} close, {miss} miss')

results['tunneling'] = tunneling

# ─── Save ───
out_dir = os.path.join(os.path.dirname(__file__), '_out')
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, '160_cascade_census.json')
with open(out_path, 'w') as f:
    json.dump(results, f, indent=2, default=str)
print(f'\nSaved to {out_path}')
print('DONE')
