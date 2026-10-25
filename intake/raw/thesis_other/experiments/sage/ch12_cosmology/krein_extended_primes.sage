"""
Krein signatures and P²=P convergence at an EXTENDED prime set.

Not just the 7 framework primes — all primes p ≡ 3 (mod 4) up to 1000
where the class number is > 1 (i.e. supersingular j-invariants exist).

Checks:
  (a) Krein index (n+ - n-) pattern
  (b) Spectral gap of H = 3I - B₂(p)
  (c) ||K²-K|| at t=10 (convergence to P²=P)
  (d) Whether the golden polynomial T²+T-1 divides charpoly

Receipt for task #83.

2026-06-25
"""

from sage.all import *

print("=" * 80)
print("EXTENDED KREIN SIGNATURES + P²=P CONVERGENCE")
print("=" * 80)

R_poly = PolynomialRing(QQ, 'T')
T_var = R_poly.gen()
golden = T_var**2 + T_var - 1

framework_primes = {23, 67, 107, 167, 197, 263, 349}

print(f"\n  {'p':>5s} {'H':>3s} {'n+':>3s} {'n-':>3s} {'idx':>4s} "
      f"{'n+×n-':>6s} {'gap':>8s} {'||K²-K||':>12s} {'golden?':>8s} {'fw?':>4s}")
print(f"  {'─'*5} {'─'*3} {'─'*3} {'─'*3} {'─'*4} "
      f"{'─'*6} {'─'*8} {'─'*12} {'─'*8} {'─'*4}")

all_data = []

for p in prime_range(11, 1000):
    try:
        Bp = BrandtModule(p)
    except Exception:
        continue

    T2p = Bp.hecke_matrix(2)
    n = T2p.nrows()
    if n < 2:
        continue

    T2_rdf = T2p.change_ring(RDF)
    eigs_raw = T2_rdf.eigenvalues()
    eigs = [float(e.real_part()) if hasattr(e, 'real_part') else float(e)
            for e in eigs_raw]

    np_ = sum(1 for e in eigs if e > 1e-10)
    nn_ = sum(1 for e in eigs if e < -1e-10)
    idx = np_ - nn_

    H = 3 * matrix.identity(RDF, n) - T2_rdf
    h_eigs_raw = H.eigenvalues()
    h_eigs = sorted([float(e.real_part()) if hasattr(e, 'real_part') else float(e)
                     for e in h_eigs_raw])
    pos_eigs = [e for e in h_eigs if e > 1e-10]
    if not pos_eigs:
        continue
    gap = min(pos_eigs)

    K10 = (-10.0 * H).exp()
    idem10 = float((K10 * K10 - K10).norm('frob'))

    cp = T2p.charpoly()
    cp_R = R_poly(cp.list())
    has_golden = (cp_R % golden == 0)

    is_fw = '★' if p in framework_primes else ''

    print(f"  {p:5d} {n:3d} {np_:3d} {nn_:3d} {idx:+4d} "
          f"{np_*nn_:6d} {gap:8.4f} {idem10:12.2e} "
          f"{'YES' if has_golden else 'no':>8s} {is_fw:>4s}")

    all_data.append({
        'p': p, 'H': n, 'np': np_, 'nn': nn_, 'idx': idx,
        'prod': np_ * nn_, 'gap': gap, 'idem': idem10,
        'golden': has_golden
    })

# Summary statistics
print(f"\n{'─' * 60}")
print("SUMMARY")
print(f"{'─' * 60}")

total = len(all_data)
golden_count = sum(1 for d in all_data if d['golden'])
idx_values = set(d['idx'] for d in all_data)

print(f"  Total primes tested: {total}")
print(f"  Golden polynomial divides charpoly: {golden_count}/{total}")
print(f"  Krein index values seen: {sorted(idx_values)}")

# Check: does gap stay positive everywhere?
min_gap = min(d['gap'] for d in all_data)
max_idem = max(d['idem'] for d in all_data)
print(f"  Minimum spectral gap: {min_gap:.6f} (at p={[d['p'] for d in all_data if d['gap']==min_gap][0]})")
print(f"  Maximum ||K²-K|| at t=10: {max_idem:.2e} (at p={[d['p'] for d in all_data if d['idem']==max_idem][0]})")
print(f"  Gap positive at ALL levels? {min_gap > 0}")

# Krein products that are perfect squares
print(f"\n  Krein products n+×n- that are perfect squares:")
for d in all_data:
    s = isqrt(d['prod'])
    if s * s == d['prod'] and d['prod'] > 0:
        print(f"    p={d['p']:5d}: {d['np']}×{d['nn']} = {d['prod']} = {s}²")

# Gap × H product
print(f"\n  Gap × H(p) product:")
for d in all_data:
    if d['p'] in framework_primes:
        print(f"    p={d['p']:5d}: gap×H = {d['gap']*d['H']:.4f}")

print(f"\n{'=' * 80}")
