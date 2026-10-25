"""
Chase: are quark φ-depths the determinant-ratio φ-depths between
consecutive golden primes?

2026-06-25

The hypothesis: each quark mass m_q = m_e · φ^d where d is NOT a fitted
integer but a ratio log_φ(|det(p₂)/det(p₁)|) between consecutive golden
primes along the cascade+overflow sequence. The quark doesn't have its
own prime — it lives at the TRANSITION between two primes.

Quarks are single-plane, single-time-direction. They don't cross color
planes (unlike mesons) and don't do the round trip (unlike gravity).
The transition determinant ratio IS the single-direction propagator cost.
"""

import math
from sage.all import *

phi_f = (1 + math.sqrt(5)) / 2
ln_phi = math.log(phi_f)
m_e = 0.51099895000

R = PolynomialRing(QQ, 'T')
T_var = R.gen()
orbit_a_poly = T_var^2 + T_var - 1

# ─── §1. Build the full golden-prime sequence with spectral data ──────────

print("=" * 72)
print("§1. FULL GOLDEN-PRIME SEQUENCE WITH DETERMINANTS")
print("=" * 72)

golden_primes = []
for p in prime_range(11, 500):
    B = BrandtModule(p).hecke_matrix(2)
    cp = R(B.charpoly().list())
    if cp % orbit_a_poly == 0:
        H = B.nrows()
        det_val = int(B.det())
        sigma1 = int(B.trace())
        eigs = [RR(e) for e in B.eigenvalues()]
        n_pos = sum(1 for e in eigs if e > 0)
        n_neg = sum(1 for e in eigs if e < 0)
        golden_primes.append({
            'p': p, 'H': H, 'det': det_val, 'sigma1': sigma1,
            'n_pos': n_pos, 'n_neg': n_neg, 'prod': n_pos * n_neg
        })

print(f"\n  {'i':>3s}  {'p':>5s}  {'H':>3s}  {'det':>7s}  {'σ₁':>3s}  "
      f"{'Krein':>8s}  {'n₊n₋':>6s}  {'class':>12s}")
print("  " + "-" * 55)

for i, g in enumerate(golden_primes):
    p = g['p']
    if p <= 167:
        cls = "CASCADE"
    elif p in [197, 263, 349]:
        cls = "LEPTON"
    else:
        cls = "OVERFLOW"
    print(f"  {i:3d}  {p:5d}  {g['H']:3d}  {g['det']:7d}  {g['sigma1']:3d}  "
          f"({g['n_pos']:2d},{g['n_neg']:2d})  {g['prod']:6d}  {cls:>12s}")

# ─── §2. ALL consecutive determinant ratios as φ-depths ──────────────────

print("\n" + "=" * 72)
print("§2. CONSECUTIVE DETERMINANT RATIOS → φ-DEPTHS")
print("=" * 72)

pdg_quarks = [('u', 2.16, 0), ('d', 4.67, 0), ('s', 93.4, 0),
              ('c', 1275.0, 0), ('b', 4180.0, 0), ('t', 172570.0, 0)]
# Compute exact φ-depths
for i in range(len(pdg_quarks)):
    name, mass, _ = pdg_quarks[i]
    depth = math.log(mass / m_e) / ln_phi
    pdg_quarks[i] = (name, mass, depth)

print(f"\n  Target quark φ-depths:")
for name, mass, depth in pdg_quarks:
    print(f"    {name}: {depth:.4f}")

print(f"\n  Consecutive golden-prime det ratios:")
print(f"  {'p₁→p₂':>12s}  {'|det₂/det₁|':>12s}  {'log_φ':>8s}  {'nearest quark':>15s}  {'Δ':>8s}")
print("  " + "-" * 65)

det_ratio_depths = []
for i in range(len(golden_primes) - 1):
    g1 = golden_primes[i]
    g2 = golden_primes[i + 1]
    if g1['det'] == 0 or g2['det'] == 0:
        continue
    ratio = abs(float(g2['det']) / float(g1['det']))
    if ratio > 0 and ratio != 1:
        depth = math.log(ratio) / ln_phi
        if depth > 0:
            # Find nearest quark
            best_q = min(pdg_quarks, key=lambda q: abs(q[2] - depth))
            delta = depth - best_q[2]
            det_ratio_depths.append((g1['p'], g2['p'], ratio, depth, best_q[0], delta))
            print(f"  {g1['p']:5d}→{g2['p']:5d}  {ratio:12.4f}  {depth:8.4f}  "
                  f"{best_q[0]:>15s}  {delta:+8.4f}")

# ─── §3. ALL pairwise determinant ratios (not just consecutive) ──────────

print("\n" + "=" * 72)
print("§3. ALL PAIRWISE DET RATIOS — systematic search for quark depths")
print("=" * 72)

print(f"\n  Searching |det(p₂)/det(p₁)| where log_φ lands within 5% of a quark depth...")
print(f"  {'p₁':>5s}  {'p₂':>5s}  {'|det₂/det₁|':>12s}  {'φ-depth':>8s}  {'quark':>6s}  "
      f"{'q-depth':>8s}  {'dev%':>6s}  {'mass pred':>10s}  {'PDG':>8s}")
print("  " + "-" * 80)

hits = []
for i, g1 in enumerate(golden_primes):
    for j, g2 in enumerate(golden_primes):
        if i == j or g1['det'] == 0 or g2['det'] == 0:
            continue
        ratio = abs(float(g2['det']) / float(g1['det']))
        if ratio <= 1:
            continue
        depth = math.log(ratio) / ln_phi

        for qname, qmass, qdepth in pdg_quarks:
            if qdepth > 0:
                dev_pct = abs(depth - qdepth) / qdepth * 100
                if dev_pct < 5.0:
                    pred_mass = m_e * phi_f**depth
                    hits.append((dev_pct, g1['p'], g2['p'], ratio, depth,
                                 qname, qdepth, float(pred_mass), qmass))

hits.sort()
seen_quarks = set()
for dev, p1, p2, ratio, depth, qn, qd, pm, pdg in hits[:30]:
    tag = "***" if qn not in seen_quarks else "   "
    if qn not in seen_quarks:
        seen_quarks.add(qn)
    print(f"{tag} {p1:5d}  {p2:5d}  {ratio:12.4f}  {depth:8.4f}  {qn:>6s}  "
          f"{qd:8.4f}  {dev:5.2f}%  {pm:10.1f}  {pdg:8.1f}")

# ─── §4. Non-determinant ratios: try Krein products, H values, traces ────

print("\n" + "=" * 72)
print("§4. OTHER INVARIANT RATIOS — Krein products, H, traces")
print("=" * 72)

invariant_types = [
    ("det", lambda g: abs(g['det']) if g['det'] != 0 else None),
    ("Krein_prod", lambda g: g['prod']),
    ("H", lambda g: g['H']),
    ("sigma1", lambda g: g['sigma1'] if g['sigma1'] != 0 else None),
    ("n_pos", lambda g: g['n_pos']),
    ("n_neg", lambda g: g['n_neg']),
]

print(f"\n  Best hit per quark, scanning all invariant-type ratios:")
print(f"  {'quark':>6s}  {'inv_type':>12s}  {'p₁→p₂':>12s}  {'ratio':>10s}  "
      f"{'φ-depth':>8s}  {'target':>8s}  {'dev%':>6s}")
print("  " + "-" * 72)

for qname, qmass, qdepth in pdg_quarks:
    best_hit = None
    best_dev = 999

    for inv_name, inv_fn in invariant_types:
        for i, g1 in enumerate(golden_primes):
            for j, g2 in enumerate(golden_primes):
                if i == j:
                    continue
                v1 = inv_fn(g1)
                v2 = inv_fn(g2)
                if v1 is None or v2 is None or v1 == 0 or v2 == 0:
                    continue
                ratio = abs(float(v2) / float(v1))
                if ratio <= 1:
                    continue
                depth = math.log(ratio) / ln_phi
                if depth > 0.5:
                    dev_pct = abs(depth - qdepth) / qdepth * 100
                    if dev_pct < best_dev:
                        best_dev = dev_pct
                        best_hit = (inv_name, g1['p'], g2['p'], ratio, depth, dev_pct)

    if best_hit:
        inv_name, p1, p2, ratio, depth, dev = best_hit
        print(f"  {qname:>6s}  {inv_name:>12s}  {p1:5d}→{p2:5d}  {ratio:10.4f}  "
              f"{depth:8.4f}  {qdepth:8.4f}  {dev:5.2f}%")

# ─── §5. The cascade-step cumulative depths ──────────────────────────────

print("\n" + "=" * 72)
print("§5. CASCADE-STEP CUMULATIVE φ-DEPTHS")
print("=" * 72)

print(f"\n  Cascade steps: 23→67→107→167, step sizes +3,+4,+5")
print(f"  Cumulative det ratios from the SEED (p=23):")

seed_det = abs(golden_primes[0]['det'])  # |det(23)| = 3
print(f"  seed det = {golden_primes[0]['det']}")

for g in golden_primes:
    if g['det'] != 0:
        ratio = abs(float(g['det']) / float(seed_det))
        if ratio > 0:
            depth = math.log(ratio) / ln_phi if ratio > 1 else -math.log(1/ratio) / ln_phi
            print(f"    p={g['p']:4d}: |det|={abs(g['det']):7d}, "
                  f"|det/det_seed|={ratio:10.4f}, φ-depth from seed = {depth:+8.4f}")

# Cumulative from 167 terminus
print(f"\n  Cumulative det ratios from the TERMINUS (p=167, |det|=27):")
det_167 = 27
for g in golden_primes:
    if g['det'] != 0 and g['p'] >= 167:
        ratio = abs(float(g['det'])) / det_167
        if ratio > 0:
            depth = math.log(ratio) / ln_phi
            print(f"    p={g['p']:4d}: |det|={abs(g['det']):7d}, "
                  f"|det/27|={ratio:10.4f}, φ-depth from 167 = {depth:+8.4f}")

# ─── §6. The signed determinant as a directed quantity ───────────────────

print("\n" + "=" * 72)
print("§6. SIGNED DETERMINANTS — direction matters for single-time quarks")
print("=" * 72)

print(f"\n  Quarks propagate in ONE time direction. The determinant's SIGN")
print(f"  carries the time orientation (Krein index). Positive det = forward,")
print(f"  negative det = backward. The quark sees the SIGNED ratio.\n")

for i in range(len(golden_primes) - 1):
    g1 = golden_primes[i]
    g2 = golden_primes[i + 1]
    if g1['det'] == 0 or g2['det'] == 0:
        continue
    signed_ratio = float(g2['det']) / float(g1['det'])
    sign_tag = "→" if signed_ratio > 0 else "⇌"  # same or opposite direction
    abs_depth = math.log(abs(signed_ratio)) / ln_phi if abs(signed_ratio) > 0 else 0
    print(f"  {g1['p']:5d}{sign_tag}{g2['p']:5d}:  det₂/det₁ = {g2['det']:7d}/{g1['det']:7d} "
          f"= {signed_ratio:+10.4f}  |φ-depth| = {abs_depth:8.4f}  "
          f"{'(same dir)' if signed_ratio > 0 else '(FLIP)'}")

# ─── §7. Direct test: det-ratio masses vs PDG ────────────────────────────

print("\n" + "=" * 72)
print("§7. DIRECT TEST: m_q = m_e · φ^(log_φ|det₂/det₁|)")
print("=" * 72)

# Assign each quark to its best det-ratio depth
print(f"\n  Best assignments (lowest mass deviation per quark):\n")
print(f"  {'quark':>6s}  {'p₁':>5s}  {'p₂':>5s}  {'|det₂/det₁|':>12s}  "
      f"{'φ-depth':>8s}  {'pred MeV':>10s}  {'PDG MeV':>10s}  {'dev%':>6s}")
print("  " + "-" * 72)

for qname, qmass, qdepth in pdg_quarks:
    best = None
    for i, g1 in enumerate(golden_primes):
        for j, g2 in enumerate(golden_primes):
            if i == j or g1['det'] == 0 or g2['det'] == 0:
                continue
            ratio = abs(float(g2['det']) / float(g1['det']))
            if ratio <= 1:
                continue
            depth = math.log(ratio) / ln_phi
            pred = m_e * phi_f**depth
            dev = abs(pred - qmass) / qmass * 100
            if best is None or dev < best[0]:
                best = (dev, g1['p'], g2['p'], ratio, depth, pred)

    if best:
        dev, p1, p2, ratio, depth, pred = best
        print(f"  {qname:>6s}  {p1:5d}  {p2:5d}  {ratio:12.4f}  "
              f"{depth:8.4f}  {pred:10.1f}  {qmass:10.1f}  {dev:5.2f}%")

print("\n\nDONE")
