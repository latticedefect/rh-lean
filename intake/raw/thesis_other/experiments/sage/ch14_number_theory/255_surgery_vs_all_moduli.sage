"""
EXPERIMENT 255: Surgery decomposition vs ALL framework moduli
=============================================================
The mod-12 structure comes from Eichler-Deuring (which j-values are SS).
But the Brandt spectrum also sees:
  mod 3: color (Eisenstein ζ₃)
  mod 4: Gaussian (j=1728)
  mod 5: golden ramification (orbit-a field Q(√5))
  mod 7: Fano frustration
  mod 8: spin-½ / Koide √2
  mod 24: full crystallographic (mod 3 × mod 8)

Question: which modulus best predicts the surgery topology?

Also: the GRAM MATRIX connection — the surgery strips vertices
whose Gram forms have specific minimal-vector counts.

Tom Blackburn, 2026-06-22
"""
import time
start = time.time()

from sage.all import *

print("="*72)
print("  EXPERIMENT 255: Surgery vs All Framework Moduli")
print("="*72)

# Use the results from 236i: the dead edges are determined by which
# edges the full W1 Ollivier flow kills. Rather than re-run the expensive
# flow, we compute the Brandt matrix properties that PREDICT shedding.

primes_data = []

for p in prime_range(11, 500):
    try:
        BM = BrandtModule(p)
        B = BM.hecke_matrix(2)
        H_p = B.nrows()
        if H_p < 3:
            continue

        # Basic spectral data
        det_B = B.det()
        trace_B = B.trace()

        # Check for golden factor
        R.<x> = QQ[]
        cp = R(B.charpoly().list())
        golden = x^2 + x - 1
        has_golden = (cp % golden == 0)

        # Automorphism structure (the Gram connection)
        # Count self-loops: vertices with B[i,i] > 0
        self_loops = [(i, B[i,i]) for i in range(H_p) if B[i,i] > 0]
        n_self_loops = len(self_loops)
        total_self_loop_weight = sum(w for _, w in self_loops)

        # Asymmetric edges (directed multigraph chirality)
        n_asym = sum(1 for i in range(H_p) for j in range(i+1, H_p)
                     if B[i,j] != B[j,i])

        # The Legendre/Kronecker symbols at framework moduli
        mod3 = p % 3
        mod4 = p % 4
        mod5 = p % 5
        mod7 = p % 7
        mod8 = p % 8
        mod12 = p % 12
        mod24 = p % 24

        # Quadratic residue symbols
        leg5 = kronecker_symbol(5, p)  # (5|p): split/inert in Q(√5)
        leg_m3 = kronecker_symbol(-3, p)  # (-3|p): j=0 supersingular
        leg_m1 = kronecker_symbol(-1, p)  # (-1|p): j=1728 supersingular
        leg_m167 = kronecker_symbol(-167, p)  # (-167|p): vacuum field

        primes_data.append({
            'p': p, 'H_p': H_p, 'det': det_B, 'trace': trace_B,
            'golden': has_golden, 'n_self': n_self_loops,
            'self_weight': total_self_loop_weight, 'n_asym': n_asym,
            'mod3': mod3, 'mod4': mod4, 'mod5': mod5, 'mod7': mod7,
            'mod8': mod8, 'mod12': mod12, 'mod24': mod24,
            'leg5': leg5, 'leg_m3': leg_m3, 'leg_m1': leg_m1,
            'leg_m167': leg_m167
        })
    except:
        pass

print(f"\n  Computed data for {len(primes_data)} primes")

# ═══════════════════════════════════════════════════════════════════
# PART 1: Self-loop and asymmetry structure by modulus
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  PART 1: Self-loops and asymmetry by mod-12")
print(f"{'─'*72}")

fw = {23: 'seed', 67: 'space', 107: 'e-rng', 167: 'VAC',
      197: 'e⁻', 263: 'μ', 349: 'τ'}

print(f"\n{'p':>5} | {'H':>4} | {'m3':>2} {'m4':>2} {'m5':>2} {'m7':>2} {'m12':>3} | {'(5|p)':>5} {'(-3|p)':>5} {'(-1|p)':>5} | {'self':>4} {'wt':>3} {'asym':>4} | {'golden':>6} | {'det':>8}")
print("-"*90)

for d in primes_data:
    p = d['p']
    tag = f" ★{fw[p]}" if p in fw else ""
    g = "YES" if d['golden'] else ""
    print(f"{p:5d} | {d['H_p']:4d} | {int(d['mod3']):2d} {int(d['mod4']):2d} {int(d['mod5']):2d} {int(d['mod7']):2d} {int(d['mod12']):3d} | {int(d['leg5']):5d} {int(d['leg_m3']):5d} {int(d['leg_m1']):5d} | {int(d['n_self']):4d} {int(d['self_weight']):3d} {int(d['n_asym']):4d} | {g:>6} | {int(d['det']):8d}{tag}")

# ═══════════════════════════════════════════════════════════════════
# PART 2: What predicts the golden factor?
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  PART 2: Which modulus predicts the golden factor T²+T-1 | charpoly?")
print(f"{'─'*72}")

golden_primes = [d['p'] for d in primes_data if d['golden']]
non_golden = [d['p'] for d in primes_data if not d['golden']]

print(f"\n  Golden-factor primes ({len(golden_primes)}): {golden_primes[:30]}...")
print(f"  Non-golden primes ({len(non_golden)}): {non_golden[:30]}...")

# Check each modulus
for mod_name, mod_key in [('mod 3', 'mod3'), ('mod 4', 'mod4'), ('mod 5', 'mod5'),
                           ('mod 7', 'mod7'), ('mod 8', 'mod8'), ('mod 12', 'mod12'),
                           ('(5|p)', 'leg5'), ('(-3|p)', 'leg_m3'), ('(-1|p)', 'leg_m1'),
                           ('(-167|p)', 'leg_m167')]:
    print(f"\n  {mod_name}:")
    classes = set(d[mod_key] for d in primes_data)
    for c in sorted(classes):
        total = sum(1 for d in primes_data if d[mod_key] == c)
        golden_count = sum(1 for d in primes_data if d[mod_key] == c and d['golden'])
        rate = golden_count / total if total > 0 else 0
        marker = "★★" if rate > 0.6 else ("★" if rate > 0.4 else "")
        print(f"    {mod_name} = {c:3d}: {golden_count:3d}/{total:3d} golden ({rate:.1%}) {marker}")

# ═══════════════════════════════════════════════════════════════════
# PART 3: What predicts the asymmetry count?
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  PART 3: Asymmetric edges (chirality) by mod-12")
print(f"{'─'*72}")

for res in [1, 5, 7, 11]:
    subset = [d for d in primes_data if d['mod12'] == res]
    if subset:
        mean_asym = sum(d['n_asym'] for d in subset) / len(subset)
        mean_self = sum(d['n_self'] for d in subset) / len(subset)
        mean_sw = sum(d['self_weight'] for d in subset) / len(subset)
        dirac = "★ DIRAC" if res == 11 else ""
        print(f"  p ≡ {res:2d} (mod 12): {len(subset):3d} primes, "
              f"mean asym = {mean_asym:.2f}, "
              f"mean self-loops = {mean_self:.2f}, "
              f"mean self-weight = {mean_sw:.2f}  {dirac}")

# ═══════════════════════════════════════════════════════════════════
# PART 4: The GRAM connection — self-loop weight = Aut structure
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  PART 4: Self-loop weight = Gram minimal vectors")
print(f"{'─'*72}")

print(f"\n  The self-loop weight Tr(B) IS the Gram defect structure:")
print(f"  Tr = sum of B[i,i] over vertices with enhanced automorphisms")
print(f"  j=0 contributes 1 or 3 (|Aut|=6, Eisenstein)")
print(f"  j=1728 contributes 1 or 2 (|Aut|=4, Gaussian)")

# Distribution of trace by mod-12
for res in [1, 5, 7, 11]:
    subset = [d for d in primes_data if d['mod12'] == res]
    traces = [d['trace'] for d in subset]
    if traces:
        from collections import Counter
        trace_counts = Counter(traces)
        print(f"\n  p ≡ {res:2d} (mod 12): trace distribution = {dict(sorted(trace_counts.items()))}")

# ═══════════════════════════════════════════════════════════════════
# PART 5: Framework-constant determinants by modular class
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  PART 5: det B₂(p) as framework constants")
print(f"{'─'*72}")

fw_det_names = {
    -27: '-n_c³', -24: '-2Z_A', -21: '-n_c·b', -12: '-Z_A', -9: '-n_c²',
    -6: '-Z_B', -3: '-n_c', 0: '0', 3: 'n_c', 9: 'n_c²', 12: 'Z_A',
    24: '2Z_A', 27: 'n_c³', 48: '|Φ(F₄)|', 57: 'n_c·m₆',
    -768: 'det A', 156: 'Z_A·N₊', 144: 'N_B6'
}

for d in primes_data:
    det = d['det']
    if det in fw_det_names:
        tag = f" ★{fw[d['p']]}" if d['p'] in fw else ""
        print(f"  p={d['p']:4d} (mod12={d['mod12']:2d}): det = {det:6d} = {fw_det_names[det]}{tag}")

# ═══════════════════════════════════════════════════════════════════
# PART 6: The mod-5 golden split and mod-3 color split
# ═══════════════════════════════════════════════════════════════════

print(f"\n{'─'*72}")
print("  PART 6: Mod-5 (golden) × Mod-3 (color) cross-tabulation")
print(f"{'─'*72}")

print(f"\n  Golden factor presence by (p mod 5) × (p mod 3):")
print(f"  {'':>12} | {'p≡1(3)':>8} {'p≡2(3)':>8}")
print(f"  {'-'*12}-+-{'-'*8}-{'-'*8}")
for m5 in [1, 2, 3, 4]:
    row = f"  p≡{m5}(mod 5) |"
    for m3 in [1, 2]:
        subset = [d for d in primes_data if d['mod5'] == m5 and d['mod3'] == m3]
        golden_count = sum(1 for d in subset if d['golden'])
        total = len(subset)
        rate = golden_count / total if total > 0 else 0
        row += f" {golden_count:2d}/{total:2d}={rate:.0%} "
    print(row)

elapsed = time.time() - start
print(f"\n  Elapsed: {elapsed:.1f}s")
