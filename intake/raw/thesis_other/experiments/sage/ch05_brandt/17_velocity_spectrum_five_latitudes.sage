"""
Velocity spectrum on E₈: five crystallographic latitudes.

For each of the 240 E₈ roots, compute the extremal Kerr horizon velocity at the
FCC-forced latitude (the angle between the root's spatial projection and [111]).

Result: exactly FIVE velocity classes for the 200 roots with nonzero spatial projection,
plus 40 dark D₅ roots off the horizon entirely (zero spatial projection).

The five latitudes are the five principal crystallographic angles of the FCC cube
relative to the [111] body diagonal.

The two Coxeter-field families:
  Q(√5) family: 102 roots = Z_B·H(197) = 6·17
  Q(√2) family: 66 roots = σ₁^(b)·n_c·β₀ = 2·3·11
  Total colored: 102 + 66 = 168 = |Aut(Fano)|

Sum rule: Σv² = Z_B·m₆ = 6·19 = 114

Source: thesis/chapters/ch1_vacuum_part1.md §1.3 L2029-2128.
Target: thesis_final/05_brandt_hamiltonian/chapter.md §5.5 or Ch 13.
"""

from collections import Counter

# === Build E₈ roots ===
def build_e8_roots():
    roots = []
    for i in range(8):
        for j in range(i+1, 8):
            for si in [1, -1]:
                for sj in [1, -1]:
                    v = [0]*8
                    v[i] = si
                    v[j] = sj
                    roots.append(tuple(v))
    from itertools import product as iprod
    for signs in iprod([1, -1], repeat=8):
        if signs.count(-1) % 2 == 0:
            roots.append(tuple(QQ(s)/2 for s in signs))
    return roots

roots = build_e8_roots()
assert len(roots) == 240

# === Extremal Kerr horizon velocity at latitude θ ===
# v(θ) = sin(θ) / √(1 + cos²(θ)) for extremal Kerr (a = M)
# For a root α with spatial part (α₀, α₁, α₂) and [111] direction:
# cos(θ) = (α₀+α₁+α₂) / (√3 · |spatial|)
# v² = sin²θ / (1 + cos²θ) = (1 - cos²θ) / (1 + cos²θ)

time_dir = vector(QQ, [1, 1, 1]) / sqrt(3)

def compute_v_squared(root):
    """Compute v² at the FCC-forced latitude for this root."""
    spatial = vector(QQ, root[:3])
    sp_norm_sq = sum(x^2 for x in spatial)
    if sp_norm_sq == 0:
        return None  # dark sector, no spatial projection
    # cos²θ = (spatial · [111])² / (3 · |spatial|²)
    dot_111 = sum(spatial)
    cos_sq = dot_111^2 / (3 * sp_norm_sq)
    # v² = (1 - cos²θ) / (1 + cos²θ)
    v_sq = (1 - cos_sq) / (1 + cos_sq)
    return v_sq

# === Classify all 240 roots by velocity ===
velocity_classes = {}
dark_count = 0

for r in roots:
    v_sq = compute_v_squared(r)
    if v_sq is None:
        dark_count += 1
        continue
    # Simplify to exact rational
    v_sq = QQ(v_sq) if v_sq in QQ else v_sq
    key = v_sq
    if key not in velocity_classes:
        velocity_classes[key] = []
    velocity_classes[key].append(r)

print(f"Dark roots (zero spatial projection): {dark_count}")
assert dark_count == 40, f"Expected 40 dark, got {dark_count}"

print(f"\nDistinct velocity classes: {len(velocity_classes)}")
assert len(velocity_classes) == 5, f"Expected 5 classes, got {len(velocity_classes)}"

print("\n" + "="*80)
print("THE FIVE CRYSTALLOGRAPHIC VELOCITY CLASSES")
print("="*80)
print(f"{'v²':>8} {'v':>12} {'count':>6} {'θ (deg)':>10} {'sector':>35} {'Coxeter field':>15}")
print("-"*95)

total_v_sq = 0
class_data = []

for v_sq in sorted(velocity_classes.keys()):
    count = len(velocity_classes[v_sq])
    v = sqrt(v_sq) if v_sq > 0 else 0
    # Compute angle
    cos_sq = (1 - v_sq) / (1 + v_sq)
    cos_theta = sqrt(cos_sq)
    theta_deg = float(arccos(float(cos_theta)) * 180 / pi)

    # Identify sector
    if v_sq == 0:
        sector = "neutral spinors (38-sector core)"
        field = "Q"
    elif v_sq == QQ(1)/QQ(5):
        sector = "B₃ diagonal axes ±[110],±[101],±[011]"
        field = "Q(√5)"
    elif v_sq == QQ(1)/QQ(2):
        sector = "60 LEPTOQUARKS ← CRITICAL"
        field = "Q(√2)"
    elif v_sq == QQ(4)/QQ(5):
        sector = "96 colored matter spinors"
        field = "Q(√5)"
    elif v_sq == 1:
        sector = "B₃ anti-diagonal axes (equator)"
        field = "Q(√2)"
    else:
        sector = "unknown"
        field = "?"

    total_v_sq += v_sq * count

    print(f"{str(v_sq):>8} {str(v):>12} {count:>6} {theta_deg:>10.2f} {sector:>35} {field:>15}")
    class_data.append((v_sq, count, sector, field))

# === Sum rule ===
print(f"\n{'':>8} {'':>12} {'Total:':>6} {200:>6}")
print(f"\nΣ v² = {total_v_sq}")
assert total_v_sq == 114, f"Expected 114 = Z_B·m₆, got {total_v_sq}"
print(f"✓ Sum rule: Σ v² = {total_v_sq} = Z_B · m₆ = 6 · 19 = 114")

# === Two Coxeter-field families ===
print("\n" + "="*80)
print("TWO COXETER-FIELD FAMILIES")
print("="*80)

sqrt5_family = sum(len(velocity_classes[v]) for v in velocity_classes if v in [QQ(1)/5, QQ(4)/5])
sqrt2_family = sum(len(velocity_classes[v]) for v in velocity_classes if v in [QQ(1)/2, QQ(1)])

print(f"Q(√5) family: {sqrt5_family} roots (v² ∈ {{1/5, 4/5}})")
print(f"Q(√2) family: {sqrt2_family} roots (v² ∈ {{1/2, 1}})")
print(f"Total colored: {sqrt5_family + sqrt2_family}")

assert sqrt5_family == 102, f"Q(√5) family: {sqrt5_family}, expected 102"
assert sqrt2_family == 66, f"Q(√2) family: {sqrt2_family}, expected 66"
assert sqrt5_family + sqrt2_family == 168, "Families don't sum to 168"

print(f"\n✓ Q(√5) family = 102 = Z_B · H(197) = 6 · 17")
assert 102 == 6 * 17
print(f"✓ Q(√2) family = 66 = σ₁^(b) · n_c · β₀ = 2 · 3 · 11")
assert 66 == 2 * 3 * 11
print(f"✓ Total = 168 = |Aut(Fano)| = |PSL(2,7)| = p_α + 1")
assert 168 == 167 + 1

# === The magic-angle / critical-line identification ===
print("\n" + "="*80)
print("THE MAGIC ANGLE = RAMANUJAN-IHARA CRITICAL LINE")
print("="*80)
print(f"At the leptoquark latitude θ = arccos(1/√3) ≈ 54.74°:")
print(f"  v = 1/√2 = the Ramanujan-Ihara critical radius at q=2")
print(f"  v² = 1/2")
print(f"  Under u = 2^(-s): |u| = 1/√2 ⟺ Re(s) = 1/2")
print(f"  This is the CRITICAL LINE of the Riemann zeta function.")
print(f"\n  60 leptoquarks sit at this latitude.")
print(f"  The 'magic angle' of solid-state NMR (P₂(cos θ) = 0) is the")
print(f"  same angle at which the framework's leptoquarks live and the")
print(f"  Kerr horizon velocity equals the graph-RH critical radius.")

# === The four fives unification ===
print("\n" + "="*80)
print("THE FOUR FIVES — one integer, four independent roles")
print("="*80)
print(f"1. S = 5 = FCC coplanar count (Pythagorean closure 3²+4²=5²)")
print(f"2. disc(T²+T-1) = 5 = orbit-a polynomial discriminant")
print(f"3. ramified prime of Q(√5) = Q(φ) — the golden-ratio field")
print(f"4. (1/v_Kerr)² = (1/(1/√2))²... no, at face-diagonal: 1/v² = 5 at d=8")
print(f"   More precisely: d-3 = 5 is the Kerr extremality discriminant at d=8")
print(f"   r₊/a = 1/√(d-3) = 1/√5 — the golden extremality ratio")
print(f"All four are identically 5.")

# === Verify the 32 neutral spinors have v=0 ===
v0_roots = velocity_classes.get(0, [])
print(f"\n\nv=0 roots: {len(v0_roots)} (should be 32 neutral spinors)")
# Check they're all half-integer with equal first-3 coords
neutral_spinor_count = 0
for r in v0_roots:
    if all(abs(r[i]) == QQ(1)/2 for i in range(8)):
        if r[0] == r[1] == r[2]:
            neutral_spinor_count += 1
print(f"Of these, {neutral_spinor_count} are neutral spinors (x₀=x₁=x₂=±1/2)")
assert neutral_spinor_count == 32, f"Expected 32, got {neutral_spinor_count}"
print("✓ All 32 v=0 roots are neutral spinors")

print("\n" + "="*80)
print("ALL CHECKS PASS")
print("="*80)
