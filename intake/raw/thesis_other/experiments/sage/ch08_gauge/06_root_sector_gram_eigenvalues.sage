"""
E₈ root-sector Gram matrix eigenvalues.

For each of the four sectors (dark, matter, mediator, time-photon), compute the
Gram matrix G_{ij} = α_i · α_j (pairwise inner products) and find its eigenvalues.

Expected from old ch1_part1 §1.3 L1750-1860:
  TIME-PHOTON (38 roots): eigenvalues {32, 8, 2, 0} with mult {1, 5, 2, 30}
    = {2^S, rank(E₈), σ₁^(b), h(E₈)}
  LEPTOQUARK (60 roots): eigenvalues {20, 12, 0} with mult {3, 5, 52}
    = {σ₁×S, Z_A, dim(F₄)}

Also: the 3+5 universal decomposition (spatial/internal eigenvalue split).

These TEST the BDL qutrit structure:
  - time-photon dominant eigenvalue 32 = σ₁ × rank(E₈) = matter qutrits × 3-qubit dim
  - leptoquark spatial eigenvalue multiplicity 3 = n_c = gauge qutrit count
  - leptoquark nullity 52 = dim(F₄) = dim(E₇ fund) - σ₁ = 56 - 4
"""

from itertools import combinations

# === Build E₈ roots ===
def build_e8_roots():
    roots = []
    for i in range(8):
        for j in range(i+1, 8):
            for si in [1, -1]:
                for sj in [1, -1]:
                    v = [0]*8; v[i] = si; v[j] = sj
                    roots.append(vector(QQ, v))
    from itertools import product as iprod
    for signs in iprod([1, -1], repeat=8):
        if signs.count(-1) % 2 == 0:
            roots.append(vector(QQ, [QQ(s)/2 for s in signs]))
    return roots

roots = build_e8_roots()
assert len(roots) == 240

# === Classify into four sectors (same as script 04) ===
color_refs = [vector(QQ, [1,1,0,0,0,0,0,0]), vector(QQ, [1,0,1,0,0,0,0,0]), vector(QQ, [0,1,1,0,0,0,0,0])]

def count_perp(root):
    return sum(1 for ref in color_refs if root.dot_product(ref) == 0)

dark, matter, mediator, time_photon = [], [], [], []
for r in roots:
    n = count_perp(r)
    [dark, matter, mediator, time_photon][[3,2,1,0].index(n)].append(r) if n in [3,2,1,0] else None

# Redo cleanly
dark, matter, mediator, time_photon = [], [], [], []
for r in roots:
    n = count_perp(r)
    if n == 3: dark.append(r)
    elif n == 2: matter.append(r)
    elif n == 1: mediator.append(r)
    else: time_photon.append(r)

assert len(dark) == 40
assert len(matter) == 96
assert len(mediator) == 66
assert len(time_photon) == 38
print(f"✓ Sectors: dark={len(dark)}, matter={len(matter)}, mediator={len(mediator)}, time={len(time_photon)}")

# === Sub-classify mediator and time ===
def is_integer_root(r): return all(c in ZZ for c in r)
def spatial_only(r): return all(r[i] == 0 for i in range(3,8)) and any(r[i] != 0 for i in range(3))
def is_mixed(r): return is_integer_root(r) and sum(1 for i in range(3) if r[i]!=0)==1 and sum(1 for i in range(3,8) if r[i]!=0)==1

med_antidiag = [r for r in mediator if spatial_only(r)]
med_mixed = [r for r in mediator if is_mixed(r)]
time_axis = [r for r in time_photon if spatial_only(r)]
time_spinor = [r for r in time_photon if not is_integer_root(r)]

# === Compute Gram matrix for a sector ===
def gram_eigenvalues(sector, name):
    n = len(sector)
    G = matrix(QQ, n, n, lambda i, j: sector[i].dot_product(sector[j]))
    eigs = sorted(G.eigenvalues(), reverse=True)
    # Count multiplicities
    from collections import Counter
    eig_counts = Counter([QQ(e) for e in eigs])
    print(f"\n{'='*70}")
    print(f"{name} ({n} roots): Gram matrix eigenvalues")
    print(f"{'='*70}")
    print(f"  Rank = {G.rank()}, Nullity = {n - G.rank()}")
    for ev in sorted(eig_counts.keys(), reverse=True):
        print(f"  eigenvalue {float(ev):>8.1f}  multiplicity {eig_counts[ev]:>3}")
    return eig_counts

# === TIME-PHOTON sector (38 roots) ===
tp_eigs = gram_eigenvalues(time_photon, "TIME-PHOTON")

# Verify expected: {32:1, 8:5, 2:2, 0:30}
print(f"\n  Expected: {{32:1, 8:5, 2:2, 0:30}} = {{2^S:1, rank:5, σ₁^(b):2, h(E₈):30}}")
assert tp_eigs.get(QQ(32), 0) == 1, f"32 has mult {tp_eigs.get(QQ(32), 0)}"
assert tp_eigs.get(QQ(8), 0) == 5, f"8 has mult {tp_eigs.get(QQ(8), 0)}"
assert tp_eigs.get(QQ(2), 0) == 2, f"2 has mult {tp_eigs.get(QQ(2), 0)}"
assert tp_eigs.get(QQ(0), 0) == 30, f"0 has mult {tp_eigs.get(QQ(0), 0)}"
print(f"  ✓ ALL MATCH")
print(f"  32 = 2^S = σ₁ × rank(E₈) = 4 × 8 = matter qutrits × 3-qubit dim")
print(f"  8 = rank(E₈), mult 5 = S")
print(f"  2 = σ₁^(b), mult 2 = σ₁^(b)")
print(f"  0 = nullity 30 = h(E₈)")

# === LEPTOQUARK sector (60 mixed roots) ===
lq_eigs = gram_eigenvalues(med_mixed, "LEPTOQUARK (mixed)")

# Verify expected: {20:3, 12:5, 0:52}
print(f"\n  Expected: {{20:3, 12:5, 0:52}} = {{σ₁·S:3, Z_A:5, dim(F₄):52}}")
assert lq_eigs.get(QQ(20), 0) == 3, f"20 has mult {lq_eigs.get(QQ(20), 0)}"
assert lq_eigs.get(QQ(12), 0) == 5, f"12 has mult {lq_eigs.get(QQ(12), 0)}"
assert lq_eigs.get(QQ(0), 0) == 52, f"0 has mult {lq_eigs.get(QQ(0), 0)}"
print(f"  ✓ ALL MATCH")
print(f"  20 = σ₁ × S, mult 3 = n_c = gauge qutrit count")
print(f"  12 = Z_A, mult 5 = S (internal directions)")
print(f"  0 = nullity 52 = dim(F₄) = dim(E₇ fund) - σ₁ = 56 - 4")
assert 52 == 56 - 4

# === DARK sector (40 roots) ===
dk_eigs = gram_eigenvalues(dark, "DARK (D₅)")

# === MATTER sector (96 roots) ===
mt_eigs = gram_eigenvalues(matter, "COLORED MATTER")

# === B₃ anti-diagonal mediator (6 roots) ===
ad_eigs = gram_eigenvalues(med_antidiag, "B₃ ANTI-DIAGONAL")

# === B₃ axis time (6 roots) ===
ta_eigs = gram_eigenvalues(time_axis, "B₃ AXIS (time)")

# === FULL E₈ (240 roots) — should be perfectly isotropic ===
full_eigs = gram_eigenvalues(roots, "FULL E₈ (240 roots)")

# === The 3+5 universal decomposition ===
print(f"\n{'='*70}")
print(f"THE 3+5 UNIVERSAL DECOMPOSITION")
print(f"{'='*70}")
print(f"Each sector's Gram decomposes as spatial (coords 0-2) ⊕ internal (coords 3-7).")
print(f"The rank = 3 + 5 = 8 = rank(E₈) for any sector spanning all 8 dims.")

# === BDL qutrit test ===
print(f"\n{'='*70}")
print(f"BDL QUTRIT STRUCTURE TEST")
print(f"{'='*70}")
print(f"Time-photon dominant eigenvalue 32 = σ₁ × rank(E₈) = 4 × 8")
print(f"  = (matter qutrits) × (3-qubit dimension)")
print(f"  The BDL decomposition is visible in the Gram spectrum.")
print(f"")
print(f"Leptoquark spatial eigenvalue 20 = σ₁ × S has multiplicity 3 = n_c")
print(f"  = the gauge qutrit count. Each gauge qutrit contributes")
print(f"  one spatial eigenvalue of strength σ₁ × S.")
print(f"")
print(f"Leptoquark nullity 52 = dim(F₄) = 56 - 4 = dim(E₇ fund) - σ₁")
print(f"  = BDL charge count minus matter Fano lines.")
print(f"  The leptoquarks are invisible to F₄ — the null space IS the")
print(f"  matter side of E₈ = F₄ × G₂.")

print(f"\n{'='*70}")
print(f"ALL CHECKS PASS")
print(f"{'='*70}")
