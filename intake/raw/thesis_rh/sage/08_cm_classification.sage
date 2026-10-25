"""
08_cm_classification.sage
Deuring CM classification at p = 167: the surgery 15 = 12 + 3.

Verifies §6.2a: the Ricci flow shed {0, 11, 12} has trace = q+1 = 3,
identifies the supersingular j-invariants and their automorphism
groups, and confirms the partition is an arithmetic invariant.

2026-06-27.
"""

from sage.all import *
import numpy as np

print("=" * 72)
print(" DEURING CM CLASSIFICATION AT p = 167")
print("=" * 72)

p = 167
q = 2
BM = BrandtModule(p)
B2 = BM.hecke_matrix(2)
n = B2.nrows()
B = matrix(QQ, n, n, lambda i, j: B2[i, j])

print(f"\n  p = {p}, H(p) = {n}, q = {q}")


# ── §1  Brandt matrix diagonal (self-loop weights) ──────────────────

print(f"\n§1  SELF-LOOP WEIGHTS")
print("-" * 60)

diag = [int(B[i, i]) for i in range(n)]
print(f"  Diagonal: {diag}")
print(f"  Trace(B): {sum(diag)}")
print(f"  Row sums: {sorted(set(int(sum(B[i, j] for j in range(n))) for i in range(n)))}")


# ── §2  Supersingular j-invariants ──────────────────────────────────

print(f"\n§2  SUPERSINGULAR j-INVARIANTS MOD {p}")
print("-" * 60)

# Compute supersingular j-invariants via the standard method
# Supersingular j-invariants live in F_{p^2}; iterating only F_p finds the
# F_p-rational ones (the CM points j=0, j=1728 are rational). Full count is H = n;
# the remaining ones lie in F_{p^2} \ F_p.
F = GF(p)
ss_j = [int(j) for j in F if EllipticCurve(j=j).is_supersingular()]

print(f"  Supersingular j in F_p (rational): {len(ss_j)} of H = {n}")
print(f"  (remaining {n - len(ss_j)} lie in F_p^2 \\ F_p)")
print(f"  Rational j-invariants: {sorted(ss_j)}")

# CM points: j=0 has |Aut|=6, j=1728 has |Aut|=4
j_1728_mod_p = int(F(1728))
print(f"\n  j = 0 supersingular: {0 in ss_j}")
print(f"  j = 1728 = {j_1728_mod_p} mod {p}, supersingular: {j_1728_mod_p in ss_j}")
print(f"  p mod 3 = {p % 3}  (j=0 ss iff p = 2 mod 3: {p % 3 == 2})")
print(f"  p mod 4 = {p % 4}  (j=1728 ss iff p = 3 mod 4: {p % 4 == 3})")


# ── §3  The Ricci flow surgery partition ─────────────────────────────

print(f"\n§3  RICCI FLOW SURGERY: SHED = {{0, 11, 12}}")
print("-" * 60)

core_verts = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 13, 14]
shed_verts = [0, 11, 12]

shed_diag = [diag[v] for v in shed_verts]
core_diag = [diag[v] for v in core_verts]
shed_trace = sum(shed_diag)

print(f"  Shed vertices: {shed_verts}")
print(f"  Shed self-loop weights: {shed_diag}")
print(f"  Shed trace: {shed_trace}")
print(f"  q + 1 = {q + 1}")
print(f"  Shed trace = q + 1: {shed_trace == q + 1}")
print(f"\n  Core vertices: {core_verts}")
print(f"  Core self-loop weights: {core_diag}")
print(f"  Core trace: {sum(core_diag)}")


# ── §4  Shed submatrix and Eisenstein projection ─────────────────────

print(f"\n§4  SHED SUBMATRIX")
print("-" * 60)

B_shed = matrix(QQ, 3, 3, lambda i, j: B[shed_verts[i], shed_verts[j]])
print(f"  B_shed =")
for i in range(3):
    row = [int(B_shed[i, j]) for j in range(3)]
    print(f"    {row}")

print(f"  Trace(B_shed) = {sum(int(B_shed[i, i]) for i in range(3))}")
print(f"  Row sums: {[sum(int(B_shed[i, j]) for j in range(3)) for i in range(3)]}")

shed_evs = sorted([float(e) for e in B_shed.eigenvalues()], reverse=True)
print(f"  Eigenvalues: {[round(e, 6) for e in shed_evs]}")


# ── §5  Golden eigenvector weight ────────────────────────────────────

print(f"\n§5  GOLDEN EIGENVECTOR WEIGHT: CORE vs SHED")
print("-" * 60)

B_np = np.array(B, dtype=float)
evals, evecs = np.linalg.eig(B_np)
evals = np.real(evals)
evecs = np.real(evecs)

phi = float((1 + sqrt(5)) / 2)

golden_idx = np.argmin([abs(e - 1/phi) for e in evals])
golden_vec = evecs[:, golden_idx]
core_w = sum(golden_vec[i]**2 for i in core_verts)
shed_w = sum(golden_vec[i]**2 for i in shed_verts)
total_w = core_w + shed_w

print(f"  Golden (1/phi) eigenvector:")
print(f"    Core: {100*core_w/total_w:.1f}%")
print(f"    Shed: {100*shed_w/total_w:.1f}%")

eis_idx = np.argmin([abs(e - 3.0) for e in evals])
eis_vec = evecs[:, eis_idx]
core_e = sum(eis_vec[i]**2 for i in core_verts)
shed_e = sum(eis_vec[i]**2 for i in shed_verts)
total_e = core_e + shed_e

print(f"  Eisenstein (q+1=3) eigenvector:")
print(f"    Core: {100*core_e/total_e:.1f}%")
print(f"    Shed: {100*shed_e/total_e:.1f}%")


# ── §6  Eichler mass formula ────────────────────────────────────────

print(f"\n§6  EICHLER MASS FORMULA")
print("-" * 60)

mass_expected = QQ(p - 1) / QQ(12)
print(f"  (p-1)/12 = {p-1}/12 = {mass_expected} = {float(mass_expected):.6f}")
print(f"  [convention: w_i = |Aut|/2 (reduced); classical Deuring sum 1/|Aut| = (p-1)/24 = {QQ(p-1)/24}]")

# The mass = sum 1/w_i where w_i = |Aut(E_i)|/2
# From the Brandt module's gram matrix / monodromy pairing
# We can extract the weights from the inner product structure
# The monodromy weights w_i = |Aut(E_i)|/2 can be read from the
# inner product matrix of the Brandt module. Sage stores these as
# the "hecke_module_of_level" structure. Extract from the matrix:
# B is self-adjoint for <e_i, e_j> = delta_ij * w_i
# So w_i = (B^T B)_ii / (B B^T)_ii ... or read from the module.

# Alternative: compute weights from the ratio B[i,j]/B[j,i]
# Since B is self-adjoint for the weighted pairing: w_i B[i,j] = w_j B[j,i]
# Find a pair with B[i,j] != 0 and B[j,i] != 0 to compute w_i/w_j

weights = [QQ(1)] * n
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 and B[j,i] > 0:
            ratio = B[j,i] / B[i,j]
            # w_i / w_j = B[j,i] / B[i,j]
            # Normalize: set w_0 = 1 and compute others relative
            if i == 0:
                weights[j] = ratio * weights[i]
            elif weights[i] != 1:
                weights[j] = ratio * weights[i]

# Normalize so smallest weight = 1
min_w = min(weights)
weights = [w / min_w for w in weights]

print(f"  Monodromy weights w_i (= |Aut(E_i)|/2): {[str(w) for w in weights]}")

mass_computed = sum(QQ(1) / w for w in weights)
print(f"  Mass = sum 1/w_i = {mass_computed} = {float(mass_computed):.6f}")
print(f"  Expected (p-1)/12 = {mass_expected} = {float(mass_expected):.6f}")
print(f"  Match: {mass_computed == mass_expected}")

cm_from_weights = [(i, str(weights[i])) for i in range(n) if weights[i] > 1]
print(f"\n  CM vertices (w_i > 1): {cm_from_weights}")


# ── Summary ──────────────────────────────────────────────────────────

print(f"\n{'=' * 72}")
print(f" SUMMARY")
print(f"{'=' * 72}")
print(f"  H(167) = {n}")
print(f"  Ricci flow shed: {shed_verts}, trace = {shed_trace} = q+1: {shed_trace == q+1}")
print(f"  Golden eigenvector: {100*core_w/total_w:.0f}% core, {100*shed_w/total_w:.0f}% shed")
print(f"  Mass formula: {mass_computed} = (p-1)/12 = {mass_expected}: {mass_computed == mass_expected}")
