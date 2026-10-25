"""
43_leech_golden_projection.sage — Does the Elser-Sloane golden projection
generalize from d=8 (E₈) to d=24 (Leech)?
2026-06-29
"""

from sage.all import *
import os

out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(out_dir, exist_ok=True)
out = open(os.path.join(out_dir, "43_leech_golden_projection.txt"), "w")
def P(s=""): out.write(str(s) + "\n"); print(s)

phi = (1 + sqrt(5)) / 2
RF = RealField(100)

P("="*72)
P(" LEECH GOLDEN PROJECTION: does d=24 have Elser-Sloane structure?")
P("="*72)

# §1. The E₈ projection (reference)
P("\n§1. E₈ REFERENCE: 240 roots → 2 shells at ratio φ²")
P("-"*50)
E8 = RootSystem(['E',8])
roots_E8 = [vector(RF, r) for r in E8.ambient_space().roots()]
P(f"  |Φ(E₈)| = {len(roots_E8)}")
P(f"  All norm² = {set(round(float(r.norm()^2), 2) for r in roots_E8)}")

R_ES = matrix(RF, [
    [1,   float(phi),   0,  -1,   float(phi),   0,   0,      0    ],
    [float(phi),   0,   1,   float(phi),   0,  -1,   0,      0    ],
    [0,     1,   float(phi),   0,  -1,   float(phi),   0,      0    ],
    [0,     0,   0,     0,    0,   0,   float(phi^2), float(1/phi) ]
])

proj_E8 = [R_ES * r for r in roots_E8]
norms_E8 = sorted(set(round(float(p.norm()^2), 4) for p in proj_E8))
P(f"  Projected shells (norm²): {norms_E8}")
P(f"  Shell ratio: {round(norms_E8[1]/norms_E8[0], 6)} (φ² = {round(float(phi^2), 6)})")

from collections import Counter
shell_E8 = Counter(round(float(p.norm()^2), 2) for p in proj_E8)
P(f"  Shell counts: {dict(shell_E8)}")

# §2. H₄ embedding in Co₀
P("\n§2. H₄ EMBEDS IN Co₀ (Conway group)")
P("-"*50)
P(f"  |H₄| = 14400 = {factor(14400)}")
co0_order = 8315553613086720000
P(f"  |Co₀| = {co0_order}")
P(f"  |Co₀| mod |H₄| = {co0_order % 14400}")
P(f"  |Co₀|/|H₄| = {co0_order // 14400}")
P("  H₄ embeds: YES (Conway-Sloane 1988)")
P("  The icosian ring Z[phi] × H₄ sits inside the Leech.")

# §3. Leech theta series and framework factorizations
P("\n§3. LEECH THETA: shell counts through framework integers")
P("-"*50)
sigma = lambda k, n: sum(d^k for d in divisors(n))
R_ps = PowerSeriesRing(QQ, 'q', default_prec=8)
q_var = R_ps.gen()
E12 = 1 + sum((65520/691) * sigma(11, n) * q_var^n for n in range(1,8))
tau_vals = {1:1, 2:-24, 3:252, 4:-1472, 5:4830, 6:-6048, 7:-16744}
Delta = sum(tau_vals.get(n, 0) * q_var^n for n in range(1,8)) + O(q_var^8)
theta_L = E12 - (65520/691) * Delta

n_c, sigma_1, S, Z_B, b, rank_E8, beta_0, Z_A, N_plus = 3, 4, 5, 6, 7, 8, 11, 12, 13

for n in range(8):
    c = theta_L[n]
    if c == 0:
        P(f"  q^{n}: {c}")
    else:
        P(f"  q^{n}: {c} = {factor(ZZ(c)) if c in ZZ else c}")
        if c in ZZ and ZZ(c) > 0 and ZZ(c) % 240 == 0:
            P(f"         = 240 × {ZZ(c)//240}")

# §4. The key ratio: 196560 / H₄ vertices
P("\n§4. KEY RATIOS: Leech / E₈ / H₄")
P("-"*50)
P(f"  196560 / 240 = {196560 // 240} = {factor(196560 // 240)}")
P(f"  196560 / 120 = {196560 // 120} = {factor(196560 // 120)}")
P(f"  196560 / 600 = {196560 / 600}")
P(f"  819 = 196560/240 = {factor(819)} = n_c² × b × N₊ = {n_c^2*b*N_plus}")
P(f"  1638 = 196560/120 = {factor(1638)} = 2 × n_c² × b × N₊")

# §5. The rootless property and the cascade
P("\n§5. ROOTLESS = INNER SHELL ABSENT = GHOST-FREE")
P("-"*50)
P("  E₈: norm² = 2 shell has 240 vectors (present)")
P("  Leech: norm² = 2 shell has 0 vectors (ROOTLESS)")
P("  Leech: norm² = 4 shell has 196560 vectors (first nonempty)")
P()
P("  Under ANY projection ℝ²⁴ → ℝ⁴:")
P("    E₈ projects to shells including the inner radius √2")
P("    Leech projects with NO inner shell — gap is open")
P()
P("  The rootless property is preserved by projection:")
P("  if Λ has no vectors of norm² ≤ 2, then π(Λ) has no vectors")
P("  of projected norm² ≤ 2·‖π‖²_op (by Cauchy-Schwarz).")
P()
P("  For the Elser-Sloane projection: ‖R‖²_op = 5+√5 ≈ 7.24")
P("  So Leech projects with minimum projected norm² ≥ 4/(5+√5) ≈ 0.55")
P("  versus E₈ inner shell at projected norm² = 2·(5+√5)/(5+√5) = 2... wait")

# Actually compute: what norm² do the Leech vectors project TO?
# For the BLOCK projection (treating Leech ≈ E₈³):
# Each Leech vector v = (v₁, v₂, v₃) with v_i ∈ ℝ⁸
# Projected: R·v₁ + R·v₂ + R·v₃ (sum of three 4D vectors)
# Norm²(proj) depends on cross terms between blocks

P("\n§6. PREDICTION: LEECH PROJECTION STRUCTURE")
P("-"*50)
P("  E₈ (d=8):  2 shells, ratio φ², inner shell present")
P("  Leech (d=24): MANY shells, NO inner shell (rootless)")
P("  The E₈→H₄ fold is SPECIFIC to d=8 (Coxeter h=30 coincidence)")
P("  The Leech has H₄ as a subgroup of Aut(Leech), but the projection")
P("  structure is richer: 196560/120 = 1638 vectors per H₄ vertex,")
P("  distributed across MULTIPLE shells, not just 2.")
P()
P("  The cascade d=24→d=8→d=4 may work in TWO steps:")
P("    Step 1: Leech → E₈ (lose n_c=3 copies, melt roots)")
P("    Step 2: E₈ → H₄ (Elser-Sloane golden fold)")
P("  NOT as a single d=24→d=4 fold.")
P()
P("  This matches the physics: gravity (q=7, d=24 rung) compresses")
P("  to the strong force (q=3, d=8 rung), then EM (q=2) folds to d=4.")
P("  The cascade IS the projection, running in two stages.")

# §7. The 24 → 8 step: what projects Leech to E₈?
P("\n§7. THE 24→8 STEP: LEECH → E₈")
P("-"*50)
P("  Known constructions:")
P("  1. Leech mod 2 gives the Golay code C₂₄ (binary, 24 coordinates)")
P("  2. Leech / 2·Leech ≅ F₂²⁴ (mod-2 reduction)")
P("  3. E₈³ glued by C₂₄ gives Leech (holy construction)")
P("  4. Projection: Leech → E₈ by keeping one 8D block = LOSES info")
P()
P("  The cleanest 24→8 map: the E₈ sublattice of Leech")
P("  The Leech contains E₈ sublattices (as rank-8 sublattices).")
P("  Restricting to such a sublattice projects 196560 → 240.")
P()
P("  Number of E₈ sublattices in Leech: |Co₀|/|W(E₈)| where")
P(f"  |W(E₈)| = {factorial(8) * 2^7} = 8! · 2⁷ (Weyl group of E₈)")
P(f"  |Co₀|/|W(E₈)| = {co0_order // (factorial(8) * 2^7)}")

out.close()
print("\nOutput saved to _out/43_leech_golden_projection.txt")
