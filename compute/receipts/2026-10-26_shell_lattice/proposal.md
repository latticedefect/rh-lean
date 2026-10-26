# exp_shell_lattice — proposal (written 2026-10-26 before any computation)

Test of LIVE_PROOF.md §0.4 item 9 / hint H80. Tom, verbatim: "they are different or the same thing seen different?" then
"or the pencil but write the above down in the logs and lets chase/test it".

## Quoted

§0.4 item 9 (LIVE_PROOF.md l.192–208), opening and test clause:
> "**The two shells are one conjugation: the same at the real place, different over ℚ.** ... The run's involution exchanges the
> exponents of e^{−X(ju + m/u)} keeping jm fixed: the swap of the two null coordinates of a split form, the conjugation of ℚ ⊕ ℚ. The
> thesis's involution is the Galois map √5 ↦ −√5 swapping the conjugate norms 6 ± 2√5 with product 16: the conjugation of ℚ(√5). ...
> **Test (the pencil, `compute/`):** derive the edge theta at 167, 1013, 5003 from the quaternion order over the CM(−108) points by
> script 70's method ...; exhibit the split rank-2 sublattice whose norm form is jm (or show there is none); read c₁₁, c₁₄ − c₄₁ and the
> sign of C from it and compare with the measured values; decide whether a (1, 3) shell exists for a lattice reason (if the shells are
> ℤ[ω]-ideal norms it should, at argument 2√3·X with nodes at 2πk/log 3, and it is not seen); and whether κ(p mod 27) is the cubic residue
> symbol of p. If the coefficients come out of the sublattice, the two pictures are one object; if not, they share only the real-place shadow."

H80 (hints register l.848–853):
> "The two shells are one conjugation. The run's (j, m) ↔ (m, j) swap is the conjugation of the split algebra ℚ ⊕ ℚ ...; the thesis's
> √5 ↦ −√5 is the conjugation of ℚ(√5) ... ℚ(√5) ⊗ ℝ = ℝ ⊕ ℝ, so at the real place they are the same involution; over ℚ one is split and
> one is not, and they coincide only at 167 ... Status: **UNTESTED** (the real-place identification is algebra; the lattice origin of the
> shells is the test)."

## The question in my words

The front-law run measured g(u) = θ_S(u) − 6θ_η(u) ≈ u⁻¹ Σ c_jm e^{−X(ju + m/u)}, X = 2π√p/108. Is there a lattice reason for that
form, and what are j and m? If yes, is the u ↦ 1/u swap (j,m) ↔ (m,j) the swap of the two null coordinates of a split rank-2
(signature (1,1)) object built from the quaternion order, and is that the same thing as the Elser–Sloane / Galois swap?

## Identity derived before computing (M1)

Put B = K ⊕ KJ, K = ℚ(μ), μ² = −27 the CM element common to the three CM orders (conjugated into one K), J anticommuting with μ.
Every x in a Hom lattice L_ab = I_a·conj(I_b) splits orthogonally as x = α + β with α = (x + μxμ⁻¹)/2 ∈ K, β = (x − μxμ⁻¹)/2 ∈ KJ;
n(x) = n(α) + n(β) (n = reduced norm / N(L_ab)). For fixed β the α's form a coset c(β) + Λ_ab, Λ_ab = L_ab ∩ K (an R-ideal,
R = ℤ[6ω], disc −108). Partial Poisson summation on Λ_ab only (rank 2, Gram det 27 if the restricted form is primitive of disc −108):

  Σ_{α∈c+Λ} e^{−λu n(α)} = √(p/108)·u⁻¹ Σ_{ξ∈Λ*} e^{2πi⟨ξ,c⟩} e^{−X Q*(ξ)/u},   λ = 2π/√p, X = π√p/54 = 2π√p/108,

with Q* the adjugate (disc −108) form. So, EXACTLY,
  g(u) = Σ_ab η̄_a η_b Σ_{β≠0} e^{−λu n(β)} √(p/108) u⁻¹ Σ_ξ e^{2πi⟨ξ,c(β)⟩} e^{−X Q*(ξ)/u}  (+ the β = 0 part minus 6θ_η, which should be 0),
i.e. g = u⁻¹ Σ_{j,m} c_jm e^{−X(ju + m/u)} with j := 108·n(β)/p and m := Q*(ξ), PROVIDED j comes out integral. Prediction from this
before computing: m ranges over values of disc −108 forms {x²+27y², 4x²±2xy+7y²} = {0,1,4,7,9,13,16,...}; 3 is not a value of any
primitive form of disc −108 (a form [3,b,c] of disc −108 is imprimitive), so no (·,3) shell can occur on the m side; if the j side is
also a disc −108 (or −108·k) lattice, no (3,·) shell either.

## What I will compute (parts)

(1) p = 167, 1013, 5003 in Sage: BrandtModule right ideals, the three CM(−108) cells (optimal embeddings of ℤ[6ω], the recipe of
`build_level.sage`), the 9 Hom lattices L_ab, conjugate the three μ's into one K, decompose each lattice as above, get Λ_ab, the
projected J-lattice π_⊥(L_ab), the cosets c(β), and the exact c_jm as elements of ℚ(ζ₂₇, ζ₃)·√(p/108) (sums of roots of unity).
Check exactly: β = 0 part summed with η equals 6θ_η (coefficients to NMAX); the full theta of each L_ab from the decomposition equals
Sage's theta series; the reconstructed g(u) from the shell sum equals the measured g (fl_common.g_edge on the cached rows) at u in
[1/3, 3] — no fitting.
(2) Exhibit the split sublattice: is the set of (j, m) pairs with nonzero c_jm the image of a rank-2 split form? Say what j and m are
(j = J-plane norm in units p/108, m = dual CM-plane norm) and whether the edge is a theta of a signature-(1,1) form (norm jm).
(3) c₁₁, c₁₄, c₄₁ from the lattice, against measured C = g(1)e^{2X} and Δ = c₁₄ − c₄₁ (5003: −55.9; 10007: −33.1; 20021: −136.5; 50021:
−74.1; 100019: 218.1), and |C|/√(p/108) by p mod 27 (1.58432, 1.14721, 2.38863, 3.5745). Then: is κ a cubic residue symbol, and what
fixes the sign. I will extend to 10007, 20021, 50021, 100019 and the six 29xxx levels if the 5003 build is fast (it was ~10 s at 10007).
(4) (1,3): from the lattice, which (j, m) occur; predict the edge at 5003 from the lattice c_jm alone and compare with fl_odd's
measured g_odd and the full g.
(5) Verdict on Tom's question.

## Pre-registered readings

P1 (decomposition exact): pass if Σ_ab η̄η θ(Λ_ab) = 6θ_η coefficient-wise to NMAX and the shell sum reproduces g(u) on [1/3, 3] to
1e−10 relative at 5003 (float) / exactly at 167 coefficient-wise. Fail: any mismatch beyond rounding.
P2 (split sublattice): pass if the nonzero c_jm sit on (j, m) with j, m values of disc −108 forms and the ι swap is realised by a lattice
map exchanging the J-plane and the dual CM-plane (isometry of (p/108)-scaled J-lattice with the dual CM lattice). Fail: j non-integral or
no such isometry.
P3 (coefficients): pass if |c₁₁|/√(p/108) equals the measured κ to 1e−5 at every level computed, the sign of c₁₁ equals the sign of
measured C at every level, and c₁₄ − c₄₁ agrees with the measured Δ to 1e−2 relative where Δ was measured cleanly (20021, 50021).
Fail: any κ off by > 1e−3 or any sign wrong.
P4 ((1,3)): pass for "no lattice (1,3)" if no (1,3)/(3,1) coefficient can occur (3 not represented) and the lattice-predicted g at 5003
matches measured g with nothing fitted (residual < 1e−6 of g on [1/3,3]).
Refutation of H80's "same object" reading: the shells do not come from a split rank-2 structure in the order (no integral j, or c_jm not
reproduced), or the identification of ι requires the Galois map of ℚ(√5) rather than a lattice swap.

## Data (read only; nothing copied into the repo)

- 167, 1013: /private/tmp/.../scratchpad/exp_sector_split/rows_{167,1013}.npz (S, D, aeta); level_*.npz in exp_hecke_generator.
- 5003, 20021, 50021: /Users/tomblackburn/Developer/new-physics/openai-math/research/sage_2026-10-24/brandt_rows/rows_<p>.npz (read).
- 10007, 100019, 29033, 29123, 29147, 29201, 29231, 29303: /private/tmp/.../scratchpad/exp_front_law/rows_<p>.npz.
- the measured g via exp_front_law/fl_common.py (imported read-only by path), C from tables.md, Δ from odd.log.
Lattices are rebuilt from scratch with Sage (BrandtModule) here. Compute budget about 2 h, ≤ 2 workers (load 26–36 at start).
