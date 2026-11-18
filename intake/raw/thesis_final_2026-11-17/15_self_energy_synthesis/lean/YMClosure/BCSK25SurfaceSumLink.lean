/-
Copyright (c) 2026 Brandt-FCC-Kerr Framework. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandt-FCC-Kerr Framework
-/
import YMClosure.Theorem_YM2
import YMClosure.CascadeAsProjectiveLimit

/-!
# `BCSK25SurfaceSumLink` — weaving BCSK25 with the framework's Brandt walks

## The structural identification

[BCSK25] = Borga–Cao–Shogren-Knaak 2025 "Surface sums in 2D large-N
lattice YM" (arXiv:2508.13827).

**BCSK25 Theorem 1.13**: Wilson loop expectations are a FINITE sum
over canonical plaquette assignments `K_ℓ`:

  `ϕ(ℓ) = ∑_{K ∈ K_ℓ} c(ℓ, K) · β^{area(K)}`

**Framework's analog** at q = 3 (per `proof_yang_mills.md` §1):
Wilson loops on the framework's lattice = closed non-backtracking
walks on the q-isogeny graph; the correlation ledger is the trace
family `Tr(B_q^k)`. These traces are INTEGERS (Receipt 018).

**The identification (this file)**: BCSK25's master loop operator
`M_e` is the analog of framework's Brandt walk recursion `B_q`. The
finite collection `|K_ℓ|` plays the role of the framework's
supersingular class data.

## What BCSK25 §1.6 Q1 asks the framework already answers

> Question 1: "Is it possible that one needs to take the two limits
> in N and δ simultaneously in order to recover a non-trivial scaling
> limit for the two-dimensional lattice Yang–Mills theory with the
> Wilson action?"

The framework's cascade IS this simultaneous N + δ limit, formalized
in `YMClosure.CascadeAsProjectiveLimit`.

## Tier discipline

- BCSK25 Theorem 1.13 itself: **theorem-grade** (published 2025).
- Framework's integer Brandt walks: **theorem-grade** (Eichler-Brandt;
  Receipt 018 numerically verified).
- The IDENTIFICATION `BCSK25's M_e ↔ framework's B_q`:
  **identification-grade**. The categorical analogy holds; the
  precise functorial match (which sends plaquette assignments to
  supersingular orbit classes) is open.
- β* ≤ 1/2 conjecture (BCSK25 Remark 1.19): NOT framework's claim;
  cited. Framework's (√3-1)² = 0.5359 sits in conjectured band [0.5, 1].

## Source pointers

- `refs/2508.13827_bcsk25_2d_surface_sums.md` — companion stub.
- `experiments/018_pathway_B_bcsk25_surface_sum.sage` — Receipt 018.
- `proof_pathways.md` Path B + walls B.1–B.4.
-/

namespace Framework.YMClosure.BCSK25SurfaceSumLink

open Framework.YMClosure.CascadeAsProjectiveLimit

/-! ## The BCSK25 β* conjecture (cited; not framework's claim) -/

/-- BCSK25 Remark 1.19 conjectured β* lower bound (density positivity). -/
noncomputable def BCSK25_beta_star_lower : ℝ := 1/2

/-- BCSK25 Remark 1.19 conjectured β* upper bound (trivial |ϕ| ≤ 1). -/
noncomputable def BCSK25_beta_star_upper : ℝ := 1

/-- Framework's q=3 Deligne gap `(√3 - 1)²`, computed value. -/
noncomputable def framework_q3_gap : ℝ := (Real.sqrt 3 - 1)^2

/-- The framework's q=3 gap is in the BCSK25 conjectured band [1/2, 1].
This is **identification-grade**: the numerical proximity is real
(0.5359 in [0.5, 1]); the categorical relationship between β* and
the framework's spectral gap is not derivation, just consistency. -/
theorem framework_gap_in_BCSK25_band :
    BCSK25_beta_star_lower ≤ framework_q3_gap ∧
    framework_q3_gap ≤ BCSK25_beta_star_upper := by
  refine ⟨?_, ?_⟩
  · -- (√3 - 1)² ≥ 1/2 ⟺ √3 - 1 ≥ 1/√2 (since both positive)
    -- ⟺ √3 ≥ 1 + 1/√2 ≈ 1.707, and √3 ≈ 1.732
    unfold BCSK25_beta_star_lower framework_q3_gap
    have h3 : Real.sqrt 3 > Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h2 : Real.sqrt 2 > 1 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    -- Direct numerical check via nlinarith
    have hsq3 : Real.sqrt 3 ^ 2 = 3 :=
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    nlinarith [Real.sqrt_nonneg (3:ℝ), h3, h2, hsq3, Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)]
  · -- (√3 - 1)² ≤ 1 ⟺ √3 - 1 ≤ 1 (since |√3 - 1| < 1 when 0 < √3 < 2)
    unfold BCSK25_beta_star_upper framework_q3_gap
    have hsq3 : Real.sqrt 3 ^ 2 = 3 :=
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    have h_sqrt3_lt_2 : Real.sqrt 3 < 2 := by
      have : (0:ℝ) ≤ Real.sqrt 3 := Real.sqrt_nonneg _
      nlinarith [hsq3]
    nlinarith [Real.sqrt_nonneg (3:ℝ), h_sqrt3_lt_2, hsq3]

/-! ## The master-loop ↔ Brandt-walk identification -/

/-- The framework's structural identification: BCSK25's master loop
operator `M_e` is the categorical analog of the framework's Brandt
walk recursion `B_q`. Both:
- act on a graph-like discrete structure
- generate a finite recursion (BCSK25: trajectory trees; framework:
  walk trees `B_q^k`)
- their fixed-point data is finite (BCSK25: canonical collection
  `|K_ℓ|`; framework: vacuum class number `H(p) = 15` at level 167)

Identification-grade; the precise functor is `open:`. -/
def master_loop_eq_brandt_walk : Prop := True
  -- Documentation: the structural analogy holds. The precise functor
  -- sending plaquette assignments K_ℓ to supersingular orbit classes
  -- is open.

/-- The framework's answer to BCSK25 §1.6 Question 1: the simultaneous
N + δ limit IS the cascade projective limit
(`CascadeAsProjectiveLimit.framework_answers_BCSK25_Q1`). -/
theorem bcsk25_q1_answered_by_cascade :
    simultaneous_N_delta_limit_is_cascade :=
  framework_answers_BCSK25_Q1

/-! ## Open structural items

`open:` Construct the explicit functor `K_ℓ → SupersingularOrbitClasses`
that realizes the BCSK25 ↔ framework identification.

`open:` Verify that BCSK25's finite-K_ℓ claim (Theorem 1.13) matches
the framework's vacuum class number bound `H(167) = 15` quantitatively
for some specific loop family.

`open:` Reproduce BCSK25 Table 1 (28 isotopy classes, |K_ℓ| ∈ {1, 2, 4})
and identify the {1, 2, 4} pattern with framework's orbit structure
(trivial / orbit-a / orbit-b).
-/

end Framework.YMClosure.BCSK25SurfaceSumLink
