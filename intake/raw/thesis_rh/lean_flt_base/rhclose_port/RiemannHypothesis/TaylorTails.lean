/-
# TaylorTails — the cosine and hyperbolic-cosine Taylor tails, bounded by twice the first
# omitted term

2026-09-01 (`proof.md` 2026-09-01t, brick (A) of the band reduction). For the finite
certificate of `StabilityBand.HeadCertificate` the tail of a window orthogonal to the even
polynomials of degree `< 2J` is controlled through the Taylor polynomials of `cos(τw)` and
`cosh(w/2)`, which lie in that space. This file proves the two elementary bounds

    |cos z − Σ_{k<J} (−1)^k z^{2k}/(2k)!| ≤ 2 z^{2J}/(2J)!,
    0 ≤ cosh z − Σ_{k<J} z^{2k}/(2k)!   ≤ 2 z^{2J}/(2J)!,

valid whenever `z² ≤ (2J+1)(2J+2)/2` (geometric domination of the tail by ratio ½). No
derivatives, no Lagrange remainder: the power series (`Real.hasSum_cos`,
`Real.hasSum_cosh`), the shift `Summable.sum_add_tsum_nat_add`, a termwise induction, and
the geometric series.

**REBUILD RULE (verbatim).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already
contains or has REDUCED what you are about to build. Before any build,
derivation, or agent dispatch: (1) search the corpus under MATHEMATICAL
names (not our project names — the nomenclature differs); (2) name the
corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims
require an exhaustive SHOWN search (terms listed).

**The search run (terms shown).** Mathlib: `Real.cos_bound` / `Complex.cos_bound`
(only the `n = 2` instance, `|x| ≤ 1`), `Complex.exp_bound` (`‖x‖ ≤ 1` only),
`taylor_mean_remainder_bound` (needs iterated derivatives of `cos`, absent as a
closed form) — none gives the large-argument, all-orders bound needed here;
`Real.hasSum_cos`, `Real.hasSum_cosh` (`Trigonometric/Series.lean`) are the
inputs used. Corpus: `SpherePacking/` has `PolyFourierCoeffBound.lean`
(explicit-constant remainders for q-series, a different object). Confirmed
absence, terms shown.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecificLimits.Basic

namespace RiemannHypothesis.TaylorTails

open Finset
open scoped Nat

/-- `Σ_{k<J} (−1)^k z^{2k}/(2k)!` — the degree-`2J−2` Taylor polynomial of `cos`. -/
noncomputable def cosPartial (J : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range J, (-1 : ℝ) ^ k * z ^ (2 * k) / ((2 * k)! : ℝ)

/-- `Σ_{k<J} z^{2k}/(2k)!` — the degree-`2J−2` Taylor polynomial of `cosh`. -/
noncomputable def coshPartial (J : ℕ) (z : ℝ) : ℝ :=
  ∑ k ∈ range J, z ^ (2 * k) / ((2 * k)! : ℝ)

/-- **Termwise geometric domination** of the tail: for `z² ≤ (2J+1)(2J+2)/2`,
`z^{2(J+m)}/(2(J+m))! ≤ z^{2J}/(2J)! · (½)^m`. -/
theorem term_le_geom (z : ℝ) (J : ℕ) (hz : z ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2)
    (m : ℕ) :
    z ^ (2 * (J + m)) / ((2 * (J + m))! : ℝ)
      ≤ z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfac : ((2 * (J + (m + 1)))! : ℝ)
        = ((2 * (J + m) + 2 : ℝ) * (2 * (J + m) + 1 : ℝ)) * ((2 * (J + m))! : ℝ) := by
      rw [show 2 * (J + (m + 1)) = 2 * (J + m) + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      ring
    have hpow : z ^ (2 * (J + (m + 1))) = z ^ (2 * (J + m)) * z ^ 2 := by
      rw [show 2 * (J + (m + 1)) = 2 * (J + m) + 2 by ring, pow_add]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have hz' : z ^ 2 ≤ ((2 * (J + m) + 2 : ℝ) * (2 * (J + m) + 1 : ℝ)) / 2 := by
      refine le_trans hz ?_
      nlinarith
    have hpos : (0 : ℝ) < (2 * (J + m) + 2 : ℝ) * (2 * (J + m) + 1 : ℝ) := by positivity
    have hfacpos : (0 : ℝ) < ((2 * (J + m))! : ℝ) := by positivity
    have heven : Even (2 * (J + m)) := ⟨J + m, by ring⟩
    have hA : 0 ≤ z ^ (2 * (J + m)) / ((2 * (J + m))! : ℝ) :=
      div_nonneg (heven.pow_nonneg z) hfacpos.le
    have hB : z ^ 2 / ((2 * (J + m) + 2 : ℝ) * (2 * (J + m) + 1 : ℝ)) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]
      linarith [hz']
    have hB0 : 0 ≤ z ^ 2 / ((2 * (J + m) + 2 : ℝ) * (2 * (J + m) + 1 : ℝ)) :=
      div_nonneg (sq_nonneg z) hpos.le
    rw [hfac, hpow]
    calc z ^ (2 * (J + m)) * z ^ 2
          / ((2 * (J + m) + 2 : ℝ) * (2 * (J + m) + 1 : ℝ) * ((2 * (J + m))! : ℝ))
        = (z ^ (2 * (J + m)) / ((2 * (J + m))! : ℝ))
            * (z ^ 2 / ((2 * (J + m) + 2 : ℝ) * (2 * (J + m) + 1 : ℝ))) := by
          field_simp
      _ ≤ (z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m) * (1 / 2) := by
          have hevenJ : Even (2 * J) := ⟨J, by ring⟩
          have hC : 0 ≤ z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m :=
            mul_nonneg (div_nonneg (hevenJ.pow_nonneg z) (by positivity)) (by positivity)
          exact mul_le_mul ih hB hB0 hC
      _ = z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ (m + 1) := by ring

/-- **The cosine tail.** For `z² ≤ (2J+1)(2J+2)/2`,
`|cos z − Σ_{k<J} (−1)^k z^{2k}/(2k)!| ≤ 2·z^{2J}/(2J)!`. -/
theorem abs_cos_sub_cosPartial_le (z : ℝ) (J : ℕ)
    (hz : z ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) :
    |Real.cos z - cosPartial J z| ≤ 2 * (z ^ (2 * J) / ((2 * J)! : ℝ)) := by
  set f : ℕ → ℝ := fun n => (-1 : ℝ) ^ n * z ^ (2 * n) / ((2 * n)! : ℝ) with hfdef
  have hs : HasSum f (Real.cos z) := Real.hasSum_cos z
  have hsum : Summable f := hs.summable
  have hsplit : cosPartial J z + ∑' i : ℕ, f (i + J) = Real.cos z := by
    have := hsum.sum_add_tsum_nat_add J
    rw [hs.tsum_eq] at this
    simpa [cosPartial, hfdef] using this
  have htail : Real.cos z - cosPartial J z = ∑' i : ℕ, f (i + J) := by linarith
  rw [htail]
  have hgeo : Summable (fun m : ℕ => z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m) :=
    summable_geometric_two.mul_left _
  have hnorm : ∀ m : ℕ, ‖f (m + J)‖ ≤ z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m := by
    intro m
    have heven : Even (2 * (m + J)) := ⟨m + J, by ring⟩
    simp only [hfdef]
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (heven.pow_nonneg z),
      abs_of_pos (by positivity : (0 : ℝ) < ((2 * (m + J))! : ℝ)),
      show m + J = J + m by ring]
    exact term_le_geom z J hz m
  have hsn : Summable (fun m : ℕ => ‖f (m + J)‖) :=
    Summable.of_nonneg_of_le (fun m => norm_nonneg _) hnorm hgeo
  calc |∑' i : ℕ, f (i + J)| = ‖∑' i : ℕ, f (i + J)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' i : ℕ, ‖f (i + J)‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' m : ℕ, z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m :=
        Summable.tsum_le_tsum hnorm hsn hgeo
    _ = z ^ (2 * J) / ((2 * J)! : ℝ) * ∑' m : ℕ, ((1 : ℝ) / 2) ^ m := tsum_mul_left
    _ = 2 * (z ^ (2 * J) / ((2 * J)! : ℝ)) := by rw [tsum_geometric_two]; ring

/-- **The hyperbolic-cosine tail.** For `z² ≤ (2J+1)(2J+2)/2`,
`0 ≤ cosh z − Σ_{k<J} z^{2k}/(2k)! ≤ 2·z^{2J}/(2J)!`. -/
theorem cosh_sub_coshPartial_le (z : ℝ) (J : ℕ)
    (hz : z ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) :
    Real.cosh z - coshPartial J z ≤ 2 * (z ^ (2 * J) / ((2 * J)! : ℝ)) := by
  set f : ℕ → ℝ := fun n => z ^ (2 * n) / ((2 * n)! : ℝ) with hfdef
  have hs : HasSum f (Real.cosh z) := Real.hasSum_cosh z
  have hsum : Summable f := hs.summable
  have hsplit : coshPartial J z + ∑' i : ℕ, f (i + J) = Real.cosh z := by
    have := hsum.sum_add_tsum_nat_add J
    rw [hs.tsum_eq] at this
    simpa [coshPartial, hfdef] using this
  have htail : Real.cosh z - coshPartial J z = ∑' i : ℕ, f (i + J) := by linarith
  rw [htail]
  have hgeo : Summable (fun m : ℕ => z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m) :=
    summable_geometric_two.mul_left _
  have hle : ∀ m : ℕ, f (m + J) ≤ z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m := by
    intro m
    simp only [hfdef]
    rw [show m + J = J + m by ring]
    exact term_le_geom z J hz m
  have hnn : ∀ m : ℕ, 0 ≤ f (m + J) := fun m => by
    have heven : Even (2 * (m + J)) := ⟨m + J, by ring⟩
    simp only [hfdef]
    exact div_nonneg (heven.pow_nonneg z) (by positivity)
  have hsf : Summable (fun m : ℕ => f (m + J)) := Summable.of_nonneg_of_le hnn hle hgeo
  calc ∑' i : ℕ, f (i + J)
      ≤ ∑' m : ℕ, z ^ (2 * J) / ((2 * J)! : ℝ) * (1 / 2) ^ m :=
        Summable.tsum_le_tsum hle hsf hgeo
    _ = z ^ (2 * J) / ((2 * J)! : ℝ) * ∑' m : ℕ, ((1 : ℝ) / 2) ^ m := tsum_mul_left
    _ = 2 * (z ^ (2 * J) / ((2 * J)! : ℝ)) := by rw [tsum_geometric_two]; ring

theorem coshPartial_le_cosh (z : ℝ) (J : ℕ) : coshPartial J z ≤ Real.cosh z := by
  set f : ℕ → ℝ := fun n => z ^ (2 * n) / ((2 * n)! : ℝ) with hfdef
  have hs : HasSum f (Real.cosh z) := Real.hasSum_cosh z
  have hnn : ∀ n : ℕ, 0 ≤ f n := fun n => by
    have heven : Even (2 * n) := ⟨n, by ring⟩
    simp only [hfdef]
    exact div_nonneg (heven.pow_nonneg z) (by positivity)
  have := hs.summable.sum_le_tsum (range J) (fun n _ => hnn n)
  rw [hs.tsum_eq] at this
  simpa [coshPartial, hfdef] using this

/-- The bounds transported to `|z| ≤ b`: the cosine tail on an interval. -/
theorem abs_cos_sub_cosPartial_le_of_abs_le {z b : ℝ} (J : ℕ) (hzb : |z| ≤ b)
    (hbJ : b ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2) :
    |Real.cos z - cosPartial J z| ≤ 2 * (b ^ (2 * J) / ((2 * J)! : ℝ)) := by
  have hz2 : z ^ 2 ≤ b ^ 2 := by
    have := abs_le.mp hzb
    nlinarith [abs_nonneg z]
  have hz : z ^ 2 ≤ ((2 * J + 1) * (2 * J + 2) : ℝ) / 2 := le_trans hz2 hbJ
  refine le_trans (abs_cos_sub_cosPartial_le z J hz) ?_
  have hpow : z ^ (2 * J) ≤ b ^ (2 * J) := by
    rw [pow_mul, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg z) hz2 J
  have hfac : (0 : ℝ) < ((2 * J)! : ℝ) := by positivity
  have := div_le_div_of_nonneg_right hpow hfac.le
  linarith

end RiemannHypothesis.TaylorTails
