/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.ArchDominance
import RiemannHypothesis.CombBound

/-!
# `RHClose.CombCeiling` — the missing half of Cauchy–Schwarz, and the comb ceiling it unlocks

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**Shown search.** `grep` for `sq_add_autocorr`, `autocorr_le`, `neg_le_autocorr`, `abs_autocorr_le`
across `RiemannHypothesis`, `ClassicalRH`, `RHClose`: **zero hits**. Only the one-sided
`LevyEnergy.sq_sub_autocorr_nonneg` (`0 ≤ ‖g‖² − A_g(u)`) exists. `CombBound.combAbs_le` is stated
with a two-sided bound `(hA : ∀ t, |autocorr g t| ≤ A)` as a HYPOTHESIS and has been waiting for a
supplier. This file supplies it.

## Content

`sq_add_autocorr_nonneg` is the exact mirror of `sq_sub_autocorr_nonneg`, expanding `(g(w+u) + g(w))²`
instead of `(g(w+u) − g(w))²`. Together they give `|A_g(u)| ≤ ‖g‖²` — Cauchy–Schwarz for the
autocorrelation, which is the natural bound (translation invariance makes both factors have the same
`L²` norm). Feeding that to `CombBound.combAbs_le` and `CombBound.abs_primeComb_le_combAbs` gives an
explicit unconditional ceiling on the prime comb.

**Scope.** The ceiling grows like `√x`, so on its own it cannot beat the archimedean side of
`ArchDominance.rh_iff_archDominatesComb` — the comb's absolute mass really does grow. Its use is as the
supplier `CombBound` was written for, and as the honest statement of how large the prime side can be
before any cancellation is taken into account.
-/

namespace RHClose.CombCeiling

open RiemannHypothesis MeasureTheory

noncomputable section

/-- **The mirror of `sq_sub_autocorr_nonneg`** — expanding `(g(w+u) + g(w))²` instead of the
difference. Gives the lower half of Cauchy–Schwarz for the autocorrelation. -/
theorem sq_add_autocorr_nonneg (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (u : ℝ) :
    0 ≤ (∫ w, g w ^ 2) + autocorr g u := by
  have hgc : Continuous g := hg.smooth.continuous
  have hsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
      fun w hw => hg.support w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · rw [abs_of_neg (by linarith [Real.log_pos hx] : w < 0)]; linarith
    · rw [abs_of_pos (by linarith [Real.log_pos hx] : 0 < w)]; linarith
  have hsqc : HasCompactSupport (fun w => g w ^ 2) :=
    hsupp.comp_left (g := fun t : ℝ => t ^ 2) (by simp)
  have h2 : Integrable (fun w => g w ^ 2) := (hgc.pow 2).integrable_of_hasCompactSupport hsqc
  have h2s : Integrable (fun w => g (w + u) ^ 2) := by
    have := h2.comp_add_right u
    simpa using this
  have hcross : Integrable (fun w => g w * g (w + u)) :=
    (hgc.mul (hgc.comp (continuous_id.add continuous_const))).integrable_of_hasCompactSupport
      hsupp.mul_right
  have hshift : (∫ w, g (w + u) ^ 2) = ∫ w, g w ^ 2 :=
    MeasureTheory.integral_add_right_eq_self (fun w => g w ^ 2) u
  have hsq : (∫ w, (g (w + u) + g w) ^ 2) = 2 * (∫ w, g w ^ 2) + 2 * autocorr g u := by
    have hexp : (fun w => (g (w + u) + g w) ^ 2)
        = fun w => g (w + u) ^ 2 + g w ^ 2 + 2 * (g w * g (w + u)) := by
      funext w; ring
    have hsum : Integrable (fun w => g (w + u) ^ 2 + g w ^ 2) := h2s.add h2
    rw [hexp, MeasureTheory.integral_add hsum (hcross.const_mul 2),
      MeasureTheory.integral_add h2s h2, MeasureTheory.integral_const_mul, hshift]
    unfold autocorr
    ring
  have hnn : 0 ≤ ∫ w, (g (w + u) + g w) ^ 2 := integral_nonneg fun w => sq_nonneg _
  linarith

/-- **Cauchy–Schwarz for the autocorrelation**: `|A_g(u)| ≤ ‖g‖²`, both halves together. -/
theorem abs_autocorr_le (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) (u : ℝ) :
    |autocorr g u| ≤ ∫ w, g w ^ 2 := by
  rw [abs_le]
  constructor
  · linarith [sq_add_autocorr_nonneg x hx g hg u]
  · linarith [LevyEnergy.sq_sub_autocorr_nonneg x hx g hg u]

/-- **The comb ceiling, unconditional.** Feeding Cauchy–Schwarz to the tree's waiting
`CombBound.combAbs_le`: the prime comb of a window is bounded by an explicit multiple of
`‖g‖²·√x`. -/
theorem abs_primeComb_le (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    |primeComb x g| ≤ 2 * (Real.log 4 + 4) * (∫ w, g w ^ 2) * Real.sqrt x :=
  le_trans (CombBound.abs_primeComb_le_combAbs x g)
    (CombBound.combAbs_le (fun t => abs_autocorr_le x hx g hg t) (le_of_lt hx))

end

end RHClose.CombCeiling
