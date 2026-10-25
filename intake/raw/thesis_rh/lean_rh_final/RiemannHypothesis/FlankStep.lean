/-
# FlankStep — the Lee–Yang / Asano inductive step for the Weil form on windows

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

**The search run (terms shown).** `grep -rn "isWindow_mono\|autocorr_eq_zero\|weilForm_eq_of\|
stability_step\|flank\|cutoff\|ContDiffBump" RiemannHypothesis ClassicalRH
PrimeNumberTheoremAnd` turned up `RiemannHypothesis/WeilForm.lean:167
autocorr_eq_zero_of_window` — the SAME fact as the `autocorr_eq_zero_of_lt` step below (a
window's autocorrelation vanishes beyond `log x`), already proved there, modulo an unused
`1 < x` hypothesis and an `|t|`-vs-bare-`t` framing. `autocorr_eq_zero_of_lt` below is
reproved standalone (dropping the unused hypothesis so it composes cleanly downstream) by
transcribing that proof's technique; **this file stands on
`RiemannHypothesis.autocorr_eq_zero_of_window`'s proof shape** (WeilForm.lean:167-184) rather
than reinventing it. `RiemannHypothesis/WeilForm.lean:186-198 exists_window` supplies the
second corpus reduction this file stands on: it already builds an even, smooth, compactly
supported `ContDiffBump (0:ℝ)` window via `f.contDiff`, `f.neg` (evenness — `ContDiffBump.neg`,
`Basic.lean:132`, needs no manual symmetrization since a bump centered at `0` is even for
free), and `f.zero_of_le_dist`; `exists_cutoff` below is the same construction plus
`ContDiffBump.one_of_mem_closedBall` (`Basic.lean:137`) for the "one inside" clause. No
Schur-complement / Asano-step / flank-domination lemma under any of these names exists
anywhere in `RiemannHypothesis/`, `ClassicalRH/` (incl. `Confluence/`), or
`PrimeNumberTheoremAnd/` — confirmed absence by the grep above (only docstring/comment
mentions of "cutoff", none of them this shape). `RiemannHypothesis.FiniteCertificate.
schur_nonneg` (`FiniteCertificate.lean:76`) proves the needed 2×2 Schur step, but importing
`FiniteCertificate` pulls in `WindowL2` + `TaylorTails` + `Mathlib.Analysis.
InnerProductSpace.Projection.Basic`, an uncached-risk cone outside the one this file needs;
per the task's own fallback the 3-line inequality is reproved locally by `nlinarith` instead
(`flank_schur_nonneg` below), so `FiniteCertificate` is not imported.

This file stands on `RiemannHypothesis/PairGramExpansion.lean` (whole, read) for
`RiemannHypothesis.PairGramExpansion.isWindow_pencil` and
`RiemannHypothesis.PairGramExpansion.weilForm_pencil`, and on
`RiemannHypothesis/PairGram.lean` (lines 1-70, read) for
`RiemannHypothesis.PairGram.weilFormBilinear`, and on `RiemannHypothesis/WeilForm.lean`
(whole, read) for `IsWindow`, `autocorr`, `primeComb`, `weilForm`.
-/
import RiemannHypothesis.PairGramExpansion
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

namespace RiemannHypothesis

open RiemannHypothesis.PairGramExpansion

/-! ## Level monotonicity -/

/-- A window at a narrower level is a window at any wider level. -/
theorem isWindow_mono {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h : x₁ ≤ x₂) {g : ℝ → ℝ}
    (hg : IsWindow x₁ g) : IsWindow x₂ g where
  smooth := hg.smooth
  even := hg.even
  support := fun w hw => by
    apply hg.support
    have hlog : Real.log x₁ ≤ Real.log x₂ := Real.log_le_log (by linarith) h
    linarith

/-! ## Support-forced vanishing beyond `log x` -/

/-- Beyond the support width the autocorrelation vanishes identically. -/
theorem autocorr_eq_zero_of_lt {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) {u : ℝ}
    (hu : Real.log x < u) : autocorr g u = 0 := by
  have ht : Real.log x < |u| := lt_of_lt_of_le hu (le_abs_self u)
  unfold autocorr
  have key : (fun w => g w * g (w + u)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log x / 2 < |w|
    · rw [hg.support w h]; ring
    · push_neg at h
      have h2 : Real.log x / 2 < |w + u| := by
        have h1 := abs_sub_abs_le_abs_sub u (w + u)
        have e1 : u - (w + u) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg.support (w + u) h2]; ring
  rw [key]; simp

/-! ## Truncation invariance of the prime comb and the Weil form -/

/-- The extra teeth at a wider level see nothing on a narrower window. -/
theorem primeComb_eq_of_isWindow_le {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h : x₁ ≤ x₂) {g : ℝ → ℝ}
    (hg : IsWindow x₁ g) : primeComb x₂ g = primeComb x₁ g := by
  unfold primeComb
  have hsub : Finset.Icc 1 ⌊x₁⌋₊ ⊆ Finset.Icc 1 ⌊x₂⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_le_floor h)
  refine (Finset.sum_subset hsub ?_).symm
  intro n hn hn'
  have hnlt : ⌊x₁⌋₊ < n := by
    simp only [Finset.mem_Icc] at hn hn'
    omega
  have hx₁n : x₁ < (n : ℝ) := (Nat.floor_lt (by linarith : (0:ℝ) ≤ x₁)).mp hnlt
  have hlog : Real.log x₁ < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hx₁n
  rw [autocorr_eq_zero_of_lt hg hlog, mul_zero]

/-- Weil forms at both levels agree on a narrower window: only `primeComb` depends on `x`. -/
theorem weilForm_eq_of_isWindow_le {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h : x₁ ≤ x₂) {g : ℝ → ℝ}
    (hg : IsWindow x₁ g) : weilForm x₂ g = weilForm x₁ g := by
  unfold weilForm
  rw [primeComb_eq_of_isWindow_le hx₁ h hg]

/-! ## The interior/flank split -/

/-- Multiplying a window by a smooth even cutoff supported in the level-`x₁` box gives a
level-`x₁` window. -/
theorem isWindow_mul_cutoff {x₁ x₂ : ℝ} {g χ : ℝ → ℝ} (hg : IsWindow x₂ g)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχe : ∀ w, χ (-w) = χ w)
    (hχs : ∀ w, Real.log x₁ / 2 < |w| → χ w = 0) :
    IsWindow x₁ (fun w => g w * χ w) where
  smooth := hg.smooth.mul hχ
  even := fun w => by simp [hg.even w, hχe w]
  support := fun w hw => by rw [hχs w hw]; ring

/-- The complementary flank is a level-`x₂` window. -/
theorem isWindow_mul_one_sub_cutoff {x₂ : ℝ} {g χ : ℝ → ℝ} (hg : IsWindow x₂ g)
    (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχe : ∀ w, χ (-w) = χ w) :
    IsWindow x₂ (fun w => g w * (1 - χ w)) where
  smooth := hg.smooth.mul (contDiff_const.sub hχ)
  even := fun w => by simp [hg.even w, hχe w]
  support := fun w hw => by rw [hg.support w hw]; ring

/-! ## The Schur step (reproved locally — see the rebuild-rule note above) -/

/-- The 2×2 Schur step at `s = 1, t = -1` of `FiniteCertificate.schur_nonneg`'s general shape
`0 ≤ A·s² − 2·(B·(s·t)) + D·t²`: `A ≥ 0`, `D ≥ 0`, `B² ≤ A·D` ⟹ `0 ≤ A + 2B + D`. -/
theorem flank_schur_nonneg {A B D : ℝ} (hA : 0 ≤ A) (hD : 0 ≤ D) (hAD : B ^ 2 ≤ A * D) :
    0 ≤ A + 2 * B + D := by
  rcases hA.eq_or_lt with hA0 | hApos
  · have hB2 : B ^ 2 ≤ 0 := by rw [← hA0, zero_mul] at hAD; exact hAD
    have hB : B = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
      (le_antisymm hB2 (sq_nonneg B))
    rw [← hA0, hB]; linarith
  · have key : 0 ≤ A * (A + 2 * B + D) := by nlinarith [sq_nonneg (A + B), hAD]
    exact (mul_nonneg_iff_of_pos_left hApos).mp key

/-! ## The flank step -/

/-- **The flank step (Asano-contraction shape).** Stability at the narrower level, positivity
of the form on flanks, and domination of the interior–flank cross term give stability at the
wider level. -/
theorem stability_step {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h12 : x₁ ≤ x₂)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχe : ∀ w, χ (-w) = χ w)
    (hχs : ∀ w, Real.log x₁ / 2 < |w| → χ w = 0)
    (hstab₁ : ∀ g : ℝ → ℝ, IsWindow x₁ g → 0 ≤ weilForm x₁ g)
    (hflank : ∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ (fun w => g w * (1 - χ w)))
    (hcross : ∀ g : ℝ → ℝ, IsWindow x₂ g →
      PairGram.weilFormBilinear x₂ (fun w => g w * χ w) (fun w => g w * (1 - χ w)) ^ 2
        ≤ weilForm x₂ (fun w => g w * χ w) * weilForm x₂ (fun w => g w * (1 - χ w))) :
    ∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ g := by
  have hx₂ : 1 < x₂ := lt_of_lt_of_le hx₁ h12
  intro g hg
  have hg₁x₁ : IsWindow x₁ (fun w => g w * χ w) := isWindow_mul_cutoff hg hχ hχe hχs
  have hg₁x₂ : IsWindow x₂ (fun w => g w * χ w) := isWindow_mono hx₁ h12 hg₁x₁
  have hg₂x₂ : IsWindow x₂ (fun w => g w * (1 - χ w)) := isWindow_mul_one_sub_cutoff hg hχ hχe
  have hW₁ : 0 ≤ weilForm x₂ (fun w => g w * χ w) := by
    rw [weilForm_eq_of_isWindow_le hx₁ h12 hg₁x₁]
    exact hstab₁ _ hg₁x₁
  have hW₂ : 0 ≤ weilForm x₂ (fun w => g w * (1 - χ w)) := hflank g hg
  have hB := hcross g hg
  have hstep := flank_schur_nonneg hW₁ hW₂ hB
  have hpencil := weilForm_pencil x₂ hx₂ hg₁x₂ hg₂x₂ 1
  simp only [one_pow, mul_one, one_mul] at hpencil
  have hgeq : (fun w => g w * χ w + (g w * (1 - χ w))) = g := by
    funext w; ring
  rw [hgeq] at hpencil
  linarith [hpencil, hstep]

/-! ## Existence of the cutoff -/

/-- A cutoff with the required properties exists (Mathlib's `ContDiffBump` on `ℝ`). -/
theorem exists_cutoff {x₁ : ℝ} (hx₁ : 1 < x₁) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ w, χ (-w) = χ w) ∧
      (∀ w, Real.log x₁ / 2 < |w| → χ w = 0) ∧ (∀ w, |w| ≤ Real.log x₁ / 4 → χ w = 1) := by
  have hL : 0 < Real.log x₁ := Real.log_pos hx₁
  have hrin : (0 : ℝ) < Real.log x₁ / 4 := by linarith
  have hlt : Real.log x₁ / 4 < Real.log x₁ / 2 := by linarith
  set f : ContDiffBump (0 : ℝ) := ⟨Real.log x₁ / 4, Real.log x₁ / 2, hrin, hlt⟩ with hf
  refine ⟨f, f.contDiff, f.neg, ?_, ?_⟩
  · intro w hw
    refine f.zero_of_le_dist ?_
    show Real.log x₁ / 2 ≤ dist w (0 : ℝ)
    rw [Real.dist_eq, sub_zero]
    linarith
  · intro w hw
    refine f.one_of_mem_closedBall ?_
    show w ∈ Metric.closedBall (0 : ℝ) (Real.log x₁ / 4)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    linarith

/-! ## The composed corollary -/

/-- **The flank step, with the cutoff supplied.** Same hypotheses as `stability_step`, but
quantified over the `χ` produced by `exists_cutoff`. -/
theorem stability_step_of_exists {x₁ x₂ : ℝ} (hx₁ : 1 < x₁) (h12 : x₁ ≤ x₂)
    (hstab₁ : ∀ g : ℝ → ℝ, IsWindow x₁ g → 0 ≤ weilForm x₁ g)
    (hex : ∃ χ : ℝ → ℝ, (ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ w, χ (-w) = χ w) ∧
        (∀ w, Real.log x₁ / 2 < |w| → χ w = 0) ∧ (∀ w, |w| ≤ Real.log x₁ / 4 → χ w = 1)) ∧
      (∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ (fun w => g w * (1 - χ w))) ∧
      (∀ g : ℝ → ℝ, IsWindow x₂ g →
        PairGram.weilFormBilinear x₂ (fun w => g w * χ w) (fun w => g w * (1 - χ w)) ^ 2
          ≤ weilForm x₂ (fun w => g w * χ w) * weilForm x₂ (fun w => g w * (1 - χ w)))) :
    ∀ g : ℝ → ℝ, IsWindow x₂ g → 0 ≤ weilForm x₂ g := by
  obtain ⟨χ, ⟨hχ, hχe, hχs, _⟩, hflank, hcross⟩ := hex
  exact stability_step hx₁ h12 hχ hχe hχs hstab₁ hflank hcross

end RiemannHypothesis
