import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Connes–Consani Theorem 1 as a skeleton on the frozen definitions

`cc_theorem1_translated` is PROVED here from three named statements:

* `sonin_trace_identity`  (CC Theorem 7 / Thm 3 of the introduction; READ in §4 of the HTML, existence form)
* `eps_form_bound`        (CC Theorem 11 / inequality (5) of the introduction; its proof, §6, was NOT readable;
                           the constant `c ∈ (13, 17)` is from the introduction, `17` is used)
* the easy facts proved below (`sonTr` is a supremum of non-negative numbers; `primeComb x g = 0` for `x ≤ 2`;
  `weilForm x g` is the archimedean integral on photon-free windows).

Everything that is `sorry` is stated on concrete objects defined in this file:
the additive-line scaling action `theta`, the Sonin predicate `IsSonin`, and the Sonin trace `sonTr`
(a Hilbert–Schmidt-norm-squared as a sup over finite orthonormal families of Schwartz Sonin functions).

Design choice flagged: `sonTr` takes the sup over *Schwartz* Sonin functions only; this equals CC's
`Tr(ϑ(g) S ϑ(g)*)` iff Schwartz Sonin functions are dense in Sonin's space (a density claim not proved here).
Because the target inequality is `sonTr ≤ weilForm`, the formal theorem is at most as strong as CC's by exactly that density.
-/

open RH.Thesis MeasureTheory Real Set
open scoped ArithmeticFunction

namespace RH.Thesis.CC.Skel

/-- The scaling action `ϑ(g)` on functions of the additive line:
`(ϑ(g)ξ)(x) = ∫ g(w) e^{-w/2} ξ(x e^{-w}) dw`  (`ρ = e^w`, `(ϑ(ρ)ξ)(x) = ρ^{-1/2} ξ(x/ρ)`). -/
noncomputable def theta (g : ℝ → ℝ) (ξ : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ w, ((g w * Real.exp (-w / 2) : ℝ) : ℂ) * ξ (x * Real.exp (-w))

open scoped FourierTransform in
/-- **Sonin's space at cutoff `l`** (Schwartz members): even, vanishing on `[-l, l]`, with Fourier transform
vanishing on `[-l, l]`.  CC use `l = 1`. -/
def IsSonin (l : ℝ) (ξ : SchwartzMap ℝ ℂ) : Prop :=
  (∀ x, ξ (-x) = ξ x) ∧ (∀ x, |x| ≤ l → ξ x = 0) ∧ (∀ y : ℝ, |y| ≤ l → 𝓕 (ξ : ℝ → ℂ) y = 0)

/-- **The Sonin trace** `Tr(ϑ(g) S ϑ(g)*) = Σ_k ‖ϑ(g) ξ_k‖²` over an orthonormal basis of Sonin's space,
as a supremum over finite orthonormal families of Schwartz Sonin functions (valued in `[0, ∞]`). -/
noncomputable def sonTr (g : ℝ → ℝ) : ENNReal :=
  ⨆ (n : ℕ) (ξ : Fin n → SchwartzMap ℝ ℂ)
    (_ : ∀ i, IsSonin 1 (ξ i))
    (_ : ∀ i j, ∫ x, ξ i x * (starRingEnd ℂ) (ξ j x) = if i = j then 1 else 0),
    ∑ i, ENNReal.ofReal (∫ x, ‖theta g (ξ i) x‖ ^ 2)

theorem sonTr_nonneg (g : ℝ → ℝ) : 0 ≤ (sonTr g).toReal := ENNReal.toReal_nonneg

/-- The archimedean part of `weilForm`. -/
noncomputable def archPart (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

/-- The Sonin-trace remainder: `E(g) = ∫ autocorr(g)(t) ε(t) dt` (= `∫ f(ρ⁻¹) ε(ρ) d*ρ`, `f = g*g*`). -/
noncomputable def epsForm (ε : ℝ → ℝ) (g : ℝ → ℝ) : ℝ := ∫ t, autocorr g t * ε t

/-! ### Sonin functions are orthogonal to the ranges of `P_l` and `P̂_l` (so `IsSonin` is the orthogonal complement of `ran P ∨ ran P̂`
on the Schwartz class, as in CC §4 / Connes–Moscovici) -/

/-- orthogonal to everything supported in `[-l, l]` (the range of the time-limiting projection `P_l`). -/
theorem isSonin_orth_time {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (hξ : IsSonin l ξ) (η : SchwartzMap ℝ ℂ)
    (hη : ∀ x, l < |x| → η x = 0) : ∫ x, inner ℂ (η x) (ξ x) = 0 := by
  have : (fun x => inner ℂ (η x) (ξ x)) = fun _ => (0 : ℂ) := by
    funext x
    by_cases hx : |x| ≤ l
    · rw [hξ.2.1 x hx]; simp
    · rw [hη x (not_le.mp hx)]; simp
  rw [this]; simp

open scoped FourierTransform in
/-- orthogonal to everything band-limited to `[-l, l]` (the range of `P̂_l = 𝔽 P_l 𝔽⁻¹`). -/
theorem isSonin_orth_band {l : ℝ} {ξ : SchwartzMap ℝ ℂ} (hξ : IsSonin l ξ) (η : SchwartzMap ℝ ℂ)
    (hη : ∀ y, l < |y| → 𝓕 (η : ℝ → ℂ) y = 0) : ∫ x, inner ℂ (η x) (ξ x) = 0 := by
  rw [← SchwartzMap.integral_inner_fourier_fourier η ξ]
  have : (fun y => inner ℂ ((𝓕 η) y) ((𝓕 ξ) y)) = fun _ => (0 : ℂ) := by
    funext y
    by_cases hy : |y| ≤ l
    · have h0 : (𝓕 ξ) y = 0 := hξ.2.2 y hy
      rw [h0]; simp
    · have h0 : (𝓕 η) y = 0 := hη y (not_le.mp hy)
      rw [h0]; simp
  rw [this]; simp

/-! ### Easy facts, proved -/

lemma window_zero_of_le {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) {s : ℝ}
    (hs : Real.log x / 2 ≤ |s|) : g s = 0 := by
  set a := Real.log x / 2 with ha
  have hcl : IsClosed {w | g w = 0} := isClosed_eq hg.smooth.continuous continuous_const
  have hsub : Set.Ioi a ⊆ {w | g w = 0} := fun w hw => by
    apply hg.support
    have : a < w := hw
    rw [abs_of_pos (by have := Real.log_pos hx; linarith)]; exact this
  have hcl' := closure_minimal hsub hcl
  rw [closure_Ioi] at hcl'
  have hga : g a = 0 := hcl' (Set.mem_Ici.mpr le_rfl)
  rcases lt_or_eq_of_le hs with h | h
  · exact hg.support s h
  · rcases abs_choice s with e | e
    · rw [e] at h; rw [← h]; exact hga
    · rw [e] at h
      have : s = -a := by linarith
      rw [this, hg.even]; exact hga

/-- `primeComb x g = 0` for every `x ≤ 2` (strictly below `2` there is no prime power `≤ x`; at `x = 2`
the term `Λ(2) 2^{-1/2} A_g(log 2)` has `A_g(log 2) = 0` because the supports of `g` and `g(· + log 2)`
only touch at one point). -/
lemma primeComb_eq_zero {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) {g : ℝ → ℝ} (hg : IsWindow x g) :
    primeComb x g = 0 := by
  rcases lt_or_eq_of_le hx2 with hlt | heq
  · have hf : ⌊x⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; norm_num; constructor <;> linarith
    simp [primeComb, hf, ArithmeticFunction.vonMangoldt_apply_one]
  · subst heq
    have hf : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    have hA : autocorr g (Real.log 2) = 0 := by
      unfold autocorr
      have : (fun w => g w * g (w + Real.log 2)) = fun _ => 0 := by
        funext w
        by_cases hw : Real.log 2 / 2 ≤ |w|
        · rw [window_zero_of_le hx hg hw, zero_mul]
        · rw [not_le] at hw
          have h1 : -(Real.log 2 / 2) < w := by linarith [neg_abs_le w]
          have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          have h2 : Real.log 2 / 2 ≤ |w + Real.log 2| := by
            rw [abs_of_pos (by linarith)]; linarith
          rw [window_zero_of_le hx hg h2, mul_zero]
      rw [this]; simp
    simp [primeComb, Finset.sum_Icc_succ_top, ArithmeticFunction.vonMangoldt_apply_one, hA]

/-- On photon-free windows with `x ≤ 2`, `weilForm` is exactly the archimedean integral. -/
lemma weilForm_eq_archPart {x : ℝ} (hx : 1 < x) (hx2 : x ≤ 2) {g : ℝ → ℝ} (hg : IsWindow x g)
    (hM : poleMoment g = 0) : weilForm x g = archPart g := by
  unfold weilForm archPart
  rw [hM, primeComb_eq_zero hx hx2 hg]
  ring

lemma cosTransform_zero (g : ℝ → ℝ) : cosTransform g 0 = ∫ w, g w := by
  unfold cosTransform; simp

/-! ### The named, un-proved statements -/

/-- **CC Theorem 7 (existence form).**  There is a continuous even function `ε` (CC: `ε(ρ) = Σ τ(n)⟨ξ_n|ϑ(ρ⁻¹)ζ_n⟩`
from the prolate expansion, with a kink at `ρ = 1`, `ε'(1⁺) ≈ 22.9965`) such that on photon-free windows of level `≤ 2`
the Sonin trace is finite and equals the archimedean form plus `∫ f ε`.
(Read in §4 of the HTML for `ρ ≥ 1`; its proof uses the pair of projections `(P, P̂)`, the angle operator and the prolate
decomposition `Σ λ(n)²|ζ_n⟩⟨ζ_n| ≤ P P̂ P`.)  NOT PROVED: this is Connes–Consani's published Theorem 7, not yet
formalized; it is frozen here as an open statement (N1). -/
theorem sonin_trace_identity :
    ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
      ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g := by
  sorry

/-- **CC Theorem 11 / inequality (5)** in the form used: the remainder `E(g) = ∫ f ε` of Theorem 7 is bounded by
`c |ĝ(0)|²`, `c < 17` (CC: `13 < c < 17`).  Their proof is the Toeplitz/finite-rank spectral estimate of §6
(numerical; NOT READ).  In particular `E(g) ≤ 0` when `ĝ(0) = ∫ g = 0`.  NOT PROVED: this is Connes–Consani's
published Theorem 11, not yet formalized; it is frozen here as an open statement (N2). -/
theorem eps_form_bound (ε : ℝ → ℝ) (hε : Continuous ε) (hε' : ∀ t, ε (-t) = ε t)
    (hid : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g) :
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      epsForm ε g ≤ 17 * (∫ w, g w) ^ 2 := by
  sorry

/-! ### CC Theorem 1 (translated), proved from the named statements -/

/-- **CC inequality (5), translated**: `weilForm x g ≥ Tr(ϑ(g) S ϑ(g)*) − 17 ĝ(0)²` on photon-free windows, `x ≤ 2`.
Proved from the two open statements `sonin_trace_identity` (N1) and `eps_form_bound` (N2). -/
theorem cc_inequality5 : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (sonTr g).toReal - 17 * (∫ w, g w) ^ 2 ≤ weilForm x g := by
  obtain ⟨ε, hε, hε', hid⟩ := sonin_trace_identity
  intro x hx hx2 g hg hM
  have h1 := (hid x hx hx2 g hg hM).2
  have h2 := eps_form_bound ε hε hε' hid x hx hx2 g hg hM
  rw [weilForm_eq_archPart hx hx2 hg hM]
  linarith

/-- **Connes–Consani, Theorem 1, translated.**  PROVED from `sonin_trace_identity` and `eps_form_bound`, which are
Connes–Consani's published Theorems 7 and 11, not yet formalized (open statements N1 and N2).  It covers only the
hyperplane `∫ g = 0` (that is `ĝ(0) = 0`) of the photon-free windows of level `x ≤ 2`, not every photon-free window. -/
theorem cc_theorem1_translated : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment g = 0 → (∫ w, g w) = 0 → 0 ≤ weilForm x g := by
  intro x hx hx2 g hg hM h0
  have := cc_inequality5 x hx hx2 g hg hM
  rw [h0] at this
  have h3 := sonTr_nonneg g
  nlinarith

/-- Hypothesis needed to remove `ĝ(0) = 0` via inequality (5): on photon-free windows the Sonin trace
dominates `17 ĝ(0)²`.  NOT implied by anything in CC and not known to hold (it is the Schur-complement
statement in the direction `ĝ(0)`; the pole term `2·poleMoment²` vanishes on photon-free windows and cannot help). -/
def SoninDominatesEval : Prop :=
  ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    17 * (∫ w, g w) ^ 2 ≤ (sonTr g).toReal

/-- Photon-free positivity on `(1, 2]` without `ĝ(0) = 0`, conditional on `SoninDominatesEval`; proved from the open
statements `sonin_trace_identity` (N1) and `eps_form_bound` (N2). -/
theorem photonFree_le_two_of_dominates (h : SoninDominatesEval) :
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g := by
  intro x hx hx2 g hg hM
  have h5 := cc_inequality5 x hx hx2 g hg hM
  have hd := h x hx hx2 g hg hM
  linarith

end RH.Thesis.CC.Skel
