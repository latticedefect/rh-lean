import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_CC_Skel

/-!
# CCFill: attempt on N1 (`sonin_trace_identity`, CC Thm 7) and N2 (`eps_form_bound`, CC Thm 11), 2026-11-01

Tom: "it should be honestly able to wire and fill sorry with a sonnet with all that work there do it".

Outcome: **N1 and N2 are not proved.**  Neither is degenerate (audit in `MISSING.md`).  What is here is what is real:

* the proved reductions (`sonTr_family_le`, `sonTr_eq_zero_of_no_sonin`, `eps_form_bound_of_upper`,
  `sonin_trace_identity_of_parts`), each compiled against the frozen definitions with the pure trio of axioms;
* the missing lemmas of `MISSING.md` as `Prop` definitions that typecheck against the frozen definitions.

Intake (not built).  Compile: `lake env lean intake/raw/plans_2026-11-01/ccfill/CCFill.lean`.
-/

namespace RH.Thesis.CC.Skel.Fill

open RH.Thesis MeasureTheory Real Set
open scoped FourierTransform

/-! ## Proved reductions -/

/-- Every finite orthonormal Schwartz Sonin family is a lower bound for `sonTr`. -/
theorem sonTr_family_le (g : ℝ → ℝ) {n : ℕ} (ξ : Fin n → SchwartzMap ℝ ℂ)
    (h1 : ∀ i, IsSonin 1 (ξ i))
    (h2 : ∀ i j, ∫ x, ξ i x * (starRingEnd ℂ) (ξ j x) = if i = j then 1 else 0) :
    ∑ i, ENNReal.ofReal (∫ x, ‖theta g (ξ i) x‖ ^ 2) ≤ sonTr g := by
  unfold sonTr
  exact le_iSup_of_le n (le_iSup_of_le ξ (le_iSup_of_le h1 (le_iSup_of_le h2 le_rfl)))

/-- If the Schwartz Sonin space is `{0}`, then `sonTr` is identically `0` (no unit vector exists). -/
theorem sonTr_eq_zero_of_no_sonin (h : ∀ ξ : SchwartzMap ℝ ℂ, IsSonin 1 ξ → ξ = 0) (g : ℝ → ℝ) :
    sonTr g = 0 := by
  unfold sonTr
  refine le_antisymm ?_ zero_le
  refine iSup_le fun n => iSup_le fun ξ => iSup_le fun h1 => iSup_le fun h2 => ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exfalso
    have i : Fin n := ⟨0, hn⟩
    have h0 := h2 ⟨0, hn⟩ ⟨0, hn⟩
    have : ξ ⟨0, hn⟩ = 0 := h _ (h1 _)
    rw [this] at h0
    simp at h0

/-- **N2 follows from `hid` and the upper bound `sonTr ≤ archPart + 17 ĝ(0)²`** (pure algebra).  The
upper bound is the whole content of CC Theorem 11 and is missing (`MISSING.md`, lemma U). -/
theorem eps_form_bound_of_upper (ε : ℝ → ℝ)
    (hid : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g)
    (hup : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        (sonTr g).toReal ≤ archPart g + 17 * (∫ w, g w) ^ 2) :
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      epsForm ε g ≤ 17 * (∫ w, g w) ^ 2 := by
  intro x hx1 hx2 g hg hp
  have h1 := (hid x hx1 hx2 g hg hp).2
  have h2 := hup x hx1 hx2 g hg hp
  linarith

/-- **N1 follows from its two clauses taken separately** (finiteness, and the identity with some `ε`). -/
theorem sonin_trace_identity_of_parts
    (hfin : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → sonTr g ≠ ⊤)
    (hrep : ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
      ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        (sonTr g).toReal = archPart g + epsForm ε g) :
    ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
      ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g := by
  obtain ⟨ε, h1, h2, h3⟩ := hrep
  exact ⟨ε, h1, h2, fun x hx1 hx2 g hg hp => ⟨hfin x hx1 hx2 g hg hp, h3 x hx1 hx2 g hg hp⟩⟩

/-! ## The missing lemmas, as typechecked `Prop`s (see `MISSING.md`) -/

/-- **M1.** The Schwartz Sonin space is infinite-dimensional: orthonormal Schwartz Sonin families of every size.
If this fails, `sonTr ≡ 0` (`sonTr_eq_zero_of_no_sonin`) and N1 would have to hold with `0 = archPart + epsForm`. -/
def SchwartzSoninInfinite : Prop :=
  ∀ n : ℕ, ∃ ξ : Fin n → SchwartzMap ℝ ℂ, (∀ i, IsSonin 1 (ξ i)) ∧
    ∀ i j, ∫ x, ξ i x * (starRingEnd ℂ) (ξ j x) = if i = j then 1 else 0

/-- The `L²` Sonin space (as a set): even `L²` functions vanishing a.e. on `[-1,1]` whose `L²`-Fourier transform vanishes
a.e. on `[-1,1]`. -/
def soninL2 : Set (Lp ℂ 2 (volume : Measure ℝ)) :=
  {f | (∀ᵐ x : ℝ, f (-x) = f x) ∧ (∀ᵐ x : ℝ, |x| ≤ 1 → f x = 0) ∧
    (∀ᵐ y : ℝ, |y| ≤ 1 → (Lp.fourierTransformₗᵢ ℝ ℂ f) y = 0)}

/-- **M2.** Density: the Schwartz Sonin functions are `L²`-dense in the `L²` Sonin space.  Without it `sonTr` (a sup over
Schwartz families) can be strictly smaller than CC's trace `Tr(ϑ(g) S ϑ(g)*)`, and N1 is then not CC's Theorem 7. -/
def SchwartzSoninDense : Prop :=
  soninL2 ⊆ closure {f : Lp ℂ 2 (volume : Measure ℝ) | ∃ ξ : SchwartzMap ℝ ℂ, IsSonin 1 ξ ∧ f = ξ.toLp 2}

/-- **M3** (the first clause of N1; the Hilbert–Schmidt bound `‖ϑ(g) S‖_HS < ∞`).  CC get it from the prolate decay
`λ(n)` of eq. (71). -/
def SonTrFinite : Prop :=
  ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → sonTr g ≠ ⊤

/-- **M4.** `sonTr g` depends on `g` only through its autocorrelation (`‖ϑ(g)ξ‖² = ⟨ξ, ϑ(g ⋆ g) ξ⟩` for even `g`); this is
what lets the identity of N1 take the form `∫ autocorr g · ε`. -/
def SonTrFactorsThroughAutocorr : Prop :=
  ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g g' : ℝ → ℝ, IsWindow x g → IsWindow x g' →
    autocorr g = autocorr g' → sonTr g = sonTr g'

/-- **M5** (the second clause of N1; CC Theorem 7's content: the prolate expansion of the trace of the scaling action
on the Sonin space, `ε(ρ) = Σ λ(n)/√(1-λ(n)²) ⟨ξ_n|ϑ(ρ⁻¹)ζ_n⟩`).  Needs the operator layer of `MISSING.md`. -/
def SonTrIdentity : Prop :=
  ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      (sonTr g).toReal = archPart g + epsForm ε g

/-- **U** (CC Theorem 11's content, in the form `eps_form_bound` consumes, over all `ε` satisfying `hid`). -/
def SonTrUpper : Prop :=
  ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (sonTr g).toReal ≤ archPart g + 17 * (∫ w, g w) ^ 2

/-- N1 is exactly M3 and M5. -/
theorem N1_of_M3_M5 (h3 : SonTrFinite) (h5 : SonTrIdentity) :
    ∃ ε : ℝ → ℝ, Continuous ε ∧ (∀ t, ε (-t) = ε t) ∧
      ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g :=
  sonin_trace_identity_of_parts h3 h5

/-- N2 is exactly U (given `hid`). -/
theorem N2_of_U (hU : SonTrUpper) (ε : ℝ → ℝ)
    (hid : ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
        sonTr g ≠ ⊤ ∧ (sonTr g).toReal = archPart g + epsForm ε g) :
    ∀ x : ℝ, 1 < x → x ≤ 2 → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
      epsForm ε g ≤ 17 * (∫ w, g w) ^ 2 :=
  eps_form_bound_of_upper ε hid hU

end RH.Thesis.CC.Skel.Fill
