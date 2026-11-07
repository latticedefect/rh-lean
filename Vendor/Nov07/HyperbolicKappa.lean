-- VENDORED from intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean@9413496b (whole file; commit 9413496b, the hyperbolic Witt plane and its negative planes): the module laid out at Gate A as Plans.Nov07.HyperbolicKappa, minus the
-- declarations frozen in ['Def_RH_ZQSwitch_HyperbolicKappa'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit46. Do not edit; regenerate.
import Definitions.Def_RH_BrandtTower_NegPlaneG
import Mathlib.LinearAlgebra.SesquilinearForm.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Linarith
import Definitions.Def_RH_ZQSwitch_HyperbolicKappa

/-!
# HyperbolicKappa: one hyperbolic plane over a positive part is exactly "no negative plane"

Tom: "see if you can fix it and chase it" (the κ link of `SwitchAlgebra`'s bookkeeping).

The repository's per-level certificate `KappaOne` asks that a ghosted window form have no negative plane (`NegPlaneG`): at most
one negative square. The sealed `RH.Bridge.VisibleZeros.offline_pair_negPlane` shows that an off-line zero pair adds a
hyperbolic term `conj(a u) b v + conj(b u) a v`, which with the photon's `-|ℓ₀|²` gives a negative plane. This file proves the
converse shape, in the switch's own unit, the hyperbolic plane: for `H ⊕ W` with `H` the Hermitian hyperbolic plane, the form has
no negative plane when `W` is positive, `H` itself carries a negative vector, and one negative vector in `W` gives a negative
plane. So "no negative plane" on `H ⊕ W` is exactly "`W` positive": one hyperbolic plane is one negative square, and κ = 1 is a
single switch plane over a positive remainder. Nothing here identifies a level's form with `H ⊕ W`.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/HyperbolicKappa.lean`.
Checked with the lean-lsp `lean_run_code` and `lake env lean` at the pin: every theorem below depends on at most
`[propext, Classical.choice, Quot.sound]`.
-/

namespace RH.ZQSwitch.Witt
open RH.BrandtTower Complex

variable {W : Type*} [AddCommGroup W] [Module ℂ W]







/-- If `fW` has nonnegative real part on the diagonal, the hyperbolic plane added to `fW` has no negative plane. One
hyperbolic plane over a positive part satisfies the `KappaOne` condition "no negative plane". -/
theorem no_negPlane_of_nonneg_vendored (fW : W → W → ℂ) (hW : ∀ w, 0 ≤ (fW w w).re) (u v : (ℂ × ℂ) × W) :
    ¬ NegPlaneG (plusHyp fW) u v := by
  rintro ⟨-, hneg⟩
  by_cases hu : u.1.1 = 0
  · have := hneg 1 0 (by simp)
    simp [plusHyp, hypH, hu] at this
    linarith [hW u.2]
  · have hab : ((v.1.1, -u.1.1) : ℂ × ℂ) ≠ 0 := by
      intro h; apply hu; have := congrArg Prod.snd h; simpa using this
    have := hneg v.1.1 (-u.1.1) hab
    have h0 : v.1.1 * u.1.1 + -u.1.1 * v.1.1 = 0 := by ring
    simp only [plusHyp, hypH, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this
    rw [h0] at this
    simp only [map_zero, zero_mul, mul_zero, zero_add] at this
    linarith [hW (v.1.1 • u.2 + -u.1.1 • v.2)]

omit [Module ℂ W] in
/-- The hyperbolic plane carries a negative vector: `((1, -1), 0)` has value `-2`. The one negative square is in the
switch plane. -/
theorem hyp_neg_vector_vendored (fW : W → W → ℂ) (hW0 : fW 0 0 = 0) :
    (plusHyp fW ((1, -1), 0) ((1, -1), 0)).re < 0 := by
  simp [plusHyp, hypH, hW0]

/-- For a sesquilinear `fW` with a vector `w` of negative real value, `((1, -1), 0)` and `((0, 0), w)` span a negative plane of
the hyperbolic plane added to `fW`. A second negative square anywhere breaks "no negative plane". -/
theorem negPlane_of_neg_vendored (fW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) (w : W) (hw : (fW w w).re < 0) :
    NegPlaneG (plusHyp (fun x y => fW x y)) ((1, -1), 0) ((0, 0), w) := by
  have hw0 : w ≠ 0 := by rintro rfl; simp at hw
  refine ⟨?_, ?_⟩
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrArg (fun x => x.1.1) hst
    have h2 := congrArg (fun x => x.2) hst
    simp at h1 h2
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | h2
    · exact h2
    · exact absurd h2 hw0
  · intro a b hab
    simp [plusHyp, hypH]
    have e : -(a.im * a.im) + -(a.re * a.re) + (-(a.im * a.im) + -(a.re * a.re)) +
        (b.re * (b.re * (fW w w).re + b.im * (fW w w).im) - b.im * (b.re * (fW w w).im + -(b.im * (fW w w).re)))
        = -2 * Complex.normSq a + Complex.normSq b * (fW w w).re := by
      simp [Complex.normSq_apply]; ring
    rw [e]
    have ha := Complex.normSq_nonneg a
    have hb := Complex.normSq_nonneg b
    by_cases h : a = 0
    · have hb0 : b ≠ 0 := by rintro rfl; exact hab (by simp [h])
      have := Complex.normSq_pos.mpr hb0
      nlinarith
    · have := Complex.normSq_pos.mpr h
      nlinarith

/-- For sesquilinear `fW`, the hyperbolic plane added to `fW` has no negative plane exactly when `fW` has nonnegative real part
on the diagonal: κ = 1 for `H ⊕ W` is positivity of `W`. -/
theorem no_negPlane_iff_vendored (fW : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ) :
    (∀ u v, ¬ NegPlaneG (plusHyp (fun x y => fW x y)) u v) ↔ ∀ w, 0 ≤ (fW w w).re := by
  constructor
  · intro h w
    by_contra hw
    exact h _ _ (negPlane_of_neg_vendored fW w (lt_of_not_ge hw))
  · intro hW u v
    exact no_negPlane_of_nonneg_vendored _ hW u v

end RH.ZQSwitch.Witt
