import OAI.Bridge.Hurwitz
import OAI.Bridge.DualCancel
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The photon sector: where ζ has to come from (2026-10-20)

`DualCancel` shows that a CM vector whose dual cancels carries nothing on a real character, the trivial
one included. So the CM cusp towers that reach `L(η, s)` for `η` of order ≥ 3 (`CMStrip`) cannot
reach `ζ`. In the Brandt module, `ζ` lives in the photon sector: the constant vector (Eisenstein),
with Hecke eigenvalue `σ₁(n)` at every level (Eichler: row sums `= σ₁(n)`).

* `photon_LSeries` (**proved**): the photon's complex-time evolution is `Σ σ₁(n) n^{−s} = ζ(s) ζ(s−1)`
  on `Re s > 2`. This is the σ-localization: `ζ` is in the photon's L-function, exactly, at every level.
* `PhotonTower` and `riemannHypothesis_of_photonTower` (**proved**): the frame for `ζ`. Take analytic
  `Φ_k` on `Re s > ½`, converging locally uniformly to OpenAI's `regularizedL η₀ = (s − 1)·L(η₀, s)`
  (`L(η₀, s) = ζ(s)·(…)`, with the photon's pole at `s = 1` removed). If each compact part of the
  half-plane is eventually zero-free for the `Φ_k`, local Hurwitz gives Mathlib's `RiemannHypothesis`.
* `photonTower_exists` (**open, `sorry`**): the target. Construct a photon tower that is eventually
  zero-free, non-circularly, from the photon sector. The trivial-character CM levels are the
  candidate: there `W` fixes `P`, so `D = S` and the dual does not cancel. Their dual term must be
  absorbed by the photon instead.
  As stated, this existence is equivalent to RH: the constant tower `Φ_k = regularizedL η₀` works if RH
  holds. So its content is the construction, not the existence.
-/

namespace OAI

noncomputable section
open Filter Topology ArithmeticFunction

namespace Bridge.PhotonSector
open SevenEighths SevenEighths.HeckeFamily Bridge.Hurwitz

/-- **The photon's complex-time evolution is `ζ(s) ζ(s − 1)`.** The photon (the constant vector) has
Hecke eigenvalues `σ₁(n)`, and `Σ σ₁(n) n^{−s} = ζ(s) ζ(s−1)` on `Re s > 2`. -/
theorem photon_LSeries {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((sigma 1 n : ℕ) : ℂ)) s = riemannZeta s * riemannZeta (s - 1) := by
  have h1 : 1 < s.re := by linarith
  have h2 : 1 < (s - 1).re := by simp; linarith
  have hzc : ⇑(zeta : ArithmeticFunction ℂ) = fun n => ((zeta n : ℕ) : ℂ) := by
    funext n; simp [natCoe_apply]
  have hσ : (fun n => ((sigma 1 n : ℕ) : ℂ)) =
      ⇑((zeta : ArithmeticFunction ℂ) * ((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)) := by
    funext n
    rw [← natCoe_mul, ← zeta_mul_pow_eq_sigma]
    simp [natCoe_apply]
  have hz : LSeriesSummable ⇑(zeta : ArithmeticFunction ℂ) s := by
    rw [hzc]; exact LSeriesSummable_zeta_iff.mpr h1
  have hpow_term : ∀ n : ℕ, LSeries.term ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s n =
      LSeries.term (fun n => ((zeta n : ℕ) : ℂ)) (s - 1) n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne']
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      simp [natCoe_apply, zeta_apply, hn.ne', Complex.cpow_sub _ _ hn0, Complex.cpow_one]
  have hpL : LSeries ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s = riemannZeta (s - 1) := by
    rw [LSeries, tsum_congr hpow_term, ← LSeries]
    exact LSeries_zeta_eq_riemannZeta h2
  have hps : LSeriesSummable ⇑((pow 1 : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s := by
    have := LSeriesSummable_zeta_iff.mpr h2
    unfold LSeriesSummable at this ⊢
    exact (summable_congr hpow_term).mpr this
  rw [hσ, LSeries_mul' hz hps, hpL, hzc, LSeries_zeta_eq_riemannZeta h1]

/-- **Why the photon (`DualCancel`).** On a CM orbit `G`, a vector whose dual cancels (`B` odd) is orthogonal to the
photon, the constant vector: `Σ_x c(x) = 0`. Its main coefficient puts zero weight on the trivial character, which
carries `ζ`. So the CM cusp towers cannot reach `ζ`; its weight at every level comes from the photon, whose
L-function is `ζ(s)ζ(s−1)` (`photon_LSeries`). -/
theorem cm_dual_cancel_orthogonal_photon {G : Type*} [AddCommGroup G] [Fintype G] (c : G → ℂ)
    (hB : ∀ g, DualCancel.B c (-g) = -DualCancel.B c g) :
    ∑ x, c x = 0 ∧ ∑ g, DualCancel.A c g = 0 := by
  refine ⟨DualCancel.sum_eq_zero_of_antisymm c hB, ?_⟩
  have h := DualCancel.main_weight_real_char_eq_zero c hB 1 (fun _ => by simp)
  simpa using h

/-- **The complex characters are the CM cusp side.** For `c = ψ` with `ψ² ≠ 1`, the dual cancels identically and the
main coefficient is `|G|·Σ_g ψ(g) R(g)`, the coefficient of `L(ψ, s)`; and `Σ_x ψ(x) = 0`, orthogonal to the photon. -/
theorem cm_char_cusp {G : Type*} [AddCommGroup G] [Fintype G] (ψ : AddChar G ℂ) (hψ : ψ * ψ ≠ 1)
    (R : G → ℂ) :
    DualCancel.dualCoeff (fun x => ψ x) R = 0 ∧
      DualCancel.mainCoeff (fun x => ψ x) R = (Fintype.card G : ℂ) * ∑ g, ψ g * R g ∧
      ∑ x, ψ x = 0 := by
  refine ⟨DualCancel.dualCoeff_char_eq_zero ψ hψ R, DualCancel.mainCoeff_char ψ R, ?_⟩
  apply AddChar.sum_eq_zero_of_ne_one
  rintro rfl
  exact hψ (by simp)

/-- The right half-plane `Re s > ½`. -/
abbrev U : Set ℂ := {s : ℂ | 1 / 2 < s.re}

/-- **A photon tower:** analytic functions on `Re s > ½` converging locally uniformly to OpenAI's
`regularizedL η₀ = (s − 1)·L(η₀, s)`. -/
structure PhotonTower where
  Φ : ℕ → ℂ → ℂ
  analytic : ∀ k, DifferentiableOn ℂ (Φ k) U
  converges : TendstoLocallyUniformlyOn Φ (HeckeReciprocal.regularizedL η₀) atTop U

/-- Each compact part of the half-plane is eventually zero-free for the tower. -/
def PhotonTower.LocallyZeroFree (T : PhotonTower) : Prop :=
  ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, T.Φ k z ≠ 0

/-- **The frame: an eventually zero-free photon tower gives RH.** -/
theorem riemannHypothesis_of_photonTower (T : PhotonTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis := by
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt (1 / 2)).isPreconnected
  have h20 : (2 : ℂ) ≠ 0 := by norm_num
  have h21 : (2 : ℂ) ≠ 1 := by norm_num
  have hreg2 : HeckeReciprocal.regularizedL η₀ 2 ≠ 0 := by
    rw [HeckeReciprocal.regularizedL_eq η₀ h20 h21]
    exact mul_ne_zero (by norm_num) (LFunction_ne_zero_of_one_lt_re η₀ (by norm_num))
  have hreg := hurwitz_ne_zero_local hU hUc T.analytic hzf T.converges
    (z₁ := 2) (by show (1 / 2 : ℝ) < (2 : ℂ).re; norm_num) hreg2
  apply CMTower.riemannHypothesis_of_zeta_ne_zero
  intro s hs
  by_cases h1 : s = 1
  · simpa [h1] using riemannZeta_one_ne_zero
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have hR := hreg s hs
  rw [HeckeReciprocal.regularizedL_eq η₀ hs0 h1] at hR
  have hH : LFunction η₀ s ≠ 0 := (mul_ne_zero_iff.mp hR).2
  rw [HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) hs0 h1] at hH
  have h' := (mul_ne_zero_iff.mp hH).1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h'

/-- **The target (open).** An eventually zero-free photon tower. As stated this is equivalent to RH, so
the work is a non-circular construction from the photon sector: the trivial-character CM levels, with
their uncancelled dual absorbed by the photon's `ζ(s) ζ(s−1)` (`photon_LSeries`). -/
theorem photonTower_exists : ∃ T : PhotonTower, T.LocallyZeroFree := by
  sorry

/-- RH, conditional on the open target. -/
theorem riemannHypothesis_of_photon : RiemannHypothesis := by
  obtain ⟨T, hT⟩ := photonTower_exists
  exact riemannHypothesis_of_photonTower T hT

end Bridge.PhotonSector

end

end OAI

#print axioms OAI.Bridge.PhotonSector.cm_dual_cancel_orthogonal_photon
#print axioms OAI.Bridge.PhotonSector.cm_char_cusp
#print axioms OAI.Bridge.PhotonSector.photon_LSeries
#print axioms OAI.Bridge.PhotonSector.riemannHypothesis_of_photonTower
#print axioms OAI.Bridge.PhotonSector.riemannHypothesis_of_photon
