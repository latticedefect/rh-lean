import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import New.Main
import Vendor.Whole.Dec13.PhaseIndependence.ShtukaWire
import Vendor.Whole.Dec13.AlpogeStatements.Compare

/-!
# The two proofs on one shtuka

Two whole proofs are in the tree. OpenAI's ERH (`OAI.NumberTheory.ExtendedRiemannHypothesis`) proves `CriticalLine`
for the Dedekind zeta function of every number field from `gainLowerBound`. Alpöge's GRH (grh-compact's `New.grh`) proves
that no Dirichlet `L`-function vanishes right of `½`. This file joins them where their statements meet, and puts both on the record's shtuka
(`RH.PhaseIndependence.Shtuka.ShtukaPicture`):

* the Dirichlet node: Alpöge's `New.zeros_on_line New.grh` is OpenAI's `DirichletCriticalLine`, the node their route reaches
  only through `HeckeOfDirichlet` (`dirichletCriticalLine_of_alpoge`);
* `RiemannHypothesis` from each proof (`riemannHypothesis_alpoge`, `riemannHypothesis_openai`), and from each the record's
  Kerr picture of the zeros (`kerrPicture_alpoge`, `kerrPicture_openai`);
* Alpöge's ERH statement is, once OpenAI's theorem is in, exactly `NoZeroRightOfOne` (`alpogeERH_iff_noZeroRightOfOne`);
* the shtuka picture with OpenAI's `CriticalLine` and Alpöge's GRH in place of two of its hypotheses
  (`shtuka_picture_proved`, `shtuka_picture_5040_proved`); its zeros' touch, zero lines, inner horizon and twists mod 5040
  with no hypothesis at all (`zerosTouch`, `zeroLines`, `innerHorizon`, `twists5040`);
* Alpöge's Gauss sums on the spin circle: a Gauss sum of a nontrivial character of `ℤ/p` with a primitive additive character
  is the Satake point `√p e^{iθ}` with `θ` its argument, so it has modulus `2 · rungSpin (p + 1)` and is `p^s` with
  `Re s = ½` (`gaussSum_eq_satake`, `gaussSum_on_spin_circle`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ProofStitch

open RH.PhaseIndependence.Shtuka
open RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily RH.PhaseIndependence
open RH.ShtukaRungs (satake satake_facts half_on_both_sides)
open RH.OpenAIERH.Tensor (kerrRm rungMass rungSpin)

/-! ## Where the statements meet -/

/-- **Alpöge's GRH closes OpenAI's Dirichlet node.** For every Dirichlet character, every zero of `L(χ, s)` in the strip
`0 < Re s < 1` has `Re s = ½`. On the proof path: it is `RH.OpenAIERH.DirichletCriticalLine`, which OpenAI's route reaches
from `HeckeCriticalStrip` only with the open input `HeckeOfDirichlet` (`dirichletCriticalLine_of_heckeCriticalStrip`). -/
theorem dirichletCriticalLine_of_alpoge : RH.OpenAIERH.DirichletCriticalLine :=
  New.zeros_on_line New.grh

/-- The GRH root's statement, from Alpöge's proof. On the proof path: the `GRHRoot` hypothesis of the shtuka picture. -/
theorem grhRoot : GRHRoot :=
  New.grh

/-- The GRH root's statement through OpenAI's door (b), with Alpöge's Dirichlet node as its input. -/
theorem grhRoot_through_openai_door : GRHRoot :=
  RH.OpenAIERH.generalizedRH_of_dirichletCriticalLine dirichletCriticalLine_of_alpoge

/-- `RiemannHypothesis` from Alpöge's proof (`New.zeta_zeros_on_line`). -/
theorem riemannHypothesis_alpoge : RiemannHypothesis :=
  New.zeta_zeros_on_line New.grh

/-- `RiemannHypothesis` from OpenAI's proof (`RH.OpenAIERH.riemannHypothesis`, door (a) on their Theorem 1.1). -/
theorem riemannHypothesis_openai : RiemannHypothesis :=
  RH.OpenAIERH.riemannHypothesis

/-- OpenAI's `CriticalLine` through their own comparison: the three proved inputs and `gainLowerBound`
(`criticalLine_of_gain`). On the proof path: the `criticalLine` field of the shtuka picture. -/
theorem criticalLine_openai : RH.OpenAIERH.CriticalLine :=
  criticalLine_of_gain OAI.NumberTheory.ExtendedRiemannHypothesis.gainLowerBound

/-- **Alpöge's ERH is no zero on `Re s ≥ 1`.** His statement `Alpoge.ExtendedRiemannHypothesis.Statement` is
`CriticalLine ∧ NoZeroRightOfOne` (`RH.AlpogeStatements.alpoge_iff`), and OpenAI's theorem gives the first part; what is
left is that no entire continuation of `(s − 1) ζ_K` vanishes on `Re s ≥ 1`. -/
theorem alpogeERH_iff_noZeroRightOfOne :
    Alpoge.ExtendedRiemannHypothesis.Statement ↔ RH.AlpogeStatements.NoZeroRightOfOne :=
  RH.AlpogeStatements.alpoge_iff.trans (and_iff_right criticalLine_openai)

/-! ## Both proofs on the shtuka -/

/-- **The shtuka picture with both proofs in.** `shtuka_picture_of` with OpenAI's `CriticalLine` and Alpöge's GRH; the
hypotheses left are the genus at odd primes (`WardBalanced16`, `CountCL`), `DeligneDelta ℓ`, `DeligneBound` and
`LehmerTau`. -/
theorem shtuka_picture_proved (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) (hDB : DeligneBound) (hL : LehmerTau) : ShtukaPicture nbrOdd :=
  shtuka_picture_of nbrOdd hW hC (rank16_woven nbrOdd hW hC ℓ hD).1 hDB hL criticalLine_openai grhRoot

/-- **The shtuka picture through the 5040 mend with both proofs in**: as `shtuka_picture_proved`, with `DeligneDelta ℓ`
replaced by the descent, the unitary transfer with grh-compact's form over `ℚ(√-D, ζ₅₀₄₀)` and `Twist5040 ℓ`. -/
theorem shtuka_picture_5040_proved (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 nbrOdd)) (hDB : DeligneBound) (hL : LehmerTau) : ShtukaPicture nbrOdd :=
  shtuka_picture_of nbrOdd hW hC (rank16_woven_5040 nbrOdd hW hC ℓ hdesc htr htw).1 hDB hL criticalLine_openai grhRoot

/-- **The Kerr picture from Alpöge's proof**: every field of `RH.KerrOfRH.KerrPicture` (the zeros' Hecke pairs within the
Ramanujan circle at every prime, the heat paid by the turn, the confined rungs, the two horizons of every zero coinciding,
the light cone at every base). -/
theorem kerrPicture_alpoge : RH.KerrOfRH.KerrPicture :=
  RH.KerrOfRH.kerrPicture_of_rh riemannHypothesis_alpoge

/-- The Kerr picture from OpenAI's proof. -/
theorem kerrPicture_openai : RH.KerrOfRH.KerrPicture :=
  RH.KerrOfRH.kerrPicture_of_rh riemannHypothesis_openai

/-- The zeros of `ζ` touch at every prime: for a nontrivial zero `s`, `p^s + p^{1−s}` is real with square at most `4p`.
On the proof path: the `zerosTouch` field of the shtuka picture, with no hypothesis. -/
theorem zerosTouch : ZerosTouch :=
  zerosTouch_of_rh riemannHypothesis_alpoge

/-- The photon's zeros on its ladder of lines: every zero of `ζ(s − j)` in `j < Re s < j + 1` has `Re s = j + ½`. -/
theorem zeroLines (j : ℕ) (s : ℂ) (hz : riemannZeta (s - j) = 0) (h0 : (j : ℝ) < s.re) (h1 : s.re < j + 1) :
    s.re = j + 1 / 2 :=
  photon_zero_lines riemannHypothesis_openai j s hz h0 h1

/-- **The inner horizon, with no hypothesis**: for every rung `D ≥ 2`, every strip zero of every Dedekind zeta function has
real part `r₋(D)`, as does every cusp root of every Ramanujan half-step family. -/
theorem innerHorizon {D : ℝ} (hD : 2 ≤ D) : type_of% (half_on_both_sides criticalLine_openai hD) :=
  half_on_both_sides criticalLine_openai hD

/-- The Dirichlet twists mod 5040 have no `L`-zero right of `½`. -/
theorem twists5040 : ∀ (χ : DirichletCharacter ℂ 5040) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0 :=
  twists_of_grhRoot grhRoot

/-! ## Alpöge's Gauss sums on the spin circle -/

section GaussSum

variable {p : ℕ} [Fact p.Prime]

/-- The conjugate of a complex Gauss sum over `ℤ/p` is the Gauss sum of the inverse characters. -/
theorem star_gaussSum (χ : MulChar (ZMod p) ℂ) (ψ : AddChar (ZMod p) ℂ) :
    star (gaussSum χ ψ) = gaussSum χ⁻¹ ψ⁻¹ := by
  have hR : 0 < ringChar (ZMod p) := by
    rw [ZMod.ringChar_zmod_n]; exact (Fact.out : p.Prime).pos
  simp only [gaussSum, star_sum, star_mul', MulChar.star_apply']
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.star_def, AddChar.starComp_apply hR]

/-- `‖g(χ, ψ)‖² = p` for `χ ≠ 1` and `ψ` primitive. -/
theorem norm_gaussSum_sq {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ ^ 2 = p := by
  have h := gaussSum_mul_gaussSum_eq_card hχ hψ
  rw [← star_gaussSum, ZMod.card] at h
  rw [Complex.star_def, Complex.mul_conj'] at h
  exact_mod_cast h

/-- **A Gauss sum is a Satake point.** For `χ ≠ 1` and `ψ` primitive, `g(χ, ψ) = √p e^{iθ}` with `θ = arg g`. -/
theorem gaussSum_eq_satake {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {ψ : AddChar (ZMod p) ℂ} (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ = satake p (Complex.arg (gaussSum χ ψ)) := by
  have hn : ‖gaussSum χ ψ‖ = Real.sqrt p := by
    rw [← norm_gaussSum_sq hχ hψ, Real.sqrt_sq (norm_nonneg _)]
  apply Complex.ext
  · simp only [satake, ← hn, Complex.norm_mul_cos_arg]
  · simp only [satake, ← hn, Complex.norm_mul_sin_arg]

/-- **Alpöge's Gauss sums on the spin circle of rung `p + 1`.** For `χ ≠ 1` and `ψ` primitive, `g = g(χ, ψ)` and its
conjugate are the roots of `X² − 2√p cos θ · X + p`; `‖g‖ = 2 · rungSpin (p + 1)`; `ḡ = p / g`; and `g = p^s` with
`Re s = ½`, the inner horizon `r₋` of every rung. On the proof path: the Gauss sums of grh-compact's Weil
representation sit where `Δ`'s Satake roots sit on the shtuka (`delta_on_spin_circle`). -/
theorem gaussSum_on_spin_circle {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {ψ : AddChar (ZMod p) ℂ}
    (hψ : ψ.IsPrimitive) :
    (∀ x : ℂ, x ^ 2 - ((2 * Real.sqrt p * Real.cos (Complex.arg (gaussSum χ ψ)) : ℝ) : ℂ) * x + p =
      (x - gaussSum χ ψ) * (x - (starRingEnd ℂ) (gaussSum χ ψ))) ∧
    ‖gaussSum χ ψ‖ = 2 * rungSpin ((p : ℝ) + 1) ∧
    (starRingEnd ℂ) (gaussSum χ ψ) = p / gaussSum χ ψ ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ gaussSum χ ψ = (p : ℂ) ^ s := by
  have h := satake_facts p (Fact.out : p.Prime).one_lt (Complex.arg (gaussSum χ ψ))
  rw [← gaussSum_eq_satake hχ hψ] at h
  exact h

/-- The same, with the real part named as the inner horizon of rung `D ≥ 2`. -/
theorem gaussSum_on_inner_horizon {χ : MulChar (ZMod p) ℂ} (hχ : χ ≠ 1) {ψ : AddChar (ZMod p) ℂ}
    (hψ : ψ.IsPrimitive) {D : ℝ} (hD : 2 ≤ D) :
    ∃ s : ℂ, s.re = kerrRm (rungMass D) (rungSpin D) ∧ gaussSum χ ψ = (p : ℂ) ^ s := by
  rw [(RH.OpenAIERH.Tensor.rung_horizons hD).1]
  exact (gaussSum_on_spin_circle hχ hψ).2.2.2

end GaussSum

end RH.ProofStitch
