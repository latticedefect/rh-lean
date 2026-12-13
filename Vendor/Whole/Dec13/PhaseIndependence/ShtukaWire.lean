import Mathlib
import Vendor.Whole.Dec13.PhaseIndependence.DeltaAngles
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch
import Vendor.Dec12.Rank16Count
import Theorems.Thm_RH_GluedGenus_clSpectrum_of_count
import Theorems.Thm_RH_GluedGenus_eigenvalue_rank8
import Theorems.Thm_RH_Rank16Holonomy_cyclotomicAt
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaRungs
import Vendor.Whole.Dec13.AlpogeStatements.CompareKerr
import OAI.NumberTheory.ExtendedRiemannHypothesis.Comparison.CriticalLine
import OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.CriticalStrip
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Theorem
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Digit.Exists
import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Theorem
import Theorems.Thm_RH_generalized_riemann_hypothesis

/-!
# ShtukaWire: the touch, the phases, ERH and the GRH root on the shtuka

The shtuka is the glued genus's global holonomy `RH.GluedGenus.GlobalHolonomy G`, one object across the dimensions `8k`
(`RH.ShtukaFamily.Shtuka k`; `shtukaOne` is `rank8`, `shtukaTwo` is `rank16 nbrOdd`), whose gluing at `ℓ` is a half-step
family with the rungs `ℓ + 1` (`RH.ShtukaRungs`). At a prime `p` the Frobenius roots are the horizons of that prime's black
hole: a root that is a power of `p` is a boost at a multiple of the touch `touch(p + 1) = ½ log p` (photon); a pair
`p^{w/2} e^{±iθ}` is a twist at the real angle `θ` inside the touch (matter), on the spin circle of rung `p^w + 1`.

One theorem per join:
* rank 8, the member `k = 1` (`rank8_photon`, `rank8_rung_touch`): woven, every eigen-system is the photon
  `photonCount 8 p = p³(2 + 2cosh 2τ + 2cosh 4τ + 2cosh 6τ)`, `τ = touch(p + 1)`, which is the rung-8 ladder pair
  `p³([7] + [1])` at `√p`;
* rank 16, the member `k = 2`: woven through `DeligneDelta ℓ` (`rank16_woven`, `RH.ShtukaFamily.shtuka_two`) or through
  grh-compact's form and `Twist5040` (`rank16_woven_5040`, `RH.ShtukaFamily.globalHolonomy_of_5040`); the cusp below the
  photon from the spectrum alone (`rank16_cusp_below_photon`); the gap from Deligne's touch (`gap16_of_deligne`,
  `RH.ShtukaFamily.gap16_ge_touch`);
* `Δ` on the rung (`delta_on_spin_circle`, `delta_on_inner_horizon`): under Deligne's bound the Hecke polynomial
  `X² − τ(p)X + p¹¹` has the roots `p^{11/2} e^{±iθ_p}` on the spin circle of rung `p¹¹ + 1`, `= (p¹¹)^s` with `Re s = ½`,
  the inner horizon of every rung; the phases are `RH.PhaseIndependence.delta_phases_of_deligne_lehmer`;
* ERH, Alpöge's statement and OpenAI's from the port (`GainLowerBound`): the zeros of `ζ` touch at every prime
  (`zerosTouch_of_*`), the photon's zero lines (`zeroLines_of_*`, `RH.ShtukaFamily.photon_zero_lines`), the Hecke and Artin
  strips (`strips_of_*`) and the inner horizon `½` on both sides (`half_of_*`, `RH.ShtukaRungs.half_on_both_sides`);
* the GRH root (`grhRoot_eq`, `twists_of_grhRoot`): the Dirichlet twists mod 5040.

`ShtukaPicture` gathers them; `shtuka_picture` and its three variants take the open nodes as named hypotheses (either way to
rank 16's fabric, either ERH). ERH does the work for the zeros, the strips and the critical line; none for the fabric, for
`Δ`'s touch (Deligne) or for the phases (Deligne and Lehmer).
-/

set_option autoImplicit false

noncomputable section

namespace RH.PhaseIndependence.Shtuka

open RH.GluedGenus RH.Rank16Holonomy RH.ShtukaFamily RH.PhaseIndependence RH.TouchStep
open RH.ShtukaRungs (satake satake_facts e8_rung_on_genus half_on_both_sides)
open RH.OpenAIERH.Tensor (kerrRm rungMass rungSpin rung_horizons)
open OAI.NumberTheory.ExtendedRiemannHypothesis (CriticalLine GainLowerBound HeckeCriticalStrip ArtinCriticalStrip
  critical_line_of_comparison hasDigitPrimes arithmeticBound heckeCriticalStrip_of_criticalLine
  artinCriticalStrip_of_criticalLine)
open scoped Real

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## The open nodes as propositions -/

/-- The GRH root, restated in Mathlib's objects (`grhRoot_eq`: it is the type of `RH.generalized_riemann_hypothesis`). -/
def GRHRoot : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

theorem grhRoot_eq : GRHRoot = type_of% @RH.generalized_riemann_hypothesis := rfl

/-- The zeros of `ζ` touch at every prime: for a nontrivial zero `s`, the Hecke pair `p^s + p^{1−s}` is real with square at
most `4p`. On the shtuka: `ζ` is the `L`-function of the trivial piece `ε⁰` of every member's photon. -/
def ZerosTouch : Prop :=
  ∀ p : ℕ, p.Prime → ∀ s : ℂ, riemannZeta s = 0 → (¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) → s ≠ 1 →
    (RH.LightCone.lam p s).im = 0 ∧ (RH.LightCone.lam p s).re ^ 2 ≤ 4 * p

/-! ## Rank 8, the member `k = 1`: woven, every root a boost -/

/-- The rank-8 trace in touch form: `1 + p + ⋯ + p⁶ + p³ = p³(2 + 2cosh 2τ + 2cosh 4τ + 2cosh 6τ)`, `τ = touch(p + 1)`. -/
theorem e8Neighbours_photon {p : ℕ} (hp : p.Prime) :
    (e8Neighbours p : ℝ) = (p : ℝ) ^ 3 * (2 + 2 * Real.cosh (2 * touch ((p : ℝ) + 1)) +
      2 * Real.cosh (4 * touch ((p : ℝ) + 1)) + 2 * Real.cosh (6 * touch ((p : ℝ) + 1))) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have ht : touch ((p : ℝ) + 1) = Real.log p / 2 := by
    rw [touch_eq (by linarith), add_sub_cancel_right]
  have c1 : Real.cosh (2 * (Real.log p / 2)) = ((p : ℝ) + (p : ℝ)⁻¹) / 2 := by
    rw [show 2 * (Real.log p / 2) = Real.log p by ring, Real.cosh_log hp0]
  have c2 : Real.cosh (4 * (Real.log p / 2)) = ((p : ℝ) ^ 2 + ((p : ℝ) ^ 2)⁻¹) / 2 := by
    rw [show 4 * (Real.log p / 2) = Real.log ((p : ℝ) ^ 2) by rw [Real.log_pow]; push_cast; ring,
      Real.cosh_log (by positivity)]
  have c3 : Real.cosh (6 * (Real.log p / 2)) = ((p : ℝ) ^ 3 + ((p : ℝ) ^ 3)⁻¹) / 2 := by
    rw [show 6 * (Real.log p / 2) = Real.log ((p : ℝ) ^ 3) by rw [Real.log_pow]; push_cast; ring,
      Real.cosh_log (by positivity)]
  rw [ht, c1, c2, c3]
  simp only [e8Neighbours, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  field_simp
  ring

/-- **Rank 8** (unconditional): the member `k = 1` is woven (`RH.ShtukaFamily.shtuka_one`), and every eigen-system is the
photon (`rank8_only_photon`), whose trace at `p` is the touch form: every Frobenius root is a power of `p`, a boost at a
multiple of the touch, with no matter phase. -/
theorem rank8_photon :
    GlobalHolonomy rank8 ∧ ∀ f a, IsHeckeEigen rank8 f a → ∀ p, p.Prime →
      a p = photonCount 8 p ∧
      (a p : ℝ) = (p : ℝ) ^ 3 * (2 + 2 * Real.cosh (2 * touch ((p : ℝ) + 1)) +
        2 * Real.cosh (4 * touch ((p : ℝ) + 1)) + 2 * Real.cosh (6 * touch ((p : ℝ) + 1))) :=
  ⟨shtuka_one.2.1, fun _ _ h p hp => ⟨rank8_only_photon h p hp, by
    rw [eigenvalue_rank8 h hp, Rat.cast_natCast]; exact e8Neighbours_photon hp⟩⟩

/-- **The rung-8 ladders are the touch**: at every prime the rank-8 photon as the doubled horizons `[7] ⊕ [1]` of rung 8 at
`√p`, centred at `rotationPlanes 8 = 3` (`RH.ShtukaRungs.e8_rung_on_genus`), is `p³(2 + 2cosh 2τ + 2cosh 4τ + 2cosh 6τ)`,
`τ = touch(p + 1)`. It reads the rung's ladder lengths as boosts at multiples of the touch. -/
theorem rank8_rung_touch {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ rotationPlanes 8 * (ladder 7 (Real.sqrt p) + ladder 1 (Real.sqrt p)) =
      (p : ℝ) ^ 3 * (2 + 2 * Real.cosh (2 * touch ((p : ℝ) + 1)) +
        2 * Real.cosh (4 * touch ((p : ℝ) + 1)) + 2 * Real.cosh (6 * touch ((p : ℝ) + 1))) := by
  rw [e8_rung_on_genus.2.2.2.2.2.2 p hp.pos]
  exact e8Neighbours_photon hp

/-! ## Rank 16, the member `k = 2`: the fabric, the photon's side, the gap -/

/-- **Rank 16, the fabric through `ρ_Δ`**: with Ward and reciprocity of the neighbour data at every prime
(`WardBalanced16`), the `D16⁺`-neighbour count at every odd prime (`CountCL`) and Deligne's `ρ_Δ` at one prime `ℓ`
(`DeligneDelta ℓ`), the member `k = 2` is woven (`RH.ShtukaFamily.shtuka_two`), its spectrum at every odd prime is the
Chenevier–Lannes one, and the cyclotomic character it uses is proved (`cyclotomicAt`). -/
theorem rank16_woven (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) :
    GlobalHolonomy (rank16 nbrOdd) ∧ CLSpectrum nbrOdd ∧ CyclotomicAt ℓ :=
  ⟨(shtuka_two nbrOdd (clSpectrum_of_count nbrOdd hW hC) ℓ hD).2, clSpectrum_of_count nbrOdd hW hC, cyclotomicAt ℓ⟩

/-- **Rank 16, the fabric through the 5040 mend**: with `WardBalanced16`, `CountCL`, the descent `QuadraticDescent 16 ℓ`,
over every `ℚ(√-D)` a unitary transfer with grh-compact's theorem over `ℚ(√-D, ζ₅₀₄₀)`, and `Twist5040 ℓ`, the member
`k = 2` is woven (`RH.ShtukaFamily.globalHolonomy_of_5040`), with its spectrum and its photon's Galois representation
(`RH.ShtukaFamily.photon_woven`). -/
theorem rank16_woven_5040 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 nbrOdd)) :
    GlobalHolonomy (rank16 nbrOdd) ∧ CLSpectrum nbrOdd ∧
      HasGaloisRep (rank16 nbrOdd).rank (fun p => (photonCount (8 * 2) p : ℚ)) :=
  ⟨globalHolonomy_of_5040 (shtukaTwo nbrOdd (clSpectrum_of_count nbrOdd hW hC)) ℓ hdesc htr htw,
    clSpectrum_of_count nbrOdd hW hC,
    photon_woven (shtukaTwo nbrOdd (clSpectrum_of_count nbrOdd hW hC)) (by norm_num)⟩

/-- **The rank-16 cusp below the photon, the photon's side of the touch** (no Deligne): with the spectrum, at every prime
`τ(p) ≤ 1 + p¹¹ = 2√(p¹¹) cosh(touch(p¹¹ + 1))`. The cusp never passes the photon of weight 12; the other side of the touch
is Deligne's (`gap16_of_deligne`). -/
theorem rank16_cusp_below_photon (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hCL : CLSpectrum nbrOdd) {p : ℕ}
    (hp : p.Prime) :
    (tau p : ℝ) ≤ 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cosh (touch (((p ^ 11 : ℕ) : ℝ) + 1)) := by
  have h := tau_le_of_spectrum nbrOdd hCL p hp
  have hq : 1 < p ^ 11 := Nat.one_lt_pow (by norm_num) hp.one_lt
  have ht := touch_equation hq
  have e : 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cosh (touch (((p ^ 11 : ℕ) : ℝ) + 1)) =
      ((p ^ 11 : ℕ) : ℝ) + 1 := by linear_combination 4 * ht
  rw [e]
  have h' : ((tau p : ℚ) : ℝ) ≤ ((1 + (p : ℚ) ^ 11 : ℚ) : ℝ) := by exact_mod_cast h
  push_cast at h' ⊢
  linarith

/-- `√(p¹¹) = p^{11/2}`: Deligne's bound in `RH.ShtukaFamily.gap16_ge_touch`'s form. -/
theorem sqrt_pow_eleven (p : ℕ) : Real.sqrt ((p : ℝ) ^ 11) = (p : ℝ) ^ ((11 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]; norm_num

/-- **The rank-16 gap from Deligne's touch**: under `DeligneBound`, at every prime the gap of the member `k = 2` is at least
`(1 + p + p² + p³)(p^{11/2} − 1)² > 0` (`RH.ShtukaFamily.gap16_ge_touch`). -/
theorem gap16_of_deligne (hDB : DeligneBound) {p : ℕ} (hp : p.Prime) :
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 :=
  gap16_ge_touch p hp.two_le (by rw [sqrt_pow_eleven]; exact hDB p hp)

/-! ## `Δ` on the rung -/

/-- **`Δ`'s roots on the spin circle of rung `p¹¹ + 1`** (Deligne): under `DeligneBound`, at every prime the Hecke polynomial
of `Δ`, `X² − τ(p)X + p¹¹`, is `(X − α)(X − ᾱ)` with `α = p^{11/2} e^{iθ_p}` (`RH.ShtukaRungs.satake` at the angle
`deltaAngle p`); `|α|` is twice the spin of rung `p¹¹ + 1`, `ᾱ = p¹¹/α` (the rung's inversion), and `α = (p¹¹)^s` with
`Re s = ½`. It puts the matter of the member `k = 2` on the rungs of `RH.ShtukaRungs`. -/
theorem delta_on_spin_circle (hDB : DeligneBound) {p : ℕ} (hp : p.Prime) :
    (∀ x : ℂ, x ^ 2 - (tau p : ℂ) * x + ((p ^ 11 : ℕ) : ℂ) =
      (x - satake (p ^ 11) (deltaAngle p)) * (x - (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)))) ∧
    ‖satake (p ^ 11) (deltaAngle p)‖ = 2 * rungSpin (((p ^ 11 : ℕ) : ℝ) + 1) ∧
    (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)) = ((p ^ 11 : ℕ) : ℂ) / satake (p ^ 11) (deltaAngle p) ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s := by
  obtain ⟨h1, h2, h3, h4⟩ := satake_facts (p ^ 11) (Nat.one_lt_pow (by norm_num) hp.one_lt) (deltaAngle p)
  have ht : ((2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) : ℝ) : ℂ) = (tau p : ℂ) := by
    rw [← (delta_touch_of_deligne hDB hp).1]; norm_cast
  refine ⟨fun x => ?_, h2, h3, h4⟩
  rw [← ht]
  exact h1 x

/-- **`Δ` on the inner horizon of every rung**: under `DeligneBound`, for every rung `D ≥ 2` and prime `p`, `Δ`'s root
`α = (p¹¹)^s` has `Re s = r₋(D)`, the inner horizon of rung `D` (`RH.OpenAIERH.Tensor.rung_horizons`). -/
theorem delta_on_inner_horizon (hDB : DeligneBound) {D : ℝ} (hD : 2 ≤ D) {p : ℕ} (hp : p.Prime) :
    ∃ s : ℂ, s.re = kerrRm (rungMass D) (rungSpin D) ∧
      satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s := by
  rw [(rung_horizons hD).1]
  exact (delta_on_spin_circle hDB hp).2.2.2

/-! ## ERH: the zeros of `ζ` touch, the zero lines, the strips, the inner horizon -/

/-- RH gives the zeros' touch at every prime (`RH.KerrOfRH.kerrPicture_of_rh`). -/
theorem zerosTouch_of_rh (h : RiemannHypothesis) : ZerosTouch := fun p hp s h0 htriv h1 =>
  (RH.KerrOfRH.kerrPicture_of_rh h).zeros_confined_every_base p (by exact_mod_cast hp.one_lt) s h0 htriv h1

/-- **OpenAI's ERH from the port**: their three proved inputs (`Primes.primeTarget`, `hasDigitPrimes`, `arithmeticBound`) and
the one open input `GainLowerBound` give `CriticalLine` (`critical_line_of_comparison`). -/
theorem criticalLine_of_gain (hG : GainLowerBound) : CriticalLine :=
  critical_line_of_comparison OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.primeTarget hasDigitPrimes
    arithmeticBound hG

/-- The record's `CriticalLine` (`RH.OpenAIERH.CriticalLine`, OpenAI's proposition) gives `RiemannHypothesis`. -/
theorem riemannHypothesis_of_criticalLine (h : RH.OpenAIERH.CriticalLine) : RiemannHypothesis :=
  OAI.NumberTheory.ExtendedRiemannHypothesis.CriticalLine.riemannHypothesis h

/-- The record's `CriticalLine` gives the Hecke and Artin strips (the port's doors). -/
theorem strips_of_criticalLine (h : RH.OpenAIERH.CriticalLine) : HeckeCriticalStrip ∧ ArtinCriticalStrip :=
  ⟨heckeCriticalStrip_of_criticalLine h, artinCriticalStrip_of_criticalLine h⟩

/-- **Alpöge's ERH**: `Alpoge.ExtendedRiemannHypothesis.Statement` makes the zeros of `ζ` touch at every prime
(`RH.AlpogeStatements.kerrPicture_of_alpoge`). -/
theorem zerosTouch_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) : ZerosTouch := fun p hp s h0 htriv h1 =>
  (RH.AlpogeStatements.kerrPicture_of_alpoge h).zeros_confined_every_base p (by exact_mod_cast hp.one_lt) s h0 htriv h1

/-- **Alpöge's ERH gives OpenAI's strips**: through `RH.AlpogeStatements.criticalLine_of_alpoge`, every finite-order Hecke
`L`-function and every Artin `L`-function has its strip zeros on the line. -/
theorem strips_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) :
    HeckeCriticalStrip ∧ ArtinCriticalStrip :=
  strips_of_criticalLine (RH.AlpogeStatements.criticalLine_of_alpoge h)

/-- **Alpöge's ERH puts the photon's zeros on its ladder of lines**: every zero of `ζ(s − j)` in the strip
`j < Re s < j + 1` has `Re s = j + ½` (`RH.ShtukaFamily.photon_zero_lines`). -/
theorem zeroLines_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) (j : ℕ) (s : ℂ)
    (hz : riemannZeta (s - j) = 0) (h0 : (j : ℝ) < s.re) (h1 : s.re < j + 1) : s.re = j + 1 / 2 :=
  photon_zero_lines (RH.AlpogeStatements.riemannHypothesis_of_alpoge h) j s hz h0 h1

/-- **Alpöge's ERH, the inner horizon on both sides** (`RH.ShtukaRungs.half_on_both_sides`): for every rung `D ≥ 2`, every
strip zero of every Dedekind zeta function has real part `r₋(D) = ½`, as do the cusp roots of every Ramanujan half-step
family. -/
theorem half_of_alpoge (h : Alpoge.ExtendedRiemannHypothesis.Statement) {D : ℝ} (hD : 2 ≤ D) :
    type_of% (half_on_both_sides (RH.AlpogeStatements.criticalLine_of_alpoge h) hD) :=
  half_on_both_sides (RH.AlpogeStatements.criticalLine_of_alpoge h) hD

/-- OpenAI's ERH (from `GainLowerBound`) makes the zeros of `ζ` touch at every prime. -/
theorem zerosTouch_of_gain (hG : GainLowerBound) : ZerosTouch :=
  zerosTouch_of_rh (riemannHypothesis_of_criticalLine (criticalLine_of_gain hG))

/-- OpenAI's ERH (from `GainLowerBound`) gives the Hecke and Artin strips (the port's doors). -/
theorem strips_of_gain (hG : GainLowerBound) : HeckeCriticalStrip ∧ ArtinCriticalStrip :=
  strips_of_criticalLine (criticalLine_of_gain hG)

/-- OpenAI's ERH (from `GainLowerBound`) puts the photon's zeros on its ladder of lines (`photon_zero_lines`). -/
theorem zeroLines_of_gain (hG : GainLowerBound) (j : ℕ) (s : ℂ) (hz : riemannZeta (s - j) = 0)
    (h0 : (j : ℝ) < s.re) (h1 : s.re < j + 1) : s.re = j + 1 / 2 :=
  photon_zero_lines (riemannHypothesis_of_criticalLine (criticalLine_of_gain hG)) j s hz h0 h1

/-- OpenAI's ERH (from `GainLowerBound`), the inner horizon on both sides (`RH.ShtukaRungs.half_on_both_sides`). -/
theorem half_of_gain (hG : GainLowerBound) {D : ℝ} (hD : 2 ≤ D) :
    type_of% (half_on_both_sides (criticalLine_of_gain hG) hD) :=
  half_on_both_sides (criticalLine_of_gain hG) hD

/-! ## The GRH root: the Dirichlet twists -/

/-- **The GRH root on the shtuka**: the Dirichlet characters mod 5040, the twists by which grh-compact's form leaves the
matter undetermined (`RH.ShtukaFamily.Twist5040`), have no `L`-zero right of the line. It fixes no twist. -/
theorem twists_of_grhRoot (h : GRHRoot) :
    ∀ (χ : DirichletCharacter ℂ 5040) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
      DirichletCharacter.LFunction χ s ≠ 0 :=
  fun χ s => h 5040 χ s

/-! ## The whole picture -/

/-- The picture of the rank-8 and rank-16 shtuka: every black hole touches, the fabric is woven, the phases are
independent, and the zeros sit on the rungs' inner horizon. -/
structure ShtukaPicture (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) : Prop where
  /-- Rank 8 is woven (unconditional). -/
  woven8 : GlobalHolonomy rank8
  /-- Rank 8 is pure photon, in touch form (unconditional). -/
  photon8 : ∀ f a, IsHeckeEigen rank8 f a → ∀ p : ℕ, p.Prime →
    a p = photonCount 8 p ∧
    (a p : ℝ) = (p : ℝ) ^ 3 * (2 + 2 * Real.cosh (2 * touch ((p : ℝ) + 1)) +
      2 * Real.cosh (4 * touch ((p : ℝ) + 1)) + 2 * Real.cosh (6 * touch ((p : ℝ) + 1)))
  /-- The rung-8 ladders are the touch (unconditional). -/
  rung8 : ∀ p : ℕ, p.Prime →
    (p : ℝ) ^ rotationPlanes 8 * (ladder 7 (Real.sqrt p) + ladder 1 (Real.sqrt p)) =
      (p : ℝ) ^ 3 * (2 + 2 * Real.cosh (2 * touch ((p : ℝ) + 1)) +
        2 * Real.cosh (4 * touch ((p : ℝ) + 1)) + 2 * Real.cosh (6 * touch ((p : ℝ) + 1)))
  /-- Rank 16's photon is woven (`WardBalanced16`, `CountCL`). -/
  photonWoven16 : HasGaloisRep (rank16 nbrOdd).rank (fun p => (photonCount (8 * 2) p : ℚ))
  /-- Rank 16 is woven (through `DeligneDelta ℓ` or through `Twist5040 ℓ`). -/
  woven16 : GlobalHolonomy (rank16 nbrOdd)
  /-- Rank 16's spectrum at every odd prime (`WardBalanced16`, `CountCL`). -/
  spectrum16 : CLSpectrum nbrOdd
  /-- The cusp stays on the photon's side (`WardBalanced16`, `CountCL`; no Deligne). -/
  photonSide16 : ∀ p : ℕ, p.Prime →
    (tau p : ℝ) ≤ 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cosh (touch (((p ^ 11 : ℕ) : ℝ) + 1))
  /-- Rank 16's gap from Deligne's touch (`DeligneBound`). -/
  massGap16 : ∀ p : ℕ, p.Prime →
    (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2 ≤ (gap16 p : ℝ) ∧
      0 < (1 + p + p ^ 2 + p ^ 3) * (Real.sqrt ((p : ℝ) ^ 11) - 1) ^ 2
  /-- `Δ`'s matter touches at a real angle with algebraic phase (`DeligneBound`). -/
  matterTouch16 : ∀ p : ℕ, p.Prime →
    (tau p : ℝ) = 2 * Real.sqrt ((p ^ 11 : ℕ) : ℝ) * Real.cos (deltaAngle p) ∧
      Complex.exp ((deltaAngle p : ℂ) * Complex.I) ∈ ℚ̄
  /-- `Δ`'s roots on the spin circle of rung `p¹¹ + 1`, at `Re s = ½` (`DeligneBound`). -/
  spinCircle16 : ∀ p : ℕ, p.Prime →
    (∀ x : ℂ, x ^ 2 - (tau p : ℂ) * x + ((p ^ 11 : ℕ) : ℂ) =
      (x - satake (p ^ 11) (deltaAngle p)) * (x - (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)))) ∧
    ‖satake (p ^ 11) (deltaAngle p)‖ = 2 * rungSpin (((p ^ 11 : ℕ) : ℝ) + 1) ∧
    (starRingEnd ℂ) (satake (p ^ 11) (deltaAngle p)) = ((p ^ 11 : ℕ) : ℂ) / satake (p ^ 11) (deltaAngle p) ∧
    ∃ s : ℂ, s.re = 1 / 2 ∧ satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s
  /-- `Δ`'s phases are independent with `π` at every finite set of primes (`DeligneBound`, `LehmerTau`). -/
  phases16 : ∀ (ι : Type) [Fintype ι] (p : ι → ℕ), (∀ j, (p j).Prime) → Function.Injective p →
    LinearIndependent ℚ (fun o : Option ι => Option.elim o π (fun j => deltaAngle (p j)))
  /-- ERH at every number field (`CriticalLine`). -/
  criticalLine : RH.OpenAIERH.CriticalLine
  /-- The zeros of `ζ` (the trivial piece of every photon) touch at every prime (ERH). -/
  zerosTouch : ZerosTouch
  /-- The photon's zeros on its ladder of lines `Re s = j + ½` (ERH). -/
  zeroLines : ∀ (j : ℕ) (s : ℂ), riemannZeta (s - j) = 0 → (j : ℝ) < s.re → s.re < j + 1 → s.re = j + 1 / 2
  /-- The Hecke and Artin strips (ERH). -/
  strips : HeckeCriticalStrip ∧ ArtinCriticalStrip
  /-- The Dirichlet twists mod 5040 have no `L`-zero right of the line (the GRH root). -/
  twists : ∀ (χ : DirichletCharacter ℂ 5040) (s : ℂ), 1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) →
    DirichletCharacter.LFunction χ s ≠ 0

/-- **The inner horizon on three sides of the picture**: for every rung `D ≥ 2`, `r₋(D) = ½` is the real part of `Δ`'s
exponent at every prime, of every strip zero of every Dedekind zeta function, and of every cusp root of every Ramanujan
half-step family (`RH.ShtukaRungs.half_on_both_sides`). -/
theorem ShtukaPicture.innerHorizon {nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ} (P : ShtukaPicture nbrOdd) {D : ℝ} (hD : 2 ≤ D) :
    (∀ p : ℕ, p.Prime → ∃ s : ℂ, s.re = kerrRm (rungMass D) (rungSpin D) ∧
      satake (p ^ 11) (deltaAngle p) = ((p ^ 11 : ℕ) : ℂ) ^ s) ∧
    type_of% (half_on_both_sides P.criticalLine hD) := by
  refine ⟨fun p hp => ?_, half_on_both_sides P.criticalLine hD⟩
  rw [(rung_horizons hD).1]
  exact (P.spinCircle16 p hp).2.2.2

/-- The picture from the nodes: rank 16 woven (either way), `DeligneBound`, `LehmerTau`, ERH as `CriticalLine` and the GRH
root. -/
theorem shtuka_picture_of (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (hwoven : GlobalHolonomy (rank16 nbrOdd)) (hDB : DeligneBound) (hL : LehmerTau)
    (hCL : RH.OpenAIERH.CriticalLine) (hGRH : GRHRoot) : ShtukaPicture nbrOdd where
  woven8 := rank8_photon.1
  photon8 := rank8_photon.2
  rung8 := fun _ hp => rank8_rung_touch hp
  photonWoven16 := photon_woven (shtukaTwo nbrOdd (clSpectrum_of_count nbrOdd hW hC)) (by norm_num)
  woven16 := hwoven
  spectrum16 := clSpectrum_of_count nbrOdd hW hC
  photonSide16 := fun _ hp => rank16_cusp_below_photon nbrOdd (clSpectrum_of_count nbrOdd hW hC) hp
  massGap16 := fun _ hp => gap16_of_deligne hDB hp
  matterTouch16 := fun _ hp => delta_touch_of_deligne hDB hp
  spinCircle16 := fun _ hp => delta_on_spin_circle hDB hp
  phases16 := fun _ _ p hp hinj => delta_phases_of_deligne_lehmer hDB hL p hp hinj
  criticalLine := hCL
  zerosTouch := zerosTouch_of_rh (riemannHypothesis_of_criticalLine hCL)
  zeroLines := fun j s hz h0 h1 => photon_zero_lines (riemannHypothesis_of_criticalLine hCL) j s hz h0 h1
  strips := strips_of_criticalLine hCL
  twists := twists_of_grhRoot hGRH

/-- **The whole picture, with OpenAI's ERH**: the open nodes `WardBalanced16`, `CountCL` (the genus at odd primes),
`DeligneDelta ℓ` (`ρ_Δ`), `DeligneBound` (Ramanujan for `Δ`), `LehmerTau`, `GainLowerBound` (OpenAI's ERH) and the GRH root,
as hypotheses. -/
theorem shtuka_picture (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) (hDB : DeligneBound) (hL : LehmerTau) (hG : GainLowerBound)
    (hGRH : GRHRoot) : ShtukaPicture nbrOdd :=
  shtuka_picture_of nbrOdd hW hC (rank16_woven nbrOdd hW hC ℓ hD).1 hDB hL (criticalLine_of_gain hG) hGRH

/-- **The whole picture, with Alpöge's ERH** in place of `GainLowerBound`. -/
theorem shtuka_picture_of_alpoge (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hD : DeligneDelta ℓ) (hDB : DeligneBound) (hL : LehmerTau)
    (hA : Alpoge.ExtendedRiemannHypothesis.Statement) (hGRH : GRHRoot) : ShtukaPicture nbrOdd :=
  shtuka_picture_of nbrOdd hW hC (rank16_woven nbrOdd hW hC ℓ hD).1 hDB hL
    (RH.AlpogeStatements.criticalLine_of_alpoge hA) hGRH

/-- **The whole picture through the 5040 mend, with OpenAI's ERH**: as `shtuka_picture`, with `DeligneDelta ℓ` replaced by
the descent, the unitary transfer with grh-compact's form over `ℚ(√-D, ζ₅₀₄₀)` and `Twist5040 ℓ`. -/
theorem shtuka_picture_5040 (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd) (hC : CountCL nbrOdd)
    (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 nbrOdd)) (hDB : DeligneBound) (hL : LehmerTau) (hG : GainLowerBound)
    (hGRH : GRHRoot) : ShtukaPicture nbrOdd :=
  shtuka_picture_of nbrOdd hW hC (rank16_woven_5040 nbrOdd hW hC ℓ hdesc htr htw).1 hDB hL
    (criticalLine_of_gain hG) hGRH

/-- **The whole picture through the 5040 mend, with Alpöge's ERH.** -/
theorem shtuka_picture_5040_of_alpoge (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : WardBalanced16 nbrOdd)
    (hC : CountCL nbrOdd) (ℓ : ℕ) [Fact ℓ.Prime] (hdesc : QuadraticDescent (8 * 2) ℓ)
    (htr : ∀ D, Squarefree D → 0 < D →
      ∃ U : UnitaryGenus D, UnitaryTransfer (rank16 nbrOdd) U ∧ UnitaryHolonomy5040 ℓ U)
    (htw : Twist5040 ℓ (rank16 nbrOdd)) (hDB : DeligneBound) (hL : LehmerTau)
    (hA : Alpoge.ExtendedRiemannHypothesis.Statement) (hGRH : GRHRoot) : ShtukaPicture nbrOdd :=
  shtuka_picture_of nbrOdd hW hC (rank16_woven_5040 nbrOdd hW hC ℓ hdesc htr htw).1 hDB hL
    (RH.AlpogeStatements.criticalLine_of_alpoge hA) hGRH

end RH.PhaseIndependence.Shtuka
