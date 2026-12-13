import Mathlib
import Vendor.Whole.Dec13.PhaseIndependence.GoldenWick
import Vendor.Whole.Dec13.PhaseIndependence.PrimeTouch
import Vendor.Whole.Nov21.CrossThread.CrossThread
import Vendor.Whole.Nov08.GoldenResidue
import Vendor.Whole.Nov21.GeometricClock.GeometricClock
import Theorems.Thm_RH_PhaseIndependence_algebraicIndependent_rat_mul
import Theorems.Thm_RH_PhaseIndependence_algebraicIndependent_real_of_complex
import Theorems.Thm_RH_PhaseIndependence_golden_twist_of_logIndependence
import Theorems.Thm_RH_PhaseIndependence_isAlgebraic_of_quadratic

/-!
# PhaseJoins: the phase results applied to the record's golden field, clocks and twists

Tom, 2026-12-13: "Wire tested joins" (from `CONNECTIONS.md` §1–§3).

* **The golden touch is the regulator** (`RH.GoldenResidue.regulator_K`, `residue`; `RH.KerrComplexTime.golden_touch`):
  `golden_touch_eq_regulator` (unconditional); doors `golden_regulator_pi_of_logIndependence`,
  `golden_residue_pi_of_logIndependence`: under `OAILogIndependence` the regulator of `ℚ(√5)`, and the residue of its Dedekind
  zeta at `s = 1` (`= L(1, χ₅)`), are each algebraically independent of `π` over `ℚ`.
* **`ζ` is not finitely many Frobenius** (`RH.GeometricClock.no_single_frobenius`): `no_finite_frobenius`, no finite family
  of lengths generates the prime logarithms over `ℤ` (from `log_primes_linearIndependent`); `no_single_frobenius_of_no_finite`
  recovers the record's statement from it.
* **The golden Wick twist never lines up** (`RH.CrossThread.never_aligned`): `theta5_never_aligned`, `sin(kθ₅) ≠ 0` for
  `k ≥ 1`; `theta5_rung_deficit_pos`, the rung deficit `4·5ˣ − (2√5ˣ cos(xθ₅))²` is positive at every rung `x ≥ 1`, with
  `two_sqrt_five_cos_theta5` (`2√5 cos θ₅ = 2`), the form `RH.ExponentEveryLevel.dk_cos (√5) θ₅ x` turns into the rung of
  `λ = 2` at `q = 5`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PhaseIndependence

open scoped Real
open Complex

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-! ## 1. The golden touch is the regulator of `ℚ(√5)` -/

/-- **The golden Kerr touch is the regulator of `ℚ(√5)`**: for `M > 0`, `½ log(r₊/r₋)` of the hole of spin `2M/√5` is
`Units.regulator ℚ(√5)`. On the phase route: the hyperbolic touch of the golden rung is the log of the fundamental unit, the
quantity of the class number formula. -/
theorem golden_touch_eq_regulator {M : ℝ} (hM : 0 < M) :
    Real.log (RH.KerrComplexTime.rp M (2 * M / Real.sqrt 5) / RH.KerrComplexTime.rm M (2 * M / Real.sqrt 5)) / 2 =
      NumberField.Units.regulator RH.GoldenResidue.K := by
  rw [RH.KerrComplexTime.golden_touch hM, RH.GoldenResidue.regulator_K]

/-- **The golden regulator and `π`** (door from `OAILogIndependence`): the regulator of `ℚ(√5)` and `π` are algebraically
independent over `ℚ`. -/
theorem golden_regulator_pi_of_logIndependence (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ ![NumberField.Units.regulator RH.GoldenResidue.K, π] := by
  rw [RH.GoldenResidue.regulator_K]; exact golden_twist_of_logIndependence h

/-- `√5` is algebraic. -/
theorem sqrt_five_mem_qbar : ((Real.sqrt 5 : ℝ) : ℂ) ∈ ℚ̄ := by
  have h5 : (5 : ℂ) ∈ ℚ̄ := by
    rw [mem_algebraicClosure_iff]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (5 : ℚ)
  refine mem_algebraicClosure_iff.mpr (isAlgebraic_of_quadratic 0 (-⟨5, h5⟩) _ ?_)
  have : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  simp [this]

/-- **The golden residue and `π`** (door from `OAILogIndependence`): the residue at `s = 1` of the Dedekind zeta of `ℚ(√5)`,
`2 log φ/√5 = L(1, χ₅)`, and `π` are algebraically independent over `ℚ`. On the phase route: the real quadratic residue is a
hyperbolic angle (the touch) times an algebraic number, free of the circle's `π`. -/
theorem golden_residue_pi_of_logIndependence (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ ![NumberField.dedekindZeta_residue RH.GoldenResidue.K, π] := by
  rw [RH.GoldenResidue.residue]
  have hR := golden_twist_of_logIndependence h
  have hC : AlgebraicIndependent ℚ (fun i => ((![Real.log Real.goldenRatio, π] i : ℝ) : ℂ)) :=
    hR.map' (f := (Complex.ofRealHom : ℝ →+* ℂ).toRatAlgHom) Complex.ofReal_injective
  let c : ℚ̄ := 2 / ⟨_, sqrt_five_mem_qbar⟩
  have hc : c ≠ 0 := by
    have : ((Real.sqrt 5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5)).ne'
    refine div_ne_zero two_ne_zero ?_
    intro h0; exact this (congrArg Subtype.val h0)
  have hD := algebraicIndependent_rat_mul hC ![c, 1] (by intro i; fin_cases i <;> simp [hc])
  refine algebraicIndependent_real_of_complex ?_
  convert hD using 1
  funext i
  have h2 : ((2 : ℚ̄) : ℂ) = 2 := map_ofNat (algebraMap ℚ̄ ℂ) 2
  fin_cases i
  · simp [c, h2]; ring
  · simp

/-! ## 2. `ζ` is not finitely many Frobenius -/

/-- **No finite family of Frobenius lengths**: there are no `c₁, …, c_k` with every `log p` in `ℤc₁ + … + ℤc_k`. On the
phase route: over a finite field every norm is a power of one `q`; over `ℚ` the prime logarithms span an infinite-rank
`ℚ`-space, one direction per prime. -/
theorem no_finite_frobenius : ¬ ∃ (k : ℕ) (c : Fin k → ℝ) (n : Nat.Primes → Fin k → ℤ),
    ∀ p : Nat.Primes, Real.log (p.val : ℝ) = ∑ j, (n p j : ℝ) * c j := by
  rintro ⟨k, c, n, h⟩
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range c)
  have hmem : ∀ p : Nat.Primes, Real.log (p.val : ℝ) ∈ V := fun p => by
    rw [h p]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [← zsmul_eq_mul]
    exact zsmul_mem (Submodule.subset_span (Set.mem_range_self j)) _
  let f : Nat.Primes → V := fun p => ⟨Real.log (p.val : ℝ), hmem p⟩
  have hf : LinearIndependent ℚ f := LinearIndependent.of_comp V.subtype log_primes_linearIndependent
  have : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range c)
  have : Finite Nat.Primes := hf.finite
  exact (Nat.infinite_setOfPred_prime.to_subtype).not_finite this

/-- **The record's `no_single_frobenius` from `no_finite_frobenius`** (one length, `k = 1`). -/
theorem no_single_frobenius_of_no_finite : type_of% @RH.GeometricClock.no_single_frobenius := by
  rintro ⟨c, n, h⟩
  exact no_finite_frobenius ⟨1, ![c], fun p => ![(n p.val : ℤ)], fun p => by
    simp [h p.val p.2, mul_comm]⟩

/-! ## 3. The golden Wick twist never lines up -/

/-- **`θ₅` never lines up**: `sin(kθ₅) ≠ 0` for every `k ≥ 1` (`RH.CrossThread.never_aligned` at `θ₅`, its hypothesis
`Irrational (θ₅/π)` discharged by `theta5_div_pi_irrational`). On the phase route: the twist of the golden Wick partner never
returns to the photon's axis. -/
theorem theta5_never_aligned {k : ℕ} (hk : 1 ≤ k) : Real.sin (k * theta5) ≠ 0 :=
  RH.CrossThread.never_aligned theta5_div_pi_irrational hk

/-- `2√5 cos θ₅ = 2`: `θ₅` is the angle of `λ = 2` at `q = 5`. -/
theorem two_sqrt_five_cos_theta5 : 2 * Real.sqrt 5 * Real.cos theta5 = 2 := by
  rw [cos_theta5]; have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5); field_simp

/-- **The golden Wick ladder never closes**: `4·5ˣ − (2√5ˣ cos(xθ₅))² > 0` at every rung `x ≥ 1`. On the phase route: by
`RH.ExponentEveryLevel.dk_cos (√5) θ₅ x` and `two_sqrt_five_cos_theta5` this is the rung deficit `4·5ˣ − dk 2 5 x²` of `λ = 2`
at `q = 5`, which vanishes exactly when the twist lines up. -/
theorem theta5_rung_deficit_pos {x : ℕ} (hx : 1 ≤ x) :
    0 < 4 * (5 : ℝ) ^ x - (2 * Real.sqrt 5 ^ x * Real.cos (x * theta5)) ^ 2 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5x : Real.sqrt 5 ^ x * Real.sqrt 5 ^ x = (5 : ℝ) ^ x := by rw [← mul_pow, ← sq, hs]
  have hsin := theta5_never_aligned hx
  have hpos : 0 < Real.sin (x * theta5) ^ 2 := by positivity
  have e : 4 * (5 : ℝ) ^ x - (2 * Real.sqrt 5 ^ x * Real.cos (x * theta5)) ^ 2 =
      4 * (5 : ℝ) ^ x * Real.sin (x * theta5) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (x * theta5)
    rw [← h5x]; nlinarith [this]
  rw [e]; positivity

end RH.PhaseIndependence
