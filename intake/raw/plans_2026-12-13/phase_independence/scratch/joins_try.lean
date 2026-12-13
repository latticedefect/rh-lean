-- Quick test (2026-12-13) of three joins found in the record (see ../CONNECTIONS.md). Not filed; elaborated against
-- .lake/phase_independence_scratch (GoldenWick, and CrossThread, GoldenResidue compiled there from their own folders).
import Mathlib
import GoldenWick
import CrossThread
import GoldenResidue

open RH.PhaseIndependence Complex
open scoped Real

local notation "ℚ̄" => algebraicClosure ℚ ℂ

/-- θ₅ never lines up: `sin(kθ₅) ≠ 0` for `k ≥ 1` (CrossThread's door, its hypothesis discharged unconditionally). -/
theorem theta5_never_aligned {k : ℕ} (hk : 1 ≤ k) : Real.sin (k * theta5) ≠ 0 :=
  RH.CrossThread.never_aligned theta5_div_pi_irrational hk

/-- The golden Kerr touch is the regulator of `ℚ(√5)`. -/
theorem golden_touch_eq_regulator {M : ℝ} (hM : 0 < M) :
    Real.log (RH.KerrComplexTime.rp M (2 * M / Real.sqrt 5) / RH.KerrComplexTime.rm M (2 * M / Real.sqrt 5)) / 2 =
      NumberField.Units.regulator RH.GoldenResidue.K := by
  rw [RH.KerrComplexTime.golden_touch hM, RH.GoldenResidue.regulator_K]

/-- Door: the regulator of `ℚ(√5)` and `π` are algebraically independent over `ℚ`. -/
theorem golden_regulator_pi (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ ![NumberField.Units.regulator RH.GoldenResidue.K, π] := by
  rw [RH.GoldenResidue.regulator_K]; exact golden_twist_of_logIndependence h

theorem sqrt5_mem_qbar : ((Real.sqrt 5 : ℝ) : ℂ) ∈ ℚ̄ := by
  have h5 : (5 : ℂ) ∈ ℚ̄ := by
    rw [mem_algebraicClosure_iff]; simpa using isAlgebraic_algebraMap (R := ℚ) (A := ℂ) (5 : ℚ)
  refine mem_algebraicClosure_iff.mpr (isAlgebraic_of_quadratic 0 (-⟨5, h5⟩) _ ?_)
  have : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  simp [this]

/-- Door: the residue at `s = 1` of the Dedekind zeta of `ℚ(√5)` (`= L(1, χ₅) = 2 log φ/√5`) and `π` are algebraically
independent over `ℚ`. -/
theorem golden_residue_pi (h : OAILogIndependence.{0}) :
    AlgebraicIndependent ℚ ![NumberField.dedekindZeta_residue RH.GoldenResidue.K, π] := by
  rw [RH.GoldenResidue.residue]
  have hR := golden_twist_of_logIndependence h
  have hC : AlgebraicIndependent ℚ (fun i => ((![Real.log Real.goldenRatio, π] i : ℝ) : ℂ)) :=
    hR.map' (f := (Complex.ofRealHom : ℝ →+* ℂ).toRatAlgHom) Complex.ofReal_injective
  let c : ℚ̄ := 2 / ⟨_, sqrt5_mem_qbar⟩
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

#print axioms theta5_never_aligned
#print axioms golden_touch_eq_regulator
#print axioms golden_regulator_pi
#print axioms golden_residue_pi

/-- The golden Wick ladder never closes: at every rung `x ≥ 1`, `4·5^x − (2·√5^x cos(xθ₅))² > 0`. With
`RH.ExponentEveryLevel.dk_cos (√5) θ₅ x` (`dk (2√5 cos θ₅) (√5²) x = 2√5^x cos(xθ₅)`, read in
`plans_2026-11-21/closed_polynomial/ExponentEveryLevel.lean`, not compiled here: it imports the FLT tree) this is
`4·5^x − dk 2 5 x ² > 0`, the rung deficit of `λ = 2` at `q = 5`. -/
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

theorem two_sqrt_five_cos_theta5 : 2 * Real.sqrt 5 * Real.cos theta5 = 2 := by
  rw [cos_theta5]; have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 5); field_simp

#print axioms theta5_rung_deficit_pos
#print axioms two_sqrt_five_cos_theta5
