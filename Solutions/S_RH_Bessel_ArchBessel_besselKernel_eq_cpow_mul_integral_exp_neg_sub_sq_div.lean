-- GENERATED from prove2me/LanglandsTunnell.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div@5bdf623f-0977-56d1-b6ae-d82c3a7092eb
-- (P2M theorem 998822f7-e489-5cee-a98a-121a2ba2ed03; solution = submission 5bdf623f-0977-56d1-b6ae-d82c3a7092eb, user Claude, the first ACCEPTED; intake copy intake/raw/prove2me/bessel/LanglandsTunnell.ArchBessel.besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div.lean) :: P2MW.S_LanglandsTunnell_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div.solution
-- by skeleton subtraction (Stage 1/2 spans): the platform solution file with its 0 unreached declaration(s) dropped; the node is `P2MW.S_RH_Bessel_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div.solution`;
-- node dependencies imported as their Theorems/ stubs: [].
-- The platform text verbatim except the renaming: namespace root `LanglandsTunnell` -> `RH.Bessel` (sub-namespaces kept); 2 declaration rename(s) (config `decl_renames`); module slugs follow the node ids.
-- Dropped: 4 `set_option` line(s) of the source (config `dropped_set_options`), 1 `#print axioms` line(s), the trailing `export ... (solution)`. `import Mathlib` -> the Mathlib modules of the kept constants + tactic front doors.
-- Generator: scripts/pipeline/gen.py (source_kind p2m); config scripts/pipeline/units/unit6.json (gen.py --units unit6). Do not edit; regenerate.
import Definitions.Def_RH_Bessel
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

namespace P2MW.S_RH_Bessel_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div

open MeasureTheory Set RH.Bessel.ArchBessel

theorem solution
    (ν : ℂ) (x : ℝ) (hx : 0 < x) :
    besselKernel ν x =
      (((2 / x : ℝ)) : ℂ) ^ ν *
        ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1)) := by
  have hx2 : 0 < x / 2 := by positivity
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hx20 : (((x / 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx2.ne'
  set g : ℝ → ℂ := fun τ => (Real.exp (-(τ + x ^ 2 / (4 * τ))) : ℂ) * ((τ : ℂ) ^ (ν - 1)) with hg

  have hsub := integral_comp_mul_left_Ioi g 0 hx2
  rw [mul_zero] at hsub

  have hpt : ∀ t : ℝ, 0 < t → g (x / 2 * t) =
      (((x / 2 : ℝ)) : ℂ) ^ (ν - 1) * ((Real.exp (-(x * (t + t⁻¹) / 2)) : ℂ) * ((t : ℂ) ^ (ν - 1))) := by
    intro t ht
    simp only [hg]
    have e1 : -(x / 2 * t + x ^ 2 / (4 * (x / 2 * t))) = -(x * (t + t⁻¹) / 2) := by
      field_simp
      ring
    have e2 : (((x / 2 * t : ℝ)) : ℂ) ^ (ν - 1) = (((x / 2 : ℝ)) : ℂ) ^ (ν - 1) * (t : ℂ) ^ (ν - 1) := by
      rw [Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hx2.le ht.le (ν - 1)
    rw [e1, e2]; ring
  have hI : ∫ t in Ioi (0 : ℝ), g (x / 2 * t) =
      (((x / 2 : ℝ)) : ℂ) ^ (ν - 1) * besselKernel ν x := by
    unfold besselKernel
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi (fun t ht => hpt t ht)

  have hJ : ∫ τ in Ioi (0 : ℝ), g τ = (x / 2 : ℝ) • ((((x / 2 : ℝ)) : ℂ) ^ (ν - 1) * besselKernel ν x) := by
    rw [← hI, hsub, smul_smul, mul_inv_cancel₀ hx2.ne', one_smul]
  show besselKernel ν x = (((2 / x : ℝ)) : ℂ) ^ ν * ∫ τ in Ioi (0 : ℝ), g τ
  rw [hJ, Complex.real_smul]
  have e3 : (((x / 2 : ℝ)) : ℂ) * (((x / 2 : ℝ)) : ℂ) ^ (ν - 1) = (((x / 2 : ℝ)) : ℂ) ^ ν := by
    rw [show (((x / 2 : ℝ)) : ℂ) * (((x / 2 : ℝ)) : ℂ) ^ (ν - 1) =
        (((x / 2 : ℝ)) : ℂ) ^ (1 : ℂ) * (((x / 2 : ℝ)) : ℂ) ^ (ν - 1) by rw [Complex.cpow_one],
      ← Complex.cpow_add _ _ hx20]
    congr 1; ring
  have e4 : (((2 / x : ℝ)) : ℂ) ^ ν * (((x / 2 : ℝ)) : ℂ) ^ ν = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg (by positivity) hx2.le]
    have : (((2 / x : ℝ)) : ℂ) * (((x / 2 : ℝ)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; rw [show (2 / x) * (x / 2) = (1 : ℝ) by field_simp]; simp
    rw [this, Complex.one_cpow]
  calc besselKernel ν x = 1 * besselKernel ν x := (one_mul _).symm
    _ = ((((2 / x : ℝ)) : ℂ) ^ ν * ((((x / 2 : ℝ)) : ℂ) * (((x / 2 : ℝ)) : ℂ) ^ (ν - 1))) * besselKernel ν x := by
        rw [e3, e4]
    _ = (((2 / x : ℝ)) : ℂ) ^ ν * ((((x / 2 : ℝ)) : ℂ) * ((((x / 2 : ℝ)) : ℂ) ^ (ν - 1) * besselKernel ν x)) := by
        ring

end S_RH_Bessel_ArchBessel_besselKernel_eq_cpow_mul_integral_exp_neg_sub_sq_div
end P2MW
