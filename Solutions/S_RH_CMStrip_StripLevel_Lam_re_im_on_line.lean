-- GENERATED from intake/raw/plans_2026-10-31/six/StripLine.lean@0d333c7 (namespace RH.CMStrip.StripLevel) :: RH.CMStrip.StripLevel.Lam_re_im_on_line
-- (intake copy intake/raw/plans_2026-10-31/six/StripLine.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.StripLine = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_CMStrip_StripLevel_Lam_re_im_on_line.solution`;
-- 5 inline helper(s) kept `private` in their source namespaces: ['conj_coeff', 'conj_theta_coeff', 'conj_theta_D', 'conj_cpow_pos', 'conj_Lam'];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit15.json (gen.py --units unit15).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_CMStrip_Lam
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_Theta
import Theorems.Thm_RH_CMStrip_completed_swap
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.GroupWithZero.Units.Lemmas
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Star.Basic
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
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.Lattice
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.UniformSpace.Defs

section

/-!
The level coefficients are real, so `θ_S` is real; `θ_D(y) = −θ_S(1/y)/y²` (the field `fricke`) is real on `(0, ∞)`;
hence `Λ_S(s̄) = conj Λ_S(s)` (`conj_Lam`), and `completed_swap` with `2 − s = s̄` on `Re s = 1` gives
`Λ_D(s) = −conj Λ_S(s)`. LSP-checked at the pin, pure trio. Intake (not built).
-/

namespace RH

noncomputable section
open Complex MeasureTheory

namespace CMStrip
open CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

private lemma conj_coeff (n : ℕ) : (starRingEnd ℂ) (L.coeff n) = L.coeff n := by
  simp [CMWindow.Level.coeff, map_sum]

private lemma conj_theta_coeff (t : ℝ) : (starRingEnd ℂ) (theta L.coeff L.q t) = theta L.coeff L.q t := by
  unfold theta
  rw [Complex.conj_tsum]
  congr 1; funext n
  rw [map_mul, conj_coeff, Complex.conj_ofReal]

private lemma conj_theta_D {y : ℝ} (hy : 0 < y) : (starRingEnd ℂ) (theta L.D L.q y) = theta L.D L.q y := by
  have hf := L.fricke y hy
  have hy0 : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hD : theta L.D L.q y = -theta L.coeff L.q (1 / y) / (y : ℂ) ^ 2 := by
    rw [hf]; field_simp
  rw [hD, map_div₀, map_neg, conj_theta_coeff, map_pow, Complex.conj_ofReal]

private lemma conj_cpow_pos {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (starRingEnd ℂ) ((t : ℂ) ^ z) = (t : ℂ) ^ ((starRingEnd ℂ) z) := by
  have ht' : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg ht.le]; exact Real.pi_ne_zero.symm
  rw [Complex.cpow_conj _ _ ht', Complex.conj_ofReal]

private lemma conj_Lam (s : ℂ) : (starRingEnd ℂ) (L.Lam s) = L.Lam ((starRingEnd ℂ) s) := by
  unfold Lam completed
  rw [map_sub, ← integral_conj, ← integral_conj]
  have hpos : ∀ t ∈ Set.Ioi (1 : ℝ), (0 : ℝ) < t := fun t ht => lt_trans one_pos ht
  congr 1
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [map_mul, conj_theta_coeff, conj_cpow_pos (hpos t ht), map_sub, map_one]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [map_mul, conj_theta_D L (hpos t ht), conj_cpow_pos (hpos t ht), map_sub, map_one]

theorem _root_.P2MW.S_RH_CMStrip_StripLevel_Lam_re_im_on_line.solution (t : ℝ) :
    (L.Lam (1 + t * I) - completed L.D L.coeff L.q (1 + t * I)) / 2 = ((L.Lam (1 + t * I)).re : ℂ) ∧
      (L.Lam (1 + t * I) + completed L.D L.coeff L.q (1 + t * I)) / 2 =
        I * ((L.Lam (1 + t * I)).im : ℂ) := by
  set s : ℂ := 1 + t * I
  have hswap := completed_swap L (2 - s)
  rw [sub_sub_cancel] at hswap
  have hc : (2 : ℂ) - s = (starRingEnd ℂ) s := by
    apply Complex.ext <;> simp [s]; norm_num
  have hD : completed L.D L.coeff L.q s = -(starRingEnd ℂ) (L.Lam s) := by
    rw [conj_Lam, ← hc]
    show completed L.D L.coeff L.q s = -completed L.coeff L.D L.q (2 - s)
    rw [hswap]; ring
  rw [hD]
  constructor
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

end StripLevel

end CMStrip

end

end RH

end
