-- GENERATED from new-physics/brandt_bridge/BrandtBridge/FreeItems.lean @ 406163015 :: BrandtBridge.Ostmann.sharp_digamma_strip
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `solution`, plus its
-- inline helpers [] (each module's skeleton kept: namespaces, variables, opens),
-- declared `private` in their real namespaces (so dot notation finds them and files cannot clash); the node is `_root_.P2MW.S_RH_Ostmann_sharp_digamma_strip.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_DigammaSeries_sum_inv_natCast_add_one', 'RH_Ostmann_density_digamma_hasSum', 'RH_Ostmann_density_digamma_tail_bound'].
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- `import Mathlib` -> the Mathlib modules of the kept constants (translated to 0df444a) + tactic front doors. Do not edit; regenerate.
import Definitions.Def_RH_Target
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMWindow_Level
import Definitions.Def_RH_CMStrip_StripTarget
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_DualR
import Definitions.Def_RH_WeilParity_Weil
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_ParityZ
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_WeilCriterion
import Definitions.Def_RH_WeilParity_ArchIntegrable
import Definitions.Def_RH_DigammaSeries_LogGammaSeq
import Definitions.Def_RH_Ostmann_DensityDigammaTerm
import Theorems.Thm_RH_DigammaSeries_sum_inv_natCast_add_one
import Theorems.Thm_RH_Ostmann_density_digamma_hasSum
import Theorems.Thm_RH_Ostmann_density_digamma_tail_bound
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.GroupWithZero.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

-- ---- from FreeItems.lean
/-! ## The digamma series on `Re z > 0` (verbatim from PrimeNumberTheoremAnd, Robby Sneiderman) -/

namespace RH.DigammaSeries

open Filter Topology Finset Nat Complex

/-! ## Elementary helper lemmas -/

/-! ## The complex logarithmic Gamma sequence -/

/-! ## The series on the right half-plane -/

end RH.DigammaSeries

/-! ## The sharp digamma bound on the strip `1/8 ≤ Re z ≤ 3` (verbatim from OpenAI's `Ostmann.ZeroDensity`) -/

namespace RH.Ostmann

open Complex RH.DigammaSeries
open scoped BigOperators

 

 

 theorem _root_.P2MW.S_RH_Ostmann_sharp_digamma_strip.solution (z : ℂ) (hz : 1 / 8 ≤ z.re) (hz3 : z.re ≤ 3) :
    ‖Complex.digamma z - (Real.log (|z.im| + 2) : ℂ)‖ ≤
      59 + |Real.eulerMascheroniConstant| := by
  let Y := |z.im|
  let N : ℕ := ⌈Y⌉₊ + 1
  let H : ℝ := harmonic N
  have hY : 0 ≤ Y := abs_nonneg _
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hNlo : Y + 1 ≤ (N : ℝ) := by
    have h := Nat.le_ceil Y
    dsimp [N]
    push_cast
    linarith
  have hNhi : (N : ℝ) ≤ Y + 2 := by
    have h := Nat.ceil_lt_add_one hY
    dsimp [N]
    push_cast
    linarith
  have hpos : 0 < z.re := by linarith
  have hnorm (m : ℕ) : (Y + 1) / 9 ≤ ‖z + m‖ := by
    have hr := Complex.re_le_norm (z + m)
    have hi := Complex.abs_im_le_norm (z + m)
    simp only [Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im, add_zero] at hr hi
    dsimp [Y]
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hhead : ‖∑ m ∈ Finset.range N, (z + m)⁻¹‖ ≤ 18 := by
    have hp (m : ℕ) : ‖(z + m)⁻¹‖ ≤ 9 / (Y + 1) := by
      rw [norm_inv]
      have hh := one_div_le_one_div_of_le (by positivity : 0 < (Y + 1) / 9) (hnorm m)
      rw [← one_div (‖z + m‖)]
      simpa only [one_div_div] using hh
    apply (norm_sum_le _ _).trans
    have hs := Finset.sum_le_sum (s := Finset.range N) (fun m _ => hp m)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    apply hs.trans
    have hn : (N : ℝ) * 9 ≤ 18 * (Y + 1) := by nlinarith
    have hdiv := (div_le_iff₀ (by positivity : 0 < Y + 1)).mpr hn
    convert hdiv using 1
    ring
  have htail : ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ ≤ 40 := by
    apply (density_digamma_tail_bound z hz N hN).trans
    apply (div_le_iff₀ hNpos).mpr
    have hzn := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_pos hpos] at hzn
    dsimp [Y] at hNlo hY ⊢
    nlinarith
  have hHlo : Real.log (Y + 2) ≤ H := by
    have h := log_add_one_le_harmonic N
    have hle : Real.log (Y + 2) ≤ Real.log (N + 1 : ℕ) := by
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
    exact hle.trans h
  have hHhi : H ≤ 1 + Real.log (Y + 2) := by
    exact (harmonic_le_one_add_log N).trans
      (add_le_add_right (Real.log_le_log hNpos hNhi) 1)
  have hHnorm : ‖((H : ℂ) - (Real.log (Y + 2) : ℂ))‖ ≤ 1 := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  have hsum := density_digamma_hasSum z hpos
  have hsplit := hsum.summable.sum_add_tsum_nat_add N
  have hfirst : (∑ m ∈ Finset.range N, densityDigammaTerm z m) =
      (H : ℂ) - ∑ m ∈ Finset.range N, (z + m)⁻¹ := by
    simp only [densityDigammaTerm, Finset.sum_sub_distrib]
    rw [DigammaSeries.sum_inv_natCast_add_one]
    norm_cast
  rw [hfirst, hsum.tsum_eq] at hsplit
  have hid : Complex.digamma z - (Real.log (Y + 2) : ℂ) =
      (((H : ℂ) - (Real.log (Y + 2) : ℂ)) -
        ∑ m ∈ Finset.range N, (z + m)⁻¹) +
          (∑' i : ℕ, densityDigammaTerm z (i + N)) - (Real.eulerMascheroniConstant : ℂ) := by
    linear_combination -hsplit
  change ‖Complex.digamma z - (Real.log (Y + 2) : ℂ)‖ ≤ _
  rw [hid]
  calc
    _ ≤ (‖(H : ℂ) - (Real.log (Y + 2) : ℂ)‖ +
      ‖∑ m ∈ Finset.range N, (z + m)⁻¹‖) +
      ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖ + ‖(Real.eulerMascheroniConstant : ℂ)‖ := by
      calc
        _ ≤ (‖((H : ℂ) - (Real.log (Y + 2) : ℂ)) -
            ∑ m ∈ Finset.range N, (z + m)⁻¹‖ +
            ‖∑' i : ℕ, densityDigammaTerm z (i + N)‖) +
            ‖(Real.eulerMascheroniConstant : ℂ)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        _ ≤ _ := add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      linarith

end RH.Ostmann

namespace RH

noncomputable section

namespace FreeItems

/-! ## Item 1: the conductor term of the level's logarithmic derivative -/

/-! ## Item 3: the archimedean integrand of a test function is integrable -/

end FreeItems

end

end RH
