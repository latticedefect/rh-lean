-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.heckeL_photon_zeta
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.HeckeLOperator =
-- the config preamble + with source patch(es) ['heckeL_photon_tsum_apply', 'nonneg_167_2_decide', 'nonneg_167_3_decide', 'nonneg_167_5_decide', 'nonneg_167_7_decide'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_HeckeLOperator_heckeL_photon_zeta.solution`;
-- 5 inline helper(s) kept `private` in their source namespaces: ['row_sum_eq_sigma', 'entry_le_sigma', 'sigma_one_LSeriesSummable', 'heckeL_summable', 'heckeL_photon'];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_HeckeLOperator_sigmaRestricted_eq_zeta', 'RH_Thesis_HeckeLOperator_ward_all']; bundles: ['Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_HeckeTower
import Theorems.Thm_RH_Thesis_HeckeLOperator_sigmaRestricted_eq_zeta
import Theorems.Thm_RH_Thesis_HeckeLOperator_ward_all
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Cast
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Defs
import Mathlib.Order.ConditionallyCompletePartialOrder.Defs
import Mathlib.Order.Lattice
import Mathlib.Order.RelClasses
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
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UniformSpace.Defs

section

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction

variable {H N : ℕ}

/-- The row sums of `T_n` equal `σ₁(n)` — the Ward identity read entrywise. -/
private theorem row_sum_eq_sigma (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) (i : Fin H) :
    ∑ j, S.T n i j = (sigma 1 n : ℤ) := by
  have h := congrFun (RH.Thesis.HeckeLOperator.ward_all S n hn hcop) i
  simpa [Matrix.mulVec, dotProduct, photon] using h

/-- Every entry is bounded by the row sum: `0 ≤ T_n i j ≤ σ₁(n)`. -/
private theorem entry_le_sigma (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) (i j : Fin H) :
    S.T n i j ≤ (sigma 1 n : ℤ) := by
  rw [← row_sum_eq_sigma S n hn hcop i]
  exact Finset.single_le_sum (fun k _ => S.nonneg n i k) (Finset.mem_univ j)

/-- `σ₁`'s Dirichlet series is summable on `Re s > 2` — the summability half of
`ClassicalRH.SigmaLocalization.sigma_localization` (same proof, packaged as `LSeriesSummable`
via `LSeriesSummable.convolution` on `ζ ⍟ id = σ₁`). -/
private theorem sigma_one_LSeriesSummable {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (sigma 1 n : ℂ)) s := by
  have hs1 : 1 < s.re := by linarith
  have hsum_zeta : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1
  have hsum_id : LSeriesSummable (fun n => (n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ))
      = ⇑(↑(ArithmeticFunction.pow 1) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n => (n : ℂ)) = (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv]
  exact hsum_zeta.convolution hsum_id

/-- Entrywise summability of the operator series on `Re s > 2`, from `0 ≤ T_n i j ≤ σ₁(n)` and
`LSeriesSummable` of `σ₁` there. -/
private theorem heckeL_summable (S : HeckeTower H N) (s : ℂ) (hs : 2 < s.re) (i j : Fin H) :
    Summable fun n : ℕ =>
      (if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0) i j := by
  set f : ℕ → ℂ := fun n => if Nat.Coprime n N ∧ 0 < n then (S.T n i j : ℂ) else 0 with hf_def
  have hf0 : f 0 = 0 := by simp [hf_def]
  have heq : (fun n : ℕ =>
      (if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0) i j)
      = LSeries.term f s := by
    funext n
    rw [LSeries.term_def₀ hf0, Matrix.ite_apply, Matrix.zero_apply]
    by_cases h : Nat.Coprime n N ∧ 0 < n
    · simp only [if_pos h, hf_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
    · simp only [if_neg h, hf_def, zero_mul]
  rw [heq]
  have hbound : ∀ n, ‖f n‖ ≤ ‖(sigma 1 n : ℂ)‖ := by
    intro n
    by_cases h : Nat.Coprime n N ∧ 0 < n
    · simp only [hf_def, if_pos h]
      have h0 : 0 ≤ S.T n i j := S.nonneg n i j
      have hle : S.T n i j ≤ (sigma 1 n : ℤ) := entry_le_sigma S n h.2 h.1 i j
      rw [Complex.norm_intCast, Complex.norm_natCast]
      rw [abs_of_nonneg (by exact_mod_cast h0)]
      exact_mod_cast hle
    · simp only [hf_def, if_neg h, norm_zero]
      positivity
  exact Summable.of_norm_bounded (sigma_one_LSeriesSummable hs).norm
    (fun n => LSeries.norm_term_le s (hbound n))

/-- **The photon eigenvalue of the operator**: `L(s) 𝟙 = (Σ_{(n,N)=1} σ₁(n) n^{−s})·𝟙` on `Re s > 2`. -/
private theorem heckeL_photon (S : HeckeTower H N) (s : ℂ) (hs : 2 < s.re) :
    heckeL S s *ᵥ (fun _ => (1 : ℂ)) = (LSeries (sigmaRestricted N) s) • (fun _ => (1 : ℂ)) := by
  set g : ℕ → Matrix (Fin H) (Fin H) ℂ :=
    fun n => if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0
    with hg_def
  have hgsum : Summable g :=
    Pi.summable.mpr (fun i => Pi.summable.mpr (fun j => heckeL_summable S s hs i j))
  have hheckeL : heckeL S s = ∑' n, g n := rfl
  have hterm : ∀ (n : ℕ) (i : Fin H), ∑ j, g n i j = LSeries.term (sigmaRestricted N) s n := by
    intro n i
    have hsr0 : sigmaRestricted N 0 = 0 := by simp [sigmaRestricted]
    rw [LSeries.term_def₀ hsr0]
    by_cases h : Nat.Coprime n N ∧ 0 < n
    · simp only [hg_def, if_pos h, sigmaRestricted, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      rw [← Finset.mul_sum]
      have hrow' : (∑ j, ((S.T n i j : ℤ) : ℂ)) = (sigma 1 n : ℂ) := by
        exact_mod_cast row_sum_eq_sigma S n h.2 h.1 i
      rw [hrow', mul_comm]
    · simp [hg_def, if_neg h, sigmaRestricted]
  funext i
  have step1 : (heckeL S s *ᵥ (fun _ => (1 : ℂ))) i = ∑ j, heckeL S s i j := by
    simp [Matrix.mulVec, dotProduct]
  have step2 : ∀ j, heckeL S s i j = ∑' n, g n i j := by
    intro j
    rw [hheckeL]
    exact (congrFun (tsum_apply hgsum) j).trans (tsum_apply (Pi.summable.mp hgsum i))
  have step3 : ∑ j, heckeL S s i j = ∑' n, ∑ j, g n i j := by
    simp_rw [step2]
    exact (Summable.tsum_finsetSum (fun j _ => heckeL_summable S s hs i j)).symm
  rw [step1, step3]
  simp_rw [hterm]
  show LSeries (sigmaRestricted N) s = ((LSeries (sigmaRestricted N) s) • (fun _ => (1 : ℂ))) i
  simp

/-- **ζ on the photon line**: the operator's photon eigenvalue is `(1 − N^{−s})(1 − N^{1−s})ζ(s)ζ(s−1)`. -/
theorem _root_.P2MW.S_RH_Thesis_HeckeLOperator_heckeL_photon_zeta.solution (S : HeckeTower H N) (hN : Nat.Prime N) (s : ℂ) (hs : 2 < s.re) :
    heckeL S s *ᵥ (fun _ => (1 : ℂ)) =
      ((1 - (N : ℂ) ^ (-s)) * (1 - (N : ℂ) ^ (1 - s)) * (riemannZeta s * riemannZeta (s - 1))) •
        (fun _ => (1 : ℂ)) := by
  rw [heckeL_photon S s hs, RH.Thesis.HeckeLOperator.sigmaRestricted_eq_zeta N hN s hs]


end RH.Thesis.HeckeLOperator

end
