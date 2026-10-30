-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean@677706748 :: RHClose.HeckeLOperator.sigmaRestricted_eq_zeta
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/HeckeLOperator.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.HeckeLOperator =
-- the config preamble + with source patch(es) ['heckeL_photon_tsum_apply', 'nonneg_167_2_decide', 'nonneg_167_3_decide', 'nonneg_167_5_decide', 'nonneg_167_7_decide'] the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_HeckeLOperator_sigmaRestricted_eq_zeta.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: ['Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_HeckeTower
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.IsBotOne
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.MulChar.Basic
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
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.SummationFilter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs

section

namespace RH.Thesis.HeckeLOperator

open Matrix ArithmeticFunction

variable {H N : ℕ}

/-- **The restricted `σ₁` series is ζ's**: `Σ_{(n,N)=1} σ₁(n) n^{−s} = (1 − N^{−s})(1 − N^{1−s})·ζ(s)ζ(s−1)`
on `Re s > 2`, for `N` prime — `SigmaLocalization.sigma_localization` with the Euler factor at `N` removed. -/
theorem _root_.P2MW.S_RH_Thesis_HeckeLOperator_sigmaRestricted_eq_zeta.solution (N : ℕ) (hN : Nat.Prime N) (s : ℂ) (hs : 2 < s.re) :
    LSeries (sigmaRestricted N) s =
      (1 - (N : ℂ) ^ (-s)) * (1 - (N : ℂ) ^ (1 - s)) * (riemannZeta s * riemannZeta (s - 1)) := by
  haveI : NeZero N := ⟨hN.pos.ne'⟩
  unfold sigmaRestricted
  set zN : ℕ → ℂ := fun n => if Nat.Coprime n N then (1 : ℂ) else 0 with hzN_def
  set iN : ℕ → ℂ := fun n => if Nat.Coprime n N then (n : ℂ) else 0 with hiN_def
  have hconv : LSeries.convolution zN iN
      = fun n => if Nat.Coprime n N ∧ 0 < n then (sigma 1 n : ℂ) else 0 := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.convolution_map_zero]
    · rw [LSeries.convolution_def]
      by_cases h : Nat.Coprime n N
      · rw [if_pos ⟨h, Nat.pos_of_ne_zero hn⟩]
        have heq : ∀ p ∈ n.divisorsAntidiagonal,
            zN p.1 * iN p.2 = (p.2 : ℂ) := by
          intro p hp
          obtain ⟨hpe, hpn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          have h1 : Nat.Coprime p.1 N := h.coprime_dvd_left ⟨p.2, hpe.symm⟩
          have h2 : Nat.Coprime p.2 N := h.coprime_dvd_left ⟨p.1, by rw [← hpe]; ring⟩
          simp only [hzN_def, hiN_def, if_pos h1, if_pos h2, one_mul]
        show ∑ p ∈ n.divisorsAntidiagonal, zN p.1 * iN p.2 = (sigma 1 n : ℂ)
        rw [Finset.sum_congr rfl heq, Nat.sum_divisorsAntidiagonal (f := fun _ y => (y : ℂ)),
            Nat.sum_div_divisors, sigma_one_apply]
        push_cast
        rfl
      · rw [if_neg (fun ⟨hc, _⟩ => h hc)]
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hpe, hpn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        by_cases h1 : Nat.Coprime p.1 N
        · have h2 : ¬ Nat.Coprime p.2 N := by
            intro h2
            exact h (hpe ▸ Nat.Coprime.mul_left h1 h2)
          simp only [hzN_def, hiN_def, if_pos h1, if_neg h2, mul_zero]
        · simp only [hzN_def, hiN_def, if_neg h1, zero_mul]
  have hs1 : 1 < s.re := by linarith
  have hzNsum : LSeriesSummable zN s := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 1) hs1
    refine ⟨1, fun n _ => ?_⟩
    by_cases h : Nat.Coprime n N
    · simp only [hzN_def, if_pos h]; norm_num
    · simp only [hzN_def, if_neg h]; simp
  have hiNsum : LSeriesSummable iN s := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 2) hs
    refine ⟨1, fun n hn => ?_⟩
    by_cases h : Nat.Coprime n N
    · simp only [hiN_def, if_pos h, one_mul]
      rw [Complex.norm_natCast]
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h21, Real.rpow_one]
    · simp only [hiN_def, if_neg h, norm_zero, one_mul]
      positivity
  rw [← hconv, LSeries_convolution' hzNsum hiNsum]
  have hZ : LSeries zN s = (1 - (N : ℂ) ^ (-s)) * riemannZeta s := by
    have hchar : zN = (fun n : ℕ => (1 : DirichletCharacter ℂ N) (n : ZMod N)) := by
      funext n
      by_cases h : Nat.Coprime n N
      · simp only [hzN_def, if_pos h]
        exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)).symm
      · simp only [hzN_def, if_neg h]
        exact (MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n N).mp hu))).symm
    rw [hchar, ← DirichletCharacter.LFunction_eq_LSeries 1 hs1]
    show DirichletCharacter.LFunctionTrivChar N s = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
          (by intro h; rw [h] at hs1; norm_num at hs1), hN.primeFactors, Finset.prod_singleton]
  have hI : LSeries iN s = (1 - (N : ℂ) ^ (1 - s)) * riemannZeta (s - 1) := by
    have hterm_eq : ∀ n, LSeries.term iN s n = LSeries.term zN (s - 1) n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
        by_cases h : Nat.Coprime n N
        · simp only [hiN_def, hzN_def, if_pos h]
          rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
          field_simp
        · simp only [hiN_def, hzN_def, if_neg h, zero_div]
    have hLI : LSeries iN s = LSeries zN (s - 1) := by
      unfold LSeries
      exact tsum_congr hterm_eq
    have hZ' : LSeries zN (s - 1) = (1 - (N : ℂ) ^ (-(s - 1))) * riemannZeta (s - 1) := by
      have hchar : zN = (fun n : ℕ => (1 : DirichletCharacter ℂ N) (n : ZMod N)) := by
        funext n
        by_cases h : Nat.Coprime n N
        · simp only [hzN_def, if_pos h]
          exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)).symm
        · simp only [hzN_def, if_neg h]
          exact (MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n N).mp hu))).symm
      have hs1' : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
      rw [hchar, ← DirichletCharacter.LFunction_eq_LSeries 1 hs1']
      show DirichletCharacter.LFunctionTrivChar N (s - 1) = _
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
            (by intro h; rw [h] at hs1'; norm_num at hs1'), hN.primeFactors, Finset.prod_singleton]
    rw [hLI, hZ']
    congr 2
    ring_nf
  rw [hZ, hI]
  ring


end RH.Thesis.HeckeLOperator

end
