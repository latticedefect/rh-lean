-- GENERATED from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/FrobeniusTrace.lean@677706748 :: RHClose.FrobeniusTrace.frobSeries_eq
-- (intake copy intake/raw/thesis_rh/lean_rh_final/RHClose/FrobeniusTrace.lean, byte-identical to the origin at that commit; compiled at the pin as module RHClose.FrobeniusTrace =
-- the config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobSeries_eq.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: ['RH_Thesis_FrobeniusTrace_frobSeries_mul_pencil', 'RH_Thesis_FrobeniusTrace_pencil_mul_localSeries']; bundles: ['Def_RH_Thesis_Frobenius', 'Def_RH_Thesis_HeckeTower'].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit10.json (gen.py --units unit10).
-- Renaming: namespace `ClassicalRH` -> `RH.Thesis`, namespace `RHClose` -> `RH.Thesis`; references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped; module docstrings and `/-! -/` section comments dropped. Do not edit; regenerate.
import Definitions.Def_RH_Thesis_Frobenius
import Definitions.Def_RH_Thesis_HeckeTower
import Theorems.Thm_RH_Thesis_FrobeniusTrace_frobSeries_mul_pencil
import Theorems.Thm_RH_Thesis_FrobeniusTrace_pencil_mul_localSeries
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.PowerSeries.Basic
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

section

namespace RH.Thesis.FrobeniusTrace

open Matrix Polynomial RH.Thesis.HeckeLOperator

variable {H N : ℕ}

/-- **The Frobenius trace series is the log-derivative of the Euler product**:
`Σ_{k≥1} Tr(F_p^k) X^k = (T_p X − 2p X²)·Σ_k T_{p^k} X^k`. -/
theorem _root_.P2MW.S_RH_Thesis_FrobeniusTrace_frobSeries_eq.solution (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    frobSeries S p
      = (PowerSeries.C (S.T p) * PowerSeries.X
          - PowerSeries.C (((2 : ℤ) * p) • (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2)
        * localSeries S p := by
  rw [← mul_one (frobSeries S p), ← RH.Thesis.FrobeniusTrace.pencil_mul_localSeries S p hp hN, ← mul_assoc,
      RH.Thesis.FrobeniusTrace.frobSeries_mul_pencil]


end RH.Thesis.FrobeniusTrace

end
