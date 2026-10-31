-- GENERATED from intake/raw/plans_2026-10-31/selfadjoint/RhOfSelfAdjoint.lean@bed3ee4 (namespace RH.Shot) :: RH.Shot.rh_of_selfAdjoint
-- (intake copy intake/raw/plans_2026-10-31/selfadjoint/RhOfSelfAdjoint.lean: the plan's code block verbatim; compiled at the pin as module Plans.Oct31.RhOfSelfAdjoint = the
-- config preamble + the copy).
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed `_root_.P2MW.S_RH_Shot_rh_of_selfAdjoint.solution`;
-- 0 inline helper(s) kept `private` in their source namespaces: [];
-- node dependencies imported as their Theorems/ stubs: []; bundles: [].
-- Generator: scripts/pipeline/gen.py (source_kind plan); config scripts/pipeline/units/unit13.json (gen.py --units unit13).
-- Renaming: references to node declarations -> their statement names;
-- imports = the rh-lean modules and the Mathlib modules (filtered to 0df444a) of the kept constants + tactic front doors.
-- Each source module in its own section; `#print axioms` lines dropped. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_riemannZeta_ne_zero_of_real
import Theorems.Thm_RH_Shot_zeta_ne_zero_of_selfAdjoint_of_noRealZero
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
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

namespace RH.Shot

/-- The self-adjoint door with its real-axis hypothesis discharged by the sealed `riemannZeta_ne_zero_of_real`:
only `hsa` is left. -/
theorem _root_.P2MW.S_RH_Shot_rh_of_selfAdjoint.solution
    (hsa : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re → (s * (1 - s)).im = 0) : RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero fun s hs =>
    zeta_ne_zero_of_selfAdjoint_of_noRealZero hsa
      (fun σ h1 h2 => riemannZeta_ne_zero_of_real σ (by linarith) h2) s hs

end RH.Shot

end
