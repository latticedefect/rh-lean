-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd :: OAI.Bridge.LeeYangPrimes.prod_sites
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_LeeYangPrimes_prod_sites.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_LeeYangPrimes_site'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_LeeYangPrimes_Sites
import Theorems.Thm_RH_LeeYangPrimes_site
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.NeZero
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Empty
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes

/-- **The induction over sites.** -/
theorem _root_.P2MW.S_RH_LeeYangPrimes_prod_sites.solution {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ F, c i ^ 2 ≤ 4) :
    LeeYang (fun z : ι → ℂ => ∏ i ∈ F, (1 - (c i : ℂ) * z i + z i ^ 2)) := by
  intro z hz
  show (∏ i ∈ F, (1 - (c i : ℂ) * z i + z i ^ 2)) ≠ 0
  induction F using Finset.induction_on with
  | empty => simp
  | insert j F hj ih =>
    rw [Finset.prod_insert hj]
    exact mul_ne_zero (site (c j) (hc j (Finset.mem_insert_self j F)) (hz j))
      (ih fun i hi => hc i (Finset.mem_insert_of_mem hi))

end LeeYangPrimes

end

end RH
