-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd :: OAI.Bridge.LeeYangPrimes.norm_fugacity_lt_one
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- by skeleton subtraction (Stage 1/2 spans): the node's declaration verbatim with its proof, renamed; the node is `_root_.P2MW.S_RH_LeeYangPrimes_norm_fugacity_lt_one.solution`;
-- node dependencies imported as their Theorems/ stubs: ['RH_LeeYangPrimes_norm_fugacity'].
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Definitions.Def_RH_LeeYangPrimes_Sites
import Theorems.Thm_RH_LeeYangPrimes_norm_fugacity
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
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

theorem _root_.P2MW.S_RH_LeeYangPrimes_norm_fugacity_lt_one.solution {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 1 / 2 < s.re) : ‖fugacity p s‖ < 1 := by
  rw [norm_fugacity (zero_lt_one.trans hp)]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp) (by linarith)

end LeeYangPrimes

end

end RH
