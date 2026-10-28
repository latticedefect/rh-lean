-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.LeeYangPrimes.norm_fugacity_lt_one as RH.LeeYangPrimes.norm_fugacity_lt_one (proof cut at `:=`, `by sorry`); `@[blueprint "thm:leeyangprimes-norm-fugacity-lt-one"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangPrimes_norm_fugacity_lt_one
import Definitions.Def_RH_LeeYangPrimes_Sites
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes

@[blueprint "thm:leeyangprimes-norm-fugacity-lt-one"]
theorem norm_fugacity_lt_one {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 1 / 2 < s.re) : ‖fugacity p s‖ < 1 := by p2m_exact_reverting @P2MW.S_RH_LeeYangPrimes_norm_fugacity_lt_one.solution

end LeeYangPrimes

end

end RH
