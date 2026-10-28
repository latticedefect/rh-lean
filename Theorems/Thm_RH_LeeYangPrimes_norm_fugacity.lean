-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.LeeYangPrimes.norm_fugacity as RH.LeeYangPrimes.norm_fugacity (proof cut at `:=`, `by sorry`); `@[blueprint "thm:leeyangprimes-norm-fugacity"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangPrimes_norm_fugacity
import Definitions.Def_RH_LeeYangPrimes_Sites
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes

@[blueprint "thm:leeyangprimes-norm-fugacity"]
theorem norm_fugacity {p : ℕ} (hp : 0 < p) (s : ℂ) :
    ‖fugacity p s‖ = (p : ℝ) ^ ((1 / 2 : ℝ) - s.re) := by p2m_exact_reverting @P2MW.S_RH_LeeYangPrimes_norm_fugacity.solution

end LeeYangPrimes

end

end RH
