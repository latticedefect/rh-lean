-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.LeeYangPrimes.site_eq_heckePoly as RH.LeeYangPrimes.site_eq_heckePoly (proof cut at `:=`, `by sorry`); `@[blueprint "thm:leeyangprimes-site-eq-heckepoly"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_LeeYangPrimes_site_eq_heckePoly
import Definitions.Def_RH_PhotonRenorm_HeckePoly
import Definitions.Def_RH_LeeYangPrimes_Sites
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter

namespace RH

noncomputable section
open Filter Topology Complex

namespace LeeYangPrimes
open PhotonRenorm

/-- **The site polynomial at `z_p = p^{½−s}` is the local Hecke polynomial.** -/
@[blueprint "thm:leeyangprimes-site-eq-heckepoly"]
theorem site_eq_heckePoly (a : ℝ) {p : ℕ} (hp : 0 < p) (s : ℂ) :
    1 - ((a / Real.sqrt p : ℝ) : ℂ) * fugacity p s + fugacity p s ^ 2 = heckePoly a p s := by p2m_exact_reverting @P2MW.S_RH_LeeYangPrimes_site_eq_heckePoly.solution

end LeeYangPrimes

end

end RH
