-- GENERATED from openai-math/lean/OAI/Bridge/GraphRH.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/GraphRH.lean, byte-identical to the source at that commit)
-- statement stub of OAI.Bridge.GraphRH.deligne_sq_le as RH.GraphRH.deligne_sq_le (proof cut at `:=`, `by sorry`); `@[blueprint "thm:graphrh-deligne-sq-le"]` inserted.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_GraphRH_deligne_sq_le
import Definitions.Def_RH_CMWindow_Level
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic

namespace RH

noncomputable section

namespace GraphRH
open CMWindow

/-- **Deligne at a prime:** `λ_f(ℓ)² ≤ 4ℓ`. -/
@[blueprint "thm:graphrh-deligne-sq-le"]
theorem deligne_sq_le (L : Level) (f : L.iota) {ℓ : ℕ} (hℓ : ℓ.Prime) :
    (L.lam f ℓ) ^ 2 ≤ 4 * ℓ := by p2m_exact_reverting @P2MW.S_RH_GraphRH_deligne_sq_le.solution

end GraphRH

end

end RH
