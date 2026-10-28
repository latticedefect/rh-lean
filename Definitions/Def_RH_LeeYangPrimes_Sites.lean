-- GENERATED from openai-math/lean/OAI/Bridge/LeeYangPrimes.lean @ d95f025cd
-- (intake copy intake/raw/openai_bridge/lean/OAI/Bridge/LeeYangPrimes.lean, byte-identical to the source at that commit)
-- Def bundle Def_RH_LeeYangPrimes_Sites: LeeYang, fugacity.
-- Generator: scripts/pipeline/gen.py (source_kind oai); config scripts/pipeline/units/unit7.json (gen.py --units unit7).
-- Renaming: `OAI.Bridge.` -> `RH.` (wrapper `namespace OAI` -> `namespace RH`, `Bridge.` dropped), fields `ι` -> `iota`; Mathlib imports = the modules of the kept constants (filtered to 0df444a).
-- Module docstring, section comments and `#print axioms` lines dropped. Do not edit; regenerate.
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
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

/-- **Lee–Yang on the open polydisc:** nonzero whenever every fugacity has `|z_i| < 1`. -/
def LeeYang {ι : Type*} (P : (ι → ℂ) → ℂ) : Prop :=
  ∀ z : ι → ℂ, (∀ i, ‖z i‖ < 1) → P z ≠ 0

/-- The fugacity of the prime `p` at `s`: `z_p = p^{½−s}`. -/
def fugacity (p : ℕ) (s : ℂ) : ℂ := (p : ℂ) ^ ((1 / 2 : ℂ) - s)

end LeeYangPrimes

end

end RH
