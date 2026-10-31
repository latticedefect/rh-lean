-- GENERATED from new-physics/brandt_bridge/BrandtBridge/TowerEvolution.lean @ 406163015
-- by skeleton subtraction (scripts/extract_decl_graph.lean + extract_sketch_info.lean spans). statement stub of BrandtBridge.Bridge.HilbertPolya.signal_isBigO_of_lemmaA as RH.HilbertPolya.signal_isBigO_of_lemmaA (proof cut at `:=`, `by sorry`).
-- Generator: scripts/pipeline/gen.py; config scripts/pipeline/units/unit8.json, wave <= 1 (gen.py --units unit2,unit3,unit8 --wave 1).
-- Renaming: the source namespace prefix `BrandtBridge.Bridge.` becomes `RH.` (structure, variables, dot notation kept);
-- `import Mathlib` becomes the Mathlib modules the kept declarations' constants live in (filtered to 0df444a).
-- Module docstring and `#print axioms` lines dropped. Do not edit; regenerate.
import Architect
import P2M.Util
import Solutions.S_RH_HilbertPolya_signal_isBigO_of_lemmaA
import Definitions.Def_RH_Target
import Definitions.Def_RH_HilbertPolya_Tower
import Definitions.Def_RH_HilbertPolya_LemmaA
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Logic.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.Defs.Filter
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Cauchy

namespace RH

noncomputable section
open Filter Asymptotics Topology
open scoped Classical InnerProductSpace

namespace HilbertPolya

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **The unitary bound survives the limit.** Lemma A bounds the target's signal by `x^{½+c}`. -/
@[blueprint "thm:hilbertpolya-signal-isbigo-of-lemmaa"]
theorem signal_isBigO_of_lemmaA {Tw : Tower E} {T : Target} {c : ℝ} (h : LemmaA Tw T c) :
    T.signal c =O[atTop] (fun x : ℝ => x ^ (1 / 2 + c)) := by p2m_exact_reverting @P2MW.S_RH_HilbertPolya_signal_isBigO_of_lemmaA.solution

end HilbertPolya

end

end RH
