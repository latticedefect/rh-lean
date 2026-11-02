-- GENERATED statement from intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean@640650dc (whole file except the chunks of the pasted duplicates (config spans); commit 640650dc, the Hodge realisation, its rank obstruction and converse) :: RH.Plans.HodgeRealisation.weilForm_combo_eq_weilGram
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean; laid out at the pin as module Plans.Nov02.HodgeRealisation = config preamble + lines 1-64, 68-549 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Architect
import P2M.Util
import Solutions.S_RH_HodgeRealisation_weilForm_combo_eq_weilGram
import Definitions.Def_RH_HodgeRealisation
import Definitions.Def_RH_ConnectWeil
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

namespace RH.HodgeRealisation

section
open RH.Thesis
open RH.ConnectWeil Matrix

/-- `weilForm x (sum v_i g_i) = v^T G v` for the polarised Weil Gram matrix `G`, on photon-orthogonal windows. -/
@[blueprint "thm:rh-hodgerealisation-weilform-combo-eq-weilgram"]
theorem weilForm_combo_eq_weilGram {m : ℕ} {x : ℝ} {g : Fin m → ℝ → ℝ} (hg : ∀ i, IsWindow x (g i))
    (hM : ∀ i, poleMoment (g i) = 0) (v : Fin m → ℝ) :
    weilForm x (combo g v) = v ⬝ᵥ (weilGram x g *ᵥ v) := by p2m_exact_reverting @P2MW.S_RH_HodgeRealisation_weilForm_combo_eq_weilGram.solution

end

end RH.HodgeRealisation
