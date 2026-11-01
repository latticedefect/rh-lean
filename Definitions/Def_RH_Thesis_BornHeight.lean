-- GENERATED definitions from intake/raw/plans_2026-10-31/ricci/BornHeight.lean@641222f (namespace RH.Thesis.BornHeight) :: RH.Thesis.BornHeight.Construction, RH.Thesis.BornHeight.Construction.ips, RH.Thesis.BornHeight.Construction.heightForm, RH.Thesis.BornHeight.Construction.split, RH.Thesis.BornHeight.Construction.noConfusion, RH.Thesis.BornHeight.Construction.nacg, RH.Thesis.BornHeight.Construction.casesOn, RH.Thesis.BornHeight.Construction.E, RH.Thesis.BornHeight.Construction.ipsF, RH.Thesis.BornHeight.Construction.mk, RH.Thesis.BornHeight.Construction.bornVec, RH.Thesis.BornHeight.Construction.F, RH.Thesis.BornHeight.Construction.recOn, RH.Thesis.BornHeight.Construction.nacgF, RH.Thesis.BornHeight.Construction.heightVec, RH.Thesis.BornHeight.Construction.mk.noConfusion, RH.Thesis.BornHeight.Construction.height_psd, RH.Thesis.BornHeight.Construction.rec
-- (intake copy intake/raw/plans_2026-10-31/ricci/BornHeight.lean; laid out at the pin as module Plans.Oct31.BornHeight = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit17 (Stage 2 spans; namespaces `CFSG` -> `RH.CFSG`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Real.Basic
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

namespace RH.Thesis.BornHeight

section
open RH.Thesis

/-- **The Born–height construction.** -/
structure Construction where
  /-- the coherent (Born, definite, `p` inert) space and vector -/
  E : Type
  [nacg : NormedAddCommGroup E]
  [ips : InnerProductSpace ℝ E]
  bornVec : ℝ → (ℝ → ℝ) → E
  /-- the incoherent (height, indefinite, `p` split) space, its positive semidefinite height pairing, and vector -/
  F : Type
  [nacgF : NormedAddCommGroup F]
  [ipsF : InnerProductSpace ℝ F]
  heightForm : F →ₗ[ℝ] F →ₗ[ℝ] ℝ
  height_psd : ∀ y, 0 ≤ heightForm y y
  heightVec : ℝ → (ℝ → ℝ) → F
  /-- the gluing of the two Siegel–Weil sides, on every window -/
  split : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ‖bornVec x g‖ ^ 2 + heightForm (heightVec x g) (heightVec x g)

end

end RH.Thesis.BornHeight
