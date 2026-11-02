-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean@640650dc (whole file except the chunks of the pasted duplicates (config spans); commit 640650dc, the Hodge realisation, its rank obstruction and converse) :: RH.Plans.HodgeRealisation.HodgeRealisation, RH.Plans.HodgeRealisation.HodgeRealisation.N, RH.Plans.HodgeRealisation.HodgeRealisation.acg, RH.Plans.HodgeRealisation.HodgeRealisation.mod, RH.Plans.HodgeRealisation.HodgeRealisation.B, RH.Plans.HodgeRealisation.HodgeRealisation.H, RH.Plans.HodgeRealisation.HodgeRealisation.U, RH.Plans.HodgeRealisation.HodgeRealisation.symm, RH.Plans.HodgeRealisation.HodgeRealisation.pos, RH.Plans.HodgeRealisation.HodgeRealisation.hodge, RH.Plans.HodgeRealisation.HodgeRealisation.orth, RH.Plans.HodgeRealisation.HodgeRealisation.weil_eq, RH.Plans.HodgeRealisation.weilGram
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/HodgeRealisation.lean; laid out at the pin as module Plans.Nov02.HodgeRealisation = config preamble + lines 1-64, 68-549 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_WeilCS
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.Defs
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

namespace RH.HodgeRealisation

section
open RH.WeilCS
open RH.Thesis

set_option linter.dupNamespace false in
/-- **The Hodge realisation.** For each support `x`: a real vector space `N x`, a bilinear form `B x` (symmetric for `x > 1`),
a class `H x` (the photon, the ample class) with `B x (H x) (H x) > 0` and the Hodge hypothesis for `(B x, H x)`, and a linear
map `U x` from test functions such that on every photon-orthogonal window `g` of level `x`:
`B x (U x g) (H x) = 0` and `weilForm x g = -(B x (U x g) (U x g))`. The fields are required only for `x > 1`. -/
structure HodgeRealisation where
  N : ℝ → Type
  [acg : ∀ x, AddCommGroup (N x)]
  [mod : ∀ x, Module ℝ (N x)]
  B : ∀ x, LinearMap.BilinForm ℝ (N x)
  H : ∀ x, N x
  U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] N x
  symm : ∀ x : ℝ, 1 < x → ∀ a b : N x, B x a b = B x b a
  pos : ∀ x : ℝ, 1 < x → 0 < B x (H x) (H x)
  hodge : ∀ x : ℝ, 1 < x → HodgeHyp (B x) (H x)
  orth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → B x (U x g) (H x) = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = -(B x (U x g) (U x g))

attribute [instance] HodgeRealisation.acg HodgeRealisation.mod

end

end RH.HodgeRealisation

namespace RH.HodgeRealisation

section
open RH.WeilCS
open RH.Thesis
open Matrix

/-- The polarised Weil Gram matrix of a finite family of windows: `Gᵢⱼ = (W(gᵢ+gⱼ) − W(gᵢ) − W(gⱼ))/2`. -/
noncomputable def weilGram {m : ℕ} (x : ℝ) (g : Fin m → ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => (weilForm x (g i + g j) - weilForm x (g i) - weilForm x (g j)) / 2

end

end RH.HodgeRealisation
