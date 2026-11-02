-- GENERATED definitions from intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean@8931fbe1 (whole file except the chunks of the pasted duplicates (config spans); commit 8931fbe1, the natural Hodge realisation and the level-167 finite model) :: RH.Plans.NaturalHodge.frickeW, RH.Plans.NaturalHodge.heckeW, RH.Plans.NaturalHodge.HodgeCore, RH.Plans.NaturalHodge.HodgeCore.N, RH.Plans.NaturalHodge.HodgeCore.acg, RH.Plans.NaturalHodge.HodgeCore.mod, RH.Plans.NaturalHodge.HodgeCore.B, RH.Plans.NaturalHodge.HodgeCore.H, RH.Plans.NaturalHodge.HodgeCore.U, RH.Plans.NaturalHodge.HodgeCore.symm, RH.Plans.NaturalHodge.HodgeCore.pos, RH.Plans.NaturalHodge.HodgeCore.orth, RH.Plans.NaturalHodge.HodgeCore.weil_eq, RH.Plans.NaturalHodge.HodgeRealisation, RH.Plans.NaturalHodge.HodgeRealisation.toHodgeCore, RH.Plans.NaturalHodge.HodgeRealisation.hodge, RH.Plans.NaturalHodge.NatData, RH.Plans.NaturalHodge.NatData.F, RH.Plans.NaturalHodge.NatData.F_invol, RH.Plans.NaturalHodge.NatData.F_isom, RH.Plans.NaturalHodge.NatData.F_H, RH.Plans.NaturalHodge.NatData.F_U, RH.Plans.NaturalHodge.NatData.T, RH.Plans.NaturalHodge.NatData.T_selfAdj, RH.Plans.NaturalHodge.NatData.T_F, RH.Plans.NaturalHodge.NatData.T_H, RH.Plans.NaturalHodge.NatData.T_U, RH.Plans.NaturalHodge.NatData.ι, RH.Plans.NaturalHodge.NatData.ι_id, RH.Plans.NaturalHodge.NatData.ι_comp, RH.Plans.NaturalHodge.NatData.ι_B, RH.Plans.NaturalHodge.NatData.ι_H, RH.Plans.NaturalHodge.NatData.ι_U, RH.Plans.NaturalHodge.NatData.ι_F, RH.Plans.NaturalHodge.NatData.ι_T, RH.Plans.NaturalHodge.NaturalHodgeRealisation, RH.Plans.NaturalHodge.NaturalHodgeRealisation.toHodgeRealisation, RH.Plans.NaturalHodge.NaturalHodgeRealisation.nat, RH.Plans.NaturalHodge.EvenNaturalRealisation, RH.Plans.NaturalHodge.EvenNaturalRealisation.toHodgeCore, RH.Plans.NaturalHodge.EvenNaturalRealisation.nat, RH.Plans.NaturalHodge.EvenNaturalRealisation.hodgeEven, RH.Plans.NaturalHodge.oddTests, RH.Plans.NaturalHodge.OddLinearRealisation, RH.Plans.NaturalHodge.OddLinearRealisation.N, RH.Plans.NaturalHodge.OddLinearRealisation.acg, RH.Plans.NaturalHodge.OddLinearRealisation.mod, RH.Plans.NaturalHodge.OddLinearRealisation.B, RH.Plans.NaturalHodge.OddLinearRealisation.neg, RH.Plans.NaturalHodge.OddLinearRealisation.U, RH.Plans.NaturalHodge.OddLinearRealisation.weil_eq, RH.Plans.NaturalHodge.OddPolarisation, RH.Plans.NaturalHodge.L167.Mz, RH.Plans.NaturalHodge.L167.Jz, RH.Plans.NaturalHodge.L167.Kz, RH.Plans.NaturalHodge.L167.massZ, RH.Plans.NaturalHodge.L167.Mz_symm, RH.Plans.NaturalHodge.L167.Kz_symm, RH.Plans.NaturalHodge.L167.B_K_comm, RH.Plans.NaturalHodge.L167.Mz_mass, RH.Plans.NaturalHodge.L167.Bt_mass, RH.Plans.NaturalHodge.L167.frob_invol, RH.Plans.NaturalHodge.L167.mass_frob, RH.Plans.NaturalHodge.L167.mass_sum, RH.Plans.NaturalHodge.L167.Kz_frob, RH.Plans.NaturalHodge.L167.Bt_frob, RH.Plans.NaturalHodge.L167.Kz_mass, RH.Plans.NaturalHodge.L167.Kz_eq, RH.Plans.NaturalHodge.L167.φ, RH.Plans.NaturalHodge.L167.Kr, RH.Plans.NaturalHodge.L167.Br, RH.Plans.NaturalHodge.L167.massR, RH.Plans.NaturalHodge.L167.cast_mulVec, RH.Plans.NaturalHodge.L167.M167R_eq, RH.Plans.NaturalHodge.L167.Kr_eq, RH.Plans.NaturalHodge.L167.Kr_symm, RH.Plans.NaturalHodge.L167.M167R_symm, RH.Plans.NaturalHodge.L167.M167R_mass, RH.Plans.NaturalHodge.L167.Kr_mass, RH.Plans.NaturalHodge.L167.Brt_eq, RH.Plans.NaturalHodge.L167.Br_Kr_comm, RH.Plans.NaturalHodge.L167.Brt_mass, RH.Plans.NaturalHodge.L167.Kr_frob, RH.Plans.NaturalHodge.L167.Brt_frob, RH.Plans.NaturalHodge.L167.mulVec_frob, RH.Plans.NaturalHodge.L167.BH, RH.Plans.NaturalHodge.L167.BH_apply, RH.Plans.NaturalHodge.L167.BH_apply', RH.Plans.NaturalHodge.L167.F167, RH.Plans.NaturalHodge.L167.T167, RH.Plans.NaturalHodge.L167.F167_apply, RH.Plans.NaturalHodge.L167.T167_apply, RH.Plans.NaturalHodge.L167.BH_symm, RH.Plans.NaturalHodge.L167.sum_massR, RH.Plans.NaturalHodge.L167.BH_pos, RH.Plans.NaturalHodge.L167.BH_mass_right, RH.Plans.NaturalHodge.L167.M_psd, RH.Plans.NaturalHodge.L167.BH_hodge, RH.Plans.NaturalHodge.L167.F167_invol, RH.Plans.NaturalHodge.L167.F167_isom, RH.Plans.NaturalHodge.L167.F167_H, RH.Plans.NaturalHodge.L167.T167_selfAdj, RH.Plans.NaturalHodge.L167.T167_F, RH.Plans.NaturalHodge.L167.T167_H, RH.Plans.NaturalHodge.FiniteNaturalModel, RH.Plans.NaturalHodge.FiniteNaturalModel.mk, RH.Plans.NaturalHodge.FiniteNaturalModel.B, RH.Plans.NaturalHodge.FiniteNaturalModel.H, RH.Plans.NaturalHodge.FiniteNaturalModel.F, RH.Plans.NaturalHodge.FiniteNaturalModel.T, RH.Plans.NaturalHodge.FiniteNaturalModel.symm, RH.Plans.NaturalHodge.FiniteNaturalModel.pos, RH.Plans.NaturalHodge.FiniteNaturalModel.hodge, RH.Plans.NaturalHodge.FiniteNaturalModel.F_invol, RH.Plans.NaturalHodge.FiniteNaturalModel.F_isom, RH.Plans.NaturalHodge.FiniteNaturalModel.F_H, RH.Plans.NaturalHodge.FiniteNaturalModel.T_selfAdj, RH.Plans.NaturalHodge.FiniteNaturalModel.T_F, RH.Plans.NaturalHodge.FiniteNaturalModel.T_H, RH.Plans.NaturalHodge.finite167
-- (intake copy intake/raw/plans_2026-11-02/e8_hodge/NaturalHodge.lean; laid out at the pin as module Plans.Nov02.NaturalHodge = config preamble + lines 1-257, 261-907 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit29 (Stage 2 spans; namespaces `RH.Plans.WeilCS` -> `RH.WeilCS`, `RH.Plans.E8Hodge` -> `RH.E8Hodge`, `RH.Plans.HodgeRealisation` -> `RH.HodgeRealisation`, `RH.Plans.NaturalHodge` -> `RH.NaturalHodge`, `RH.Plans.E8Absorption` -> `RH.E8Absorption`, `RH.Plans.DLadder` -> `RH.DLadder`, `RH.Plans.CascadeBridge` -> `RH.CascadeBridge`, `RH.Plans.Hum167` -> `RH.Hum167`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_WeilCS
import Definitions.Def_RH_Thesis_Brandt167
import Definitions.Def_RH_Thesis_BrandtData_Eichler
import Definitions.Def_RH_Thesis_DelignePSD167
import Definitions.Def_RH_Thesis_Ramanujan167
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_WeilParity_Conv
import Definitions.Def_RH_WeilParity_Sectors
import Definitions.Def_RH_WeilParity_Weil
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Algebra.Group.Subsemigroup.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.CauSeq.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Unbundled.Abs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Unbundled.Basic
import Mathlib.Algebra.Order.Ring.Unbundled.Rat
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Group.Defs
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENat.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Defs
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
import Mathlib.Order.Lattice
import Mathlib.Order.Notation
import Mathlib.Order.TypeTags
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
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.UniformSpace.Defs
import Theorems.Thm_RH_Thesis_RicciBrandt167_M167R_quad_lower

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- The Fricke reflection in the centred log chart: `(R g)(w) = g(-w)` (the image of `u -> 1/u`; the Jacobian weight of
`BKBoundary.fricke` is absorbed by the chart `phi_f(v) = e^{v/2} f(e^v)`). -/
def frickeW (g : ℝ → ℝ) : ℝ → ℝ := fun w => g (-w)

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **The Hecke operator on windows**: `T_p = sqrt p (U_{log p} + U_{-log p})`, i.e. `sqrt p` times the symmetrised prime
translation `g(w + log p) + g(w - log p)` (the sector-preserving operator `2 cosh(log p · A)` of `BKBoundary`). The
normalisation `sqrt p` makes the photon eigenvalue `p + 1 = sigma_1(p)` (`poleMoment_heckeW`). -/
noncomputable def heckeW (p : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun w => Real.sqrt p * (g (w + Real.log p) + g (w - Real.log p))

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- The data of a Hodge realisation WITHOUT the Hodge hypothesis (same fields as `HodgeRealisation.lean` minus `hodge`):
a vector space `N x`, a symmetric form `B x`, a class `H x` of positive square (the photon) and a linear `U x` from test
functions with `B (U g) H = 0` and `weilForm x g = -B (U g) (U g)` on photon-free windows. -/
structure HodgeCore where
  N : ℝ → Type
  [acg : ∀ x, AddCommGroup (N x)]
  [mod : ∀ x, Module ℝ (N x)]
  B : ∀ x, LinearMap.BilinForm ℝ (N x)
  H : ∀ x, N x
  U : ∀ x, (ℝ → ℝ) →ₗ[ℝ] N x
  symm : ∀ x : ℝ, 1 < x → ∀ a b : N x, B x a b = B x b a
  pos : ∀ x : ℝ, 1 < x → 0 < B x (H x) (H x)
  orth : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → B x (U x g) (H x) = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = -(B x (U x g) (U x g))

attribute [instance] HodgeCore.acg HodgeCore.mod

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **The (abstract) Hodge realisation** of `HodgeRealisation.lean`: a `HodgeCore` plus the Hodge hypothesis. -/
structure HodgeRealisation extends HodgeCore where
  hodge : ∀ x : ℝ, 1 < x → HodgeHyp (B x) (H x)

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **The naturality data on a Hodge core.**
* *Fricke*: a linear involution `F x` of `N x`, a `B x`-isometry fixing the photon `H x`, with `U x (R g) = F x (U x g)` on
  photon-free windows, `R = frickeW` the log-chart reflection. (Since `R g = g` on windows, this says
  `U x g` is `F`-fixed: `F_U_fix`. The Fricke field is free on windows; `F = id` satisfies it.)
* *Hecke*: for each prime `p` a linear `T x p` on `N x`, `B`-self-adjoint, commuting with `F`, with photon eigenvalue
  `p + 1 = sigma_1(p)` (the sealed `BrandtTower.photon_eigen`), intertwining `U` with `heckeW p` (the symmetrised prime
  translation `sqrt p (U_{log p} + U_{-log p})`) whenever the result is again a window of level `x`.
* *Scaling*: maps `iota x y : N x -> N y` (`1 < x <= y`), functorial, compatible with `B`, `H`, `U` (windows at `x` are
  windows at `y`), `F`, `T`. -/
structure NatData (C : HodgeCore) where
  F : ∀ x, C.N x →ₗ[ℝ] C.N x
  F_invol : ∀ x v, F x (F x v) = v
  F_isom : ∀ x : ℝ, 1 < x → ∀ a b, C.B x (F x a) (F x b) = C.B x a b
  F_H : ∀ x : ℝ, 1 < x → F x (C.H x) = C.H x
  F_U : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → C.U x (frickeW g) = F x (C.U x g)
  T : ∀ x, ℕ → C.N x →ₗ[ℝ] C.N x
  T_selfAdj : ∀ x : ℝ, 1 < x → ∀ p : ℕ, p.Prime → ∀ a b, C.B x (T x p a) b = C.B x a (T x p b)
  T_F : ∀ x : ℝ, ∀ p : ℕ, p.Prime → ∀ a, T x p (F x a) = F x (T x p a)
  T_H : ∀ x : ℝ, 1 < x → ∀ p : ℕ, p.Prime → T x p (C.H x) = ((p : ℝ) + 1) • C.H x
  T_U : ∀ x : ℝ, 1 < x → ∀ p : ℕ, p.Prime → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    IsWindow x (heckeW p g) → C.U x (heckeW p g) = T x p (C.U x g)
  ι : ∀ x y, C.N x →ₗ[ℝ] C.N y
  ι_id : ∀ x v, ι x x v = v
  ι_comp : ∀ x y z : ℝ, 1 < x → x ≤ y → y ≤ z → ∀ v, ι y z (ι x y v) = ι x z v
  ι_B : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ a b, C.B y (ι x y a) (ι x y b) = C.B x a b
  ι_H : ∀ x y : ℝ, 1 < x → x ≤ y → ι x y (C.H x) = C.H y
  ι_U : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ι x y (C.U x g) = C.U y g
  ι_F : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ v, ι x y (F x v) = F y (ι x y v)
  ι_T : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ p : ℕ, p.Prime → ∀ v, ι x y (T x p v) = T y p (ι x y v)

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **A natural Hodge realisation**: a Hodge realisation (so RH-strength by `rh_of_hodgeRealisation`) together with
Fricke, Hecke and scaling naturality. -/
structure NaturalHodgeRealisation extends HodgeRealisation where
  nat : NatData toHodgeRealisation.toHodgeCore

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **An even-sector natural realisation**: the same data, but the Hodge hypothesis is demanded ONLY on the Fricke-even
(`F D = D`, Neumann, photon-containing) sector. The odd (`F D = -D`, Dirichlet) half is not asked for. -/
structure EvenNaturalRealisation extends HodgeCore where
  nat : NatData toHodgeCore
  hodgeEven : ∀ x : ℝ, 1 < x → ∀ D : N x, nat.F x D = D → B x D (H x) = 0 → B x D D ≤ 0

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open RH.WeilParity

/-- The odd test functions `C_c^∞(ℝ)`, `g(-u) = -g(u)`: a real vector space (the Fricke-odd, Dirichlet sector). -/
def oddTests : Submodule ℝ (ℝ → ℝ) where
  carrier := {g | IsTest g ∧ ∀ u, g (-u) = -g u}
  add_mem' := fun {f g} hf hg =>
    ⟨⟨hf.1.1.add hg.1.1, hf.1.2.add hg.1.2⟩, fun u => by
      show f (-u) + g (-u) = -(f u + g u)
      rw [hf.2 u, hg.2 u]; ring⟩
  zero_mem' := ⟨⟨contDiff_const, HasCompactSupport.zero⟩, fun u => by simp⟩
  smul_mem' := fun a g hg =>
    ⟨⟨hg.1.1.const_smul a, hg.1.2.smul_left (f := fun _ => a)⟩, fun u => by simp [hg.2 u]⟩

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open RH.WeilParity

/-- **A linear odd-sector realisation**: the odd half of a natural Hodge realisation, as a vector space `N` with a form
`B` that is negative semidefinite (the odd half of the Hodge hypothesis, `B ≤ 0` on the `F = -1` eigenspace) and a LINEAR
`U` from odd test functions with `weil (g ⋆ g̃) = -B (U g) (U g)`. -/
structure OddLinearRealisation where
  N : Type
  [acg : AddCommGroup N]
  [mod : Module ℝ N]
  B : LinearMap.BilinForm ℝ N
  neg : ∀ v : N, B v v ≤ 0
  U : oddTests →ₗ[ℝ] N
  weil_eq : ∀ g : oddTests, weil (conv g g) = -(B (U g) (U g))

attribute [instance] OddLinearRealisation.acg OddLinearRealisation.mod

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open RH.WeilParity

/-- **The polarisation datum.** The one analytic input the odd realisation needs beyond positivity: the quadratic form
`g ↦ W(g ⋆ g̃)` on odd test functions is the diagonal of a bilinear form. (It needs the classical archimedean
integrability of `g ⋆ h̃` for two test functions, the pair version of the sealed `harch` hypothesis; nothing sealed gives
bilinearity.) -/
def OddPolarisation : Prop :=
  ∃ P : LinearMap.BilinForm ℝ oddTests, ∀ g : oddTests, weil (conv g g) = P g g

end

end RH.NaturalHodge

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- Integer form of the Eichler-symmetrised Brandt object `M = 3 D - B D` (`M167R` is its image in `ℝ`). -/
def Mz : Matrix (Fin 15) (Fin 15) ℤ :=
  (3 : ℤ) • RH.Thesis.BrandtData.D167 - RH.Thesis.BrandtData.B167 * RH.Thesis.BrandtData.D167

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The all-ones matrix. -/
def Jz : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun _ _ => 1

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The Hodge kernel at level 167, integer form: `K = J - M`. -/
def Kz : Matrix (Fin 15) (Fin 15) ℤ := Jz - Mz

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- Eichler `mass` vector (the photon of the dual picture), `Σ = 83`. -/
def massZ : Fin 15 → ℤ := mass167

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Mz_symm : Mzᵀ = Mz := by decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kz_symm : Kzᵀ = Kz := by decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem B_K_comm : RH.Thesis.BrandtData.B167 * Kz = Kz * RH.Thesis.BrandtData.B167ᵀ := by decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Mz_mass : Mz *ᵥ massZ = 0 := by decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Bt_mass : RH.Thesis.BrandtData.B167ᵀ *ᵥ massZ = (3 : ℤ) • massZ := by decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem frob_invol : ∀ i, frob167 (frob167 i) = i := by decide

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem mass_frob : ∀ i, mass167 (frob167 i) = mass167 i := by decide

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem mass_sum : ∑ i, mass167 i = 83 := by decide

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kz_frob : Kz.submatrix frob167 frob167 = Kz := by decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Bt_frob : (RH.Thesis.BrandtData.B167ᵀ).submatrix frob167 frob167 = RH.Thesis.BrandtData.B167ᵀ := by
  decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kz_mass : Kz *ᵥ massZ = fun _ => 83 := by decide +kernel

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kz_eq : Kz = Jz - Mz := rfl

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The cast `ℤ`-matrices `→ ℝ`-matrices, as a ring homomorphism. -/
abbrev φ : Matrix (Fin 15) (Fin 15) ℤ →+* Matrix (Fin 15) (Fin 15) ℝ := (Int.castRingHom ℝ).mapMatrix

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The real Hodge kernel at level 167. -/
def Kr : Matrix (Fin 15) (Fin 15) ℝ := φ Kz

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The Brandt matrix `B₂(167)` over `ℝ`. -/
def Br : Matrix (Fin 15) (Fin 15) ℝ := φ RH.Thesis.BrandtData.B167

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The Eichler mass vector over `ℝ`: the photon `H`. -/
def massR : Fin 15 → ℝ := fun i => (mass167 i : ℝ)

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- Transfer of an integer `mulVec` identity to `ℝ`. -/
theorem cast_mulVec (A : Matrix (Fin 15) (Fin 15) ℤ) (v w : Fin 15 → ℤ) (v' w' : Fin 15 → ℝ)
    (hv : ∀ i, (v i : ℝ) = v' i) (hw : ∀ i, (w i : ℝ) = w' i) (h : A *ᵥ v = w) : φ A *ᵥ v' = w' := by
  have hv' : v' = fun i => (v i : ℝ) := funext fun i => (hv i).symm
  subst hv'
  funext i
  have := RingHom.map_mulVec (Int.castRingHom ℝ) A v i
  rw [h] at this
  rw [← hw i]
  exact this.symm

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem M167R_eq : M167R = φ Mz := by
  have h1 : φ RH.Thesis.BrandtData.D167 = D167R := rfl
  have h2 : φ RH.Thesis.BrandtData.B167 = B167R := rfl
  unfold Mz M167R
  rw [map_sub, map_zsmul, map_mul, h1, h2]
  congr 1
  simpa using (Int.cast_smul_eq_zsmul ℝ 3 D167R)

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kr_eq : Kr = Matrix.of (fun _ _ => (1 : ℝ)) - M167R := by
  rw [M167R_eq, Kr, Kz_eq, map_sub]
  congr 1
  ext i j; simp [Jz]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kr_symm : Krᵀ = Kr := by
  have := congrArg φ Kz_symm
  have h2 : (φ Kz)ᵀ = φ Kzᵀ := Matrix.transpose_map
  unfold Kr; rw [h2]; exact this

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem M167R_symm : M167Rᵀ = M167R := by
  rw [M167R_eq]
  have := congrArg φ Mz_symm
  have h2 : (φ Mz)ᵀ = φ Mzᵀ := Matrix.transpose_map
  rw [h2]; exact this

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem M167R_mass : M167R *ᵥ massR = 0 := by
  rw [M167R_eq]
  exact cast_mulVec Mz massZ 0 massR 0 (fun i => rfl) (fun i => by simp) Mz_mass

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kr_mass : Kr *ᵥ massR = fun _ => 83 :=
  cast_mulVec Kz massZ (fun _ => 83) massR _ (fun i => rfl) (fun i => by simp) Kz_mass

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Brt_eq : Brᵀ = φ (RH.Thesis.BrandtData.B167ᵀ) := by
  unfold Br; exact Matrix.transpose_map

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Br_Kr_comm : Br * Kr = Kr * Brᵀ := by
  have := congrArg φ B_K_comm
  rw [map_mul, map_mul] at this
  rw [Brt_eq]; exact this

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Brt_mass : Brᵀ *ᵥ massR = (3 : ℝ) • massR := by
  rw [Brt_eq]
  exact cast_mulVec _ massZ ((3 : ℤ) • massZ) massR _ (fun i => rfl)
    (fun i => by simp [massZ, massR]) Bt_mass

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Kr_frob : Kr.submatrix frob167 frob167 = Kr := by
  have := congrArg φ Kz_frob
  have h2 : (φ Kz).submatrix frob167 frob167 = φ (Kz.submatrix frob167 frob167) := Matrix.submatrix_map _ _ _ _
  unfold Kr; rw [h2]; exact this

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem Brt_frob : (Brᵀ).submatrix frob167 frob167 = Brᵀ := by
  rw [Brt_eq]
  have := congrArg φ Bt_frob
  have h2 : (φ (RH.Thesis.BrandtData.B167ᵀ)).submatrix frob167 frob167
      = φ ((RH.Thesis.BrandtData.B167ᵀ).submatrix frob167 frob167) := Matrix.submatrix_map _ _ _ _
  rw [h2]; exact this

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- `A *ᵥ (y ∘ σ) = (A *ᵥ y) ∘ σ` for a `σ`-invariant matrix. -/
theorem mulVec_frob (A : Matrix (Fin 15) (Fin 15) ℝ) (h : A.submatrix frob167 frob167 = A) (y : Fin 15 → ℝ) :
    A *ᵥ (fun j => y (frob167 j)) = fun i => (A *ᵥ y) (frob167 i) := by
  funext i
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp frob167 (fun j => A (frob167 i) j * y j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun h i) j
  simp only [submatrix_apply] at this
  rw [this]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- **The level-167 Hodge form** `B(x, y) = x ⬝ K y` with `K = J - M` (`M = 3D - BD`, `J` = all ones):
`B(x, y) = (Σ x)(Σ y) - x ⬝ M y`. One positive direction (the photon `mass`), `-M` negative semidefinite. -/
noncomputable def BH : LinearMap.BilinForm ℝ (Fin 15 → ℝ) := Matrix.toBilin' Kr

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem BH_apply (x y : Fin 15 → ℝ) : BH x y = x ⬝ᵥ (Kr *ᵥ y) := by
  simp [BH, Matrix.toBilin'_apply']

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem BH_apply' (x y : Fin 15 → ℝ) : BH x y = (∑ i, x i) * (∑ i, y i) - x ⬝ᵥ (M167R *ᵥ y) := by
  have hJ : (Matrix.of (fun (_ : Fin 15) (_ : Fin 15) => (1 : ℝ))) *ᵥ y = fun _ => ∑ j, y j := by
    funext i; simp [mulVec, dotProduct]
  rw [BH_apply, Kr_eq, Matrix.sub_mulVec, dotProduct_sub, hJ]
  simp [dotProduct, Finset.sum_mul]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The Fricke / Atkin-Lehner involution at level 167: `x ↦ x ∘ frob167`. -/
noncomputable def F167 : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) := LinearMap.funLeft ℝ ℝ frob167

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- The Hecke operator `T_2` at level 167: `x ↦ B₂ᵀ x`. -/
noncomputable def T167 : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) := Matrix.toLin' Brᵀ

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem F167_apply (x : Fin 15 → ℝ) : F167 x = fun i => x (frob167 i) := rfl

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem T167_apply (x : Fin 15 → ℝ) : T167 x = Brᵀ *ᵥ x := by simp [T167]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem BH_symm (x y : Fin 15 → ℝ) : BH x y = BH y x := by
  rw [BH_apply, BH_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Kr_symm, dotProduct_comm]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem sum_massR : ∑ i, massR i = 83 := by
  have := mass_sum
  unfold massR
  exact_mod_cast this

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem BH_pos : 0 < BH massR massR := by
  rw [BH_apply, Kr_mass]
  simp only [dotProduct]
  rw [← Finset.sum_mul, sum_massR]
  norm_num

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem BH_mass_right (D : Fin 15 → ℝ) : BH D massR = 83 * ∑ i, D i := by
  rw [BH_apply, Kr_mass]
  simp [dotProduct, ← Finset.sum_mul, mul_comm]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- `M = 3D - BD` is positive semidefinite, from the sealed quadratic lower bound on `mass^perp` plus `M · mass = 0`. -/
theorem M_psd (x : Fin 15 → ℝ) : 0 ≤ x ⬝ᵥ (M167R *ᵥ x) := by
  have hm0 : massR ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [massR, mass167] at this
  have hs : 0 < massR ⬝ᵥ massR := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    intro h
    exact hm0 (dotProduct_self_eq_zero.mp h.symm)
  set a := (massR ⬝ᵥ x) / (massR ⬝ᵥ massR) with ha
  set y := x - a • massR with hy
  have hmy : massR ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, smul_eq_mul, ha]
    field_simp
    ring
  have hx : x = y + a • massR := by rw [hy]; abel
  have h2 : massR ⬝ᵥ (M167R *ᵥ y) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, M167R_symm, M167R_mass]; simp
  have hq := RH.Thesis.RicciBrandt167.M167R_quad_lower y hmy
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hc : 0 ≤ 3 - 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hyM : 0 ≤ y ⬝ᵥ (M167R *ᵥ y) := le_trans (mul_nonneg hc hyy) hq
  have hmassM : massR ⬝ᵥ (M167R *ᵥ massR) = 0 := by rw [M167R_mass]; simp
  have hyMm : y ⬝ᵥ (M167R *ᵥ massR) = 0 := by rw [M167R_mass]; simp
  rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, hyMm, h2, hmassM]
  simpa using hyM

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- **The finite-place Hodge hypothesis at level 167.** `HodgeHyp (BH, mass)`: any class `B`-orthogonal to the photon has
non-positive square. (From the sealed `M167R_quad_lower`.) -/
theorem BH_hodge (D : Fin 15 → ℝ) (hD : BH D massR = 0) : BH D D ≤ 0 := by
  rw [BH_mass_right] at hD
  have hsum : ∑ i, D i = 0 := by linarith
  rw [BH_apply', hsum]
  have := M_psd D
  linarith

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem F167_invol (x : Fin 15 → ℝ) : F167 (F167 x) = x := by
  funext i; simp [F167_apply, frob_invol]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem F167_isom (x y : Fin 15 → ℝ) : BH (F167 x) (F167 y) = BH x y := by
  rw [BH_apply, BH_apply, F167_apply, F167_apply, mulVec_frob Kr Kr_frob]
  simp only [dotProduct]
  exact Equiv.sum_comp frob167 (fun i => x i * (Kr *ᵥ y) i)

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem F167_H : F167 massR = massR := by
  funext i; simp [F167_apply, massR, mass_frob]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem T167_selfAdj (x y : Fin 15 → ℝ) : BH (T167 x) y = BH x (T167 y) := by
  rw [BH_apply, BH_apply, T167_apply, T167_apply, Matrix.mulVec_transpose (A := Br) (x := x),
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Br_Kr_comm]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem T167_F (x : Fin 15 → ℝ) : T167 (F167 x) = F167 (T167 x) := by
  rw [T167_apply, T167_apply, F167_apply, F167_apply, mulVec_frob Brᵀ Brt_frob]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge.L167

section
open RH.WeilCS
open RH.Thesis MeasureTheory
open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

theorem T167_H : T167 massR = (3 : ℝ) • massR := by
  rw [T167_apply, Brt_mass]

end

end RH.NaturalHodge.L167

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **A single-level (finite-place) natural Hodge model**: the Hodge, Fricke and Hecke fields of `NatData`, without windows
or `U` (there is no archimedean test-function space at one finite level). `lam` is the photon eigenvalue of the Hecke
operator (`p + 1`). -/
structure FiniteNaturalModel (V : Type) [AddCommGroup V] [Module ℝ V] (lam : ℝ) where
  B : LinearMap.BilinForm ℝ V
  H : V
  F : V →ₗ[ℝ] V
  T : V →ₗ[ℝ] V
  symm : ∀ a b, B a b = B b a
  pos : 0 < B H H
  hodge : HodgeHyp B H
  F_invol : ∀ v, F (F v) = v
  F_isom : ∀ a b, B (F a) (F b) = B a b
  F_H : F H = H
  T_selfAdj : ∀ a b, B (T a) b = B a (T b)
  T_F : ∀ a, T (F a) = F (T a)
  T_H : T H = lam • H

end

end RH.NaturalHodge

namespace RH.NaturalHodge

section
open RH.WeilCS
open RH.Thesis MeasureTheory

/-- **The finite-place natural Hodge model at level 167** (`p = 2`, photon eigenvalue `p + 1 = 3`): `V = ℝ^15` (the 15
supersingular classes), `B = J - (3D - BD)` (one positive direction, the Eichler mass photon), `F` = the sealed
Atkin-Lehner / Frobenius involution `frob167`, `T` = the Brandt operator `T_2`. The Hodge hypothesis is the sealed
`M167R_quad_lower`; the Fricke and Hecke fields are kernel-checked integer certificates transported to `ℝ`. -/
noncomputable def finite167 : FiniteNaturalModel (Fin 15 → ℝ) 3 where
  B := L167.BH
  H := L167.massR
  F := L167.F167
  T := L167.T167
  symm := L167.BH_symm
  pos := L167.BH_pos
  hodge := fun D hD => L167.BH_hodge D hD
  F_invol := L167.F167_invol
  F_isom := L167.F167_isom
  F_H := L167.F167_H
  T_selfAdj := L167.T167_selfAdj
  T_F := L167.T167_F
  T_H := L167.T167_H

end

end RH.NaturalHodge
