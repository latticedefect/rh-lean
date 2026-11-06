-- GENERATED definitions from intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean@29e4718a (whole file; commit 29e4718a, weight-k cascade levels, the E8 and D16 rungs, and the Hecke-weight negatives) :: RH.WLevel.WLevel, RH.WLevel.WLevel.mk, RH.WLevel.WLevel.V, RH.WLevel.WLevel.acg, RH.WLevel.WLevel.mod, RH.WLevel.WLevel.B, RH.WLevel.WLevel.H, RH.WLevel.WLevel.F, RH.WLevel.WLevel.T, RH.WLevel.WLevel.weight, RH.WLevel.WLevel.primes, RH.CascadeBridge.CascadeLevel.toW, RH.WLevel.level167W, RH.WLevel.e8Rung, RH.WLevel.V16, RH.WLevel.B16, RH.WLevel.H16, RH.WLevel.B16_apply, RH.WLevel.B16_symm, RH.WLevel.B16_H, RH.WLevel.B16_hodge, RH.WLevel.d16Rung, RH.WLevel.WCascade, RH.WLevel.WCascade.L, RH.WLevel.WCascade.vis
-- (intake copy intake/raw/plans_2026-11-05/dimension_collapse/WLevel.lean; laid out at the pin as module Plans.Nov05.WLevel = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit37 (Stage 2 spans; namespaces `RH.Plans.FillM8` -> `RH.FillM8`).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_CascadeBridge
import Definitions.Def_RH_E8Hodge
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_WeilCS
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Action.Prod
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.Nat
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Defs
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Notation.Defs
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Notation.Prod
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.ZeroLEOne
import Mathlib.Algebra.Ring.CompTypeclasses
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Star
import Mathlib.Data.Set.Defs
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.Basic
import Mathlib.Order.Defs.LinearOrder
import Mathlib.Order.Defs.PartialOrder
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
import Theorems.Thm_RH_E8Hodge_e8_posDef
import Theorems.Thm_RH_E8Hodge_lattice_hodgeHyp

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- **A weight-`k` level of the cascade**: a finite natural Hodge model (photon `H` with `B(H, H) > 0`, Hodge
hypothesis), Fricke `F` (a `B`-isometric involution fixing `H`), and Hecke operators `T p` for `p ∈ primes` (primes not
dividing the level), `B`-self-adjoint, commuting with `F`, with photon eigenvalue `σ_{k−1}(p) = 1 + p^{k−1}`. -/
structure WLevel where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℝ V]
  B : LinearMap.BilinForm ℝ V
  H : V
  F : V →ₗ[ℝ] V
  T : ℕ → V →ₗ[ℝ] V
  weight : ℕ
  level : ℕ
  level_pos : 0 < level
  primes : Set ℕ
  primes_prime : ∀ p ∈ primes, p.Prime ∧ ¬ p ∣ level
  symm : ∀ a b, B a b = B b a
  pos : 0 < B H H
  hodge : HodgeHyp B H
  F_invol : ∀ v, F (F v) = v
  F_isom : ∀ a b, B (F a) (F b) = B a b
  F_H : F H = H
  T_selfAdj : ∀ p ∈ primes, ∀ a b, B (T p a) b = B a (T p b)
  T_F : ∀ p ∈ primes, ∀ a, T p (F a) = F (T p a)
  T_H : ∀ p ∈ primes, T p H = (1 + (p : ℝ) ^ (weight - 1)) • H

attribute [instance] WLevel.acg WLevel.mod

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- **Every frozen cascade level is a weight-2 level**: `σ₁(p) = 1 + p`, and a prime `p ≠ q` does not divide the
prime level `q`. -/
def _root_.RH.CascadeBridge.CascadeLevel.toW (L : CascadeLevel) : WLevel where
  V := L.V
  B := L.B
  H := L.H
  F := L.F
  T := L.T
  weight := 2
  level := L.level
  level_pos := L.level_prime.pos
  primes := L.primes
  primes_prime := fun p hp => ⟨(L.primes_prime p hp).1, fun hd =>
    (L.primes_prime p hp).2 ((Nat.prime_dvd_prime_iff_eq (L.primes_prime p hp).1 L.level_prime).mp hd)⟩
  symm := L.symm
  pos := L.pos
  hodge := L.hodge
  F_invol := L.F_invol
  F_isom := L.F_isom
  F_H := L.F_H
  T_selfAdj := L.T_selfAdj
  T_F := L.T_F
  T_H := fun p hp => by rw [L.T_H p hp]; norm_num [add_comm]

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- The level-167 Brandt model as a weight-2 level. -/
noncomputable def level167W : WLevel := level167.toW

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
/-- **The `E₈` rung**: weight 4, level 1. `V = ℝ^{U ⊕ E₈}`, `B = U ⊕ E₈(−1)`, photon `H = e + f` (`B(H, H) = 2`), Hodge
hypothesis = the sealed `lattice_hodgeHyp`; Fricke = `id`; `T p = σ₃(p) · id = (1 + p³) · id` for every prime `p`. -/
noncomputable def e8Rung : WLevel where
  V := Idx → ℝ
  B := latB
  H := Hcls
  F := LinearMap.id
  T := fun p => ((1 : ℝ) + (p : ℝ) ^ 3) • LinearMap.id
  weight := 4
  level := 1
  level_pos := one_pos
  primes := {p | p.Prime}
  primes_prime := fun p hp => ⟨hp, fun hd => (hp : p.Prime).one_lt.ne' (Nat.dvd_one.mp hd)⟩
  symm := latB_symm
  pos := by rw [latB_H_H]; norm_num
  hodge := lattice_hodgeHyp
  F_invol := fun _ => rfl
  F_isom := fun _ _ => rfl
  F_H := rfl
  T_selfAdj := fun _ _ a b => by simp
  T_F := fun _ _ _ => rfl
  T_H := fun _ _ => rfl

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
/-- The D16⁺ rung's space: `ℝ^{U ⊕ E₈} × ℝ^{E₈}`. -/
abbrev V16 := (Idx → ℝ) × (Fin 8 → ℝ)

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
/-- The D16⁺ rung's form `U ⊕ (E₈ ⊕ E₈)(−1)`: `B((x, w), (y, z)) = latB x y − wᵀ C₈ z`. Over `ℝ` this is the real form
of `U ⊕ D16⁺(−1)` (D16⁺ and `E₈ ⊕ E₈` are the two classes of one genus; same real form, same theta series
`Θ = E₈`, the sealed `thetaPairMF_eq`). -/
noncomputable def B16 : LinearMap.BilinForm ℝ V16 :=
  latB.compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) +
    (negForm C8).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
/-- The D16⁺ rung's photon `(e + f, 0)`. -/
def H16 : V16 := (Hcls, 0)

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
theorem B16_apply (a b : V16) : B16 a b = latB a.1 b.1 + negForm C8 a.2 b.2 := by
  simp [B16]

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
theorem B16_symm (a b : V16) : B16 a b = B16 b a := by
  rw [B16_apply, B16_apply, latB_symm, negForm_symm C8 C8_transpose]

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
theorem B16_H : B16 H16 H16 = 2 := by
  rw [B16_apply]; simp [H16, latB_H_H]

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

open RH.E8Hodge in
/-- **The Hodge hypothesis for the D16⁺ rung** (signature `(1, 17)`): on `H⊥` the `U ⊕ E₈(−1)` part is `≤ 0` by the
sealed `lattice_hodgeHyp`, and the second `E₈(−1)` is `≤ 0` by the sealed `e8_posDef`. -/
theorem B16_hodge : HodgeHyp B16 H16 := by
  intro D hD
  rw [B16_apply] at hD ⊢
  simp only [H16, map_zero, add_zero] at hD
  have h1 := lattice_hodgeHyp D.1 hD
  have hq := e8_posDef.posSemidef.dotProduct_mulVec_nonneg (x := D.2)
  simp only [star_trivial] at hq
  rw [negForm_apply]
  linarith

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- **The D16⁺ rung**: weight 8, level 1. `B = U ⊕ (E₈ ⊕ E₈)(−1)` (`dim = 18`), photon `(e + f, 0)`, Hodge hypothesis
`B16_hodge`; Fricke = `id`; `T p = σ₇(p) · id = (1 + p⁷) · id` for every prime `p`. -/
noncomputable def d16Rung : WLevel where
  V := V16
  B := B16
  H := H16
  F := LinearMap.id
  T := fun p => ((1 : ℝ) + (p : ℝ) ^ 7) • LinearMap.id
  weight := 8
  level := 1
  level_pos := one_pos
  primes := {p | p.Prime}
  primes_prime := fun p hp => ⟨hp, fun hd => (hp : p.Prime).one_lt.ne' (Nat.dvd_one.mp hd)⟩
  symm := B16_symm
  pos := by rw [B16_H]; norm_num
  hodge := B16_hodge
  F_invol := fun _ => rfl
  F_isom := fun _ _ => rfl
  F_H := rfl
  T_selfAdj := fun _ _ a b => by simp
  T_F := fun _ _ _ => rfl
  T_H := fun _ _ => rfl

end

end RH.WLevel

namespace RH.WLevel

section
open RH.WeilCS RH.NaturalHodge RH.NaturalHodge.L167 RH.CascadeBridge
open RH.Thesis

/-- **The cascade over weight-`k` levels.** As `DimCascade` (rungs `k : ℕ` at `d = 8(k + 1)`, transition maps,
exhausting visible windows, linear `U` with `weilForm = −B(U g, U g)` and `U g ⟂ H`), with the `E₈` model at rung 0
(`d = 8`), the D16⁺ model at rung 1 (`d = 16`) and the level-167 model at rung 3 (`d = 32`). -/
structure WCascade where
  L : ℕ → WLevel
  e : ∀ {k j : ℕ}, k ≤ j → (L k).V →ₗ[ℝ] (L j).V
  e_id : ∀ {k : ℕ} (h : k ≤ k) (v : (L k).V), e h v = v
  e_comp : ∀ {k j l : ℕ} (h₁ : k ≤ j) (h₂ : j ≤ l) (v : (L k).V), e h₂ (e h₁ v) = e (h₁.trans h₂) v
  e_B : ∀ {k j : ℕ} (h : k ≤ j) (a b : (L k).V), (L j).B (e h a) (e h b) = (L k).B a b
  e_H : ∀ {k j : ℕ} (h : k ≤ j), e h (L k).H = (L j).H
  e_F : ∀ {k j : ℕ} (h : k ≤ j) (v : (L k).V), e h ((L k).F v) = (L j).F (e h v)
  e_T : ∀ {k j : ℕ} (h : k ≤ j) (p : ℕ), p ∈ (L k).primes → p ∈ (L j).primes →
    ∀ v : (L k).V, e h ((L k).T p v) = (L j).T p (e h v)
  eqE8 : ∃ φ : (L 0).V ≃ₗ[ℝ] e8Rung.V, (∀ a b, (L 0).B a b = e8Rung.B (φ a) (φ b)) ∧ φ (L 0).H = e8Rung.H
  eqD16 : ∃ φ : (L 1).V ≃ₗ[ℝ] d16Rung.V, (∀ a b, (L 1).B a b = d16Rung.B (φ a) (φ b)) ∧ φ (L 1).H = d16Rung.H
  eq167 : ∃ φ : (L 3).V ≃ₗ[ℝ] (Fin 15 → ℝ),
    (∀ a b, (L 3).B a b = L167.BH (φ a) (φ b)) ∧ φ (L 3).H = L167.massR
  vis : ℕ → ℝ → Submodule ℝ (ℝ → ℝ)
  vis_window : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g ∈ vis k x, IsWindow x g ∧ poleMoment g = 0
  vis_mono : ∀ {k j : ℕ}, k ≤ j → ∀ x, vis k x ≤ vis j x
  vis_exhaust : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ∃ k, g ∈ vis k x
  U : ∀ (k : ℕ) (x : ℝ), vis k x →ₗ[ℝ] (L k).V
  U_orth : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, (L k).B (U k x g) (L k).H = 0
  U_weil : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, weilForm x g = -((L k).B (U k x g) (U k x g))
  U_F : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ g : vis k x, (L k).F (U k x g) = U k x g
  U_T : ∀ (k : ℕ) (x : ℝ), 1 < x → ∀ p ∈ (L k).primes, ∀ g h : vis k x,
    (h : ℝ → ℝ) = heckeW p g → U k x h = (L k).T p (U k x g)
  U_compat : ∀ {k j : ℕ} (h : k ≤ j) (x : ℝ) (g : vis k x),
    e h (U k x g) = U j x (Submodule.inclusion (vis_mono h x) g)

end

end RH.WLevel
