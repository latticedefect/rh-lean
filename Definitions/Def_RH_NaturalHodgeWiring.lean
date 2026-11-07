-- GENERATED definitions from intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean@75b0533e (whole file; commit 75b0533e, the natural Hodge route wired: Hodge hypothesis on a Brandt level, window realisation tower to NaturalHodgeRealisation, fibre maps, the open input and its composition with rh_of_natural) :: RH.NaturalHodgeWiring.real_smul_vec, RH.NaturalHodgeWiring.ip_add_left', RH.NaturalHodgeWiring.ip_rsmul_left, RH.NaturalHodgeWiring.ip_rsmul_right, RH.NaturalHodgeWiring.pc, RH.NaturalHodgeWiring.pc_add, RH.NaturalHodgeWiring.pc_smul, RH.NaturalHodgeWiring.brandtForm, RH.NaturalHodgeWiring.unitPhoton, RH.NaturalHodgeWiring.opR, RH.NaturalHodgeWiring.pcLin, RH.NaturalHodgeWiring.photonProj, RH.NaturalHodgeWiring.heckeHat, RH.NaturalHodgeWiring.toC, RH.NaturalHodgeWiring.toC_add, RH.NaturalHodgeWiring.toC_smul, RH.NaturalHodgeWiring.penForm, RH.NaturalHodgeWiring.FibreMap.rec, RH.NaturalHodgeWiring.FibreMap.noConfusion, RH.NaturalHodgeWiring.FibreMap, RH.NaturalHodgeWiring.FibreMap.casesOn, RH.NaturalHodgeWiring.FibreMap.mk, RH.NaturalHodgeWiring.FibreMap.mk.noConfusion, RH.NaturalHodgeWiring.FibreMap.pr, RH.NaturalHodgeWiring.FibreMap.d, RH.NaturalHodgeWiring.FibreMap.ι, RH.NaturalHodgeWiring.WindowRealisationTower.noConfusion, RH.NaturalHodgeWiring.WindowRealisationTower.casesOn, RH.NaturalHodgeWiring.WindowRealisationTower.rec, RH.NaturalHodgeWiring.WindowRealisationTower, RH.NaturalHodgeWiring.WindowRealisationTower.mk.noConfusion, RH.NaturalHodgeWiring.WindowRealisationTower.mk, RH.NaturalHodgeWiring.WindowRealisationTower.p, RH.NaturalHodgeWiring.WindowRealisationTower.B, RH.NaturalHodgeWiring.WindowRealisationTower.v, RH.NaturalHodgeWiring.WindowRealisationTower.ι, RH.NaturalHodgeWiring.windowRealisation_tower_statement
-- (intake copy intake/raw/plans_2026-11-07/natural_hodge/NaturalHodgeWiring.lean; laid out at the pin as module Plans.Nov07.NaturalHodgeWiring = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit44 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_BrandtTower_Metric
import Definitions.Def_RH_BrandtTower_Pencil
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_NaturalHodge
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Group.Action.Pi
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.GroupWithZero.Defs
import Mathlib.Algebra.GroupWithZero.NeZero
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.NeZero
import Mathlib.Algebra.Notation.Pi.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Nat
import Mathlib.Algebra.Star.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.NNRat.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Rat.Init
import Mathlib.Data.Real.Basic
import Mathlib.Data.SetLike.Basic
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Basic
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
import Theorems.Thm_RH_BrandtTower_ip_add_right
import Theorems.Thm_RH_BrandtTower_ip_conj
import Theorems.Thm_RH_BrandtTower_ip_def
import Theorems.Thm_RH_BrandtTower_ip_smul_left
import Theorems.Thm_RH_BrandtTower_ip_smul_right
import Theorems.Thm_RH_BrandtTower_mass_pos
import Theorems.Thm_RH_BrandtTower_pen_add_left
import Theorems.Thm_RH_BrandtTower_pen_add_right
import Theorems.Thm_RH_BrandtTower_pen_smul_left
import Theorems.Thm_RH_BrandtTower_pen_smul_right

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- A real scalar acts on a complex vector as the corresponding complex scalar.
Proof path: the natural Hodge route; bookkeeping for the real bilinear form of a Brandt level on `ℂ^H`. -/
lemma real_smul_vec (c : ℝ) (u : Fin B.H → ℂ) : c • u = (c : ℂ) • u := by
  funext i; simp [Complex.real_smul]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The Eichler inner product is additive in its first argument.
Proof path: the natural Hodge route; makes the form of a Brandt level bilinear. -/
lemma ip_add_left' (u u' v : Fin B.H → ℂ) : B.ip (u + u') v = B.ip u v + B.ip u' v := by
  rw [← B.ip_conj v (u + u'), B.ip_add_right, map_add, B.ip_conj, B.ip_conj]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- A real scalar pulls out of the first argument of the Eichler inner product.
Proof path: the natural Hodge route; makes the form of a Brandt level real-bilinear. -/
lemma ip_rsmul_left (c : ℝ) (u v : Fin B.H → ℂ) : B.ip (c • u) v = (c : ℂ) * B.ip u v := by
  rw [real_smul_vec, B.ip_smul_left]; simp

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- A real scalar pulls out of the second argument of the Eichler inner product.
Proof path: the natural Hodge route; makes the form of a Brandt level real-bilinear. -/
lemma ip_rsmul_right (c : ℝ) (u v : Fin B.H → ℂ) : B.ip u (c • v) = (c : ℂ) * B.ip u v := by
  rw [real_smul_vec, B.ip_smul_right]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The photon coefficient `Re ⟪𝟙, u⟫` of a Brandt vector `u`.
Proof path: the natural Hodge route; the photon reflection in the form of a Brandt level. -/
noncomputable def pc (u : Fin B.H → ℂ) : ℝ := (B.ip (photon B.H) u).re

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The photon coefficient is additive.
Proof path: the natural Hodge route; makes the form of a Brandt level bilinear. -/
lemma pc_add (u v : Fin B.H → ℂ) : pc B (u + v) = pc B u + pc B v := by
  simp [pc, B.ip_add_right]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The photon coefficient is homogeneous for real scalars.
Proof path: the natural Hodge route; makes the form of a Brandt level bilinear. -/
lemma pc_smul (c : ℝ) (u : Fin B.H → ℂ) : pc B (c • u) = c * pc B u := by
  simp [pc, ip_rsmul_right]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The real bilinear form `B(u, v) = -Re ⟪u, v⟫ + 2 (Re ⟪𝟙, u⟫)(Re ⟪𝟙, v⟫) / mass` on `ℂ^H`: the negative Eichler form with the real photon direction reflected.
Proof path: the natural Hodge route; the form `B x` of the natural Hodge level built from a Brandt level. -/
noncomputable def brandtForm : LinearMap.BilinForm ℝ (Fin B.H → ℂ) :=
  LinearMap.mk₂ ℝ (fun u v => -(B.ip u v).re + 2 * pc B u * pc B v / B.mass)
    (fun u u' v => by
      simp only [ip_add_left', Complex.add_re, pc_add]; ring)
    (fun c u v => by
      simp only [ip_rsmul_left, pc_smul, Complex.re_ofReal_mul]; ring)
    (fun u v v' => by
      simp only [B.ip_add_right, Complex.add_re, pc_add]; ring)
    (fun c u v => by
      simp only [ip_rsmul_right, pc_smul, Complex.re_ofReal_mul]; ring)

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The all-ones photon scaled to unit `brandtForm`-length, `mass^{-1/2} • 𝟙`.
Proof path: the natural Hodge route; the photon `H x` of the natural Hodge level; the scaling makes it preserved by the scaling maps between levels. -/
noncomputable def unitPhoton : Fin B.H → ℂ := (B.mass ^ (-(1 / 2 : ℝ))) • photon B.H

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- A complex matrix acting on `ℂ^H`, as a real-linear map.
Proof path: the natural Hodge route; the Fricke and Hecke operators of the natural Hodge level. -/
noncomputable def opR (M : Matrix (Fin B.H) (Fin B.H) ℂ) : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B.H → ℂ) :=
  (Matrix.mulVecLin M).restrictScalars ℝ

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The real-linear functional `u ↦ Re ⟪𝟙, u⟫ / mass`.
Proof path: the natural Hodge route; defines the photon projection used for the Hecke operator at the level prime. -/
noncomputable def pcLin : (Fin B.H → ℂ) →ₗ[ℝ] ℝ where
  toFun u := pc B u / B.mass
  map_add' u v := by simp [pc_add, add_div]
  map_smul' c u := by simp [pc_smul, mul_div_assoc]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The photon projection `u ↦ (Re ⟪𝟙, u⟫ / mass) 𝟙`.
Proof path: the natural Hodge route; corrects the photon eigenvalue of the Hecke operator at the level prime, so the Brandt data meet the natural Hodge Hecke law. -/
noncomputable def photonProj : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B.H → ℂ) := (pcLin B).smulRight (photon B.H)

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The Hecke operator of the natural Hodge level at the prime `ℓ`: the Brandt matrix `T ℓ`, and at the level prime `p` the Atkin–Lehner involution `T p` plus `p` times the photon projection, so that every prime has photon eigenvalue `ℓ + 1`.
Proof path: the natural Hodge route; the `T` field of the natural Hodge level. -/
noncomputable def heckeHat (ℓ : ℕ) : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B.H → ℂ) :=
  opR B (B.T ℓ) + (if ℓ = p then (p : ℝ) • photonProj B else 0)

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- A real vector of the Brandt module as a complex vector.
Proof path: the natural Hodge route; lets the pencil results act on real vectors of a Brandt level. -/
def toC (u : Fin B.H → ℝ) : Fin B.H → ℂ := fun i => (u i : ℂ)

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- `toC` is additive.
Proof path: the natural Hodge route; makes the pencil form of a Brandt level bilinear. -/
lemma toC_add (u v : Fin B.H → ℝ) : toC B (u + v) = toC B u + toC B v := by
  funext i; simp [toC]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- `toC` is homogeneous for real scalars.
Proof path: the natural Hodge route; makes the pencil form of a Brandt level bilinear. -/
lemma toC_smul (c : ℝ) (u : Fin B.H → ℝ) : toC B (c • u) = (c : ℂ) • toC B u := by
  funext i; simp [toC]

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ} (B : BrandtTower p)

/-- The real bilinear form `-Re pen ℓ` on the real vectors of the Brandt module.
Proof path: the natural Hodge route; the pencil form of a Brandt level, whose Hodge hypothesis holds on real vectors. -/
noncomputable def penForm (ℓ : ℕ) : LinearMap.BilinForm ℝ (Fin B.H → ℝ) :=
  LinearMap.mk₂ ℝ (fun u v => -(B.pen ℓ (toC B u) (toC B v)).re)
    (fun u u' v => by simp only [toC_add, B.pen_add_left, Complex.add_re]; ring)
    (fun c u v => by
      simp only [toC_smul, B.pen_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]; ring)
    (fun u v v' => by simp only [toC_add, B.pen_add_right, Complex.add_re]; ring)
    (fun c u v => by
      simp only [toC_smul, B.pen_smul_right, Complex.re_ofReal_mul]; ring)

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
variable {p : ℕ}

/-- A map `pr` from the finer Brandt level to the coarser one of the same prime level, of constant index `d > 0`, with the fibre-mass formula `Σ_{pr j = i} 1/w'_j = d / w_i` and the Hecke law `Σ_{pr j' = i} T'_ℓ[j, j'] = T_ℓ[pr j, i]` at every prime `ℓ`.
Proof path: the natural Hodge route; the matrix form of the two laws of the forgetful map of class sets, from which the scaling maps between levels are built. -/
structure FibreMap (B' B : BrandtTower p) where
  pr : Fin B'.H → Fin B.H
  d : ℝ
  d_pos : 0 < d
  fibre_mass : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => pr j = i), (B'.weight j)⁻¹ = d * (B.weight i)⁻¹
  hecke_sum : ∀ ℓ : ℕ, ℓ.Prime → ∀ (j : Fin B'.H) (i : Fin B.H),
    ∑ j' ∈ Finset.univ.filter (fun j' => pr j' = i), B'.T ℓ j j' = B.T ℓ (pr j) i

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring.FibreMap

section
open RH.BrandtTower Matrix
variable {p : ℕ}
variable {B' B : BrandtTower p} (F : FibreMap B' B)

/-- Pullback along `pr`, scaled by `d^{-1/2}`.
Proof path: the natural Hodge route; the scaling map between two Brandt levels. -/
noncomputable def ι : (Fin B.H → ℂ) →ₗ[ℝ] (Fin B'.H → ℂ) :=
  (F.d ^ (-(1 / 2 : ℝ))) • LinearMap.funLeft ℝ ℂ F.pr

end

end RH.NaturalHodgeWiring.FibreMap

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
open RH.Thesis RH.NaturalHodge

/-- A prime `p`, a Brandt tower `B x` at level `p` for every scale `x`, a linear window map `v x` into the Brandt module whose Gram form `Re ⟪v g, v g⟫` equals the truncated Weil form on every photon-free window `g` at level `x` with `v g` orthogonal to the photon, fixed by the Atkin–Lehner involution, intertwining the symmetrised prime translation `heckeW ℓ` with the Brandt matrix `T ℓ` at every prime `ℓ`; and scaling maps `ι x y` between the Brandt modules that are functorial, isometric for `brandtForm`, preserve the unit photon, carry `v x` to `v y` and commute with every `T ℓ`.
Proof path: the natural Hodge route; the structure of its single open input, which gives a natural Hodge realisation. -/
structure WindowRealisationTower where
  p : ℕ
  B : ℝ → BrandtTower p
  H_pos : ∀ x : ℝ, 1 < x → 0 < (B x).H
  v : ∀ x : ℝ, (ℝ → ℝ) →ₗ[ℝ] (Fin (B x).H → ℂ)
  v_cusp : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (B x).ip (BrandtTower.photon (B x).H) (v x g) = 0
  weil_eq : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    weilForm x g = ((B x).ip (v x g) (v x g)).re
  fricke_fixed : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (B x).T p *ᵥ v x g = v x g
  hecke : ∀ x : ℝ, 1 < x → ∀ ℓ : ℕ, ℓ.Prime → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    IsWindow x (heckeW ℓ g) → v x (heckeW ℓ g) = (B x).T ℓ *ᵥ v x g
  ι : ∀ x y : ℝ, (Fin (B x).H → ℂ) →ₗ[ℝ] (Fin (B y).H → ℂ)
  ι_id : ∀ (x : ℝ) (u : Fin (B x).H → ℂ), ι x x u = u
  ι_comp : ∀ x y z : ℝ, 1 < x → x ≤ y → y ≤ z → ∀ u, ι y z (ι x y u) = ι x z u
  ι_B : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ a b, brandtForm (B y) (ι x y a) (ι x y b) = brandtForm (B x) a b
  ι_H : ∀ x y : ℝ, 1 < x → x ≤ y → ι x y (unitPhoton (B x)) = unitPhoton (B y)
  ι_U : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    ι x y (v x g) = v y g
  ι_T : ∀ x y : ℝ, 1 < x → x ≤ y → ∀ ℓ : ℕ, ℓ.Prime → ∀ u, ι x y ((B x).T ℓ *ᵥ u) = (B y).T ℓ *ᵥ ι x y u

end

end RH.NaturalHodgeWiring

namespace RH.NaturalHodgeWiring

section
open RH.BrandtTower Matrix
open RH.Thesis RH.NaturalHodge

/-- A window realisation on a tower of Brandt levels exists.
Proof path: the natural Hodge route; the single open input, from which the route concludes `RiemannHypothesis`. -/
def windowRealisation_tower_statement : Prop := Nonempty WindowRealisationTower

end

end RH.NaturalHodgeWiring
