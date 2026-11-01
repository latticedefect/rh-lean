-- VENDORED from intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean@95ba21d (namespace RH.Wiring and the Anthropic FLT closure; lines 46-82, 16391-20003, 20034-20172: its copy of Dickson.lean left out): the module laid out at Gate A as Plans.Oct31.GaloisDickson, minus the
-- declarations frozen in ['Def_FLTPrelim_GaloisRep', 'Def_RH_Wiring_GaloisRep', 'Def_RH_Wiring_TorsionBasis'], namespaces {'CFSG': 'RH.CFSG'} applied, node theorems renamed `_vendored`.
-- Laid-out lines 42-3622, 3628-3632 dropped and imported instead from ['Vendor.FLT.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed']: the module's paste of four Anthropic FLT files (Def_Compat_Mathlib430, Def_WeierstrassCurve_EDSEngine, P2M/Sol/S_WeierstrassCurve_card_torsion_of_isAlgClosed and the statement of Thm_WeierstrassCurve_card_torsion_of_isAlgClosed; its Def_FLTPrelim_GaloisRep paste is the frozen bundle) collides by name with Vendor/FLT (Tom 2026-11-01, relayed: "download and fix this"); FLT's own copies are imported, finrank_torsionBy_eq_two_FLT and the RH.Wiring section are kept verbatim
-- Generator: scripts/pipeline/vendor.py unit17. Do not edit; regenerate.
import Vendor.Oct31.Dickson
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.GroupWithZero.Action.Basic
import Mathlib.Algebra.Ring.AddAut
import Mathlib.Algebra.Ring.Action.Submonoid
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.EllipticDivisibilitySequence
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Point
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Logic.Embedding.Set
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Set.Card
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Definitions.Def_FLTPrelim_GaloisRep
import Definitions.Def_RH_CFSG_Dickson
import Definitions.Def_RH_Wiring
import Definitions.Def_RH_Wiring_GaloisRep
import Vendor.FLT.Theorems.Thm_WeierstrassCurve_card_torsion_of_isAlgClosed

/-! ## Anthropic FLT closure (PORT: pasted, see the header) -/

section AnthropicFLT


section FLTBridge

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point


/-- FLT `S_WeierstrassCurve_finrank_torsionBy_of_isAlgClosed.solution`, body verbatim. -/
theorem WeierstrassCurve.finrank_torsionBy_eq_two_FLT {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K]
    [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic] {p : ℕ} [Fact p.Prime]
    (hp : (p : K) ≠ 0) :
    Module.finrank (ZMod p) (Submodule.torsionBy ℤ (W⁄K).Point p) = 2 := by
  have hcard : Nat.card (Submodule.torsionBy ℤ (W⁄K).Point p) = p ^ 2 :=
    WeierstrassCurve.card_torsion_of_isAlgClosed W hp
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  haveI : Finite (Submodule.torsionBy ℤ (W⁄K).Point p) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  haveI : Module.Finite (ZMod p) (Submodule.torsionBy ℤ (W⁄K).Point p) := Module.Finite.of_finite
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Submodule.torsionBy ℤ (W⁄K).Point p)
  rw [hcard, Nat.card_zmod] at h
  exact (Nat.pow_right_injective hp1 h).symm

end FLTBridge

end AnthropicFLT

/-! ## Galois action on `E[ℓ]` as a representation `G_K →* GL₂(𝔽_ℓ)` (2026-10-31)
FLT supplies (a) `Submodule.torsionBy ℤ (W⁄K).Point ℓ` with its `𝔽_ℓ`-module structure and the `K ≃ₐ[F] K`-action
(`Def_FLTPrelim_GaloisRep`), and (b) `card E[n](K̄) = n²` for `K̄` algebraically closed and `n ≠ 0` in `K̄`
(`S_WeierstrassCurve_card_torsion_of_isAlgClosed`, via the elliptic-divisibility-sequence engine). From these:
`E[ℓ] ≅ 𝔽_ℓ²`, a basis, and `ρ : (K ≃ₐ[F] K) →* GL₂(𝔽_ℓ)`. -/

namespace RH.Wiring

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
open scoped WeierstrassCurve.Affine

section Rep

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]




variable (W : WeierstrassCurve F) (ℓ : ℕ)













/-- The matrix of `ρ σ` is the matrix of `x ↦ σ • x` in the basis `b`. -/
theorem torsionGaloisRep_val (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) (σ : K ≃ₐ[F] K) :
    ((torsionGaloisRep W ℓ b σ : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
      LinearMap.toMatrix b b (galoisLin W ℓ σ) := rfl

/-- Coordinates: `ρ σ` acts on coordinate vectors of `E[ℓ]` as `σ` acts on points. -/
theorem torsionGaloisRep_mulVec_vendored (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) (σ : K ≃ₐ[F] K)
    (x : EllTors W K ℓ) :
    ((torsionGaloisRep W ℓ b σ : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)).mulVec (b.repr x) =
      b.repr (σ • x) := by
  rw [torsionGaloisRep_val]
  exact LinearMap.toMatrix_mulVec_repr b b (galoisLin W ℓ σ) x

end Rep

section Rank2

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`E[ℓ] ≅ 𝔽_ℓ²`** over an algebraically closed `K` in which `ℓ ≠ 0` (FLT's `card E[ℓ] = ℓ²`, as a rank). -/
theorem finrank_torsion_eq_two_vendored (hℓ : (ℓ : K) ≠ 0) : Module.finrank (ZMod ℓ) (EllTors W K ℓ) = 2 :=
  WeierstrassCurve.finrank_torsionBy_eq_two_FLT W hℓ







end Rank2


section Over

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]




/-- The same for any `𝔽_ℓ`-basis `b` of `E[ℓ]` (no algebraic-closure or characteristic hypothesis needed:
the basis is the hypothesis). -/
theorem galoisImage_cases_of_basis_vendored (hℓ2 : ℓ ≠ 2) (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) :
    Group.IsSolvable (specialProjImage (torsionGaloisRep W ℓ b)) ∨ specialProjImage (torsionGaloisRep W ℓ b) = ⊤ ∨
      (Nonempty (specialProjImage (torsionGaloisRep W ℓ b) ≃* alternatingGroup (Fin 5)) ∧
        (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1)) :=
  specialProjImage_cases_vendored hℓ2 (torsionGaloisRep W ℓ b)




end Over

section OverQ







end OverQ

end RH.Wiring

/-
Axiom lines (checked 2026-10-31 with `timeout 1800 lake env lean` on this file, ~4 min, 0 errors; all
`[propext, Classical.choice, Quot.sound]`):
#print axioms WeierstrassCurve.card_torsion_of_isAlgClosed       -- [propext, Classical.choice, Quot.sound]
#print axioms WeierstrassCurve.finrank_torsionBy_eq_two_FLT      -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionGaloisRep                         -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionGaloisRep_val                     -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionGaloisRep_mulVec_vendored                  -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.finrank_torsion_eq_two_vendored                   -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionBasis                             -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisRep                                -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.specialProjImage_cases_vendored                   -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.specialProjImage_dickson                 -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_cases_vendored                        -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_cases_of_basis_vendored               -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_dickson                      -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisRepQ                               -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_cases_Q_vendored                      -- [propext, Classical.choice, Quot.sound]
-/
