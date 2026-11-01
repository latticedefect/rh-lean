/-
GaloisDickson.lean -- Galois representations on E[l] (Anthropic FLT) wired into Dickson's classification (CFSG port)

Intake file, not built. Self-contained (intake files cannot import each other). Single pinned toolchain Lean v4.33.1 /
Mathlib 0df444a. Check: `timeout 1800 lake env lean intake/raw/plans_2026-10-31/cfsg/GaloisDickson.lean`.
-/
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Projectivization.Independence
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Exponent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.IsPerfect
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple -- PORT: `IsSimpleGroup (alternatingGroup (Fin 5))` is in its own file at our pin
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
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

/-! # Galois images on `E[ℓ]` land in Dickson's list   (intake — not built)

Assembled 2026-10-31 by copy-paste-and-fix, in this order:
1. **CFSG Dickson closure** — the whole of `Dickson.lean` (19 upstream files, AxiomMath/CFSG @ 69cb972f, Apache-2.0, plus
   Qiuzhen-CFSG parts), pasted verbatim from `intake/raw/plans_2026-10-31/cfsg/Dickson.lean` lines 40–16325 (its own
   provenance note follows). Option chosen: **the Dickson closure is pasted, so the final theorems are unconditional.**
2. **Anthropic FLT closure** — https://github.com/anthropics/fermats-last-theorem @ 6e837e753555 (Apache-2.0), four files,
   Lean v4.33.1 (its Mathlib db584cd; ours 0df444a), all compile at our pin with *no change to any proof*:
   `Definitions/Def_Compat_Mathlib430.lean` (340 lines; Mathlib-4.30 names, primed), `Definitions/Def_WeierstrassCurve_EDSEngine.lean`
   (1869; elliptic-divisibility-sequence engine), `Definitions/Def_FLTPrelim_GaloisRep.lean` (62; `DistribMulAction (K ≃ₐ[S] K)`
   on `Submodule.torsionBy ℤ (W⁄K).Point n`, `𝔽_n`-module structure), `P2M/Sol/S_WeierstrassCurve_card_torsion_of_isAlgClosed.lean`
   (1335; `Nat.card E[n](K̄) = n²`), and the body of `S_WeierstrassCurve_finrank_torsionBy_of_isAlgClosed` (`finrank_𝔽ₚ E[p] = 2`).
   Deviations (`-- PORT:`): import lines merged; the `Theorems/` `p2m_exact_reverting` wrapper replaced by a direct term;
   the pasted S-file's open `namespace` closed by an explicit `end`; the four files wrapped in one `section`.
3. **`RH.Wiring`** from `Dickson.lean`: `specialProjImage`, `specialProjImage_cases`, `specialProjImage_dickson`.
4. **New (this file):** `EllTors`, `galoisLin`, `galoisEnd`, `torsionGaloisRep` (the representation in a chosen basis),
   `torsionGaloisRep_val`, `torsionGaloisRep_mulVec`, `finrank_torsion_eq_two`, `torsionBasis`, `galoisRep`,
   `galoisImage_cases`, `galoisImage_cases_of_basis`, `galoisImage_dickson`, `galoisRepQ`, `galoisImage_cases_Q`.

No hypotheses beyond: `W` an elliptic Weierstrass curve over a field `F`, `K ⊇ F` algebraically closed (ℚ̄ for `F = ℚ`),
`ℓ` prime, `ℓ ≠ 0` in `K`, `ℓ ≠ 2` for the classification. -/

/-!
# Dickson's classification of the subgroups of PSL(2,q)   (CFSG port, intake — not built)

Ported by copy-and-paste-then-fix from AxiomMath/CFSG @ 69cb972f587a3ecc035e092253167ff2e303c962 (Apache-2.0).
Some of the code is from Qiuzhen-CFSG (Tianjiao Nie and contributors, Apache-2.0; upstream commit 96b2a02085dc678f3e0a97b334c31ada599c55fd),
copied by AxiomMath/CFSG under `CFSG/ThirdParty/QiuzhenCFSG/`. Modified here.

Target: `CFSG.Glauberman.Dickson.huppert_II_8_27_dickson_psl2_subgroup_classification` (Huppert II.8.27), with corollaries
`CFSG.Quasithin.Dickson.perfect_subgroup_psl2_prime`, `dickson_prime_cases`, `overgroup_alternating_five_psl2_prime`.
NOT ported: `perfect_subgroup_sl2_prime` (`Quasithin/Background/DicksonPerfectSL2.lean`): it needs `exists_lift`
(`LieType/CentralExt/SL2Lift.lean`), whose closure includes `CharacterTheory/Semidihedral/OddFieldSL2.lean`
(95 CFSG-internal files, about 21,600 lines: Sylow 2-subgroups of SL(2,q) are generalized quaternion).

Assembly: the file is the topologically sorted concatenation of the following CFSG source files, each as a block
`/-! ## from <path> -/ section ... end`, with `module` / `public import` / `import CFSG.*` / `public section` / `@[expose]` /
`public` dropped and the Mathlib imports collected above. Line counts are of the upstream files:
* `ThirdParty/QiuzhenCFSG/BenderSuzuki/External/Huppert/II/theorem_6_11.lean` (338), `theorem_6_14.lean` (212),
  `BenderSuzuki/PFAppendixIII/Basic.lean` (239), `BenderSuzuki/MatrixGroups/PSL2.lean` (35),
  `FeitThompson/ElementaryAbelian.lean` (225),
  `Glauberman/DicksonSplitTorusMatrices` (254), `DicksonUnipotent` (105), `DicksonBorelMatrices` (61),
  `DicksonCoprimeOrders` (82), `DicksonSylow` (292), `DicksonSplitTorus` (590), `DicksonNonsplitTorus` (1494),
  `DicksonPSL2Partition` (1188), `DicksonTorusNormalizer` (986), `DicksonSylowNormalizer` (1332), `DicksonCounting` (654),
  `DicksonSmallAlternating` (290), `DicksonCase823` (422), `DicksonClassification` (7134)   [19 files, 15,933 lines]
* corollaries: `Quasithin/Background/DicksonPerfectBasic.lean` (70), `DicksonPerfectPSL2.lean` (93), and
  `ThirdParty/QiuzhenCFSG/GorensteinWalter/PSL2Cardinality.lean` (199) with a two-name shim (`PSL2`, `IsOddPrimePower`,
  bodies copied from `GorensteinWalter/Classification.lean`, which is not pulled: it drags in 59 files).
Every deviation from upstream is marked `-- PORT:`; statements are verbatim. (One more: the import
`Mathlib.Basic.Logic.Basic` does not exist at our pin and was dropped; it was unused.)

Axiom lines (checked with `lake env lean`; all `[propext, Classical.choice, Quot.sound]`):
-- #print axioms CFSG.Glauberman.Dickson.huppert_II_8_27_dickson_psl2_subgroup_classification
-- #print axioms CFSG.Glauberman.Dickson.huppert_II_8_27_dickson_psl2_subgroup_classification_with_subfield
-- #print axioms CFSG.Quasithin.Dickson.dickson_prime_cases
-- #print axioms CFSG.Quasithin.Dickson.perfect_subgroup_psl2_prime
-- #print axioms CFSG.Quasithin.Dickson.overgroup_alternating_five_psl2_prime
Raised heartbeats (`set_option maxHeartbeats` 1.0M-4.0M, seven places) and `set_option backward.isDefEq.respectTransparency false`
(nine places) are upstream's, kept verbatim; this is intake, so the Solution-only ban does not apply yet.
-/

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/BenderSuzuki/External/Huppert/II/theorem_6_11.lean (338 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Huppert II.6.11

The projective special linear group acts doubly transitively on projective
space.  The finite-field degree formula is recorded separately.
-/

namespace CFSG.BenderSuzuki
namespace External

open scoped LinearAlgebra.Projectivization

universe u

private instance huppert611SLDistribMulAction
    {K : Type u} [Field K] (n : ℕ) :
    DistribMulAction (Matrix.SpecialLinearGroup (Fin n) K) (Fin n → K) :=
  DistribMulAction.compHom (Fin n → K)
    (Matrix.SpecialLinearGroup.toLin' :
      Matrix.SpecialLinearGroup (Fin n) K →* (Fin n → K) ≃ₗ[K] (Fin n → K))

private instance huppert611SLSMulCommClass
    {K : Type u} [Field K] (n : ℕ) :
    SMulCommClass (Matrix.SpecialLinearGroup (Fin n) K) K (Fin n → K) where
  smul_comm A c v := (Matrix.SpecialLinearGroup.toLin' A).map_smul c v

private theorem huppert611_center_mem_projective_perm_ker
    {K : Type u} [Field K] (n : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hA : A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K)) :
    A ∈ (MulAction.toPermHom (Matrix.SpecialLinearGroup (Fin n) K)
      (ℙ K (Fin n → K))).ker := by
  rw [MonoidHom.mem_ker]
  ext x
  induction x using Projectivization.ind with
  | h v hv =>
      obtain ⟨r, _hrpow, hscalar⟩ :=
        Matrix.SpecialLinearGroup.mem_center_iff.mp hA
      rw [Equiv.Perm.coe_one, id_eq]
      change A • Projectivization.mk K v hv = Projectivization.mk K v hv
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
      refine ⟨r, ?_⟩
      change r • v = (Matrix.SpecialLinearGroup.toLin' A) v
      rw [Matrix.SpecialLinearGroup.toLin'_apply]
      funext i
      rw [← hscalar]
      simp [Matrix.toLin'_apply]

private theorem huppert611_mem_center_of_projective_trivial
    {K : Type u} [Field K] (n : ℕ)
    (A : Matrix.SpecialLinearGroup (Fin n) K)
    (hfix : ∀ x : ℙ K (Fin n → K), A • x = x) :
    A ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin n) K) := by
  have hcolinear :
      ∀ v : Fin n → K,
        ¬ LinearIndependent K ![v, (Matrix.SpecialLinearGroup.toLin' A) v] := by
    intro v
    by_cases hv : v = 0
    · subst v
      intro hli
      exact (hli.ne_zero 0) rfl
    · rw [LinearIndependent.pair_iff' hv]
      simp only [not_forall, not_not]
      have hp := hfix (Projectivization.mk K v hv)
      rw [Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at hp
      exact hp
  obtain ⟨c, hc⟩ :=
    LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
      (f := (Matrix.SpecialLinearGroup.toLin' A).toLinearMap) hcolinear
  apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
  refine ⟨c, ?_, ?_⟩
  · have hdet :
        LinearMap.det (Matrix.SpecialLinearGroup.toLin' A).toLinearMap = 1 := by
      rw [Matrix.SpecialLinearGroup.toLin'_to_linearMap, LinearMap.det_toLin']
      exact A.property
    rw [hc] at hdet
    simpa using hdet
  · have hm := congrArg LinearMap.toMatrix' hc
    have hm' : (A : Matrix (Fin n) (Fin n) K) =
        c • (1 : Matrix (Fin n) (Fin n) K) := by
      simpa [Matrix.SpecialLinearGroup.toLin'_to_linearMap,
        LinearMap.toMatrix_id] using hm
    calc
      Matrix.scalar (Fin n) c = c • (1 : Matrix (Fin n) (Fin n) K) := by
        simpa using (Matrix.smul_one_eq_diagonal (m := Fin n) c).symm
      _ = (A : Matrix (Fin n) (Fin n) K) := hm'.symm

@[simp] private theorem huppert611_trans_apply
    {α β γ : Type*} (e : α ≃ β) (f : β ≃ γ) (x : α) :
    (Trans.trans e f) x = f (e x) := rfl

@[simp] private theorem huppert611_sumCongr_inl
    {α β γ δ : Type*} (e : α ≃ β) (f : γ ≃ δ) (x : α) :
    Equiv.sumCongr e f (Sum.inl x) = Sum.inl (e x) := rfl

private def huppert611_pairIndex {n : ℕ} (hn : 2 ≤ n) (i : Fin 2) : Fin n :=
  finCongr (Nat.add_sub_of_le hn) (finSumFinEquiv (Sum.inl i))

@[simp] private theorem huppert611_reindexEquiv_pairIndex
    {n : ℕ} (hn : 2 ≤ n) {E : Type*} (eTail : Fin (n - 2) ≃ E) (i : Fin 2) :
    ((finCongr (Nat.add_sub_of_le hn).symm).trans <|
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) eTail))
        (huppert611_pairIndex hn i) = Sum.inl i := by
  simp only [huppert611_pairIndex, Equiv.trans_apply]
  have hcast :
      finCongr (Nat.add_sub_of_le hn).symm
          (finCongr (Nat.add_sub_of_le hn) (finSumFinEquiv (Sum.inl i))) =
        finSumFinEquiv (Sum.inl i) := by
    apply Fin.ext
    rfl
  rw [hcast, finSumFinEquiv.symm_apply_apply]
  rfl

@[simp] private theorem huppert611_sumExtend_apply_inl
    {K : Type u} [Field K] {V : Type*} [AddCommGroup V] [Module K V]
    {v : Fin 2 → V} (hv : LinearIndependent K v) (i : Fin 2) :
    Module.Basis.sumExtend hv (Sum.inl i) = v i := by
  classical
  unfold Module.Basis.sumExtend
  dsimp only
  rw [Module.Basis.reindex_apply]
  let s := Set.range v
  let e : Fin 2 ≃ s := Equiv.ofInjective v hv.injective
  let b := hv.linearIndepOn_id.extend (Set.subset_univ s)
  change (Module.Basis.extend hv.linearIndepOn_id)
    ((Trans.trans (Equiv.sumCongr e (Equiv.refl {x : V // x ∈ b \ s}))
      (Equiv.Set.sumDiffSubset (hv.linearIndepOn_id.subset_extend _)))
        (Sum.inl i)) = v i
  have happ :
      (Trans.trans (Equiv.sumCongr e (Equiv.refl {x : V // x ∈ b \ s}))
        (Equiv.Set.sumDiffSubset (hv.linearIndepOn_id.subset_extend _)))
          (Sum.inl i) =
        Equiv.Set.sumDiffSubset (hv.linearIndepOn_id.subset_extend _)
          (Sum.inl (e i)) := rfl
  rw [happ, Equiv.Set.sumDiffSubset_apply_inl,
    Module.Basis.extend_apply_self]
  rfl

private noncomputable def huppert611_projectivePairBasis
    {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (a b : ℙ K (Fin n → K)) (hab : a ≠ b) :
    Module.Basis (Fin n) K (Fin n → K) := by
  let v : Fin 2 → (Fin n → K) := Projectivization.rep ∘ ![a, b]
  have hv : LinearIndependent K v := by
    have hp : Projectivization.Independent ![a, b] :=
      (Projectivization.independent_pair_iff_ne a b).2 hab
    exact Projectivization.independent_iff.mp hp
  let bs := Module.Basis.sumExtend hv
  let E := Module.Basis.sumExtendIndex hv
  letI : Fintype (Fin 2 ⊕ E) :=
    bs.fintypeIndexOfRankLtAleph0 (by simp)
  letI : Finite E := Finite.of_injective
    (fun x : E => (Sum.inr x : Fin 2 ⊕ E))
    (fun _ _ h => Sum.inr.inj h)
  letI : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = n - 2 := by
    have hdim := Module.finrank_eq_card_basis bs
    have hdim' : n = Nat.card (Fin 2 ⊕ E) := by
      simpa [E, bs, Nat.card_eq_fintype_card] using hdim
    rw [Nat.card_sum, Nat.card_fin] at hdim'
    rw [Nat.card_eq_fintype_card] at hdim'
    omega
  let eTail : Fin (n - 2) ≃ E := Fintype.equivOfCardEq (by simpa using hcardE.symm)
  have hsum : 2 + (n - 2) = n := Nat.add_sub_of_le hn
  let e : Fin n ≃ Fin 2 ⊕ E :=
    (finCongr hsum.symm).trans <|
      (finSumFinEquiv).symm.trans (Equiv.sumCongr (Equiv.refl _) eTail)
  exact bs.reindex e.symm

private theorem huppert611_projectivePairBasis_pairIndex
    {K : Type u} [Field K] {n : ℕ} (hn : 2 ≤ n)
    (a b : ℙ K (Fin n → K)) (hab : a ≠ b) (i : Fin 2) :
    huppert611_projectivePairBasis hn a b hab (huppert611_pairIndex hn i) =
      ![a.rep, b.rep] i := by
  classical
  simp only [huppert611_projectivePairBasis, Module.Basis.reindex_apply,
    Equiv.symm_symm]
  rw [huppert611_reindexEquiv_pairIndex]
  rw [huppert611_sumExtend_apply_inl]
  fin_cases i <;> rfl

/-- Huppert II.6.11: the natural faithful action of `PSL(n,K)` on projective
space is doubly transitive. -/
theorem huppert_II_6_11_projective_action
    {K : Type u} [Field K] (n : ℕ) (hn : 2 ≤ n) :
    let SL := Matrix.SpecialLinearGroup (Fin n) K
    let PSL := Matrix.ProjectiveSpecialLinearGroup (Fin n) K
    let P := ℙ K (Fin n → K)
    ∃ rho : PSL →* Equiv.Perm P,
      Function.Injective rho ∧
      (∀ (A : SL) (z : P),
        rho (QuotientGroup.mk' (Subgroup.center SL) A) z =
          (Matrix.GeneralLinearGroup.toLin
            (A : GL (Fin n) K)).toLinearEquiv • z) ∧
      (∀ a b c d : P, a ≠ b → c ≠ d →
        ∃ g : PSL, rho g a = c ∧ rho g b = d) := by
  classical
  dsimp only
  let SL := Matrix.SpecialLinearGroup (Fin n) K
  let PSL := Matrix.ProjectiveSpecialLinearGroup (Fin n) K
  let P := ℙ K (Fin n → K)
  let permHom : SL →* Equiv.Perm P := MulAction.toPermHom SL P
  let hcenter_le_ker : Subgroup.center SL ≤ permHom.ker := by
    intro A hA
    exact huppert611_center_mem_projective_perm_ker n A hA
  let rho : PSL →* Equiv.Perm P :=
    QuotientGroup.lift (Subgroup.center SL) permHom hcenter_le_ker
  have hrho : Function.Injective rho := by
    rw [← MonoidHom.ker_eq_bot_iff]
    ext x
    constructor
    · intro hx
      rcases QuotientGroup.mk'_surjective (Subgroup.center SL) x with ⟨A, rfl⟩
      rw [MonoidHom.mem_ker] at hx
      have hperm : permHom A = 1 := by
        change (rho.comp (QuotientGroup.mk' (Subgroup.center SL))) A = 1 at hx
        rw [show rho.comp (QuotientGroup.mk' (Subgroup.center SL)) = permHom by
          exact QuotientGroup.lift_comp_mk' (Subgroup.center SL) permHom hcenter_le_ker] at hx
        exact hx
      have hfix : ∀ z : P, A • z = z := by
        intro z
        have hz := congrArg (fun f : Equiv.Perm P => f z) hperm
        simpa [permHom] using hz
      have hcenter := huppert611_mem_center_of_projective_trivial n A hfix
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff A).mpr hcenter
    · intro hx
      rw [Subgroup.mem_bot] at hx
      simp [hx]
  have hrho_apply :
      ∀ (A : SL) (z : P),
        rho (QuotientGroup.mk' (Subgroup.center SL) A) z =
          (Matrix.GeneralLinearGroup.toLin
            (A : GL (Fin n) K)).toLinearEquiv • z := by
    intro A z
    change A • z = _
    rfl
  refine ⟨rho, hrho, hrho_apply, ?_⟩
  intro a b c d hab hcd
  let ba := huppert611_projectivePairBasis hn a b hab
  let bc := huppert611_projectivePairBasis hn c d hcd
  let std := Pi.basisFun K (Fin n)
  let A : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    ba.equiv std (Equiv.refl _)
  let B : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    std.equiv bc (Equiv.refl _)
  let correction : Kˣ := (LinearEquiv.det B * LinearEquiv.det A)⁻¹
  let w : Fin n → Kˣ := fun j =>
    if j = huppert611_pairIndex hn 0 then correction else 1
  let D : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    std.equiv (std.unitsSMul w) (Equiv.refl _)
  let gLin : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    A.trans (D.trans B)
  have hdetD : LinearEquiv.det D = correction := by
    apply Units.ext
    rw [LinearEquiv.coe_det]
    change LinearMap.det (D : (Fin n → K) →ₗ[K] (Fin n → K)) =
      (correction : K)
    rw [Module.Basis.det_basis, Module.Basis.det_unitsSMul_self]
    rw [Finset.prod_eq_single (huppert611_pairIndex hn 0)]
    · simp [w]
    · intro j _ hj
      simp [w, hj]
    · simp
  have hdetg : LinearEquiv.det gLin = 1 := by
    simp only [gLin, LinearEquiv.det_trans, hdetD]
    simp [correction, mul_comm]
  have hg (i : Fin 2) :
      gLin (![a.rep, b.rep] i) =
        (w (huppert611_pairIndex hn i) : K) • ![c.rep, d.rep] i := by
    rw [← huppert611_projectivePairBasis_pairIndex hn a b hab i]
    change B (D (A (ba (huppert611_pairIndex hn i)))) = _
    rw [show A (ba (huppert611_pairIndex hn i)) =
        std (huppert611_pairIndex hn i) by
      exact Module.Basis.equiv_apply (b := ba) _ std (Equiv.refl _)]
    rw [show D (std (huppert611_pairIndex hn i)) =
        (std.unitsSMul w) (huppert611_pairIndex hn i) by
      exact Module.Basis.equiv_apply (b := std) _ (std.unitsSMul w) (Equiv.refl _)]
    rw [Module.Basis.unitsSMul_apply]
    change B ((w (huppert611_pairIndex hn i) : K) •
      std (huppert611_pairIndex hn i)) = _
    rw [B.map_smul]
    rw [show B (std (huppert611_pairIndex hn i)) =
        bc (huppert611_pairIndex hn i) by
      exact Module.Basis.equiv_apply (b := std) _ bc (Equiv.refl _)]
    rw [huppert611_projectivePairBasis_pairIndex hn c d hcd i]
  let M : Matrix (Fin n) (Fin n) K :=
    LinearMap.toMatrix' (gLin : (Fin n → K) →ₗ[K] (Fin n → K))
  have hMdet : M.det = 1 := by
    have h := congrArg Units.val hdetg
    simpa [M, LinearEquiv.coe_det] using h
  let S : SL := ⟨M, hMdet⟩
  have hSlin : Matrix.SpecialLinearGroup.toLin' S = gLin := by
    apply (LinearEquiv.toLinearMap_injective.eq_iff).mp
    change Matrix.toLin' (LinearMap.toMatrix'
      (gLin : (Fin n → K) →ₗ[K] (Fin n → K))) =
      (gLin : (Fin n → K) →ₗ[K] (Fin n → K))
    exact Matrix.toLin'_toMatrix' _
  let q : PSL := QuotientGroup.mk' (Subgroup.center SL) S
  refine ⟨q, ?_, ?_⟩
  · change S • a = c
    rw [← Projectivization.mk_rep a, ← Projectivization.mk_rep c,
      Projectivization.smul_mk]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    refine ⟨(w (huppert611_pairIndex hn 0) : K), ?_⟩
    change (w (huppert611_pairIndex hn 0) : K) • c.rep =
      (Matrix.SpecialLinearGroup.toLin' S) a.rep
    rw [hSlin]
    simpa using (hg 0).symm
  · change S • b = d
    rw [← Projectivization.mk_rep b, ← Projectivization.mk_rep d,
      Projectivization.smul_mk]
    apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).2
    refine ⟨(w (huppert611_pairIndex hn 1) : K), ?_⟩
    change (w (huppert611_pairIndex hn 1) : K) • d.rep =
      (Matrix.SpecialLinearGroup.toLin' S) b.rep
    rw [hSlin]
    simpa using (hg 1).symm


end External
end CFSG.BenderSuzuki

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/BenderSuzuki/External/Huppert/II/theorem_6_14.lean (212 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Huppert II.6.14

This file records the two small-field identifications used in
Huppert--Blackburn XI.1.3.
-/

namespace CFSG.BenderSuzuki
namespace External

open scoped LinearAlgebra.Projectivization

universe u

theorem huppert614_card_specialLinearGroup
    {K : Type u} [Field K] [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have hdet_range_top :
      (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := K)).range = ⊤ := by
    ext u
    constructor
    · intro _
      simp
    · intro _
      let diagonalGL : GL (Fin 2) K :=
        Matrix.GeneralLinearGroup.mkOfDetNeZero
          (Matrix.diagonal ![(u : K), 1]) (by
            simp [Matrix.det_diagonal, Fin.prod_univ_two])
      refine ⟨diagonalGL, ?_⟩
      ext
      simp [diagonalGL, Matrix.det_diagonal, Fin.prod_univ_two]
  have hGL :
      Nat.card (GL (Fin 2) K) =
        (Nat.card K ^ 2 - 1) * (Nat.card K ^ 2 - Nat.card K) := by
    simpa [Fin.prod_univ_two] using
      (Matrix.card_GL_field (𝔽 := K) 2)
  let detHom := Matrix.GeneralLinearGroup.det (n := Fin 2) (R := K)
  have hRange : Nat.card detHom.range = Nat.card K - 1 := by
    rw [hdet_range_top]
    simpa using (Fintype.card_units (α := K))
  have hmul :
      Nat.card detHom.range * Nat.card detHom.ker =
        Nat.card (GL (Fin 2) K) := by
    rw [← Subgroup.index_ker detHom]
    exact detHom.ker.index_mul_card
  have hker :
      Nat.card detHom.ker = Nat.card K * (Nat.card K ^ 2 - 1) := by
    have hdiff :
        Nat.card K ^ 2 - Nat.card K = Nat.card K * (Nat.card K - 1) := by
      rw [pow_two]
      calc
        Nat.card K * Nat.card K - Nat.card K =
            Nat.card K * Nat.card K - Nat.card K * 1 := by simp
        _ = Nat.card K * (Nat.card K - 1) :=
          (Nat.mul_sub_left_distrib _ _ _).symm
    have hcancel :
        (Nat.card K - 1) * Nat.card detHom.ker =
          (Nat.card K - 1) * (Nat.card K * (Nat.card K ^ 2 - 1)) := by
      calc
        (Nat.card K - 1) * Nat.card detHom.ker =
            Nat.card (GL (Fin 2) K) := by
          rw [hRange] at hmul
          exact hmul
        _ = (Nat.card K ^ 2 - 1) *
            (Nat.card K ^ 2 - Nat.card K) := hGL
        _ = (Nat.card K - 1) *
            (Nat.card K * (Nat.card K ^ 2 - 1)) := by
          rw [hdiff]
          ring
    exact Nat.eq_of_mul_eq_mul_left
      (Nat.sub_pos_iff_lt.mpr (Finite.one_lt_card (α := K))) hcancel
  calc
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) =
        Nat.card detHom.ker := by
      let slEquivDetKer :
          Matrix.SpecialLinearGroup (Fin 2) K ≃ detHom.ker := by
        refine Equiv.ofBijective
          (fun A => ⟨Matrix.SpecialLinearGroup.toGL A, by
            exact Matrix.SpecialLinearGroup.coeToGL_det A⟩) ?_
        constructor
        · intro A B h
          apply Matrix.SpecialLinearGroup.toGL_injective
          exact congrArg Subtype.val h
        · intro A
          refine ⟨⟨(A : GL (Fin 2) K), ?_⟩, ?_⟩
          · have hmem := A.property
            change Matrix.GeneralLinearGroup.det (A : GL (Fin 2) K) = 1 at hmem
            exact Units.ext_iff.mp hmem
          · apply Subtype.ext
            apply Matrix.GeneralLinearGroup.ext
            intro i j
            rfl
      exact Nat.card_congr slEquivDetKer
    _ = Nat.card K * (Nat.card K ^ 2 - 1) := hker

theorem huppert614_card_center_of_neg_one_eq_one
    {K : Type u} [Field K] [Finite K] (hneg : (-1 : K) = 1) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) = 1 := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let e :=
    Equiv.Set.image ((↑) : Kˣ → K) (rootsOfUnity 2 K : Set Kˣ)
      Units.val_injective
  have he :
      Nat.card (rootsOfUnity 2 K) =
        Nat.card (((↑) : Kˣ → K) '' (rootsOfUnity 2 K : Set Kˣ)) :=
    Nat.card_congr e
  rw [Units.val_set_image_rootsOfUnity_two] at he
  have hroots : Nat.card (rootsOfUnity 2 K) = 1 := by
    simpa [hneg] using he
  rw [Nat.card_congr
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
      (R := K) (n := Fin 2) 0).toEquiv]
  exact hroots

theorem huppert614_card_center_of_neg_one_ne_one
    {K : Type u} [Field K] [Finite K] (hneg : (-1 : K) ≠ 1) :
    Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) = 2 := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let e :=
    Equiv.Set.image ((↑) : Kˣ → K) (rootsOfUnity 2 K : Set Kˣ)
      Units.val_injective
  have he :
      Nat.card (rootsOfUnity 2 K) =
        Nat.card (((↑) : Kˣ → K) '' (rootsOfUnity 2 K : Set Kˣ)) :=
    Nat.card_congr e
  rw [Units.val_set_image_rootsOfUnity_two] at he
  have hroots : Nat.card (rootsOfUnity 2 K) = 2 := by
    simpa [hneg, Ne.symm hneg] using he
  rw [Nat.card_congr
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
      (R := K) (n := Fin 2) 0).toEquiv]
  exact hroots

theorem huppert614_card_psl_mul_center
    {K : Type u} [Field K] [Finite K] :
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) *
        Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by
  calc
    Nat.card (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K) *
        Nat.card (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) =
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) :=
      (Subgroup.card_eq_card_quotient_mul_card_subgroup
        (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))).symm
    _ = Nat.card K * (Nat.card K ^ 2 - 1) :=
      huppert614_card_specialLinearGroup

/-- Huppert II.6.14(1): `PSL(2,2)` is the symmetric group on three letters. -/
theorem huppert_II_6_14_a_psl2_card_two
    {K : Type u} [Field K] [Finite K] (hKcard : Nat.card K = 2) :
    Nonempty
      (Matrix.ProjectiveSpecialLinearGroup (Fin 2) K ≃*
        Equiv.Perm (Fin 3)) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have : CharP K 2 :=
    charP_of_card_eq_prime (by
      simpa [Nat.card_eq_fintype_card] using hKcard)
  have hneg_one : (-1 : K) = 1 := by
    apply (neg_eq_iff_add_eq_zero).2
    have hone_add_one : (1 : K) + 1 = 0 := by
      rw [show (1 : K) + 1 = 2 by norm_num]
      exact CharP.cast_eq_zero K 2
    exact hone_add_one
  have hcenter := huppert614_card_center_of_neg_one_eq_one hneg_one
  have hPSLcard := huppert614_card_psl_mul_center (K := K)
  rw [hcenter, hKcard] at hPSLcard
  norm_num at hPSLcard
  let P := ℙ K (Fin 2 → K)
  let PSL := Matrix.ProjectiveSpecialLinearGroup (Fin 2) K
  have hPcard : Nat.card P = 3 := by
    change Nat.card (ℙ K (Fin 2 → K)) = 3
    rw [Projectivization.card_of_finrank_two K (Fin 2 → K) (by simp), hKcard]
  obtain ⟨rho, hrho, _, _⟩ :=
    huppert_II_6_11_projective_action (K := K) 2 (by omega)
  let eP : P ≃ Fin 3 := Finite.equivFinOfCardEq hPcard
  let actFin : PSL →* Equiv.Perm (Fin 3) :=
    (Equiv.permCongrHom eP).toMonoidHom.comp rho
  have hactFin_inj : Function.Injective actFin := by
    intro x y hxy
    apply hrho
    apply (Equiv.permCongrHom eP).injective
    simpa [actFin] using hxy
  have hpermcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_perm, Nat.card_fin]
    norm_num [Nat.factorial]
  have hactFin_bij : Function.Bijective actFin :=
    (Nat.bijective_iff_injective_and_card actFin).2
      ⟨hactFin_inj, by simpa [PSL, hPSLcard] using hpermcard.symm⟩
  exact ⟨MulEquiv.ofBijective actFin hactFin_bij⟩


end External
end CFSG.BenderSuzuki

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/BenderSuzuki/PFAppendixIII/Basic.lean (239 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Appendix III Suzuki two-group interfaces
-/

namespace CFSG.BenderSuzuki
namespace PFAppendixIII

section BasicGroup

/-- Local instance for the prime `2`, shared by Suzuki two-group coordinates and matrix models. -/
instance instFactNatPrimeTwo : Fact (Nat.Prime 2) :=
  ⟨Nat.prime_two⟩

/-- The finite field of order `2^m`, constructed over `ZMod 2`. -/
abbrev BinaryGaloisField (m : ℕ) : Type :=
  GaloisField 2 m

/-- An involution is a nonidentity element whose square is one. -/
def IsInvolution {G : Type*} [Group G] (x : G) : Prop :=
  x ≠ 1 ∧ x ^ 2 = 1

theorem IsInvolution.ne_one {G : Type*} [Group G] {x : G} (hx : IsInvolution x) : x ≠ 1 :=
  hx.1

/-- A strongly real element is a product of two involutions. -/
def IsStronglyReal {G : Type*} [Group G] (x : G) : Prop :=
  ∃ u v : G, IsInvolution u ∧ IsInvolution v ∧ x = u * v

theorem IsInvolution.sq_eq_one {G : Type*} [Group G] {x : G} (hx : IsInvolution x) : x ^ 2 = 1 :=
  hx.2

theorem IsInvolution.inv_eq_self {G : Type*} [Group G] {x : G} (hx : IsInvolution x) :
    x⁻¹ = x := by
  have hxx : x * x = 1 := by
    simpa [pow_two] using hx.sq_eq_one
  calc
    x⁻¹ = x⁻¹ * 1 := by simp
    _ = x⁻¹ * (x * x) := by rw [hxx]
    _ = x := by simp

/-- The set of involutions of a group. -/
def involutions (G : Type*) [Group G] : Set G :=
  {x : G | IsInvolution x}

/-- The right-conjugate of an element, matching the Peterfalvi convention `x^g = g⁻¹ x g`. -/
def rightConjugateElem {G : Type*} [Group G] (x g : G) : G :=
  g⁻¹ * x * g

theorem isInvolution_rightConjugateElem {G : Type*} [Group G] {x g : G} (hx : IsInvolution x) :
    IsInvolution (rightConjugateElem x g) := by
  constructor
  · intro h
    apply hx.ne_one
    calc
      x = g * rightConjugateElem x g * g⁻¹ := by
        simp [rightConjugateElem, mul_assoc]
      _ = 1 := by simp [h]
  · calc
      (rightConjugateElem x g) ^ 2 = g⁻¹ * (x ^ 2) * g := by
        simp [rightConjugateElem, pow_two, mul_assoc]
      _ = 1 := by simp [hx.sq_eq_one]

theorem rightConjugateElem_rightConjugateElem {G : Type*} [Group G] {a t : G}
    (htinv : t⁻¹ = t) :
    rightConjugateElem (rightConjugateElem a t) t = a := by
  have ht2 : t * t = 1 := by
    calc
      t * t = t⁻¹ * t := by rw [htinv]
      _ = 1 := inv_mul_cancel t
  calc
    rightConjugateElem (rightConjugateElem a t) t = t * t * a * t * t := by
      rw [rightConjugateElem, rightConjugateElem, htinv]
      group
    _ = a := by
      rw [ht2]
      simp only [one_mul]
      rw [mul_assoc, ht2, mul_one]

theorem rightConjugateElem_involutive_of_isInvolution {G : Type*} [Group G] {t : G}
    (ht : IsInvolution t) :
    Function.Involutive (fun x : G => rightConjugateElem x t) := by
  intro x
  have htinv : t⁻¹ = t := ht.inv_eq_self
  have htt : t * t = 1 := by
    simpa [pow_two] using ht.sq_eq_one
  calc
    rightConjugateElem (rightConjugateElem x t) t = t * (t * x) := by
      simp [rightConjugateElem, htinv, htt, mul_assoc]
    _ = (t * t) * x := by rw [mul_assoc]
    _ = x := by simp [htt]

end BasicGroup

/-- Right-conjugation by `A` is regular on the Peterfalvi set `X`. -/

def ConjugationRegularOn
    {G : Type*} [Group G] (A : Subgroup G) (X : Set G) : Prop :=
  (∀ x : G, x ∈ X → ∀ a : G, a ∈ A → rightConjugateElem x a ∈ X) ∧
    ∀ x : G, x ∈ X → ∀ y : G, y ∈ X →
      ∃! a : G, a ∈ A ∧ y = rightConjugateElem x a

universe u v

/-- A group action is regular on a specified set if it preserves the set and has a unique
actor carrying any chosen point of the set to any other. -/
def ActionRegularOn
    (K : Type u) (P : Type v) [Group K] [Group P] [MulAction K P] (X : Set P) : Prop :=
  (∀ x : P, x ∈ X → ∀ k : K, k • x ∈ X) ∧
    ∀ x : P, x ∈ X → ∀ y : P, y ∈ X → ∃! k : K, y = k • x

/--
A Suzuki `2`-group is a `2`-group `P` such that `P` is nonabelian, `P` has at
least two involutions, and a cyclic group acts faithfully on `P` and regularly
on the set of involutions of `P`.
-/
def IsSuzukiTwoGroup (P : Type u) [Group P] : Prop :=
  (∃ n : ℕ, Nat.card (⊤ : Subgroup P) = 2 ^ n) ∧
  ¬ IsMulCommutative P ∧
  (∃ x y : P, IsInvolution x ∧ IsInvolution y ∧ x ≠ y) ∧
  ∃ (K : Type u) (_ : Group K) (_ : MulDistribMulAction K P),
    IsCyclic K ∧ FaithfulSMul K P ∧ ActionRegularOn K P (involutions P)
/-!
# Appendix III Suzuki two-group coordinate interfaces
-/
/-- PF Appendix III, Definition 2: a Suzuki `2`-group of type A. -/
def IsSuzukiTwoTypeA {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  ∃ (n : ℕ) (_ : n ≠ 0)
      (theta : BinaryGaloisField n ≃+* BinaryGaloisField n)
      (pairLift : BinaryGaloisField n → BinaryGaloisField n → G)
      (cocycle : BinaryGaloisField n → BinaryGaloisField n → BinaryGaloisField n),
    (∃ r : ℕ, Odd r ∧ 0 < r ∧
      ∀ x : BinaryGaloisField n, theta^[r] x = x) ∧
    (∃ x : BinaryGaloisField n, theta x ≠ x) ∧
    (∀ a b c : BinaryGaloisField n,
      cocycle (a + b) c = cocycle a c + cocycle b c) ∧
    (∀ a b c : BinaryGaloisField n,
      cocycle a (b + c) = cocycle a b + cocycle a c) ∧
    (∀ a : BinaryGaloisField n, cocycle a a = a * theta a) ∧
    (∀ a z : BinaryGaloisField n, pairLift a z ∈ S) ∧
    pairLift 0 0 = 1 ∧
    (∀ x : G, x ∈ S → ∃ a z : BinaryGaloisField n, x = pairLift a z) ∧
    (∀ a z b w : BinaryGaloisField n,
      pairLift a z = pairLift b w → a = b ∧ z = w) ∧
    (∀ a z b w : BinaryGaloisField n,
      pairLift a z * pairLift b w =
        pairLift (a + b) (z + w + cocycle a b))

/-- PF Appendix III, Definition 3: a Suzuki `2`-group of type B. -/
def IsSuzukiTwoTypeB {G : Type u} [Group G] (S : Subgroup G) : Prop :=
  ∃ (n : ℕ) (_ : n ≠ 0)
      (theta : BinaryGaloisField n ≃+* BinaryGaloisField n)
      (epsilon : BinaryGaloisField n)
      (tripleLift :
        BinaryGaloisField n → BinaryGaloisField n → BinaryGaloisField n → G)
      (cocycle :
        BinaryGaloisField n → BinaryGaloisField n →
          BinaryGaloisField n → BinaryGaloisField n → BinaryGaloisField n),
    epsilon ≠ 0 ∧
    (∃ r : ℕ, Odd r ∧ 0 < r ∧
      ∀ x : BinaryGaloisField n, theta^[r] x = x) ∧
    (∀ a b : BinaryGaloisField n, a ≠ 0 → b ≠ 0 →
      a * theta a + epsilon * a * theta b + b * theta b ≠ 0) ∧
    (∀ a b e f c d : BinaryGaloisField n,
      cocycle (a + e) (b + f) c d = cocycle a b c d + cocycle e f c d) ∧
    (∀ a b e f c d : BinaryGaloisField n,
      cocycle a b (e + c) (f + d) = cocycle a b e f + cocycle a b c d) ∧
    (∀ a b : BinaryGaloisField n,
      cocycle a b a b = a * theta a + epsilon * a * theta b + b * theta b) ∧
    (∀ c a b : BinaryGaloisField n, tripleLift c a b ∈ S) ∧
    tripleLift 0 0 0 = 1 ∧
    (∀ x : G, x ∈ S → ∃ c a b : BinaryGaloisField n, x = tripleLift c a b) ∧
    (∀ c a b d e f : BinaryGaloisField n,
      tripleLift c a b = tripleLift d e f → c = d ∧ a = e ∧ b = f) ∧
    (∀ c a b d e f : BinaryGaloisField n,
      tripleLift c a b * tripleLift d e f =
        tripleLift (c + d + cocycle a b e f) (a + e) (b + f))

/-- In a type-B Suzuki two-group, every involution is central. -/
theorem IsSuzukiTwoTypeB.commute_of_isInvolution
    {G : Type u} [Group G] {S : Subgroup G} (hB : IsSuzukiTwoTypeB S)
    {x y : G} (hxS : x ∈ S) (hxI : IsInvolution x) (hyS : y ∈ S) :
    Commute x y := by
  rcases hB with ⟨n, hn, theta, epsilon, tripleLift, cocycle, hepsilon,
    hperiod, hnonzero, haddLeft, haddRight, hdiag, hmem, hone,
    hsurj, hinj, hmul⟩
  rcases hsurj x hxS with ⟨c, a, b, rfl⟩
  rcases hsurj y hyS with ⟨d, e, f, rfl⟩
  have hsquare :
      tripleLift c a b * tripleLift c a b = tripleLift 0 0 0 := by
    rw [← pow_two, hxI.sq_eq_one, hone]
  have hsquare' :
      tripleLift (c + c + cocycle a b a b) (a + a) (b + b) =
        tripleLift 0 0 0 := by
    rw [← hmul]
    exact hsquare
  have hcoords := hinj _ _ _ 0 0 0 hsquare'
  have hcocycle : cocycle a b a b = 0 := by
    have h := hcoords.1
    rw [CharTwo.add_self_eq_zero, zero_add] at h
    exact h
  have hquad : a * theta a + epsilon * a * theta b + b * theta b = 0 := by
    rw [← hdiag]
    exact hcocycle
  have hab : a = 0 ∧ b = 0 := by
    by_cases ha : a = 0
    · subst a
      simp only [map_zero, zero_mul, mul_zero, add_zero, zero_add] at hquad
      rcases mul_eq_zero.mp hquad with hb | htb
      · exact ⟨rfl, hb⟩
      · exact ⟨rfl, theta.injective (by simpa using htb)⟩
    · by_cases hb : b = 0
      · subst b
        simp only [map_zero, mul_zero, add_zero] at hquad
        rcases mul_eq_zero.mp hquad with ha' | hta
        · exact ⟨ha', rfl⟩
        · exact ⟨theta.injective (by simpa using hta), rfl⟩
      · exact False.elim (hnonzero a b ha hb hquad)
  rcases hab with ⟨rfl, rfl⟩
  have hzeroLeft : cocycle 0 0 e f = 0 := by
    have hzero := haddLeft 0 0 0 0 e f
    simpa using hzero
  have hzeroRight : cocycle e f 0 0 = 0 := by
    have hzero := haddRight e f 0 0 0 0
    simpa using hzero
  change tripleLift c 0 0 * tripleLift d e f =
    tripleLift d e f * tripleLift c 0 0
  rw [hmul, hmul, hzeroLeft, hzeroRight]
  simp [add_comm]

end PFAppendixIII
end CFSG.BenderSuzuki

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/BenderSuzuki/MatrixGroups/PSL2.lean (35 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Projective special linear matrix groups

This file contains the concrete `PSL(2,F)` matrix-group models used by the
Peterfalvi Part II formalization.  The declarations live in the `BenderSuzuki.MatrixGroups` namespace so matrix-group models are not hidden under a Peterfalvi chapter namespace.
-/

namespace CFSG.BenderSuzuki
namespace MatrixGroups

open scoped MatrixGroups
open PFAppendixIII

universe w

/-- The actual projective special linear matrix group `PSL(2,F)`. -/
abbrev PSL2MatrixGroup (F : Type w) [Field F] :=
  Matrix.ProjectiveSpecialLinearGroup (Fin 2) F


/-- The actual projective special linear matrix group over `GF(2^m)`. -/
abbrev PSL2BinaryMatrixGroup (m : ℕ) :=
  PSL2MatrixGroup (BinaryGaloisField m)

end MatrixGroups
end CFSG.BenderSuzuki

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/FeitThompson/ElementaryAbelian.lean (225 lines) -/
section
namespace CFSG
end CFSG
open CFSG

open scoped IsMulCommutative

universe u

/-- An *elementary abelian* `p`-group: a commutative group whose exponent divides `p`. -/
class CFSG.IsElementaryAbelian (p : ℕ) (G : Type u) [Group G] : Prop
    extends IsMulCommutative G where
  exponent_dvd_p (p) (G) : Monoid.exponent G ∣ p

lemma CFSG.elemPow_eq_one_of_isElementaryAbelian {p : ℕ} {G : Type*} [Group G] {A : Subgroup G}
    [IsElementaryAbelian p A] (a : G) (ha : a ∈ A) : a ^ p = 1 := by
  have ha_powA : (⟨a, ha⟩ : A) ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp (IsElementaryAbelian.exponent_dvd_p p A) ⟨a, ha⟩
  simpa using congrArg Subtype.val ha_powA

theorem CFSG.IsElementaryAbelian.isPGroup (p : ℕ) (G : Type u) [Group G]
    [IsElementaryAbelian p G] : IsPGroup p G :=
  fun _ => ⟨1, by
    rcases IsElementaryAbelian.exponent_dvd_p p G with ⟨_, rfl⟩
    rw [pow_one, pow_mul, Monoid.pow_exponent_eq_one, one_pow]⟩

theorem CFSG.IsElementaryAbelian.exponent_eq_prime
    {p : ℕ} {G : Type u} [Group G] [Finite G] [Nontrivial G] [Fact p.Prime]
    [IsElementaryAbelian p G] :
    Monoid.exponent G = p := by
  have hExp_dvd : Monoid.exponent G ∣ p := IsElementaryAbelian.exponent_dvd_p p G
  exact (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd (Monoid.exponent G) hExp_dvd |>.resolve_left
    (Nat.ne_of_gt Monoid.one_lt_exponent)

instance CFSG.IsElementaryAbelian.isVectorSpace (p : ℕ) [Fact p.Prime]
    {G : Type u} [Group G] [inst : IsElementaryAbelian p G] :
    Module (ZMod p) (Additive G) :=
  have hpow : ∀ g : G, g ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp inst.exponent_dvd_p
  have hsmul : ∀ x : Additive G, p • x = 0 := fun x =>
    toMul_eq_one.mp (hpow x)
  AddCommMonoid.zmodModule (M := Additive G) (n := p) hsmul

/-- For every subgroup `B` of an elementary abelian group `A`, there exists a subgroup `C` disjoint
from `B` and such that `B` and `C` generate the whole group `A`. -/
theorem CFSG.IsElementaryAbelian.exists_isCompl (p : ℕ) [hp : Fact p.Prime]
    (A : Type u) [Group A]
    [h : IsElementaryAbelian p A] (B : Subgroup A) :
    ∃ C : Subgroup A, IsCompl B C := by
  let φ : AddSubgroup (Additive A) ≃o Submodule (ZMod p) (Additive A) :=
    AddSubgroup.toZModSubmodule (n := p)
  let ψ : AddSubgroup (Additive A) ≃o Subgroup A :=
    (AddSubgroup.toSubgroup' : AddSubgroup (Additive A) ≃o Subgroup A)
  let S : AddSubgroup (Additive A) := Subgroup.toAddSubgroup B
  let S' : Submodule (ZMod p) (Additive A) := φ S
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl S'
  let T : AddSubgroup (Additive A) := φ.symm C'
  let C : Subgroup A := ψ T
  have hcompl_add : IsCompl S T := by
    have : IsCompl (φ S) (φ T) := isCompl_comm.mp (id (IsCompl.symm hC'))
    exact (φ.isCompl_iff).mpr this
  have hcompl : IsCompl B C :=
    IsCompl.of_orderEmbedding (RelIso.toRelEmbedding Subgroup.toAddSubgroup) hcompl_add
  exact ⟨C, hcompl⟩

/-- A subgroup of an elementary abelian group, restricted to a larger subgroup, is still elementary
abelian. -/
theorem CFSG.IsElementaryAbelian.subgroupOf {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {H K : Subgroup G} [IsElementaryAbelian p H] (_hHK : H ≤ K) :
    IsElementaryAbelian p (H.subgroupOf K) := by
  refine
    { toIsMulCommutative := inferInstance
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  apply Subtype.ext
  let xH : H := ⟨((x : H.subgroupOf K) : K), Subgroup.mem_subgroupOf.mp x.2⟩
  have hxpow : xH ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (IsElementaryAbelian.exponent_dvd_p p H) xH
  simpa [xH] using congrArg (fun y : H => ((y : H) : G)) hxpow

/-- The image of an elementary abelian subgroup under the subtype map into the ambient group is
still elementary abelian. -/
theorem CFSG.IsElementaryAbelian.map_subtype {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {K : Subgroup G} {H : Subgroup K} [IsElementaryAbelian p H] :
    IsElementaryAbelian p (H.map K.subtype) := by
  refine
    { toIsMulCommutative := inferInstance
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  rcases Subgroup.mem_map.mp x.2 with ⟨y, hy, hyx⟩
  have hypow : (⟨y, hy⟩ : H) ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (IsElementaryAbelian.exponent_dvd_p p H) ⟨y, hy⟩
  have hy_pow_G : ((y : G) ^ p) = 1 := by
    simpa using congrArg (fun (z : H) => ((z : H) : G)) hypow
  have hx_eq : (x : G) = (y : G) := hyx.symm
  simpa [hx_eq] using hy_pow_G

/-- The image of an elementary abelian subgroup under a homomorphism is elementary abelian. -/
theorem CFSG.IsElementaryAbelian.map
    {p : ℕ} [Fact p.Prime] {R S : Type*} [Group R] [Group S]
    {A : Subgroup R} [IsElementaryAbelian p A] (f : R →* S) :
    IsElementaryAbelian p (A.map f) := by
  refine
    { toIsMulCommutative := by
        simpa using (Subgroup.map_isMulCommutative (f := f) (H := A))
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  rcases Subgroup.mem_map.mp x.2 with ⟨y, hyA, hyx⟩
  let yA : A := ⟨y, hyA⟩
  have hypow : yA ^ p = 1 :=
    Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
      (IsElementaryAbelian.exponent_dvd_p p A) yA
  have hx_eq : (x : S) = f y := by simpa using hyx.symm
  calc
    (x : S) ^ p = (f y) ^ p := by simp [hx_eq]
    _ = f (y ^ p) := by simp
    _ = 1 := by simpa using congrArg f (congrArg Subtype.val hypow)

theorem CFSG.IsElementaryAbelian.not_isCyclic_of_card_eq_prime_sq
    {A : Type*} [Group A] [Finite A] {p : ℕ} [Fact p.Prime]
    [IsElementaryAbelian p A] (hcard : Nat.card A = p ^ 2) :
    ¬ IsCyclic A := by
  intro hcyc
  have hdiv : p ^ 2 ∣ p ^ 1 := by
    simpa [hcard] using (show Nat.card A ∣ p from by
      rw [← hcyc.exponent_eq_card]
      exact IsElementaryAbelian.exponent_dvd_p p A)
  have hp_one_lt : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have : 2 ≤ 1 :=
    (Nat.pow_le_pow_iff_right hp_one_lt).mp (Nat.le_of_dvd (by positivity) hdiv)
  omega

theorem CFSG.IsElementaryAbelian.zpowers_of_pow_eq_one
    {p : ℕ} {G : Type*} [Group G] {x : G} (hxpow : x ^ p = 1) :
    IsElementaryAbelian p (Subgroup.zpowers x) := by
  refine
    { toIsMulCommutative := by infer_instance
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro y
  apply Subtype.ext
  have hy_dvd : orderOf ((y : Subgroup.zpowers x) : G) ∣ p := by
    exact (orderOf_dvd_of_mem_zpowers y.2).trans (orderOf_dvd_of_pow_eq_one hxpow)
  simpa using (orderOf_dvd_iff_pow_eq_one.mp hy_dvd)

theorem CFSG.IsElementaryAbelian.sup_of_le_centralizer
    {p : ℕ} {G : Type*} [Group G] {E C : Subgroup G}
    [IsElementaryAbelian p E] [IsElementaryAbelian p C]
    (hCE : C ≤ Subgroup.centralizer (E : Set G)) :
    IsElementaryAbelian p ↥(E ⊔ C : Subgroup G) := by
  classical
  let s : Set G := (E : Set G) ∪ (C : Set G)
  have hcomm_s : ∀ x ∈ s, ∀ y ∈ s, x * y = y * x := by
    intro x hx y hy
    rcases hx with hxE | hxC
    · rcases hy with hyE | hyC
      · simpa using congrArg Subtype.val
          ((IsMulCommutative.is_comm (M := E)).comm ⟨x, hxE⟩ ⟨y, hyE⟩)
      · exact (Subgroup.mem_centralizer_iff.mp (hCE hyC)) x hxE
    · rcases hy with hyE | hyC
      · exact ((Subgroup.mem_centralizer_iff.mp (hCE hxC)) y hyE).symm
      · simpa using congrArg Subtype.val
          ((IsMulCommutative.is_comm (M := C)).comm ⟨x, hxC⟩ ⟨y, hyC⟩)
  have hsup : E ⊔ C = Subgroup.closure s := by
    simpa [s] using (Subgroup.sup_eq_closure E C)
  refine
    { toIsMulCommutative := by
        rw [hsup]
        exact Subgroup.isMulCommutative_closure (fun x hx y hy => hcomm_s x hx y hy) -- PORT: older `isMulCommutative_closure` takes the hypothesis without the extra `x ≠ y` argument
      exponent_dvd_p := ?_ }
  refine Monoid.exponent_dvd_iff_forall_pow_eq_one.2 ?_
  intro x
  apply Subtype.ext
  have hxcl : (x : G) ∈ Subgroup.closure s := by
    simpa [hsup] using x.property
  exact
    Subgroup.closure_induction (k := s)
      (p := fun z _hz => z ^ p = 1) (x := (x : G)) (by
        intro y hy
        rcases hy with hyE | hyC
        · have hypow : (⟨y, hyE⟩ : E) ^ p = 1 :=
            Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
              (IsElementaryAbelian.exponent_dvd_p p E) ⟨y, hyE⟩
          simpa using congrArg Subtype.val hypow
        · have hypow : (⟨y, hyC⟩ : C) ^ p = 1 :=
            Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
              (IsElementaryAbelian.exponent_dvd_p p C) ⟨y, hyC⟩
          simpa using congrArg Subtype.val hypow) (by simp) (by
        intro y z hy hz hypow hzpow
        have hyz_comm : Commute y z := by
          let : IsMulCommutative ↥(Subgroup.closure s) :=
            Subgroup.isMulCommutative_closure (fun x hx y hy => hcomm_s x hx y hy) -- PORT: older `isMulCommutative_closure` takes the hypothesis without the extra `x ≠ y` argument
          show y * z = z * y
          simpa using congrArg Subtype.val
            (mul_comm (⟨y, hy⟩ : Subgroup.closure s) (⟨z, hz⟩ : Subgroup.closure s))
        calc
          (y * z) ^ p = y ^ p * z ^ p := by simpa using hyz_comm.mul_pow p
          _ = 1 := by simp [hypow, hzpow]) (by
        intro y _hy hypow
        simpa [inv_pow] using congrArg Inv.inv hypow) hxcl

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonSplitTorusMatrices.lean (254 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Concrete split-torus matrices in SL(2,F)

Finite `2 × 2` case splits live here, outside the large group-theoretic proof
of the split-torus normalizer theorem.
-/

namespace CFSG.Glauberman
namespace Dickson

universe u

/-- The standard diagonal copy of `Fˣ` in `SL(2,F)`. -/
def splitTorusSLHom (F : Type u) [Field F] :
    Fˣ →* Matrix.SpecialLinearGroup (Fin 2) F :=
  { toFun := fun a => ⟨!![(a : F), 0; 0, (a⁻¹ : F)], by
      simp [Matrix.det_fin_two]⟩
    map_one' := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    map_mul' := by
      intro a b
      apply Subtype.ext
      ext i j
      change (!![(↑(a * b) : F), 0; 0, (↑(a * b) : F)⁻¹] :
          Matrix (Fin 2) (Fin 2) F) i j =
        ((!![(a : F), 0; 0, (a⁻¹ : F)] : Matrix (Fin 2) (Fin 2) F) *
          (!![(b : F), 0; 0, (b⁻¹ : F)] : Matrix (Fin 2) (Fin 2) F)) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm] }

@[simp] theorem splitTorusSLHom_coe
    {F : Type u} [Field F] (a : Fˣ) :
    (splitTorusSLHom F a : Matrix (Fin 2) (Fin 2) F) =
      !![(a : F), 0; 0, (a⁻¹ : F)] := rfl

/-- A split-torus matrix whose two diagonal entries agree is scalar. -/
theorem splitTorusSLHom_eq_scalar_of_val_eq_inv
    {F : Type u} [Field F] (a : Fˣ)
    (ha : (a : F) = (a⁻¹ : F)) :
    Matrix.scalar (Fin 2) (a : F) =
      (splitTorusSLHom F a : Matrix (Fin 2) (Fin 2) F) := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · exact ha

/-- The standard Weyl reflection in `SL(2,F)`. -/
def standardSplitWeylSL (F : Type u) [Field F] :
    Matrix.SpecialLinearGroup (Fin 2) F :=
  ⟨!![0, -1; 1, 0], by simp [Matrix.det_fin_two]⟩

@[simp] theorem standardSplitWeylSL_coe
    (F : Type u) [Field F] :
    (standardSplitWeylSL F : Matrix (Fin 2) (Fin 2) F) =
      !![0, -1; 1, 0] := rfl

/-- The inverse of the standard Weyl reflection. -/
theorem standardSplitWeylSL_inv
    (F : Type u) [Field F] :
    (standardSplitWeylSL F)⁻¹ =
      (⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩ :
        Matrix.SpecialLinearGroup (Fin 2) F) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_inv]
  simp [standardSplitWeylSL, Matrix.adjugate_fin_two]

/-- The standard Weyl reflection inverts the standard split torus. -/
theorem standardSplitWeylSL_conj
    {F : Type u} [Field F] (a : Fˣ) :
    standardSplitWeylSL F * splitTorusSLHom F a *
        (standardSplitWeylSL F)⁻¹ =
      splitTorusSLHom F a⁻¹ := by
  rw [standardSplitWeylSL_inv]
  apply Subtype.ext
  change ((standardSplitWeylSL F : Matrix (Fin 2) (Fin 2) F) *
      (splitTorusSLHom F a : Matrix (Fin 2) (Fin 2) F) *
        ((⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two]⟩ :
          Matrix.SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)) =
    (splitTorusSLHom F a⁻¹ : Matrix (Fin 2) (Fin 2) F)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [standardSplitWeylSL_coe, splitTorusSLHom_coe,
      Matrix.mul_apply, Fin.sum_univ_two]

/-- The square of the standard Weyl reflection is central. -/
theorem standardSplitWeylSL_sq_mem_center
    (F : Type u) [Field F] :
    standardSplitWeylSL F * standardSplitWeylSL F ∈
      Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
  rw [Matrix.SpecialLinearGroup.mem_center_iff]
  refine ⟨-1, by simp, ?_⟩
  change Matrix.scalar (Fin 2) (-1 : F) =
    ((standardSplitWeylSL F : Matrix (Fin 2) (Fin 2) F) *
      (standardSplitWeylSL F : Matrix (Fin 2) (Fin 2) F))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [standardSplitWeylSL, Matrix.mul_apply, Fin.sum_univ_two]

/-- A diagonal element of `SL(2,F)` belongs to the standard split torus. -/
theorem eq_splitTorusSLHom_of_offDiagonal_eq_zero
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) :
    ∃ u : Fˣ, A = splitTorusSLHom F u := by
  have hdet := A.property
  rw [Matrix.det_fin_two, h01, h10, zero_mul, sub_zero] at hdet
  have hA00 : A 0 0 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hdet
    exact zero_ne_one hdet
  let u : Fˣ := Units.mk0 (A 0 0) hA00
  have hA11 : A 1 1 = (A 0 0)⁻¹ :=
    eq_inv_of_mul_eq_one_right hdet
  refine ⟨u, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitTorusSLHom_coe, u, h01, h10, hA11]

/-- An antidiagonal element of `SL(2,F)` is a Weyl reflection times a
standard split-torus element. -/
theorem eq_standardSplitWeylSL_mul_splitTorusSLHom_of_diagonal_eq_zero
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (h00 : A 0 0 = 0) (h11 : A 1 1 = 0) :
    ∃ u : Fˣ, A = standardSplitWeylSL F * splitTorusSLHom F u := by
  have hdet := A.property
  rw [Matrix.det_fin_two, h00, h11, zero_mul, zero_sub] at hdet
  have hA10 : A 1 0 ≠ 0 := by
    intro h
    rw [h, mul_zero, neg_zero] at hdet
    exact zero_ne_one hdet
  let u : Fˣ := Units.mk0 (A 1 0) hA10
  have hnegprod : (-A 0 1) * A 1 0 = 1 := by
    simpa using hdet
  have hneg : -A 0 1 = (A 1 0)⁻¹ :=
    eq_inv_of_mul_eq_one_left hnegprod
  have hA01 : A 0 1 = -(A 1 0)⁻¹ := by
    calc
      A 0 1 = -(-A 0 1) := by simp
      _ = -(A 1 0)⁻¹ := congrArg Neg.neg hneg
  refine ⟨u, ?_⟩
  apply Subtype.ext
  ext i j
  change (A : Matrix (Fin 2) (Fin 2) F) i j =
    ((!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) F) *
      !![(u : F), 0; 0, (u⁻¹ : F)]) i j
  fin_cases i <;> fin_cases j <;>
    simp [u, Matrix.mul_apply, Fin.sum_univ_two, h00, h11, hA01]

/-- A diagonal matrix commutes with the standard split torus. -/
theorem mul_splitTorusSLHom_eq_splitTorusSLHom_mul_of_offDiagonal_eq_zero
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (h01 : A 0 1 = 0) (h10 : A 1 0 = 0) (c : Fˣ) :
    A * splitTorusSLHom F c = splitTorusSLHom F c * A := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitTorusSLHom_coe, Matrix.mul_apply, Fin.sum_univ_two,
      h01, h10, mul_comm]

/-- An antidiagonal matrix intertwines a split-torus element with its inverse. -/
theorem mul_splitTorusSLHom_eq_inv_mul_of_diagonal_eq_zero
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (h00 : A 0 0 = 0) (h11 : A 1 1 = 0) (c : Fˣ) :
    A * splitTorusSLHom F c = splitTorusSLHom F c⁻¹ * A := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitTorusSLHom_coe, Matrix.mul_apply, Fin.sum_univ_two,
      h00, h11, mul_comm]

/-- A matrix intertwining a noncentral split-torus element with another
split-torus element is diagonal or antidiagonal. -/
theorem split_matrix_diag_or_antidiag
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F) (a b : Fˣ) (r : F)
    (ha_ne_inv : (a : F) ≠ (a⁻¹ : F))
    (heq :
      !![(b : F), 0; 0, (b⁻¹ : F)] * Matrix.scalar (Fin 2) r *
          (A : Matrix (Fin 2) (Fin 2) F) =
        (A : Matrix (Fin 2) (Fin 2) F) *
          !![(a : F), 0; 0, (a⁻¹ : F)]) :
    (A 0 1 = 0 ∧ A 1 0 = 0) ∨
      (A 0 0 = 0 ∧ A 1 1 = 0) := by
  have h00 := congrFun (congrFun heq (0 : Fin 2)) (0 : Fin 2)
  have h01 := congrFun (congrFun heq (0 : Fin 2)) (1 : Fin 2)
  have h10 := congrFun (congrFun heq (1 : Fin 2)) (0 : Fin 2)
  have h11 := congrFun (congrFun heq (1 : Fin 2)) (1 : Fin 2)
  simp [Matrix.mul_apply] at h00 h01 h10 h11
  by_cases hA00 : (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 0
  · right
    refine ⟨hA00, ?_⟩
    have hdet := A.property
    rw [Matrix.det_fin_two, hA00, zero_mul, zero_sub] at hdet
    have hA01 : A 0 1 ≠ 0 := by
      intro h
      rw [h, zero_mul, neg_zero] at hdet
      exact zero_ne_one hdet
    have hA10 : A 1 0 ≠ 0 := by
      intro h
      rw [h, mul_zero, neg_zero] at hdet
      exact zero_ne_one hdet
    have hbinvr_a : (b⁻¹ : F) * r = (a : F) := by
      apply mul_right_cancel₀ hA10
      simpa [mul_assoc, mul_comm] using h10
    by_contra hA11
    have hbinvr_ainv : (b⁻¹ : F) * r = (a⁻¹ : F) := by
      apply mul_right_cancel₀ hA11
      simpa [mul_assoc, mul_comm] using h11
    exact ha_ne_inv (hbinvr_a.symm.trans hbinvr_ainv)
  · left
    have hbr_a : (b : F) * r = (a : F) := by
      apply mul_right_cancel₀ hA00
      simpa [mul_assoc, mul_comm] using h00
    have hA01 : A 0 1 = 0 := by
      by_contra hA01
      have hbr_ainv : (b : F) * r = (a⁻¹ : F) := by
        apply mul_right_cancel₀ hA01
        simpa [mul_assoc, mul_comm] using h01
      exact False.elim (ha_ne_inv (hbr_a.symm.trans hbr_ainv))
    refine ⟨hA01, ?_⟩
    have hdet := A.property
    rw [Matrix.det_fin_two, hA01, zero_mul, sub_zero] at hdet
    have hA11 : A 1 1 ≠ 0 := by
      intro h
      rw [h, mul_zero] at hdet
      exact zero_ne_one hdet
    have hbinvr_ainv : (b⁻¹ : F) * r = (a⁻¹ : F) := by
      apply mul_right_cancel₀ hA11
      simpa [mul_assoc, mul_comm] using h11
    by_contra hA10
    have hbinvr_a : (b⁻¹ : F) * r = (a : F) := by
      apply mul_right_cancel₀ hA10
      simpa [mul_assoc, mul_comm] using h10
    exact ha_ne_inv (hbinvr_a.symm.trans hbinvr_ainv)

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonUnipotent.lean (105 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Unipotent characters for Dickson's classification

The concrete `2 × 2` matrix calculations are kept in this small module so
callers can reuse the resulting character and injectivity theorem without
elaborating finite index case splits in a large local context.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups

universe u

/-- The upper-unitriangular additive character in `SL(2,F)`. -/
def unipotentSLAddChar
    (F : Type u) [Field F] :
    AddChar F (Matrix.SpecialLinearGroup (Fin 2) F) :=
  { toFun := fun a => ⟨!![1, a; 0, 1], by simp [Matrix.det_fin_two]⟩
    map_zero_eq_one' := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    map_add_eq_mul' := by
      intro a b
      apply Subtype.ext
      ext i j
      change (!![1, a + b; 0, 1] : Matrix (Fin 2) (Fin 2) F) i j =
        ((!![1, a; 0, 1] : Matrix (Fin 2) (Fin 2) F) *
          (!![1, b; 0, 1] : Matrix (Fin 2) (Fin 2) F)) i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm] }

@[simp] theorem unipotentSLAddChar_coe
    {F : Type u} [Field F] (a : F) :
    (unipotentSLAddChar F a : Matrix (Fin 2) (Fin 2) F) =
      !![1, a; 0, 1] := rfl

/-- An upper-triangular determinant-one matrix conjugates the unipotent
character by the square of its upper-left entry. -/
theorem unipotentSLAddChar_conj_of_lowerLeft_eq_zero
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (hA10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
    (t : F) :
    A * unipotentSLAddChar F t * A⁻¹ =
      unipotentSLAddChar F
        ((A : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 * t) := by
  have hdet :
      (A : Matrix (Fin 2) (Fin 2) F) 0 0 *
          (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
    have h := A.property
    rw [Matrix.det_fin_two, hA10, mul_zero, sub_zero] at h
    exact h
  have hdet' :
      (A : Matrix (Fin 2) (Fin 2) F) 1 1 *
          (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 1 := by
    rw [mul_comm, hdet]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [unipotentSLAddChar_coe,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, hA10, hdet, hdet', pow_two]
  all_goals ring

/-- The upper-unitriangular additive character in `PSL(2,F)`. -/
def projectiveUnipotentAddChar
    (F : Type u) [Field F] :
    AddChar F (PSL2MatrixGroup F) :=
  (QuotientGroup.mk'
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).compAddChar
      (unipotentSLAddChar F)

/-- Distinct upper-unitriangular matrices remain distinct in `PSL(2,F)`. -/
theorem projectiveUnipotentAddChar_injective
    (F : Type u) [Field F] :
    Function.Injective (projectiveUnipotentAddChar F) := by
  intro a b hab
  have hdiff : projectiveUnipotentAddChar F (a - b) = 1 := by
    rw [sub_eq_add_neg, (projectiveUnipotentAddChar F).map_add_eq_mul,
      (projectiveUnipotentAddChar F).map_neg_eq_inv, hab, mul_inv_cancel]
  have hcenter :
      unipotentSLAddChar F (a - b) ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
    exact (QuotientGroup.eq_one_iff (unipotentSLAddChar F (a - b))).mp hdiff
  have hscalar :=
    Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hcenter (0 : Fin 2)
  have hab0 := congrFun (congrFun hscalar (0 : Fin 2)) (1 : Fin 2)
  apply sub_eq_zero.mp
  change (0 : F) = a - b at hab0
  exact hab0.symm

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonBorelMatrices.lean (61 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Concrete Borel matrix identities for Dickson's classification
-/

namespace CFSG.Glauberman
namespace Dickson

universe u

/-- A split-torus matrix moves past an upper unipotent by scaling its
parameter by the square of the diagonal entry. -/
theorem splitTorusSLHom_mul_unipotentSLAddChar
    {F : Type u} [Field F] (a : Fˣ) (x : F) :
    splitTorusSLHom F a * unipotentSLAddChar F x =
      unipotentSLAddChar F ((a : F) ^ 2 * x) * splitTorusSLHom F a := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitTorusSLHom_coe, unipotentSLAddChar_coe,
      Matrix.mul_apply, Fin.sum_univ_two, pow_two, mul_assoc, mul_comm]

/-- An upper-triangular determinant-one matrix factors as unipotent times
split torus. -/
theorem eq_unipotentSLAddChar_mul_splitTorusSLHom_of_lowerLeft_eq_zero
    {F : Type u} [Field F]
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (h10 : A 1 0 = 0) :
    ∃ a : Fˣ,
      A = unipotentSLAddChar F (A 0 1 * A 0 0) * splitTorusSLHom F a := by
  have hdet := A.property
  rw [Matrix.det_fin_two] at hdet
  have had : A 0 0 * A 1 1 = 1 := by
    simpa [h10] using hdet
  have ha_zero : A 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one had
  let a : Fˣ := Units.mk0 (A 0 0) ha_zero
  have hd_inv : A 1 1 = (a⁻¹ : F) := by
    simpa [a] using eq_inv_of_mul_eq_one_right had
  refine ⟨a, ?_⟩
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · simp [unipotentSLAddChar_coe, splitTorusSLHom_coe, Matrix.mul_apply,
      Fin.sum_univ_two, a]
  · simp [unipotentSLAddChar_coe, splitTorusSLHom_coe, Matrix.mul_apply,
      Fin.sum_univ_two, a, ha_zero]
  · simpa [unipotentSLAddChar_coe, splitTorusSLHom_coe, Matrix.mul_apply,
      Fin.sum_univ_two, a] using h10
  · simpa [unipotentSLAddChar_coe, splitTorusSLHom_coe, Matrix.mul_apply,
      Fin.sum_univ_two, a] using hd_inv

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonCoprimeOrders.lean (82 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Coprime order lemmas for Dickson families
-/

namespace CFSG.Glauberman
namespace Dickson

universe u

theorem hmem_eq_one_of_coprime_card
    {G : Type u} [Group G] [Finite G]
    (A B : Subgroup G) (hcoprime : Nat.Coprime (Nat.card A) (Nat.card B))
    {x : G} (hxA : x ∈ A) (hxB : x ∈ B) :
    x = 1 := by
  have horder_A : orderOf x ∣ Nat.card A := by
    simpa [Subgroup.orderOf_coe] using
      (orderOf_dvd_natCard (⟨x, hxA⟩ : A))
  have horder_B : orderOf x ∣ Nat.card B := by
    simpa [Subgroup.orderOf_coe] using
      (orderOf_dvd_natCard (⟨x, hxB⟩ : B))
  exact orderOf_eq_one_iff.mp
    (Nat.eq_one_of_dvd_coprimes hcoprime horder_A horder_B)

theorem hq_coprime_split_order (q : ℕ) (hq : 1 ≤ q) :
    Nat.Coprime q ((q - 1) / Nat.gcd (q - 1) 2) := by
  apply ((Nat.coprime_self_sub_right hq).mpr (Nat.coprime_one_right q)).coprime_dvd_right
  exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (q - 1) 2)

theorem hq_coprime_nonsplit_order (q : ℕ) (hq : 1 ≤ q) :
    Nat.Coprime q ((q + 1) / Nat.gcd (q - 1) 2) := by
  apply ((Nat.coprime_self_add_right).mpr (Nat.coprime_one_right q)).coprime_dvd_right
  apply Nat.div_dvd_of_dvd
  convert Nat.dvd_add (Nat.gcd_dvd_left (q - 1) 2)
    (Nat.gcd_dvd_right (q - 1) 2) using 1
  all_goals omega

theorem hsplit_nonsplit_order_coprime (q : ℕ) (hq : 2 ≤ q) :
    Nat.Coprime
      ((q - 1) / Nat.gcd (q - 1) 2)
      ((q + 1) / Nat.gcd (q - 1) 2) := by
  by_cases hq_even : Even q
  · have hq_sub_one_odd : Odd (q - 1) := by
      rw [← Nat.not_even_iff_odd]
      intro heven
      have hparity := (Nat.even_sub (by omega : 1 ≤ q)).mp heven
      exact Nat.not_even_one (hparity.mp hq_even)
    have hgcd : Nat.gcd (q - 1) 2 = 1 :=
      Nat.coprime_iff_gcd_eq_one.mp hq_sub_one_odd.coprime_two_right
    rw [hgcd]
    simp only [Nat.div_one]
    have hcop : Nat.Coprime (q - 1) ((q - 1) + 2) :=
      (Nat.coprime_self_add_right).mpr hq_sub_one_odd.coprime_two_right
    convert hcop using 1
    all_goals omega
  · have hq_odd : Odd q := Nat.not_even_iff_odd.mp hq_even
    have htwo_dvd : 2 ∣ q - 1 := by
      rcases hq_odd with ⟨k, hk⟩
      use k
      omega
    have hgcd : Nat.gcd (q - 1) 2 = 2 :=
      Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
        (Nat.dvd_gcd htwo_dvd (dvd_refl 2))
    rcases hq_odd with ⟨k, hk⟩
    rw [hgcd]
    have hsub : q - 1 = 2 * k := by omega
    have hadd : q + 1 = 2 * (k + 1) := by omega
    rw [hsub, hadd]
    rw [Nat.mul_div_cancel_left k (by omega),
      Nat.mul_div_cancel_left (k + 1) (by omega)]
    exact (Nat.coprime_self_add_right).mpr (Nat.coprime_one_right k)

end Dickson
end CFSG.Glauberman


end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonSylow.lean (292 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Sylow subgroups of PSL(2,q)

This module isolates the cardinality and upper-unitriangular calculation used
to identify Sylow subgroups in Dickson's classification.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups

universe u

/-- The field exponent in Huppert II.8.27 is nonzero. -/
theorem huppert_II_8_27_field_exponent_ne_zero
    {F : Type u} [Field F] [Finite F] {p f : ℕ}
    (hFcard : Nat.card F = p ^ f) :
    f ≠ 0 := by
  intro hf
  subst f
  have hcard : Nat.card F = 1 := by
    simpa using hFcard
  exact (Nat.ne_of_gt (Finite.one_lt_card (α := F))) hcard

/-- Huppert II.8.2(a): every Sylow `p`-subgroup of `PSL(2,p^f)` is
isomorphic to the additive group of the defining field. -/
theorem huppert_II_8_2_a_sylow_equiv_additive
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f)
    (Q : Sylow p (PSL2MatrixGroup F)) :
    Nonempty (Multiplicative F ≃* Q) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have : CharP F p :=
    charP_of_card_eq_prime_pow (by simpa using hFcard)
  have hf_ne_zero : f ≠ 0 :=
    huppert_II_8_27_field_exponent_ne_zero hFcard
  have hcard_roots :
        Nat.card (rootsOfUnity 2 F) =
          Nat.gcd (Nat.card F - 1) 2 := by
      let e :=
        Equiv.Set.image ((↑) : Fˣ → F) (rootsOfUnity 2 F : Set Fˣ)
          Units.val_injective
      have he :
          Nat.card (rootsOfUnity 2 F) =
            Nat.card (((↑) : Fˣ → F) '' (rootsOfUnity 2 F : Set Fˣ)) :=
        Nat.card_congr e
      rw [Units.val_set_image_rootsOfUnity_two] at he
      by_cases hp_two : p = 2
      · have htwo : (2 : F) = 0 := by
          subst p
          exact CharP.cast_eq_zero F 2
        have hneg_one : (-1 : F) = 1 := by
          apply (neg_eq_iff_add_eq_zero).2
          have hone_add_one : (1 : F) + 1 = 0 := by
            rw [show (1 : F) + 1 = 2 by norm_num, htwo]
          exact hone_add_one
        have hleft : Nat.card (rootsOfUnity 2 F) = 1 := by
          simpa [hneg_one] using he
        have hq_even : Even (Nat.card F) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hf_ne_zero
          rw [hFcard, hp_two, hk, pow_succ]
          use 2 ^ k
          ring
        have hq_sub_one_odd : Odd (Nat.card F - 1) := by
          rw [← Nat.not_even_iff_odd]
          intro heven
          have hparity :=
            (Nat.even_sub (show 1 ≤ Nat.card F from (Finite.one_lt_card (α := F)).le)).mp
              heven
          exact Nat.not_even_one (hparity.mp hq_even)
        have hgcd : Nat.gcd (Nat.card F - 1) 2 = 1 :=
          Nat.coprime_iff_gcd_eq_one.mp hq_sub_one_odd.coprime_two_right
        rw [hleft, hgcd]
      · have hring_char_ne_two : ringChar F ≠ 2 := by
          rw [ringChar.eq F p]
          exact hp_two
        have hneg_one : (-1 : F) ≠ 1 :=
          Ring.neg_one_ne_one_of_char_ne_two hring_char_ne_two
        have hleft : Nat.card (rootsOfUnity 2 F) = 2 := by
          simpa [hneg_one, Ne.symm hneg_one] using he
        have hq_odd : Odd (Nat.card F) := by
          rw [hFcard]
          exact ((Fact.out : p.Prime).odd_of_ne_two hp_two).pow
        have htwo_dvd : 2 ∣ Nat.card F - 1 := by
          rcases hq_odd with ⟨k, hk⟩
          use k
          omega
        have hgcd : Nat.gcd (Nat.card F - 1) 2 = 2 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
            (Nat.dvd_gcd htwo_dvd (dvd_refl 2))
        rw [hleft, hgcd]
  have hcard_psl :
      Nat.card (PSL2MatrixGroup F) * Nat.gcd (Nat.card F - 1) 2 =
        Nat.card F * (Nat.card F ^ 2 - 1) := by
    have hcard_sl :
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
          Nat.card F * (Nat.card F ^ 2 - 1) := by
      have hdet_range_top :
          (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)).range = ⊤ := by
        ext u
        constructor
        · intro _
          simp
        · intro _
          let diagonalGL : GL (Fin 2) F :=
            Matrix.GeneralLinearGroup.mkOfDetNeZero
              (Matrix.diagonal ![(u : F), 1]) (by
                simp [Matrix.det_diagonal, Fin.prod_univ_two])
          refine ⟨diagonalGL, ?_⟩
          ext
          simp [diagonalGL, Matrix.det_diagonal, Fin.prod_univ_two]
      have hGL :
          Nat.card (GL (Fin 2) F) =
            (Nat.card F ^ 2 - 1) * (Nat.card F ^ 2 - Nat.card F) := by
        simpa [Fin.prod_univ_two] using
          (Matrix.card_GL_field (𝔽 := F) 2)
      let detHom :=
        Matrix.GeneralLinearGroup.det (n := Fin 2) (R := F)
      have hRange :
          Nat.card detHom.range = Nat.card F - 1 := by
        rw [hdet_range_top]
        simpa using (Fintype.card_units (α := F))
      have hmul :
          Nat.card detHom.range * Nat.card detHom.ker =
            Nat.card (GL (Fin 2) F) := by
        rw [← Subgroup.index_ker detHom]
        exact detHom.ker.index_mul_card
      have hker :
          Nat.card detHom.ker =
            Nat.card F * (Nat.card F ^ 2 - 1) := by
        have hq : 1 < Nat.card F := Finite.one_lt_card
        have hdiff :
            Nat.card F ^ 2 - Nat.card F =
              Nat.card F * (Nat.card F - 1) := by
          rw [pow_two]
          calc
            Nat.card F * Nat.card F - Nat.card F =
                Nat.card F * Nat.card F - Nat.card F * 1 := by simp
            _ = Nat.card F * (Nat.card F - 1) :=
              (Nat.mul_sub_left_distrib _ _ _).symm
        have hcancel :
            (Nat.card F - 1) * Nat.card detHom.ker =
              (Nat.card F - 1) *
                (Nat.card F * (Nat.card F ^ 2 - 1)) := by
          calc
            (Nat.card F - 1) * Nat.card detHom.ker =
                Nat.card (GL (Fin 2) F) := by
              rw [hRange] at hmul
              exact hmul
            _ = (Nat.card F ^ 2 - 1) *
                (Nat.card F ^ 2 - Nat.card F) := hGL
            _ = (Nat.card F - 1) *
                (Nat.card F * (Nat.card F ^ 2 - 1)) := by
              rw [hdiff]
              ring
        exact Nat.eq_of_mul_eq_mul_left
          (Nat.sub_pos_iff_lt.mpr (Finite.one_lt_card (α := F))) hcancel
      calc
        Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) =
            Nat.card detHom.ker := by
          let slEquivDetKer :
              Matrix.SpecialLinearGroup (Fin 2) F ≃ detHom.ker := by
            refine Equiv.ofBijective
              (fun A => ⟨Matrix.SpecialLinearGroup.toGL A, by
                exact Matrix.SpecialLinearGroup.coeToGL_det A⟩) ?_
            constructor
            · intro A B h
              apply Matrix.SpecialLinearGroup.toGL_injective
              exact congrArg Subtype.val h
            · intro A
              refine ⟨⟨(A : GL (Fin 2) F), ?_⟩, ?_⟩
              · have hmem := A.property
                change
                  Matrix.GeneralLinearGroup.det
                    (A : GL (Fin 2) F) = 1 at hmem
                exact Units.ext_iff.mp hmem
              · apply Subtype.ext
                apply Matrix.GeneralLinearGroup.ext
                intro i j
                rfl
          exact Nat.card_congr slEquivDetKer
        _ = Nat.card F * (Nat.card F ^ 2 - 1) := hker

    have hcard_center :
        Nat.card
            (Subgroup.center
              (Matrix.SpecialLinearGroup (Fin 2) F)) =
          Nat.gcd (Nat.card F - 1) 2 := by
      rw [Nat.card_congr
        (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
          (R := F) (n := Fin 2) 0).toEquiv]
      simpa using hcard_roots
    calc
      Nat.card (PSL2MatrixGroup F) *
          Nat.gcd (Nat.card F - 1) 2 =
          Nat.card (PSL2MatrixGroup F) *
            Nat.card
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F)) := by
            rw [hcard_center]
      _ = Nat.card (Matrix.SpecialLinearGroup (Fin 2) F) :=
        (Subgroup.card_eq_card_quotient_mul_card_subgroup
          (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) F))).symm
      _ = Nat.card F * (Nat.card F ^ 2 - 1) := hcard_sl
  let unipotent : AddChar F (PSL2MatrixGroup F) :=
    projectiveUnipotentAddChar F
  have h_unipotent_injective : Function.Injective unipotent :=
    projectiveUnipotentAddChar_injective F
  let U : Subgroup (PSL2MatrixGroup F) := unipotent.toMonoidHom.range
  have hUcard : Nat.card U = Nat.card F := by
    let e : Multiplicative F ≃ U :=
      Equiv.ofInjective unipotent.toMonoidHom h_unipotent_injective
    exact Nat.card_congr e.symm
  have hU_isPGroup : IsPGroup p U := by
    apply IsPGroup.of_card
    rw [hUcard, hFcard]
  have hU_index_not_dvd : ¬ p ∣ U.index := by
    have hindex_card : U.index * Nat.card U = Nat.card (PSL2MatrixGroup F) :=
      U.index_mul_card
    have hindex_gcd :
        U.index * Nat.gcd (Nat.card F - 1) 2 = Nat.card F ^ 2 - 1 := by
      have hmul :
          Nat.card F * (U.index * Nat.gcd (Nat.card F - 1) 2) =
            Nat.card F * (Nat.card F ^ 2 - 1) := by
        calc
          Nat.card F * (U.index * Nat.gcd (Nat.card F - 1) 2) =
              (U.index * Nat.card U) * Nat.gcd (Nat.card F - 1) 2 := by
                rw [hUcard]
                ring
          _ = Nat.card (PSL2MatrixGroup F) *
                Nat.gcd (Nat.card F - 1) 2 := by rw [hindex_card]
          _ = Nat.card F * (Nat.card F ^ 2 - 1) := hcard_psl
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
    intro hp_index
    have hp_bad : p ∣ Nat.card F ^ 2 - 1 := by
      rw [← hindex_gcd]
      exact dvd_mul_of_dvd_left hp_index _
    have hf_ne_zero : f ≠ 0 :=
      huppert_II_8_27_field_exponent_ne_zero hFcard
    have hp_card : p ∣ Nat.card F := by
      rw [hFcard]
      exact dvd_pow_self p hf_ne_zero
    have hp_sq : p ∣ Nat.card F ^ 2 := dvd_pow hp_card (by norm_num)
    have hp_one : p ∣ 1 := by
      have h := Nat.dvd_sub hp_sq hp_bad
      have hpos : 0 < Nat.card F ^ 2 := pow_pos Nat.card_pos 2
      have hsub : Nat.card F ^ 2 - (Nat.card F ^ 2 - 1) = 1 := by omega
      rw [hsub] at h
      exact h
    exact (Fact.out : p.Prime).not_dvd_one hp_one
  let ambientSylow : Sylow p (PSL2MatrixGroup F) :=
    hU_isPGroup.toSylow hU_index_not_dvd
  let eU : Multiplicative F ≃* U :=
    MulEquiv.ofBijective unipotent.toMonoidHom.rangeRestrict
      ⟨by
        intro a b hab
        exact h_unipotent_injective (congrArg Subtype.val hab),
        MonoidHom.rangeRestrict_surjective _⟩
  have hAmbient : (ambientSylow : Subgroup (PSL2MatrixGroup F)) = U := rfl
  let eAmbient : Multiplicative F ≃* ambientSylow :=
    eU.trans (MulEquiv.subgroupCongr hAmbient.symm)
  obtain ⟨g, hg⟩ :=
    MulAction.exists_smul_eq
      (α := Sylow p (PSL2MatrixGroup F))
      (PSL2MatrixGroup F) ambientSylow Q
  let eConj : ambientSylow ≃*
      (g • ambientSylow : Sylow p (PSL2MatrixGroup F)) :=
    (MulAut.conj g).subgroupMap ambientSylow
  rw [hg] at eConj
  exact ⟨eAmbient.trans eConj⟩

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonSplitTorus.lean (590 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Split tori in PSL(2,q)

This module isolates Huppert II.8.3 and its concrete diagonal/antidiagonal
matrix calculations from the rest of Dickson's classification.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open BenderSuzuki.External
open scoped Pointwise
open scoped LinearAlgebra.Projectivization

universe u v


/-- Huppert II.8.3(a,c), retaining the Weyl reflection and its inversion
action on the standard split torus. -/
theorem huppert_II_8_3_split_torus_reflection_data
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) :
    ∃ U : Subgroup (PSL2MatrixGroup F),
      ∃ w : PSL2MatrixGroup F,
      IsCyclic U ∧
      Nat.card U =
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      w ∈ Subgroup.normalizer (U : Set (PSL2MatrixGroup F)) ∧
      w ∉ U ∧
      w * w = 1 ∧
      (∀ t : PSL2MatrixGroup F, t ∈ U → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (U ⊔ Subgroup.zpowers w :
        Subgroup (PSL2MatrixGroup F)) = 2 * Nat.card U ∧
      ∀ R : Subgroup (PSL2MatrixGroup F), R ≤ U → R ≠ ⊥ →
        Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
          U ⊔ Subgroup.zpowers w := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have : CharP F p :=
    charP_of_card_eq_prime_pow (by simpa using hFcard)
  have hf_ne_zero : f ≠ 0 :=
    huppert_II_8_27_field_exponent_ne_zero hFcard
  have hcard_roots :
        Nat.card (rootsOfUnity 2 F) =
          Nat.gcd (Nat.card F - 1) 2 := by
      let e :=
        Equiv.Set.image ((↑) : Fˣ → F) (rootsOfUnity 2 F : Set Fˣ)
          Units.val_injective
      have he :
          Nat.card (rootsOfUnity 2 F) =
            Nat.card (((↑) : Fˣ → F) '' (rootsOfUnity 2 F : Set Fˣ)) :=
        Nat.card_congr e
      rw [Units.val_set_image_rootsOfUnity_two] at he
      by_cases hp_two : p = 2
      · have htwo : (2 : F) = 0 := by
          subst p
          exact CharP.cast_eq_zero F 2
        have hneg_one : (-1 : F) = 1 := by
          apply (neg_eq_iff_add_eq_zero).2
          have hone_add_one : (1 : F) + 1 = 0 := by
            rw [show (1 : F) + 1 = 2 by norm_num, htwo]
          exact hone_add_one
        have hleft : Nat.card (rootsOfUnity 2 F) = 1 := by
          simpa [hneg_one] using he
        have hq_even : Even (Nat.card F) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hf_ne_zero
          rw [hFcard, hp_two, hk, pow_succ]
          use 2 ^ k
          ring
        have hq_sub_one_odd : Odd (Nat.card F - 1) := by
          rw [← Nat.not_even_iff_odd]
          intro heven
          have hparity :=
            (Nat.even_sub (show 1 ≤ Nat.card F from (Finite.one_lt_card (α := F)).le)).mp
              heven
          exact Nat.not_even_one (hparity.mp hq_even)
        have hgcd : Nat.gcd (Nat.card F - 1) 2 = 1 :=
          Nat.coprime_iff_gcd_eq_one.mp hq_sub_one_odd.coprime_two_right
        rw [hleft, hgcd]
      · have hring_char_ne_two : ringChar F ≠ 2 := by
          rw [ringChar.eq F p]
          exact hp_two
        have hneg_one : (-1 : F) ≠ 1 :=
          Ring.neg_one_ne_one_of_char_ne_two hring_char_ne_two
        have hleft : Nat.card (rootsOfUnity 2 F) = 2 := by
          simpa [hneg_one, Ne.symm hneg_one] using he
        have hq_odd : Odd (Nat.card F) := by
          rw [hFcard]
          exact ((Fact.out : p.Prime).odd_of_ne_two hp_two).pow
        have htwo_dvd : 2 ∣ Nat.card F - 1 := by
          rcases hq_odd with ⟨k, hk⟩
          use k
          omega
        have hgcd : Nat.gcd (Nat.card F - 1) 2 = 2 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
            (Nat.dvd_gcd htwo_dvd (dvd_refl 2))
        rw [hleft, hgcd]
  let splitTorusSL : Fˣ →* Matrix.SpecialLinearGroup (Fin 2) F :=
    splitTorusSLHom F
  let splitTorus : Fˣ →* PSL2MatrixGroup F :=
    (QuotientGroup.mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).comp splitTorusSL
  have hsplit_mem_ker_iff (a : Fˣ) :
      a ∈ splitTorus.ker ↔ a ∈ rootsOfUnity 2 F := by
    rw [MonoidHom.mem_ker, mem_rootsOfUnity]
    constructor
    · intro ha
      have hcenter :
          splitTorusSL a ∈
            Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
        (QuotientGroup.eq_one_iff (splitTorusSL a)).mp ha
      have hscalar :=
        Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hcenter (0 : Fin 2)
      have ha_inv_val := congrFun (congrFun hscalar (1 : Fin 2)) (1 : Fin 2)
      have ha_inv : a = a⁻¹ := by
        apply Units.ext
        simpa [splitTorusSL] using ha_inv_val
      simpa [pow_two] using (eq_inv_iff_mul_eq_one.mp ha_inv)
    · intro ha
      apply (QuotientGroup.eq_one_iff (splitTorusSL a)).mpr
      rw [Matrix.SpecialLinearGroup.mem_center_iff]
      refine ⟨(a : F), ?_, ?_⟩
      · simpa using congrArg Units.val ha
      · have ha_inv : a = a⁻¹ :=
          eq_inv_iff_mul_eq_one.mpr (by simpa [pow_two] using ha)
        have ha_inv_val : (a : F) = (a⁻¹ : F) := by
          simpa using congrArg Units.val ha_inv
        simpa [splitTorusSL] using
          splitTorusSLHom_eq_scalar_of_val_eq_inv a ha_inv_val
  have hsplit_ker_eq : splitTorus.ker = rootsOfUnity 2 F := by
    ext a
    exact hsplit_mem_ker_iff a
  have hsplit_ker_card :
      Nat.card splitTorus.ker = Nat.gcd (Nat.card F - 1) 2 := by
    rw [hsplit_ker_eq, hcard_roots]
  have hsplit_range_mul :
      Nat.card splitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
        Nat.card F - 1 := by
    calc
      Nat.card splitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
          splitTorus.ker.index * Nat.card splitTorus.ker := by
        rw [Subgroup.index_ker, hsplit_ker_card]
      _ = Nat.card Fˣ := splitTorus.ker.index_mul_card
      _ = Nat.card F - 1 := by
        simpa [Nat.card_eq_fintype_card] using (Fintype.card_units (α := F))
  have hsplit_range_card :
      Nat.card splitTorus.range =
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
    apply Nat.eq_div_of_mul_eq_left
    · rw [← hcard_roots]
      exact Nat.ne_of_gt Nat.card_pos
    · exact hsplit_range_mul
  have hsplit_range_cyclic : IsCyclic splitTorus.range := by
    have hUnitsCyclic : IsCyclic Fˣ := by
      let : IsCyclic (⊤ : Subgroup Fˣ) := isCyclic_subgroup_units ⊤
      exact isCyclic_of_surjective
        ((⊤ : Subgroup Fˣ).subtype) (by
          intro a
          exact ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩)
    let : IsCyclic Fˣ := hUnitsCyclic
    exact isCyclic_of_surjective splitTorus.rangeRestrict
      splitTorus.rangeRestrict_surjective
  let qSL : Matrix.SpecialLinearGroup (Fin 2) F →* PSL2MatrixGroup F :=
    QuotientGroup.mk' (Subgroup.center
      (Matrix.SpecialLinearGroup (Fin 2) F))
  let splitWeylSL : Matrix.SpecialLinearGroup (Fin 2) F :=
    standardSplitWeylSL F
  let splitWeyl : PSL2MatrixGroup F := qSL splitWeylSL
  have hsplitWeylSL_conj (a : Fˣ) :
      splitWeylSL * splitTorusSL a * splitWeylSL⁻¹ =
        splitTorusSL a⁻¹ := by
    simpa [splitWeylSL, splitTorusSL] using standardSplitWeylSL_conj a
  have hsplitWeylSL_sq_center :
      splitWeylSL * splitWeylSL ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
    simpa [splitWeylSL] using standardSplitWeylSL_sq_mem_center F
  have hsplitWeyl_sq : splitWeyl * splitWeyl = 1 := by
    change qSL splitWeylSL * qSL splitWeylSL = 1
    rw [← map_mul]
    change QuotientGroup.mk (splitWeylSL * splitWeylSL) =
      QuotientGroup.mk 1
    apply Quotient.sound
    change QuotientGroup.leftRel
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
        (splitWeylSL * splitWeylSL) 1
    rw [QuotientGroup.leftRel_eq]
    simpa using
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)).inv_mem
        hsplitWeylSL_sq_center
  have hsplitWeyl_inv : splitWeyl⁻¹ = splitWeyl := by
    calc
      splitWeyl⁻¹ = splitWeyl⁻¹ * 1 := (mul_one _).symm
      _ = splitWeyl⁻¹ * (splitWeyl * splitWeyl) := by
        rw [hsplitWeyl_sq]
      _ = splitWeyl := by
        rw [← mul_assoc]
        simp
  have hsplitWeyl_conj (a : Fˣ) :
      splitWeyl * splitTorus a * splitWeyl⁻¹ =
        splitTorus a⁻¹ := by
    have hqWsq : qSL (splitWeylSL * splitWeylSL) = 1 := by
      change QuotientGroup.mk (splitWeylSL * splitWeylSL) =
        QuotientGroup.mk 1
      apply Quotient.sound
      change QuotientGroup.leftRel
        (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
          (splitWeylSL * splitWeylSL) 1
      rw [QuotientGroup.leftRel_eq]
      simpa using
        (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)).inv_mem
          hsplitWeylSL_sq_center
    have hsource :
        splitWeylSL * splitTorusSL a * splitWeylSL =
          (splitWeylSL * splitTorusSL a * splitWeylSL⁻¹) *
            (splitWeylSL * splitWeylSL) := by
      group
    rw [hsplitWeyl_inv]
    change qSL splitWeylSL * qSL (splitTorusSL a) *
        qSL splitWeylSL = qSL (splitTorusSL a⁻¹)
    calc
      qSL splitWeylSL * qSL (splitTorusSL a) *
          qSL splitWeylSL =
          qSL (splitWeylSL * splitTorusSL a * splitWeylSL) := by
            rw [map_mul, map_mul]
      _ = qSL ((splitWeylSL * splitTorusSL a * splitWeylSL⁻¹) *
            (splitWeylSL * splitWeylSL)) :=
        congrArg qSL hsource
      _ = qSL (splitTorusSL a⁻¹ *
            (splitWeylSL * splitWeylSL)) := by
        rw [hsplitWeylSL_conj]
      _ = qSL (splitTorusSL a⁻¹) *
            qSL (splitWeylSL * splitWeylSL) := by rw [map_mul]
      _ = qSL (splitTorusSL a⁻¹) := by rw [hqWsq, mul_one]
  have hsplitWeyl_not_mem : splitWeyl ∉ splitTorus.range := by
    rintro ⟨a, ha⟩
    change qSL (splitTorusSL a) = qSL splitWeylSL at ha
    rcases (QuotientGroup.mk'_eq_mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).mp ha with
      ⟨z, hz, hzeq⟩
    have hscalar :=
      Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center
        hz (0 : Fin 2)
    have hmat := congrArg Subtype.val hzeq
    change (splitTorusSL a : Matrix (Fin 2) (Fin 2) F) *
        (z : Matrix (Fin 2) (Fin 2) F) =
      (splitWeylSL : Matrix (Fin 2) (Fin 2) F) at hmat
    rw [← hscalar] at hmat
    have h01 := congrFun (congrFun hmat (0 : Fin 2)) (1 : Fin 2)
    have hneg_one_zero : (-1 : F) = 0 := by
      simpa [splitTorusSL, splitWeylSL, Matrix.mul_apply] using h01.symm
    exact one_ne_zero (neg_eq_zero.mp hneg_one_zero)
  have hsplitWeyl_mem_normalizer :
      splitWeyl ∈
        Subgroup.normalizer (splitTorus.range : Set (PSL2MatrixGroup F)) := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨a⁻¹, (hsplitWeyl_conj a).symm⟩
    · rintro ⟨a, ha⟩
      refine ⟨a⁻¹, ?_⟩
      calc
        splitTorus a⁻¹ =
            splitWeyl⁻¹ *
              (splitWeyl * splitTorus a⁻¹ * splitWeyl⁻¹) *
                splitWeyl := by group
        _ = splitWeyl⁻¹ * splitTorus a * splitWeyl := by
          rw [hsplitWeyl_conj]
          group
        _ = y := by rw [ha]; group
  have hreflection_candidate_data
      (T : Subgroup (PSL2MatrixGroup F)) (w : PSL2MatrixGroup F)
      (hw_normalizer : w ∈ Subgroup.normalizer (T : Set _))
      (hw_sq : w * w = 1) (hw_not_mem : w ∉ T) :
      Nat.card (Subgroup.zpowers w) = 2 ∧
        Disjoint T (Subgroup.zpowers w) ∧
        Nat.card (T ⊔ (Subgroup.zpowers w : Subgroup (PSL2MatrixGroup F)) : Subgroup (PSL2MatrixGroup F)) = 2 * Nat.card T := by
    let Z : Subgroup (PSL2MatrixGroup F) := Subgroup.zpowers w
    have hw_ne_one : w ≠ 1 := by
      intro hw_one
      apply hw_not_mem
      rw [hw_one]
      exact Subgroup.one_mem T
    have hw_zpowers_card : Nat.card Z = 2 := by
      change Nat.card (Subgroup.zpowers w) = 2
      rw [Nat.card_zpowers]
      have hw_pow : w ^ 2 = 1 := by
        simpa [pow_two] using hw_sq
      have hord_dvd : orderOf w ∣ 2 :=
        orderOf_dvd_of_pow_eq_one hw_pow
      rcases (Nat.dvd_prime Nat.prime_two).mp hord_dvd with hord | hord
      · exact False.elim (hw_ne_one (orderOf_eq_one_iff.mp hord))
      · exact hord
    have hdisjoint : Disjoint T Z := by
      let R : Subgroup Z := T.comap Z.subtype
      let : Fact (Nat.card Z).Prime := ⟨by
        rw [show Nat.card Z = 2 by exact hw_zpowers_card]
        exact Nat.prime_two⟩
      rcases R.eq_bot_or_eq_top_of_prime_card with hR | hR
      · rw [disjoint_iff, eq_bot_iff]
        intro x hx
        have hxR : (⟨x, hx.2⟩ : Z) ∈ R := hx.1
        rw [hR] at hxR
        have hxone : (⟨x, hx.2⟩ : Z) = 1 := by simpa using hxR
        exact congrArg Subtype.val hxone
      · exfalso
        apply hw_not_mem
        have hwR : (⟨w, Subgroup.mem_zpowers w⟩ : Z) ∈ R := by
          rw [hR]
          simp
        exact hwR
    let D : Subgroup (PSL2MatrixGroup F) := T ⊔ Z
    have hD_le_normalizer : D ≤ Subgroup.normalizer (T : Set _) := by
      apply sup_le Subgroup.le_normalizer
      exact Subgroup.zpowers_le.2 hw_normalizer
    let TD : Subgroup D := T.subgroupOf D
    let ZD : Subgroup D := Z.subgroupOf D
    let : TD.Normal := by
      change (T.subgroupOf D).Normal
      exact Subgroup.normal_subgroupOf_of_le_normalizer hD_le_normalizer
    have hTDZD : Disjoint TD ZD := by
      rw [disjoint_iff, eq_bot_iff]
      intro x hx
      have hxAmbient : (x : PSL2MatrixGroup F) ∈ T ⊓ Z := by
        change (x : PSL2MatrixGroup F) ∈ T ∧ (x : PSL2MatrixGroup F) ∈ Z
        exact ⟨hx.1, hx.2⟩
      have hxone : (x : PSL2MatrixGroup F) = 1 := by
        rw [hdisjoint.eq_bot] at hxAmbient
        simpa using hxAmbient
      apply Subtype.ext
      exact hxone
    have hsup : TD ⊔ ZD = ⊤ := by
      change T.subgroupOf D ⊔ Z.subgroupOf D = ⊤
      rw [← Subgroup.subgroupOf_sup (show T ≤ D from le_sup_left)
        (show Z ≤ D from le_sup_right)]
      exact Subgroup.subgroupOf_self D
    have hZD_le_normalizer : ZD ≤ Subgroup.normalizer (TD : Set D) := by
      rw [Subgroup.normalizer_eq_top TD]
      exact le_top
    have hmul : (ZD : Set D) * (TD : Set D) = Set.univ := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right ZD TD
        hZD_le_normalizer, sup_comm, hsup]
      rfl
    have hcomp : ZD.IsComplement' TD :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hTDZD.symm hmul
    have hZDcard : Nat.card ZD = Nat.card Z :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show Z ≤ D from le_sup_right)).toEquiv
    have hTDcard : Nat.card TD = Nat.card T :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show T ≤ D from le_sup_left)).toEquiv
    refine ⟨hw_zpowers_card, hdisjoint, ?_⟩
    calc
      Nat.card (T ⊔ Z : Subgroup (PSL2MatrixGroup F)) = Nat.card D := rfl
      _ = Nat.card ZD * Nat.card TD := hcomp.card_mul_card.symm
      _ = 2 * Nat.card T := by
        rw [hZDcard, hTDcard, hw_zpowers_card]
  let splitWeylZ : Subgroup (PSL2MatrixGroup F) := Subgroup.zpowers splitWeyl
  rcases hreflection_candidate_data splitTorus.range splitWeyl
      hsplitWeyl_mem_normalizer hsplitWeyl_sq hsplitWeyl_not_mem with
    ⟨hsplitWeyl_zpowers_card, hsplit_torus_zpowers_disjoint,
      hsplitCandidate_card_raw⟩
  have hsplitCandidate_card :
      Nat.card (splitTorus.range ⊔ splitWeylZ : Subgroup (PSL2MatrixGroup F)) =
        2 * ((Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) := by
    have hraw :
        Nat.card (splitTorus.range ⊔ splitWeylZ : Subgroup (PSL2MatrixGroup F)) =
          2 * Nat.card splitTorus.range := by
      simpa [splitWeylZ] using hsplitCandidate_card_raw
    rw [hsplit_range_card] at hraw
    exact hraw
  have hsplit_normalizer_sub_candidate
      (R : Subgroup (PSL2MatrixGroup F))
      (hR_le : R ≤ splitTorus.range) (hR_ne : R ≠ ⊥) :
      Subgroup.normalizer (R : Set _) ≤
        splitTorus.range ⊔ splitWeylZ := by
    obtain ⟨r, hr_ne_one⟩ :=
      Subgroup.ne_bot_iff_exists_ne_one.mp hR_ne
    rcases hR_le r.property with ⟨a, ha⟩
    have ha_not_ker : a ∉ splitTorus.ker := by
      intro hak
      apply hr_ne_one
      apply Subtype.ext
      change (r : PSL2MatrixGroup F) = 1
      rw [← ha]
      exact hak
    have ha_ne_inv : (a : F) ≠ (a⁻¹ : F) := by
      intro hai
      apply ha_not_ker
      apply (hsplit_mem_ker_iff a).2
      rw [mem_rootsOfUnity]
      have haiU : a = a⁻¹ := by
        apply Units.ext
        simpa using hai
      simpa [pow_two] using (eq_inv_iff_mul_eq_one.mp haiU)
    intro g
    refine QuotientGroup.induction_on g ?_
    intro A hA_normalizes
    have hr_conj_R :
        qSL A * (r : PSL2MatrixGroup F) * (qSL A)⁻¹ ∈ R :=
      (Subgroup.mem_normalizer_iff.mp hA_normalizes
        (r : PSL2MatrixGroup F)).mp r.property
    rcases hR_le hr_conj_R with ⟨b, hb⟩
    have hq :
        qSL (splitTorusSL b) = qSL (A * splitTorusSL a * A⁻¹) := by
      simpa [splitTorus, qSL, ← ha] using hb
    rcases (QuotientGroup.mk'_eq_mk' (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).mp hq with
      ⟨z, hz, hzeq⟩
    have hzeqA :
        splitTorusSL b * z * A = A * splitTorusSL a := by
      calc
        splitTorusSL b * z * A =
            (A * splitTorusSL a * A⁻¹) * A := by rw [hzeq]
        _ = A * splitTorusSL a := by group
    have hscalar :=
      Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center
        hz (0 : Fin 2)
    have hmat := congrArg Subtype.val hzeqA
    change (!![(b : F), 0; 0, (b⁻¹ : F)] :
          Matrix (Fin 2) (Fin 2) F) *
        (z : Matrix (Fin 2) (Fin 2) F) *
          (A : Matrix (Fin 2) (Fin 2) F) =
      (A : Matrix (Fin 2) (Fin 2) F) *
        !![(a : F), 0; 0, (a⁻¹ : F)] at hmat
    rw [← hscalar] at hmat
    rcases split_matrix_diag_or_antidiag A a b
        ((z : Matrix (Fin 2) (Fin 2) F) 0 0)
        ha_ne_inv hmat with hdiag | hanti
    · rcases hdiag with ⟨h01, h10⟩
      obtain ⟨u, hAeq⟩ :=
        eq_splitTorusSLHom_of_offDiagonal_eq_zero A h01 h10
      have hAeq : A = splitTorusSL u := by
        simpa [splitTorusSL] using hAeq
      rw [hAeq]
      exact (show splitTorus.range ≤
        splitTorus.range ⊔ splitWeylZ from le_sup_left)
          ⟨u, rfl⟩
    · rcases hanti with ⟨h00, h11⟩
      obtain ⟨u, hAeq⟩ :=
        eq_standardSplitWeylSL_mul_splitTorusSLHom_of_diagonal_eq_zero
          A h00 h11
      have hAeq : A = splitWeylSL * splitTorusSL u := by
        simpa [splitWeylSL, splitTorusSL] using hAeq
      have hw :
          splitWeyl ∈
            splitTorus.range ⊔ splitWeylZ :=
        (show splitWeylZ ≤
          splitTorus.range ⊔ splitWeylZ from le_sup_right)
            (Subgroup.mem_zpowers splitWeyl)
      have hu :
          splitTorus u ∈
            splitTorus.range ⊔ splitWeylZ :=
        (show splitTorus.range ≤
          splitTorus.range ⊔ splitWeylZ from le_sup_left)
            ⟨u, rfl⟩
      change qSL A ∈ splitTorus.range ⊔ splitWeylZ
      rw [hAeq, map_mul]
      exact (splitTorus.range ⊔ splitWeylZ).mul_mem hw hu
  have hsplit_normalizer_eq_candidate
      (R : Subgroup (PSL2MatrixGroup F))
      (hR_le : R ≤ splitTorus.range) (hR_ne : R ≠ ⊥) :
      Subgroup.normalizer (R : Set _) =
        splitTorus.range ⊔ splitWeylZ := by
    apply le_antisymm
    · exact hsplit_normalizer_sub_candidate R hR_le hR_ne
    · apply sup_le
      · intro t ht
        have hsplit_comm {x y : PSL2MatrixGroup F}
            (hx : x ∈ splitTorus.range)
            (hy : y ∈ splitTorus.range) : Commute x y := by
          rcases hx with ⟨a, rfl⟩
          rcases hy with ⟨b, rfl⟩
          change splitTorus a * splitTorus b =
            splitTorus b * splitTorus a
          simp only [← map_mul]
          rw [mul_comm]
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          have hcomm := hsplit_comm ht (hR_le hy)
          simpa [hcomm.eq, mul_assoc] using hy
        · intro hy
          have hy' : y = t⁻¹ * (t * y * t⁻¹) * t := by
            simp [mul_assoc]
          have hconjR : t * y * t⁻¹ ∈ R := hy
          have hcomm := hsplit_comm
            (splitTorus.range.inv_mem ht) (hR_le hconjR)
          have hfixed :
              t⁻¹ * (t * y * t⁻¹) * t = t * y * t⁻¹ := by
            calc
              t⁻¹ * (t * y * t⁻¹) * t =
                  (t * y * t⁻¹) * t⁻¹ * t := by rw [hcomm.eq]
              _ = t * y * t⁻¹ := by group
          rw [hy', hfixed]
          exact hconjR
      · apply Subgroup.zpowers_le.2
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          rcases hR_le hy with ⟨a, ha⟩
          have hy_inv : y⁻¹ ∈ R := R.inv_mem hy
          have hconj :
              splitWeyl * y * splitWeyl⁻¹ = y⁻¹ := by
            rw [← ha]
            simpa using hsplitWeyl_conj a
          rw [hconj]
          exact hy_inv
        · intro hy
          have hyT :
              splitWeyl * y * splitWeyl⁻¹ ∈ splitTorus.range :=
            hR_le hy
          rcases hyT with ⟨a, ha⟩
          have hrecover : y = splitTorus a⁻¹ := by
            calc
              y = splitWeyl⁻¹ *
                  (splitWeyl * y * splitWeyl⁻¹) * splitWeyl := by
                    simp [mul_assoc]
              _ = splitWeyl⁻¹ * splitTorus a * splitWeyl := by
                    rw [← ha]
              _ = splitTorus a⁻¹ := by
                calc
                  splitWeyl⁻¹ * splitTorus a * splitWeyl =
                      splitWeyl⁻¹ *
                        (splitWeyl * splitTorus a⁻¹ * splitWeyl⁻¹) *
                          splitWeyl := by rw [hsplitWeyl_conj]; simp
                  _ = splitTorus a⁻¹ := by simp [mul_assoc]
          have hy_inv :
              (splitWeyl * y * splitWeyl⁻¹)⁻¹ ∈ R := R.inv_mem hy
          rw [hrecover]
          rw [← ha] at hy_inv
          simpa using hy_inv
  refine ⟨splitTorus.range, splitWeyl, hsplit_range_cyclic,
    hsplit_range_card, hsplitWeyl_mem_normalizer, hsplitWeyl_not_mem,
    hsplitWeyl_sq, ?_, ?_, ?_⟩
  · intro t ht
    rcases ht with ⟨a, rfl⟩
    simpa using hsplitWeyl_conj a
  · simpa [splitWeylZ] using hsplitCandidate_card_raw
  · intro R hR hRne
    simpa [splitWeylZ] using
      hsplit_normalizer_eq_candidate R hR hRne

/-- Huppert II.8.3(a,c), in the normalizer-card form used in II.8.22. -/
theorem huppert_II_8_3_split_torus_normalizer_card
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) :
    ∃ U : Subgroup (PSL2MatrixGroup F),
      IsCyclic U ∧
      Nat.card U =
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      ∀ R : Subgroup (PSL2MatrixGroup F), R ≤ U → R ≠ ⊥ →
        Nat.card (Subgroup.normalizer (R : Set (PSL2MatrixGroup F))) =
          2 * Nat.card U := by
  obtain ⟨U, w, hUcyclic, hUcard, _hwN, _hwU, _hwsq, _hwinv,
      hcandidate_card, hnormalizer⟩ :=
    huppert_II_8_3_split_torus_reflection_data hFcard
  refine ⟨U, hUcyclic, hUcard, ?_⟩
  intro R hR hRne
  rw [hnormalizer R hR hRne, hcandidate_card]


end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonNonsplitTorus.lean (1494 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Nonsplit tori in PSL(2,q)

This module isolates Huppert II.8.4 and its quadratic-extension model from the
rest of Dickson's classification.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open BenderSuzuki.External
open scoped Pointwise
open scoped LinearAlgebra.Projectivization

universe u v

theorem h84_nonsplit_torus_data
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) :
    ∃ S : Subgroup (PSL2MatrixGroup F),
      IsCyclic S ∧
      Nat.card S =
        (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      Nat.card (Subgroup.normalizer (S : Set (PSL2MatrixGroup F))) =
        2 * Nat.card S ∧
      (∃ w : PSL2MatrixGroup F,
        w ∈ Subgroup.normalizer (S : Set (PSL2MatrixGroup F)) ∧
        w ∉ S ∧
        w * w = 1 ∧
        (∀ t : PSL2MatrixGroup F, t ∈ S → w * t * w⁻¹ = t⁻¹) ∧
        Nat.card (S ⊔ Subgroup.zpowers w :
          Subgroup (PSL2MatrixGroup F)) = 2 * Nat.card S ∧
        ∀ R : Subgroup (PSL2MatrixGroup F), R ≤ S → R ≠ ⊥ →
          Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
            S ⊔ Subgroup.zpowers w) ∧
      (∀ y : PSL2MatrixGroup F, y ∈ S → y ≠ 1 →
        ∀ g : PSL2MatrixGroup F,
          g * y * g⁻¹ ∈ S →
            g ∈ Subgroup.normalizer
              (S : Set (PSL2MatrixGroup F))) ∧
      ∀ A : Matrix.SpecialLinearGroup (Fin 2) F,
        Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) ^ 2 ≠ (4 : F) →
        (¬ ∃ (μ : F) (v : Fin 2 → F), v ≠ 0 ∧
          (A : Matrix (Fin 2) (Fin 2) F).mulVec v = μ • v) →
        ∃ g : PSL2MatrixGroup F,
          (QuotientGroup.mk' (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) F))) A ∈
            S.map (MulAut.conj g).toMonoidHom := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have : CharP F p :=
    charP_of_card_eq_prime_pow (by simpa using hFcard)
  have hf_ne_zero : f ≠ 0 :=
    huppert_II_8_27_field_exponent_ne_zero hFcard
  have hcard_roots :
        Nat.card (rootsOfUnity 2 F) =
          Nat.gcd (Nat.card F - 1) 2 := by
      let e :=
        Equiv.Set.image ((↑) : Fˣ → F) (rootsOfUnity 2 F : Set Fˣ)
          Units.val_injective
      have he :
          Nat.card (rootsOfUnity 2 F) =
            Nat.card (((↑) : Fˣ → F) '' (rootsOfUnity 2 F : Set Fˣ)) :=
        Nat.card_congr e
      rw [Units.val_set_image_rootsOfUnity_two] at he
      by_cases hp_two : p = 2
      · have htwo : (2 : F) = 0 := by
          subst p
          exact CharP.cast_eq_zero F 2
        have hneg_one : (-1 : F) = 1 := by
          apply (neg_eq_iff_add_eq_zero).2
          have hone_add_one : (1 : F) + 1 = 0 := by
            rw [show (1 : F) + 1 = 2 by norm_num, htwo]
          exact hone_add_one
        have hleft : Nat.card (rootsOfUnity 2 F) = 1 := by
          simpa [hneg_one] using he
        have hq_even : Even (Nat.card F) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hf_ne_zero
          rw [hFcard, hp_two, hk, pow_succ]
          use 2 ^ k
          ring
        have hq_sub_one_odd : Odd (Nat.card F - 1) := by
          rw [← Nat.not_even_iff_odd]
          intro heven
          have hparity :=
            (Nat.even_sub (show 1 ≤ Nat.card F from (Finite.one_lt_card (α := F)).le)).mp
              heven
          exact Nat.not_even_one (hparity.mp hq_even)
        have hgcd : Nat.gcd (Nat.card F - 1) 2 = 1 :=
          Nat.coprime_iff_gcd_eq_one.mp hq_sub_one_odd.coprime_two_right
        rw [hleft, hgcd]
      · have hring_char_ne_two : ringChar F ≠ 2 := by
          rw [ringChar.eq F p]
          exact hp_two
        have hneg_one : (-1 : F) ≠ 1 :=
          Ring.neg_one_ne_one_of_char_ne_two hring_char_ne_two
        have hleft : Nat.card (rootsOfUnity 2 F) = 2 := by
          simpa [hneg_one, Ne.symm hneg_one] using he
        have hq_odd : Odd (Nat.card F) := by
          rw [hFcard]
          exact ((Fact.out : p.Prime).odd_of_ne_two hp_two).pow
        have htwo_dvd : 2 ∣ Nat.card F - 1 := by
          rcases hq_odd with ⟨k, hk⟩
          use k
          omega
        have hgcd : Nat.gcd (Nat.card F - 1) 2 = 2 :=
          Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
            (Nat.dvd_gcd htwo_dvd (dvd_refl 2))
        rw [hleft, hgcd]
  have hreflection_candidate_data
      (T : Subgroup (PSL2MatrixGroup F)) (w : PSL2MatrixGroup F)
      (hw_normalizer : w ∈ Subgroup.normalizer (T : Set _))
      (hw_sq : w * w = 1) (hw_not_mem : w ∉ T) :
      Nat.card (Subgroup.zpowers w) = 2 ∧
        Disjoint T (Subgroup.zpowers w) ∧
        Nat.card (T ⊔ (Subgroup.zpowers w : Subgroup (PSL2MatrixGroup F)) : Subgroup (PSL2MatrixGroup F)) = 2 * Nat.card T := by
    let Z : Subgroup (PSL2MatrixGroup F) := Subgroup.zpowers w
    have hw_ne_one : w ≠ 1 := by
      intro hw_one
      apply hw_not_mem
      rw [hw_one]
      exact Subgroup.one_mem T
    have hw_zpowers_card : Nat.card Z = 2 := by
      change Nat.card (Subgroup.zpowers w) = 2
      rw [Nat.card_zpowers]
      have hw_pow : w ^ 2 = 1 := by
        simpa [pow_two] using hw_sq
      have hord_dvd : orderOf w ∣ 2 :=
        orderOf_dvd_of_pow_eq_one hw_pow
      rcases (Nat.dvd_prime Nat.prime_two).mp hord_dvd with hord | hord
      · exact False.elim (hw_ne_one (orderOf_eq_one_iff.mp hord))
      · exact hord
    have hdisjoint : Disjoint T Z := by
      let R : Subgroup Z := T.comap Z.subtype
      let : Fact (Nat.card Z).Prime := ⟨by
        rw [show Nat.card Z = 2 by exact hw_zpowers_card]
        exact Nat.prime_two⟩
      rcases R.eq_bot_or_eq_top_of_prime_card with hR | hR
      · rw [disjoint_iff, eq_bot_iff]
        intro x hx
        have hxR : (⟨x, hx.2⟩ : Z) ∈ R := hx.1
        rw [hR] at hxR
        have hxone : (⟨x, hx.2⟩ : Z) = 1 := by simpa using hxR
        exact congrArg Subtype.val hxone
      · exfalso
        apply hw_not_mem
        have hwR : (⟨w, Subgroup.mem_zpowers w⟩ : Z) ∈ R := by
          rw [hR]
          simp
        exact hwR
    let D : Subgroup (PSL2MatrixGroup F) := T ⊔ Z
    have hD_le_normalizer : D ≤ Subgroup.normalizer (T : Set _) := by
      apply sup_le Subgroup.le_normalizer
      exact Subgroup.zpowers_le.2 hw_normalizer
    let TD : Subgroup D := T.subgroupOf D
    let ZD : Subgroup D := Z.subgroupOf D
    let : TD.Normal := by
      change (T.subgroupOf D).Normal
      exact Subgroup.normal_subgroupOf_of_le_normalizer hD_le_normalizer
    have hTDZD : Disjoint TD ZD := by
      rw [disjoint_iff, eq_bot_iff]
      intro x hx
      have hxAmbient : (x : PSL2MatrixGroup F) ∈ T ⊓ Z := by
        change (x : PSL2MatrixGroup F) ∈ T ∧ (x : PSL2MatrixGroup F) ∈ Z
        exact ⟨hx.1, hx.2⟩
      have hxone : (x : PSL2MatrixGroup F) = 1 := by
        rw [hdisjoint.eq_bot] at hxAmbient
        simpa using hxAmbient
      apply Subtype.ext
      exact hxone
    have hsup : TD ⊔ ZD = ⊤ := by
      change T.subgroupOf D ⊔ Z.subgroupOf D = ⊤
      rw [← Subgroup.subgroupOf_sup (show T ≤ D from le_sup_left)
        (show Z ≤ D from le_sup_right)]
      exact Subgroup.subgroupOf_self D
    have hZD_le_normalizer : ZD ≤ Subgroup.normalizer (TD : Set D) := by
      rw [Subgroup.normalizer_eq_top TD]
      exact le_top
    have hmul : (ZD : Set D) * (TD : Set D) = Set.univ := by
      rw [← Subgroup.coe_mul_of_left_le_normalizer_right ZD TD
        hZD_le_normalizer, sup_comm, hsup]
      rfl
    have hcomp : ZD.IsComplement' TD :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hTDZD.symm hmul
    have hZDcard : Nat.card ZD = Nat.card Z :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show Z ≤ D from le_sup_right)).toEquiv
    have hTDcard : Nat.card TD = Nat.card T :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show T ≤ D from le_sup_left)).toEquiv
    refine ⟨hw_zpowers_card, hdisjoint, ?_⟩
    calc
      Nat.card (T ⊔ Z : Subgroup (PSL2MatrixGroup F)) = Nat.card D := rfl
      _ = Nat.card ZD * Nat.card TD := hcomp.card_mul_card.symm
      _ = 2 * Nat.card T := by
        rw [hZDcard, hTDcard, hw_zpowers_card]
  let E := FiniteField.Extension F p 2
  let : Fintype E := Fintype.ofFinite E
  let normUnits : Eˣ →* Fˣ := Units.map (Algebra.norm F)
  let K : Subgroup Eˣ := normUnits.ker
  have hnormUnits_surjective : Function.Surjective normUnits := by
    exact FiniteField.unitsMap_norm_surjective F E
  have hnormUnits_range : normUnits.range = ⊤ :=
    MonoidHom.range_eq_top.mpr hnormUnits_surjective
  have hK_index : K.index = Nat.card F - 1 := by
    calc
      K.index = Nat.card normUnits.range := Subgroup.index_ker normUnits
      _ = Nat.card Fˣ := by rw [hnormUnits_range]; simp
      _ = Nat.card F - 1 := by
        simpa [Nat.card_eq_fintype_card] using (Fintype.card_units (α := F))
  have hE_card : Nat.card E = Nat.card F ^ 2 := by
    exact FiniteField.natCard_extension F p 2
  have hK_mul_card :
      (Nat.card F - 1) * Nat.card K = Nat.card F ^ 2 - 1 := by
    calc
      (Nat.card F - 1) * Nat.card K = K.index * Nat.card K := by rw [hK_index]
      _ = Nat.card Eˣ := K.index_mul_card
      _ = Nat.card E - 1 := by
        simpa [Nat.card_eq_fintype_card] using (Fintype.card_units (α := E))
      _ = Nat.card F ^ 2 - 1 := by rw [hE_card]
  have hq_factor :
      (Nat.card F - 1) * (Nat.card F + 1) = Nat.card F ^ 2 - 1 := by
    simpa [mul_comm] using
      (Nat.pow_two_sub_pow_two (Nat.card F) 1).symm
  have hdegree_exp :
      (Nat.card E - 1) / (Nat.card F - 1) = Nat.card F + 1 := by
    rw [hE_card, ← hq_factor]
    simpa [mul_comm] using Nat.mul_div_left (Nat.card F + 1)
      (Nat.sub_pos_iff_lt.mpr (Finite.one_lt_card (α := F)))
  have hfrob_inv (x : K) :
      FiniteField.Extension.frob F p 2 (x.1 : E) = ((x.1 : E)⁻¹) := by
    have hxker := x.property
    change normUnits x.1 = 1 at hxker
    have hxnorm := congrArg Units.val hxker
    change Algebra.norm F (x.1 : E) = 1 at hxnorm
    have hpow : (x.1 : E) ^ (Nat.card F + 1) = 1 := by
      have h := FiniteField.algebraMap_norm_eq_pow
        (K := F) (K' := E) (x := (x.1 : E))
      rw [hxnorm, map_one, hdegree_exp] at h
      exact h.symm
    rw [FiniteField.Extension.frob_apply]
    apply mul_right_cancel₀ (x.1.ne_zero)
    calc
      (x.1 : E) ^ Nat.card F * (x.1 : E) =
          (x.1 : E) ^ (Nat.card F + 1) := (pow_succ _ _).symm
      _ = 1 := hpow
      _ = (x.1 : E)⁻¹ * (x.1 : E) := by
        rw [inv_mul_cancel₀ x.1.ne_zero]
  have hK_card : Nat.card K = Nat.card F + 1 := by
    apply Nat.eq_of_mul_eq_mul_left
      (Nat.sub_pos_iff_lt.mpr (Finite.one_lt_card (α := F)))
    exact hK_mul_card.trans hq_factor.symm
  have hK_cyclic : IsCyclic K := isCyclic_subgroup_units K
  have hidx :
      Fintype.card (Module.Free.ChooseBasisIndex F E) =
        Fintype.card (Fin 2) := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Fintype.card_fin]
    simpa [E] using (FiniteField.finrank_extension F p 2)
  let eidx : Module.Free.ChooseBasisIndex F E ≃ Fin 2 :=
    Fintype.equivOfCardEq hidx
  let b : Module.Basis (Fin 2) F E :=
    (Module.Free.chooseBasis F E).reindex eidx
  let nonsplitSL : K →* Matrix.SpecialLinearGroup (Fin 2) F :=
    { toFun := fun x =>
        ⟨Algebra.leftMulMatrix b (x.1 : E), by
          rw [← Algebra.norm_eq_matrix_det b]
          have hxker := x.property
          change normUnits x.1 = 1 at hxker
          simpa [normUnits] using congrArg Units.val hxker⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := by
        intro x y
        apply Subtype.ext
        change (Algebra.leftMulMatrix b) ((x.1 : E) * (y.1 : E)) =
          (Algebra.leftMulMatrix b) (x.1 : E) * (Algebra.leftMulMatrix b) (y.1 : E)
        exact (Algebra.leftMulMatrix b).map_mul _ _ }
  have hnonsplitSL_injective : Function.Injective nonsplitSL := by
    intro x y hxy
    apply Subtype.ext
    apply Units.ext
    apply Algebra.leftMulMatrix_injective b
    have hmat := congrArg
      (fun A : Matrix.SpecialLinearGroup (Fin 2) F =>
        (A : Matrix (Fin 2) (Fin 2) F)) hxy
    change Algebra.leftMulMatrix b (x.1 : E) =
      Algebra.leftMulMatrix b (y.1 : E) at hmat
    exact hmat
  let nonsplitTorus : K →* PSL2MatrixGroup F :=
    (QuotientGroup.mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).comp
        nonsplitSL
  have hnonsplit_mem_ker_iff (x : K) :
      x ∈ nonsplitTorus.ker ↔
        ∃ r : F, r ^ 2 = 1 ∧ algebraMap F E r = (x.1 : E) := by
    rw [MonoidHom.mem_ker]
    constructor
    · intro hx
      have hcenter : nonsplitSL x ∈
          Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
        (QuotientGroup.eq_one_iff (nonsplitSL x)).mp hx
      rw [Matrix.SpecialLinearGroup.mem_center_iff] at hcenter
      rcases hcenter with ⟨r, hr, hscalar⟩
      refine ⟨r, by simpa using hr, ?_⟩
      apply Algebra.leftMulMatrix_injective b
      calc
        Algebra.leftMulMatrix b (algebraMap F E r) =
            algebraMap F (Matrix (Fin 2) (Fin 2) F) r :=
          (Algebra.leftMulMatrix b).commutes r
        _ = Matrix.scalar (Fin 2) r := rfl
        _ = (nonsplitSL x : Matrix.SpecialLinearGroup (Fin 2) F) := hscalar
        _ = Algebra.leftMulMatrix b (x.1 : E) := rfl
    · rintro ⟨r, hr, hxr⟩
      apply (QuotientGroup.eq_one_iff (nonsplitSL x)).mpr
      rw [Matrix.SpecialLinearGroup.mem_center_iff]
      refine ⟨r, by simpa using hr, ?_⟩
      change Matrix.scalar (Fin 2) r = Algebra.leftMulMatrix b (x.1 : E)
      rw [← hxr]
      calc
        Matrix.scalar (Fin 2) r =
            algebraMap F (Matrix (Fin 2) (Fin 2) F) r := rfl
        _ = Algebra.leftMulMatrix b (algebraMap F E r) :=
          ((Algebra.leftMulMatrix b).commutes r).symm
  let RootF := {r : F // r ^ 2 = 1}
  let kerScalar (x : nonsplitTorus.ker) : F :=
    Classical.choose ((hnonsplit_mem_ker_iff x.1).mp x.property)
  have hkerScalar_spec (x : nonsplitTorus.ker) :
      kerScalar x ^ 2 = 1 ∧
        algebraMap F E (kerScalar x) = (x.1.1 : E) :=
    Classical.choose_spec ((hnonsplit_mem_ker_iff x.1).mp x.property)
  let scalarK (r : RootF) : K :=
    ⟨Units.map (algebraMap F E)
        (Units.mk0 r.1 (by
          intro hr0
          have hr := r.property
          simp [hr0] at hr)), by
      change normUnits
        (Units.map (algebraMap F E)
          (Units.mk0 r.1 (by
            intro hr0
            have hr := r.property
            simp [hr0] at hr))) = 1
      apply Units.ext
      change Algebra.norm F (algebraMap F E r.1) = 1
      rw [Algebra.norm_algebraMap_of_basis b]
      simpa using r.property⟩
  let scalarKer (r : RootF) : nonsplitTorus.ker :=
    ⟨scalarK r, (hnonsplit_mem_ker_iff (scalarK r)).mpr
      ⟨r.1, r.property, by simp [scalarK]⟩⟩
  let eKerRoot : nonsplitTorus.ker ≃ RootF :=
    { toFun := fun x => ⟨kerScalar x, (hkerScalar_spec x).1⟩
      invFun := scalarKer
      left_inv := by
        intro x
        apply Subtype.ext
        apply Subtype.ext
        apply Units.ext
        simpa [scalarKer, scalarK] using (hkerScalar_spec x).2
      right_inv := by
        intro r
        apply Subtype.ext
        apply (algebraMap F E).injective
        calc
          algebraMap F E (kerScalar (scalarKer r)) =
              ((scalarKer r).1.1 : E) :=
            (hkerScalar_spec (scalarKer r)).2
          _ = algebraMap F E r.1 := by simp [scalarKer, scalarK] }
  let rootVal : rootsOfUnity 2 F ≃ RootF :=
    { toFun := fun a =>
        ⟨(a.1 : F), by simpa using congrArg Units.val a.property⟩
      invFun := fun r =>
        ⟨Units.mk0 r.1 (by
            intro hr0
            have hr := r.property
            simp [hr0] at hr),
          by
            rw [mem_rootsOfUnity]
            apply Units.ext
            simpa using r.property⟩
      left_inv := by
        intro a
        apply Subtype.ext
        apply Units.ext
        rfl
      right_inv := by
        intro r
        apply Subtype.ext
        rfl }
  have hnonsplit_ker_card :
      Nat.card nonsplitTorus.ker =
        Nat.gcd (Nat.card F - 1) 2 := by
    calc
      Nat.card nonsplitTorus.ker = Nat.card RootF :=
        Nat.card_congr eKerRoot
      _ = Nat.card (rootsOfUnity 2 F) :=
        (Nat.card_congr rootVal).symm
      _ = Nat.gcd (Nat.card F - 1) 2 := hcard_roots
  have hnonsplit_range_mul :
      Nat.card nonsplitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
        Nat.card F + 1 := by
    calc
      Nat.card nonsplitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
          nonsplitTorus.ker.index * Nat.card nonsplitTorus.ker := by
        rw [Subgroup.index_ker, hnonsplit_ker_card]
      _ = Nat.card K := nonsplitTorus.ker.index_mul_card
      _ = Nat.card F + 1 := hK_card
  have hnonsplit_range_card :
      Nat.card nonsplitTorus.range =
        (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 := by
    apply Nat.eq_div_of_mul_eq_left
    · rw [← hcard_roots]
      exact Nat.ne_of_gt Nat.card_pos
    · exact hnonsplit_range_mul
  have hnonsplitTorus_cyclic : IsCyclic nonsplitTorus.range := by
    let : IsCyclic K := hK_cyclic
    exact isCyclic_of_surjective nonsplitTorus.rangeRestrict
      nonsplitTorus.rangeRestrict_surjective
  let sigma : E ≃ₐ[F] E :=
    FiniteField.Extension.frob F p 2
  have hsigma_sq (x : E) : sigma (sigma x) = x := by
    change FiniteField.Extension.frob F p 2
      (FiniteField.Extension.frob F p 2 x) = x
    rw [FiniteField.Extension.frob_apply, FiniteField.Extension.frob_apply,
      ← pow_mul]
    have hcard : Nat.card F * Nat.card F = Fintype.card E := by
      rw [← pow_two, ← FiniteField.natCard_extension F p 2,
        Nat.card_eq_fintype_card]
    rw [hcard]
    exact FiniteField.pow_card x
  have hsigma_ne_one : sigma ≠ 1 := by
    intro hsigma
    change FiniteField.Extension.frob F p 2 = 1 at hsigma
    have hall : ∀ g : E ≃ₐ[F] E, g = 1 := by
      intro g
      obtain ⟨i, hi, hpow⟩ :=
        FiniteField.Extension.exists_frob_pow_eq
          (k := F) (p := p) (n := 2) g
      rw [← hpow, hsigma, one_pow]
    let : Subsingleton (E ≃ₐ[F] E) :=
      ⟨fun a d => (hall a).trans (hall d).symm⟩
    have hone : Nat.card (E ≃ₐ[F] E) = 1 := Nat.card_unique
    have htwo : Nat.card (E ≃ₐ[F] E) = 2 :=
      FiniteField.natCard_algEquiv_extension F p 2
    omega
  let sigmaMat : Matrix (Fin 2) (Fin 2) F :=
    LinearMap.toMatrix b b sigma.toLinearEquiv
  have hsigma_inv (x : K) :
      sigma (x.1 : E) = ((x⁻¹ : K).1 : E) := by
    rw [show sigma = FiniteField.Extension.frob F p 2 from rfl,
      hfrob_inv x]
    simp
  have hsigmaMat_mul (x : E) :
      sigmaMat * Algebra.leftMulMatrix b x =
        Algebra.leftMulMatrix b (sigma x) * sigmaMat := by
    dsimp [sigmaMat]
    rw [Algebra.leftMulMatrix_apply, Algebra.leftMulMatrix_apply,
      ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp,
      (LinearMap.toMatrix b b).injective.eq_iff]
    ext y
    simp [LinearMap.comp_apply, Algebra.lmul]
  have hsigmaMat_sq : sigmaMat * sigmaMat = 1 := by
    dsimp [sigmaMat]
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b,
      (LinearMap.toMatrix b b).injective.eq_iff]
    ext x
    exact hsigma_sq x
  have hsigma_det_unit : IsUnit (Matrix.det sigmaMat) := by
    simpa [sigmaMat] using
      (LinearEquiv.isUnit_det sigma.toLinearEquiv b b)
  have hsigma_det_ne : Matrix.det sigmaMat ≠ 0 :=
    hsigma_det_unit.ne_zero
  obtain ⟨c, hc⟩ :=
    FiniteField.norm_surjective F E (Matrix.det sigmaMat)⁻¹
  have hc_ne : c ≠ 0 := by
    intro hc0
    subst c
    simp only [Algebra.norm_zero] at hc
    exact hsigma_det_ne (inv_eq_zero.mp hc.symm)
  let frobSL : Matrix.SpecialLinearGroup (Fin 2) F :=
    ⟨Algebra.leftMulMatrix b c * sigmaMat, by
      rw [Matrix.det_mul, ← Algebra.norm_eq_matrix_det b, hc]
      exact inv_mul_cancel₀ hsigma_det_ne⟩
  have hc_sigma :
      c * sigma c = algebraMap F E (Algebra.norm F c) := by
    have h := FiniteField.algebraMap_norm_eq_pow
      (K := F) (K' := E) (x := c)
    rw [hdegree_exp] at h
    calc
      c * sigma c = c * c ^ Nat.card F := by
        change c * FiniteField.Extension.frob F p 2 c = _
        rw [FiniteField.Extension.frob_apply]
      _ = c ^ (Nat.card F + 1) := by rw [pow_succ, mul_comm]
      _ = algebraMap F E (Algebra.norm F c) := h.symm
  have hfrobSL_sq_matrix :
      ((frobSL * frobSL : Matrix.SpecialLinearGroup (Fin 2) F) :
        Matrix (Fin 2) (Fin 2) F) =
        Algebra.leftMulMatrix b
          (algebraMap F E (Algebra.norm F c)) := by
    change (Algebra.leftMulMatrix b c * sigmaMat) *
        (Algebra.leftMulMatrix b c * sigmaMat) =
      Algebra.leftMulMatrix b
        (algebraMap F E (Algebra.norm F c))
    calc
      (Algebra.leftMulMatrix b c * sigmaMat) *
          (Algebra.leftMulMatrix b c * sigmaMat) =
          Algebra.leftMulMatrix b c *
            (sigmaMat * Algebra.leftMulMatrix b c) * sigmaMat := by
              simp only [Matrix.mul_assoc]
      _ = Algebra.leftMulMatrix b c *
            (Algebra.leftMulMatrix b (sigma c) * sigmaMat) *
              sigmaMat := by rw [hsigmaMat_mul]
      _ = (Algebra.leftMulMatrix b c *
            Algebra.leftMulMatrix b (sigma c)) *
              (sigmaMat * sigmaMat) := by
                simp only [Matrix.mul_assoc]
      _ = Algebra.leftMulMatrix b (c * sigma c) := by
            rw [hsigmaMat_sq, mul_one, ← map_mul]
      _ = Algebra.leftMulMatrix b
            (algebraMap F E (Algebra.norm F c)) := by rw [hc_sigma]
  have hfrobSL_sq_center :
      frobSL * frobSL ∈
        Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) := by
    rw [Matrix.SpecialLinearGroup.mem_center_iff]
    refine ⟨Algebra.norm F c, ?_, ?_⟩
    · have hdet := (frobSL * frobSL).property
      rw [hfrobSL_sq_matrix] at hdet
      have hscalar :
          Algebra.leftMulMatrix b
              (algebraMap F E (Algebra.norm F c)) =
            Matrix.scalar (Fin 2) (Algebra.norm F c) := by
        calc
          _ = algebraMap F (Matrix (Fin 2) (Fin 2) F)
              (Algebra.norm F c) :=
            (Algebra.leftMulMatrix b).commutes (Algebra.norm F c)
          _ = _ := rfl
      rw [hscalar] at hdet
      simpa [Matrix.det_fin_two, pow_two] using hdet
    · calc
        Matrix.scalar (Fin 2) (Algebra.norm F c) =
            algebraMap F (Matrix (Fin 2) (Fin 2) F)
              (Algebra.norm F c) := rfl
        _ = Algebra.leftMulMatrix b
            (algebraMap F E (Algebra.norm F c)) :=
          ((Algebra.leftMulMatrix b).commutes (Algebra.norm F c)).symm
        _ = ((frobSL * frobSL :
            Matrix.SpecialLinearGroup (Fin 2) F) :
              Matrix (Fin 2) (Fin 2) F) := hfrobSL_sq_matrix.symm
  have hleftMul_comm (a d : E) :
      Algebra.leftMulMatrix b a * Algebra.leftMulMatrix b d =
        Algebra.leftMulMatrix b d * Algebra.leftMulMatrix b a := by
    rw [← map_mul, ← map_mul, mul_comm]
  have hfrobSL_mul (x : K) :
      frobSL * nonsplitSL x = nonsplitSL x⁻¹ * frobSL := by
    apply Subtype.ext
    change (Algebra.leftMulMatrix b c * sigmaMat) *
          Algebra.leftMulMatrix b (x.1 : E) =
        Algebra.leftMulMatrix b ((x⁻¹ : K).1 : E) *
          (Algebra.leftMulMatrix b c * sigmaMat)
    calc
      (Algebra.leftMulMatrix b c * sigmaMat) *
          Algebra.leftMulMatrix b (x.1 : E) =
          Algebra.leftMulMatrix b c *
            (sigmaMat * Algebra.leftMulMatrix b (x.1 : E)) := by
              rw [Matrix.mul_assoc]
      _ = Algebra.leftMulMatrix b c *
            (Algebra.leftMulMatrix b (sigma (x.1 : E)) * sigmaMat) := by
              rw [hsigmaMat_mul]
      _ = (Algebra.leftMulMatrix b c *
            Algebra.leftMulMatrix b (sigma (x.1 : E))) * sigmaMat := by
              rw [Matrix.mul_assoc]
      _ = (Algebra.leftMulMatrix b (sigma (x.1 : E)) *
            Algebra.leftMulMatrix b c) * sigmaMat := by
              rw [hleftMul_comm]
      _ = Algebra.leftMulMatrix b (sigma (x.1 : E)) *
            (Algebra.leftMulMatrix b c * sigmaMat) := by
              rw [Matrix.mul_assoc]
      _ = Algebra.leftMulMatrix b ((x⁻¹ : K).1 : E) *
            (Algebra.leftMulMatrix b c * sigmaMat) := by
              rw [hsigma_inv]
  have hfrobSL_conj (x : K) :
      frobSL * nonsplitSL x * frobSL⁻¹ = nonsplitSL x⁻¹ := by
    calc
      frobSL * nonsplitSL x * frobSL⁻¹ =
          nonsplitSL x⁻¹ * (frobSL * frobSL⁻¹) := by
        rw [hfrobSL_mul, mul_assoc]
      _ = nonsplitSL x⁻¹ := by rw [mul_inv_cancel, mul_one]
  let frobPSL : PSL2MatrixGroup F :=
    QuotientGroup.mk' (Subgroup.center
      (Matrix.SpecialLinearGroup (Fin 2) F)) frobSL
  have hfrobPSL_sq : frobPSL ^ 2 = 1 := by
    change (QuotientGroup.mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)) frobSL) ^ 2 = 1
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff (frobSL ^ 2)).mpr
    simpa [pow_two] using hfrobSL_sq_center
  have hfrobPSL_not_mem_torus :
      frobPSL ∉ nonsplitTorus.range := by
    rintro ⟨x, hx⟩
    change (QuotientGroup.mk'
        (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)))
          (nonsplitSL x) =
      (QuotientGroup.mk'
        (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F)))
          frobSL at hx
    rcases (QuotientGroup.mk'_eq_mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).mp hx with
      ⟨z, hz_center, hz_eq⟩
    have hscalar :=
      Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center
        hz_center (0 : Fin 2)
    let r : F := (z : Matrix (Fin 2) (Fin 2) F) 0 0
    have hscalar' :
        Matrix.scalar (Fin 2) r =
          (z : Matrix.SpecialLinearGroup (Fin 2) F) := hscalar
    have hmat := congrArg Subtype.val hz_eq
    change Algebra.leftMulMatrix b (x.1 : E) *
        (z : Matrix (Fin 2) (Fin 2) F) =
      Algebra.leftMulMatrix b c * sigmaMat at hmat
    rw [← hscalar'] at hmat
    have hscalarLM :
        Matrix.scalar (Fin 2) r =
          Algebra.leftMulMatrix b (algebraMap F E r) := by
      calc
        _ = algebraMap F (Matrix (Fin 2) (Fin 2) F) r := rfl
        _ = _ := ((Algebra.leftMulMatrix b).commutes r).symm
    rw [hscalarLM, ← map_mul] at hmat
    rw [Algebra.leftMulMatrix_apply] at hmat
    change (LinearMap.toMatrix b b)
        (Algebra.lmul F E ((x.1 : E) * algebraMap F E r)) =
      Algebra.leftMulMatrix b c *
        (LinearMap.toMatrix b b) sigma.toLinearEquiv at hmat
    rw [Algebra.leftMulMatrix_apply, ← LinearMap.toMatrix_comp,
      (LinearMap.toMatrix b b).injective.eq_iff] at hmat
    have hone := LinearMap.congr_fun hmat (1 : E)
    have hxr : (x.1 : E) * algebraMap F E r = c := by
      simpa [LinearMap.comp_apply, Algebra.lmul] using hone
    have hall : ∀ y : E, sigma y = y := by
      intro y
      have hy := LinearMap.congr_fun hmat y
      change ((x.1 : E) * algebraMap F E r) * y =
        c * sigma y at hy
      rw [hxr] at hy
      exact (mul_left_cancel₀ hc_ne hy).symm
    apply hsigma_ne_one
    ext y
    exact hall y
  have hfrobPSL_conj (x : K) :
      frobPSL * nonsplitTorus x * frobPSL⁻¹ =
        nonsplitTorus x⁻¹ := by
    simpa [frobPSL, nonsplitTorus] using congrArg
      (QuotientGroup.mk' (Subgroup.center
        (Matrix.SpecialLinearGroup (Fin 2) F)))
      (hfrobSL_conj x)
  have hfrobPSL_mem_normalizer :
      frobPSL ∈ Subgroup.normalizer (nonsplitTorus.range : Set _) := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x⁻¹, (hfrobPSL_conj x).symm⟩
    · rintro ⟨x, hx⟩
      refine ⟨x⁻¹, ?_⟩
      calc
        nonsplitTorus x⁻¹ =
            frobPSL⁻¹ *
              (frobPSL * nonsplitTorus x⁻¹ * frobPSL⁻¹) *
                frobPSL := by simp [mul_assoc]
        _ = frobPSL⁻¹ * nonsplitTorus x * frobPSL := by
          rw [hfrobPSL_conj]
          rw [inv_inv]
        _ = y := by rw [hx]; simp [mul_assoc]
  let nonsplitDihedralCandidate : Subgroup (PSL2MatrixGroup F) :=
    nonsplitTorus.range ⊔ Subgroup.zpowers frobPSL
  have hnonsplitCandidate_le_normalizer :
      nonsplitDihedralCandidate ≤
        Subgroup.normalizer (nonsplitTorus.range : Set _) := by
    apply sup_le Subgroup.le_normalizer
    exact Subgroup.zpowers_le.2 hfrobPSL_mem_normalizer
  rcases hreflection_candidate_data nonsplitTorus.range frobPSL
      hfrobPSL_mem_normalizer (by simpa [pow_two] using hfrobPSL_sq)
        hfrobPSL_not_mem_torus with
    ⟨hfrob_zpowers_card, hnonsplit_torus_zpowers_disjoint,
      hnonsplitCandidate_card_raw⟩
  have hnonsplitCandidate_card :
      Nat.card nonsplitDihedralCandidate =
        2 * ((Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2) := by
    have hraw :
        Nat.card nonsplitDihedralCandidate =
          2 * Nat.card nonsplitTorus.range := by
      simpa [nonsplitDihedralCandidate] using hnonsplitCandidate_card_raw
    rw [hnonsplit_range_card] at hraw
    exact hraw
  have hnonsplit_lift_classification_of_conj
      (A : Matrix.SpecialLinearGroup (Fin 2) F)
      (aK : K) (haK_not_ker : aK ∉ nonsplitTorus.ker)
      (hconj_mem :
        (QuotientGroup.mk' (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) F))) A *
              nonsplitTorus aK *
                ((QuotientGroup.mk' (Subgroup.center
                  (Matrix.SpecialLinearGroup (Fin 2) F))) A)⁻¹ ∈
          nonsplitTorus.range) :
      (∃ x : K, A = nonsplitSL x) ∨
        ∃ x : K, A = nonsplitSL x * frobSL := by
    have haK_not_scalar (r : F) :
        algebraMap F E r ≠ (aK.1 : E) := by
      intro hr
      apply haK_not_ker
      apply (hnonsplit_mem_ker_iff aK).2
      refine ⟨r, ?_, hr⟩
      have hker := aK.property
      change normUnits aK.1 = 1 at hker
      have hv := congrArg Units.val hker
      change Algebra.norm F (aK.1 : E) = 1 at hv
      rw [← hr, Algebra.norm_algebraMap_of_basis b] at hv
      simpa using hv
    rcases hconj_mem with ⟨bK, hbK⟩
    have hq :
        (QuotientGroup.mk' (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) F))) (nonsplitSL bK) =
        (QuotientGroup.mk' (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) F)))
            (A * nonsplitSL aK * A⁻¹) := by
      simpa [nonsplitTorus] using hbK
    rcases (QuotientGroup.mk'_eq_mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).mp hq with
      ⟨z, hz, hzeq⟩
    have hzeqA : nonsplitSL bK * z * A = A * nonsplitSL aK := by
      calc
        nonsplitSL bK * z * A = (A * nonsplitSL aK * A⁻¹) * A := by
          rw [hzeq]
        _ = A * nonsplitSL aK := by group
    have hscalar :=
      Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hz (0 : Fin 2)
    let rz : F := (z : Matrix (Fin 2) (Fin 2) F) 0 0
    have hscalarLM :
        Matrix.scalar (Fin 2) rz =
          Algebra.leftMulMatrix b (algebraMap F E rz) := by
      calc
        Matrix.scalar (Fin 2) rz =
            algebraMap F (Matrix (Fin 2) (Fin 2) F) rz := rfl
        _ = Algebra.leftMulMatrix b (algebraMap F E rz) :=
          ((Algebra.leftMulMatrix b).commutes rz).symm
    let yE : E := (bK.1 : E) * algebraMap F E rz
    have hmat :
        Algebra.leftMulMatrix b yE *
            (A : Matrix (Fin 2) (Fin 2) F) =
          (A : Matrix (Fin 2) (Fin 2) F) *
            Algebra.leftMulMatrix b (aK.1 : E) := by
      have hm := congrArg Subtype.val hzeqA
      change Algebra.leftMulMatrix b (bK.1 : E) *
            (z : Matrix (Fin 2) (Fin 2) F) *
              (A : Matrix (Fin 2) (Fin 2) F) =
          (A : Matrix (Fin 2) (Fin 2) F) *
            Algebra.leftMulMatrix b (aK.1 : E) at hm
      rw [← hscalar] at hm
      rw [hscalarLM, ← map_mul] at hm
      exact hm
    have hAunit :
        IsUnit (Matrix.det (A : Matrix (Fin 2) (Fin 2) F)) := by
      rw [A.property]
      exact isUnit_one
    let Aeq : E ≃ₗ[F] E :=
      Matrix.toLinearEquiv b (A : Matrix (Fin 2) (Fin 2) F) hAunit
    have hA_intertwine (x : E) :
        Aeq ((aK.1 : E) * x) = yE * Aeq x := by
      have hfun := congrArg
        (fun M : Matrix (Fin 2) (Fin 2) F => Matrix.toLin b b M x) hmat
      change Matrix.toLin b b (Algebra.leftMulMatrix b yE *
            (A : Matrix (Fin 2) (Fin 2) F)) x =
          Matrix.toLin b b ((A : Matrix (Fin 2) (Fin 2) F) *
            Algebra.leftMulMatrix b (aK.1 : E)) x at hfun
      rw [Matrix.toLin_mul_apply b b b (Algebra.leftMulMatrix b yE)
            (A : Matrix (Fin 2) (Fin 2) F) x,
        Matrix.toLin_mul_apply b b b (A : Matrix (Fin 2) (Fin 2) F)
            (Algebra.leftMulMatrix b (aK.1 : E)) x] at hfun
      simp only [Algebra.leftMulMatrix_apply, Matrix.toLin_toMatrix] at hfun
      change yE * Matrix.toLin b b (A : Matrix (Fin 2) (Fin 2) F) x =
          Matrix.toLin b b (A : Matrix (Fin 2) (Fin 2) F)
            ((aK.1 : E) * x) at hfun
      simpa [Aeq, Matrix.toLinearEquiv_apply] using hfun.symm
    have hfin : Module.finrank F E = 2 := by
      simpa [E] using FiniteField.finrank_extension F p 2
    have hcoeff : ∀ z : E, ∃ u v : F,
        u • (aK.1 : E) + v • (1 : E) = z := by
      have hLI : LinearIndependent F
          (![(aK.1 : E), 1] : Fin 2 → E) := by
        rw [linearIndependent_fin2]
        exact ⟨one_ne_zero, by
          intro r hr
          exact haK_not_scalar r (by simpa [Algebra.smul_def] using hr)⟩
      have hspan :
          Submodule.span F
              (Set.range (![(aK.1 : E), 1] : Fin 2 → E)) = ⊤ :=
        hLI.span_eq_top_of_card_eq_finrank (by simpa using hfin.symm)
      have hrange :
          Set.range (![(aK.1 : E), 1] : Fin 2 → E) =
            ({(aK.1 : E), 1} : Set E) := by
        ext z
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · intro hz
          rcases hz with (rfl | hz)
          · exact ⟨0, by simp⟩
          · have : z = 1 := hz
            exact ⟨1, by simp [this]⟩
      intro z
      rw [hrange] at hspan
      apply Submodule.mem_span_pair.mp
      rw [hspan]
      exact Submodule.mem_top
    let d : E := Aeq 1
    have hd : d ≠ 0 := by
      intro hd0
      have h10 : (1 : E) = 0 := Aeq.injective (by simp [d, hd0])
      exact one_ne_zero h10
    let du : Eˣ := Units.mk0 d hd
    let phiLin : E →ₗ[F] E :=
      (Aeq.trans ((du⁻¹).mulLeftLinearEquiv F E)).toLinearMap
    have hphi_apply (z : E) : phiLin z = d⁻¹ * Aeq z := by
      change ((du.mulLeftLinearEquiv F E).symm) (Aeq z) = _
      rw [Units.symm_mulLeftLinearEquiv_apply]
      rfl
    have hphi_one : phiLin 1 = 1 := by
      rw [hphi_apply]
      change d⁻¹ * d = 1
      exact inv_mul_cancel₀ hd
    have hphi_a : phiLin (aK.1 : E) = yE := by
      rw [hphi_apply]
      have ha1 := hA_intertwine 1
      simp only [mul_one] at ha1
      rw [ha1]
      change d⁻¹ * (yE * d) = yE
      calc
        d⁻¹ * (yE * d) = d⁻¹ * (d * yE) := by rw [mul_comm yE d]
        _ = (d⁻¹ * d) * yE := by rw [mul_assoc]
        _ = yE := by rw [inv_mul_cancel₀ hd, one_mul]
    have hphi_a_mul (z : E) :
        phiLin ((aK.1 : E) * z) = phiLin (aK.1 : E) * phiLin z := by
      rw [hphi_apply, hphi_a, hphi_apply, hA_intertwine]
      ac_rfl
    have hphi_mul (z w : E) :
        phiLin (z * w) = phiLin z * phiLin w := by
      obtain ⟨u, v, hz⟩ := hcoeff z
      rw [← hz]
      simp only [add_mul, smul_mul_assoc, map_add, map_smul, hphi_a_mul,
        one_mul, hphi_one]
    let phiHom : E →ₐ[F] E := AlgHom.ofLinearMap phiLin hphi_one hphi_mul
    have hbij : Function.Bijective phiHom := by
      change Function.Bijective phiLin
      exact (Aeq.trans ((du⁻¹).mulLeftLinearEquiv F E)).bijective
    let phi : E ≃ₐ[F] E := AlgEquiv.ofBijective phiHom hbij
    have hphi (z : E) : phi z = d⁻¹ * Aeq z := by
      simpa [phi, phiHom] using hphi_apply z
    obtain ⟨i, hi, hpow⟩ :=
      FiniteField.Extension.exists_frob_pow_eq
        (k := F) (p := p) (n := 2) phi
    have hphi_cases : phi = 1 ∨ phi = sigma := by
      have hi_cases : i = 0 ∨ i = 1 := by omega
      rcases hi_cases with rfl | rfl
      · left
        simpa using hpow.symm
      · right
        simpa [sigma] using hpow.symm
    have hAeq_linear : Aeq.toLinearMap =
        Matrix.toLin b b (A : Matrix (Fin 2) (Fin 2) F) := by
      ext z
      simp [Aeq, Matrix.toLinearEquiv_apply]
    have hAeq_matrix :
        LinearMap.toMatrix b b Aeq.toLinearMap =
          (A : Matrix (Fin 2) (Fin 2) F) := by
      rw [hAeq_linear]
      exact LinearMap.toMatrix_toLin b b _
    rcases hphi_cases with hphi_id | hphi_sigma
    · have hAeq_mul (z : E) : Aeq z = d * z := by
        calc
          Aeq z = d * (d⁻¹ * Aeq z) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
          _ = d * phi z := by rw [hphi]
          _ = d * z := by rw [hphi_id]; rfl
      have hAmatrix :
          (A : Matrix (Fin 2) (Fin 2) F) =
            Algebra.leftMulMatrix b d := by
        rw [← hAeq_matrix, Algebra.leftMulMatrix_apply]
        apply congrArg (LinearMap.toMatrix b b)
        ext z
        simpa [Algebra.lmul] using hAeq_mul z
      have hd_norm : Algebra.norm F d = 1 := by
        have hdet := A.property
        rw [hAmatrix, ← Algebra.norm_eq_matrix_det b] at hdet
        exact hdet
      let x : K :=
        ⟨Units.mk0 d hd, by
          change normUnits (Units.mk0 d hd) = 1
          apply Units.ext
          simpa [normUnits] using hd_norm⟩
      left
      refine ⟨x, ?_⟩
      apply Subtype.ext
      change (A : Matrix (Fin 2) (Fin 2) F) =
        Algebra.leftMulMatrix b d
      exact hAmatrix
    · have hAeq_mul_sigma (z : E) : Aeq z = d * sigma z := by
        calc
          Aeq z = d * (d⁻¹ * Aeq z) := by
            rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]
          _ = d * phi z := by rw [hphi]
          _ = d * sigma z := by rw [hphi_sigma]
      have hAmatrix :
          (A : Matrix (Fin 2) (Fin 2) F) =
            Algebra.leftMulMatrix b d * sigmaMat := by
        apply (Matrix.toLin b b).injective
        ext z
        rw [Matrix.toLin_mul_apply b b b (Algebra.leftMulMatrix b d)
          sigmaMat z]
        simp only [Algebra.leftMulMatrix_apply, Matrix.toLin_toMatrix]
        change Matrix.toLin b b (A : Matrix (Fin 2) (Fin 2) F) z =
          d * Matrix.toLin b b sigmaMat z
        rw [show Matrix.toLin b b sigmaMat z = sigma z by
          simp [sigmaMat]]
        rw [← hAeq_mul_sigma z]
        rfl
      let u : E := d * c⁻¹
      have hu_ne : u ≠ 0 := mul_ne_zero hd (inv_ne_zero hc_ne)
      have hfactor :
          (A : Matrix (Fin 2) (Fin 2) F) =
            Algebra.leftMulMatrix b u *
              (frobSL : Matrix (Fin 2) (Fin 2) F) := by
        rw [hAmatrix]
        change Algebra.leftMulMatrix b d * sigmaMat =
          Algebra.leftMulMatrix b u *
            (Algebra.leftMulMatrix b c * sigmaMat)
        calc
          Algebra.leftMulMatrix b d * sigmaMat =
              Algebra.leftMulMatrix b ((d * c⁻¹) * c) * sigmaMat := by
                rw [show (d * c⁻¹) * c = d by
                  rw [mul_assoc, inv_mul_cancel₀ hc_ne, mul_one]]
          _ = (Algebra.leftMulMatrix b (d * c⁻¹) *
              Algebra.leftMulMatrix b c) * sigmaMat := by rw [map_mul]
          _ = Algebra.leftMulMatrix b (d * c⁻¹) *
              (Algebra.leftMulMatrix b c * sigmaMat) := by
                rw [Matrix.mul_assoc]
      have hu_norm : Algebra.norm F u = 1 := by
        have hdet := congrArg Matrix.det hfactor
        rw [Matrix.det_mul, ← Algebra.norm_eq_matrix_det b,
          A.property, frobSL.property, mul_one] at hdet
        exact hdet.symm
      let x : K :=
        ⟨Units.mk0 u hu_ne, by
          change normUnits (Units.mk0 u hu_ne) = 1
          apply Units.ext
          simpa [normUnits] using hu_norm⟩
      right
      refine ⟨x, ?_⟩
      apply Subtype.ext
      change (A : Matrix (Fin 2) (Fin 2) F) =
        Algebra.leftMulMatrix b u *
          (frobSL : Matrix (Fin 2) (Fin 2) F)
      exact hfactor
  have hnonsplit_normalizer_lift_classification
      (A : Matrix.SpecialLinearGroup (Fin 2) F)
      (hA :
        (QuotientGroup.mk' (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) F))) A ∈
            Subgroup.normalizer (nonsplitTorus.range : Set _)) :
      (∃ x : K, A = nonsplitSL x) ∨
        ∃ x : K, A = nonsplitSL x * frobSL := by
    have hnonsplit_range_one_lt : 1 < Nat.card nonsplitTorus.range := by
      rw [hnonsplit_range_card]
      have hq_one : 1 < Nat.card F := Finite.one_lt_card
      have hdpos : 0 < Nat.gcd (Nat.card F - 1) 2 :=
        Nat.gcd_pos_of_pos_right _ (by norm_num)
      by_cases hq2 : Nat.card F = 2
      · have hq2' : Fintype.card F = 2 := by
          simpa [Nat.card_eq_fintype_card] using hq2
        norm_num [hq2']
      · have hq3 : 3 ≤ Nat.card F := by omega
        have hdle : Nat.gcd (Nat.card F - 1) 2 ≤ 2 :=
          Nat.gcd_le_right _ (by norm_num)
        have hmul :
            2 * Nat.gcd (Nat.card F - 1) 2 ≤ Nat.card F + 1 := by omega
        have htwo :
            2 ≤ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 :=
          (Nat.le_div_iff_mul_le hdpos).2 hmul
        omega
    let : IsCyclic nonsplitTorus.range := hnonsplitTorus_cyclic
    obtain ⟨t, ht⟩ := IsCyclic.exists_generator (α := nonsplitTorus.range)
    have ht_ne : t ≠ 1 := by
      intro ht_one
      have hall_one : ∀ u : nonsplitTorus.range, u = 1 := by
        intro u
        simpa [ht_one] using ht u
      have : Subsingleton nonsplitTorus.range :=
        ⟨fun u v => (hall_one u).trans (hall_one v).symm⟩
      have hcard_one : Nat.card nonsplitTorus.range = 1 := Nat.card_unique
      omega
    rcases t.property with ⟨aK, haK⟩
    have haK_not_ker : aK ∉ nonsplitTorus.ker := by
      intro hak
      apply ht_ne
      apply Subtype.ext
      change (t : PSL2MatrixGroup F) = 1
      rw [← haK]
      exact hak
    have hconj_mem :
        (QuotientGroup.mk' (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) F))) A *
              nonsplitTorus aK *
                ((QuotientGroup.mk' (Subgroup.center
                  (Matrix.SpecialLinearGroup (Fin 2) F))) A)⁻¹ ∈
          nonsplitTorus.range :=
      (Subgroup.mem_normalizer_iff.mp hA (nonsplitTorus aK)).mp
        ⟨aK, rfl⟩
    exact hnonsplit_lift_classification_of_conj
      A aK haK_not_ker hconj_mem
  have hnonsplit_normalizer_sub_candidate :
      Subgroup.normalizer (nonsplitTorus.range : Set _) ≤
        nonsplitDihedralCandidate := by
    intro g hg
    refine QuotientGroup.induction_on g ?_ hg
    intro A hA
    rcases hnonsplit_normalizer_lift_classification A hA with
      ⟨x, hx⟩ | ⟨x, hx⟩
    · have hxT : nonsplitTorus x ∈ nonsplitTorus.range := ⟨x, rfl⟩
      change (QuotientGroup.mk' (Subgroup.center
        (Matrix.SpecialLinearGroup (Fin 2) F))) A ∈
          nonsplitDihedralCandidate
      rw [hx]
      exact (show nonsplitTorus.range ≤ nonsplitDihedralCandidate from
        le_sup_left) hxT
    · have hxT : nonsplitTorus x ∈ nonsplitTorus.range := ⟨x, rfl⟩
      have hfrob : frobPSL ∈ Subgroup.zpowers frobPSL :=
        Subgroup.mem_zpowers frobPSL
      change (QuotientGroup.mk' (Subgroup.center
        (Matrix.SpecialLinearGroup (Fin 2) F))) A ∈
          nonsplitDihedralCandidate
      rw [hx]
      change nonsplitTorus x * frobPSL ∈ nonsplitDihedralCandidate
      exact nonsplitDihedralCandidate.mul_mem
        ((show nonsplitTorus.range ≤ nonsplitDihedralCandidate from
          le_sup_left) hxT)
        ((show Subgroup.zpowers frobPSL ≤ nonsplitDihedralCandidate from
          le_sup_right) hfrob)
  have hnonsplit_normalizer_eq_candidate :
      Subgroup.normalizer (nonsplitTorus.range : Set _) =
        nonsplitDihedralCandidate :=
    le_antisymm hnonsplit_normalizer_sub_candidate
      hnonsplitCandidate_le_normalizer
  have hnonsplit_weakTI :
      ∀ y : PSL2MatrixGroup F, y ∈ nonsplitTorus.range → y ≠ 1 →
        ∀ g : PSL2MatrixGroup F,
          g * y * g⁻¹ ∈ nonsplitTorus.range →
            g ∈ Subgroup.normalizer
              (nonsplitTorus.range : Set (PSL2MatrixGroup F)) := by
    intro y hy hy_ne g hgy
    rcases hy with ⟨aK, rfl⟩
    have haK_not_ker : aK ∉ nonsplitTorus.ker := by
      intro haK
      apply hy_ne
      exact haK
    refine QuotientGroup.induction_on g ?_ hgy
    intro A hAconj
    rcases hnonsplit_lift_classification_of_conj
        A aK haK_not_ker hAconj with ⟨x, hx⟩ | ⟨x, hx⟩
    · change (QuotientGroup.mk' (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) F))) A ∈
        Subgroup.normalizer (nonsplitTorus.range : Set _)
      rw [hx]
      change nonsplitTorus x ∈
        Subgroup.normalizer (nonsplitTorus.range : Set _)
      exact Subgroup.le_normalizer ⟨x, rfl⟩
    · change (QuotientGroup.mk' (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) F))) A ∈
        Subgroup.normalizer (nonsplitTorus.range : Set _)
      rw [hx]
      change nonsplitTorus x * frobPSL ∈
        Subgroup.normalizer (nonsplitTorus.range : Set _)
      have hxT : nonsplitTorus x ∈ nonsplitTorus.range := ⟨x, rfl⟩
      have hxN : nonsplitTorus x ∈
          Subgroup.normalizer
            (nonsplitTorus.range : Set (PSL2MatrixGroup F)) :=
        Subgroup.le_normalizer hxT
      have hfrobN : frobPSL ∈ Subgroup.normalizer
          (nonsplitTorus.range : Set (PSL2MatrixGroup F)) :=
        hfrobPSL_mem_normalizer
      exact (Subgroup.normalizer
          (nonsplitTorus.range : Set (PSL2MatrixGroup F))).mul_mem
        hxN hfrobN
  have hnonsplit_comm {x y : PSL2MatrixGroup F}
      (hx : x ∈ nonsplitTorus.range)
      (hy : y ∈ nonsplitTorus.range) : Commute x y := by
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    change nonsplitTorus a * nonsplitTorus b =
      nonsplitTorus b * nonsplitTorus a
    simp only [← map_mul]
    rw [mul_comm]
  have hnonsplit_normalizer_eq_candidate_of_le
      (R : Subgroup (PSL2MatrixGroup F))
      (hR_le : R ≤ nonsplitTorus.range) (hR_ne : R ≠ ⊥) :
      Subgroup.normalizer (R : Set _) =
        nonsplitDihedralCandidate := by
    apply le_antisymm
    · intro g hg
      apply hnonsplit_normalizer_sub_candidate
      obtain ⟨r, hr_ne_one⟩ :=
        Subgroup.ne_bot_iff_exists_ne_one.mp hR_ne
      have hr_ne_one' : (r : PSL2MatrixGroup F) ≠ 1 := by
        intro hr
        apply hr_ne_one
        apply Subtype.ext
        exact hr
      have hgr : g * (r : PSL2MatrixGroup F) * g⁻¹ ∈ R :=
        (Subgroup.mem_normalizer_iff.mp hg (r : PSL2MatrixGroup F)).mp
          r.property
      exact hnonsplit_weakTI (r : PSL2MatrixGroup F)
        (hR_le r.property) hr_ne_one' g (hR_le hgr)
    · apply sup_le
      · intro t ht
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          have hcomm := hnonsplit_comm ht (hR_le hy)
          simpa [hcomm.eq, mul_assoc] using hy
        · intro hy
          have hy' : y = t⁻¹ * (t * y * t⁻¹) * t := by
            simp [mul_assoc]
          have hconjR : t * y * t⁻¹ ∈ R := hy
          have hcomm := hnonsplit_comm
            (nonsplitTorus.range.inv_mem ht) (hR_le hconjR)
          have hfixed :
              t⁻¹ * (t * y * t⁻¹) * t = t * y * t⁻¹ := by
            calc
              t⁻¹ * (t * y * t⁻¹) * t =
                  (t * y * t⁻¹) * t⁻¹ * t := by rw [hcomm.eq]
              _ = t * y * t⁻¹ := by group
          rw [hy', hfixed]
          exact hconjR
      · apply Subgroup.zpowers_le.2
        rw [Subgroup.mem_normalizer_iff]
        intro y
        constructor
        · intro hy
          rcases hR_le hy with ⟨a, ha⟩
          have hy_inv : y⁻¹ ∈ R := R.inv_mem hy
          have hconj : frobPSL * y * frobPSL⁻¹ = y⁻¹ := by
            rw [← ha]
            simpa using hfrobPSL_conj a
          rw [hconj]
          exact hy_inv
        · intro hy
          have hyT : frobPSL * y * frobPSL⁻¹ ∈
              nonsplitTorus.range := hR_le hy
          rcases hyT with ⟨a, ha⟩
          have hrecover : y = nonsplitTorus a⁻¹ := by
            calc
              y = frobPSL⁻¹ *
                  (frobPSL * y * frobPSL⁻¹) * frobPSL := by
                    simp [mul_assoc]
              _ = frobPSL⁻¹ * nonsplitTorus a * frobPSL := by
                    rw [← ha]
              _ = nonsplitTorus a⁻¹ := by
                have hfrob_inv : frobPSL⁻¹ = frobPSL :=
                  (eq_inv_of_mul_eq_one_left
                    (by simpa [pow_two] using hfrobPSL_sq)).symm
                simpa [hfrob_inv] using hfrobPSL_conj a
          have hy_inv : (frobPSL * y * frobPSL⁻¹)⁻¹ ∈ R :=
            R.inv_mem hy
          rw [hrecover]
          rw [← ha] at hy_inv
          simpa using hy_inv
  refine ⟨nonsplitTorus.range, hnonsplitTorus_cyclic,
    hnonsplit_range_card, ?_, ?_, hnonsplit_weakTI, ?_⟩
  · rw [hnonsplit_normalizer_eq_candidate, hnonsplitCandidate_card,
      hnonsplit_range_card]
  · refine ⟨frobPSL, hfrobPSL_mem_normalizer,
      hfrobPSL_not_mem_torus, ?_, ?_, ?_, ?_⟩
    · simpa [pow_two] using hfrobPSL_sq
    · intro t ht
      rcases ht with ⟨a, rfl⟩
      simpa using hfrobPSL_conj a
    · simpa [nonsplitDihedralCandidate] using
        hnonsplitCandidate_card_raw
    · intro R hR hRne
      simpa [nonsplitDihedralCandidate] using
        hnonsplit_normalizer_eq_candidate_of_le R hR hRne
  · intro A _hdisc_nonzero heigen
    let qSL : Matrix.SpecialLinearGroup (Fin 2) F →* PSL2MatrixGroup F :=
      QuotientGroup.mk' (Subgroup.center
        (Matrix.SpecialLinearGroup (Fin 2) F))
    let M : Matrix (Fin 2) (Fin 2) F := A
    let χ : Polynomial F := M.charpoly
    have hχdeg : χ.natDegree = 2 := by
      simp [χ, M]
    have hχne : χ ≠ 0 := by
      exact (Matrix.charpoly_monic M).ne_zero
    have hno_root (μ : F) : ¬ χ.IsRoot μ := by
      intro hroot
      have hdet_zero :
          (Matrix.scalar (Fin 2) μ - M).det = 0 := by
        rw [← Matrix.eval_charpoly]
        exact hroot
      obtain ⟨v, hv_ne, hv⟩ :=
        Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
      apply heigen
      refine ⟨μ, v, hv_ne, ?_⟩
      have hscalar :
          (Matrix.scalar (Fin 2) μ).mulVec v = μ • v := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, hscalar] at hv
      exact (sub_eq_zero.mp hv).symm
    have hχroots : χ.roots = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro μ hμ
      exact hno_root μ ((Polynomial.mem_roots hχne).mp hμ)
    have hχirreducible : Irreducible χ := by
      apply ((Matrix.charpoly_monic M).irreducible_iff_roots_eq_zero_of_degree_le_three
        (by rw [hχdeg]) (by rw [hχdeg]; norm_num)).mpr
      exact hχroots
    have : Fact (Irreducible χ) := ⟨hχirreducible⟩
    let : Algebra F (AdjoinRoot χ) := AdjoinRoot.instAlgebra χ
    let : Module F (AdjoinRoot χ) := Algebra.toModule
    have hfinrankL : Module.finrank F (AdjoinRoot χ) = 2 := by
      calc
        Module.finrank F (AdjoinRoot χ) =
            (AdjoinRoot.powerBasis hχne).dim :=
          (AdjoinRoot.powerBasis hχne).finrank
        _ = χ.natDegree := AdjoinRoot.powerBasis_dim hχne
        _ = 2 := hχdeg
    let eL : AdjoinRoot χ ≃ₐ[F] E :=
      FiniteField.algEquivExtension F p 2 (AdjoinRoot χ) hfinrankL
    let α : E := eL (AdjoinRoot.root χ)
    have hα_root : (χ.map (algebraMap F E)).IsRoot α := by
      have hrootL := AdjoinRoot.isRoot_root χ
      have hrootE :
          ((χ.map (AdjoinRoot.of χ)).map eL.toRingEquiv.toRingHom).IsRoot
            (eL (AdjoinRoot.root χ)) := hrootL.map
      rw [Polynomial.map_map] at hrootE
      convert hrootE using 1
      congr 1
      ext r
      simp [eL]
    have hα_not_scalar (r : F) : algebraMap F E r ≠ α := by
      intro hr
      apply hno_root r
      apply (Polynomial.isRoot_map_iff
        ((algebraMap F E).injective)).mp
      rw [hr]
      exact hα_root
    have hdetA : M.det = 1 := by
      exact A.property
    have hα_poly : α ^ 2 - algebraMap F E (Matrix.trace M) * α + 1 = 0 := by
      have h := hα_root
      simpa [Polynomial.IsRoot, χ, Matrix.charpoly_fin_two, hdetA] using h
    have hα_sq : α * α = algebraMap F E (Matrix.trace M) * α - 1 := by
      rw [pow_two] at hα_poly
      linear_combination hα_poly
    let αfamily : Fin 2 → E := ![α, 1]
    have hαLI : LinearIndependent F αfamily := by
      rw [linearIndependent_fin2]
      refine ⟨one_ne_zero, ?_⟩
      intro r hr
      exact hα_not_scalar r (by
        simpa [αfamily, Algebra.smul_def] using hr)
    have hfinrankE : Module.finrank F E = 2 := by
      simpa [E] using FiniteField.finrank_extension F p 2
    let bα : Module.Basis (Fin 2) F E :=
      basisOfLinearIndependentOfCardEqFinrank hαLI (by
        simp [hfinrankE])
    let v : Fin 2 → F := ![1, 0]
    let w : Fin 2 → F := M.mulVec v
    have hv_ne : v ≠ 0 := by
      intro hv
      have := congrFun hv 0
      simp [v] at this
    let Afamily : Fin 2 → (Fin 2 → F) := ![w, v]
    have hALI : LinearIndependent F Afamily := by
      rw [linearIndependent_fin2]
      refine ⟨hv_ne, ?_⟩
      intro μ hμ
      apply heigen
      refine ⟨μ, v, hv_ne, ?_⟩
      simpa [Afamily, w] using hμ.symm
    let bA : Module.Basis (Fin 2) F (Fin 2 → F) :=
      basisOfLinearIndependentOfCardEqFinrank hALI (by simp)
    have hbα_zero : bα 0 = α := by
      simp [bα, αfamily]
    have hbα_one : bα 1 = 1 := by
      simp [bα, αfamily]
    have hbA_zero : bA 0 = w := by
      simp [bA, Afamily]
    have hbA_one : bA 1 = v := by
      simp [bA, Afamily]
    let H : E ≃ₗ[F] (Fin 2 → F) := bα.equiv bA (Equiv.refl (Fin 2))
    have hH_basis (i : Fin 2) : H (bα i) = bA i := by
      simp [H]
    have hH_alpha : H α = w := by
      rw [← hbα_zero, hH_basis, hbA_zero]
    have hH_one : H 1 = v := by
      rw [← hbα_one, hH_basis, hbA_one]
    have hdet_coord :
        M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
      simpa [Matrix.det_fin_two] using hdetA
    have hAw : M.mulVec w = Matrix.trace M • w - v := by
      ext i
      fin_cases i
      · simp [w, v, Matrix.mulVec, dotProduct, Matrix.trace_fin_two]
        linear_combination -hdet_coord
      · simp [w, v, Matrix.mulVec, dotProduct, Matrix.trace_fin_two]
        ring
    have hlin :
        H.toLinearMap.comp (Algebra.lmul F E α) =
          M.mulVecLin.comp H.toLinearMap := by
      apply Module.Basis.ext bα
      intro i
      fin_cases i
      · change H (α * bα 0) = M.mulVec (H (bα 0))
        rw [hbα_zero, hH_alpha]
        calc
          H (α * α) = H (algebraMap F E (Matrix.trace M) * α - 1) :=
            congrArg H hα_sq
          _ = Matrix.trace M • H α - H 1 := by
            change H (Matrix.trace M • α - 1) = _
            rw [map_sub, map_smul]
          _ = Matrix.trace M • w - v := by rw [hH_alpha, hH_one]
          _ = M.mulVec w := hAw.symm
      · change H (α * bα 1) = M.mulVec (H (bα 1))
        rw [hbα_one, mul_one, hH_alpha, hH_one]
    let std : Module.Basis (Fin 2) F (Fin 2 → F) := Pi.basisFun F (Fin 2)
    let D : Matrix (Fin 2) (Fin 2) F :=
      LinearMap.toMatrix b std H.toLinearMap
    let B : Matrix (Fin 2) (Fin 2) F := Algebra.leftMulMatrix b α
    have hMmatrix : LinearMap.toMatrix std std M.mulVecLin = M := by
      change LinearMap.toMatrix' (Matrix.toLin' M) = M
      exact LinearMap.toMatrix'_toLin' M
    have hMD : M * D = D * B := by
      calc
        M * D =
            LinearMap.toMatrix std std M.mulVecLin *
              LinearMap.toMatrix b std H.toLinearMap := by rw [hMmatrix]
        _ = LinearMap.toMatrix b std
            (M.mulVecLin.comp H.toLinearMap) :=
          (LinearMap.toMatrix_comp b std std M.mulVecLin H.toLinearMap).symm
        _ = LinearMap.toMatrix b std
            (H.toLinearMap.comp (Algebra.lmul F E α)) := by rw [hlin]
        _ = LinearMap.toMatrix b std H.toLinearMap *
            LinearMap.toMatrix b b (Algebra.lmul F E α) :=
          LinearMap.toMatrix_comp b b std H.toLinearMap (Algebra.lmul F E α)
        _ = D * B := by rfl
    have hDunit : IsUnit D.det := by
      change IsUnit (LinearMap.toMatrix b std H.toLinearMap).det
      exact H.isUnit_det b std
    have hDne : D.det ≠ 0 := hDunit.ne_zero
    have hdet_eq := congrArg Matrix.det hMD
    rw [Matrix.det_mul, Matrix.det_mul] at hdet_eq
    have hBdet : B.det = 1 := by
      apply mul_left_cancel₀ hDne
      calc
        D.det * B.det = M.det * D.det := hdet_eq.symm
        _ = 1 * D.det := by rw [hdetA]
        _ = D.det * 1 := by simp
    have hnormα : Algebra.norm F α = 1 := by
      calc
        Algebra.norm F α = B.det := by
          simpa [B] using Algebra.norm_eq_matrix_det b α
        _ = 1 := hBdet
    have hαne : α ≠ 0 := by
      intro hα
      have := hnormα
      rw [hα, Algebra.norm_zero] at this
      exact zero_ne_one this
    let αunit : Eˣ := Units.mk0 α hαne
    let xK : K := ⟨αunit, by
      change normUnits αunit = 1
      apply Units.ext
      simpa [normUnits, αunit] using hnormα⟩
    obtain ⟨d, hd⟩ := hDunit
    obtain ⟨c, hc⟩ := hnormUnits_surjective d⁻¹
    have hcval : Algebra.norm F (c : E) = (d⁻¹ : Fˣ) := by
      have hc' := congrArg Units.val hc
      simpa [normUnits] using hc'
    let Lc : Matrix (Fin 2) (Fin 2) F := Algebra.leftMulMatrix b (c : E)
    let Gmat : Matrix (Fin 2) (Fin 2) F := D * Lc
    have hGdet : Gmat.det = 1 := by
      change (D * Lc).det = 1
      rw [Matrix.det_mul]
      change D.det * (Algebra.leftMulMatrix b (c : E)).det = 1
      rw [← Algebra.norm_eq_matrix_det b, hcval, ← hd]
      exact Units.mul_inv d
    let G : Matrix.SpecialLinearGroup (Fin 2) F := ⟨Gmat, hGdet⟩
    have hBLc : B * Lc = Lc * B := by
      calc
        B * Lc = Algebra.leftMulMatrix b (α * (c : E)) := by
          simp [B, Lc]
        _ = Algebra.leftMulMatrix b ((c : E) * α) := by rw [mul_comm]
        _ = Lc * B := by simp [B, Lc]
    have hMG : M * Gmat = Gmat * B := by
      calc
        M * Gmat = (M * D) * Lc := by simp [Gmat, Matrix.mul_assoc]
        _ = (D * B) * Lc := by rw [hMD]
        _ = D * (B * Lc) := by rw [Matrix.mul_assoc]
        _ = D * (Lc * B) := by rw [hBLc]
        _ = (D * Lc) * B := by rw [Matrix.mul_assoc]
        _ = Gmat * B := rfl
    have hxB :
        (nonsplitSL xK : Matrix.SpecialLinearGroup (Fin 2) F) =
          ⟨B, hBdet⟩ := by
      apply Subtype.ext
      rfl
    have hMGsl : A * G = G * nonsplitSL xK := by
      apply Subtype.ext
      change M * Gmat = Gmat * (nonsplitSL xK : Matrix.SpecialLinearGroup (Fin 2) F).1
      rw [hxB]
      exact hMG
    have hA_factor : A = G * nonsplitSL xK * G⁻¹ := by
      calc
        A = (A * G) * G⁻¹ := by simp
        _ = (G * nonsplitSL xK) * G⁻¹ := by rw [hMGsl]
    refine ⟨qSL G, ?_⟩
    refine ⟨nonsplitTorus xK, ⟨xK, rfl⟩, ?_⟩
    change qSL G * nonsplitTorus xK * (qSL G)⁻¹ = qSL A
    rw [hA_factor]
    simp [nonsplitTorus, qSL]
set_option maxHeartbeats 1000000 in

/-- Huppert II.8.4(a,b), retaining the Frobenius reflection and its inversion
action on the standard nonsplit torus. -/
theorem huppert_II_8_4_nonsplit_torus_reflection_data
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) :
    ∃ S : Subgroup (PSL2MatrixGroup F),
      ∃ w : PSL2MatrixGroup F,
      IsCyclic S ∧
      Nat.card S =
        (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      w ∈ Subgroup.normalizer (S : Set (PSL2MatrixGroup F)) ∧
      w ∉ S ∧
      w * w = 1 ∧
      (∀ t : PSL2MatrixGroup F, t ∈ S → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (S ⊔ Subgroup.zpowers w :
        Subgroup (PSL2MatrixGroup F)) = 2 * Nat.card S ∧
      ∀ R : Subgroup (PSL2MatrixGroup F), R ≤ S → R ≠ ⊥ →
        Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
          S ⊔ Subgroup.zpowers w := by
  obtain ⟨S, hS_cyclic, hS_card, _hS_normalizer,
      ⟨w, hwN, hwS, hwsq, hwinv, hcandidate_card, hnormalizer⟩,
      _hweakTI, _hcover⟩ := h84_nonsplit_torus_data hFcard
  exact ⟨S, w, hS_cyclic, hS_card, hwN, hwS, hwsq, hwinv,
    hcandidate_card, hnormalizer⟩

/-- Huppert II.8.4(a,b), for the canonical nonsplit torus and its normalizer. -/
theorem huppert_II_8_4_nonsplit_torus_normalizer_card
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) :
    ∃ S : Subgroup (PSL2MatrixGroup F),
      IsCyclic S ∧
      Nat.card S =
        (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      Nat.card (Subgroup.normalizer (S : Set (PSL2MatrixGroup F))) =
        2 * Nat.card S := by
  obtain ⟨S, hS_cyclic, hS_card, hS_normalizer, _, _, _⟩ :=
    h84_nonsplit_torus_data hFcard
  exact ⟨S, hS_cyclic, hS_card, hS_normalizer⟩

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonPSL2Partition.lean (1188 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# The three-family partition of PSL(2,q)

This module isolates Huppert II.8.5(a): nonidentity elements lie in unique
conjugates of a Sylow subgroup, the split torus, or the nonsplit torus.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open BenderSuzuki.External
open scoped Pointwise
open scoped LinearAlgebra.Projectivization

universe u v

private theorem hconjugate_family_unique_of_weak_ti
    {G : Type u} [Group G] (U : Subgroup G)
    (hweakTI : ∀ y : G, y ∈ U → y ≠ 1 → ∀ g : G,
      g * y * g⁻¹ ∈ U → g ∈ Subgroup.normalizer (U : Set G)) :
    ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ U.map (MulAut.conj g₁).toMonoidHom →
      x ∈ U.map (MulAut.conj g₂).toMonoidHom →
      U.map (MulAut.conj g₁).toMonoidHom =
        U.map (MulAut.conj g₂).toMonoidHom := by
  intro x hx g₁ g₂ hx₁ hx₂
  rcases hx₁ with ⟨a, haU, ha⟩
  rcases hx₂ with ⟨b, hbU, hb⟩
  have ha' : g₁ * a * g₁⁻¹ = x := by
    simpa [MulAut.conj_apply] using ha
  have hb' : g₂ * b * g₂⁻¹ = x := by
    simpa [MulAut.conj_apply] using hb
  have ha_ne : a ≠ 1 := by
    intro ha_one
    apply hx
    rw [← ha']
    simp [ha_one]
  have hb_ne : b ≠ 1 := by
    intro hb_one
    apply hx
    rw [← hb']
    simp [hb_one]
  let g : G := g₁⁻¹ * g₂
  have hconj : g * b * g⁻¹ = a := by
    change (g₁⁻¹ * g₂) * b * (g₁⁻¹ * g₂)⁻¹ = a
    calc
      (g₁⁻¹ * g₂) * b * (g₁⁻¹ * g₂)⁻¹ =
          g₁⁻¹ * (g₂ * b * g₂⁻¹) * g₁ := by group
      _ = g₁⁻¹ * x * g₁ := by rw [hb']
      _ = a := by rw [← ha']; group
  have hgN : g ∈ Subgroup.normalizer (U : Set G) :=
    hweakTI b hbU hb_ne g (by simpa [hconj] using haU)
  have hmapg :
      U.map (MulAut.conj g).toMonoidHom = U := by
    rw [← Subgroup.conjAct_pointwise_smul_iff] at hgN
    change U.map (MulAut.conj g).toMonoidHom = U at hgN
    exact hgN
  have hgprod : g₁ * g = g₂ := by
    simp [g]
  calc
    U.map (MulAut.conj g₁).toMonoidHom =
        (U.map (MulAut.conj g).toMonoidHom).map
          (MulAut.conj g₁).toMonoidHom := by rw [hmapg]
    _ = U.map (MulAut.conj (g₁ * g)).toMonoidHom := by
      rw [Subgroup.map_map]
      congr 1
      ext y
      simp [MulAut.conj_apply, mul_assoc]
    _ = U.map (MulAut.conj g₂).toMonoidHom := by rw [hgprod]
private theorem hthree_family_unique_of_same_family
    {G : Type u} [Group G] [Finite G]
    (P U S : Subgroup G)
    (hPU : Nat.Coprime (Nat.card P) (Nat.card U))
    (hPS : Nat.Coprime (Nat.card P) (Nat.card S))
    (hUS : Nat.Coprime (Nat.card U) (Nat.card S))
    (hsameP : ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ P.map (MulAut.conj g₁).toMonoidHom →
      x ∈ P.map (MulAut.conj g₂).toMonoidHom →
      P.map (MulAut.conj g₁).toMonoidHom =
        P.map (MulAut.conj g₂).toMonoidHom)
    (hsameU : ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ U.map (MulAut.conj g₁).toMonoidHom →
      x ∈ U.map (MulAut.conj g₂).toMonoidHom →
      U.map (MulAut.conj g₁).toMonoidHom =
        U.map (MulAut.conj g₂).toMonoidHom)
    (hsameS : ∀ x : G, x ≠ 1 → ∀ g₁ g₂,
      x ∈ S.map (MulAut.conj g₁).toMonoidHom →
      x ∈ S.map (MulAut.conj g₂).toMonoidHom →
      S.map (MulAut.conj g₁).toMonoidHom =
        S.map (MulAut.conj g₂).toMonoidHom) :
    ∀ x : G, x ≠ 1 →
      ∀ T₁ T₂ : Subgroup G, x ∈ T₁ → x ∈ T₂ →
      ((∃ g, T₁ = P.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₁ = U.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₁ = S.map (MulAut.conj g).toMonoidHom)) →
      ((∃ g, T₂ = P.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₂ = U.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T₂ = S.map (MulAut.conj g).toMonoidHom)) →
      T₁ = T₂ := by
  intro x hx T₁ T₂ hx₁ hx₂ hT₁ hT₂
  rcases hT₁ with ⟨g₁, rfl⟩ | ⟨g₁, rfl⟩ | ⟨g₁, rfl⟩ <;>
    rcases hT₂ with ⟨g₂, rfl⟩ | ⟨g₂, rfl⟩ | ⟨g₂, rfl⟩
  · exact hsameP x hx g₁ g₂ hx₁ hx₂
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPU) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPS) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPU.symm) hx₁ hx₂)).elim
  · exact hsameU x hx g₁ g₂ hx₁ hx₂
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hUS) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := P)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hPS.symm) hx₁ hx₂)).elim
  · exact (hx (hmem_eq_one_of_coprime_card _ _ (by
      rw [Subgroup.card_map_of_injective (K := S)
          (f := (MulAut.conj g₁).toMonoidHom) (MulAut.conj g₁).injective,
        Subgroup.card_map_of_injective (K := U)
          (f := (MulAut.conj g₂).toMonoidHom) (MulAut.conj g₂).injective]
      exact hUS.symm) hx₁ hx₂)).elim
  · exact hsameS x hx g₁ g₂ hx₁ hx₂

set_option backward.isDefEq.respectTransparency false in
/-- Huppert II.8.5(a), with the covering and TI uniqueness clauses tied to
the same standard split and nonsplit tori. -/
theorem huppert_II_8_5_a_psl2_cover
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f)
    (P : Sylow p (PSL2MatrixGroup F)) :
    ∃ U S : Subgroup (PSL2MatrixGroup F),
      IsCyclic U ∧
      Nat.card U =
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      IsCyclic S ∧
      Nat.card S =
        (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      ∀ x : PSL2MatrixGroup F, x ≠ 1 →
        ∃! T : Subgroup (PSL2MatrixGroup F),
          x ∈ T ∧
            ((∃ g, T = (P : Subgroup (PSL2MatrixGroup F)).map
              (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T = U.map (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T = S.map (MulAut.conj g).toMonoidHom)) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have : CharP F p :=
    charP_of_card_eq_prime_pow (by simpa using hFcard)
  let qSL : Matrix.SpecialLinearGroup (Fin 2) F →* PSL2MatrixGroup F :=
    QuotientGroup.mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
  let unipotentSL :
      AddChar F (Matrix.SpecialLinearGroup (Fin 2) F) :=
    unipotentSLAddChar F
  let unipotent : AddChar F (PSL2MatrixGroup F) :=
    qSL.compAddChar unipotentSL
  have h_unipotent_injective : Function.Injective unipotent := by
    simpa [unipotent, qSL, unipotentSL, projectiveUnipotentAddChar] using
      projectiveUnipotentAddChar_injective F
  let U₀ : Subgroup (PSL2MatrixGroup F) := unipotent.toMonoidHom.range
  have hU₀card : Nat.card U₀ = Nat.card F := by
    let e : Multiplicative F ≃ U₀ :=
      Equiv.ofInjective unipotent.toMonoidHom h_unipotent_injective
    exact Nat.card_congr e.symm
  have hU₀_isPGroup : IsPGroup p U₀ := by
    apply IsPGroup.of_card
    rw [hU₀card, hFcard]
  obtain ⟨Q, hU₀_le_Q⟩ := hU₀_isPGroup.exists_le_sylow
  have hQcard : Nat.card (Q : Subgroup (PSL2MatrixGroup F)) = Nat.card F := by
    rcases huppert_II_8_2_a_sylow_equiv_additive hFcard Q with ⟨eQ⟩
    exact (Nat.card_congr eQ.toEquiv).symm
  have hU₀_eq_Q : U₀ = (Q : Subgroup (PSL2MatrixGroup F)) :=
    Subgroup.eq_of_le_of_card_ge hU₀_le_Q (by rw [hQcard, hU₀card])
  obtain ⟨kP, hkP⟩ := MulAction.exists_smul_eq
    (α := Sylow p (PSL2MatrixGroup F)) (PSL2MatrixGroup F) P Q
  have hP_to_U₀ :
      (P : Subgroup (PSL2MatrixGroup F)).map
        (MulAut.conj kP).toMonoidHom = U₀ := by
    have hkP' := congrArg
      (fun R : Sylow p (PSL2MatrixGroup F) =>
        (R : Subgroup (PSL2MatrixGroup F))) hkP
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def,
      ← hU₀_eq_Q] at hkP'
    exact hkP'
  have hupper_unipotent_conj
      (A : Matrix.SpecialLinearGroup (Fin 2) F)
      (hA10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0)
      (t : F) :
      A * unipotentSL t * A⁻¹ =
        unipotentSL
          ((A : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 * t) := by
    simpa [unipotentSL] using
      unipotentSLAddChar_conj_of_lowerLeft_eq_zero A hA10 t
  have hU₀_weakTI :
      ∀ y : PSL2MatrixGroup F, y ∈ U₀ → y ≠ 1 →
        ∀ g : PSL2MatrixGroup F,
          g * y * g⁻¹ ∈ U₀ →
            g ∈ Subgroup.normalizer (U₀ : Set (PSL2MatrixGroup F)) := by
    intro y hy hy_ne g hgy
    rcases hy with ⟨a, rfl⟩
    have ha_ne_zero : a.toAdd ≠ 0 := by
      intro ha_zero
      apply hy_ne
      change unipotent a.toAdd = 1
      rw [ha_zero]
      exact unipotent.map_zero_eq_one
    refine QuotientGroup.induction_on g ?_ hgy
    intro A hAconj
    rcases hAconj with ⟨b, hb⟩
    have hq :
        qSL (unipotentSL b.toAdd) =
          qSL (A * unipotentSL a.toAdd * A⁻¹) := by
      simpa [qSL, unipotent] using hb
    rcases (QuotientGroup.mk'_eq_mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).mp hq with
      ⟨z, hz, hzeq⟩
    have hzeqA :
        unipotentSL b.toAdd * z * A =
          A * unipotentSL a.toAdd := by
      calc
        unipotentSL b.toAdd * z * A =
            (A * unipotentSL a.toAdd * A⁻¹) * A := by rw [hzeq]
        _ = A * unipotentSL a.toAdd := by group
    let r : F := (z : Matrix (Fin 2) (Fin 2) F) 0 0
    have hscalar :
        Matrix.scalar (Fin 2) r =
          (z : Matrix.SpecialLinearGroup (Fin 2) F) := by
      simpa [r] using
        Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hz (0 : Fin 2)
    have hmat := congrArg Subtype.val hzeqA
    change (unipotentSL b.toAdd : Matrix (Fin 2) (Fin 2) F) *
        (z : Matrix (Fin 2) (Fin 2) F) *
          (A : Matrix (Fin 2) (Fin 2) F) =
      (A : Matrix (Fin 2) (Fin 2) F) *
        (unipotentSL a.toAdd : Matrix (Fin 2) (Fin 2) F) at hmat
    rw [← hscalar] at hmat
    have h10 := congrFun (congrFun hmat (1 : Fin 2)) (0 : Fin 2)
    have h11 := congrFun (congrFun hmat (1 : Fin 2)) (1 : Fin 2)
    simp [unipotentSL, Matrix.mul_apply] at h10 h11
    have hr_one : r = 1 := by
      by_cases hA10 : (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0
      · have hA11_ne :
            (A : Matrix (Fin 2) (Fin 2) F) 1 1 ≠ 0 := by
          intro hA11
          have hdet := A.property
          rw [Matrix.det_fin_two, hA10, hA11, mul_zero, mul_zero,
            sub_zero] at hdet
          exact zero_ne_one hdet
        apply mul_right_cancel₀ hA11_ne
        simpa [hA10, mul_assoc] using h11
      · apply mul_right_cancel₀ hA10
        simpa [mul_assoc] using h10
    have hA10 :
        (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
      have hprod :
          (A : Matrix (Fin 2) (Fin 2) F) 1 0 * a.toAdd = 0 := by
        simpa [hr_one, mul_comm, mul_left_comm, mul_assoc] using h11
      exact (mul_eq_zero.mp hprod).resolve_right ha_ne_zero
    have hmap_le :
        U₀.map (MulAut.conj (qSL A)).toMonoidHom ≤ U₀ := by
      intro v hv
      rcases hv with ⟨w, hw, rfl⟩
      rcases hw with ⟨t, rfl⟩
      refine ⟨Multiplicative.ofAdd
        ((A : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 * t.toAdd), ?_⟩
      change unipotent
          ((A : Matrix (Fin 2) (Fin 2) F) 0 0 ^ 2 * t.toAdd) =
        (MulAut.conj (qSL A)).toMonoidHom (unipotent t.toAdd)
      have hc := congrArg qSL
        (hupper_unipotent_conj A hA10 t.toAdd)
      simpa [qSL, unipotent, MulAut.conj_apply] using hc.symm
    have hmap_eq :
        U₀.map (MulAut.conj (qSL A)).toMonoidHom = U₀ := by
      apply Subgroup.eq_of_le_of_card_ge hmap_le
      rw [Subgroup.card_map_of_injective
        (K := U₀) (f := (MulAut.conj (qSL A)).toMonoidHom)
          (MulAut.conj (qSL A)).injective]
    rw [← Subgroup.conjAct_pointwise_smul_iff]
    exact hmap_eq
  have hU₀_same_family :=
    hconjugate_family_unique_of_weak_ti U₀ hU₀_weakTI
  have hprojective_TI_P :
      ∀ x : PSL2MatrixGroup F, x ≠ 1 → ∀ g₁ g₂,
        x ∈ (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₁).toMonoidHom →
        x ∈ (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₂).toMonoidHom →
        (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₁).toMonoidHom =
          (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₂).toMonoidHom := by
    have hmap (g : PSL2MatrixGroup F) :
        (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g).toMonoidHom =
          U₀.map (MulAut.conj (g * kP⁻¹)).toMonoidHom := by
      rw [← hP_to_U₀, Subgroup.map_map]
      congr 1
      ext y
      simp [MulAut.conj_apply, mul_assoc]
    intro x hx g₁ g₂ hx₁ hx₂
    rw [hmap g₁] at hx₁ ⊢
    rw [hmap g₂] at hx₂ ⊢
    exact hU₀_same_family x hx (g₁ * kP⁻¹) (g₂ * kP⁻¹) hx₁ hx₂
  let splitTorusSL : Fˣ →* Matrix.SpecialLinearGroup (Fin 2) F :=
    splitTorusSLHom F
  let splitTorus : Fˣ →* PSL2MatrixGroup F :=
    qSL.comp splitTorusSL
  have hsplit_props :
      IsCyclic splitTorus.range ∧
        Nat.card splitTorus.range =
          (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
    have hf_ne_zero : f ≠ 0 :=
      huppert_II_8_27_field_exponent_ne_zero hFcard
    have hcard_roots :
          Nat.card (rootsOfUnity 2 F) =
            Nat.gcd (Nat.card F - 1) 2 := by
        let e :=
          Equiv.Set.image ((↑) : Fˣ → F) (rootsOfUnity 2 F : Set Fˣ)
            Units.val_injective
        have he :
            Nat.card (rootsOfUnity 2 F) =
              Nat.card (((↑) : Fˣ → F) '' (rootsOfUnity 2 F : Set Fˣ)) :=
          Nat.card_congr e
        rw [Units.val_set_image_rootsOfUnity_two] at he
        by_cases hp_two : p = 2
        · have htwo : (2 : F) = 0 := by
            subst p
            exact CharP.cast_eq_zero F 2
          have hneg_one : (-1 : F) = 1 := by
            apply (neg_eq_iff_add_eq_zero).2
            have hone_add_one : (1 : F) + 1 = 0 := by
              rw [show (1 : F) + 1 = 2 by norm_num, htwo]
            exact hone_add_one
          have hleft : Nat.card (rootsOfUnity 2 F) = 1 := by
            simpa [hneg_one] using he
          have hq_even : Even (Nat.card F) := by
            obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hf_ne_zero
            rw [hFcard, hp_two, hk, pow_succ]
            use 2 ^ k
            ring
          have hq_sub_one_odd : Odd (Nat.card F - 1) := by
            rw [← Nat.not_even_iff_odd]
            intro heven
            have hparity :=
              (Nat.even_sub (show 1 ≤ Nat.card F from (Finite.one_lt_card (α := F)).le)).mp
                heven
            exact Nat.not_even_one (hparity.mp hq_even)
          have hgcd : Nat.gcd (Nat.card F - 1) 2 = 1 :=
            Nat.coprime_iff_gcd_eq_one.mp hq_sub_one_odd.coprime_two_right
          rw [hleft, hgcd]
        · have hring_char_ne_two : ringChar F ≠ 2 := by
            rw [ringChar.eq F p]
            exact hp_two
          have hneg_one : (-1 : F) ≠ 1 :=
            Ring.neg_one_ne_one_of_char_ne_two hring_char_ne_two
          have hleft : Nat.card (rootsOfUnity 2 F) = 2 := by
            simpa [hneg_one, Ne.symm hneg_one] using he
          have hq_odd : Odd (Nat.card F) := by
            rw [hFcard]
            exact ((Fact.out : p.Prime).odd_of_ne_two hp_two).pow
          have htwo_dvd : 2 ∣ Nat.card F - 1 := by
            rcases hq_odd with ⟨k, hk⟩
            use k
            omega
          have hgcd : Nat.gcd (Nat.card F - 1) 2 = 2 :=
            Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
              (Nat.dvd_gcd htwo_dvd (dvd_refl 2))
          rw [hleft, hgcd]
    have hsplit_mem_ker_iff (a : Fˣ) :
        a ∈ splitTorus.ker ↔ a ∈ rootsOfUnity 2 F := by
      rw [MonoidHom.mem_ker, mem_rootsOfUnity]
      constructor
      · intro ha
        have hcenter :
            splitTorusSL a ∈
              Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
          (QuotientGroup.eq_one_iff (splitTorusSL a)).mp ha
        have hscalar :=
          Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center hcenter (0 : Fin 2)
        have ha_inv_val := congrFun (congrFun hscalar (1 : Fin 2)) (1 : Fin 2)
        have ha_inv : a = a⁻¹ := by
          apply Units.ext
          simpa [splitTorusSL] using ha_inv_val
        simpa [pow_two] using (eq_inv_iff_mul_eq_one.mp ha_inv)
      · intro ha
        apply (QuotientGroup.eq_one_iff (splitTorusSL a)).mpr
        rw [Matrix.SpecialLinearGroup.mem_center_iff]
        refine ⟨(a : F), ?_, ?_⟩
        · simpa using congrArg Units.val ha
        · have ha_inv : a = a⁻¹ :=
            eq_inv_iff_mul_eq_one.mpr (by simpa [pow_two] using ha)
          have ha_inv_val : (a : F) = (a⁻¹ : F) := by
            simpa using congrArg Units.val ha_inv
          simpa [splitTorusSL] using
            splitTorusSLHom_eq_scalar_of_val_eq_inv a ha_inv_val
    have hsplit_ker_eq : splitTorus.ker = rootsOfUnity 2 F := by
      ext a
      exact hsplit_mem_ker_iff a
    have hsplit_ker_card :
        Nat.card splitTorus.ker = Nat.gcd (Nat.card F - 1) 2 := by
      rw [hsplit_ker_eq, hcard_roots]
    have hsplit_range_mul :
        Nat.card splitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
          Nat.card F - 1 := by
      calc
        Nat.card splitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
            splitTorus.ker.index * Nat.card splitTorus.ker := by
          rw [Subgroup.index_ker, hsplit_ker_card]
        _ = Nat.card Fˣ := splitTorus.ker.index_mul_card
        _ = Nat.card F - 1 := by
          simpa [Nat.card_eq_fintype_card] using (Fintype.card_units (α := F))
    have hsplit_range_card :
        Nat.card splitTorus.range =
          (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
      apply Nat.eq_div_of_mul_eq_left
      · rw [← hcard_roots]
        exact Nat.ne_of_gt Nat.card_pos
      · exact hsplit_range_mul
    have hsplit_range_cyclic : IsCyclic splitTorus.range := by
      have hUnitsCyclic : IsCyclic Fˣ := by
        let : IsCyclic (⊤ : Subgroup Fˣ) := isCyclic_subgroup_units ⊤
        exact isCyclic_of_surjective
          ((⊤ : Subgroup Fˣ).subtype) (by
            intro a
            exact ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩)
      let : IsCyclic Fˣ := hUnitsCyclic
      exact isCyclic_of_surjective splitTorus.rangeRestrict
        splitTorus.rangeRestrict_surjective
    exact ⟨hsplit_range_cyclic, hsplit_range_card⟩
  have h85_split_semisimple
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (hdisc_nonzero :
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) ^ 2 ≠ (4 : F))
    (heigen : ∃ (μ : F) (v : Fin 2 → F), v ≠ 0 ∧
      (A : Matrix (Fin 2) (Fin 2) F).mulVec v = μ • v) :
    ∃ g : PSL2MatrixGroup F,
      qSL A ∈ splitTorus.range.map (MulAut.conj g).toMonoidHom := by
    classical
    let trA : F := Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)
    change trA ^ 2 ≠ (4 : F) at hdisc_nonzero
    rcases heigen with ⟨μ, v, hv_ne, hAv⟩
    have hμ_ne : μ ≠ 0 := by
      intro hμ
      subst μ
      have hzero :
          (A : Matrix (Fin 2) (Fin 2) F).mulVec v = 0 := by
        simpa using hAv
      have hrecover :
          ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F) :
            Matrix (Fin 2) (Fin 2) F).mulVec
              ((A : Matrix (Fin 2) (Fin 2) F).mulVec v) = v := by
        calc
          _ = (((A⁻¹ * A : Matrix.SpecialLinearGroup (Fin 2) F) :
              Matrix (Fin 2) (Fin 2) F).mulVec v) :=
            Matrix.mulVec_mulVec v _ _
          _ = v := by rw [inv_mul_cancel]; simp
      apply hv_ne
      calc
        v = ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F) :
              Matrix (Fin 2) (Fin 2) F).mulVec
                ((A : Matrix (Fin 2) (Fin 2) F).mulVec v) := hrecover.symm
        _ = ((A⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F) :
              Matrix (Fin 2) (Fin 2) F).mulVec 0 := by rw [hzero]
        _ = 0 := by simp
    let a : Fˣ := Units.mk0 μ hμ_ne
    have hdetA :
        Matrix.det (A : Matrix (Fin 2) (Fin 2) F) = 1 := A.property
    have hkernel :
        (Matrix.scalar (Fin 2) μ -
          (A : Matrix (Fin 2) (Fin 2) F)).mulVec v = 0 := by
      rw [Matrix.sub_mulVec]
      have hscalar :
          (Matrix.scalar (Fin 2) μ).mulVec v = μ • v := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      rw [hscalar, hAv, sub_self]
    have hdet_zero :
        (Matrix.scalar (Fin 2) μ -
          (A : Matrix (Fin 2) (Fin 2) F)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, hkernel⟩
    have hdet_formula (x : F) :
        (Matrix.scalar (Fin 2) x -
          (A : Matrix (Fin 2) (Fin 2) F)).det =
            x ^ 2 - trA * x + 1 := by
      calc
        _ = x ^ 2 - trA * x +
            Matrix.det (A : Matrix (Fin 2) (Fin 2) F) := by
              simp [Matrix.det_fin_two, Matrix.trace_fin_two, trA]
              have hdetCoord := hdetA
              rw [Matrix.det_fin_two] at hdetCoord
              linear_combination hdetCoord
        _ = _ := by rw [hdetA]
    have hpoly : μ ^ 2 - trA * μ + 1 = 0 := by
      rw [← hdet_formula]
      exact hdet_zero
    have htrace_mu : trA = μ + μ⁻¹ := by
      apply mul_right_cancel₀ hμ_ne
      calc
        trA * μ = μ ^ 2 + 1 := by
          linear_combination -hpoly
        _ = (μ + μ⁻¹) * μ := by
          field_simp [hμ_ne]
    have hμ_ne_inv : μ ≠ μ⁻¹ := by
      intro hμ
      apply hdisc_nonzero
      have hμ_sq : μ ^ 2 = 1 := by
        calc
          μ ^ 2 = μ * μ := by rw [pow_two]
          _ = μ * μ⁻¹ := congrArg (fun z : F => μ * z) hμ
          _ = 1 := mul_inv_cancel₀ hμ_ne
      rw [htrace_mu, ← hμ]
      calc
        (μ + μ) ^ 2 = 4 * μ ^ 2 := by ring
        _ = 4 := by rw [hμ_sq, mul_one]
    have hother_eigen :
        ∃ w : Fin 2 → F, w ≠ 0 ∧
          (A : Matrix (Fin 2) (Fin 2) F).mulVec w = μ⁻¹ • w := by
      have hpoly_inv : (μ⁻¹) ^ 2 - trA * μ⁻¹ + 1 = 0 := by
        rw [htrace_mu]
        field_simp [hμ_ne]
        ring
      have hdet_inv :
          (Matrix.scalar (Fin 2) μ⁻¹ -
            (A : Matrix (Fin 2) (Fin 2) F)).det = 0 := by
        rw [hdet_formula]
        exact hpoly_inv
      obtain ⟨w, hw_ne, hw⟩ :=
        Matrix.exists_mulVec_eq_zero_iff.mpr hdet_inv
      refine ⟨w, hw_ne, ?_⟩
      have hscalar :
          (Matrix.scalar (Fin 2) μ⁻¹).mulVec w = μ⁻¹ • w := by
        ext i
        fin_cases i <;> simp [Matrix.mulVec, dotProduct]
      rw [Matrix.sub_mulVec, hscalar] at hw
      exact (sub_eq_zero.mp hw).symm
    rcases hother_eigen with ⟨w, hw_ne, hAw⟩
    have hbasis_conjugates :
        ∃ G : Matrix.SpecialLinearGroup (Fin 2) F,
          A = G * splitTorusSL a * G⁻¹ := by
      let fA : Module.End F (Fin 2 → F) :=
        Matrix.mulVecLin (A : Matrix (Fin 2) (Fin 2) F)
      let eigenvalue : Fin 2 → F := ![μ, μ⁻¹]
      let eigenvector : Fin 2 → (Fin 2 → F) := ![v, w]
      have heigenvalue_injective : Function.Injective eigenvalue := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact (hμ_ne_inv (by simpa [eigenvalue] using hij)).elim
        · exact (hμ_ne_inv (by simpa [eigenvalue] using hij.symm)).elim
        · rfl
      have heigenvector :
          ∀ i, fA.HasEigenvector (eigenvalue i) (eigenvector i) := by
        intro i
        fin_cases i
        · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
          · simpa [fA, eigenvalue, eigenvector,
              Matrix.mulVecLin_apply] using hAv
          · simpa [eigenvector] using hv_ne
        · refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, ?_⟩
          · simpa [fA, eigenvalue, eigenvector,
              Matrix.mulVecLin_apply] using hAw
          · simpa [eigenvector] using hw_ne
      have hlinearIndependent :
          LinearIndependent F eigenvector :=
        Module.End.eigenvectors_linearIndependent' fA eigenvalue
          heigenvalue_injective eigenvector heigenvector
      let δ : F := v 0 * w 1 - w 0 * v 1
      have hδ_ne : δ ≠ 0 := by
        intro hδ
        have hcoeff := Fintype.linearIndependent_iff.mp hlinearIndependent
        by_cases hv1 : v 1 = 0
        · have hv0 : v 0 ≠ 0 := by
            intro hv0
            apply hv_ne
            funext i
            fin_cases i <;> assumption
          have hw1 : w 1 = 0 := by
            apply mul_left_cancel₀ hv0
            have : v 0 * w 1 = 0 := by
              simpa [δ, hv1] using hδ
            simpa using this
          let c : Fin 2 → F := ![w 0, -v 0]
          have hsum : ∑ i, c i • eigenvector i = 0 := by
            funext j
            fin_cases j
            all_goals simp [Fin.sum_univ_two, c, eigenvector, hv1, hw1,
              mul_comm]
            all_goals ring
          have hc := hcoeff c hsum 1
          exact hv0 (by simpa [c] using neg_eq_zero.mp hc)
        · let c : Fin 2 → F := ![w 1, -v 1]
          have hsum : ∑ i, c i • eigenvector i = 0 := by
            funext j
            fin_cases j
            · simpa [Fin.sum_univ_two, c, eigenvector, δ,
                sub_eq_add_neg, mul_comm] using hδ
            · simp [Fin.sum_univ_two, c, eigenvector]
              ring
          have hc := hcoeff c hsum 1
          exact hv1 (by simpa [c] using neg_eq_zero.mp hc)
      let G : Matrix.SpecialLinearGroup (Fin 2) F :=
        ⟨!![v 0, δ⁻¹ * w 0; v 1, δ⁻¹ * w 1], by
          rw [Matrix.det_fin_two]
          change v 0 * (δ⁻¹ * w 1) -
            (δ⁻¹ * w 0) * v 1 = 1
          calc
            _ = δ⁻¹ * δ := by simp [δ]; ring
            _ = 1 := inv_mul_cancel₀ hδ_ne⟩
      have hAG : A * G = G * splitTorusSL a := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j
        · simpa [G, splitTorusSL, Matrix.mul_apply, Matrix.mulVec,
            dotProduct, a, mul_comm] using congrFun hAv 0
        · have hw := congrFun hAw 0
          simp [Matrix.mulVec, dotProduct] at hw
          simp [G, splitTorusSL, Matrix.mul_apply, a]
          linear_combination δ⁻¹ * hw
        · simpa [G, splitTorusSL, Matrix.mul_apply, Matrix.mulVec,
            dotProduct, a, mul_comm] using congrFun hAv 1
        · have hw := congrFun hAw 1
          simp [Matrix.mulVec, dotProduct] at hw
          simp [G, splitTorusSL, Matrix.mul_apply, a]
          linear_combination δ⁻¹ * hw
      refine ⟨G, ?_⟩
      apply mul_right_cancel (b := G)
      calc
        A * G = G * splitTorusSL a := hAG
        _ = (G * splitTorusSL a * G⁻¹) * G := by group
    rcases hbasis_conjugates with ⟨G, hG⟩
    refine ⟨qSL G, ?_⟩
    refine ⟨splitTorus a, ⟨a, rfl⟩, ?_⟩
    change qSL G * splitTorus a * (qSL G)⁻¹ = qSL A
    rw [hG]
    simp [splitTorus, qSL]
  have h85_repeated_root
    (A : Matrix.SpecialLinearGroup (Fin 2) F)
    (hA_one : qSL A ≠ 1)
    (hdisc_zero :
      Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) ^ 2 = (4 : F)) :
    (∃ g : PSL2MatrixGroup F,
      qSL A ∈ U₀.map (MulAut.conj g).toMonoidHom) ∨
    (∃ g : PSL2MatrixGroup F,
      qSL A ∈ splitTorus.range.map (MulAut.conj g).toMonoidHom) := by
    classical
    let trA : F := Matrix.trace (A : Matrix (Fin 2) (Fin 2) F)
    change trA ^ 2 = (4 : F) at hdisc_zero
    by_cases hA_split : qSL A ∈ splitTorus.range
    · right
      refine ⟨1, ?_⟩
      exact ⟨qSL A, hA_split, by simp⟩
    · have hA_parabolic :
          ((A : Matrix (Fin 2) (Fin 2) F).IsParabolic) := by
        refine ⟨?_, ?_⟩
        · rintro ⟨r, hr⟩
          apply hA_one
          apply (QuotientGroup.eq_one_iff A).mpr
          rw [Matrix.SpecialLinearGroup.mem_center_iff]
          refine ⟨r, ?_, ?_⟩
          · have hdet := A.property
            rw [← hr, Matrix.det_fin_two] at hdet
            change r ^ 2 = 1
            simpa [pow_two] using hdet
          · exact hr
        · have hdisc : (A : Matrix (Fin 2) (Fin 2) F).discr = trA ^ 2 - (4 : F) := by
            simp [Matrix.discr_fin_two, trA, A.property]
          rw [hdisc, hdisc_zero, sub_self]
      have h85_repeated_root_fixed_line :
          ∃ v : Fin 2 → F, v ≠ 0 ∧
            ∃ μ : F, ((A : Matrix (Fin 2) (Fin 2) F).mulVec v = μ • v) := by
        have htrace :
            Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) = (2 : F) ∨
              Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) = -(2 : F) := by
          apply (sq_eq_sq_iff_eq_or_eq_neg).mp
          calc
            _ = (4 : F) := hdisc_zero
            _ = (2 : F) ^ 2 := by norm_num
        have hdet_coord :
            (A : Matrix (Fin 2) (Fin 2) F) 0 0 *
                (A : Matrix (Fin 2) (Fin 2) F) 1 1 -
              (A : Matrix (Fin 2) (Fin 2) F) 0 1 *
                (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 1 := by
          have hdetA := A.property
          change Matrix.det (A : Matrix (Fin 2) (Fin 2) F) = 1 at hdetA
          rw [Matrix.det_fin_two] at hdetA
          exact hdetA
        rcases htrace with htrace | htrace
        · have htrace_coord :
              (A : Matrix (Fin 2) (Fin 2) F) 0 0 +
                (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 2 := by
            simpa [Matrix.trace_fin_two] using htrace
          have hdet_zero :
              (Matrix.scalar (Fin 2) (1 : F) -
                (A : Matrix (Fin 2) (Fin 2) F)).det = 0 := by
            calc
              _ = 1 -
                  ((A : Matrix (Fin 2) (Fin 2) F) 0 0 +
                    (A : Matrix (Fin 2) (Fin 2) F) 1 1) +
                  ((A : Matrix (Fin 2) (Fin 2) F) 0 0 *
                      (A : Matrix (Fin 2) (Fin 2) F) 1 1 -
                    (A : Matrix (Fin 2) (Fin 2) F) 0 1 *
                      (A : Matrix (Fin 2) (Fin 2) F) 1 0) := by
                        simp [Matrix.det_fin_two]
                        ring
              _ = 0 := by rw [htrace_coord, hdet_coord]; ring
          obtain ⟨v, hv_ne, hv⟩ :=
            Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
          refine ⟨v, hv_ne, 1, ?_⟩
          have hscalar :
              (Matrix.scalar (Fin 2) (1 : F)).mulVec v = (1 : F) • v := by
            ext i
            fin_cases i <;> simp [Matrix.mulVec, dotProduct]
          rw [Matrix.sub_mulVec, hscalar] at hv
          exact (sub_eq_zero.mp hv).symm
        · have htrace_coord :
              (A : Matrix (Fin 2) (Fin 2) F) 0 0 +
                (A : Matrix (Fin 2) (Fin 2) F) 1 1 = -2 := by
            simpa [Matrix.trace_fin_two] using htrace
          have hdet_zero :
              (Matrix.scalar (Fin 2) (-1 : F) -
                (A : Matrix (Fin 2) (Fin 2) F)).det = 0 := by
            calc
              _ = 1 +
                  ((A : Matrix (Fin 2) (Fin 2) F) 0 0 +
                    (A : Matrix (Fin 2) (Fin 2) F) 1 1) +
                  ((A : Matrix (Fin 2) (Fin 2) F) 0 0 *
                      (A : Matrix (Fin 2) (Fin 2) F) 1 1 -
                    (A : Matrix (Fin 2) (Fin 2) F) 0 1 *
                      (A : Matrix (Fin 2) (Fin 2) F) 1 0) := by
                        simp [Matrix.det_fin_two]
                        ring
              _ = 0 := by rw [htrace_coord, hdet_coord]; ring
          obtain ⟨v, hv_ne, hv⟩ :=
            Matrix.exists_mulVec_eq_zero_iff.mpr hdet_zero
          refine ⟨v, hv_ne, -1, ?_⟩
          have hscalar :
              (Matrix.scalar (Fin 2) (-1 : F)).mulVec v = (-1 : F) • v := by
            ext i
            fin_cases i <;> simp [Matrix.mulVec, dotProduct]
          rw [Matrix.sub_mulVec, hscalar] at hv
          exact (sub_eq_zero.mp hv).symm
      have h85_repeated_root_jordan_basis :
          ∃ (G : Matrix.SpecialLinearGroup (Fin 2) F) (t : F),
            qSL A = qSL (G * unipotentSL t * G⁻¹) := by
        rcases h85_repeated_root_fixed_line with ⟨v, hv_ne, μ, heigen⟩
        have hw :
            ∃ w : Fin 2 → F, v 0 * w 1 - w 0 * v 1 = 1 := by
          by_cases hv0 : v 0 = 0
          · have hv1 : v 1 ≠ 0 := by
              intro hv1
              apply hv_ne
              funext i
              fin_cases i <;> assumption
            refine ⟨![(-(v 1)⁻¹), 0], ?_⟩
            simp [hv0, hv1]
          · refine ⟨![0, (v 0)⁻¹], ?_⟩
            simp [hv0]
        rcases hw with ⟨w, hw⟩
        let G : Matrix.SpecialLinearGroup (Fin 2) F :=
          ⟨!![v 0, w 0; v 1, w 1], by
            simpa [Matrix.det_fin_two] using hw⟩
        let e0 : Fin 2 → F := ![1, 0]
        have hG_e0 :
            (G : Matrix (Fin 2) (Fin 2) F).mulVec e0 = v := by
          ext i
          fin_cases i <;>
            simp [G, e0, Matrix.mulVec, dotProduct]
        let B : Matrix.SpecialLinearGroup (Fin 2) F :=
          G⁻¹ * A * G
        have hGinv_v :
            (G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1.mulVec v =
              e0 := by
          calc
            _ = (G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1.mulVec
                ((G : Matrix (Fin 2) (Fin 2) F).mulVec e0) := by
                  rw [hG_e0]
            _ = (((G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1 *
                (G : Matrix (Fin 2) (Fin 2) F)).mulVec e0) :=
                  Matrix.mulVec_mulVec e0 _ _
            _ = e0 := by
              change (((G⁻¹ * G : Matrix.SpecialLinearGroup (Fin 2) F) :
                Matrix (Fin 2) (Fin 2) F).mulVec e0) = e0
              rw [inv_mul_cancel]
              simp
        have hB_e0 :
            (B : Matrix (Fin 2) (Fin 2) F).mulVec e0 =
              μ • e0 := by
          calc
            _ = (G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1.mulVec
                ((A : Matrix (Fin 2) (Fin 2) F).mulVec
                  ((G : Matrix (Fin 2) (Fin 2) F).mulVec e0)) := by
                    simp only [B, Matrix.SpecialLinearGroup.coe_mul]
                    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = (G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1.mulVec
                ((A : Matrix (Fin 2) (Fin 2) F).mulVec v) := by
                  rw [hG_e0]
            _ = (G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1.mulVec
                (μ • v) := by rw [heigen]
            _ = μ •
                (G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F).1.mulVec v :=
                  Matrix.mulVec_smul _ _ _
            _ = μ • e0 := by rw [hGinv_v]
        have hB10 :
            (B : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
          have h := congrFun hB_e0 1
          simpa [e0, Matrix.mulVec, dotProduct] using h
        have hB_parabolic :
            (B : Matrix (Fin 2) (Fin 2) F).IsParabolic := by
          have h := (Matrix.isParabolic_conj'_iff
            (Matrix.SpecialLinearGroup.toGL G)
            (m := (A : Matrix (Fin 2) (Fin 2) F))).mpr
              hA_parabolic
          rw [← Matrix.coe_units_inv] at h
          have hcoe_inv :
              ((G⁻¹ : Matrix.SpecialLinearGroup (Fin 2) F) :
                  Matrix (Fin 2) (Fin 2) F) =
                (((Matrix.SpecialLinearGroup.toGL G)⁻¹ :
                    GL (Fin 2) F) :
                  Matrix (Fin 2) (Fin 2) F) := by
            exact congrArg
              (fun X : GL (Fin 2) F =>
                (X : Matrix (Fin 2) (Fin 2) F))
              (map_inv
                (Matrix.SpecialLinearGroup.toGL
                  (n := Fin 2) (R := F)) G)
          rw [← hcoe_inv] at h
          simpa [B] using h
        have hBdiag :
            (B : Matrix (Fin 2) (Fin 2) F) 0 0 =
              (B : Matrix (Fin 2) (Fin 2) F) 1 1 :=
          (Matrix.isParabolic_iff_of_upperTriangular hB10).mp
            hB_parabolic |>.1
        let a : F := (B : Matrix (Fin 2) (Fin 2) F) 0 0
        have ha_sq : a ^ 2 = 1 := by
          have hdetB := B.property
          change Matrix.det (B : Matrix (Fin 2) (Fin 2) F) = 1
            at hdetB
          rw [Matrix.det_fin_two, hB10, mul_zero, sub_zero,
            ← hBdiag] at hdetB
          simpa [a, pow_two] using hdetB
        have ha_ne : a ≠ 0 := by
          intro ha
          rw [ha, zero_pow (by norm_num)] at ha_sq
          exact zero_ne_one ha_sq
        let t : F :=
          a⁻¹ * (B : Matrix (Fin 2) (Fin 2) F) 0 1
        let z : Matrix.SpecialLinearGroup (Fin 2) F :=
          ⟨Matrix.scalar (Fin 2) a, by
            simpa [Matrix.det_fin_two, pow_two] using ha_sq⟩
        have hz_center :
            z ∈ Subgroup.center
              (Matrix.SpecialLinearGroup (Fin 2) F) := by
          rw [Matrix.SpecialLinearGroup.mem_center_iff]
          exact ⟨a, ha_sq, rfl⟩
        have hB_factor : B = z * unipotentSL t := by
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j
          · simp [z, t, unipotentSL, Matrix.mul_apply, a]
          · simp [z, t, unipotentSL, Matrix.mul_apply, a, ha_ne]
          · simp [z, t, unipotentSL, Matrix.mul_apply, hB10]
          · simp [z, t, unipotentSL, Matrix.mul_apply, a, hBdiag]
        have hqz : qSL z = 1 :=
          (QuotientGroup.eq_one_iff z).mpr hz_center
        have hqB : qSL B = qSL (unipotentSL t) := by
          rw [hB_factor, map_mul, hqz, one_mul]
        refine ⟨G, t, ?_⟩
        calc
          qSL A = qSL (G * B * G⁻¹) := by
            simp [B, mul_assoc]
          _ = qSL G * qSL B * qSL G⁻¹ := by simp
          _ = qSL G * qSL (unipotentSL t) * qSL G⁻¹ := by
            rw [hqB]
          _ = qSL (G * unipotentSL t * G⁻¹) := by simp
      have h85_repeated_root_nonsplit_unipotent :
          ∃ g : PSL2MatrixGroup F,
            qSL A ∈ U₀.map (MulAut.conj g).toMonoidHom := by
        rcases h85_repeated_root_jordan_basis with ⟨G, t, hG⟩
        refine ⟨qSL G, ?_⟩
        refine ⟨unipotent t, ⟨Multiplicative.ofAdd t, rfl⟩, ?_⟩
        rw [hG]
        change qSL G * qSL (unipotentSL t) * (qSL G)⁻¹ =
          qSL (G * unipotentSL t * G⁻¹)
        simp [qSL]
      exact Or.inl h85_repeated_root_nonsplit_unipotent
  obtain ⟨S, hS_cyclic, hS_card, _hS_normalizer, _hS_reflection,
      hS_weakTI,
      hS_noEigen⟩ :=
    h84_nonsplit_torus_data hFcard
  refine ⟨splitTorus.range, S, hsplit_props.1, hsplit_props.2,
    hS_cyclic, hS_card, ?_⟩
  have hprojective_cover :
      ∀ x : PSL2MatrixGroup F, x ≠ 1 →
        (∃ g, x ∈ (P : Subgroup (PSL2MatrixGroup F)).map
          (MulAut.conj g).toMonoidHom) ∨
        (∃ g, x ∈ splitTorus.range.map
          (MulAut.conj g).toMonoidHom) ∨
        (∃ g, x ∈ S.map (MulAut.conj g).toMonoidHom) := by
    intro x hx
    refine QuotientGroup.induction_on x ?_ hx
    intro A hxA
    have hA_ne : qSL A ≠ 1 := by
      simpa [qSL] using hxA
    by_cases hdisc_zero :
        Matrix.trace (A : Matrix (Fin 2) (Fin 2) F) ^ 2 = (4 : F)
    · rcases h85_repeated_root A hA_ne hdisc_zero with hU₀ | hsplit
      · rcases hU₀ with ⟨g, hg⟩
        left
        refine ⟨g * kP, ?_⟩
        have hmap :
            U₀.map (MulAut.conj g).toMonoidHom =
              (P : Subgroup (PSL2MatrixGroup F)).map
                (MulAut.conj (g * kP)).toMonoidHom := by
          rw [← hP_to_U₀, Subgroup.map_map]
          congr 1
          ext y
          simp [MulAut.conj_apply, mul_assoc]
        rw [← hmap]
        exact hg
      · exact Or.inr (Or.inl hsplit)
    · by_cases heigen : ∃ (μ : F) (v : Fin 2 → F), v ≠ 0 ∧
          (A : Matrix (Fin 2) (Fin 2) F).mulVec v = μ • v
      · exact Or.inr (Or.inl (h85_split_semisimple A hdisc_zero heigen))
      · exact Or.inr (Or.inr (by
          simpa [qSL] using hS_noEigen A hdisc_zero heigen))
  have hPcard :
      Nat.card (P : Subgroup (PSL2MatrixGroup F)) = Nat.card F := by
    obtain ⟨eP⟩ := huppert_II_8_2_a_sylow_equiv_additive hFcard P
    exact (Nat.card_congr eP.toEquiv).symm
  have hP_split_coprime :
      Nat.Coprime (Nat.card (P : Subgroup (PSL2MatrixGroup F)))
        (Nat.card splitTorus.range) := by
    rw [hPcard, hsplit_props.2]
    exact hq_coprime_split_order (Nat.card F) Nat.card_pos
  have hP_nonsplit_coprime :
      Nat.Coprime (Nat.card (P : Subgroup (PSL2MatrixGroup F)))
        (Nat.card S) := by
    rw [hPcard, hS_card]
    exact hq_coprime_nonsplit_order (Nat.card F) Nat.card_pos
  have hsplit_nonsplit_coprime :
      Nat.Coprime (Nat.card splitTorus.range) (Nat.card S) := by
    rw [hsplit_props.2, hS_card]
    exact hsplit_nonsplit_order_coprime (Nat.card F)
      (Finite.one_lt_card (α := F))
  have hsplit_weakTI :
      ∀ y : PSL2MatrixGroup F, y ∈ splitTorus.range → y ≠ 1 →
        ∀ g : PSL2MatrixGroup F,
          g * y * g⁻¹ ∈ splitTorus.range →
            g ∈ Subgroup.normalizer
              (splitTorus.range : Set (PSL2MatrixGroup F)) := by
    intro y hy hy_ne g hgy
    rcases hy with ⟨a, rfl⟩
    have ha_ne_inv : (a : F) ≠ (a⁻¹ : F) := by
      intro hai
      apply hy_ne
      change qSL (splitTorusSL a) = 1
      apply (QuotientGroup.eq_one_iff (splitTorusSL a)).mpr
      rw [Matrix.SpecialLinearGroup.mem_center_iff]
      have haiU : a = a⁻¹ := by
        apply Units.ext
        simpa using hai
      have ha_sq : (a : F) ^ 2 = 1 := by
        have hsqU := congrArg (fun u : Fˣ => (u : F))
          (eq_inv_iff_mul_eq_one.mp haiU)
        simpa [pow_two] using hsqU
      refine ⟨(a : F), ha_sq, ?_⟩
      simpa [splitTorusSL] using
        splitTorusSLHom_eq_scalar_of_val_eq_inv a hai
    refine QuotientGroup.induction_on g ?_ hgy
    intro A hAconj
    rcases hAconj with ⟨b, hb⟩
    have hq :
        qSL (splitTorusSL b) =
          qSL (A * splitTorusSL a * A⁻¹) := by
      simpa [qSL, splitTorus] using hb
    rcases (QuotientGroup.mk'_eq_mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).mp hq with
      ⟨z, hz, hzeq⟩
    have hzeqA :
        splitTorusSL b * z * A = A * splitTorusSL a := by
      calc
        splitTorusSL b * z * A =
            (A * splitTorusSL a * A⁻¹) * A := by rw [hzeq]
        _ = A * splitTorusSL a := by group
    have hscalar :=
      Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center
        hz (0 : Fin 2)
    have hmat := congrArg Subtype.val hzeqA
    change (!![(b : F), 0; 0, (b⁻¹ : F)] :
          Matrix (Fin 2) (Fin 2) F) *
        (z : Matrix (Fin 2) (Fin 2) F) *
          (A : Matrix (Fin 2) (Fin 2) F) =
      (A : Matrix (Fin 2) (Fin 2) F) *
        !![(a : F), 0; 0, (a⁻¹ : F)] at hmat
    rw [← hscalar] at hmat
    rcases split_matrix_diag_or_antidiag A a b
        ((z : Matrix (Fin 2) (Fin 2) F) 0 0)
        ha_ne_inv hmat with hdiag | hanti
    · rcases hdiag with ⟨h01, h10⟩
      have hmap_le :
          splitTorus.range.map
              (MulAut.conj (qSL A)).toMonoidHom ≤
            splitTorus.range := by
        intro v hv
        rcases hv with ⟨w, hw, rfl⟩
        rcases hw with ⟨c, rfl⟩
        refine ⟨c, ?_⟩
        have hcomm :
            A * splitTorusSL c = splitTorusSL c * A := by
          simpa [splitTorusSL] using
            mul_splitTorusSLHom_eq_splitTorusSLHom_mul_of_offDiagonal_eq_zero
              A h01 h10 c
        have hconj :
            A * splitTorusSL c * A⁻¹ = splitTorusSL c := by
          rw [hcomm]
          simp [mul_assoc]
        simpa [qSL, splitTorus, MulAut.conj_apply] using
          (congrArg qSL hconj).symm
      have hmap_eq :
          splitTorus.range.map
              (MulAut.conj (qSL A)).toMonoidHom =
            splitTorus.range := by
        apply Subgroup.eq_of_le_of_card_ge hmap_le
        rw [Subgroup.card_map_of_injective
          (K := splitTorus.range)
          (f := (MulAut.conj (qSL A)).toMonoidHom)
          (MulAut.conj (qSL A)).injective]
      rw [← Subgroup.conjAct_pointwise_smul_iff]
      exact hmap_eq
    · rcases hanti with ⟨h00, h11⟩
      have hmap_le :
          splitTorus.range.map
              (MulAut.conj (qSL A)).toMonoidHom ≤
            splitTorus.range := by
        intro v hv
        rcases hv with ⟨w, hw, rfl⟩
        rcases hw with ⟨c, rfl⟩
        refine ⟨c⁻¹, ?_⟩
        have hcomm :
            A * splitTorusSL c = splitTorusSL c⁻¹ * A := by
          simpa [splitTorusSL] using
            mul_splitTorusSLHom_eq_inv_mul_of_diagonal_eq_zero A h00 h11 c
        have hconj :
            A * splitTorusSL c * A⁻¹ = splitTorusSL c⁻¹ := by
          rw [hcomm]
          simp [mul_assoc]
        simpa [qSL, splitTorus, MulAut.conj_apply] using
          (congrArg qSL hconj).symm
      have hmap_eq :
          splitTorus.range.map
              (MulAut.conj (qSL A)).toMonoidHom =
            splitTorus.range := by
        apply Subgroup.eq_of_le_of_card_ge hmap_le
        rw [Subgroup.card_map_of_injective
          (K := splitTorus.range)
          (f := (MulAut.conj (qSL A)).toMonoidHom)
          (MulAut.conj (qSL A)).injective]
      rw [← Subgroup.conjAct_pointwise_smul_iff]
      exact hmap_eq
  have hprojective_TI_split :=
    hconjugate_family_unique_of_weak_ti splitTorus.range hsplit_weakTI
  have hprojective_TI_nonsplit :=
    hconjugate_family_unique_of_weak_ti S hS_weakTI
  have hprojective_TI_same_family :
      (∀ x : PSL2MatrixGroup F, x ≠ 1 → ∀ g₁ g₂,
        x ∈ (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₁).toMonoidHom →
        x ∈ (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₂).toMonoidHom →
        (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₁).toMonoidHom =
          (P : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g₂).toMonoidHom) ∧
      (∀ x : PSL2MatrixGroup F, x ≠ 1 → ∀ g₁ g₂,
        x ∈ splitTorus.range.map (MulAut.conj g₁).toMonoidHom →
        x ∈ splitTorus.range.map (MulAut.conj g₂).toMonoidHom →
        splitTorus.range.map (MulAut.conj g₁).toMonoidHom =
          splitTorus.range.map (MulAut.conj g₂).toMonoidHom) ∧
      (∀ x : PSL2MatrixGroup F, x ≠ 1 → ∀ g₁ g₂,
        x ∈ S.map (MulAut.conj g₁).toMonoidHom →
        x ∈ S.map (MulAut.conj g₂).toMonoidHom →
        S.map (MulAut.conj g₁).toMonoidHom =
          S.map (MulAut.conj g₂).toMonoidHom) := by
    exact ⟨hprojective_TI_P, hprojective_TI_split,
      hprojective_TI_nonsplit⟩
  have hprojective_TI :
      ∀ x : PSL2MatrixGroup F, x ≠ 1 →
        ∀ T₁ T₂ : Subgroup (PSL2MatrixGroup F),
          x ∈ T₁ → x ∈ T₂ →
          ((∃ g, T₁ = (P : Subgroup (PSL2MatrixGroup F)).map
              (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T₁ = splitTorus.range.map
              (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T₁ = S.map (MulAut.conj g).toMonoidHom)) →
          ((∃ g, T₂ = (P : Subgroup (PSL2MatrixGroup F)).map
              (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T₂ = splitTorus.range.map
              (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T₂ = S.map (MulAut.conj g).toMonoidHom)) →
          T₁ = T₂ := by
    rcases hprojective_TI_same_family with
      ⟨hsameP, hsameSplit, hsameS⟩
    exact hthree_family_unique_of_same_family
      (P : Subgroup (PSL2MatrixGroup F)) splitTorus.range S
      hP_split_coprime hP_nonsplit_coprime hsplit_nonsplit_coprime
      hsameP hsameSplit hsameS
  intro x hx
  rcases hprojective_cover x hx with hP | hU | hS
  · let T := (P : Subgroup (PSL2MatrixGroup F)).map
      (MulAut.conj hP.choose).toMonoidHom
    refine ⟨T, ⟨hP.choose_spec, Or.inl ⟨hP.choose, rfl⟩⟩, ?_⟩
    intro T' hT'
    exact hprojective_TI x hx T' T hT'.1 hP.choose_spec
      hT'.2 (Or.inl ⟨hP.choose, rfl⟩)
  · let T := splitTorus.range.map
      (MulAut.conj hU.choose).toMonoidHom
    refine ⟨T, ⟨hU.choose_spec, Or.inr (Or.inl ⟨hU.choose, rfl⟩)⟩, ?_⟩
    intro T' hT'
    exact hprojective_TI x hx T' T hT'.1 hU.choose_spec
      hT'.2 (Or.inr (Or.inl ⟨hU.choose, rfl⟩))
  · let T := S.map (MulAut.conj hS.choose).toMonoidHom
    refine ⟨T, ⟨hS.choose_spec, Or.inr (Or.inr ⟨hS.choose, rfl⟩)⟩, ?_⟩
    intro T' hT'
    exact hprojective_TI x hx T' T hT'.1 hS.choose_spec
      hT'.2 (Or.inr (Or.inr ⟨hS.choose, rfl⟩))

/-- Huppert II.8.5(a): the nonidentity elements of PSL(2,p^f) are
partitioned by the conjugates of a Sylow p-subgroup and the split and
nonsplit cyclic tori. -/
theorem huppert_II_8_5_a_psl2_partition
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f)
    (P : Sylow p (PSL2MatrixGroup F)) :
    ∃ U S : Subgroup (PSL2MatrixGroup F),
      IsCyclic U ∧
      Nat.card U =
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      IsCyclic S ∧
      Nat.card S =
        (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      ∀ x : PSL2MatrixGroup F, x ≠ 1 →
        ∃! T : Subgroup (PSL2MatrixGroup F),
          x ∈ T ∧
            ((∃ g, T = (P : Subgroup (PSL2MatrixGroup F)).map
              (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T = U.map (MulAut.conj g).toMonoidHom) ∨
            (∃ g, T = S.map (MulAut.conj g).toMonoidHom)) := by
  exact huppert_II_8_5_a_psl2_cover hFcard P

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonTorusNormalizer.lean (986 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Cyclic torus normalizers for Dickson's classification

This module isolates the maximal cyclic representatives and reflection/dihedral
normalizer package used in Huppert II.8.22.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open scoped Pointwise

universe u v

theorem huppert_II_8_22_maximal_cyclic_representatives
    {H : Type u} [Group H] [Finite H] (p : ℕ) :
    ∃ (r : ℕ) (Z : Fin r → Subgroup H),
      (∀ i, IsCyclic (Z i)) ∧
      (∀ i, 1 < Nat.card (Z i)) ∧
      (∀ i, Nat.Coprime p (Nat.card (Z i))) ∧
      (∀ i (W : Subgroup H), IsCyclic W → Z i ≤ W → W = Z i) ∧
      (∀ W : Subgroup H, IsCyclic W → 1 < Nat.card W →
        Nat.Coprime p (Nat.card W) →
        (∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) →
        ∃ i g, W = (Z i).map (MulAut.conj g).toMonoidHom) ∧
      (∀ i j g,
        (Z i).map (MulAut.conj g).toMonoidHom = Z j → i = j) := by
  classical
  let : MulAction H (Subgroup H) :=
    { smul := fun g W => W.map (MulAut.conj g).toMonoidHom
      one_smul := by
        intro W
        change W.map (MulAut.conj (1 : H)).toMonoidHom = W
        have h :
            (MulAut.conj (1 : H)).toMonoidHom = MonoidHom.id H := by
          ext x
          simp
        rw [h, Subgroup.map_id]
      mul_smul := by
        intro g h W
        change W.map (MulAut.conj (g * h)).toMonoidHom =
          (W.map (MulAut.conj h).toMonoidHom).map
            (MulAut.conj g).toMonoidHom
        rw [Subgroup.map_map]
        congr 1
        ext x
        simp [MulAut.conj_apply, mul_assoc] }
  have hcyclic_smul (g : H) (W : Subgroup H)
      (hW : IsCyclic W) : IsCyclic ↥(g • W : Subgroup H) := by
    let e : W ≃* ↥(g • W : Subgroup H) :=
      (MulAut.conj g).subgroupMap W
    let : IsCyclic W := hW
    rcases IsCyclic.exists_zpow_surjective (G := W) with ⟨x, hx⟩
    apply IsCyclic.mk
    refine ⟨e x, ?_⟩
    intro y
    obtain ⟨n, hn⟩ := hx (e.symm y)
    refine ⟨n, ?_⟩
    change (e x) ^ n = y
    rw [← map_zpow]
    simpa using congrArg e hn
  have hcard_smul (g : H) (W : Subgroup H) :
      Nat.card ↥(g • W : Subgroup H) = Nat.card W := by
    let e : W ≃* ↥(g • W : Subgroup H) :=
      (MulAut.conj g).subgroupMap W
    exact (Nat.card_congr e.toEquiv).symm
  have helig_smul (g : H) (W : Subgroup H)
      (hW : IsCyclic W ∧ 1 < Nat.card W ∧
        Nat.Coprime p (Nat.card W) ∧
        ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) :
      IsCyclic ↥(g • W : Subgroup H) ∧
        1 < Nat.card ↥(g • W : Subgroup H) ∧
        Nat.Coprime p (Nat.card ↥(g • W : Subgroup H)) ∧
        ∀ V : Subgroup H, IsCyclic V →
          (g • W : Subgroup H) ≤ V → V = (g • W : Subgroup H) := by
    refine ⟨hcyclic_smul g W hW.1, ?_, ?_, ?_⟩
    · simpa [hcard_smul g W] using hW.2.1
    · simpa [hcard_smul g W] using hW.2.2.1
    · intro V hV hle
      have hback_cyclic : IsCyclic ↥(g⁻¹ • V : Subgroup H) :=
        hcyclic_smul g⁻¹ V hV
      have hback_le : W ≤ (g⁻¹ • V : Subgroup H) := by
        have hmap := Subgroup.map_mono
          (f := (MulAut.conj g⁻¹).toMonoidHom) hle
        change (g⁻¹ • (g • W) : Subgroup H) ≤
          (g⁻¹ • V : Subgroup H) at hmap
        simpa using hmap
      have heq : (g⁻¹ • V : Subgroup H) = W :=
        hW.2.2.2 (g⁻¹ • V : Subgroup H) hback_cyclic hback_le
      have hfront := congrArg (fun T : Subgroup H => g • T) heq
      simpa using hfront
  let C := {W : Subgroup H //
    IsCyclic W ∧ 1 < Nat.card W ∧ Nat.Coprime p (Nat.card W) ∧
      ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W}
  let : MulAction H C :=
    { smul := fun g W =>
        ⟨g • (W : Subgroup H), helig_smul g W W.property⟩
      one_smul := by
        intro W
        apply Subtype.ext
        exact one_smul H (W : Subgroup H)
      mul_smul := by
        intro g h W
        apply Subtype.ext
        exact mul_smul g h (W : Subgroup H) }
  let O := Quotient (MulAction.orbitRel H C)
  let : Fintype O := Fintype.ofFinite O
  let r := Fintype.card O
  let e : Fin r ≃ O := (Fintype.equivFin O).symm
  let Z : Fin r → Subgroup H := fun i => ((e i).out : C)
  refine ⟨r, Z, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    exact ((e i).out : C).property.1
  · intro i
    exact ((e i).out : C).property.2.1
  · intro i
    exact ((e i).out : C).property.2.2.1
  · intro i W hW hle
    exact ((e i).out : C).property.2.2.2 W hW hle
  · intro W hW hWcard hWcop hWmax
    let c : C := ⟨W, hW, hWcard, hWcop, hWmax⟩
    let q : O := Quotient.mk (MulAction.orbitRel H C) c
    let i : Fin r := e.symm q
    have heq : e i = q := by simp [i]
    have hquot :
        Quotient.mk (MulAction.orbitRel H C) (e i).out =
          Quotient.mk (MulAction.orbitRel H C) c := by
      rw [Quotient.out_eq, heq]
    have hrel :
        (e i).out ∈ MulAction.orbit H c :=
      Quotient.exact hquot
    rcases MulAction.mem_orbit_iff.mp hrel with ⟨g, hg⟩
    refine ⟨i, g⁻¹, ?_⟩
    have hgval :
        (g • W : Subgroup H) = Z i := by
      have hg' := congrArg Subtype.val hg
      change (g • W : Subgroup H) = ((e i).out : C) at hg'
      exact hg'
    have hback :=
      congrArg (fun T : Subgroup H => g⁻¹ • T) hgval
    change W = (g⁻¹ • Z i : Subgroup H)
    simpa using hback
  · intro i j g hg
    let ci : C := (e i).out
    let cj : C := (e j).out
    have hgc : g • ci = cj := by
      apply Subtype.ext
      exact hg
    have hrel : ci ∈ MulAction.orbit H cj := by
      rw [MulAction.mem_orbit_iff]
      refine ⟨g⁻¹, ?_⟩
      rw [← hgc]
      simp
    have hq : e i = e j := by
      calc
        e i = Quotient.mk (MulAction.orbitRel H C) ci :=
          (Quotient.out_eq (e i)).symm
        _ = Quotient.mk (MulAction.orbitRel H C) cj :=
          Quotient.sound hrel
        _ = e j := Quotient.out_eq (e j)
    exact e.injective hq

theorem cyclic_le_unique_partition_family
    {G : Type*} [Group G]
    (Family : Subgroup G → Prop)
    (hpartition : ∀ x : G, x ≠ 1 →
      ∃! T : Subgroup G, x ∈ T ∧ Family T)
    {x : G} (hx : x ≠ 1)
    {T V : Subgroup G}
    (hxT : x ∈ T) (hTfamily : Family T)
    (hxV : x ∈ V) (hVcyclic : IsCyclic V) :
    V ≤ T := by
  let : IsCyclic V := hVcyclic
  rcases IsCyclic.exists_zpow_surjective (G := V) with ⟨v, hv⟩
  have hv_ne : (v : G) ≠ 1 := by
    intro hv_one
    obtain ⟨n, hn⟩ := hv ⟨x, hxV⟩
    have hnval : (v ^ n : V) = ⟨x, hxV⟩ := hn
    have hnval' := congrArg Subtype.val hnval
    change ((v : G) ^ n) = x at hnval'
    simp [hv_one] at hnval'
    exact hx hnval'.symm
  obtain ⟨Tv, hvTv, _hTv_unique⟩ := hpartition (v : G) hv_ne
  have hxTv : x ∈ Tv := by
    obtain ⟨n, hn⟩ := hv ⟨x, hxV⟩
    have hnval : (v : G) ^ n = x := congrArg Subtype.val hn
    have hvpow : (v : G) ^ n ∈ Tv := Tv.zpow_mem hvTv.1 n
    rwa [hnval] at hvpow
  have hTvT : Tv = T :=
    (hpartition x hx).unique ⟨hxTv, hvTv.2⟩ ⟨hxT, hTfamily⟩
  intro y hyV
  obtain ⟨n, hn⟩ := hv ⟨y, hyV⟩
  have hnval : (v : G) ^ n = y := congrArg Subtype.val hn
  have hypow : (v : G) ^ n ∈ Tv := Tv.zpow_mem hvTv.1 n
  rw [hTvT, hnval] at hypow
  exact hypow

private theorem equiv_torus_reflection_data
    {G : Type u} [Group G] [Finite G]
    (T0 : Subgroup G) (w0 : G)
    (hcyclic0 : IsCyclic T0)
    (hw0_normalizer : w0 ∈ Subgroup.normalizer (T0 : Set G))
    (hw0_not_mem : w0 ∉ T0) (hw0_sq : w0 * w0 = 1)
    (hw0_inv : ∀ t : G, t ∈ T0 → w0 * t * w0⁻¹ = t⁻¹)
    (hcard0 : Nat.card (T0 ⊔ Subgroup.zpowers w0 : Subgroup G) =
      2 * Nat.card T0)
    (hnormalizer0 : ∀ R : Subgroup G, R ≤ T0 → R ≠ ⊥ →
      Subgroup.normalizer (R : Set G) = T0 ⊔ Subgroup.zpowers w0)
    (e : G ≃* G) :
    let T := T0.map e.toMonoidHom
    let w := e w0
    IsCyclic T ∧
      w ∈ Subgroup.normalizer (T : Set G) ∧
      w ∉ T ∧
      w * w = 1 ∧
      (∀ t : G, t ∈ T → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (T ⊔ Subgroup.zpowers w : Subgroup G) = 2 * Nat.card T ∧
      ∀ R : Subgroup G, R ≤ T → R ≠ ⊥ →
        Subgroup.normalizer (R : Set G) = T ⊔ Subgroup.zpowers w := by
  dsimp only
  have hcyclic : IsCyclic (T0.map e.toMonoidHom) := by
    let : IsCyclic T0 := hcyclic0
    exact isCyclic_of_surjective (e.subgroupMap T0).toMonoidHom
      (e.subgroupMap T0).surjective
  have hw_normalizer :
      e w0 ∈ Subgroup.normalizer (T0.map e.toMonoidHom : Set G) := by
    have hw_map : e w0 ∈
        (Subgroup.normalizer (T0 : Set G)).map e.toMonoidHom :=
      Subgroup.mem_map_of_mem e.toMonoidHom hw0_normalizer
    rwa [Subgroup.map_equiv_normalizer_eq T0 e] at hw_map
  have hw_not_mem : e w0 ∉ T0.map e.toMonoidHom := by
    rw [Subgroup.mem_map_equiv]
    simpa using hw0_not_mem
  have hw_sq : e w0 * e w0 = 1 := by
    simpa using congrArg e hw0_sq
  have hw_inv : ∀ t : G, t ∈ T0.map e.toMonoidHom →
      e w0 * t * (e w0)⁻¹ = t⁻¹ := by
    intro t ht
    have ht0 : e.symm t ∈ T0 :=
      Subgroup.mem_map_equiv.mp ht
    simpa using congrArg e (hw0_inv (e.symm t) ht0)
  have hcard : Nat.card
      (T0.map e.toMonoidHom ⊔ Subgroup.zpowers (e w0) : Subgroup G) =
      2 * Nat.card (T0.map e.toMonoidHom) := by
    have heq : (T0 ⊔ Subgroup.zpowers w0).map e.toMonoidHom =
        T0.map e.toMonoidHom ⊔ Subgroup.zpowers (e w0) := by
      simpa using
        (Subgroup.map_sup T0 (Subgroup.zpowers w0) e.toMonoidHom).trans
          (congrArg (fun K : Subgroup G => T0.map e.toMonoidHom ⊔ K)
            (MonoidHom.map_zpowers e.toMonoidHom w0))
    calc
      Nat.card (T0.map e.toMonoidHom ⊔ Subgroup.zpowers (e w0) : Subgroup G) =
          Nat.card ((T0 ⊔ Subgroup.zpowers w0).map e.toMonoidHom) :=
        congrArg (fun K : Subgroup G => Nat.card K) heq.symm
      _ = Nat.card (T0 ⊔ Subgroup.zpowers w0 : Subgroup G) := by
        rw [Subgroup.card_map_of_injective e.injective]
      _ = 2 * Nat.card (T0 : Subgroup G) := hcard0
      _ = 2 * Nat.card (T0.map e.toMonoidHom) := by
        rw [Subgroup.card_map_of_injective e.injective]
  refine ⟨hcyclic, hw_normalizer, hw_not_mem, hw_sq, hw_inv, hcard, ?_⟩
  intro R hR_le hR_ne
  let R0 : Subgroup G := R.map e.symm.toMonoidHom
  have hR0_le : R0 ≤ T0 := by
    intro x hx
    have hex : e x ∈ R := by
      change x ∈ R.map e.symm.toMonoidHom at hx
      rwa [Subgroup.mem_map_equiv] at hx
    have hexT : e x ∈ T0.map e.toMonoidHom := hR_le hex
    rw [Subgroup.mem_map_equiv] at hexT
    simpa using hexT
  have hR0_ne : R0 ≠ ⊥ := by
    intro hR0
    apply hR_ne
    apply (Subgroup.map_eq_bot_iff_of_injective R
      (f := e.symm.toMonoidHom) e.symm.injective).mp
    exact hR0
  have hR0_map : R0.map e.toMonoidHom = R := by
    apply (Subgroup.map_symm_eq_iff_map_eq (K := R0) (e := e)).mp
    rfl
  have hmap := congrArg
    (fun K : Subgroup G => K.map e.toMonoidHom)
    (hnormalizer0 R0 hR0_le hR0_ne)
  change (Subgroup.normalizer (R0 : Set G)).map e.toMonoidHom =
    (T0 ⊔ Subgroup.zpowers w0).map e.toMonoidHom at hmap
  rw [Subgroup.map_equiv_normalizer_eq R0 e, hR0_map,
    Subgroup.map_sup, MonoidHom.map_zpowers] at hmap
  exact hmap

private theorem conjugate_torus_reflection_data
    {G : Type u} [Group G] [Finite G]
    (T0 : Subgroup G) (w0 : G)
    (hcyclic0 : IsCyclic T0)
    (hw0_normalizer : w0 ∈ Subgroup.normalizer (T0 : Set G))
    (hw0_not_mem : w0 ∉ T0) (hw0_sq : w0 * w0 = 1)
    (hw0_inv : ∀ t : G, t ∈ T0 → w0 * t * w0⁻¹ = t⁻¹)
    (hcard0 : Nat.card (T0 ⊔ Subgroup.zpowers w0 : Subgroup G) =
      2 * Nat.card T0)
    (hnormalizer0 : ∀ R : Subgroup G, R ≤ T0 → R ≠ ⊥ →
      Subgroup.normalizer (R : Set G) = T0 ⊔ Subgroup.zpowers w0)
    (g : G) :
    let T := T0.map (MulAut.conj g).toMonoidHom
    let w := MulAut.conj g w0
    IsCyclic T ∧
      w ∈ Subgroup.normalizer (T : Set G) ∧
      w ∉ T ∧
      w * w = 1 ∧
      (∀ t : G, t ∈ T → w * t * w⁻¹ = t⁻¹) ∧
      Nat.card (T ⊔ Subgroup.zpowers w : Subgroup G) = 2 * Nat.card T ∧
      ∀ R : Subgroup G, R ≤ T → R ≠ ⊥ →
        Subgroup.normalizer (R : Set G) = T ⊔ Subgroup.zpowers w := by
  exact equiv_torus_reflection_data T0 w0 hcyclic0 hw0_normalizer hw0_not_mem
    hw0_sq hw0_inv hcard0 hnormalizer0 (MulAut.conj g)

theorem relIndex_le_two_of_inter_eq
    {G : Type u} [Group G] [Finite G]
    (T B N A : Subgroup G)
    (hB_le : B ≤ N) (hinter : T ⊓ B = A)
    (hindex : T.relIndex N = 2) :
    A.relIndex B ≤ 2 := by
  rw [← hinter, Subgroup.inf_relIndex_right]
  rw [← hindex]
  exact Subgroup.relIndex_le_of_le_right hB_le (by
    rw [Subgroup.relIndex]
    exact Nat.card_pos.ne')

theorem relIndex_eq_two_of_card_eq_two_mul
    {G : Type u} [Group G] [Finite G]
    (T N : Subgroup G) (hT_le : T ≤ N)
    (hcard : Nat.card N = 2 * Nat.card T) :
    T.relIndex N = 2 := by
  rw [Subgroup.relIndex]
  have hsubcard : Nat.card (T.subgroupOf N) = Nat.card T :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hT_le).toEquiv
  have hmul := (T.subgroupOf N).index_mul_card
  rw [hsubcard, hcard] at hmul
  exact Nat.mul_right_cancel Nat.card_pos hmul

private theorem mulEquiv_dihedral_of_cyclic_reflection
    {G : Type u} [Group G] [Finite G]
    (C : Subgroup G) (hC : IsCyclic C) (w : G)
    (hw_not_mem : w ∉ C) (hw_sq : w * w = 1)
    (hw_inv : ∀ c : G, c ∈ C → w * c * w⁻¹ = c⁻¹)
    (hindex : C.index = 2) :
    Nonempty (G ≃* DihedralGroup (Nat.card C)) := by
  classical
  let e : Multiplicative (ZMod (Nat.card C)) ≃* C :=
    zmodCyclicMulEquiv hC
  let rot : ZMod (Nat.card C) → G := fun i =>
    (e (Multiplicative.ofAdd i) : C)
  have hrot_mem (i : ZMod (Nat.card C)) : rot i ∈ C :=
    (e (Multiplicative.ofAdd i)).property
  have hrot_add (i j : ZMod (Nat.card C)) :
      rot (i + j) = rot i * rot j := by
    exact congrArg Subtype.val (e.map_mul
      (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have hrot_neg (i : ZMod (Nat.card C)) :
      rot (-i) = (rot i)⁻¹ := by
    exact congrArg Subtype.val (e.map_inv (Multiplicative.ofAdd i))
  have hrot_zero : rot 0 = 1 := by
    exact congrArg Subtype.val e.map_one
  have hw_inv_eq : w⁻¹ = w :=
    (eq_inv_of_mul_eq_one_left hw_sq).symm
  have hw_mul_rot (i : ZMod (Nat.card C)) :
      w * rot i = rot (-i) * w := by
    calc
      w * rot i = (w * rot i * w⁻¹) * w := by
        rw [hw_inv_eq, mul_assoc, hw_sq, mul_one]
      _ = (rot i)⁻¹ * w := by rw [hw_inv (rot i) (hrot_mem i)]
      _ = rot (-i) * w := by rw [hrot_neg]
  have hrot_mul_w (i : ZMod (Nat.card C)) :
      rot i * w = w * rot (-i) := by
    calc
      rot i * w = rot (-(-i)) * w := by rw [neg_neg]
      _ = w * rot (-i) := (hw_mul_rot (-i)).symm
  let hom : DihedralGroup (Nat.card C) →* G :=
    { toFun := fun x => match x with
        | DihedralGroup.r i => rot i
        | DihedralGroup.sr i => w * rot i
      map_one' := hrot_zero
      map_mul' := by
        rintro (i | i) (j | j)
        · change rot (i + j) = rot i * rot j
          exact hrot_add i j
        · change w * rot (j - i) = rot i * (w * rot j)
          calc
            w * rot (j - i) = w * rot (-i + j) := by
              rw [sub_eq_add_neg, add_comm]
            _ = w * (rot (-i) * rot j) := by rw [hrot_add]
            _ = (w * rot (-i)) * rot j := by rw [mul_assoc]
            _ = (rot i * w) * rot j := by rw [hrot_mul_w]
            _ = rot i * (w * rot j) := by rw [mul_assoc]
        · change w * rot (i + j) = (w * rot i) * rot j
          rw [hrot_add, mul_assoc]
        · change rot (j - i) = (w * rot i) * (w * rot j)
          calc
            rot (j - i) = rot (-i + j) := by
              rw [sub_eq_add_neg, add_comm]
            _ = rot (-i) * rot j := hrot_add (-i) j
            _ = (w * rot i) * (w * rot j) := by
              calc
                rot (-i) * rot j = (w * w) * (rot (-i) * rot j) := by
                  rw [hw_sq, one_mul]
                _ = (w * (w * rot (-i))) * rot j := by
                  simp only [mul_assoc]
                _ = (w * (rot i * w)) * rot j := by
                  rw [hrot_mul_w]
                _ = (w * rot i) * (w * rot j) := by
                  simp only [mul_assoc] }
  have hhom_injective : Function.Injective hom := by
    rintro (i | i) (j | j) hij
    · apply congrArg DihedralGroup.r
      change rot i = rot j at hij
      have heq : Multiplicative.ofAdd i = Multiplicative.ofAdd j := by
        apply e.injective
        apply Subtype.ext
        exact hij
      exact congrArg Multiplicative.toAdd heq
    · exfalso
      apply hw_not_mem
      change rot i = w * rot j at hij
      have hwrj : w * rot j ∈ C := by
        rw [← hij]
        exact hrot_mem i
      exact (C.mul_mem_cancel_right (hrot_mem j)).mp hwrj
    · exfalso
      apply hw_not_mem
      change w * rot i = rot j at hij
      have hwri : w * rot i ∈ C := by
        rw [hij]
        exact hrot_mem j
      exact (C.mul_mem_cancel_right (hrot_mem i)).mp hwri
    · apply congrArg DihedralGroup.sr
      change w * rot i = w * rot j at hij
      have heq : Multiplicative.ofAdd i = Multiplicative.ofAdd j := by
        apply e.injective
        apply Subtype.ext
        exact mul_left_cancel hij
      exact congrArg Multiplicative.toAdd heq
  have hhom_surjective : Function.Surjective hom := by
    intro x
    by_cases hx : x ∈ C
    · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
      refine ⟨DihedralGroup.r i.toAdd, ?_⟩
      exact congrArg Subtype.val hi
    · have hxw : w * x ∈ C := by
        rw [Subgroup.mul_mem_iff_of_index_two hindex]
        simp [hw_not_mem, hx]
      obtain ⟨i, hi⟩ := e.surjective ⟨w * x, hxw⟩
      refine ⟨DihedralGroup.sr i.toAdd, ?_⟩
      change w * rot i.toAdd = x
      have hi' : rot i.toAdd = w * x := congrArg Subtype.val hi
      rw [hi', ← mul_assoc, hw_sq, one_mul]
  exact ⟨(MulEquiv.ofBijective hom
    ⟨hhom_injective, hhom_surjective⟩).symm⟩

private theorem outside_reflection_of_mem_sup
    {G : Type u} [Group G] [Finite G]
    (T : Subgroup G) (hT : IsCyclic T) (w g : G)
    (hw_not_mem : w ∉ T) (hw_sq : w * w = 1)
    (hw_inv : ∀ t : G, t ∈ T → w * t * w⁻¹ = t⁻¹)
    (hg : g ∈ T ⊔ Subgroup.zpowers w) (hg_not_mem : g ∉ T) :
    g * g = 1 ∧ ∀ t : G, t ∈ T → g * t * g⁻¹ = t⁻¹ := by
  let : IsCyclic T := hT
  have hw_inv_eq : w⁻¹ = w :=
    (eq_inv_of_mul_eq_one_left hw_sq).symm
  have hw_ne_one : w ≠ 1 := by
    intro hw
    apply hw_not_mem
    rw [hw]
    exact T.one_mem
  have horder : orderOf w = 2 := by
    have hpow : w ^ 2 = 1 := by simpa [pow_two] using hw_sq
    have hdvd : orderOf w ∣ 2 := orderOf_dvd_of_pow_eq_one hpow
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h | h
    · exact (hw_ne_one (orderOf_eq_one_iff.mp h)).elim
    · exact h
  have hw_normalizer : w ∈ Subgroup.normalizer (T : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · intro hy
      rw [hw_inv y hy]
      exact T.inv_mem hy
    · intro hy
      have hdouble : w * (w * y * w⁻¹) * w⁻¹ ∈ T := by
        rw [hw_inv (w * y * w⁻¹) hy]
        exact T.inv_mem hy
      have heq : w * (w * y * w⁻¹) * w⁻¹ = y := by
        calc
          w * (w * y * w⁻¹) * w⁻¹ = (w * w) * y * (w * w) := by
            rw [hw_inv_eq]
            group
          _ = y := by simp [hw_sq]
      rwa [heq] at hdouble
  have hz_normalizer :
      Subgroup.zpowers w ≤ Subgroup.normalizer (T : Set G) :=
    Subgroup.zpowers_le.2 hw_normalizer
  have hproduct :
      ((Subgroup.zpowers w : Subgroup G) : Set G) * (T : Set G) =
        (T ⊔ Subgroup.zpowers w : Subgroup G) := by
    rw [← Subgroup.coe_mul_of_left_le_normalizer_right
      (Subgroup.zpowers w) T hz_normalizer, sup_comm]
  have hg_product :
      g ∈ ((Subgroup.zpowers w : Subgroup G) : Set G) * (T : Set G) := by
    rw [hproduct]
    exact hg
  rcases hg_product with ⟨z, hz, t, ht, hzt⟩
  change z * t = g at hzt
  have hz_eq_one_or_w : z = 1 ∨ z = w := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hz
    rw [← hk]
    have hmod := Int.emod_two_eq_zero_or_one k
    have hreduce : w ^ (k % (orderOf w : ℤ)) = w ^ k :=
      zpow_mod_orderOf w k
    rw [horder] at hreduce
    rcases hmod with hmod | hmod
    · left
      calc
        w ^ k = w ^ (k % (2 : ℤ)) := hreduce.symm
        _ = 1 := by rw [hmod, zpow_zero]
    · right
      calc
        w ^ k = w ^ (k % (2 : ℤ)) := hreduce.symm
        _ = w := by rw [hmod, zpow_one]
  have hz_eq_w : z = w := by
    rcases hz_eq_one_or_w with hz_one | hz_w
    · exfalso
      apply hg_not_mem
      rw [hz_one, one_mul] at hzt
      rwa [← hzt]
    · exact hz_w
  subst z
  have hg_eq : g = w * t := hzt.symm
  have hwt : w * t = t⁻¹ * w := by
    calc
      w * t = (w * t * w⁻¹) * w := by
        rw [hw_inv_eq, mul_assoc, hw_sq, mul_one]
      _ = t⁻¹ * w := by rw [hw_inv t ht]
  constructor
  · rw [hg_eq]
    calc
      (w * t) * (w * t) = (w * t) * (t⁻¹ * w) :=
        congrArg (fun x => (w * t) * x) hwt
      _ = w * (t * t⁻¹) * w := by group
      _ = w * w := by rw [mul_inv_cancel, mul_one]
      _ = 1 := hw_sq
  · intro y hy
    have hcomm : t * y = y * t := setLike_mul_comm ht hy
    rw [hg_eq, mul_inv_rev]
    calc
      w * t * y * (t⁻¹ * w⁻¹) =
          w * (t * y * t⁻¹) * w⁻¹ := by simp only [mul_assoc]
      _ = w * y * w⁻¹ := by rw [hcomm]; simp [mul_assoc]
      _ = y⁻¹ := hw_inv y hy

/-- The torus-normalizer part of Huppert II.8.22. -/
theorem huppert_II_8_22_torus_normalizer_data
    {F : Type u} [Field F] [Finite F] {p f r : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (Z : Fin r → Subgroup H)
    (hcyclic : ∀ i, IsCyclic (Z i))
    (hnontrivial : ∀ i, 1 < Nat.card (Z i))
    (hcoprime : ∀ i, Nat.Coprime p (Nat.card (Z i)))
    (hmaximal : ∀ i (W : Subgroup H),
      IsCyclic W → Z i ≤ W → W = Z i) :
    ∃ s : Fin r → ℕ,
      (∀ i, 0 < s i ∧ s i ≤ 2) ∧
      (∀ i, Nat.card (Subgroup.normalizer (Z i : Set H)) =
        Nat.card (Z i) * s i) ∧
      (∀ i, s i = 2 →
        Nonempty (Subgroup.normalizer (Z i : Set H) ≃*
          DihedralGroup (Nat.card (Z i)))) ∧
      (∀ i,
        (Nat.card (Z i) ∣
            (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (Nat.card (Z i) ∣
            (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) := by
  classical
  let P0 : Sylow p (PSL2MatrixGroup F) := default
  obtain ⟨U, S, hUcyclic, hUcard, hScyclic, hScard, hpartition⟩ :=
    huppert_II_8_5_a_psl2_partition hFcard P0
  let Family : Subgroup (PSL2MatrixGroup F) → Prop := fun T =>
    (∃ g, T = (P0 : Subgroup (PSL2MatrixGroup F)).map
      (MulAut.conj g).toMonoidHom) ∨
    (∃ g, T = U.map (MulAut.conj g).toMonoidHom) ∨
    (∃ g, T = S.map (MulAut.conj g).toMonoidHom)
  have hpartition' : ∀ x : PSL2MatrixGroup F, x ≠ 1 →
      ∃! T : Subgroup (PSL2MatrixGroup F), x ∈ T ∧ Family T := by
    simpa [Family] using hpartition
  obtain ⟨U0, wU0, hU0cyclic, hU0card, hwU0N, hwU0T,
      hwU0sq, hwU0inv, hU0candidate, hU0normalizer⟩ :=
    huppert_II_8_3_split_torus_reflection_data hFcard
  obtain ⟨S0, wS0, hS0cyclic, hS0card, hwS0N, hwS0T,
      hwS0sq, hwS0inv, hS0candidate, hS0normalizer⟩ :=
    huppert_II_8_4_nonsplit_torus_reflection_data hFcard
  have hP0card :
      Nat.card (P0 : Subgroup (PSL2MatrixGroup F)) = Nat.card F := by
    obtain ⟨eP⟩ := huppert_II_8_2_a_sylow_equiv_additive hFcard P0
    exact (Nat.card_congr eP.toEquiv).symm
  have hU0cardU : Nat.card U0 = Nat.card U := hU0card.trans hUcard.symm
  have hS0cardS : Nat.card S0 = Nat.card S := hS0card.trans hScard.symm
  have hUalign : ∃ g : PSL2MatrixGroup F,
      U0 = U.map (MulAut.conj g).toMonoidHom := by
    by_cases hUbot : U = ⊥
    · have hbotU0 : (⊥ : Subgroup (PSL2MatrixGroup F)) = U0 := by
        apply Subgroup.eq_of_le_of_card_ge bot_le
        rw [hU0cardU, hUbot]
      refine ⟨1, ?_⟩
      rw [← hbotU0, hUbot]
      simp
    · have hU0ne : U0 ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hU0cardU]
        exact (Subgroup.one_lt_card_iff_ne_bot U).2 hUbot
      obtain ⟨u, hu_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hU0ne
      have huG : (u : PSL2MatrixGroup F) ≠ 1 := by
        intro hu
        apply hu_ne
        apply Subtype.ext
        exact hu
      obtain ⟨T, huT, hTfamily⟩ :=
        (hpartition' (u : PSL2MatrixGroup F) huG).exists
      have hU0leT : U0 ≤ T :=
        cyclic_le_unique_partition_family Family hpartition'
          huG huT hTfamily u.property hU0cyclic
      rcases hTfamily with ⟨g, hTg⟩ | ⟨g, hTg⟩ | ⟨g, hTg⟩
      · exfalso
        have hcop : Nat.Coprime (Nat.card U0) (Nat.card T) := by
          rw [hTg, Subgroup.card_map_of_injective
            (MulAut.conj g).injective, hP0card, hU0card]
          exact (hq_coprime_split_order
            (Nat.card F) Nat.card_pos).symm
        exact huG (hmem_eq_one_of_coprime_card U0 T hcop
          u.property (hU0leT u.property))
      · refine ⟨g, ?_⟩
        calc
          U0 = T := Subgroup.eq_of_le_of_card_ge hU0leT (by
            rw [hTg, Subgroup.card_map_of_injective
              (MulAut.conj g).injective, hU0cardU])
          _ = U.map (MulAut.conj g).toMonoidHom := hTg
      · exfalso
        have hcop : Nat.Coprime (Nat.card U0) (Nat.card T) := by
          rw [hTg, Subgroup.card_map_of_injective
            (MulAut.conj g).injective, hScard, hU0card]
          exact hsplit_nonsplit_order_coprime
            (Nat.card F) (Finite.one_lt_card (α := F))
        exact huG (hmem_eq_one_of_coprime_card U0 T hcop
          u.property (hU0leT u.property))
  have hSalign : ∃ g : PSL2MatrixGroup F,
      S0 = S.map (MulAut.conj g).toMonoidHom := by
    by_cases hSbot : S = ⊥
    · have hbotS0 : (⊥ : Subgroup (PSL2MatrixGroup F)) = S0 := by
        apply Subgroup.eq_of_le_of_card_ge bot_le
        rw [hS0cardS, hSbot]
      refine ⟨1, ?_⟩
      rw [← hbotS0, hSbot]
      simp
    · have hS0ne : S0 ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hS0cardS]
        exact (Subgroup.one_lt_card_iff_ne_bot S).2 hSbot
      obtain ⟨s0, hs0_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hS0ne
      have hs0G : (s0 : PSL2MatrixGroup F) ≠ 1 := by
        intro hs0
        apply hs0_ne
        apply Subtype.ext
        exact hs0
      obtain ⟨T, hs0T, hTfamily⟩ :=
        (hpartition' (s0 : PSL2MatrixGroup F) hs0G).exists
      have hS0leT : S0 ≤ T :=
        cyclic_le_unique_partition_family Family hpartition'
          hs0G hs0T hTfamily s0.property hS0cyclic
      rcases hTfamily with ⟨g, hTg⟩ | ⟨g, hTg⟩ | ⟨g, hTg⟩
      · exfalso
        have hcop : Nat.Coprime (Nat.card S0) (Nat.card T) := by
          rw [hTg, Subgroup.card_map_of_injective
            (MulAut.conj g).injective, hP0card, hS0card]
          exact (hq_coprime_nonsplit_order
            (Nat.card F) Nat.card_pos).symm
        exact hs0G (hmem_eq_one_of_coprime_card S0 T hcop
          s0.property (hS0leT s0.property))
      · exfalso
        have hcop : Nat.Coprime (Nat.card S0) (Nat.card T) := by
          rw [hTg, Subgroup.card_map_of_injective
            (MulAut.conj g).injective, hUcard, hS0card]
          exact (hsplit_nonsplit_order_coprime
            (Nat.card F) (Finite.one_lt_card (α := F))).symm
        exact hs0G (hmem_eq_one_of_coprime_card S0 T hcop
          s0.property (hS0leT s0.property))
      · refine ⟨g, ?_⟩
        calc
          S0 = T := Subgroup.eq_of_le_of_card_ge hS0leT (by
            rw [hTg, Subgroup.card_map_of_injective
              (MulAut.conj g).injective, hS0cardS])
          _ = S.map (MulAut.conj g).toMonoidHom := hTg
  obtain ⟨gU, hUalign⟩ := hUalign
  obtain ⟨gS, hSalign⟩ := hSalign
  let eU : PSL2MatrixGroup F ≃* PSL2MatrixGroup F := (MulAut.conj gU).symm
  let eS : PSL2MatrixGroup F ≃* PSL2MatrixGroup F := (MulAut.conj gS).symm
  let wU : PSL2MatrixGroup F := eU wU0
  let wS : PSL2MatrixGroup F := eS wS0
  have hUback : U0.map eU.toMonoidHom = U := by
    apply (Subgroup.map_symm_eq_iff_map_eq (K := U)
      (e := MulAut.conj gU)).mpr
    exact hUalign.symm
  have hSback : S0.map eS.toMonoidHom = S := by
    apply (Subgroup.map_symm_eq_iff_map_eq (K := S)
      (e := MulAut.conj gS)).mpr
    exact hSalign.symm
  have hUdata :
      IsCyclic U ∧
      wU ∈ Subgroup.normalizer (U : Set (PSL2MatrixGroup F)) ∧
      wU ∉ U ∧
      wU * wU = 1 ∧
      (∀ t : PSL2MatrixGroup F, t ∈ U → wU * t * wU⁻¹ = t⁻¹) ∧
      Nat.card (U ⊔ Subgroup.zpowers wU : Subgroup (PSL2MatrixGroup F)) =
        2 * Nat.card U ∧
      ∀ R : Subgroup (PSL2MatrixGroup F), R ≤ U → R ≠ ⊥ →
        Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
          U ⊔ Subgroup.zpowers wU := by
    have h := equiv_torus_reflection_data U0 wU0 hU0cyclic hwU0N hwU0T
      hwU0sq hwU0inv hU0candidate hU0normalizer eU
    change IsCyclic (U0.map eU.toMonoidHom) ∧
      wU ∈ Subgroup.normalizer
        (U0.map eU.toMonoidHom : Set (PSL2MatrixGroup F)) ∧
      wU ∉ U0.map eU.toMonoidHom ∧
      wU * wU = 1 ∧
      (∀ t : PSL2MatrixGroup F, t ∈ U0.map eU.toMonoidHom →
        wU * t * wU⁻¹ = t⁻¹) ∧
      Nat.card (U0.map eU.toMonoidHom ⊔ Subgroup.zpowers wU :
        Subgroup (PSL2MatrixGroup F)) =
        2 * Nat.card (U0.map eU.toMonoidHom) ∧
      ∀ R : Subgroup (PSL2MatrixGroup F),
        R ≤ U0.map eU.toMonoidHom → R ≠ ⊥ →
          Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
            U0.map eU.toMonoidHom ⊔ Subgroup.zpowers wU at h
    rwa [hUback] at h
  have hSdata :
      IsCyclic S ∧
      wS ∈ Subgroup.normalizer (S : Set (PSL2MatrixGroup F)) ∧
      wS ∉ S ∧
      wS * wS = 1 ∧
      (∀ t : PSL2MatrixGroup F, t ∈ S → wS * t * wS⁻¹ = t⁻¹) ∧
      Nat.card (S ⊔ Subgroup.zpowers wS : Subgroup (PSL2MatrixGroup F)) =
        2 * Nat.card S ∧
      ∀ R : Subgroup (PSL2MatrixGroup F), R ≤ S → R ≠ ⊥ →
        Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
          S ⊔ Subgroup.zpowers wS := by
    have h := equiv_torus_reflection_data S0 wS0 hS0cyclic hwS0N hwS0T
      hwS0sq hwS0inv hS0candidate hS0normalizer eS
    change IsCyclic (S0.map eS.toMonoidHom) ∧
      wS ∈ Subgroup.normalizer
        (S0.map eS.toMonoidHom : Set (PSL2MatrixGroup F)) ∧
      wS ∉ S0.map eS.toMonoidHom ∧
      wS * wS = 1 ∧
      (∀ t : PSL2MatrixGroup F, t ∈ S0.map eS.toMonoidHom →
        wS * t * wS⁻¹ = t⁻¹) ∧
      Nat.card (S0.map eS.toMonoidHom ⊔ Subgroup.zpowers wS :
        Subgroup (PSL2MatrixGroup F)) =
        2 * Nat.card (S0.map eS.toMonoidHom) ∧
      ∀ R : Subgroup (PSL2MatrixGroup F),
        R ≤ S0.map eS.toMonoidHom → R ≠ ⊥ →
          Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
            S0.map eS.toMonoidHom ⊔ Subgroup.zpowers wS at h
    rwa [hSback] at h
  rcases hUdata with
    ⟨hUcyclic', hwUN, hwUT, hwUsq, hwUinv, hUcandidate, hUnormalizer⟩
  rcases hSdata with
    ⟨hScyclic', hwSN, hwST, hwSsq, hwSinv, hScandidate, hSnormalizer⟩
  have hmap_subtype_cyclic (A : Subgroup H) (hA : IsCyclic A) :
      IsCyclic (A.map H.subtype) := by
    exact (MulEquiv.isCyclic
      (Subgroup.equivMapOfInjective A H.subtype H.subtype_injective)).mp hA
  have hcomap_cyclic (A : Subgroup (PSL2MatrixGroup F))
      (hA : IsCyclic A) : IsCyclic (A.comap H.subtype) := by
    let : IsCyclic A := hA
    have hmap_cyclic' : IsCyclic ((A.comap H.subtype).map H.subtype) :=
      Subgroup.isCyclic_of_le (Subgroup.map_comap_le H.subtype A)
    exact (MulEquiv.isCyclic
      (Subgroup.equivMapOfInjective
        (A.comap H.subtype) H.subtype H.subtype_injective)).mpr hmap_cyclic'
  have hambient (i : Fin r) :
      ∃ T : Subgroup (PSL2MatrixGroup F),
        ∃ w : PSL2MatrixGroup F,
        (IsCyclic T ∧
          w ∈ Subgroup.normalizer (T : Set (PSL2MatrixGroup F)) ∧
          w ∉ T ∧
          w * w = 1 ∧
          (∀ t : PSL2MatrixGroup F, t ∈ T → w * t * w⁻¹ = t⁻¹) ∧
          Nat.card (T ⊔ Subgroup.zpowers w : Subgroup (PSL2MatrixGroup F)) =
            2 * Nat.card T ∧
          ∀ R : Subgroup (PSL2MatrixGroup F), R ≤ T → R ≠ ⊥ →
            Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) =
              T ⊔ Subgroup.zpowers w) ∧
        (Z i).map H.subtype ≤ T ∧
        T.comap H.subtype = Z i ∧
        ((Nat.card (Z i) ∣
            (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (Nat.card (Z i) ∣
            (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) := by
    let A : Subgroup (PSL2MatrixGroup F) := (Z i).map H.subtype
    have hZi_ne : Z i ≠ ⊥ :=
      (Subgroup.one_lt_card_iff_ne_bot (Z i)).mp (hnontrivial i)
    have hA_ne : A ≠ ⊥ := by
      intro hA
      apply hZi_ne
      apply (Subgroup.map_eq_bot_iff_of_injective (Z i)
        (f := H.subtype) H.subtype_injective).mp
      exact hA
    have hAcyclic : IsCyclic A := hmap_subtype_cyclic (Z i) (hcyclic i)
    obtain ⟨a, ha_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hA_ne
    have haG : (a : PSL2MatrixGroup F) ≠ 1 := by
      intro ha
      apply ha_ne
      apply Subtype.ext
      exact ha
    obtain ⟨T, haT, hTfamily⟩ :=
      (hpartition' (a : PSL2MatrixGroup F) haG).exists
    have hA_le_T : A ≤ T :=
      cyclic_le_unique_partition_family Family hpartition'
        haG haT hTfamily a.property hAcyclic
    have hTcomap (hTcyclic : IsCyclic T) : T.comap H.subtype = Z i := by
      have hWcyclic : IsCyclic (T.comap H.subtype) :=
        hcomap_cyclic T hTcyclic
      have hZ_le : Z i ≤ T.comap H.subtype :=
        Subgroup.map_le_iff_le_comap.mp hA_le_T
      exact hmaximal i (T.comap H.subtype) hWcyclic hZ_le
    rcases hTfamily with ⟨g, hTg⟩ | ⟨g, hTg⟩ | ⟨g, hTg⟩
    · exfalso
      have hcop : Nat.Coprime (Nat.card A) (Nat.card T) := by
        rw [show Nat.card A = Nat.card (Z i) by
              exact Subgroup.card_map_of_injective H.subtype_injective,
          hTg, Subgroup.card_map_of_injective (MulAut.conj g).injective,
          hP0card, hFcard]
        exact ((hcoprime i).pow_left f).symm
      exact haG (hmem_eq_one_of_coprime_card A T hcop
        a.property (hA_le_T a.property))
    · let w : PSL2MatrixGroup F := MulAut.conj g wU
      have hTdata := equiv_torus_reflection_data U wU hUcyclic' hwUN hwUT
        hwUsq hwUinv hUcandidate hUnormalizer (MulAut.conj g)
      rw [← hTg] at hTdata
      refine ⟨T, w, hTdata, hA_le_T, hTcomap hTdata.1, Or.inl ?_⟩
      · have hdvd := Subgroup.card_dvd_of_le hA_le_T
        rw [show Nat.card A = Nat.card (Z i) by
              exact Subgroup.card_map_of_injective H.subtype_injective,
          hTg, Subgroup.card_map_of_injective (MulAut.conj g).injective,
          hUcard] at hdvd
        exact hdvd
    · let w : PSL2MatrixGroup F := MulAut.conj g wS
      have hTdata := equiv_torus_reflection_data S wS hScyclic' hwSN hwST
        hwSsq hwSinv hScandidate hSnormalizer (MulAut.conj g)
      rw [← hTg] at hTdata
      refine ⟨T, w, hTdata, hA_le_T, hTcomap hTdata.1, Or.inr ?_⟩
      · have hdvd := Subgroup.card_dvd_of_le hA_le_T
        rw [show Nat.card A = Nat.card (Z i) by
              exact Subgroup.card_map_of_injective H.subtype_injective,
          hTg, Subgroup.card_map_of_injective (MulAut.conj g).injective,
          hScard] at hdvd
        exact hdvd
  let s : Fin r → ℕ := fun i =>
    (Z i).relIndex (Subgroup.normalizer (Z i : Set H))
  have hlocal (i : Fin r) :
      (0 < s i ∧ s i ≤ 2) ∧
      Nat.card (Subgroup.normalizer (Z i : Set H)) =
        Nat.card (Z i) * s i ∧
      (s i = 2 →
        Nonempty (Subgroup.normalizer (Z i : Set H) ≃*
          DihedralGroup (Nat.card (Z i)))) ∧
      ((Nat.card (Z i) ∣
          (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
        (Nat.card (Z i) ∣
          (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) := by
    obtain ⟨T, w, hdata, hA_le_T, hTcomap, hdvd⟩ := hambient i
    rcases hdata with
      ⟨hTcyclic, _hwN, hwT, hwsq, hwinv, hcandidate_card, hnormalizer⟩
    let A : Subgroup (PSL2MatrixGroup F) := (Z i).map H.subtype
    let B : Subgroup (PSL2MatrixGroup F) :=
      (Subgroup.normalizer (Z i : Set H)).map H.subtype
    let N : Subgroup (PSL2MatrixGroup F) := T ⊔ Subgroup.zpowers w
    have hA_ne : A ≠ ⊥ := by
      intro hA
      have hZi_bot : Z i = ⊥ :=
        (Subgroup.map_eq_bot_iff_of_injective (Z i)
          (f := H.subtype) H.subtype_injective).mp hA
      exact (hnontrivial i).ne (by rw [hZi_bot]; simp)
    have hB_le : B ≤ N := by
      have hmap : B ≤ Subgroup.normalizer (A : Set (PSL2MatrixGroup F)) :=
        Subgroup.le_normalizer_map H.subtype
      rw [hnormalizer A hA_le_T hA_ne] at hmap
      exact hmap
    have hinter : T ⊓ B = A := by
      apply le_antisymm
      · intro x hx
        rcases hx.2 with ⟨y, hyN, rfl⟩
        have hyT : y ∈ T.comap H.subtype := hx.1
        rw [hTcomap] at hyT
        exact ⟨y, hyT, rfl⟩
      · exact le_inf hA_le_T
          (Subgroup.map_mono Subgroup.le_normalizer)
    have hTindex : T.relIndex N = 2 :=
      relIndex_eq_two_of_card_eq_two_mul T N le_sup_left hcandidate_card
    have hambient_index : A.relIndex B ≤ 2 :=
      relIndex_le_two_of_inter_eq T B N A hB_le hinter hTindex
    have hs_eq : s i = A.relIndex B := by
      exact (Subgroup.relIndex_map_map_of_injective
        (Z i) (Subgroup.normalizer (Z i : Set H))
        H.subtype_injective).symm
    have hs_pos : 0 < s i := by
      rw [hs_eq, Subgroup.relIndex]
      exact Nat.card_pos
    have hs_le : s i ≤ 2 := by
      rw [hs_eq]
      exact hambient_index
    let NH : Subgroup H := Subgroup.normalizer (Z i : Set H)
    let C : Subgroup NH := (Z i).subgroupOf NH
    let eC : C ≃* Z i :=
      Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer
    have hCcard : Nat.card C = Nat.card (Z i) :=
      Nat.card_congr eC.toEquiv
    have hnormalizer_card :
        Nat.card (Subgroup.normalizer (Z i : Set H)) =
          Nat.card (Z i) * s i := by
      calc
        Nat.card (Subgroup.normalizer (Z i : Set H)) = Nat.card NH := rfl
        _ = Nat.card C * C.index := C.card_mul_index.symm
        _ = Nat.card (Z i) * s i := by
          rw [hCcard]
          rfl
    have hdihedral (hs_two : s i = 2) :
        Nonempty (Subgroup.normalizer (Z i : Set H) ≃*
          DihedralGroup (Nat.card (Z i))) := by
      have hCindex : C.index = 2 := by
        change ((Z i).subgroupOf
          (Subgroup.normalizer (Z i : Set H))).index = 2
        exact hs_two
      obtain ⟨a, ha_not, _ha_cosets⟩ :=
        Subgroup.index_eq_two_iff_exists_notMem_and.mp hCindex
      have haB : (((a : NH) : H) : PSL2MatrixGroup F) ∈ B :=
        ⟨((a : NH) : H), a.property, rfl⟩
      have haN : (((a : NH) : H) : PSL2MatrixGroup F) ∈ N := hB_le haB
      have ha_not_T : (((a : NH) : H) : PSL2MatrixGroup F) ∉ T := by
        intro haT
        have ha_comap : ((a : NH) : H) ∈ T.comap H.subtype := haT
        rw [hTcomap] at ha_comap
        apply ha_not
        exact ha_comap
      obtain ⟨ha_sq_ambient, ha_inv_ambient⟩ :=
        outside_reflection_of_mem_sup T hTcyclic w
          (((a : NH) : H) : PSL2MatrixGroup F)
          hwT hwsq hwinv haN ha_not_T
      have ha_sq : a * a = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        exact ha_sq_ambient
      have ha_inv : ∀ c : NH, c ∈ C → a * c * a⁻¹ = c⁻¹ := by
        intro c hc
        apply Subtype.ext
        apply Subtype.ext
        apply ha_inv_ambient
        apply hA_le_T
        exact ⟨((c : NH) : H), hc, rfl⟩
      have hCcyclic : IsCyclic C :=
        (MulEquiv.isCyclic eC).mpr (hcyclic i)
      have hdih := mulEquiv_dihedral_of_cyclic_reflection
        C hCcyclic a ha_not ha_sq ha_inv hCindex
      rw [hCcard] at hdih
      exact hdih
    exact ⟨⟨hs_pos, hs_le⟩, hnormalizer_card, hdihedral, hdvd⟩
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · exact fun i => (hlocal i).1
  · exact fun i => (hlocal i).2.1
  · exact fun i => (hlocal i).2.2.1
  · exact fun i => (hlocal i).2.2.2

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonSylowNormalizer.lean (1332 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Sylow normalizers in Dickson's classification

This module isolates Huppert II.8.21 and the Sylow-normalizer shape used by
the II.8.22 counting argument.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open BenderSuzuki.External
open scoped Pointwise
open scoped LinearAlgebra.Projectivization

universe u v

/-- The Schur-Zassenhaus part of Huppert II.8.21, separated from the
projective-line argument which makes the complement maximal cyclic in `H`. -/
private theorem h821_schur_zassenhaus_core
    {F : Type u} [Field F] [Finite F] {p f m : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hPcard : Nat.card P = p ^ m)
    (N : Subgroup H) (hN : N = Subgroup.normalizer (P : Set H))
    (hP_le_N : (P : Subgroup H) ≤ N)
    (PN : Subgroup N) [PN.Normal]
    (hPN : PN = (P : Subgroup H).subgroupOf N)
    (hquotient_cyclic : IsCyclic (N ⧸ PN))
    (hquotient_card_dvd : Nat.card (N ⧸ PN) ∣ Nat.card F - 1)
    (hcomplement_maximal :
      ∀ C : Subgroup N, PN.IsComplement' C → IsCyclic C →
        let W : Subgroup H := C.map N.subtype
        W = ⊥ ∨
          (1 < Nat.card W ∧
            ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W)) :
    ∃ W : Subgroup H,
      IsCyclic W ∧
      Nat.Coprime p (Nat.card W) ∧
      (W = ⊥ ∨
        (1 < Nat.card W ∧
          ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W)) ∧
      Nat.card (Subgroup.normalizer (P : Set H)) =
        Nat.card P * Nat.card W := by
  classical
  have hf_ne_zero : f ≠ 0 := by
    intro hf
    subst f
    have hcard : Nat.card F = 1 := by simpa using hFcard
    exact (Nat.ne_of_gt (Finite.one_lt_card (α := F))) hcard
  have hp_dvd_cardF : p ∣ Nat.card F := by
    rw [hFcard]
    exact dvd_pow_self p hf_ne_zero
  have hp_not_dvd_cardF_sub_one : ¬ p ∣ Nat.card F - 1 := by
    intro hp_sub
    have hp_one : p ∣ 1 := by
      have h := Nat.dvd_sub hp_dvd_cardF hp_sub
      have hcard_pos : 0 < Nat.card F := Nat.card_pos
      have hsub : Nat.card F - (Nat.card F - 1) = 1 := by omega
      rwa [hsub] at h
    exact (Fact.out : p.Prime).not_dvd_one hp_one
  have hcop_p_cardF_sub_one : Nat.Coprime p (Nat.card F - 1) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp_not_dvd_cardF_sub_one
  have hcop_p_quotient : Nat.Coprime p (Nat.card (N ⧸ PN)) :=
    Nat.Coprime.of_dvd_right hquotient_card_dvd hcop_p_cardF_sub_one
  have hPNcard : Nat.card PN = p ^ m := by
    calc
      Nat.card PN = Nat.card ((P : Subgroup H).subgroupOf N) := by rw [hPN]
      _ = Nat.card P :=
        Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv
      _ = p ^ m := hPcard
  have hPNindex : PN.index = Nat.card (N ⧸ PN) := rfl
  have hPN_coprime_index : Nat.Coprime (Nat.card PN) PN.index := by
    rw [hPNcard, hPNindex]
    exact hcop_p_quotient.pow_left m
  obtain ⟨C, hPN_C_complement⟩ :=
    Subgroup.exists_right_complement'_of_coprime hPN_coprime_index
  have hC_cyclic : IsCyclic C := by
    let eC : N ⧸ PN ≃* C := hPN_C_complement.symm.QuotientMulEquiv
    let : IsCyclic (N ⧸ PN) := hquotient_cyclic
    exact isCyclic_of_surjective eC eC.surjective
  have hCcard : Nat.card C = Nat.card (N ⧸ PN) := by
    calc
      Nat.card C = PN.index := hPN_C_complement.symm.index_eq_card.symm
      _ = Nat.card (N ⧸ PN) := hPNindex
  let W : Subgroup H := C.map N.subtype
  have hW_cyclic : IsCyclic W := by
    let eW : C ≃* W :=
      Subgroup.equivMapOfInjective C N.subtype N.subtype_injective
    let : IsCyclic C := hC_cyclic
    exact isCyclic_of_surjective eW eW.surjective
  have hWcard : Nat.card W = Nat.card C := by
    dsimp [W]
    exact Subgroup.card_map_of_injective N.subtype_injective
  have hW_coprime : Nat.Coprime p (Nat.card W) := by
    rw [hWcard, hCcard]
    exact hcop_p_quotient
  have hW_boundary :
      W = ⊥ ∨
        (1 < Nat.card W ∧
          ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) := by
    simpa [W] using
      hcomplement_maximal C hPN_C_complement hC_cyclic
  refine ⟨W, hW_cyclic, hW_coprime, hW_boundary, ?_⟩
  rw [← hN]
  calc
    Nat.card N = Nat.card PN * Nat.card C :=
      hPN_C_complement.card_mul_card.symm
    _ = Nat.card P * Nat.card W := by
      rw [hWcard, hPN, Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The standard upper-triangular Borel data used in Huppert II.8.21. -/
private theorem h821_standard_borel_data
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) :
    ∃ U T : Subgroup (PSL2MatrixGroup F),
      Nat.card U = Nat.card F ∧
      IsPGroup p U ∧
      IsMulCommutative U ∧
      IsCyclic T ∧
      Nat.card T =
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      Nat.card T ∣ Nat.card F - 1 ∧
      T ≤ Subgroup.normalizer (U : Set (PSL2MatrixGroup F)) ∧
      (∀ t : PSL2MatrixGroup F, t ∈ T →
        ∀ x : PSL2MatrixGroup F, x ∈ U →
          t * x * t⁻¹ = x → t = 1 ∨ x = 1) ∧
      (∀ x : PSL2MatrixGroup F, x ∈ U ⊔ T → x ∉ U →
        ∃ u : PSL2MatrixGroup F, u ∈ U ∧
          x ∈ T.map (MulAut.conj u).toMonoidHom) ∧
      (∀ R : Subgroup (PSL2MatrixGroup F), R ≤ U → R ≠ ⊥ →
        Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) ≤ U ⊔ T) ∧
      ∃ unipotent : AddChar F (PSL2MatrixGroup F),
        ∃ splitTorus : Fˣ →* PSL2MatrixGroup F,
          Function.Injective unipotent ∧
          U = unipotent.toMonoidHom.range ∧
          T = splitTorus.range ∧
          (∀ a : Fˣ, ∀ x : F,
            splitTorus a * unipotent x * (splitTorus a)⁻¹ =
              unipotent ((a : F) ^ 2 * x)) ∧
          (∀ x : F, unipotent x =
            QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F)) ∧
          ∀ a : Fˣ, splitTorus a =
            QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![(a : F), 0; 0, (a⁻¹ : F)],
                  by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have : CharP F p :=
    charP_of_card_eq_prime_pow (by simpa using hFcard)
  let qSL : Matrix.SpecialLinearGroup (Fin 2) F →* PSL2MatrixGroup F :=
    QuotientGroup.mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))
  let unipotentSL :
      AddChar F (Matrix.SpecialLinearGroup (Fin 2) F) :=
    unipotentSLAddChar F
  let unipotent : AddChar F (PSL2MatrixGroup F) :=
    qSL.compAddChar unipotentSL
  have h_unipotent_injective : Function.Injective unipotent := by
    simpa [unipotent, qSL, unipotentSL, projectiveUnipotentAddChar] using
      projectiveUnipotentAddChar_injective F
  let U : Subgroup (PSL2MatrixGroup F) := unipotent.toMonoidHom.range
  have hUcard : Nat.card U = Nat.card F := by
    let e : Multiplicative F ≃ U :=
      Equiv.ofInjective unipotent.toMonoidHom h_unipotent_injective
    exact Nat.card_congr e.symm
  have hU_isPGroup : IsPGroup p U := by
    apply IsPGroup.of_card
    rw [hUcard, hFcard]
  have hU_commutative : IsMulCommutative U := by
    constructor
    constructor
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    rcases hx with ⟨a, rfl⟩
    rcases hy with ⟨b, rfl⟩
    apply Subtype.ext
    change unipotent a.toAdd * unipotent b.toAdd =
      unipotent b.toAdd * unipotent a.toAdd
    rw [← unipotent.map_add_eq_mul, add_comm,
      unipotent.map_add_eq_mul]
  let splitTorusSL : Fˣ →* Matrix.SpecialLinearGroup (Fin 2) F :=
    splitTorusSLHom F
  let splitTorus : Fˣ →* PSL2MatrixGroup F :=
    qSL.comp splitTorusSL
  let T : Subgroup (PSL2MatrixGroup F) := splitTorus.range
  have hf_ne_zero : f ≠ 0 :=
    huppert_II_8_27_field_exponent_ne_zero hFcard
  have hcard_roots :
      Nat.card (rootsOfUnity 2 F) =
        Nat.gcd (Nat.card F - 1) 2 := by
    let e :=
      Equiv.Set.image ((↑) : Fˣ → F) (rootsOfUnity 2 F : Set Fˣ)
        Units.val_injective
    have he :
        Nat.card (rootsOfUnity 2 F) =
          Nat.card (((↑) : Fˣ → F) '' (rootsOfUnity 2 F : Set Fˣ)) :=
      Nat.card_congr e
    rw [Units.val_set_image_rootsOfUnity_two] at he
    by_cases hp_two : p = 2
    · have htwo : (2 : F) = 0 := by
        subst p
        exact CharP.cast_eq_zero F 2
      have hneg_one : (-1 : F) = 1 := by
        apply (neg_eq_iff_add_eq_zero).2
        have hone_add_one : (1 : F) + 1 = 0 := by
          rw [show (1 : F) + 1 = 2 by norm_num, htwo]
        exact hone_add_one
      have hleft : Nat.card (rootsOfUnity 2 F) = 1 := by
        simpa [hneg_one] using he
      have hq_even : Even (Nat.card F) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hf_ne_zero
        rw [hFcard, hp_two, hk, pow_succ]
        use 2 ^ k
        ring
      have hq_sub_one_odd : Odd (Nat.card F - 1) := by
        rw [← Nat.not_even_iff_odd]
        intro heven
        have hparity :=
          (Nat.even_sub
            (show 1 ≤ Nat.card F from
              (Finite.one_lt_card (α := F)).le)).mp heven
        exact Nat.not_even_one (hparity.mp hq_even)
      have hgcd : Nat.gcd (Nat.card F - 1) 2 = 1 :=
        Nat.coprime_iff_gcd_eq_one.mp hq_sub_one_odd.coprime_two_right
      rw [hleft, hgcd]
    · have hring_char_ne_two : ringChar F ≠ 2 := by
        rw [ringChar.eq F p]
        exact hp_two
      have hneg_one : (-1 : F) ≠ 1 :=
        Ring.neg_one_ne_one_of_char_ne_two hring_char_ne_two
      have hleft : Nat.card (rootsOfUnity 2 F) = 2 := by
        simpa [hneg_one, Ne.symm hneg_one] using he
      have hq_odd : Odd (Nat.card F) := by
        rw [hFcard]
        exact ((Fact.out : p.Prime).odd_of_ne_two hp_two).pow
      have htwo_dvd : 2 ∣ Nat.card F - 1 := by
        rcases hq_odd with ⟨k, hk⟩
        use k
        omega
      have hgcd : Nat.gcd (Nat.card F - 1) 2 = 2 :=
        Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
          (Nat.dvd_gcd htwo_dvd (dvd_refl 2))
      rw [hleft, hgcd]
  have hsplit_mem_ker_iff (a : Fˣ) :
      a ∈ splitTorus.ker ↔ a ∈ rootsOfUnity 2 F := by
    rw [MonoidHom.mem_ker, mem_rootsOfUnity]
    constructor
    · intro ha
      have hcenter :
          splitTorusSL a ∈
            Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F) :=
        (QuotientGroup.eq_one_iff (splitTorusSL a)).mp ha
      have hscalar :=
        Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center
          hcenter (0 : Fin 2)
      have ha_inv_val :=
        congrFun (congrFun hscalar (1 : Fin 2)) (1 : Fin 2)
      have ha_inv : a = a⁻¹ := by
        apply Units.ext
        simpa [splitTorusSL] using ha_inv_val
      simpa [pow_two] using (eq_inv_iff_mul_eq_one.mp ha_inv)
    · intro ha
      apply (QuotientGroup.eq_one_iff (splitTorusSL a)).mpr
      rw [Matrix.SpecialLinearGroup.mem_center_iff]
      refine ⟨(a : F), ?_, ?_⟩
      · simpa using congrArg Units.val ha
      · have ha_inv : a = a⁻¹ :=
          eq_inv_iff_mul_eq_one.mpr (by simpa [pow_two] using ha)
        have ha_inv_val : (a : F) = (a⁻¹ : F) := by
          simpa using congrArg Units.val ha_inv
        simpa [splitTorusSL] using
          splitTorusSLHom_eq_scalar_of_val_eq_inv a ha_inv_val
  have hsplit_ker_eq : splitTorus.ker = rootsOfUnity 2 F := by
    ext a
    exact hsplit_mem_ker_iff a
  have hsplit_ker_card :
      Nat.card splitTorus.ker = Nat.gcd (Nat.card F - 1) 2 := by
    rw [hsplit_ker_eq, hcard_roots]
  have hsplit_range_mul :
      Nat.card splitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
        Nat.card F - 1 := by
    calc
      Nat.card splitTorus.range * Nat.gcd (Nat.card F - 1) 2 =
          splitTorus.ker.index * Nat.card splitTorus.ker := by
        rw [Subgroup.index_ker, hsplit_ker_card]
      _ = Nat.card Fˣ := splitTorus.ker.index_mul_card
      _ = Nat.card F - 1 := by
        simpa [Nat.card_eq_fintype_card] using
          (Fintype.card_units (α := F))
  have hTcard :
      Nat.card T =
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
    apply Nat.eq_div_of_mul_eq_left
    · rw [← hcard_roots]
      exact Nat.ne_of_gt Nat.card_pos
    · exact hsplit_range_mul
  have hT_cyclic : IsCyclic T := by
    have hUnitsCyclic : IsCyclic Fˣ := by
      let : IsCyclic (⊤ : Subgroup Fˣ) := isCyclic_subgroup_units ⊤
      exact isCyclic_of_surjective
        ((⊤ : Subgroup Fˣ).subtype) (by
          intro a
          exact ⟨⟨a, Subgroup.mem_top a⟩, rfl⟩)
    let : IsCyclic Fˣ := hUnitsCyclic
    exact isCyclic_of_surjective splitTorus.rangeRestrict
      splitTorus.rangeRestrict_surjective
  have hTcard_dvd : Nat.card T ∣ Nat.card F - 1 := by
    have hdvd := Subgroup.card_dvd_of_surjective splitTorus.rangeRestrict splitTorus.rangeRestrict_surjective -- PORT: `card_dvd_of_surjective` takes the hom explicitly
    have hUnitsCard : Nat.card Fˣ = Nat.card F - 1 := by
      simpa [Nat.card_eq_fintype_card] using
        (Fintype.card_units (α := F))
    rw [← hUnitsCard]
    simpa [T] using hdvd
  have hsplitSL_mul (a : Fˣ) (x : F) :
      splitTorusSL a * unipotentSL x =
        unipotentSL ((a : F) ^ 2 * x) * splitTorusSL a := by
    simpa [splitTorusSL, unipotentSL] using
      splitTorusSLHom_mul_unipotentSLAddChar a x
  have hsplitSL_conj (a : Fˣ) (x : F) :
      splitTorusSL a * unipotentSL x * (splitTorusSL a)⁻¹ =
        unipotentSL ((a : F) ^ 2 * x) := by
    rw [hsplitSL_mul]
    simp
  have hsplit_conj (a : Fˣ) (x : F) :
      splitTorus a * unipotent x * (splitTorus a)⁻¹ =
        unipotent ((a : F) ^ 2 * x) := by
    simpa [splitTorus, unipotent] using congrArg qSL
      (hsplitSL_conj a x)
  have hT_le_normalizer :
      T ≤ Subgroup.normalizer (U : Set (PSL2MatrixGroup F)) := by
    intro t ht
    rcases ht with ⟨a, rfl⟩
    rw [Subgroup.mem_normalizer_iff]
    intro h
    constructor
    · intro hh
      rcases hh with ⟨x, hx⟩
      refine ⟨Multiplicative.ofAdd ((a : F) ^ 2 * x.toAdd), ?_⟩
      change unipotent ((a : F) ^ 2 * x.toAdd) =
        splitTorus a * h * (splitTorus a)⁻¹
      rw [← hx]
      exact (hsplit_conj a x.toAdd).symm
    · intro hh
      rcases hh with ⟨y, hy⟩
      refine ⟨Multiplicative.ofAdd (((a⁻¹ : Fˣ) : F) ^ 2 * y.toAdd), ?_⟩
      change unipotent (((a⁻¹ : Fˣ) : F) ^ 2 * y.toAdd) = h
      calc
        unipotent (((a⁻¹ : Fˣ) : F) ^ 2 * y.toAdd) =
            splitTorus a⁻¹ * unipotent y.toAdd * (splitTorus a⁻¹)⁻¹ :=
          (hsplit_conj a⁻¹ y.toAdd).symm
        _ = h := by
          change unipotent y.toAdd = splitTorus a * h * (splitTorus a)⁻¹ at hy
          have hTa_inv : splitTorus a⁻¹ = (splitTorus a)⁻¹ :=
            map_inv splitTorus a
          rw [hy, hTa_inv]
          group
  have hT_fixedPointFree
      (t : PSL2MatrixGroup F) (ht : t ∈ T)
      (x : PSL2MatrixGroup F) (hx : x ∈ U)
      (hfix : t * x * t⁻¹ = x) : t = 1 ∨ x = 1 := by
    rcases ht with ⟨a, ha⟩
    rcases hx with ⟨b, hb⟩
    change unipotent b.toAdd = x at hb
    have hcoord : (a : F) ^ 2 * b.toAdd = b.toAdd := by
      apply h_unipotent_injective
      calc
        unipotent ((a : F) ^ 2 * b.toAdd) =
            splitTorus a * unipotent b.toAdd * (splitTorus a)⁻¹ :=
          (hsplit_conj a b.toAdd).symm
        _ = splitTorus a * x * (splitTorus a)⁻¹ := by rw [hb]
        _ = t * x * t⁻¹ := by rw [ha]
        _ = x := hfix
        _ = unipotent b.toAdd := hb.symm
    by_cases hbzero : b.toAdd = 0
    · right
      rw [← hb, hbzero]
      simp
    · left
      rw [← ha]
      apply MonoidHom.mem_ker.mp
      apply (hsplit_mem_ker_iff a).2
      rw [mem_rootsOfUnity]
      apply Units.ext
      apply mul_right_cancel₀ hbzero
      simpa using hcoord
  have hB_conjugate_torus
      (x : PSL2MatrixGroup F) (hxB : x ∈ U ⊔ T) (hxU : x ∉ U) :
      ∃ u : PSL2MatrixGroup F, u ∈ U ∧
        x ∈ T.map (MulAut.conj u).toMonoidHom := by
    have hB_product :
        (U : Set (PSL2MatrixGroup F)) * (T : Set (PSL2MatrixGroup F)) =
          (U ⊔ T : Subgroup (PSL2MatrixGroup F)) := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left
        U T hT_le_normalizer]
    change x ∈ ((U ⊔ T : Subgroup (PSL2MatrixGroup F)) :
      Set (PSL2MatrixGroup F)) at hxB
    rw [← hB_product] at hxB
    rcases hxB with ⟨y, hyU, z, hzT, hyz⟩
    rcases hyU with ⟨b, hb⟩
    rcases hzT with ⟨a, ha⟩
    have hfactor : unipotent b.toAdd * splitTorus a = x := by
      rw [← hb, ← ha] at hyz
      exact hyz
    have hsplit_ne_one : splitTorus a ≠ 1 := by
      intro ha_one
      apply hxU
      rw [← hfactor, ha_one, mul_one]
      exact ⟨b, rfl⟩
    have ha_sq_ne : (a : F) ^ 2 ≠ 1 := by
      intro ha_sq
      apply hsplit_ne_one
      have ha_sq_units : a ^ 2 = 1 := by
        apply Units.ext
        simpa using ha_sq
      exact MonoidHom.mem_ker.mp
        ((hsplit_mem_ker_iff a).2
          (by simpa [mem_rootsOfUnity] using ha_sq_units))
    have hden : 1 - (a : F) ^ 2 ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm ha_sq_ne)
    let s : F := b.toAdd / (1 - (a : F) ^ 2)
    let u : PSL2MatrixGroup F := unipotent s
    have hs : s + (a : F) ^ 2 * (-s) = b.toAdd := by
      dsimp [s]
      field_simp [hden]
      ring
    have hx_conj :
        u * splitTorus a * u⁻¹ = x := by
      rw [← hfactor]
      change unipotent s * splitTorus a * (unipotent s)⁻¹ =
        unipotent b.toAdd * splitTorus a
      calc
        unipotent s * splitTorus a * (unipotent s)⁻¹ =
            unipotent s *
              (splitTorus a * unipotent (-s) * (splitTorus a)⁻¹) *
                splitTorus a := by
          rw [unipotent.map_neg_eq_inv]
          group
        _ = unipotent s * unipotent ((a : F) ^ 2 * (-s)) *
              splitTorus a := by
          rw [hsplit_conj]
        _ = unipotent (s + (a : F) ^ 2 * (-s)) * splitTorus a := by
          rw [unipotent.map_add_eq_mul]
        _ = unipotent b.toAdd * splitTorus a := by rw [hs]
    refine ⟨u, ⟨Multiplicative.ofAdd s, rfl⟩, ?_⟩
    rw [← hx_conj]
    exact Subgroup.mem_map_of_mem (MulAut.conj u).toMonoidHom
      (⟨a, rfl⟩ : splitTorus a ∈ T)
  have hnormalizer_le
      (R : Subgroup (PSL2MatrixGroup F)) (hR_le_U : R ≤ U)
      (hR_ne_bot : R ≠ ⊥) :
      Subgroup.normalizer (R : Set (PSL2MatrixGroup F)) ≤ U ⊔ T := by
    obtain ⟨r, hr_ne_one⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hR_ne_bot
    have hrU : (r : PSL2MatrixGroup F) ∈ U := hR_le_U r.property
    rcases hrU with ⟨t, ht⟩
    have ht_ne_zero : t.toAdd ≠ 0 := by
      intro ht_zero
      apply hr_ne_one
      apply Subtype.ext
      change (r : PSL2MatrixGroup F) = 1
      rw [← ht]
      change unipotent t.toAdd = 1
      rw [ht_zero]
      simp
    have hr_eq : (r : PSL2MatrixGroup F) = unipotent t.toAdd := by
      simpa using ht.symm
    intro g
    refine QuotientGroup.induction_on g ?_
    intro A hA_normalizes
    have hr_conj_R :
        qSL A * (r : PSL2MatrixGroup F) * (qSL A)⁻¹ ∈ R :=
      (Subgroup.mem_normalizer_iff.mp hA_normalizes
        (r : PSL2MatrixGroup F)).mp r.property
    have hconj_mem :
        qSL A * unipotent t.toAdd * (qSL A)⁻¹ ∈ U := by
      rw [← hr_eq]
      exact hR_le_U hr_conj_R
    rcases hconj_mem with ⟨x, hx⟩
    have hxq :
        qSL (unipotentSL x.toAdd) =
          qSL (A * unipotentSL t.toAdd * A⁻¹) := by
      simpa [unipotent] using hx
    rcases (QuotientGroup.mk'_eq_mk'
      (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) F))).mp hxq with
      ⟨z, hz_center, hz_eq⟩
    have hz_eq_mul_A :
        unipotentSL x.toAdd * z * A = A * unipotentSL t.toAdd := by
      calc
        unipotentSL x.toAdd * z * A =
            (A * unipotentSL t.toAdd * A⁻¹) * A := by rw [hz_eq]
        _ = A * unipotentSL t.toAdd := by group
    have hscalar :=
      Matrix.SpecialLinearGroup.scalar_eq_self_of_mem_center
        hz_center (0 : Fin 2)
    have hz_eq_matrix := congrArg Subtype.val hz_eq_mul_A
    change
      (unipotentSL x.toAdd : Matrix (Fin 2) (Fin 2) F) *
          (z : Matrix (Fin 2) (Fin 2) F) *
            (A : Matrix (Fin 2) (Fin 2) F) =
        (A : Matrix (Fin 2) (Fin 2) F) *
          (unipotentSL t.toAdd : Matrix (Fin 2) (Fin 2) F) at hz_eq_matrix
    rw [← hscalar] at hz_eq_matrix
    have h10 := congrFun (congrFun hz_eq_matrix (1 : Fin 2)) (0 : Fin 2)
    have h11 := congrFun (congrFun hz_eq_matrix (1 : Fin 2)) (1 : Fin 2)
    simp [unipotentSL, Matrix.mul_apply] at h10 h11
    have hc_zero : A (1 : Fin 2) (0 : Fin 2) = 0 := by
      by_cases hr_one : (z : Matrix (Fin 2) (Fin 2) F) 0 0 = 1
      · rw [hr_one, one_mul] at h11
        have hcancel := congrArg (fun y : F => y - A 1 1) h11
        have hct : A 1 0 * t.toAdd = 0 := by
          simpa using hcancel.symm
        exact (mul_eq_zero.mp hct).resolve_right ht_ne_zero
      · have hprod :
            (((z : Matrix (Fin 2) (Fin 2) F) 0 0) - 1) *
                A (1 : Fin 2) (0 : Fin 2) = 0 := by
          calc
            (((z : Matrix (Fin 2) (Fin 2) F) 0 0) - 1) * A 1 0 =
                ((z : Matrix (Fin 2) (Fin 2) F) 0 0) * A 1 0 - A 1 0 := by ring
            _ = 0 := by rw [h10]; ring
        exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hr_one)
    obtain ⟨aU, hfactor0⟩ :=
      eq_unipotentSLAddChar_mul_splitTorusSLHom_of_lowerLeft_eq_zero
        A hc_zero
    have hfactor :
        A = unipotentSL (A 0 1 * A 0 0) * splitTorusSL aU := by
      simpa [unipotentSL, splitTorusSL] using hfactor0
    have hfactor_q := congrArg qSL hfactor
    change qSL A ∈ U ⊔ T
    have hfactor_q' :
        qSL A = unipotent (A 0 1 * A 0 0) * splitTorus aU := by
      simpa [unipotent, splitTorus] using hfactor_q
    rw [hfactor_q']
    exact (U ⊔ T).mul_mem
      ((show U ≤ U ⊔ T from le_sup_left)
        ⟨Multiplicative.ofAdd (A 0 1 * A 0 0), rfl⟩)
      ((show T ≤ U ⊔ T from le_sup_right) ⟨aU, rfl⟩)
  exact ⟨U, T, hUcard, hU_isPGroup, hU_commutative, hT_cyclic,
    hTcard, hTcard_dvd, hT_le_normalizer, hT_fixedPointFree,
    hB_conjugate_torus, hnormalizer_le, unipotent, splitTorus,
    h_unipotent_injective, rfl, rfl, hsplit_conj,
    fun _ => rfl, fun _ => rfl⟩

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The normalizer quotient in Huppert II.8.21 embeds in the cyclic
split-torus quotient of a standard Borel subgroup. -/
theorem h821_borel_quotient_data
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hP_ne_bot : (P : Subgroup H) ≠ ⊥)
    (N : Subgroup H) (hN : N = Subgroup.normalizer (P : Set H))
    (PN : Subgroup N) [PN.Normal]
    (hPN : PN = (P : Subgroup H).subgroupOf N) :
    IsCyclic (N ⧸ PN) ∧
      Nat.card (N ⧸ PN) ∣
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
      (∀ n : N, n ∉ PN → ∀ x : (P : Subgroup H), x ≠ 1 →
        (n : H) * (x : H) * (n : H)⁻¹ ≠ (x : H)) ∧
      ∃ U T : Subgroup (PSL2MatrixGroup F),
        ∃ conjH : H →* PSL2MatrixGroup F,
          Function.Injective conjH ∧
          (∃ g : PSL2MatrixGroup F, ∀ h : H,
            conjH h = g * (h : PSL2MatrixGroup F) * g⁻¹) ∧
          IsMulCommutative U ∧
          IsCyclic T ∧
          Nat.card T =
            (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
          (∀ t : PSL2MatrixGroup F, t ∈ T →
            ∀ x : PSL2MatrixGroup F, x ∈ U →
              t * x * t⁻¹ = x → t = 1 ∨ x = 1) ∧
          (P : Subgroup H).map conjH ≤ U ∧
          U ⊔ T ≤ Subgroup.normalizer
            (U : Set (PSL2MatrixGroup F)) ∧
          (∀ x : PSL2MatrixGroup F, x ∈ U ⊔ T → x ∉ U →
            ∃ u : PSL2MatrixGroup F, u ∈ U ∧
              x ∈ T.map (MulAut.conj u).toMonoidHom) ∧
          (∀ n : N, conjH (n : H) ∈ U ⊔ T) ∧
          (∀ n : N, conjH (n : H) ∈ U ↔ n ∈ PN) ∧
          ∃ unipotent : AddChar F (PSL2MatrixGroup F),
            ∃ splitTorus : Fˣ →* PSL2MatrixGroup F,
              Function.Injective unipotent ∧
              U = unipotent.toMonoidHom.range ∧
              T = splitTorus.range ∧
              (∀ a : Fˣ, ∀ x : F,
                splitTorus a * unipotent x * (splitTorus a)⁻¹ =
                  unipotent ((a : F) ^ 2 * x)) ∧
              (∀ x : F, unipotent x =
                QuotientGroup.mk'
                  (Subgroup.center
                    (Matrix.SpecialLinearGroup (Fin 2) F))
                  (⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩ :
                    Matrix.SpecialLinearGroup (Fin 2) F)) ∧
              ∀ a : Fˣ, splitTorus a =
                QuotientGroup.mk'
                  (Subgroup.center
                    (Matrix.SpecialLinearGroup (Fin 2) F))
                  (⟨!![(a : F), 0; 0, (a⁻¹ : F)],
                      by simp [Matrix.det_fin_two]⟩ :
                    Matrix.SpecialLinearGroup (Fin 2) F) := by
  classical
  obtain ⟨U, T, hUcard, hU_isPGroup, hU_commutative,
      hT_cyclic, hTcard, hTcard_dvd, hT_le_normalizer,
      hT_fixedPointFree, hB_conjugate_torus, hnormalizer_le,
      unipotent, splitTorus, h_unipotent_injective,
      hU_range, hT_range, hsplit_conj, hunipotent_matrix,
      hsplitTorus_matrix⟩ :=
    h821_standard_borel_data hFcard
  obtain ⟨Q0, hU_le_Q0⟩ := hU_isPGroup.exists_le_sylow
  have hQ0card : Nat.card (Q0 : Subgroup (PSL2MatrixGroup F)) = Nat.card F := by
    rcases huppert_II_8_2_a_sylow_equiv_additive hFcard Q0 with ⟨eQ⟩
    exact (Nat.card_congr eQ.toEquiv).symm
  have hU_eq_Q0 : U = (Q0 : Subgroup (PSL2MatrixGroup F)) :=
    Subgroup.eq_of_le_of_card_ge hU_le_Q0 (by rw [hQ0card, hUcard])
  obtain ⟨Q, hQcomap⟩ := P.exists_comap_subtype_eq
  have hPmap_le_Q : (P : Subgroup H).map H.subtype ≤
      (Q : Subgroup (PSL2MatrixGroup F)) := by
    rw [Subgroup.map_le_iff_le_comap, hQcomap]
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq
    (PSL2MatrixGroup F) Q Q0
  let Pambient : Subgroup (PSL2MatrixGroup F) :=
    (P : Subgroup H).map H.subtype
  let Pconj : Subgroup (PSL2MatrixGroup F) :=
    Pambient.map (MulAut.conj g).toMonoidHom
  have hQconj_eq :
      (Q : Subgroup (PSL2MatrixGroup F)).map
          (MulAut.conj g).toMonoidHom = U := by
    have hg' := congrArg
      (fun S : Sylow p (PSL2MatrixGroup F) =>
        (S : Subgroup (PSL2MatrixGroup F))) hg
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def,
      ← hU_eq_Q0] at hg'
    exact hg'
  have hPconj_le_U : Pconj ≤ U := by
    rw [← hQconj_eq]
    exact Subgroup.map_mono hPmap_le_Q
  have hPambient_ne_bot : Pambient ≠ ⊥ := by
    intro hbot
    apply hP_ne_bot
    exact (Subgroup.map_eq_bot_iff_of_injective
      (P : Subgroup H) H.subtype_injective).mp hbot
  have hPconj_ne_bot : Pconj ≠ ⊥ := by
    intro hbot
    apply hPambient_ne_bot
    exact (Subgroup.map_eq_bot_iff_of_injective Pambient
      (f := (MulAut.conj g).toMonoidHom)
      (MulAut.conj g).injective).mp hbot
  let B : Subgroup (PSL2MatrixGroup F) := U ⊔ T
  have hPconj_normalizer_le_B :
      Subgroup.normalizer (Pconj : Set (PSL2MatrixGroup F)) ≤ B := by
    simpa [B] using hnormalizer_le Pconj hPconj_le_U hPconj_ne_bot
  have h_normalizer_conj_to_B (n : N) :
      (MulAut.conj g) (H.subtype n) ∈ B := by
    have hn_normalizer : (n : H) ∈
        Subgroup.normalizer (P : Set H) := by
      rw [← hN]
      exact n.property
    have hn_ambient :
        H.subtype n ∈ Subgroup.normalizer
          (Pambient : Set (PSL2MatrixGroup F)) := by
      apply Subgroup.le_normalizer_map H.subtype
      exact ⟨n, hn_normalizer, rfl⟩
    have hn_conj :
        (MulAut.conj g) (H.subtype n) ∈
          Subgroup.normalizer (Pconj : Set (PSL2MatrixGroup F)) := by
      change (MulAut.conj g) (H.subtype n) ∈
        Subgroup.normalizer
          ((Pambient.map (MulAut.conj g).toMonoidHom :
            Subgroup (PSL2MatrixGroup F)) : Set (PSL2MatrixGroup F))
      apply Subgroup.le_normalizer_map (MulAut.conj g).toMonoidHom
      exact ⟨H.subtype n, hn_ambient, rfl⟩
    exact hPconj_normalizer_le_B hn_conj
  let conjH : H →* PSL2MatrixGroup F :=
    (MulAut.conj g).toMonoidHom.comp H.subtype
  have hconjH_injective : Function.Injective conjH :=
    (MulAut.conj g).injective.comp H.subtype_injective
  let KH : Subgroup H := U.comap conjH
  have hP_le_KH : (P : Subgroup H) ≤ KH := by
    intro x hx
    change conjH x ∈ U
    apply hPconj_le_U
    change conjH x ∈
      Pambient.map (MulAut.conj g).toMonoidHom
    refine ⟨H.subtype x, ?_, rfl⟩
    exact ⟨x, hx, rfl⟩
  have hKH_isPGroup : IsPGroup p KH :=
    hU_isPGroup.comap_of_injective conjH hconjH_injective
  have hKH_eq_P : KH = (P : Subgroup H) :=
    P.is_maximal' hKH_isPGroup hP_le_KH
  have hU_le_B : U ≤ B := by
    exact le_sup_left
  have hT_le_B : T ≤ B := by
    exact le_sup_right
  let UB : Subgroup B := U.subgroupOf B
  let TB : Subgroup B := T.subgroupOf B
  let hUB_normal : UB.Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer
      (sup_le Subgroup.le_normalizer hT_le_normalizer)
  have hUB_sup_TB : UB ⊔ TB = ⊤ := by
    have hsup := Subgroup.subgroupOf_sup hU_le_B hT_le_B
    simpa [B, UB, TB] using hsup.symm
  have hTB_cyclic : IsCyclic TB := by
    let eTB : TB ≃* T := Subgroup.subgroupOfEquivOfLe hT_le_B
    let : IsCyclic T := hT_cyclic
    exact isCyclic_of_surjective eTB.symm eTB.symm.surjective
  let borelQuotient : B →* B ⧸ UB := QuotientGroup.mk' UB
  have hmap_UB_bot : Subgroup.map borelQuotient UB = ⊥ := by
    rw [Subgroup.map_eq_bot_iff]
    exact le_of_eq (QuotientGroup.ker_mk' UB).symm
  have hmap_TB_top : Subgroup.map borelQuotient TB = ⊤ := by
    calc
      Subgroup.map borelQuotient TB =
          ⊥ ⊔ Subgroup.map borelQuotient TB := by simp
      _ = Subgroup.map borelQuotient (UB ⊔ TB) := by
        rw [Subgroup.map_sup, hmap_UB_bot]
      _ = Subgroup.map borelQuotient ⊤ := by rw [hUB_sup_TB]
      _ = ⊤ := Subgroup.map_top_of_surjective borelQuotient
        (QuotientGroup.mk'_surjective UB)
  let torusToBorelQuotient : TB →* B ⧸ UB :=
    borelQuotient.comp TB.subtype
  have htorusToBorelQuotient_surjective :
      Function.Surjective torusToBorelQuotient := by
    intro y
    have hy : y ∈ Subgroup.map borelQuotient TB := by
      rw [hmap_TB_top]
      trivial
    rcases hy with ⟨b, hb, hby⟩
    exact ⟨⟨b, hb⟩, hby⟩
  have hB_quotient_cyclic : IsCyclic (B ⧸ UB) := by
    let : IsCyclic TB := hTB_cyclic
    exact isCyclic_of_surjective torusToBorelQuotient
      htorusToBorelQuotient_surjective
  have hB_quotient_card_dvd : Nat.card (B ⧸ UB) ∣ Nat.card T := by
    have hdvd := Subgroup.card_dvd_of_surjective torusToBorelQuotient
      htorusToBorelQuotient_surjective -- PORT: `card_dvd_of_surjective` takes the hom explicitly
    have hTBcard : Nat.card TB = Nat.card T :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hT_le_B).toEquiv
    rwa [hTBcard] at hdvd
  let normToB : N →* B :=
    (conjH.comp N.subtype).codRestrict B h_normalizer_conj_to_B
  have hnormToB_injective : Function.Injective normToB := by
    intro x y hxy
    apply Subtype.ext
    apply hconjH_injective
    exact congrArg Subtype.val hxy
  let normToBQuotient : N →* B ⧸ UB :=
    borelQuotient.comp normToB
  have hborelQuotient_ker : borelQuotient.ker = UB :=
    QuotientGroup.ker_mk' UB
  have hnormToBQuotient_ker : normToBQuotient.ker = PN := by
    ext n
    constructor
    · intro hn
      have hn' : normToB n ∈ borelQuotient.ker := hn
      rw [hborelQuotient_ker] at hn'
      have hnU : conjH (n : H) ∈ U := hn'
      have hnKH : (n : H) ∈ KH := hnU
      rw [hKH_eq_P] at hnKH
      rw [hPN]
      exact hnKH
    · intro hn
      have hnP : (n : H) ∈ (P : Subgroup H) := by
        rw [hPN] at hn
        exact hn
      have hnU : conjH (n : H) ∈ U := by
        change (n : H) ∈ KH
        rw [hKH_eq_P]
        exact hnP
      have hn' : normToB n ∈ borelQuotient.ker := by
        rw [hborelQuotient_ker]
        exact hnU
      exact hn'
  let eNormalizerQuotient : N ⧸ PN ≃* normToBQuotient.range :=
    (QuotientGroup.quotientMulEquivOfEq hnormToBQuotient_ker.symm).trans
      (QuotientGroup.quotientKerEquivRange normToBQuotient)
  have hNormalizer_quotient_cyclic : IsCyclic (N ⧸ PN) := by
    have hRangeCyclic : IsCyclic normToBQuotient.range := by
      let : IsCyclic (B ⧸ UB) := hB_quotient_cyclic
      exact Subgroup.isCyclic normToBQuotient.range
    let : IsCyclic normToBQuotient.range := hRangeCyclic
    exact isCyclic_of_surjective eNormalizerQuotient.symm
      eNormalizerQuotient.symm.surjective
  have hNormalizer_quotient_card_dvd :
      Nat.card (N ⧸ PN) ∣
        (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
    have hRange_dvd :
        Nat.card normToBQuotient.range ∣ Nat.card (B ⧸ UB) :=
      normToBQuotient.range.card_subgroup_dvd_card
    have hdvd := dvd_trans hRange_dvd hB_quotient_card_dvd
    have hquotient_eq_range :
        Nat.card (N ⧸ PN) = Nat.card normToBQuotient.range :=
      Nat.card_congr eNormalizerQuotient.toEquiv
    rw [hquotient_eq_range]
    rw [← hTcard]
    exact hdvd
  have hP_map_conjH_le_U : (P : Subgroup H).map conjH ≤ U := by
    rw [Subgroup.map_le_iff_le_comap]
    exact hP_le_KH
  have hB_le_normalizer :
      U ⊔ T ≤ Subgroup.normalizer
        (U : Set (PSL2MatrixGroup F)) :=
    sup_le Subgroup.le_normalizer hT_le_normalizer
  have hconjH_mem_U_iff (n : N) :
      conjH (n : H) ∈ U ↔ n ∈ PN := by
    constructor
    · intro hnU
      have hnKH : (n : H) ∈ KH := hnU
      rw [hKH_eq_P] at hnKH
      rw [hPN]
      exact hnKH
    · intro hn
      have hnP : (n : H) ∈ (P : Subgroup H) := by
        rw [hPN] at hn
        exact hn
      change (n : H) ∈ KH
      rw [hKH_eq_P]
      exact hnP
  have hNormalizer_fixedPointFree :
      ∀ n : N, n ∉ PN → ∀ x : (P : Subgroup H), x ≠ 1 →
        (n : H) * (x : H) * (n : H)⁻¹ ≠ (x : H) := by
    intro n hnPN x hx hfix
    have hn_not_U : conjH (n : H) ∉ U := by
      intro hnU
      exact hnPN ((hconjH_mem_U_iff n).mp hnU)
    obtain ⟨u, huU, hntorus⟩ :=
      hB_conjugate_torus (conjH (n : H))
        (h_normalizer_conj_to_B n) hn_not_U
    rcases hntorus with ⟨t, htT, ht⟩
    change u * t * u⁻¹ = conjH (n : H) at ht
    have hxU : conjH (x : H) ∈ U :=
      hP_map_conjH_le_U (Subgroup.mem_map_of_mem conjH x.property)
    let x' : PSL2MatrixGroup F := u⁻¹ * conjH (x : H) * u
    have hx'U : x' ∈ U := by
      exact U.mul_mem (U.mul_mem (U.inv_mem huU) hxU) huU
    have hx'ne : x' ≠ 1 := by
      intro hx'one
      apply hx
      apply Subtype.ext
      apply hconjH_injective
      have hconjx : conjH (x : H) = 1 := by
        calc
          conjH (x : H) = u * x' * u⁻¹ := by
            dsimp [x']
            group
          _ = 1 := by rw [hx'one]; simp
      simpa using hconjx
    have hfixMap :
        conjH (n : H) * conjH (x : H) * (conjH (n : H))⁻¹ =
          conjH (x : H) := by
      simpa using congrArg conjH hfix
    have hfix' : t * x' * t⁻¹ = x' := by
      dsimp [x']
      calc
        t * (u⁻¹ * conjH (x : H) * u) * t⁻¹ =
            u⁻¹ * ((u * t * u⁻¹) * conjH (x : H) *
              (u * t * u⁻¹)⁻¹) * u := by group
        _ = u⁻¹ * (conjH (n : H) * conjH (x : H) *
              (conjH (n : H))⁻¹) * u := by rw [ht]
        _ = u⁻¹ * conjH (x : H) * u := by rw [hfixMap]
    have htne : t ≠ 1 := by
      intro htone
      apply hn_not_U
      rw [← ht, htone]
      simp
    rcases hT_fixedPointFree t htT x' hx'U hfix' with htone | hx'one
    · exact htne htone
    · exact hx'ne hx'one
  exact ⟨hNormalizer_quotient_cyclic, hNormalizer_quotient_card_dvd,
    hNormalizer_fixedPointFree, U, T, conjH, hconjH_injective,
    ⟨g, fun _ => rfl⟩,
    hU_commutative, hT_cyclic,
    hTcard, hT_fixedPointFree, hP_map_conjH_le_U, hB_le_normalizer,
    hB_conjugate_torus, h_normalizer_conj_to_B,
    hconjH_mem_U_iff, unipotent, splitTorus,
    h_unipotent_injective, hU_range, hT_range, hsplit_conj,
    hunipotent_matrix, hsplitTorus_matrix⟩


private theorem h821_complement_maximal_of_overgroups_coprime
    {H : Type u} [Group H] [Finite H]
    (N : Subgroup H) (PN C : Subgroup N) [PN.Normal]
    (hcomp : PN.IsComplement' C)
    (hovergroups :
      let W : Subgroup H := C.map N.subtype
      ∀ V : Subgroup H, IsCyclic V → W ≤ V → W ≠ ⊥ →
        V ≤ N ∧ Nat.Coprime (Nat.card PN) (Nat.card V)) :
    let W : Subgroup H := C.map N.subtype
    W = ⊥ ∨
      (1 < Nat.card W ∧
        ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) := by
  classical
  let W : Subgroup H := C.map N.subtype
  by_cases hWbot : W = ⊥
  · exact Or.inl hWbot
  · right
    refine ⟨(Subgroup.one_lt_card_iff_ne_bot W).2 hWbot, ?_⟩
    intro V hVcyclic hWV
    obtain ⟨hV_le_N, hcoprime⟩ :=
      hovergroups V hVcyclic hWV hWbot
    let VN : Subgroup N := V.subgroupOf N
    have hC_le_VN : C ≤ VN := by
      intro c hc
      change (c : H) ∈ V
      apply hWV
      exact Subgroup.mem_map_of_mem N.subtype hc
    have hVNcard : Nat.card VN = Nat.card V :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hV_le_N).toEquiv
    have hdisjoint : Disjoint PN VN := by
      rw [disjoint_iff, eq_bot_iff]
      intro x hx
      have hx_order_PN : orderOf x ∣ Nat.card PN := by
        simpa [Subgroup.orderOf_coe] using
          (orderOf_dvd_natCard (⟨x, hx.1⟩ : PN))
      have hx_order_VN : orderOf x ∣ Nat.card VN := by
        simpa [Subgroup.orderOf_coe] using
          (orderOf_dvd_natCard (⟨x, hx.2⟩ : VN))
      have hcoprime' : Nat.Coprime (Nat.card PN) (Nat.card VN) := by
        rw [hVNcard]
        exact hcoprime
      apply orderOf_eq_one_iff.mp
      apply Nat.eq_one_of_dvd_coprimes hcoprime'
      · exact hx_order_PN
      · exact hx_order_VN
    have hsup : PN ⊔ VN = ⊤ := by
      apply top_unique
      rw [← hcomp.sup_eq_top]
      exact sup_le_sup_left hC_le_VN PN
    have hmul : (PN : Set N) * (VN : Set N) = Set.univ := by
      rw [← Subgroup.coe_mul_of_right_le_normalizer_left PN VN
        Subgroup.le_normalizer_of_normal, hsup]
      rfl
    have hcompV : PN.IsComplement' VN :=
      Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisjoint hmul
    have hcardCV : Nat.card C = Nat.card VN := by
      calc
        Nat.card C = PN.index := hcomp.symm.index_eq_card.symm
        _ = Nat.card VN := hcompV.symm.index_eq_card
    have hCV : C = VN :=
      Subgroup.eq_of_le_of_card_ge hC_le_VN (by rw [hcardCV])
    calc
      V = VN.map N.subtype :=
        (Subgroup.map_subgroupOf_eq_of_le hV_le_N).symm
      _ = C.map N.subtype := by rw [← hCV]
      _ = W := rfl

private theorem h821_cyclic_overgroup_partition_component
    {G H : Type u} [Group G] [Group H] [Finite H]
    (Family : Subgroup G → Prop)
    (hpartition : ∀ x : G, x ≠ 1 →
      ∃! T : Subgroup G, x ∈ T ∧ Family T)
    (embed : H →* G) (hembed : Function.Injective embed)
    (W : Subgroup H) (A : Subgroup G) (qminus : ℕ)
    (hseed : ∃ x : H, x ∈ W ∧ x ≠ 1 ∧ embed x ∈ A)
    (hAfamily : Family A) (hAcard : Nat.card A ∣ qminus) :
    ∀ V : Subgroup H, IsCyclic V → W ≤ V →
      V.map embed ≤ A ∧ Nat.card V ∣ qminus := by
  intro V hVcyclic hWV
  obtain ⟨x, hxW, hx, hxA⟩ := hseed
  have hxembed : embed x ≠ 1 := by
    intro h
    apply hx
    exact hembed (h.trans (map_one embed).symm)
  have hVmap_cyclic : IsCyclic (V.map embed) := by
    exact (MulEquiv.isCyclic
      (Subgroup.equivMapOfInjective V embed hembed)).mp hVcyclic
  have hVmap_le : V.map embed ≤ A :=
    cyclic_le_unique_partition_family Family hpartition hxembed
      hxA hAfamily
      (Subgroup.mem_map_of_mem embed (hWV hxW)) hVmap_cyclic
  refine ⟨hVmap_le, ?_⟩
  have hmapcard : Nat.card (V.map embed) = Nat.card V :=
    Subgroup.card_map_of_injective hembed
  rw [← hmapcard]
  exact dvd_trans (Subgroup.card_dvd_of_le hVmap_le) hAcard


/-- An injective embedding into a commutative ambient `p`-subgroup reflects
normalization of that ambient subgroup back to a Sylow subgroup. -/
private theorem sylow_mem_normalizer_of_embed_mem_normalizer
    {H : Type u} {G : Type v} [Group H] [Finite H] [Group G]
    {p : ℕ} [Fact p.Prime]
    (embed : H →* G) (hembed : Function.Injective embed)
    (P : Sylow p H) (U B : Subgroup G)
    (hU_comm : IsMulCommutative U)
    (hP_le_U : (P : Subgroup H).map embed ≤ U)
    (hB_le : B ≤ Subgroup.normalizer (U : Set G))
    (y : H) (hyB : embed y ∈ B) :
    y ∈ Subgroup.normalizer ((P : Subgroup H) : Set H) := by
  let : IsMulCommutative U := hU_comm
  let K : Subgroup H :=
    (P : Subgroup H).map (MulAut.conj y).toMonoidHom
  have hyN : embed y ∈ Subgroup.normalizer (U : Set G) := hB_le hyB
  have hK_map_le_U : K.map embed ≤ U := by
    intro z hz
    rcases hz with ⟨k, hkK, rfl⟩
    rcases hkK with ⟨x, hxP, rfl⟩
    have hxU : embed x ∈ U :=
      hP_le_U (Subgroup.mem_map_of_mem embed hxP)
    have hconjU : embed y * embed x * (embed y)⁻¹ ∈ U :=
      (Subgroup.mem_normalizer_iff.mp hyN (embed x)).mp hxU
    simpa [MulAut.conj_apply] using hconjU
  have hK_p : IsPGroup p K :=
    P.isPGroup'.map (MulAut.conj y).toMonoidHom
  have hK_le_normalizer :
      K ≤ Subgroup.normalizer ((P : Subgroup H) : Set H) := by
    intro k hkK
    rw [← Subgroup.conjAct_pointwise_smul_iff]
    change (P : Subgroup H).map (MulAut.conj k).toMonoidHom =
      (P : Subgroup H)
    apply Subgroup.eq_of_le_of_card_ge
    · intro z hz
      rcases hz with ⟨x, hxP, rfl⟩
      have hkU : embed k ∈ U :=
        hK_map_le_U (Subgroup.mem_map_of_mem embed hkK)
      have hxU : embed x ∈ U :=
        hP_le_U (Subgroup.mem_map_of_mem embed hxP)
      have hcomm_embed : embed k * embed x = embed x * embed k :=
        setLike_mul_comm hkU hxU
      have hcomm : k * x = x * k := hembed (by simpa using hcomm_embed)
      change k * x * k⁻¹ ∈ (P : Subgroup H)
      rw [hcomm, mul_inv_cancel_right]
      exact hxP
    · rw [Subgroup.card_map_of_injective (MulAut.conj k).injective]
  have hsup_p : IsPGroup p ((P : Subgroup H) ⊔ K : Subgroup H) :=
    P.isPGroup'.to_sup_of_normal_left' hK_p hK_le_normalizer
  have hsup_eq : (P : Subgroup H) ⊔ K = (P : Subgroup H) :=
    P.is_maximal' hsup_p le_sup_left
  have hK_le_P : K ≤ (P : Subgroup H) := by
    rw [← hsup_eq]
    exact le_sup_right
  have hK_card : Nat.card K = Nat.card (P : Subgroup H) := by
    exact Subgroup.card_map_of_injective (MulAut.conj y).injective
  have hK_eq : K = (P : Subgroup H) :=
    Subgroup.eq_of_le_of_card_ge hK_le_P (by rw [hK_card])
  rw [← Subgroup.conjAct_pointwise_smul_iff]
  change K = (P : Subgroup H)
  exact hK_eq


/-- A nonidentity element of a cyclic split torus can only lie in the split
component of the II.8.5 partition. Exact split order then identifies that
component with the original torus. -/
private theorem h821_split_partition_seed
    {G : Type u} [Group G] [Finite G]
    (P U S T₀ B : Subgroup G)
    (hpartition : ∀ x : G, x ≠ 1 →
      ∃! A : Subgroup G, x ∈ A ∧
        ((∃ g, A = P.map (MulAut.conj g).toMonoidHom) ∨
          (∃ g, A = U.map (MulAut.conj g).toMonoidHom) ∨
          (∃ g, A = S.map (MulAut.conj g).toMonoidHom)))
    (hT₀cyclic : IsCyclic T₀) (hT₀B : T₀ ≤ B)
    (hP_T₀_coprime : Nat.Coprime (Nat.card P) (Nat.card T₀))
    (hT₀_U_card : Nat.card T₀ = Nat.card U)
    (hT₀_S_coprime : Nat.Coprime (Nat.card T₀) (Nat.card S))
    {x : G} (hx : x ≠ 1) (hxT₀ : x ∈ T₀) :
    ∃ A : Subgroup G, x ∈ A ∧
      ((∃ g, A = P.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, A = U.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, A = S.map (MulAut.conj g).toMonoidHom)) ∧
      A ≤ B ∧ Nat.card A = Nat.card T₀ := by
  let Family : Subgroup G → Prop := fun A =>
    (∃ g, A = P.map (MulAut.conj g).toMonoidHom) ∨
      (∃ g, A = U.map (MulAut.conj g).toMonoidHom) ∨
      (∃ g, A = S.map (MulAut.conj g).toMonoidHom)
  have hpartition' : ∀ y : G, y ≠ 1 →
      ∃! A : Subgroup G, y ∈ A ∧ Family A := by
    simpa [Family] using hpartition
  obtain ⟨A, hxA, hAfamily⟩ := (hpartition' x hx).exists
  have hT₀_le_A : T₀ ≤ A :=
    cyclic_le_unique_partition_family Family hpartition'
      hx hxA hAfamily hxT₀ hT₀cyclic
  rcases hAfamily with ⟨g, hAg⟩ | ⟨g, hAg⟩ | ⟨g, hAg⟩
  · exfalso
    have hcop : Nat.Coprime (Nat.card T₀) (Nat.card A) := by
      rw [hAg, Subgroup.card_map_of_injective (MulAut.conj g).injective]
      exact hP_T₀_coprime.symm
    exact hx (hmem_eq_one_of_coprime_card T₀ A hcop
      hxT₀ (hT₀_le_A hxT₀))
  · have hcard : Nat.card T₀ = Nat.card A := by
      rw [hAg, Subgroup.card_map_of_injective (MulAut.conj g).injective]
      exact hT₀_U_card
    have hT₀_eq_A : T₀ = A :=
      Subgroup.eq_of_le_of_card_ge hT₀_le_A (by rw [hcard])
    refine ⟨A, hxA, Or.inr (Or.inl ⟨g, hAg⟩), ?_, hcard.symm⟩
    rw [← hT₀_eq_A]
    exact hT₀B
  · exfalso
    have hcop : Nat.Coprime (Nat.card T₀) (Nat.card A) := by
      rw [hAg, Subgroup.card_map_of_injective (MulAut.conj g).injective]
      exact hT₀_S_coprime
    exact hx (hmem_eq_one_of_coprime_card T₀ A hcop
      hxT₀ (hT₀_le_A hxT₀))


set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Sylow-normalizer part of Huppert II.8.22, with the nontrivial
boundary from II.8.21 made explicit. -/
theorem huppert_II_8_22_sylow_normalizer_shape
    {F : Type u} [Field F] [Finite F] {p f m r : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hPcard : Nat.card P = p ^ m)
    (Z : Fin r → Subgroup H)
    (_hcyclic : ∀ i, IsCyclic (Z i))
    (_hcoprime : ∀ i, Nat.Coprime p (Nat.card (Z i)))
    (_hmaximal : ∀ i (W : Subgroup H),
      IsCyclic W → Z i ≤ W → W = Z i)
    (hrepresentative : ∀ W : Subgroup H,
      IsCyclic W → 1 < Nat.card W →
      Nat.Coprime p (Nat.card W) →
      (∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) →
      ∃ i g, W = (Z i).map (MulAut.conj g).toMonoidHom) :
    1 < p ^ m →
      (Nat.card (Subgroup.normalizer (P : Set H)) = p ^ m ∨
        ∃ i, Nat.card (Subgroup.normalizer (P : Set H)) =
          p ^ m * Nat.card (Z i)) := by
  classical
  intro hPcard_gt
  have hP_ne_bot : (P : Subgroup H) ≠ ⊥ := by
    rw [← Subgroup.one_lt_card_iff_ne_bot, hPcard]
    exact hPcard_gt
  let N : Subgroup H := Subgroup.normalizer (P : Set H)
  have hN : N = Subgroup.normalizer (P : Set H) := rfl
  have hP_le_N : (P : Subgroup H) ≤ N := Subgroup.le_normalizer
  let PN : Subgroup N := (P : Subgroup H).subgroupOf N
  let : PN.Normal :=
    Subgroup.normal_subgroupOf_of_le_normalizer (by
      simp [N])
  obtain ⟨hquotient_cyclic, hquotient_card_dvd,
      _hNormalizer_fixedPointFree, U, T, embed, hembed, _hembed_conj,
      hU_comm, hT_cyclic, hTcard,
      _hT_fixedPointFree, hP_map_le_U, hB_le_normalizer, hB_conjugate_torus,
      hN_maps_B, hU_preimage, _hcoordinates⟩ :=
    h821_borel_quotient_data hFcard H P hP_ne_bot N hN PN rfl
  have hquotient_card_dvd_sub_one :
      Nat.card (N ⧸ PN) ∣ Nat.card F - 1 :=
    dvd_trans hquotient_card_dvd
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Nat.card F - 1) 2))
  let P₀ : Sylow p (PSL2MatrixGroup F) := default
  obtain ⟨U₈₅, S₈₅, hU₈₅_cyclic, hU₈₅_card,
      hS₈₅_cyclic, hS₈₅_card, hpartition⟩ :=
    huppert_II_8_5_a_psl2_partition hFcard P₀
  let Family : Subgroup (PSL2MatrixGroup F) → Prop := fun A =>
    (∃ g, A = (P₀ : Subgroup (PSL2MatrixGroup F)).map
      (MulAut.conj g).toMonoidHom) ∨
    (∃ g, A = U₈₅.map (MulAut.conj g).toMonoidHom) ∨
    (∃ g, A = S₈₅.map (MulAut.conj g).toMonoidHom)
  have hpartition' : ∀ x : PSL2MatrixGroup F, x ≠ 1 →
      ∃! A : Subgroup (PSL2MatrixGroup F), x ∈ A ∧ Family A := by
    simpa [Family] using hpartition
  have hP₀card :
      Nat.card (P₀ : Subgroup (PSL2MatrixGroup F)) = Nat.card F := by
    obtain ⟨eP₀⟩ := huppert_II_8_2_a_sylow_equiv_additive hFcard P₀
    exact (Nat.card_congr eP₀.toEquiv).symm
  have hP₀_T_coprime :
      Nat.Coprime
        (Nat.card (P₀ : Subgroup (PSL2MatrixGroup F)))
        (Nat.card T) := by
    rw [hP₀card, hTcard]
    exact hq_coprime_split_order (Nat.card F) Nat.card_pos
  have hT_U₈₅_card : Nat.card T = Nat.card U₈₅ := by
    rw [hTcard, hU₈₅_card]
  have hT_S₈₅_coprime : Nat.Coprime (Nat.card T) (Nat.card S₈₅) := by
    rw [hTcard, hS₈₅_card]
    exact hsplit_nonsplit_order_coprime
      (Nat.card F) (Finite.one_lt_card (α := F))
  have hTcard_dvd : Nat.card T ∣ Nat.card F - 1 := by
    rw [hTcard]
    exact Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Nat.card F - 1) 2)
  have hf_ne_zero : f ≠ 0 :=
    huppert_II_8_27_field_exponent_ne_zero hFcard
  have hp_dvd_cardF : p ∣ Nat.card F := by
    rw [hFcard]
    exact dvd_pow_self p hf_ne_zero
  have hp_not_dvd_cardF_sub_one : ¬ p ∣ Nat.card F - 1 := by
    intro hp_sub
    have hp_one : p ∣ 1 := by
      have h := Nat.dvd_sub hp_dvd_cardF hp_sub
      have hcard_pos : 0 < Nat.card F := Nat.card_pos
      have hsub : Nat.card F - (Nat.card F - 1) = 1 := by omega
      rwa [hsub] at h
    exact (Fact.out : p.Prime).not_dvd_one hp_one
  have hcop_p_cardF_sub_one : Nat.Coprime p (Nat.card F - 1) :=
    (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      hp_not_dvd_cardF_sub_one
  have hPNcard : Nat.card PN = p ^ m := by
    calc
      Nat.card PN = Nat.card P :=
        Nat.card_congr
          (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv
      _ = p ^ m := hPcard
  have hcomplement_maximal :
      ∀ C : Subgroup N, PN.IsComplement' C → IsCyclic C →
        let W : Subgroup H := C.map N.subtype
        W = ⊥ ∨
          (1 < Nat.card W ∧
            ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) := by
    intro C hcomp hC_cyclic
    let W : Subgroup H := C.map N.subtype
    have hovergroups :
        ∀ V : Subgroup H, IsCyclic V → W ≤ V → W ≠ ⊥ →
          V ≤ N ∧ Nat.Coprime (Nat.card PN) (Nat.card V) := by
      intro V hV_cyclic hWV hW_ne_bot
      obtain ⟨w, hw_ne⟩ :=
        Subgroup.ne_bot_iff_exists_ne_one.mp hW_ne_bot
      rcases w.property with ⟨c, hcC, hcw⟩
      have hc_ne : (c : H) ≠ 1 := by
        intro hc_one
        apply hw_ne
        apply Subtype.ext
        exact hcw.symm.trans hc_one
      have hc_not_U : embed (c : H) ∉ U := by
        intro hcU
        have hcPN : c ∈ PN := (hU_preimage c).mp hcU
        have hc_one : c = 1 :=
          Subgroup.disjoint_def.mp hcomp.disjoint hcPN hcC
        apply hc_ne
        simpa using congrArg Subtype.val hc_one
      obtain ⟨u, huU, hcuT⟩ :=
        hB_conjugate_torus (embed (c : H)) (hN_maps_B c) hc_not_U
      let T₀ : Subgroup (PSL2MatrixGroup F) :=
        T.map (MulAut.conj u).toMonoidHom
      have hT₀_cyclic : IsCyclic T₀ := by
        exact (MulEquiv.isCyclic
          (Subgroup.equivMapOfInjective T
            (MulAut.conj u).toMonoidHom
            (MulAut.conj u).injective)).mp hT_cyclic
      have hT₀card : Nat.card T₀ = Nat.card T :=
        Subgroup.card_map_of_injective (MulAut.conj u).injective
      have hT₀_le_B : T₀ ≤ U ⊔ T := by
        rw [Subgroup.map_le_iff_le_comap]
        intro t htT
        change u * t * u⁻¹ ∈ U ⊔ T
        exact (U ⊔ T).mul_mem
          ((U ⊔ T).mul_mem
            ((show U ≤ U ⊔ T from le_sup_left) huU)
            ((show T ≤ U ⊔ T from le_sup_right) htT))
          ((U ⊔ T).inv_mem ((show U ≤ U ⊔ T from le_sup_left) huU))
      have hP₀_T₀_coprime :
          Nat.Coprime
            (Nat.card (P₀ : Subgroup (PSL2MatrixGroup F)))
            (Nat.card T₀) := by
        rw [hT₀card]
        exact hP₀_T_coprime
      have hT₀_U₈₅_card : Nat.card T₀ = Nat.card U₈₅ := by
        rw [hT₀card]
        exact hT_U₈₅_card
      have hT₀_S₈₅_coprime :
          Nat.Coprime (Nat.card T₀) (Nat.card S₈₅) := by
        rw [hT₀card]
        exact hT_S₈₅_coprime
      have hc_embed_ne : embed (c : H) ≠ 1 := by
        intro hc_one
        apply hc_ne
        exact hembed (hc_one.trans (map_one embed).symm)
      obtain ⟨A, hcA, hAfamily, hA_le_B, hAcard⟩ :=
        h821_split_partition_seed
          (P₀ : Subgroup (PSL2MatrixGroup F)) U₈₅ S₈₅ T₀
          (U ⊔ T) hpartition hT₀_cyclic hT₀_le_B
          hP₀_T₀_coprime hT₀_U₈₅_card hT₀_S₈₅_coprime
          hc_embed_ne hcuT
      have hAfamily' : Family A := by
        simpa [Family] using hAfamily
      have hAcard_dvd : Nat.card A ∣ Nat.card F - 1 := by
        rw [hAcard, hT₀card]
        exact hTcard_dvd
      have hseed :
          ∃ x : H, x ∈ W ∧ x ≠ 1 ∧ embed x ∈ A := by
        refine ⟨(c : H), ?_, hc_ne, hcA⟩
        exact Subgroup.mem_map_of_mem N.subtype hcC
      obtain ⟨hVmap_le_A, hVcard_dvd⟩ :=
        h821_cyclic_overgroup_partition_component
          Family hpartition' embed hembed W A (Nat.card F - 1)
          hseed hAfamily' hAcard_dvd V hV_cyclic hWV
      have hV_le_N : V ≤ N := by
        intro y hyV
        rw [hN]
        apply sylow_mem_normalizer_of_embed_mem_normalizer
          embed hembed P U (U ⊔ T) hU_comm hP_map_le_U
          hB_le_normalizer y
        exact hA_le_B
          (hVmap_le_A (Subgroup.mem_map_of_mem embed hyV))
      have hcoprime_V :
          Nat.Coprime (Nat.card PN) (Nat.card V) := by
        rw [hPNcard]
        exact Nat.Coprime.of_dvd_right hVcard_dvd
          (hcop_p_cardF_sub_one.pow_left m)
      exact ⟨hV_le_N, hcoprime_V⟩
    exact h821_complement_maximal_of_overgroups_coprime N PN C hcomp
      hovergroups
  obtain ⟨W, hW_cyclic, hW_coprime, hW_boundary, hnormalizer_card⟩ :=
    h821_schur_zassenhaus_core hFcard H P hPcard N hN hP_le_N
      PN rfl hquotient_cyclic hquotient_card_dvd_sub_one hcomplement_maximal
  rcases hW_boundary with hW_bot | ⟨hW_card, hW_maximal⟩
  · left
    rw [hnormalizer_card, hPcard, hW_bot, Subgroup.card_bot, mul_one]
  · obtain ⟨i, g, hWrep⟩ :=
      hrepresentative W hW_cyclic hW_card hW_coprime hW_maximal
    right
    refine ⟨i, ?_⟩
    rw [hnormalizer_card, hPcard, hWrep,
      Subgroup.card_map_of_injective (MulAut.conj g).injective]


end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonCounting.lean (654 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Counting the three Dickson families

This module isolates the unique-family orbit counts and the Huppert II.8.22
counting equation.
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open scoped Pointwise

universe u v

private theorem huppert_II_8_22_punctured_subgroup_card
    {H : Type*} [Group H] [Finite H] (A : Subgroup H) :
    Nat.card {x : A // (x : H) ≠ 1} = Nat.card A - 1 := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype {x : A // (x : H) ≠ 1} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp

private theorem huppert_II_8_22_conjugacy_orbit_card
    {H : Type*} [Group H] [Finite H] (A : Subgroup H) :
    Nat.card {W : Subgroup H // ∃ g : H,
      W = A.map (MulAut.conj g).toMonoidHom} =
      (Subgroup.normalizer (A : Set H)).index := by
  classical
  let : MulAction H (Subgroup H) := MulAction.compHom _ MulAut.conj
  have horbit :
      MulAction.orbit H A =
        {W : Subgroup H | ∃ g : H,
          W = A.map (MulAut.conj g).toMonoidHom} := by
    ext W
    constructor
    · intro hW
      rcases hW with ⟨g, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, rfl⟩
  have hstab : MulAction.stabilizer H A =
      Subgroup.normalizer (A : Set H) := by
    ext g
    change g • A = A ↔ g ∈ Subgroup.normalizer (A : Set H)
    rw [eq_comm, SetLike.ext_iff,
      ← inv_mem_iff (G := H) (H := Subgroup.normalizer A),
      Subgroup.mem_normalizer_iff, inv_inv]
    exact
      forall_congr' fun h =>
        iff_congr Iff.rfl
          ⟨fun ⟨a, b, c⟩ => c ▸ by simpa [mul_assoc] using b,
            fun hh => ⟨(MulAut.conj g)⁻¹ h, hh,
              MulAut.apply_inv_self H (MulAut.conj g) h⟩⟩
  change Nat.card ↥{W : Subgroup H | ∃ g : H,
    W = A.map (MulAut.conj g).toMonoidHom} = _
  rw [← horbit, Nat.card_coe_set_eq,
    ← MulAction.index_stabilizer H A, hstab]

theorem huppert_II_8_22_partition_count_of_unique_family
    {H : Type*} [Group H] [Finite H] {p m r : ℕ} [Fact p.Prime]
    (P : Sylow p H) (hPcard : Nat.card P = p ^ m)
    (Z : Fin r → Subgroup H)
    (hunique : ∀ x : H, x ≠ 1 →
      ∃! A : (Sylow p H) ⊕
          (Σ i : Fin r, {W : Subgroup H // ∃ g : H,
            W = (Z i).map (MulAut.conj g).toMonoidHom}),
        x ∈ match A with
          | Sum.inl Q => (Q : Subgroup H)
          | Sum.inr z => (z.2.1 : Subgroup H)) :
    Nat.card H =
      1 + (p ^ m - 1) *
          (Subgroup.normalizer (P : Set H)).index +
        ∑ i, (Nat.card (Z i) - 1) *
          (Subgroup.normalizer (Z i : Set H)).index := by
  classical
  let Family := (Sylow p H) ⊕
    (Σ i : Fin r, {W : Subgroup H // ∃ g : H,
      W = (Z i).map (MulAut.conj g).toMonoidHom})
  let carrier : Family → Subgroup H := fun A =>
    match A with
    | Sum.inl Q => (Q : Subgroup H)
    | Sum.inr z => (z.2.1 : Subgroup H)
  have hunique' : ∀ x : H, x ≠ 1 → ∃! A : Family, x ∈ carrier A := by
    intro x hx
    exact hunique x hx
  let Piece := Σ A : Family, {x : carrier A // (x : H) ≠ 1}
  let decode : Unit ⊕ Piece → H := fun z =>
    match z with
    | Sum.inl _ => 1
    | Sum.inr y => (y.2.1 : H)
  have hdecode_bij : Function.Bijective decode := by
    constructor
    · intro a b hab
      rcases a with _ | a
      · rcases b with _ | b
        · rfl
        · exfalso
          exact b.2.2 (by simpa [decode] using hab.symm)
      · rcases b with _ | b
        · exfalso
          exact a.2.2 (by simpa [decode] using hab)
        · rcases a with ⟨A, x⟩
          rcases b with ⟨B, y⟩
          have hxy : (x.1 : H) = (y.1 : H) := by
            simpa [decode] using hab
          have hAB : A = B := by
            apply (hunique' (x.1 : H) x.2).unique
            · exact x.1.2
            · rw [hxy]
              exact y.1.2
          subst B
          have hxy' : x = y := by
            apply Subtype.ext
            apply Subtype.ext
            exact hxy
          subst y
          rfl
    · intro x
      by_cases hx : x = 1
      · exact ⟨Sum.inl (), by simp [decode, hx]⟩
      · obtain ⟨A, hxA⟩ := (hunique' x hx).exists
        refine ⟨Sum.inr ⟨A, ⟨⟨x, hxA⟩, hx⟩⟩, ?_⟩
        rfl
  let e : Unit ⊕ Piece ≃ H := Equiv.ofBijective decode hdecode_bij
  have hcard_decomp : Nat.card H = 1 + Nat.card Piece := by
    calc
      Nat.card H = Nat.card (Unit ⊕ Piece) := (Nat.card_congr e).symm
      _ = Nat.card Unit + Nat.card Piece := Nat.card_sum
      _ = 1 + Nat.card Piece := by rw [Nat.card_unique]
  have hSylow_card (Q : Sylow p H) : Nat.card Q = p ^ m := by
    calc
      Nat.card Q = Nat.card P := Nat.card_congr (Sylow.equiv Q P).toEquiv
      _ = p ^ m := hPcard
  have hConj_card (i : Fin r) :
      Nat.card {W : Subgroup H // ∃ g : H,
        W = (Z i).map (MulAut.conj g).toMonoidHom} =
        (Subgroup.normalizer (Z i : Set H)).index :=
    huppert_II_8_22_conjugacy_orbit_card (Z i)
  have hConj_subgroup_card (i : Fin r)
      (W : {W : Subgroup H // ∃ g : H,
        W = (Z i).map (MulAut.conj g).toMonoidHom}) :
      Nat.card W.1 = Nat.card (Z i) := by
    rcases W.2 with ⟨g, hg⟩
    rw [hg]
    exact Nat.card_congr ((MulAut.conj g).subgroupMap (Z i)).toEquiv.symm
  let PPiece := Σ Q : Sylow p H,
    {x : (Q : Subgroup H) // (x : H) ≠ 1}
  let ZIndex := Σ i : Fin r, {W : Subgroup H // ∃ g : H,
    W = (Z i).map (MulAut.conj g).toMonoidHom}
  let ZPiece := Σ z : ZIndex,
    {x : (z.2.1 : Subgroup H) // (x : H) ≠ 1}
  have hPpiece_card :
      Nat.card PPiece = Nat.card (Sylow p H) * (p ^ m - 1) := by
    let : Fintype (Sylow p H) := Fintype.ofFinite (Sylow p H)
    let (Q : Sylow p H) :
        Fintype {x : (Q : Subgroup H) // (x : H) ≠ 1} :=
      Fintype.ofFinite _
    change Nat.card (Σ Q : Sylow p H,
      {x : (Q : Subgroup H) // (x : H) ≠ 1}) = _
    rw [Nat.card_sigma]
    simp_rw [huppert_II_8_22_punctured_subgroup_card, hSylow_card]
    simp
  have hZpiece_card :
      Nat.card ZPiece =
        ∑ i, Nat.card {W : Subgroup H // ∃ g : H,
            W = (Z i).map (MulAut.conj g).toMonoidHom} *
          (Nat.card (Z i) - 1) := by
    let (i : Fin r) :
        Fintype {W : Subgroup H // ∃ g : H,
          W = (Z i).map (MulAut.conj g).toMonoidHom} :=
      Fintype.ofFinite _
    let : Fintype ZIndex := inferInstance
    let (z : ZIndex) :
        Fintype {x : (z.2.1 : Subgroup H) // (x : H) ≠ 1} :=
      Fintype.ofFinite _
    change Nat.card (Σ z :
      (Σ i : Fin r, {W : Subgroup H // ∃ g : H,
        W = (Z i).map (MulAut.conj g).toMonoidHom}),
      {x : (z.2.1 : Subgroup H) // (x : H) ≠ 1}) = _
    rw [Nat.card_sigma]
    change (∑ z :
      (Σ i : Fin r, {W : Subgroup H // ∃ g : H,
        W = (Z i).map (MulAut.conj g).toMonoidHom}),
      Nat.card {x : (z.2.1 : Subgroup H) // (x : H) ≠ 1}) = _
    rw [Fintype.sum_sigma]
    simp_rw [huppert_II_8_22_punctured_subgroup_card,
      hConj_subgroup_card]
    simp
    apply Finset.sum_congr rfl
    intro i hi
    let : Fintype {W : Subgroup H // ∃ g : H,
        W = (Z i).map (MulAut.conj g)} :=
      Fintype.ofFinite _
    apply congrArg (fun n => n * (Nat.card (Z i) - 1))
    exact Nat.card_eq_fintype_card.symm
  have hPiece_card :
      Nat.card Piece =
        Nat.card (Sylow p H) * (p ^ m - 1) +
          ∑ i, Nat.card {W : Subgroup H // ∃ g : H,
              W = (Z i).map (MulAut.conj g).toMonoidHom} *
            (Nat.card (Z i) - 1) := by
    have hsplit : Nat.card Piece = Nat.card PPiece + Nat.card ZPiece := by
      let esplit := Equiv.sumSigmaDistrib
        (fun A : Family => {x : carrier A // (x : H) ≠ 1})
      calc
        Nat.card Piece = Nat.card (PPiece ⊕ ZPiece) := by
          simpa [Piece, PPiece, ZPiece, ZIndex, Family, carrier] using
            Nat.card_congr esplit
        _ = Nat.card PPiece + Nat.card ZPiece := Nat.card_sum
    rw [hsplit, hPpiece_card, hZpiece_card]
  calc
    Nat.card H = 1 + Nat.card Piece := hcard_decomp
    _ = 1 +
        (Nat.card (Sylow p H) * (p ^ m - 1) +
          ∑ i, Nat.card {W : Subgroup H // ∃ g : H,
              W = (Z i).map (MulAut.conj g).toMonoidHom} *
            (Nat.card (Z i) - 1)) := by rw [hPiece_card]
    _ = 1 + (p ^ m - 1) *
          (Subgroup.normalizer (P : Set H)).index +
        ∑ i, (Nat.card (Z i) - 1) *
          (Subgroup.normalizer (Z i : Set H)).index := by
      rw [P.card_eq_index_normalizer]
      simp_rw [hConj_card]
      ac_rfl

/-- The subgroup form of the unique partition used in Huppert II.8.22. -/
theorem huppert_II_8_22_unique_family
    {F : Type u} [Field F] [Finite F] {p f r : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (Z : Fin r → Subgroup H)
    (hcyclic : ∀ i, IsCyclic (Z i))
    (_hnontrivial : ∀ i, 1 < Nat.card (Z i))
    (hcoprime : ∀ i, Nat.Coprime p (Nat.card (Z i)))
    (hmaximal : ∀ i (W : Subgroup H),
      IsCyclic W → Z i ≤ W → W = Z i)
    (hrepresentative : ∀ W : Subgroup H,
      IsCyclic W → 1 < Nat.card W →
      Nat.Coprime p (Nat.card W) →
      (∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) →
      ∃ i g, W = (Z i).map (MulAut.conj g).toMonoidHom)
    (hdistinct : ∀ i j g,
      (Z i).map (MulAut.conj g).toMonoidHom = Z j → i = j) :
    ∀ x : H, x ≠ 1 →
      ∃! A : (Sylow p H) ⊕
          (Σ i : Fin r, {W : Subgroup H // ∃ g : H,
            W = (Z i).map (MulAut.conj g).toMonoidHom}),
        x ∈ match A with
          | Sum.inl Q => (Q : Subgroup H)
          | Sum.inr z => (z.2.1 : Subgroup H) := by
  classical
  let : MulAction H (Subgroup H) := MulAction.compHom _ MulAut.conj
  let P0 : Sylow p (PSL2MatrixGroup F) := default
  obtain ⟨U, S, hUcyclic, hUcard, hScyclic, hScard, hpartition⟩ :=
    huppert_II_8_5_a_psl2_partition hFcard P0
  have hmap_cyclic (A : Subgroup (PSL2MatrixGroup F))
      (hA : IsCyclic A) (g : PSL2MatrixGroup F) :
      IsCyclic (A.map (MulAut.conj g).toMonoidHom) := by
    let : IsCyclic A := hA
    let e := (MulAut.conj g).subgroupMap A
    exact isCyclic_of_surjective e.toMonoidHom e.surjective
  have hcyclic_le_family
      {x : PSL2MatrixGroup F} (hx : x ≠ 1)
      {T V : Subgroup (PSL2MatrixGroup F)}
      (hxT : x ∈ T)
      (hTfamily :
        (∃ g, T = (P0 : Subgroup (PSL2MatrixGroup F)).map
          (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T = U.map (MulAut.conj g).toMonoidHom) ∨
        (∃ g, T = S.map (MulAut.conj g).toMonoidHom))
      (hxV : x ∈ V) (hVcyclic : IsCyclic V) : V ≤ T := by
    let : IsCyclic V := hVcyclic
    rcases IsCyclic.exists_zpow_surjective (G := V) with ⟨v, hv⟩
    have hv_ne : (v : PSL2MatrixGroup F) ≠ 1 := by
      intro hv_one
      obtain ⟨n, hn⟩ := hv ⟨x, hxV⟩
      have hnval : (v ^ n : V) = ⟨x, hxV⟩ := hn
      have hnval' := congrArg Subtype.val hnval
      change ((v : PSL2MatrixGroup F) ^ n) = x at hnval'
      simp [hv_one] at hnval'
      exact hx hnval'.symm
    obtain ⟨Tv, hvTv, _hTv_unique⟩ :=
      hpartition (v : PSL2MatrixGroup F) hv_ne
    have hxTv : x ∈ Tv := by
      obtain ⟨n, hn⟩ := hv ⟨x, hxV⟩
      have hnval : (v : PSL2MatrixGroup F) ^ n = x :=
        congrArg Subtype.val hn
      have hvpow : (v : PSL2MatrixGroup F) ^ n ∈ Tv :=
        Tv.zpow_mem hvTv.1 n
      rwa [hnval] at hvpow
    have hTvT : Tv = T :=
      (hpartition x hx).unique ⟨hxTv, hvTv.2⟩ ⟨hxT, hTfamily⟩
    intro y hyV
    obtain ⟨n, hn⟩ := hv ⟨y, hyV⟩
    have hnval : (v : PSL2MatrixGroup F) ^ n = y :=
      congrArg Subtype.val hn
    have hypow : (v : PSL2MatrixGroup F) ^ n ∈ Tv :=
      Tv.zpow_mem hvTv.1 n
    rw [hTvT, hnval] at hypow
    exact hypow
  have hmap_cyclic_H (A : Subgroup H) (hA : IsCyclic A) (g : H) :
      IsCyclic (g • A : Subgroup H) := by
    change IsCyclic (A.map (MulAut.conj g).toMonoidHom)
    let : IsCyclic A := hA
    let e := (MulAut.conj g).subgroupMap A
    exact isCyclic_of_surjective e.toMonoidHom e.surjective
  have hconj_maximal (i : Fin r) (g : H) :
      ∀ V : Subgroup H, IsCyclic V →
        (g • Z i : Subgroup H) ≤ V → V = (g • Z i : Subgroup H) := by
    intro V hV hle
    have hback_cyclic : IsCyclic (g⁻¹ • V : Subgroup H) :=
      hmap_cyclic_H V hV g⁻¹
    have hback_le : Z i ≤ (g⁻¹ • V : Subgroup H) := by
      have hmap := Subgroup.map_mono
        (f := (MulAut.conj g⁻¹).toMonoidHom) hle
      change (g⁻¹ • (g • Z i) : Subgroup H) ≤
        (g⁻¹ • V : Subgroup H) at hmap
      simpa using hmap
    have heq : (g⁻¹ • V : Subgroup H) = Z i :=
      hmaximal i (g⁻¹ • V : Subgroup H) hback_cyclic hback_le
    have hfront := congrArg (fun W : Subgroup H => g • W) heq
    simpa using hfront
  have hindices_eq (i j : Fin r) (g h : H)
      (heq :
        (Z i).map (MulAut.conj g).toMonoidHom =
          (Z j).map (MulAut.conj h).toMonoidHom) : i = j := by
    have hcancel :
        ((Z i).map (MulAut.conj g).toMonoidHom).map
            (MulAut.conj h).symm.toMonoidHom = Z j :=
      (Subgroup.map_symm_eq_iff_map_eq
        (Z j) (e := MulAut.conj h)).mpr heq.symm
    have hsingle :
        (Z i).map (MulAut.conj (h⁻¹ * g)).toMonoidHom = Z j := by
      calc
        (Z i).map (MulAut.conj (h⁻¹ * g)).toMonoidHom =
            ((Z i).map (MulAut.conj g).toMonoidHom).map
              (MulAut.conj h).symm.toMonoidHom := by
                rw [Subgroup.map_map]
                congr 1
                ext y
                simp [MulAut.conj_apply, mul_assoc]
        _ = Z j := hcancel
    exact hdistinct i j (h⁻¹ * g) hsingle
  have hsylow_coprime_conj (Q : Sylow p H) (i : Fin r) (g : H) :
      Nat.Coprime (Nat.card Q) (Nat.card (g • Z i : Subgroup H)) := by
    rcases Q.isPGroup'.exists_card_eq with ⟨n, hQcard⟩
    rw [hQcard]
    change Nat.Coprime (p ^ n)
      (Nat.card ((Z i).map (MulAut.conj g).toMonoidHom))
    rw [Subgroup.card_map_of_injective (MulAut.conj g).injective]
    exact (hcoprime i).pow_left n
  have hmap_subtype_cyclic (A : Subgroup H) (hA : IsCyclic A) :
      IsCyclic (A.map H.subtype) := by
    exact (MulEquiv.isCyclic
      (Subgroup.equivMapOfInjective
        A H.subtype H.subtype_injective)).mp hA
  have hcomap_cyclic (A : Subgroup (PSL2MatrixGroup F))
      (hA : IsCyclic A) : IsCyclic (A.comap H.subtype) := by
    let : IsCyclic A := hA
    have hmap_cyclic : IsCyclic ((A.comap H.subtype).map H.subtype) :=
      Subgroup.isCyclic_of_le (Subgroup.map_comap_le H.subtype A)
    exact (MulEquiv.isCyclic
      (Subgroup.equivMapOfInjective
        (A.comap H.subtype) H.subtype H.subtype_injective)).mpr hmap_cyclic
  have hcomap_card_dvd (A : Subgroup (PSL2MatrixGroup F)) :
      Nat.card (A.comap H.subtype) ∣ Nat.card A :=
    Subgroup.card_comap_dvd_of_injective
      A H.subtype H.subtype_injective
  intro x hx
  have hxG : (x : PSL2MatrixGroup F) ≠ 1 := by
    intro h
    apply hx
    apply Subtype.ext
    exact h
  obtain ⟨T, hxT, hTfamily⟩ :=
    (hpartition (x : PSL2MatrixGroup F) hxG).exists
  have hambient_sylow_family (R : Sylow p (PSL2MatrixGroup F)) :
      ∃ g, (R : Subgroup (PSL2MatrixGroup F)) =
        (P0 : Subgroup (PSL2MatrixGroup F)).map
          (MulAut.conj g).toMonoidHom := by
    obtain ⟨g, hg⟩ :=
      MulAction.exists_smul_eq (PSL2MatrixGroup F) P0 R
    refine ⟨g, ?_⟩
    have hg' := congrArg
      (fun Q : Sylow p (PSL2MatrixGroup F) =>
        (Q : Subgroup (PSL2MatrixGroup F))) hg
    rw [Sylow.coe_subgroup_smul, Subgroup.pointwise_smul_def] at hg'
    exact hg'.symm
  have hambient_eq_T (R : Sylow p (PSL2MatrixGroup F))
      (hxR : (x : PSL2MatrixGroup F) ∈
        (R : Subgroup (PSL2MatrixGroup F))) :
      (R : Subgroup (PSL2MatrixGroup F)) = T := by
    exact (hpartition (x : PSL2MatrixGroup F) hxG).unique
      ⟨hxR, Or.inl (hambient_sylow_family R)⟩
      ⟨hxT, hTfamily⟩
  have hsylow_eq_of_mem (Q₁ Q₂ : Sylow p H)
      (hx₁ : x ∈ (Q₁ : Subgroup H))
      (hx₂ : x ∈ (Q₂ : Subgroup H)) : Q₁ = Q₂ := by
    obtain ⟨R₁, hR₁⟩ := Q₁.exists_comap_subtype_eq
    obtain ⟨R₂, hR₂⟩ := Q₂.exists_comap_subtype_eq
    have hxR₁ : (x : PSL2MatrixGroup F) ∈
        (R₁ : Subgroup (PSL2MatrixGroup F)) := by
      change x ∈ (R₁ : Subgroup _).comap H.subtype
      rw [hR₁]
      exact hx₁
    have hxR₂ : (x : PSL2MatrixGroup F) ∈
        (R₂ : Subgroup (PSL2MatrixGroup F)) := by
      change x ∈ (R₂ : Subgroup _).comap H.subtype
      rw [hR₂]
      exact hx₂
    apply Sylow.ext
    calc
      (Q₁ : Subgroup H) = (R₁ : Subgroup _).comap H.subtype := hR₁.symm
      _ = T.comap H.subtype := congrArg
        (fun W : Subgroup (PSL2MatrixGroup F) => W.comap H.subtype)
        (hambient_eq_T R₁ hxR₁)
      _ = (R₂ : Subgroup _).comap H.subtype := congrArg
        (fun W : Subgroup (PSL2MatrixGroup F) => W.comap H.subtype)
        (hambient_eq_T R₂ hxR₂).symm
      _ = (Q₂ : Subgroup H) := hR₂
  rcases hTfamily with ⟨g, hTg⟩ | hTtorus
  · have hTp : IsPGroup p T := by
      rw [hTg]
      exact P0.isPGroup'.map (MulAut.conj g).toMonoidHom
    let I : Subgroup H := T.comap H.subtype
    have hIp : IsPGroup p I := hTp.comap_subtype
    obtain ⟨Q, hIQ⟩ := hIp.exists_le_sylow
    have hxI : x ∈ I := by
      change (x : PSL2MatrixGroup F) ∈ T
      exact hxT
    refine ⟨Sum.inl Q, hIQ hxI, ?_⟩
    intro A hA
    rcases A with Q' | z
    · exact congrArg Sum.inl (hsylow_eq_of_mem Q' Q hA (hIQ hxI))
    · rcases z with ⟨i, W, g', hW⟩
      exfalso
      have hcop : Nat.Coprime (Nat.card Q) (Nat.card W) := by
        rw [hW]
        exact hsylow_coprime_conj Q i g'
      exact hx (hmem_eq_one_of_coprime_card
        (Q : Subgroup H) W hcop (hIQ hxI) hA)
  · have hTfamily' :
        ((∃ g, T = (P0 : Subgroup (PSL2MatrixGroup F)).map
            (MulAut.conj g).toMonoidHom) ∨
          (∃ g, T = U.map (MulAut.conj g).toMonoidHom) ∨
          (∃ g, T = S.map (MulAut.conj g).toMonoidHom)) :=
      Or.inr hTtorus
    have hTcyclic : IsCyclic T := by
      rcases hTtorus with ⟨g, hg⟩ | ⟨g, hg⟩
      · rw [hg]
        exact hmap_cyclic U hUcyclic g
      · rw [hg]
        exact hmap_cyclic S hScyclic g
    have hpF : p ∣ Nat.card F := by
      rw [hFcard]
      exact dvd_pow_self p
        (huppert_II_8_27_field_exponent_ne_zero hFcard)
    have hFTcoprime : Nat.Coprime (Nat.card F) (Nat.card T) := by
      rcases hTtorus with ⟨g, hg⟩ | ⟨g, hg⟩
      · rw [hg, Subgroup.card_map_of_injective
            (K := U) (f := (MulAut.conj g).toMonoidHom)
            (MulAut.conj g).injective, hUcard]
        exact hq_coprime_split_order (Nat.card F) Nat.card_pos
      · rw [hg, Subgroup.card_map_of_injective
            (K := S) (f := (MulAut.conj g).toMonoidHom)
            (MulAut.conj g).injective, hScard]
        exact hq_coprime_nonsplit_order (Nat.card F) Nat.card_pos
    have hTcoprime : Nat.Coprime p (Nat.card T) :=
      Nat.Coprime.of_dvd_left hpF hFTcoprime
    let W : Subgroup H := T.comap H.subtype
    have hxW : x ∈ W := by
      change (x : PSL2MatrixGroup F) ∈ T
      exact hxT
    have hWcyclic : IsCyclic W := hcomap_cyclic T hTcyclic
    have hWcard : 1 < Nat.card W := by
      apply (Subgroup.one_lt_card_iff_ne_bot W).2
      intro hW
      exact hx (Subgroup.mem_bot.mp (hW ▸ hxW))
    have hWcoprime : Nat.Coprime p (Nat.card W) :=
      Nat.Coprime.of_dvd_right (hcomap_card_dvd T) hTcoprime
    have hWmax :
        ∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W := by
      intro V hV hWV
      have hVmap_cyclic : IsCyclic (V.map H.subtype) :=
        hmap_subtype_cyclic V hV
      have hxVmap :
          (x : PSL2MatrixGroup F) ∈ V.map H.subtype :=
        Subgroup.mem_map_of_mem H.subtype (hWV hxW)
      have hVmap_le_T : V.map H.subtype ≤ T :=
        hcyclic_le_family hxG hxT hTfamily' hxVmap hVmap_cyclic
      have hVleW : V ≤ W :=
        Subgroup.map_le_iff_le_comap.mp hVmap_le_T
      exact le_antisymm hVleW hWV
    obtain ⟨i, g, hWrep⟩ :=
      hrepresentative W hWcyclic hWcard hWcoprime hWmax
    refine ⟨Sum.inr ⟨i, ⟨W, g, hWrep⟩⟩, hxW, ?_⟩
    intro A hA
    rcases A with Q | z
    · exfalso
      have hcop : Nat.Coprime (Nat.card Q) (Nat.card W) := by
        rw [hWrep]
        exact hsylow_coprime_conj Q i g
      exact hx (hmem_eq_one_of_coprime_card
        (Q : Subgroup H) W hcop hA hxW)
    · rcases z with ⟨j, W', h, hW'rep⟩
      have hW'cyclic : IsCyclic W' := by
        rw [hW'rep]
        exact hmap_cyclic_H (Z j) (hcyclic j) h
      have hxW'map :
          (x : PSL2MatrixGroup F) ∈ W'.map H.subtype :=
        Subgroup.mem_map_of_mem H.subtype hA
      have hW'map_le_T : W'.map H.subtype ≤ T :=
        hcyclic_le_family hxG hxT hTfamily' hxW'map
          (hmap_subtype_cyclic W' hW'cyclic)
      have hW'leW : W' ≤ W :=
        Subgroup.map_le_iff_le_comap.mp hW'map_le_T
      have hW'max :
          ∀ V : Subgroup H, IsCyclic V → W' ≤ V → V = W' := by
        rw [hW'rep]
        exact hconj_maximal j h
      have hWW' : W = W' := hW'max W hWcyclic hW'leW
      have hmaps :
          (Z i).map (MulAut.conj g).toMonoidHom =
            (Z j).map (MulAut.conj h).toMonoidHom := by
        rw [← hWrep, ← hW'rep, hWW']
      have hij : i = j := hindices_eq i j g h hmaps
      subst j
      subst W'
      rfl

/-- The disjoint-union count in Huppert II.8.22. -/
theorem huppert_II_8_22_counting_equation
    {F : Type u} [Field F] [Finite F] {p f m r : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hPcard : Nat.card P = p ^ m)
    (Z : Fin r → Subgroup H) (s : Fin r → ℕ)
    (hcyclic : ∀ i, IsCyclic (Z i))
    (hnontrivial : ∀ i, 1 < Nat.card (Z i))
    (hcoprime : ∀ i, Nat.Coprime p (Nat.card (Z i)))
    (hmaximal : ∀ i (W : Subgroup H),
      IsCyclic W → Z i ≤ W → W = Z i)
    (hrepresentative : ∀ W : Subgroup H,
      IsCyclic W → 1 < Nat.card W →
      Nat.Coprime p (Nat.card W) →
      (∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) →
      ∃ i g, W = (Z i).map (MulAut.conj g).toMonoidHom)
    (hdistinct : ∀ i j g,
      (Z i).map (MulAut.conj g).toMonoidHom = Z j → i = j)
    (hnormalizer : ∀ i,
      Nat.card (Subgroup.normalizer (Z i : Set H)) =
        Nat.card (Z i) * s i) :
    Nat.card H =
      1 + ((p ^ m - 1) * Nat.card H) /
          Nat.card (Subgroup.normalizer (P : Set H)) +
        ∑ i, ((Nat.card (Z i) - 1) * Nat.card H) /
          (Nat.card (Z i) * s i) := by
  classical
  have hpartition_count :
      Nat.card H =
        1 + (p ^ m - 1) *
            (Subgroup.normalizer (P : Set H)).index +
          ∑ i, (Nat.card (Z i) - 1) *
            (Subgroup.normalizer (Z i : Set H)).index := by
    apply huppert_II_8_22_partition_count_of_unique_family P hPcard Z
    intro x hx
    convert huppert_II_8_22_unique_family hFcard H Z hcyclic hnontrivial
      hcoprime hmaximal hrepresentative hdistinct x hx using 1
    funext A
    rcases A with Q | z <;> rfl
  have hPindex :
      (Subgroup.normalizer (P : Set H)).index =
        Nat.card H /
          Nat.card (Subgroup.normalizer (P : Set H)) :=
    Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt Nat.card_pos)
      (Subgroup.normalizer (P : Set H)).index_mul_card
  have hZindex :
      ∀ i, (Subgroup.normalizer (Z i : Set H)).index =
        Nat.card H /
          Nat.card (Subgroup.normalizer (Z i : Set H)) := by
    intro i
    exact Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt Nat.card_pos)
      (Subgroup.normalizer (Z i : Set H)).index_mul_card
  nth_rewrite 1 [hpartition_count]
  congr 1
  · rw [Nat.mul_div_assoc _ (Subgroup.card_subgroup_dvd_card
      (Subgroup.normalizer (P : Set H))), ← hPindex]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [← hnormalizer i,
      Nat.mul_div_assoc _ (Subgroup.card_subgroup_dvd_card
        (Subgroup.normalizer (Z i : Set H))), ← hZindex i]

/-- Huppert II.8.22: the counting equation for maximal cyclic `p`-prime subgroups. -/
theorem huppert_II_8_22_dickson_counting
    {F : Type u} [Field F] [Finite F] {p f m : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hPcard : Nat.card P = p ^ m) :
    ∃ (r : ℕ) (Z : Fin r → Subgroup H) (s : Fin r → ℕ),
      (∀ i, IsCyclic (Z i)) ∧
      (∀ i, 1 < Nat.card (Z i)) ∧
      (∀ i, Nat.Coprime p (Nat.card (Z i))) ∧
      (∀ i (W : Subgroup H), IsCyclic W → Z i ≤ W → W = Z i) ∧
      (∀ W : Subgroup H, IsCyclic W → 1 < Nat.card W →
        Nat.Coprime p (Nat.card W) →
        (∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) →
        ∃ i g, W = (Z i).map (MulAut.conj g).toMonoidHom) ∧
      (∀ i j g,
        (Z i).map (MulAut.conj g).toMonoidHom = Z j → i = j) ∧
      (∀ i, 0 < s i ∧ s i ≤ 2) ∧
      (∀ i,
        Nat.card (Subgroup.normalizer (Z i : Set H)) = Nat.card (Z i) * s i) ∧
      (∀ i, s i = 2 →
        Nonempty (Subgroup.normalizer (Z i : Set H) ≃*
          DihedralGroup (Nat.card (Z i)))) ∧
      (1 < p ^ m →
        (Nat.card (Subgroup.normalizer (P : Set H)) = p ^ m ∨
          ∃ i, Nat.card (Subgroup.normalizer (P : Set H)) =
            p ^ m * Nat.card (Z i))) ∧
      (∀ i,
        (Nat.card (Z i) ∣
            (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (Nat.card (Z i) ∣
            (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
      Nat.card H =
        1 + ((p ^ m - 1) * Nat.card H) /
            Nat.card (Subgroup.normalizer (P : Set H)) +
          ∑ i, ((Nat.card (Z i) - 1) * Nat.card H) /
            (Nat.card (Z i) * s i) := by
  rcases huppert_II_8_22_maximal_cyclic_representatives (H := H) p with
    ⟨r, Z, hcyclic, hnontrivial, hcoprime, hmaximal,
      hrepresentative, hdistinct⟩
  rcases huppert_II_8_22_torus_normalizer_data
      hFcard H Z hcyclic hnontrivial hcoprime hmaximal with
    ⟨s, hs, hnormalizer, hdihedral, hdivides⟩
  refine ⟨r, Z, s, hcyclic, hnontrivial, hcoprime, hmaximal,
    hrepresentative, hdistinct, hs, hnormalizer, hdihedral, ?_, hdivides, ?_⟩
  · exact huppert_II_8_22_sylow_normalizer_shape
      hFcard H P hPcard Z hcyclic hcoprime hmaximal hrepresentative
  · exact huppert_II_8_22_counting_equation
      hFcard H P hPcard Z s hcyclic hnontrivial hcoprime hmaximal
        hrepresentative hdistinct hnormalizer
end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonSmallAlternating.lean (290 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Small alternating and symmetric recognition lemmas

These low-order action arguments form an independent Dickson-classification
compilation boundary.
-/

namespace CFSG.Glauberman
namespace Dickson

universe u

/-- Huppert II.8.17(b): a group of order twelve with four Sylow `3`-subgroups is `A₄`. -/
theorem huppert_II_8_17_b_order_twelve_four_sylow_three
    {G : Type u} [Group G] [Finite G]
    (hGcard : Nat.card G = 12) (hSylow : Nat.card (Sylow 3 G) = 4) :
    Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  classical
  let Ω := Sylow 3 G
  let := Fintype.ofFinite Ω
  have hΩcard : Fintype.card Ω = 4 := by
    simpa [Ω, Nat.card_eq_fintype_card] using hSylow
  have hfac12 : (Nat.factorization 12) 3 = 1 := by
    rw [show 12 = 3 * 4 by norm_num,
      Nat.factorization_mul_apply_of_coprime (by norm_num : Nat.Coprime 3 4),
      Nat.prime_three.factorization_self,
      Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 4)]
  have hnormalizer_eq :
      ∀ P : Ω, Subgroup.normalizer (P : Set G) =
        (P : Subgroup G) := by
    intro P
    have hPcard : Nat.card P = 3 := by
      rw [P.card_eq_multiplicity, hGcard]
      rw [hfac12]
      norm_num
    have hindex :
        (Subgroup.normalizer (P : Set G)).index = 4 := by
      rw [← P.card_eq_index_normalizer, hSylow]
    have hNcard :
        Nat.card (Subgroup.normalizer (P : Set G)) = 3 := by
      have hmul :=
        (Subgroup.normalizer (P : Set G)).card_mul_index
      rw [hindex, hGcard] at hmul
      omega
    exact
      (Subgroup.eq_of_le_of_card_ge
        (show (P : Subgroup G) ≤ Subgroup.normalizer (P : Set G) from
          Subgroup.le_normalizer) (by omega)).symm
  let act := MulAction.toPermHom G Ω
  have hker_le : ∀ P : Ω, act.ker ≤ (P : Subgroup G) := by
    intro P x hx
    have hxperm : act x = 1 := hx
    have hxfix : x • P = P := by
      have h := DFunLike.congr_fun hxperm P
      simpa [act] using h
    have hxstab : x ∈ MulAction.stabilizer G P := hxfix
    rw [Sylow.stabilizer_eq_normalizer, hnormalizer_eq P] at hxstab
    exact hxstab
  have hact_inj : Function.Injective act := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply le_antisymm ?_ bot_le
    intro x hx
    rw [Subgroup.mem_bot]
    let P : Ω := default
    obtain ⟨Q, hQP⟩ :=
      Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Ω) P
    have hxP : x ∈ (P : Subgroup G) := hker_le P hx
    have hxQ : x ∈ (Q : Subgroup G) := hker_le Q hx
    by_contra hxone
    let I : Subgroup G := (P : Subgroup G) ⊓ (Q : Subgroup G)
    have hxI : x ∈ I := ⟨hxP, hxQ⟩
    have hIcard_ne_one : Nat.card I ≠ 1 := by
      intro hIcard
      have hIbot : I = ⊥ := Subgroup.card_eq_one.mp hIcard
      rw [hIbot, Subgroup.mem_bot] at hxI
      exact hxone hxI
    have hPcard : Nat.card P = 3 := by
      rw [P.card_eq_multiplicity, hGcard]
      rw [hfac12]
      norm_num
    have hQcard : Nat.card Q = 3 := by
      rw [Q.card_eq_multiplicity, hGcard]
      rw [hfac12]
      norm_num
    have hIdivP : Nat.card I ∣ Nat.card P := by
      rw [← Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe
          (show I ≤ (P : Subgroup G) from inf_le_left)).toEquiv]
      exact Subgroup.card_subgroup_dvd_card (I.subgroupOf (P : Subgroup G))
    have hIcard : Nat.card I = 3 := by
      have hdiv3 : Nat.card I ∣ 3 := by simpa [hPcard] using hIdivP
      rcases (Nat.dvd_prime Nat.prime_three).mp hdiv3 with h | h
      · exact (hIcard_ne_one h).elim
      · exact h
    have hIP : I = (P : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_left (by omega)
    have hIQ : I = (Q : Subgroup G) :=
      Subgroup.eq_of_le_of_card_ge inf_le_right (by omega)
    apply hQP
    exact Sylow.ext (hIQ.symm.trans hIP)
  let eΩ : Ω ≃ Fin 4 := Fintype.equivFinOfCardEq hΩcard
  let actFin : G →* Equiv.Perm (Fin 4) :=
    (Equiv.permCongrHom eΩ).toMonoidHom.comp act
  have hactFin_inj : Function.Injective actFin := by
    intro x y hxy
    apply hact_inj
    apply (Equiv.permCongrHom eΩ).injective
    simpa [actFin] using hxy
  let K : Subgroup (Equiv.Perm (Fin 4)) := actFin.range
  have hrange_inj : Function.Injective actFin.rangeRestrict := by
    intro x y hxy
    exact hactFin_inj (congrArg Subtype.val hxy)
  let eRange : G ≃* K :=
    MulEquiv.ofBijective actFin.rangeRestrict
      ⟨hrange_inj, MonoidHom.rangeRestrict_surjective actFin⟩
  have hKcard : Nat.card K = 12 := by
    rw [← Nat.card_congr eRange.toEquiv, hGcard]
  have hpermcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm]
    rfl
  have hKindex : K.index = 2 := by
    have hmul := K.index_mul_card
    rw [hKcard, hpermcard] at hmul
    omega
  have hKalt : K = alternatingGroup (Fin 4) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hKindex
  exact ⟨eRange.trans (MulEquiv.subgroupCongr hKalt)⟩

/-- Huppert II.8.17(c): a group of order twenty-four with four Sylow
`3`-subgroups and trivial center is `S₄`. -/
theorem huppert_II_8_17_c_order_twenty_four_four_sylow_three
    {G : Type u} [Group G] [Finite G]
    (hGcard : Nat.card G = 24) (hSylow : Nat.card (Sylow 3 G) = 4)
    (hcenter : Subgroup.center G = ⊥) :
    Nonempty (G ≃* Equiv.Perm (Fin 4)) := by
  classical
  let Ω := Sylow 3 G
  let := Fintype.ofFinite Ω
  have hΩcard : Fintype.card Ω = 4 := by
    simpa [Ω, Nat.card_eq_fintype_card] using hSylow
  let act := MulAction.toPermHom G Ω
  have hnormalizer_card (P : Ω) :
      Nat.card (Subgroup.normalizer (P : Set G)) = 6 := by
    have hindex :
        (Subgroup.normalizer (P : Set G)).index = 4 := by
      rw [← P.card_eq_index_normalizer, hSylow]
    have hmul :=
      (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [hindex, hGcard] at hmul
    omega
  have hker_le_normalizer (P : Ω) :
      act.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro x hx
    have hxperm : act x = 1 := hx
    have hxfix : x • P = P := by
      have h := DFunLike.congr_fun hxperm P
      simpa [act] using h
    exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
  have hthree_not_dvd_ker : ¬ 3 ∣ Nat.card act.ker := by
    intro hthree
    obtain ⟨x, hxorder⟩ := exists_prime_orderOf_dvd_card' 3 hthree
    have hxGorder : orderOf (x : G) = 3 :=
      (Subgroup.orderOf_coe x).trans hxorder
    have hXp : IsPGroup 3 (Subgroup.zpowers (x : G)) :=
      IsPGroup.of_card (n := 1) (by
        rw [Nat.card_zpowers, hxGorder, pow_one])
    obtain ⟨P, hXP⟩ := hXp.exists_le_sylow
    obtain ⟨Q, hQP⟩ :=
      Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card Ω) P
    have hfac24 : (Nat.factorization 24) 3 = 1 := by
      have hle : 1 ≤ (Nat.factorization 24) 3 :=
        ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization
          (by norm_num)).mp (by norm_num)
      have hnle : ¬ 2 ≤ (Nat.factorization 24) 3 := by
        intro h
        have hdvd :=
          ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization
            (by norm_num)).mpr h
        norm_num at hdvd
      omega
    have hPcard : Nat.card P = 3 := by
      rw [P.card_eq_multiplicity, hGcard, hfac24]
      norm_num
    have hPker : (P : Subgroup G) ≤ act.ker := by
      have hXcard : Nat.card (Subgroup.zpowers (x : G)) = 3 := by
        rw [Nat.card_zpowers, hxGorder]
      have hXP_eq :
          Subgroup.zpowers (x : G) = (P : Subgroup G) :=
        Subgroup.eq_of_le_of_card_ge hXP (by rw [hXcard, hPcard])
      rw [← hXP_eq]
      intro y hy
      rcases hy with ⟨n, rfl⟩
      exact act.ker.zpow_mem x.2 n
    have hPnormalizesQ :
        (P : Subgroup G) ≤ Subgroup.normalizer (Q : Set G) :=
      fun y hy => hker_le_normalizer Q (hPker hy)
    have hsupP :
        IsPGroup 3 ((P : Subgroup G) ⊔ (Q : Subgroup G) : Subgroup G) :=
      P.isPGroup'.to_sup_of_normal_right' Q.isPGroup' hPnormalizesQ
    have hsup_eq :
        (P : Subgroup G) ⊔ (Q : Subgroup G) = (Q : Subgroup G) :=
      Q.is_maximal' hsupP le_sup_right
    have hPleQ : (P : Subgroup G) ≤ Q := by
      rw [← hsup_eq]
      exact le_sup_left
    have hP_eq_Q : (P : Subgroup G) = Q :=
      Subgroup.eq_of_le_of_card_ge hPleQ (by
        rw [Nat.card_congr (Sylow.equiv P Q).toEquiv])
    exact hQP (Sylow.ext hP_eq_Q.symm)
  have hker_card_dvd_six : Nat.card act.ker ∣ 6 := by
    let P : Ω := default
    simpa [hnormalizer_card P] using
      Subgroup.card_dvd_of_le (hker_le_normalizer P)
  have hker_card_cases : Nat.card act.ker = 1 ∨ Nat.card act.ker = 2 := by
    have hpos : 0 < Nat.card act.ker := Nat.card_pos
    have hle : Nat.card act.ker ≤ 6 :=
      Nat.le_of_dvd (by norm_num) hker_card_dvd_six
    interval_cases Nat.card act.ker <;> norm_num at *
  have hker_bot : act.ker = ⊥ := by
    rcases hker_card_cases with hone | htwo
    · exact Subgroup.card_eq_one.mp hone
    · exfalso
      obtain ⟨z, hz_ne, hz_unique⟩ :=
        (Nat.card_eq_two_iff' (1 : act.ker)).mp htwo
      have hz_center : (z : G) ∈ Subgroup.center G := by
        rw [Subgroup.mem_center_iff]
        intro g
        let zg : act.ker :=
          ⟨g * (z : G) * g⁻¹,
            (inferInstance : act.ker.Normal).conj_mem (z : G) z.2 g⟩
        have hzg_ne : zg ≠ 1 := by
          intro hzg
          have hval := congrArg Subtype.val hzg
          change g * (z : G) * g⁻¹ = 1 at hval
          apply hz_ne
          apply Subtype.ext
          calc
            (z : G) = g⁻¹ * (g * (z : G) * g⁻¹) * g := by group
            _ = 1 := by rw [hval]; simp
        have hzg_eq : zg = z := hz_unique zg hzg_ne
        have hval := congrArg Subtype.val hzg_eq
        change g * (z : G) * g⁻¹ = (z : G) at hval
        calc
          g * (z : G) = (g * (z : G) * g⁻¹) * g := by group
          _ = (z : G) * g := by rw [hval]
      have hz_bot : (z : G) ∈ (⊥ : Subgroup G) := by
        rw [← hcenter]
        exact hz_center
      apply hz_ne
      apply Subtype.ext
      simpa using hz_bot
  have hact_inj : Function.Injective act := by
    rw [← MonoidHom.ker_eq_bot_iff]
    exact hker_bot
  let eΩ : Ω ≃ Fin 4 := Fintype.equivFinOfCardEq hΩcard
  let actFin : G →* Equiv.Perm (Fin 4) :=
    (Equiv.permCongrHom eΩ).toMonoidHom.comp act
  have hactFin_inj : Function.Injective actFin := by
    intro x y hxy
    apply hact_inj
    apply (Equiv.permCongrHom eΩ).injective
    simpa [actFin] using hxy
  let K : Subgroup (Equiv.Perm (Fin 4)) := actFin.range
  let eRange : G ≃* K :=
    MulEquiv.ofBijective actFin.rangeRestrict
      ⟨fun x y hxy => hactFin_inj (congrArg Subtype.val hxy),
        MonoidHom.rangeRestrict_surjective actFin⟩
  have hKcard : Nat.card K = 24 := by
    rw [← Nat.card_congr eRange.toEquiv, hGcard]
  have hpermcard : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  have hKtop : K = ⊤ :=
    Subgroup.eq_top_of_card_eq (H := K) (hKcard.trans hpermcard.symm)
  exact ⟨eRange.trans (MulEquiv.subgroupCongr hKtop) |>.trans
    (Subgroup.topEquiv :
      (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≃* Equiv.Perm (Fin 4))⟩

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonCase823.lean (422 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Dickson case II.8.23
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open scoped Pointwise

universe u

/-- Huppert II.8.23: the Dickson case with a nontrivial self-normalizing Sylow p-subgroup. -/
theorem huppert_II_8_23_dickson_case_p_part_normalizer_self
    {F : Type u} [Field F] [Finite F] {p f m : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hPcard : Nat.card P = p ^ m) (hpm : 1 < p ^ m)
    (hnormalizer : Subgroup.normalizer (P : Set H) = (P : Subgroup H)) :
    (Nat.card H = p ^ m ∧ IsElementaryAbelian p H) ∨
    (p ^ m = 2 ∧ ∃ z : ℕ, ¬ 2 ∣ z ∧
      ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
        (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
      Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
    (p ^ m = 3 ∧ Nonempty (H ≃* alternatingGroup (Fin 4))) := by
  classical
  rcases huppert_II_8_22_dickson_counting hFcard H P hPcard with
    ⟨r, Z, s, hcyclic, hnontrivial, hcoprime, hmaximal,
      hrepresentative, hdistinct, hs, hnormalizerZ, hdihedral,
      _hnormalizerP, hdivides, _hcounting⟩
  let NP := Subgroup.normalizer (P : Set H)
  let NZ : Fin r → Subgroup H := fun i => Subgroup.normalizer (Z i : Set H)
  have h823_partition_count :
      Nat.card H =
        1 + (p ^ m - 1) * NP.index +
          ∑ i, (Nat.card (Z i) - 1) * (NZ i).index := by
    dsimp only [NP, NZ]
    apply huppert_II_8_22_partition_count_of_unique_family P hPcard Z
    intro x hx
    convert huppert_II_8_22_unique_family hFcard H Z hcyclic hnontrivial
      hcoprime hmaximal hrepresentative hdistinct x hx using 1
    funext A
    rcases A with Q | z <;> rfl
  have h823_p_index_factor : p ^ m * NP.index = Nat.card H := by
    have hNPcard : Nat.card NP = p ^ m := by
      dsimp only [NP]
      rw [hnormalizer, hPcard]
    calc
      p ^ m * NP.index = Nat.card NP * NP.index := by rw [hNPcard]
      _ = Nat.card H := NP.card_mul_index
  have h823_z_index_factor :
      ∀ i, (Nat.card (Z i) * s i) * (NZ i).index = Nat.card H := by
    intro i
    have hNZcard : Nat.card (NZ i) = Nat.card (Z i) * s i := by
      dsimp only [NZ]
      exact hnormalizerZ i
    calc
      (Nat.card (Z i) * s i) * (NZ i).index =
          Nat.card (NZ i) * (NZ i).index := by rw [hNZcard]
      _ = Nat.card H := (NZ i).card_mul_index
  have h823_index_count :
      NP.index =
        1 + ∑ i, (Nat.card (Z i) - 1) * (NZ i).index := by
    let T := ∑ i, (Nat.card (Z i) - 1) * (NZ i).index
    have hsplit :
        (p ^ m - 1) * NP.index + NP.index = p ^ m * NP.index := by
      calc
        (p ^ m - 1) * NP.index + NP.index =
            (p ^ m - 1 + 1) * NP.index := by ring
        _ = p ^ m * NP.index := by rw [Nat.sub_add_cancel hpm.le]
    have hcancel :
        (p ^ m - 1) * NP.index + NP.index =
          (p ^ m - 1) * NP.index + (1 + T) := by
      calc
        (p ^ m - 1) * NP.index + NP.index =
            p ^ m * NP.index := hsplit
        _ = Nat.card H := h823_p_index_factor
        _ = 1 + (p ^ m - 1) * NP.index + T := by
          simpa only [T] using h823_partition_count
        _ = (p ^ m - 1) * NP.index + (1 + T) := by omega
    change NP.index = 1 + T
    exact Nat.add_left_cancel hcancel
  have h823_range_bound : r * p ^ m < 4 := by
    let T := ∑ i, (Nat.card (Z i) - 1) * (NZ i).index
    have hterm (i : Fin r) :
        Nat.card H ≤ 4 * ((Nat.card (Z i) - 1) * (NZ i).index) := by
      have hzbound :
          Nat.card (Z i) * s i ≤ 4 * (Nat.card (Z i) - 1) := by
        calc
          Nat.card (Z i) * s i ≤ Nat.card (Z i) * 2 :=
            Nat.mul_le_mul_left (Nat.card (Z i)) (hs i).2
          _ ≤ (2 * (Nat.card (Z i) - 1)) * 2 :=
            Nat.mul_le_mul_right 2 (by
              have hzi := hnontrivial i
              omega)
          _ = 4 * (Nat.card (Z i) - 1) := by ring
      calc
        Nat.card H = (Nat.card (Z i) * s i) * (NZ i).index :=
          (h823_z_index_factor i).symm
        _ ≤ (4 * (Nat.card (Z i) - 1)) * (NZ i).index :=
          Nat.mul_le_mul_right (NZ i).index hzbound
        _ = 4 * ((Nat.card (Z i) - 1) * (NZ i).index) := by ring
    have hrs : r * Nat.card H ≤ 4 * T := by
      calc
        r * Nat.card H = Finset.univ.sum fun _ : Fin r => Nat.card H := by simp
        _ ≤ Finset.univ.sum fun i : Fin r =>
            4 * ((Nat.card (Z i) - 1) * (NZ i).index) :=
          Finset.sum_le_sum fun i _hi => hterm i
        _ = 4 * T := by simp [T, Finset.mul_sum]
    have hcountT : NP.index = 1 + T := by
      simpa only [T] using h823_index_count
    have hT_lt_index : T < NP.index := by omega
    have hscaled_lt : p ^ m * T < Nat.card H := by
      calc
        p ^ m * T < p ^ m * NP.index :=
          (Nat.mul_lt_mul_left (by omega : 0 < p ^ m)).2 hT_lt_index
        _ = Nat.card H := h823_p_index_factor
    have hcancel : (r * p ^ m) * Nat.card H < 4 * Nat.card H := by
      calc
        (r * p ^ m) * Nat.card H = p ^ m * (r * Nat.card H) := by ring
        _ ≤ p ^ m * (4 * T) := Nat.mul_le_mul_left (p ^ m) hrs
        _ = 4 * (p ^ m * T) := by ring
        _ < 4 * Nat.card H :=
          (Nat.mul_lt_mul_left (by norm_num : 0 < 4)).2 hscaled_lt
    exact (Nat.mul_lt_mul_right (Nat.card_pos (α := H))).mp hcancel
  have h823_small_cases :
      r = 0 ∨ (r = 1 ∧ (p ^ m = 2 ∨ p ^ m = 3)) := by
    have hr_le : r ≤ r * p ^ m := by
      simpa using Nat.mul_le_mul_left r hpm.le
    have hr_lt : r < 4 := lt_of_le_of_lt hr_le h823_range_bound
    interval_cases r <;> omega
  have h823_case_zero (hr : r = 0) :
      Nat.card H = p ^ m ∧ IsElementaryAbelian p H := by
    subst r
    have hNPindex : NP.index = 1 := by
      simpa using h823_index_count
    have hPindex : (P : Subgroup H).index = 1 := by
      dsimp only [NP] at hNPindex
      rwa [hnormalizer] at hNPindex
    have hPtop : (P : Subgroup H) = ⊤ := Subgroup.index_eq_one.mp hPindex
    have hHcard : Nat.card H = p ^ m := by
      have h := hPcard
      rw [hPtop] at h
      simpa using h
    let : Fintype F := Fintype.ofFinite F
    let : CharP F p :=
      charP_of_card_eq_prime_pow (by simpa using hFcard)
    obtain ⟨Q, hQcomap⟩ := P.exists_comap_subtype_eq
    have hHleQ : H ≤ (Q : Subgroup (PSL2MatrixGroup F)) := by
      intro x hx
      change (⟨x, hx⟩ : H) ∈ (Q : Subgroup _).comap H.subtype
      rw [hQcomap, hPtop]
      simp
    have hFieldElementary : IsElementaryAbelian p (Multiplicative F) := by
      refine
        { toIsMulCommutative :=
            { is_comm := ⟨fun x y => mul_comm x y⟩ }
          exponent_dvd_p := ?_ }
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro x
      change Multiplicative.ofAdd x.toAdd ^ p = 1
      rw [← ofAdd_nsmul]
      simp
    obtain ⟨eQ⟩ := huppert_II_8_2_a_sylow_equiv_additive hFcard Q
    have hQElementary : IsElementaryAbelian p Q := by
      refine
        { toIsMulCommutative :=
            { is_comm := ⟨fun x y => ?_⟩ }
          exponent_dvd_p := ?_ }
      · apply eQ.symm.injective
        simpa using
          hFieldElementary.toIsMulCommutative.is_comm.comm
            (eQ.symm x) (eQ.symm y)
      · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
        intro x
        apply eQ.symm.injective
        have hx : (eQ.symm x) ^ p = 1 :=
          Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
            hFieldElementary.exponent_dvd_p (eQ.symm x)
        simpa using hx
    have hHElementary : IsElementaryAbelian p H := by
      let : IsElementaryAbelian p Q := hQElementary
      refine
        { toIsMulCommutative :=
            { is_comm := ⟨fun x y =>
                Subtype.ext <|
                  setLike_mul_comm (hHleQ x.2) (hHleQ y.2)⟩ }
          exponent_dvd_p := ?_ }
      rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro x
      apply Subtype.ext
      let xQ : Q := ⟨(x : PSL2MatrixGroup F), hHleQ x.2⟩
      have hxpow : xQ ^ p = 1 :=
        Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
          (IsElementaryAbelian.exponent_dvd_p p Q) xQ
      simpa [xQ] using congrArg Subtype.val hxpow
    exact ⟨hHcard, hHElementary⟩
  have h823_case_two (hr : r = 1) (hpm2 : p ^ m = 2) :
      ∃ z : ℕ, ¬ 2 ∣ z ∧
        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
        Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z) := by
    subst r
    have hcount0 :
        NP.index =
          1 + (Nat.card (Z 0) - 1) * (NZ 0).index := by
      simpa using h823_index_count
    have hPfactor2 : 2 * NP.index = Nat.card H := by
      calc
        2 * NP.index = p ^ m * NP.index :=
          congrArg (fun a => a * NP.index) hpm2.symm
        _ = Nat.card H := h823_p_index_factor
    have hZfactor0 :
        (Nat.card (Z 0) * s 0) * (NZ 0).index = Nat.card H :=
      h823_z_index_factor 0
    have hs0_two : s 0 = 2 := by
      have hs0 := hs 0
      rcases (show s 0 = 1 ∨ s 0 = 2 by omega) with hs0_one | hs0_two
      · have hzbound :
            Nat.card (Z 0) ≤ 2 * (Nat.card (Z 0) - 1) := by
          have hz := hnontrivial 0
          omega
        have hlt :
            Nat.card (Z 0) * (NZ 0).index < 2 * NP.index := by
          calc
            Nat.card (Z 0) * (NZ 0).index ≤
                (2 * (Nat.card (Z 0) - 1)) * (NZ 0).index :=
              Nat.mul_le_mul_right (NZ 0).index hzbound
            _ = 2 * ((Nat.card (Z 0) - 1) * (NZ 0).index) := by ring
            _ < 2 * (1 + (Nat.card (Z 0) - 1) * (NZ 0).index) := by
              omega
            _ = 2 * NP.index := by rw [← hcount0]
        have hbad : Nat.card H < Nat.card H := by
          calc
            Nat.card H = Nat.card (Z 0) * (NZ 0).index := by
              simpa [hs0_one] using hZfactor0.symm
            _ < 2 * NP.index := hlt
            _ = Nat.card H := hPfactor2
        exact (Nat.lt_irrefl _ hbad).elim
      · exact hs0_two
    have hk0_one : (NZ 0).index = 1 := by
      have hZfactor2 :
          2 * (Nat.card (Z 0) * (NZ 0).index) = Nat.card H := by
        calc
          2 * (Nat.card (Z 0) * (NZ 0).index) =
              (Nat.card (Z 0) * 2) * (NZ 0).index := by ring
          _ = (Nat.card (Z 0) * s 0) * (NZ 0).index := by
            rw [hs0_two]
          _ = Nat.card H := hZfactor0
      have hindex_eq : NP.index = Nat.card (Z 0) * (NZ 0).index := by
        apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
        exact hPfactor2.trans hZfactor2.symm
      have hzsplit :
          Nat.card (Z 0) * (NZ 0).index =
            (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index := by
        calc
          Nat.card (Z 0) * (NZ 0).index =
              (Nat.card (Z 0) - 1 + 1) * (NZ 0).index := by
            rw [Nat.sub_add_cancel (hnontrivial 0).le]
          _ = (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index := by
            ring
      have hcancel :
          (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index =
            (Nat.card (Z 0) - 1) * (NZ 0).index + 1 := by
        calc
          (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index =
              Nat.card (Z 0) * (NZ 0).index := hzsplit.symm
          _ = NP.index := hindex_eq.symm
          _ = 1 + (Nat.card (Z 0) - 1) * (NZ 0).index := hcount0
          _ = (Nat.card (Z 0) - 1) * (NZ 0).index + 1 := by omega
      exact Nat.add_left_cancel hcancel
    have hHcard2 : Nat.card H = 2 * Nat.card (Z 0) := by
      calc
        Nat.card H = (Nat.card (Z 0) * s 0) * (NZ 0).index :=
          hZfactor0.symm
        _ = 2 * Nat.card (Z 0) := by rw [hs0_two, hk0_one]; ring
    have hp_eq_two : p = 2 := by
      have hm_ne_zero : m ≠ 0 := by
        intro hm
        subst m
        norm_num at hpm2
      have hp_dvd : p ∣ 2 := by
        have hp_pow : p ∣ p ^ m := dvd_pow_self p hm_ne_zero
        exact hpm2 ▸ hp_pow
      exact
        (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).mp hp_dvd
    have hzodd : ¬ 2 ∣ Nat.card (Z 0) := by
      apply Nat.prime_two.coprime_iff_not_dvd.mp
      simpa [hp_eq_two] using hcoprime 0
    have hNZtop : NZ 0 = ⊤ := by
      exact Subgroup.index_eq_one.mp hk0_one
    have hHequiv : Nonempty (H ≃* DihedralGroup (Nat.card (Z 0))) := by
      obtain ⟨eD⟩ := hdihedral 0 hs0_two
      let eH : NZ 0 ≃* H :=
        (MulEquiv.subgroupCongr hNZtop).trans
          (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)
      exact ⟨eH.symm.trans eD⟩
    exact ⟨Nat.card (Z 0), hzodd, hdivides 0, hHcard2, hHequiv⟩
  have h823_case_three (hr : r = 1) (hpm3 : p ^ m = 3) :
      Nonempty (H ≃* alternatingGroup (Fin 4)) := by
    subst r
    have hcount0 :
        NP.index =
          1 + (Nat.card (Z 0) - 1) * (NZ 0).index := by
      simpa using h823_index_count
    have hPfactor3 : 3 * NP.index = Nat.card H := by
      calc
        3 * NP.index = p ^ m * NP.index :=
          congrArg (fun a => a * NP.index) hpm3.symm
        _ = Nat.card H := h823_p_index_factor
    have hZfactor0 :
        (Nat.card (Z 0) * s 0) * (NZ 0).index = Nat.card H :=
      h823_z_index_factor 0
    have hs0_two : s 0 = 2 := by
      have hs0 := hs 0
      rcases (show s 0 = 1 ∨ s 0 = 2 by omega) with hs0_one | hs0_two
      · have hzbound :
            Nat.card (Z 0) ≤ 3 * (Nat.card (Z 0) - 1) := by
          have hz := hnontrivial 0
          omega
        have hlt :
            Nat.card (Z 0) * (NZ 0).index < 3 * NP.index := by
          calc
            Nat.card (Z 0) * (NZ 0).index ≤
                (3 * (Nat.card (Z 0) - 1)) * (NZ 0).index :=
              Nat.mul_le_mul_right (NZ 0).index hzbound
            _ = 3 * ((Nat.card (Z 0) - 1) * (NZ 0).index) := by ring
            _ < 3 * (1 + (Nat.card (Z 0) - 1) * (NZ 0).index) := by
              omega
            _ = 3 * NP.index := by rw [← hcount0]
        have hbad : Nat.card H < Nat.card H := by
          calc
            Nat.card H = Nat.card (Z 0) * (NZ 0).index := by
              simpa [hs0_one] using hZfactor0.symm
            _ < 3 * NP.index := hlt
            _ = Nat.card H := hPfactor3
        exact (Nat.lt_irrefl _ hbad).elim
      · exact hs0_two
    have hz0_two : Nat.card (Z 0) = 2 := by
      have hZfactor2 :
          2 * (Nat.card (Z 0) * (NZ 0).index) = Nat.card H := by
        calc
          2 * (Nat.card (Z 0) * (NZ 0).index) =
              (Nat.card (Z 0) * 2) * (NZ 0).index := by ring
          _ = (Nat.card (Z 0) * s 0) * (NZ 0).index := by
            rw [hs0_two]
          _ = Nat.card H := hZfactor0
      have hfactor_eq :
          3 * NP.index = 2 * (Nat.card (Z 0) * (NZ 0).index) :=
        hPfactor3.trans hZfactor2.symm
      by_contra hz_ne_two
      have hz_ge_three : 3 ≤ Nat.card (Z 0) := by
        have hz := hnontrivial 0
        omega
      have hzbound :
          2 * Nat.card (Z 0) ≤ 3 * (Nat.card (Z 0) - 1) := by
        omega
      have hlt :
          2 * (Nat.card (Z 0) * (NZ 0).index) < 3 * NP.index := by
        calc
          2 * (Nat.card (Z 0) * (NZ 0).index) =
              (2 * Nat.card (Z 0)) * (NZ 0).index := by ring
          _ ≤ (3 * (Nat.card (Z 0) - 1)) * (NZ 0).index :=
            Nat.mul_le_mul_right (NZ 0).index hzbound
          _ = 3 * ((Nat.card (Z 0) - 1) * (NZ 0).index) := by ring
          _ < 3 * (1 + (Nat.card (Z 0) - 1) * (NZ 0).index) := by
            omega
          _ = 3 * NP.index := by rw [← hcount0]
      exact (Nat.lt_irrefl _ (hlt.trans_eq hfactor_eq)).elim
    have hk0_three : (NZ 0).index = 3 := by
      have hcount' : NP.index = 1 + (NZ 0).index := by
        simpa [hz0_two] using hcount0
      have hZfactor4 : 4 * (NZ 0).index = Nat.card H := by
        calc
          4 * (NZ 0).index =
              (Nat.card (Z 0) * s 0) * (NZ 0).index := by
            rw [hz0_two, hs0_two]
          _ = Nat.card H := hZfactor0
      have hfactor' : 3 * NP.index = 4 * (NZ 0).index :=
        hPfactor3.trans hZfactor4.symm
      omega
    have hHcard12 : Nat.card H = 12 := by
      calc
        Nat.card H = (Nat.card (Z 0) * s 0) * (NZ 0).index :=
          hZfactor0.symm
        _ = 12 := by rw [hz0_two, hs0_two, hk0_three]
    have hp_eq_three : p = 3 := by
      have hm_ne_zero : m ≠ 0 := by
        intro hm
        subst m
        norm_num at hpm3
      have hp_dvd : p ∣ 3 := by
        have hp_pow : p ∣ p ^ m := dvd_pow_self p hm_ne_zero
        exact hpm3 ▸ hp_pow
      exact
        (Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_three).mp hp_dvd
    subst p
    have hSylow4 : Nat.card (Sylow 3 H) = 4 := by
      have hPindex4 : NP.index = 4 := by
        simpa [hz0_two, hk0_three] using hcount0
      calc
        Nat.card (Sylow 3 H) =
            (Subgroup.normalizer (P : Set H)).index :=
          P.card_eq_index_normalizer
        _ = NP.index := by rfl
        _ = 4 := hPindex4
    exact huppert_II_8_17_b_order_twelve_four_sylow_three hHcard12 hSylow4
  rcases h823_small_cases with hr | ⟨hr, hpm2 | hpm3⟩
  · exact Or.inl (h823_case_zero hr)
  · exact Or.inr (Or.inl ⟨hpm2, h823_case_two hr hpm2⟩)
  · exact Or.inr (Or.inr ⟨hpm3, h823_case_three hr hpm3⟩)

end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/Glauberman/DicksonClassification.lean (7134 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Huppert II.8.27

Dickson's subgroup classification for subgroups of PSL(2,p^f).
-/

namespace CFSG.Glauberman
namespace Dickson

open BenderSuzuki.MatrixGroups
open BenderSuzuki.External
open scoped Pointwise
open scoped LinearAlgebra.Projectivization

universe u v

set_option maxHeartbeats 1600000 in
/-- Huppert II.8.24: the Dickson case in which p does not divide the subgroup order. -/
theorem huppert_II_8_24_dickson_case_no_p_part
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (hp_not_dvd_card_H : ¬ p ∣ Nat.card H) :
    (∃ z : ℕ,
      ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
        (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
      Nat.card H = z ∧ IsCyclic H) ∨
    (∃ z : ℕ,
      ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
        (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
      Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
    ((p ≠ 2 ∨ Even f) ∧ Nonempty (H ≃* alternatingGroup (Fin 4))) ∨
    ((16 ∣ p ^ (2 * f) - 1) ∧ Nonempty (H ≃* Equiv.Perm (Fin 4))) ∨
    ((p = 5 ∨ 5 ∣ p ^ (2 * f) - 1) ∧
      Nonempty (H ≃* alternatingGroup (Fin 5))) := by
  classical
  let P : Sylow p H := default
  have hPcard : Nat.card P = p ^ 0 := by
    rw [P.card_eq_multiplicity,
      Nat.factorization_eq_zero_of_not_dvd hp_not_dvd_card_H, pow_zero]
  rcases huppert_II_8_22_dickson_counting
      (m := 0) hFcard H P hPcard with
    ⟨r, Z, s, hcyclic, hnontrivial, hcoprime, hmaximal,
      hrepresentative, hdistinct, hs, hnormalizerZ, hdihedral,
      _hnormalizerP, hdivides, _hcounting⟩
  let NZ : Fin r → Subgroup H := fun i => Subgroup.normalizer (Z i : Set H)
  have h824_partition_count :
      Nat.card H =
        1 + ∑ i, (Nat.card (Z i) - 1) * (NZ i).index := by
    have hraw :
        Nat.card H =
          1 + (p ^ 0 - 1) *
              (Subgroup.normalizer (P : Set H)).index +
            ∑ i, (Nat.card (Z i) - 1) *
              (Subgroup.normalizer (Z i : Set H)).index := by
      apply huppert_II_8_22_partition_count_of_unique_family P hPcard Z
      intro x hx
      convert huppert_II_8_22_unique_family hFcard H Z hcyclic hnontrivial
        hcoprime hmaximal hrepresentative hdistinct x hx using 1
      funext A
      rcases A with Q | z <;> rfl
    simpa only [pow_zero, Nat.reduceSubDiff, zero_mul, add_zero, NZ] using hraw
  have h824_z_index_factor :
      ∀ i, (Nat.card (Z i) * s i) * (NZ i).index = Nat.card H := by
    intro i
    have hNZcard : Nat.card (NZ i) = Nat.card (Z i) * s i := by
      dsimp only [NZ]
      exact hnormalizerZ i
    calc
      (Nat.card (Z i) * s i) * (NZ i).index =
          Nat.card (NZ i) * (NZ i).index := by rw [hNZcard]
      _ = Nat.card H := (NZ i).card_mul_index
  have h824_family_bound : r ≤ 3 := by
    let T := ∑ i, (Nat.card (Z i) - 1) * (NZ i).index
    have hterm (i : Fin r) :
        Nat.card H ≤ 4 * ((Nat.card (Z i) - 1) * (NZ i).index) := by
      have hzbound :
          Nat.card (Z i) * s i ≤ 4 * (Nat.card (Z i) - 1) := by
        calc
          Nat.card (Z i) * s i ≤ Nat.card (Z i) * 2 :=
            Nat.mul_le_mul_left (Nat.card (Z i)) (hs i).2
          _ ≤ (2 * (Nat.card (Z i) - 1)) * 2 :=
            Nat.mul_le_mul_right 2 (by
              have hzi := hnontrivial i
              omega)
          _ = 4 * (Nat.card (Z i) - 1) := by ring
      calc
        Nat.card H = (Nat.card (Z i) * s i) * (NZ i).index :=
          (h824_z_index_factor i).symm
        _ ≤ (4 * (Nat.card (Z i) - 1)) * (NZ i).index :=
          Nat.mul_le_mul_right (NZ i).index hzbound
        _ = 4 * ((Nat.card (Z i) - 1) * (NZ i).index) := by ring
    have hrs : r * Nat.card H ≤ 4 * T := by
      calc
        r * Nat.card H = Finset.univ.sum fun _ : Fin r => Nat.card H := by simp
        _ ≤ Finset.univ.sum fun i : Fin r =>
            4 * ((Nat.card (Z i) - 1) * (NZ i).index) :=
          Finset.sum_le_sum fun i _hi => hterm i
        _ = 4 * T := by simp [T, Finset.mul_sum]
    have hcountT : Nat.card H = 1 + T := by
      simpa only [T] using h824_partition_count
    have hTlt : T < Nat.card H := by omega
    have hcancel : r * Nat.card H < 4 * Nat.card H :=
      hrs.trans_lt
        ((Nat.mul_lt_mul_left (by norm_num : 0 < 4)).2 hTlt)
    have hrlt : r < 4 :=
      (Nat.mul_lt_mul_right (Nat.card_pos (α := H))).mp hcancel
    omega
  have h824_shape :
      (∃ z : ℕ,
        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
        Nat.card H = z ∧ IsCyclic H) ∨
      (∃ z : ℕ,
        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
        Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
      Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
      Nonempty (H ≃* alternatingGroup (Fin 5)) := by
    by_cases hr_zero : r = 0
    · subst r
      have hHcard : Nat.card H = 1 := by
        simpa using h824_partition_count
      have hHcyclic : IsCyclic H := by
        let : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hHcard).1
        exact isCyclic_of_subsingleton
      exact Or.inl ⟨1, Or.inl (one_dvd _), hHcard, hHcyclic⟩
    · have h824_positive_shape :
          (∃ z : ℕ,
            ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
              (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
            Nat.card H = z ∧ IsCyclic H) ∨
          (∃ z : ℕ,
            ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
              (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
            Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
          Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
          Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
          Nonempty (H ≃* alternatingGroup (Fin 5)) := by
        by_cases hr_one : r = 1
        · subst r
          have hs0_one : s 0 = 1 := by
            have hs0 := hs 0
            rcases (show s 0 = 1 ∨ s 0 = 2 by omega) with hs0_one | hs0_two
            · exact hs0_one
            · have hkpos : 0 < (NZ 0).index :=
                Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
              have hzpos : 0 < Nat.card (Z 0) := Nat.card_pos
              have hle :
                  1 + (Nat.card (Z 0) - 1) * (NZ 0).index ≤
                    Nat.card (Z 0) * (NZ 0).index := by
                calc
                  1 + (Nat.card (Z 0) - 1) * (NZ 0).index ≤
                      (NZ 0).index +
                        (Nat.card (Z 0) - 1) * (NZ 0).index := by omega
                  _ = (Nat.card (Z 0) - 1) * (NZ 0).index +
                      (NZ 0).index := Nat.add_comm _ _
                  _ = (Nat.card (Z 0) - 1 + 1) * (NZ 0).index := by ring
                  _ = Nat.card (Z 0) * (NZ 0).index := by
                    rw [Nat.sub_add_cancel (hnontrivial 0).le]
              have hlt :
                  Nat.card (Z 0) * (NZ 0).index <
                    (Nat.card (Z 0) * 2) * (NZ 0).index := by
                have hprodpos :
                    0 < Nat.card (Z 0) * (NZ 0).index :=
                  Nat.mul_pos hzpos hkpos
                calc
                  Nat.card (Z 0) * (NZ 0).index <
                      2 * (Nat.card (Z 0) * (NZ 0).index) := by omega
                  _ = (Nat.card (Z 0) * 2) * (NZ 0).index := by ring
              have hbad : Nat.card H < Nat.card H := by
                calc
                  Nat.card H =
                      1 + (Nat.card (Z 0) - 1) * (NZ 0).index := by
                    simpa using h824_partition_count
                  _ ≤ Nat.card (Z 0) * (NZ 0).index := hle
                  _ < (Nat.card (Z 0) * 2) * (NZ 0).index := hlt
                  _ = Nat.card H := by
                    calc
                      (Nat.card (Z 0) * 2) * (NZ 0).index =
                          (Nat.card (Z 0) * s 0) * (NZ 0).index :=
                        congrArg (fun a =>
                          (Nat.card (Z 0) * a) * (NZ 0).index) hs0_two.symm
                      _ = Nat.card H := h824_z_index_factor 0
              exact (Nat.lt_irrefl _ hbad).elim
          have hcount0 :
              Nat.card H =
                1 + (Nat.card (Z 0) - 1) * (NZ 0).index := by
            simpa using h824_partition_count
          have hfactor0 :
              Nat.card (Z 0) * (NZ 0).index = Nat.card H := by
            simpa [hs0_one] using h824_z_index_factor 0
          have hk_one : (NZ 0).index = 1 := by
            have hzsplit :
                Nat.card (Z 0) * (NZ 0).index =
                  (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index := by
              calc
                Nat.card (Z 0) * (NZ 0).index =
                    (Nat.card (Z 0) - 1 + 1) * (NZ 0).index := by
                  rw [Nat.sub_add_cancel (hnontrivial 0).le]
                _ = (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index := by
                  ring
            have hcancel :
                (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index =
                  (Nat.card (Z 0) - 1) * (NZ 0).index + 1 := by
              calc
                (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index =
                    Nat.card (Z 0) * (NZ 0).index := hzsplit.symm
                _ = Nat.card H := hfactor0
                _ = 1 + (Nat.card (Z 0) - 1) * (NZ 0).index := hcount0
                _ = (Nat.card (Z 0) - 1) * (NZ 0).index + 1 := by omega
            exact Nat.add_left_cancel hcancel
          have hHcard : Nat.card H = Nat.card (Z 0) := by
            calc
              Nat.card H = Nat.card (Z 0) * (NZ 0).index := hfactor0.symm
              _ = Nat.card (Z 0) := by rw [hk_one, mul_one]
          have hZtop : Z 0 = ⊤ :=
            Subgroup.eq_top_of_card_eq (H := Z 0) hHcard.symm
          have hHcyclic : IsCyclic H := by
            have htopcyclic : IsCyclic (⊤ : Subgroup H) :=
              (MulEquiv.subgroupCongr hZtop).isCyclic.mp (hcyclic 0)
            exact (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H).isCyclic.mp htopcyclic
          exact Or.inl ⟨Nat.card (Z 0), hdivides 0, hHcard, hHcyclic⟩
        · have h824_two_or_three_shape :
              (∃ z : ℕ,
                ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                  (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                Nat.card H = z ∧ IsCyclic H) ∨
              (∃ z : ℕ,
                ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                  (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
              Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
              Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
              Nonempty (H ≃* alternatingGroup (Fin 5)) := by
            by_cases hr_two : r = 2
            · have h824_two_shape :
                  (∃ z : ℕ,
                    ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                      (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                    Nat.card H = z ∧ IsCyclic H) ∨
                  (∃ z : ℕ,
                    ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                      (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                    Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
                  Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
                  Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
                  Nonempty (H ≃* alternatingGroup (Fin 5)) := by
                subst r
                have hnot_one_one (hs0 : s 0 = 1) (hs1 : s 1 = 1) : False := by
                  have hcount :
                      Nat.card H =
                        1 + (Nat.card (Z 0) - 1) * (NZ 0).index +
                          (Nat.card (Z 1) - 1) * (NZ 1).index := by
                    simpa [add_assoc] using h824_partition_count
                  have hfactor0 :
                      Nat.card (Z 0) * (NZ 0).index = Nat.card H := by
                    simpa [hs0] using h824_z_index_factor 0
                  have hfactor1 :
                      Nat.card (Z 1) * (NZ 1).index = Nat.card H := by
                    simpa [hs1] using h824_z_index_factor 1
                  have hrel0 :
                      (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index =
                        Nat.card H := by
                    calc
                      (Nat.card (Z 0) - 1) * (NZ 0).index + (NZ 0).index =
                          (Nat.card (Z 0) - 1 + 1) * (NZ 0).index := by ring
                      _ = Nat.card (Z 0) * (NZ 0).index := by
                        rw [Nat.sub_add_cancel (hnontrivial 0).le]
                      _ = Nat.card H := hfactor0
                  have hrel1 :
                      (Nat.card (Z 1) - 1) * (NZ 1).index + (NZ 1).index =
                        Nat.card H := by
                    calc
                      (Nat.card (Z 1) - 1) * (NZ 1).index + (NZ 1).index =
                          (Nat.card (Z 1) - 1 + 1) * (NZ 1).index := by ring
                      _ = Nat.card (Z 1) * (NZ 1).index := by
                        rw [Nat.sub_add_cancel (hnontrivial 1).le]
                      _ = Nat.card H := hfactor1
                  have hbound0 : 2 * (NZ 0).index ≤ Nat.card H := by
                    calc
                      2 * (NZ 0).index ≤ Nat.card (Z 0) * (NZ 0).index :=
                        Nat.mul_le_mul_right (NZ 0).index (by
                          have hz := hnontrivial 0
                          omega)
                      _ = Nat.card H := hfactor0
                  have hbound1 : 2 * (NZ 1).index ≤ Nat.card H := by
                    calc
                      2 * (NZ 1).index ≤ Nat.card (Z 1) * (NZ 1).index :=
                        Nat.mul_le_mul_right (NZ 1).index (by
                          have hz := hnontrivial 1
                          omega)
                      _ = Nat.card H := hfactor1
                  omega
                have hnot_two_two (hs0 : s 0 = 2) (hs1 : s 1 = 2) : False := by
                  have hcount :
                      Nat.card H =
                        1 + (Nat.card (Z 0) - 1) * (NZ 0).index +
                          (Nat.card (Z 1) - 1) * (NZ 1).index := by
                    simpa [add_assoc] using h824_partition_count
                  have hfactor0 :
                      2 * (Nat.card (Z 0) * (NZ 0).index) = Nat.card H := by
                    calc
                      2 * (Nat.card (Z 0) * (NZ 0).index) =
                          (Nat.card (Z 0) * 2) * (NZ 0).index := by ring
                      _ = (Nat.card (Z 0) * s 0) * (NZ 0).index :=
                        congrArg (fun a =>
                          (Nat.card (Z 0) * a) * (NZ 0).index) hs0.symm
                      _ = Nat.card H := h824_z_index_factor 0
                  have hfactor1 :
                      2 * (Nat.card (Z 1) * (NZ 1).index) = Nat.card H := by
                    calc
                      2 * (Nat.card (Z 1) * (NZ 1).index) =
                          (Nat.card (Z 1) * 2) * (NZ 1).index := by ring
                      _ = (Nat.card (Z 1) * s 1) * (NZ 1).index :=
                        congrArg (fun a =>
                          (Nat.card (Z 1) * a) * (NZ 1).index) hs1.symm
                      _ = Nat.card H := h824_z_index_factor 1
                  have hrel0 :
                      2 * ((Nat.card (Z 0) - 1) * (NZ 0).index) +
                          2 * (NZ 0).index = Nat.card H := by
                    calc
                      2 * ((Nat.card (Z 0) - 1) * (NZ 0).index) +
                          2 * (NZ 0).index =
                          2 * ((Nat.card (Z 0) - 1 + 1) * (NZ 0).index) := by
                            ring
                      _ = 2 * (Nat.card (Z 0) * (NZ 0).index) := by
                        rw [Nat.sub_add_cancel (hnontrivial 0).le]
                      _ = Nat.card H := hfactor0
                  have hrel1 :
                      2 * ((Nat.card (Z 1) - 1) * (NZ 1).index) +
                          2 * (NZ 1).index = Nat.card H := by
                    calc
                      2 * ((Nat.card (Z 1) - 1) * (NZ 1).index) +
                          2 * (NZ 1).index =
                          2 * ((Nat.card (Z 1) - 1 + 1) * (NZ 1).index) := by
                            ring
                      _ = 2 * (Nat.card (Z 1) * (NZ 1).index) := by
                        rw [Nat.sub_add_cancel (hnontrivial 1).le]
                      _ = Nat.card H := hfactor1
                  have hk0pos : 0 < (NZ 0).index :=
                    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  have hk1pos : 0 < (NZ 1).index :=
                    Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
                  omega
                have hmixed (i j : Fin 2) (hij : i ≠ j)
                    (hsi : s i = 1) (hsj : s j = 2) :
                    (∃ z : ℕ,
                      ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                        (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                      Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
                    Nonempty (H ≃* alternatingGroup (Fin 4)) := by
                  have hsum :
                      (∑ k, (Nat.card (Z k) - 1) * (NZ k).index) =
                        (Nat.card (Z i) - 1) * (NZ i).index +
                          (Nat.card (Z j) - 1) * (NZ j).index := by
                    fin_cases i <;> fin_cases j
                    · exact (hij rfl).elim
                    · simp
                    · simp [add_comm]
                    · exact (hij rfl).elim
                  have hcount :
                      Nat.card H =
                        1 + (Nat.card (Z i) - 1) * (NZ i).index +
                          (Nat.card (Z j) - 1) * (NZ j).index := by
                    calc
                      Nat.card H =
                          1 + ∑ k, (Nat.card (Z k) - 1) * (NZ k).index :=
                        h824_partition_count
                      _ = 1 + (Nat.card (Z i) - 1) * (NZ i).index +
                          (Nat.card (Z j) - 1) * (NZ j).index := by
                        rw [hsum]
                        simp [add_assoc]
                  have hfactor_i :
                      Nat.card (Z i) * (NZ i).index = Nat.card H := by
                    simpa [hsi] using h824_z_index_factor i
                  have hfactor_j :
                      2 * (Nat.card (Z j) * (NZ j).index) = Nat.card H := by
                    calc
                      2 * (Nat.card (Z j) * (NZ j).index) =
                          (Nat.card (Z j) * 2) * (NZ j).index := by ring
                      _ = (Nat.card (Z j) * s j) * (NZ j).index :=
                        congrArg (fun a =>
                          (Nat.card (Z j) * a) * (NZ j).index) hsj.symm
                      _ = Nat.card H := h824_z_index_factor j
                  have hrel_i :
                      (Nat.card (Z i) - 1) * (NZ i).index + (NZ i).index =
                        Nat.card H := by
                    calc
                      (Nat.card (Z i) - 1) * (NZ i).index + (NZ i).index =
                          (Nat.card (Z i) - 1 + 1) * (NZ i).index := by ring
                      _ = Nat.card (Z i) * (NZ i).index := by
                        rw [Nat.sub_add_cancel (hnontrivial i).le]
                      _ = Nat.card H := hfactor_i
                  have hindex_eq :
                      (NZ i).index =
                        1 + (Nat.card (Z j) - 1) * (NZ j).index := by
                    omega
                  by_cases hzi_two : Nat.card (Z i) = 2
                  · have hdihedral_case :
                        ∃ z : ℕ,
                          ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                            (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                          Nat.card H = 2 * z ∧
                            Nonempty (H ≃* DihedralGroup z) := by
                      have hfactor_i_two : 2 * (NZ i).index = Nat.card H := by
                        calc
                          2 * (NZ i).index = Nat.card (Z i) * (NZ i).index :=
                            congrArg (fun a => a * (NZ i).index) hzi_two.symm
                          _ = Nat.card H := hfactor_i
                      have hindex_i_eq :
                          (NZ i).index = Nat.card (Z j) * (NZ j).index := by
                        apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
                        exact hfactor_i_two.trans hfactor_j.symm
                      have hzsplit :
                          Nat.card (Z j) * (NZ j).index =
                            (Nat.card (Z j) - 1) * (NZ j).index +
                              (NZ j).index := by
                        calc
                          Nat.card (Z j) * (NZ j).index =
                              (Nat.card (Z j) - 1 + 1) * (NZ j).index := by
                            rw [Nat.sub_add_cancel (hnontrivial j).le]
                          _ = (Nat.card (Z j) - 1) * (NZ j).index +
                              (NZ j).index := by ring
                      have hk_j_one : (NZ j).index = 1 := by
                        have hcancel :
                            (Nat.card (Z j) - 1) * (NZ j).index +
                                (NZ j).index =
                              (Nat.card (Z j) - 1) * (NZ j).index + 1 := by
                          calc
                            (Nat.card (Z j) - 1) * (NZ j).index +
                                (NZ j).index =
                                Nat.card (Z j) * (NZ j).index := hzsplit.symm
                            _ = (NZ i).index := hindex_i_eq.symm
                            _ = 1 + (Nat.card (Z j) - 1) * (NZ j).index :=
                              hindex_eq
                            _ = (Nat.card (Z j) - 1) * (NZ j).index + 1 := by
                              omega
                        exact Nat.add_left_cancel hcancel
                      have hHcard : Nat.card H = 2 * Nat.card (Z j) := by
                        calc
                          Nat.card H =
                              2 * (Nat.card (Z j) * (NZ j).index) :=
                            hfactor_j.symm
                          _ = 2 * Nat.card (Z j) := by rw [hk_j_one, mul_one]
                      have hNZtop : NZ j = ⊤ :=
                        Subgroup.index_eq_one.mp hk_j_one
                      obtain ⟨eD⟩ := hdihedral j hsj
                      let eH : NZ j ≃* H :=
                        (MulEquiv.subgroupCongr hNZtop).trans
                          (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)
                      exact
                        ⟨Nat.card (Z j), hdivides j, hHcard,
                          ⟨eH.symm.trans eD⟩⟩
                    exact Or.inl hdihedral_case
                  · have hA4_case :
                        Nonempty (H ≃* alternatingGroup (Fin 4)) := by
                      have hzi_ge_three : 3 ≤ Nat.card (Z i) := by
                        have hzi := hnontrivial i
                        omega
                      have hterm_lt :
                          (Nat.card (Z j) - 1) * (NZ j).index < (NZ i).index := by
                        omega
                      have hfactor_eq :
                          Nat.card (Z i) * (NZ i).index =
                            2 * (Nat.card (Z j) * (NZ j).index) :=
                        hfactor_i.trans hfactor_j.symm
                      have hzi_lt_four : Nat.card (Z i) < 4 := by
                        by_contra hnot
                        have hzi_ge_four : 4 ≤ Nat.card (Z i) := by omega
                        have hcoeff :
                            2 * Nat.card (Z j) ≤
                              Nat.card (Z i) * (Nat.card (Z j) - 1) := by
                          calc
                            2 * Nat.card (Z j) ≤
                                4 * (Nat.card (Z j) - 1) := by
                              have hzj := hnontrivial j
                              omega
                            _ ≤ Nat.card (Z i) * (Nat.card (Z j) - 1) :=
                              Nat.mul_le_mul_right (Nat.card (Z j) - 1) hzi_ge_four
                        have hbad :
                            2 * (Nat.card (Z j) * (NZ j).index) <
                              2 * (Nat.card (Z j) * (NZ j).index) := by
                          calc
                            2 * (Nat.card (Z j) * (NZ j).index) =
                                (2 * Nat.card (Z j)) * (NZ j).index := by ring
                            _ ≤ (Nat.card (Z i) * (Nat.card (Z j) - 1)) *
                                (NZ j).index :=
                              Nat.mul_le_mul_right (NZ j).index hcoeff
                            _ = Nat.card (Z i) *
                                ((Nat.card (Z j) - 1) * (NZ j).index) := by ring
                            _ < Nat.card (Z i) * (NZ i).index :=
                              (Nat.mul_lt_mul_left (by omega : 0 < Nat.card (Z i))).2
                                hterm_lt
                            _ = 2 * (Nat.card (Z j) * (NZ j).index) := hfactor_eq
                        exact (Nat.lt_irrefl _ hbad).elim
                      have hzi_three : Nat.card (Z i) = 3 := by omega
                      have hfactor_eq_three :
                          3 * (NZ i).index =
                            2 * (Nat.card (Z j) * (NZ j).index) := by
                        calc
                          3 * (NZ i).index = Nat.card (Z i) * (NZ i).index :=
                            congrArg (fun a => a * (NZ i).index) hzi_three.symm
                          _ = 2 * (Nat.card (Z j) * (NZ j).index) := hfactor_eq
                      have hzj_two : Nat.card (Z j) = 2 := by
                        by_contra hzj_ne_two
                        have hzj_ge_three : 3 ≤ Nat.card (Z j) := by
                          have hzj := hnontrivial j
                          omega
                        have hcoeff :
                            2 * Nat.card (Z j) ≤
                              3 * (Nat.card (Z j) - 1) := by omega
                        have hbad :
                            2 * (Nat.card (Z j) * (NZ j).index) <
                              2 * (Nat.card (Z j) * (NZ j).index) := by
                          calc
                            2 * (Nat.card (Z j) * (NZ j).index) =
                                (2 * Nat.card (Z j)) * (NZ j).index := by ring
                            _ ≤ (3 * (Nat.card (Z j) - 1)) * (NZ j).index :=
                              Nat.mul_le_mul_right (NZ j).index hcoeff
                            _ = 3 * ((Nat.card (Z j) - 1) * (NZ j).index) := by ring
                            _ < 3 * (NZ i).index :=
                              (Nat.mul_lt_mul_left (by norm_num : 0 < 3)).2 hterm_lt
                            _ = 2 * (Nat.card (Z j) * (NZ j).index) :=
                              hfactor_eq_three
                        exact (Nat.lt_irrefl _ hbad).elim
                      have hindex' : (NZ i).index = 1 + (NZ j).index := by
                        simpa [hzj_two] using hindex_eq
                      have hfactor' : 3 * (NZ i).index = 4 * (NZ j).index := by
                        calc
                          3 * (NZ i).index =
                              2 * (Nat.card (Z j) * (NZ j).index) :=
                            hfactor_eq_three
                          _ = 4 * (NZ j).index := by rw [hzj_two]; ring
                      have hkj_three : (NZ j).index = 3 := by omega
                      have hki_four : (NZ i).index = 4 := by omega
                      have hHcard12 : Nat.card H = 12 := by
                        calc
                          Nat.card H = Nat.card (Z i) * (NZ i).index :=
                            hfactor_i.symm
                          _ = 12 := by rw [hzi_three, hki_four]
                      have hZiIndex4 : (Z i).index = 4 := by
                        have hmul := (Z i).card_mul_index
                        rw [hzi_three, hHcard12] at hmul
                        omega
                      let hZiP : IsPGroup 3 (Z i) :=
                        IsPGroup.of_card (n := 1) (by simpa using hzi_three)
                      let Q : Sylow 3 H := hZiP.toSylow (by
                        rw [hZiIndex4]
                        norm_num)
                      have hSylow4 : Nat.card (Sylow 3 H) = 4 := by
                        calc
                          Nat.card (Sylow 3 H) =
                              (Subgroup.normalizer (Q : Set H)).index :=
                            Q.card_eq_index_normalizer
                          _ = (NZ i).index := by rfl
                          _ = 4 := hki_four
                      exact
                        huppert_II_8_17_b_order_twelve_four_sylow_three
                          hHcard12 hSylow4
                    exact Or.inr hA4_case
                have hs0_cases : s 0 = 1 ∨ s 0 = 2 := by
                  have h := hs 0
                  omega
                have hs1_cases : s 1 = 1 ∨ s 1 = 2 := by
                  have h := hs 1
                  omega
                rcases hs0_cases with hs0 | hs0 <;>
                  rcases hs1_cases with hs1 | hs1
                · exact (hnot_one_one hs0 hs1).elim
                · rcases hmixed 0 1 (by decide) hs0 hs1 with hdih | hA4
                  · exact Or.inr (Or.inl hdih)
                  · exact Or.inr (Or.inr (Or.inl hA4))
                · rcases hmixed 1 0 (by decide) hs1 hs0 with hdih | hA4
                  · exact Or.inr (Or.inl hdih)
                  · exact Or.inr (Or.inr (Or.inl hA4))
                · exact (hnot_two_two hs0 hs1).elim
              exact h824_two_shape
            · have hr_three : r = 3 := by omega
              have h824_three_shape :
                  (∃ z : ℕ,
                    ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                      (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                    Nat.card H = z ∧ IsCyclic H) ∨
                  (∃ z : ℕ,
                    ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                      (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                    Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
                  Nonempty (H ≃* alternatingGroup (Fin 4)) ∨
                  Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
                  Nonempty (H ≃* alternatingGroup (Fin 5)) := by
                subst r
                have hs_all_two : ∀ i, s i = 2 := by
                  have hcount :
                      Nat.card H =
                        1 + (Nat.card (Z 0) - 1) * (NZ 0).index +
                          (Nat.card (Z 1) - 1) * (NZ 1).index +
                            (Nat.card (Z 2) - 1) * (NZ 2).index := by
                    simpa only [Fin.sum_univ_three, add_assoc] using
                      h824_partition_count
                  have hquarter (a : Fin 3) :
                      Nat.card H ≤
                        4 * ((Nat.card (Z a) - 1) * (NZ a).index) := by
                    have hzbound :
                        Nat.card (Z a) * s a ≤ 4 * (Nat.card (Z a) - 1) := by
                      calc
                        Nat.card (Z a) * s a ≤ Nat.card (Z a) * 2 :=
                          Nat.mul_le_mul_left (Nat.card (Z a)) (hs a).2
                        _ ≤ (2 * (Nat.card (Z a) - 1)) * 2 :=
                          Nat.mul_le_mul_right 2 (by
                            have hza := hnontrivial a
                            omega)
                        _ = 4 * (Nat.card (Z a) - 1) := by ring
                    calc
                      Nat.card H =
                          (Nat.card (Z a) * s a) * (NZ a).index :=
                        (h824_z_index_factor a).symm
                      _ ≤ (4 * (Nat.card (Z a) - 1)) * (NZ a).index :=
                        Nat.mul_le_mul_right (NZ a).index hzbound
                      _ = 4 * ((Nat.card (Z a) - 1) * (NZ a).index) := by ring
                  have hhalf (a : Fin 3) (hsa : s a = 1) :
                      2 * Nat.card H ≤
                        4 * ((Nat.card (Z a) - 1) * (NZ a).index) := by
                    have hfactor :
                        Nat.card (Z a) * (NZ a).index = Nat.card H := by
                      simpa [hsa] using h824_z_index_factor a
                    have hzbound :
                        Nat.card (Z a) ≤ 2 * (Nat.card (Z a) - 1) := by
                      have hza := hnontrivial a
                      omega
                    have hle :
                        Nat.card H ≤
                          2 * ((Nat.card (Z a) - 1) * (NZ a).index) := by
                      calc
                        Nat.card H = Nat.card (Z a) * (NZ a).index :=
                          hfactor.symm
                        _ ≤ (2 * (Nat.card (Z a) - 1)) * (NZ a).index :=
                          Nat.mul_le_mul_right (NZ a).index hzbound
                        _ = 2 * ((Nat.card (Z a) - 1) * (NZ a).index) := by ring
                    calc
                      2 * Nat.card H ≤
                          2 * (2 * ((Nat.card (Z a) - 1) * (NZ a).index)) :=
                        Nat.mul_le_mul_left 2 hle
                      _ = 4 * ((Nat.card (Z a) - 1) * (NZ a).index) := by ring
                  intro i
                  have hsi := hs i
                  rcases (show s i = 1 ∨ s i = 2 by omega) with hsi_one | hsi_two
                  · exfalso
                    fin_cases i
                    · have hh := hhalf 0 hsi_one
                      have hq1 := hquarter 1
                      have hq2 := hquarter 2
                      omega
                    · have hq0 := hquarter 0
                      have hh := hhalf 1 hsi_one
                      have hq2 := hquarter 2
                      omega
                    · have hq0 := hquarter 0
                      have hq1 := hquarter 1
                      have hh := hhalf 2 hsi_one
                      omega
                  · exact hsi_two
                have hordered (i j k : Fin 3)
                    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
                    (hji : Nat.card (Z j) ≤ Nat.card (Z i))
                    (hkj : Nat.card (Z k) ≤ Nat.card (Z j)) :
                    (∃ z : ℕ,
                      ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                        (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                      Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
                    Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
                    Nonempty (H ≃* alternatingGroup (Fin 5)) := by
                  have hsum :
                      (∑ a, (Nat.card (Z a) - 1) * (NZ a).index) =
                        (Nat.card (Z i) - 1) * (NZ i).index +
                          (Nat.card (Z j) - 1) * (NZ j).index +
                            (Nat.card (Z k) - 1) * (NZ k).index := by
                    have huniv :
                        ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
                      apply (Finset.card_eq_iff_eq_univ ({i, j, k} : Finset (Fin 3))).mp
                      simp [hij, hik, hjk]
                    calc
                      (∑ a, (Nat.card (Z a) - 1) * (NZ a).index) =
                          ∑ a ∈ ({i, j, k} : Finset (Fin 3)),
                            (Nat.card (Z a) - 1) * (NZ a).index := by
                              rw [huniv]
                      _ = (Nat.card (Z i) - 1) * (NZ i).index +
                          (Nat.card (Z j) - 1) * (NZ j).index +
                            (Nat.card (Z k) - 1) * (NZ k).index := by
                              simp [hij, hik, hjk, add_assoc]
                  have hcount :
                      Nat.card H =
                        1 + (Nat.card (Z i) - 1) * (NZ i).index +
                          (Nat.card (Z j) - 1) * (NZ j).index +
                            (Nat.card (Z k) - 1) * (NZ k).index := by
                    calc
                      Nat.card H =
                          1 + ∑ a, (Nat.card (Z a) - 1) * (NZ a).index :=
                        h824_partition_count
                      _ = 1 + (Nat.card (Z i) - 1) * (NZ i).index +
                          (Nat.card (Z j) - 1) * (NZ j).index +
                            (Nat.card (Z k) - 1) * (NZ k).index := by
                        rw [hsum]
                        simp [add_assoc]
                  have hfactor (a : Fin 3) :
                      2 * (Nat.card (Z a) * (NZ a).index) = Nat.card H := by
                    calc
                      2 * (Nat.card (Z a) * (NZ a).index) =
                          (Nat.card (Z a) * 2) * (NZ a).index := by ring
                      _ = (Nat.card (Z a) * s a) * (NZ a).index :=
                        congrArg (fun b =>
                          (Nat.card (Z a) * b) * (NZ a).index)
                          (hs_all_two a).symm
                      _ = Nat.card H := h824_z_index_factor a
                  have hqj :
                      Nat.card (Z i) * (NZ i).index =
                        Nat.card (Z j) * (NZ j).index := by
                    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
                    exact (hfactor i).trans (hfactor j).symm
                  have hqk :
                      Nat.card (Z i) * (NZ i).index =
                        Nat.card (Z k) * (NZ k).index := by
                    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
                    exact (hfactor i).trans (hfactor k).symm
                  have hrel (a : Fin 3) :
                      (Nat.card (Z a) - 1) * (NZ a).index + (NZ a).index =
                        Nat.card (Z a) * (NZ a).index := by
                    calc
                      (Nat.card (Z a) - 1) * (NZ a).index + (NZ a).index =
                          (Nat.card (Z a) - 1 + 1) * (NZ a).index := by ring
                      _ = Nat.card (Z a) * (NZ a).index := by
                        rw [Nat.sub_add_cancel (hnontrivial a).le]
                  have hindex_sum :
                      (NZ i).index + (NZ j).index + (NZ k).index =
                        Nat.card (Z i) * (NZ i).index + 1 := by
                    have hri := hrel i
                    have hrj :
                        (Nat.card (Z j) - 1) * (NZ j).index + (NZ j).index =
                          Nat.card (Z i) * (NZ i).index :=
                      (hrel j).trans hqj.symm
                    have hrk :
                        (Nat.card (Z k) - 1) * (NZ k).index + (NZ k).index =
                          Nat.card (Z i) * (NZ i).index :=
                      (hrel k).trans hqk.symm
                    have htwice :
                        2 * (Nat.card (Z i) * (NZ i).index) =
                          1 + (Nat.card (Z i) - 1) * (NZ i).index +
                            (Nat.card (Z j) - 1) * (NZ j).index +
                              (Nat.card (Z k) - 1) * (NZ k).index :=
                      (hfactor i).trans hcount
                    omega
                  have hclassification :
                      (∃ z : ℕ,
                        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                        Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
                      Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
                      Nonempty (H ≃* alternatingGroup (Fin 5)) := by
                    have hki_le_kj : (NZ i).index ≤ (NZ j).index := by
                      by_contra hnot
                      have hlt : (NZ j).index < (NZ i).index := by omega
                      have hprod_lt :
                          Nat.card (Z j) * (NZ j).index <
                            Nat.card (Z i) * (NZ i).index := by
                        calc
                          Nat.card (Z j) * (NZ j).index ≤
                              Nat.card (Z i) * (NZ j).index :=
                            Nat.mul_le_mul_right (NZ j).index hji
                          _ < Nat.card (Z i) * (NZ i).index :=
                            (Nat.mul_lt_mul_left
                              (Nat.card_pos (α := Z i))).2 hlt
                      exact (Nat.lt_irrefl _ (hprod_lt.trans_eq hqj)).elim
                    have hqjk :
                        Nat.card (Z j) * (NZ j).index =
                          Nat.card (Z k) * (NZ k).index :=
                      hqj.symm.trans hqk
                    have hkj_le_kk : (NZ j).index ≤ (NZ k).index := by
                      by_contra hnot
                      have hlt : (NZ k).index < (NZ j).index := by omega
                      have hprod_lt :
                          Nat.card (Z k) * (NZ k).index <
                            Nat.card (Z j) * (NZ j).index := by
                        calc
                          Nat.card (Z k) * (NZ k).index ≤
                              Nat.card (Z j) * (NZ k).index :=
                            Nat.mul_le_mul_right (NZ k).index hkj
                          _ < Nat.card (Z j) * (NZ j).index :=
                            (Nat.mul_lt_mul_left
                              (Nat.card_pos (α := Z j))).2 hlt
                      exact (Nat.lt_irrefl _ (hprod_lt.trans_eq hqjk)).elim
                    have hzk_two : Nat.card (Z k) = 2 := by
                      by_contra hne
                      have hzk_ge_three : 3 ≤ Nat.card (Z k) := by
                        have hzk := hnontrivial k
                        omega
                      have hsum_le :
                          (NZ i).index + (NZ j).index + (NZ k).index ≤
                            3 * (NZ k).index := by omega
                      have hthree_le :
                          3 * (NZ k).index ≤
                            Nat.card (Z i) * (NZ i).index := by
                        calc
                          3 * (NZ k).index ≤
                              Nat.card (Z k) * (NZ k).index :=
                            Nat.mul_le_mul_right (NZ k).index hzk_ge_three
                          _ = Nat.card (Z i) * (NZ i).index := hqk.symm
                      omega
                    have hzj_lt_four : Nat.card (Z j) < 4 := by
                      by_contra hnot
                      have hzj_ge_four : 4 ≤ Nat.card (Z j) := by omega
                      have hfour_le :
                          4 * (NZ j).index ≤
                            Nat.card (Z i) * (NZ i).index := by
                        calc
                          4 * (NZ j).index ≤
                              Nat.card (Z j) * (NZ j).index :=
                            Nat.mul_le_mul_right (NZ j).index hzj_ge_four
                          _ = Nat.card (Z i) * (NZ i).index := hqj.symm
                      have htwo_kj_le_kk :
                          2 * (NZ j).index ≤ (NZ k).index := by
                        have hqk_two :
                            Nat.card (Z i) * (NZ i).index =
                              2 * (NZ k).index := by
                          calc
                            Nat.card (Z i) * (NZ i).index =
                                Nat.card (Z k) * (NZ k).index := hqk
                            _ = 2 * (NZ k).index := by rw [hzk_two]
                        omega
                      have hsum_le :
                          (NZ i).index + (NZ j).index + (NZ k).index ≤
                            2 * (NZ k).index := by omega
                      have hqk_two :
                          Nat.card (Z i) * (NZ i).index =
                            2 * (NZ k).index := by
                        calc
                          Nat.card (Z i) * (NZ i).index =
                              Nat.card (Z k) * (NZ k).index := hqk
                          _ = 2 * (NZ k).index := by rw [hzk_two]
                      omega
                    have hzj_cases :
                        Nat.card (Z j) = 2 ∨ Nat.card (Z j) = 3 := by
                      have hzj_ge_two : 2 ≤ Nat.card (Z j) := by
                        have hzj := hnontrivial j
                        omega
                      omega
                    rcases hzj_cases with hzj_two | hzj_three
                    · have hdihedral_ordered :
                          ∃ z : ℕ,
                            ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
                              (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
                            Nat.card H = 2 * z ∧
                              Nonempty (H ≃* DihedralGroup z) := by
                        have hkj_eq_kk : (NZ j).index = (NZ k).index := by
                          have htwo_kj_eq_two_kk :
                              2 * (NZ j).index = 2 * (NZ k).index := by
                            calc
                              2 * (NZ j).index =
                                  Nat.card (Z j) * (NZ j).index := by
                                rw [hzj_two]
                              _ = Nat.card (Z k) * (NZ k).index := hqjk
                              _ = 2 * (NZ k).index := by rw [hzk_two]
                          omega
                        have hki_one : (NZ i).index = 1 := by
                          have htwo_kj :
                              2 * (NZ j).index =
                                Nat.card (Z i) * (NZ i).index := by
                            calc
                              2 * (NZ j).index =
                                  Nat.card (Z j) * (NZ j).index := by
                                rw [hzj_two]
                              _ = Nat.card (Z i) * (NZ i).index := hqj.symm
                          omega
                        have hHcard :
                            Nat.card H = 2 * Nat.card (Z i) := by
                          calc
                            Nat.card H =
                                2 * (Nat.card (Z i) * (NZ i).index) :=
                              (hfactor i).symm
                            _ = 2 * Nat.card (Z i) := by rw [hki_one, mul_one]
                        have hNZtop : NZ i = ⊤ :=
                          Subgroup.index_eq_one.mp hki_one
                        obtain ⟨eD⟩ := hdihedral i (hs_all_two i)
                        let eH : NZ i ≃* H :=
                          (MulEquiv.subgroupCongr hNZtop).trans
                            (Subgroup.topEquiv : (⊤ : Subgroup H) ≃* H)
                        exact
                          ⟨Nat.card (Z i), hdivides i, hHcard,
                            ⟨eH.symm.trans eD⟩⟩
                      exact Or.inl hdihedral_ordered
                    · have hexceptional :
                          Nonempty (H ≃* Equiv.Perm (Fin 4)) ∨
                            Nonempty (H ≃* alternatingGroup (Fin 5)) := by
                        have hzi_lt_six : Nat.card (Z i) < 6 := by
                          by_contra hnot
                          have hzi_ge_six : 6 ≤ Nat.card (Z i) := by omega
                          have hsix_le_q :
                              6 * (NZ i).index ≤
                                Nat.card (Z i) * (NZ i).index :=
                            Nat.mul_le_mul_right (NZ i).index hzi_ge_six
                          have hthree_j :
                              3 * (NZ j).index =
                                Nat.card (Z i) * (NZ i).index := by
                            calc
                              3 * (NZ j).index =
                                  Nat.card (Z j) * (NZ j).index := by
                                rw [hzj_three]
                              _ = Nat.card (Z i) * (NZ i).index := hqj.symm
                          have htwo_k :
                              2 * (NZ k).index =
                                Nat.card (Z i) * (NZ i).index := by
                            calc
                              2 * (NZ k).index =
                                  Nat.card (Z k) * (NZ k).index := by
                                rw [hzk_two]
                              _ = Nat.card (Z i) * (NZ i).index := hqk.symm
                          omega
                        have hzi_cases :
                            Nat.card (Z i) = 3 ∨ Nat.card (Z i) = 4 ∨
                              Nat.card (Z i) = 5 := by
                          have hzi_ge_three : 3 ≤ Nat.card (Z i) := by
                            rw [← hzj_three]
                            exact hji
                          omega
                        rcases hzi_cases with hzi_three | hzi_four | hzi_five
                        · have hindices_three :
                              (NZ i).index = 2 ∧ (NZ j).index = 2 ∧
                                (NZ k).index = 3 := by
                            have hijq := hqj
                            have hikq := hqk
                            have hsumq := hindex_sum
                            rw [hzi_three, hzj_three] at hijq
                            rw [hzi_three, hzk_two] at hikq
                            rw [hzi_three] at hsumq
                            omega
                          have hHcard12 : Nat.card H = 12 := by
                            calc
                              Nat.card H =
                                  2 * (Nat.card (Z i) * (NZ i).index) :=
                                (hfactor i).symm
                              _ = 12 := by rw [hzi_three, hindices_three.1]
                          have hZiIndex4 : (Z i).index = 4 := by
                            have hmul := (Z i).card_mul_index
                            rw [hzi_three, hHcard12] at hmul
                            omega
                          have hZjIndex4 : (Z j).index = 4 := by
                            have hmul := (Z j).card_mul_index
                            rw [hzj_three, hHcard12] at hmul
                            omega
                          let hZiP : IsPGroup 3 (Z i) :=
                            IsPGroup.of_card (n := 1) (by simpa using hzi_three)
                          let hZjP : IsPGroup 3 (Z j) :=
                            IsPGroup.of_card (n := 1) (by simpa using hzj_three)
                          let Qi : Sylow 3 H := hZiP.toSylow (by
                            rw [hZiIndex4]
                            norm_num)
                          let Qj : Sylow 3 H := hZjP.toSylow (by
                            rw [hZjIndex4]
                            norm_num)
                          obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H Qi Qj
                          have hconj :
                              (Z i).map (MulAut.conj g).toMonoidHom = Z j := by
                            have hg' := congrArg
                              (fun Q : Sylow 3 H => (Q : Subgroup H)) hg
                            exact hg'
                          exact (hij (hdistinct i j g hconj)).elim
                        · left
                          have hindices_four :
                              (NZ i).index = 3 ∧ (NZ j).index = 4 ∧
                                (NZ k).index = 6 := by
                            have hijq := hqj
                            have hikq := hqk
                            have hsumq := hindex_sum
                            rw [hzi_four, hzj_three] at hijq
                            rw [hzi_four, hzk_two] at hikq
                            rw [hzi_four] at hsumq
                            omega
                          have hHcard24 : Nat.card H = 24 := by
                            calc
                              Nat.card H =
                                  2 * (Nat.card (Z i) * (NZ i).index) :=
                                (hfactor i).symm
                              _ = 24 := by rw [hzi_four, hindices_four.1]
                          have hZjIndex8 : (Z j).index = 8 := by
                            have hmul := (Z j).card_mul_index
                            rw [hzj_three, hHcard24] at hmul
                            omega
                          let hZjP : IsPGroup 3 (Z j) :=
                            IsPGroup.of_card (n := 1) (by simpa using hzj_three)
                          let Q : Sylow 3 H := hZjP.toSylow (by
                            rw [hZjIndex8]
                            norm_num)
                          have hSylow4 : Nat.card (Sylow 3 H) = 4 := by
                            calc
                              Nat.card (Sylow 3 H) =
                                  (Subgroup.normalizer (Q : Set H)).index :=
                                Q.card_eq_index_normalizer
                              _ = (NZ j).index := by rfl
                              _ = 4 := hindices_four.2.1
                          let Ω := Sylow 3 H
                          let := Fintype.ofFinite Ω
                          have hΩcard : Fintype.card Ω = 4 := by
                            simpa [Ω, Nat.card_eq_fintype_card] using hSylow4
                          let act := MulAction.toPermHom H Ω
                          have hact_inj : Function.Injective act := by
                            rw [← MonoidHom.ker_eq_bot_iff]
                            have hker_le_normalizer (R : Sylow 3 H) :
                                act.ker ≤ Subgroup.normalizer (R : Set H) := by
                              intro x hx
                              have hxperm : act x = 1 := hx
                              have hxfix : x • R = R := by
                                have h := DFunLike.congr_fun hxperm R
                                simpa [act] using h
                              exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
                            have hnormalizer_card_six :
                                Nat.card (Subgroup.normalizer (Q : Set H)) = 6 := by
                              have hQindex :
                                  (Subgroup.normalizer (Q : Set H)).index = 4 := by
                                calc
                                  (Subgroup.normalizer (Q : Set H)).index =
                                      Nat.card (Sylow 3 H) :=
                                    Q.card_eq_index_normalizer.symm
                                  _ = 4 := hSylow4
                              have hmul :=
                                (Subgroup.normalizer (Q : Set H)).card_mul_index
                              rw [hQindex, hHcard24] at hmul
                              omega
                            have hker_card_dvd_six : Nat.card act.ker ∣ 6 := by
                              simpa [hnormalizer_card_six] using
                                Subgroup.card_dvd_of_le (hker_le_normalizer Q)
                            have hno_sylow_le_ker (R : Sylow 3 H) :
                                ¬ (R : Subgroup H) ≤ act.ker := by
                              intro hRker
                              obtain ⟨S, hSR⟩ :=
                                Fintype.exists_ne_of_one_lt_card
                                  (by omega : 1 < Fintype.card Ω) R
                              have hRnormalizesS :
                                  (R : Subgroup H) ≤
                                    Subgroup.normalizer (S : Set H) := by
                                intro x hx
                                exact hker_le_normalizer S (hRker hx)
                              have hsupP :
                                  IsPGroup 3
                                    ((R : Subgroup H) ⊔ (S : Subgroup H) :
                                      Subgroup H) :=
                                R.isPGroup'.to_sup_of_normal_right'
                                  S.isPGroup' hRnormalizesS
                              have hsup_eq :
                                  (R : Subgroup H) ⊔ (S : Subgroup H) = S :=
                                S.is_maximal' hsupP le_sup_right
                              have hRleS : (R : Subgroup H) ≤ S := by
                                calc
                                  (R : Subgroup H) ≤
                                      (R : Subgroup H) ⊔ (S : Subgroup H) :=
                                    le_sup_left
                                  _ = S := hsup_eq
                              have hS_eq_R : (S : Subgroup H) = R :=
                                R.is_maximal' S.isPGroup' hRleS
                              exact hSR (Sylow.ext hS_eq_R)
                            have hthree_not_dvd_ker : ¬ 3 ∣ Nat.card act.ker := by
                              intro hthree
                              obtain ⟨x, hxorder⟩ :=
                                exists_prime_orderOf_dvd_card' 3 hthree
                              have hxHorder : orderOf (x : H) = 3 :=
                                (Subgroup.orderOf_coe x).trans hxorder
                              have hXisP :
                                  IsPGroup 3 (Subgroup.zpowers (x : H)) :=
                                IsPGroup.of_card
                                  (((Nat.card_zpowers (x : H)).trans hxHorder).trans
                                    (pow_one 3).symm)
                              obtain ⟨R, hXR⟩ := hXisP.exists_le_sylow
                              have hXcard :
                                  Nat.card (Subgroup.zpowers (x : H)) = 3 :=
                                (Nat.card_zpowers (x : H)).trans hxHorder
                              have hRcard : Nat.card R = 3 := by
                                calc
                                  Nat.card R = Nat.card Q :=
                                    Nat.card_congr (Sylow.equiv R Q).toEquiv
                                  _ = 3 := by
                                    change Nat.card (Z j) = 3
                                    exact hzj_three
                              have hXR_eq :
                                  Subgroup.zpowers (x : H) = (R : Subgroup H) :=
                                Subgroup.eq_of_le_of_card_ge hXR (by
                                  rw [hXcard, hRcard])
                              apply hno_sylow_le_ker R
                              rw [← hXR_eq]
                              intro y hy
                              rcases hy with ⟨n, rfl⟩
                              exact act.ker.zpow_mem x.2 n
                            have hker_card_cases :
                                Nat.card act.ker = 1 ∨ Nat.card act.ker = 2 := by
                              have hpos : 0 < Nat.card act.ker := Nat.card_pos
                              have hle : Nat.card act.ker ≤ 6 :=
                                Nat.le_of_dvd (by norm_num) hker_card_dvd_six
                              interval_cases Nat.card act.ker <;> norm_num at *
                            rcases hker_card_cases with hker_one | hker_two
                            · exact Subgroup.card_eq_one.mp hker_one
                            · have horder_six : ∃ x : H, orderOf x = 6 := by
                                obtain ⟨y, hyorder⟩ :=
                                  exists_prime_orderOf_dvd_card' 3 (by
                                    rw [hzj_three])
                                have hyHorder : orderOf (y : H) = 3 :=
                                  (Subgroup.orderOf_coe y).trans hyorder
                                obtain ⟨c, hcorder⟩ :=
                                  exists_prime_orderOf_dvd_card' 2 (by
                                    rw [hker_two])
                                have hcne : c ≠ 1 := by
                                  intro hc
                                  rw [hc, orderOf_one] at hcorder
                                  norm_num at hcorder
                                obtain ⟨c', hc'ne, hc'unique⟩ :=
                                  (Nat.card_eq_two_iff' (1 : act.ker)).mp hker_two
                                have hc_eq : c = c' := hc'unique c hcne
                                have hc_central :
                                    (c : H) ∈ Subgroup.center H := by
                                  rw [Subgroup.mem_center_iff]
                                  intro g
                                  let d : act.ker :=
                                    ⟨g * (c : H) * g⁻¹,
                                      (inferInstance : act.ker.Normal).conj_mem
                                        (c : H) c.2 g⟩
                                  have hdne : d ≠ 1 := by
                                    intro hd
                                    have hdval := congrArg Subtype.val hd
                                    change g * (c : H) * g⁻¹ = 1 at hdval
                                    apply hcne
                                    apply Subtype.ext
                                    calc
                                      (c : H) =
                                          g⁻¹ * (g * (c : H) * g⁻¹) * g := by
                                        group
                                      _ = 1 := by rw [hdval]; simp
                                  have hd_eq : d = c := by
                                    rw [hc_eq]
                                    exact hc'unique d hdne
                                  have hdval := congrArg Subtype.val hd_eq
                                  change g * (c : H) * g⁻¹ = (c : H) at hdval
                                  calc
                                    g * (c : H) =
                                        (g * (c : H) * g⁻¹) * g := by group
                                    _ = (c : H) * g := by rw [hdval]
                                have hcHorder : orderOf (c : H) = 2 :=
                                  (Subgroup.orderOf_coe c).trans hcorder
                                have hcomm : Commute (c : H) (y : H) :=
                                  (Subgroup.mem_center_iff.mp hc_central (y : H)).symm
                                have hcop :
                                    Nat.Coprime (orderOf (c : H))
                                      (orderOf (y : H)) := by
                                  rw [hcHorder, hyHorder]
                                  norm_num
                                refine ⟨(c : H) * (y : H), ?_⟩
                                rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
                                  hcHorder, hyHorder]
                              have hno_order_six : ∀ x : H, orderOf x ≠ 6 := by
                                intro x hxorder
                                have hxne : x ≠ 1 := by
                                  intro hx
                                  rw [hx, orderOf_one] at hxorder
                                  norm_num at hxorder
                                obtain ⟨A, hxA, _hAunique⟩ :=
                                  huppert_II_8_22_unique_family hFcard H Z
                                    hcyclic hnontrivial hcoprime hmaximal
                                    hrepresentative hdistinct x hxne
                                rcases A with Qp | z
                                · have hxdvd : orderOf x ∣ Nat.card Qp :=
                                    (Qp : Subgroup H).orderOf_dvd_natCard hxA
                                  have hQpcard : Nat.card Qp = 1 := by
                                    calc
                                      Nat.card Qp = Nat.card P :=
                                        Nat.card_congr (Sylow.equiv Qp P).toEquiv
                                      _ = 1 := by simpa using hPcard
                                  rw [hxorder, hQpcard] at hxdvd
                                  norm_num at hxdvd
                                · have hxdvd : orderOf x ∣ Nat.card z.2.1 :=
                                    z.2.1.orderOf_dvd_natCard hxA
                                  obtain ⟨g, hg⟩ := z.2.2
                                  have hzcard :
                                      Nat.card z.2.1 = Nat.card (Z z.1) := by
                                    rw [hg, Subgroup.card_map_of_injective
                                      (MulAut.conj g).injective]
                                  have huniv :
                                      ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
                                    apply
                                      (Finset.card_eq_iff_eq_univ
                                        ({i, j, k} : Finset (Fin 3))).mp
                                    simp [hij, hik, hjk]
                                  have hz_cases : z.1 = i ∨ z.1 = j ∨ z.1 = k := by
                                    have hzmem :
                                        z.1 ∈ ({i, j, k} : Finset (Fin 3)) := by
                                      rw [huniv]
                                      simp
                                    simpa [Finset.mem_insert, Finset.mem_singleton]
                                      using hzmem
                                  rw [hxorder, hzcard] at hxdvd
                                  rcases hz_cases with hzi | hzj | hzk
                                  · rw [hzi, hzi_four] at hxdvd
                                    norm_num at hxdvd
                                  · rw [hzj, hzj_three] at hxdvd
                                    norm_num at hxdvd
                                  · rw [hzk, hzk_two] at hxdvd
                                    norm_num at hxdvd
                              obtain ⟨x, hx⟩ := horder_six
                              exact (hno_order_six x hx).elim
                          let eΩ : Ω ≃ Fin 4 := Fintype.equivFinOfCardEq hΩcard
                          let actFin : H →* Equiv.Perm (Fin 4) :=
                            (Equiv.permCongrHom eΩ).toMonoidHom.comp act
                          have hactFin_inj : Function.Injective actFin := by
                            intro x y hxy
                            apply hact_inj
                            apply (Equiv.permCongrHom eΩ).injective
                            simpa [actFin] using hxy
                          let K : Subgroup (Equiv.Perm (Fin 4)) := actFin.range
                          have hrange_inj : Function.Injective actFin.rangeRestrict := by
                            intro x y hxy
                            exact hactFin_inj (congrArg Subtype.val hxy)
                          let eRange : H ≃* K :=
                            MulEquiv.ofBijective actFin.rangeRestrict
                              ⟨hrange_inj,
                                MonoidHom.rangeRestrict_surjective actFin⟩
                          have hKcard : Nat.card K = 24 := by
                            calc
                              Nat.card K = Nat.card H :=
                                (Nat.card_congr eRange.toEquiv).symm
                              _ = 24 := hHcard24
                          have hpermcard :
                              Nat.card (Equiv.Perm (Fin 4)) = 24 := by
                            norm_num [Fintype.card_perm, Nat.factorial]
                          have hKtop : K = ⊤ :=
                            Subgroup.eq_top_of_card_eq (H := K)
                              (hKcard.trans hpermcard.symm)
                          exact
                            ⟨eRange.trans (MulEquiv.subgroupCongr hKtop) |>.trans
                              (Subgroup.topEquiv :
                                (⊤ : Subgroup (Equiv.Perm (Fin 4))) ≃*
                                  Equiv.Perm (Fin 4))⟩
                        · right
                          have hindices_five :
                              (NZ i).index = 6 ∧ (NZ j).index = 10 ∧
                                (NZ k).index = 15 := by
                            have hijq := hqj
                            have hikq := hqk
                            have hsumq := hindex_sum
                            rw [hzi_five, hzj_three] at hijq
                            rw [hzi_five, hzk_two] at hikq
                            rw [hzi_five] at hsumq
                            omega
                          have hHcard60 : Nat.card H = 60 := by
                            calc
                              Nat.card H =
                                  2 * (Nat.card (Z i) * (NZ i).index) :=
                                (hfactor i).symm
                              _ = 60 := by rw [hzi_five, hindices_five.1]
                          have hZiIndex12 : (Z i).index = 12 := by
                            have hmul := (Z i).card_mul_index
                            rw [hzi_five, hHcard60] at hmul
                            omega
                          let : Fact (Nat.Prime 5) := ⟨by decide⟩
                          let hZiP : IsPGroup 5 (Z i) :=
                            IsPGroup.of_card (n := 1) (by simpa using hzi_five)
                          let Q : Sylow 5 H := hZiP.toSylow (by
                            rw [hZiIndex12]
                            norm_num)
                          have hSylow6 : Nat.card (Sylow 5 H) = 6 := by
                            calc
                              Nat.card (Sylow 5 H) =
                                  (Subgroup.normalizer (Q : Set H)).index :=
                                Q.card_eq_index_normalizer
                              _ = (NZ i).index := by rfl
                              _ = 6 := hindices_five.1
                          let Ω := Sylow 5 H
                          let := Fintype.ofFinite Ω
                          have hΩcard : Fintype.card Ω = 6 := by
                            simpa [Ω, Nat.card_eq_fintype_card] using hSylow6
                          let act := MulAction.toPermHom H Ω
                          have hact_inj : Function.Injective act := by
                            rw [← MonoidHom.ker_eq_bot_iff]
                            have hker_le_normalizer (R : Sylow 5 H) :
                                act.ker ≤ Subgroup.normalizer (R : Set H) := by
                              intro x hx
                              have hxperm : act x = 1 := hx
                              have hxfix : x • R = R := by
                                have h := DFunLike.congr_fun hxperm R
                                simpa [act] using h
                              exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
                            have hnormalizer_card_ten :
                                Nat.card (Subgroup.normalizer (Q : Set H)) = 10 := by
                              have hQindex :
                                  (Subgroup.normalizer (Q : Set H)).index = 6 := by
                                calc
                                  (Subgroup.normalizer (Q : Set H)).index =
                                      Nat.card (Sylow 5 H) :=
                                    Q.card_eq_index_normalizer.symm
                                  _ = 6 := hSylow6
                              have hmul :=
                                (Subgroup.normalizer (Q : Set H)).card_mul_index
                              rw [hQindex, hHcard60] at hmul
                              omega
                            have hker_card_dvd_ten : Nat.card act.ker ∣ 10 := by
                              simpa [hnormalizer_card_ten] using
                                Subgroup.card_dvd_of_le (hker_le_normalizer Q)
                            have hno_sylow_le_ker (R : Sylow 5 H) :
                                ¬ (R : Subgroup H) ≤ act.ker := by
                              intro hRker
                              obtain ⟨S, hSR⟩ :=
                                Fintype.exists_ne_of_one_lt_card
                                  (by omega : 1 < Fintype.card Ω) R
                              have hRnormalizesS :
                                  (R : Subgroup H) ≤
                                    Subgroup.normalizer (S : Set H) := by
                                intro x hx
                                exact hker_le_normalizer S (hRker hx)
                              have hsupP :
                                  IsPGroup 5
                                    ((R : Subgroup H) ⊔ (S : Subgroup H) :
                                      Subgroup H) :=
                                R.isPGroup'.to_sup_of_normal_right'
                                  S.isPGroup' hRnormalizesS
                              have hsup_eq :
                                  (R : Subgroup H) ⊔ (S : Subgroup H) = S :=
                                S.is_maximal' hsupP le_sup_right
                              have hRleS : (R : Subgroup H) ≤ S := by
                                calc
                                  (R : Subgroup H) ≤
                                      (R : Subgroup H) ⊔ (S : Subgroup H) :=
                                    le_sup_left
                                  _ = S := hsup_eq
                              have hS_eq_R : (S : Subgroup H) = R :=
                                R.is_maximal' S.isPGroup' hRleS
                              exact hSR (Sylow.ext hS_eq_R)
                            have hfive_not_dvd_ker : ¬ 5 ∣ Nat.card act.ker := by
                              intro hfive
                              obtain ⟨x, hxorder⟩ :=
                                exists_prime_orderOf_dvd_card' 5 hfive
                              have hxHorder : orderOf (x : H) = 5 :=
                                (Subgroup.orderOf_coe x).trans hxorder
                              have hXisP :
                                  IsPGroup 5 (Subgroup.zpowers (x : H)) :=
                                IsPGroup.of_card
                                  (((Nat.card_zpowers (x : H)).trans hxHorder).trans
                                    (pow_one 5).symm)
                              obtain ⟨R, hXR⟩ := hXisP.exists_le_sylow
                              have hXcard :
                                  Nat.card (Subgroup.zpowers (x : H)) = 5 :=
                                (Nat.card_zpowers (x : H)).trans hxHorder
                              have hRcard : Nat.card R = 5 := by
                                calc
                                  Nat.card R = Nat.card Q :=
                                    Nat.card_congr (Sylow.equiv R Q).toEquiv
                                  _ = 5 := by
                                    change Nat.card (Z i) = 5
                                    exact hzi_five
                              have hXR_eq :
                                  Subgroup.zpowers (x : H) = (R : Subgroup H) :=
                                Subgroup.eq_of_le_of_card_ge hXR (by
                                  rw [hXcard, hRcard])
                              apply hno_sylow_le_ker R
                              rw [← hXR_eq]
                              intro y hy
                              rcases hy with ⟨n, rfl⟩
                              exact act.ker.zpow_mem x.2 n
                            have hker_card_cases :
                                Nat.card act.ker = 1 ∨ Nat.card act.ker = 2 := by
                              have hpos : 0 < Nat.card act.ker := Nat.card_pos
                              have hle : Nat.card act.ker ≤ 10 :=
                                Nat.le_of_dvd (by norm_num) hker_card_dvd_ten
                              interval_cases Nat.card act.ker <;> norm_num at *
                            rcases hker_card_cases with hker_one | hker_two
                            · exact Subgroup.card_eq_one.mp hker_one
                            · have horder_ten : ∃ x : H, orderOf x = 10 := by
                                obtain ⟨y, hyorder⟩ :=
                                  exists_prime_orderOf_dvd_card' 5 (by
                                    rw [hzi_five])
                                have hyHorder : orderOf (y : H) = 5 :=
                                  (Subgroup.orderOf_coe y).trans hyorder
                                obtain ⟨c, hcorder⟩ :=
                                  exists_prime_orderOf_dvd_card' 2 (by
                                    rw [hker_two])
                                have hcne : c ≠ 1 := by
                                  intro hc
                                  rw [hc, orderOf_one] at hcorder
                                  norm_num at hcorder
                                obtain ⟨c', hc'ne, hc'unique⟩ :=
                                  (Nat.card_eq_two_iff' (1 : act.ker)).mp hker_two
                                have hc_eq : c = c' := hc'unique c hcne
                                have hc_central :
                                    (c : H) ∈ Subgroup.center H := by
                                  rw [Subgroup.mem_center_iff]
                                  intro g
                                  let d : act.ker :=
                                    ⟨g * (c : H) * g⁻¹,
                                      (inferInstance : act.ker.Normal).conj_mem
                                        (c : H) c.2 g⟩
                                  have hdne : d ≠ 1 := by
                                    intro hd
                                    have hdval := congrArg Subtype.val hd
                                    change g * (c : H) * g⁻¹ = 1 at hdval
                                    apply hcne
                                    apply Subtype.ext
                                    calc
                                      (c : H) =
                                          g⁻¹ * (g * (c : H) * g⁻¹) * g := by
                                        group
                                      _ = 1 := by rw [hdval]; simp
                                  have hd_eq : d = c := by
                                    rw [hc_eq]
                                    exact hc'unique d hdne
                                  have hdval := congrArg Subtype.val hd_eq
                                  change g * (c : H) * g⁻¹ = (c : H) at hdval
                                  calc
                                    g * (c : H) =
                                        (g * (c : H) * g⁻¹) * g := by group
                                    _ = (c : H) * g := by rw [hdval]
                                have hcHorder : orderOf (c : H) = 2 :=
                                  (Subgroup.orderOf_coe c).trans hcorder
                                have hcomm : Commute (c : H) (y : H) :=
                                  (Subgroup.mem_center_iff.mp hc_central (y : H)).symm
                                have hcop :
                                    Nat.Coprime (orderOf (c : H))
                                      (orderOf (y : H)) := by
                                  rw [hcHorder, hyHorder]
                                  norm_num
                                refine ⟨(c : H) * (y : H), ?_⟩
                                rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
                                  hcHorder, hyHorder]
                              have hno_order_ten : ∀ x : H, orderOf x ≠ 10 := by
                                intro x hxorder
                                have hxne : x ≠ 1 := by
                                  intro hx
                                  rw [hx, orderOf_one] at hxorder
                                  norm_num at hxorder
                                obtain ⟨A, hxA, _hAunique⟩ :=
                                  huppert_II_8_22_unique_family hFcard H Z
                                    hcyclic hnontrivial hcoprime hmaximal
                                    hrepresentative hdistinct x hxne
                                rcases A with Qp | z
                                · have hxdvd : orderOf x ∣ Nat.card Qp :=
                                    (Qp : Subgroup H).orderOf_dvd_natCard hxA
                                  have hQpcard : Nat.card Qp = 1 := by
                                    calc
                                      Nat.card Qp = Nat.card P :=
                                        Nat.card_congr (Sylow.equiv Qp P).toEquiv
                                      _ = 1 := by simpa using hPcard
                                  rw [hxorder, hQpcard] at hxdvd
                                  norm_num at hxdvd
                                · have hxdvd : orderOf x ∣ Nat.card z.2.1 :=
                                    z.2.1.orderOf_dvd_natCard hxA
                                  obtain ⟨g, hg⟩ := z.2.2
                                  have hzcard :
                                      Nat.card z.2.1 = Nat.card (Z z.1) := by
                                    rw [hg, Subgroup.card_map_of_injective
                                      (MulAut.conj g).injective]
                                  have huniv :
                                      ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
                                    apply
                                      (Finset.card_eq_iff_eq_univ
                                        ({i, j, k} : Finset (Fin 3))).mp
                                    simp [hij, hik, hjk]
                                  have hz_cases : z.1 = i ∨ z.1 = j ∨ z.1 = k := by
                                    have hzmem :
                                        z.1 ∈ ({i, j, k} : Finset (Fin 3)) := by
                                      rw [huniv]
                                      simp
                                    simpa [Finset.mem_insert, Finset.mem_singleton]
                                      using hzmem
                                  rw [hxorder, hzcard] at hxdvd
                                  rcases hz_cases with hzi | hzj | hzk
                                  · rw [hzi, hzi_five] at hxdvd
                                    norm_num at hxdvd
                                  · rw [hzj, hzj_three] at hxdvd
                                    norm_num at hxdvd
                                  · rw [hzk, hzk_two] at hxdvd
                                    norm_num at hxdvd
                              obtain ⟨x, hx⟩ := horder_ten
                              exact (hno_order_ten x hx).elim
                          have hA5_via_sylow_two :
                              Nonempty (H ≃* alternatingGroup (Fin 5)) := by
                            have hNZkcard4 : Nat.card (NZ k) = 4 := by
                              dsimp only [NZ]
                              rw [hnormalizerZ k, hzk_two, hs_all_two k]
                            let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
                            let hNZkP : IsPGroup 2 (NZ k) :=
                              IsPGroup.of_card (n := 2) (by
                                simpa using hNZkcard4)
                            let P2 : Sylow 2 H := hNZkP.toSylow (by
                              rw [hindices_five.2.2]
                              norm_num)
                            have hSylow2_data :
                                Nat.card (Sylow 2 H) = 5 ∧
                                  ∀ x : H, orderOf x = 2 →
                                    ∃! R : Sylow 2 H,
                                      x ∈ (R : Subgroup H) := by
                              have hSylow2card4 (R : Sylow 2 H) :
                                  Nat.card R = 4 := by
                                calc
                                  Nat.card R = Nat.card P2 :=
                                    Nat.card_congr (Sylow.equiv R P2).toEquiv
                                  _ = 4 := by
                                    change Nat.card (NZ k) = 4
                                    exact hNZkcard4
                              have hno_order_four :
                                  ∀ x : H, orderOf x ≠ 4 := by
                                intro x hxorder
                                have hxne : x ≠ 1 := by
                                  intro hx
                                  rw [hx, orderOf_one] at hxorder
                                  norm_num at hxorder
                                obtain ⟨A, hxA, _hAunique⟩ :=
                                  huppert_II_8_22_unique_family hFcard H Z
                                    hcyclic hnontrivial hcoprime hmaximal
                                    hrepresentative hdistinct x hxne
                                rcases A with Qp | z
                                · have hxdvd : orderOf x ∣ Nat.card Qp :=
                                    (Qp : Subgroup H).orderOf_dvd_natCard hxA
                                  have hQpcard : Nat.card Qp = 1 := by
                                    calc
                                      Nat.card Qp = Nat.card P :=
                                        Nat.card_congr (Sylow.equiv Qp P).toEquiv
                                      _ = 1 := by simpa using hPcard
                                  rw [hxorder, hQpcard] at hxdvd
                                  norm_num at hxdvd
                                · have hxdvd : orderOf x ∣ Nat.card z.2.1 :=
                                    z.2.1.orderOf_dvd_natCard hxA
                                  obtain ⟨g, hg⟩ := z.2.2
                                  have hzcard :
                                      Nat.card z.2.1 = Nat.card (Z z.1) := by
                                    rw [hg, Subgroup.card_map_of_injective
                                      (MulAut.conj g).injective]
                                  have huniv :
                                      ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
                                    apply
                                      (Finset.card_eq_iff_eq_univ
                                        ({i, j, k} : Finset (Fin 3))).mp
                                    simp [hij, hik, hjk]
                                  have hz_cases : z.1 = i ∨ z.1 = j ∨ z.1 = k := by
                                    have hzmem :
                                        z.1 ∈ ({i, j, k} : Finset (Fin 3)) := by
                                      rw [huniv]
                                      simp
                                    simpa [Finset.mem_insert, Finset.mem_singleton]
                                      using hzmem
                                  rw [hxorder, hzcard] at hxdvd
                                  rcases hz_cases with hzi | hzj | hzk
                                  · rw [hzi, hzi_five] at hxdvd
                                    norm_num at hxdvd
                                  · rw [hzj, hzj_three] at hxdvd
                                    norm_num at hxdvd
                                  · rw [hzk, hzk_two] at hxdvd
                                    norm_num at hxdvd
                              have hsylow2_order_two (R : Sylow 2 H)
                                  {x : H} (hxR : x ∈ (R : Subgroup H))
                                  (hxne : x ≠ 1) : orderOf x = 2 := by
                                have hdvd : orderOf x ∣ 4 := by
                                  simpa [hSylow2card4 R] using
                                    (R : Subgroup H).orderOf_dvd_natCard hxR
                                have hpos : 0 < orderOf x := orderOf_pos x
                                have hne_one : orderOf x ≠ 1 :=
                                  fun h => hxne (orderOf_eq_one_iff.mp h)
                                have hne_four : orderOf x ≠ 4 := hno_order_four x
                                have hle : orderOf x ≤ 4 :=
                                  Nat.le_of_dvd (by norm_num) hdvd
                                interval_cases orderOf x <;> norm_num at *
                              have hinvolution_unique_sylow (x : H)
                                  (hxorder : orderOf x = 2) :
                                  ∃! R : Sylow 2 H, x ∈ (R : Subgroup H) := by
                                have hxne : x ≠ 1 := by
                                  intro hx
                                  rw [hx, orderOf_one] at hxorder
                                  norm_num at hxorder
                                let X : Subgroup H := Subgroup.zpowers x
                                have hXcard : Nat.card X = 2 := by
                                  simpa [X] using
                                    (Nat.card_zpowers x).trans hxorder
                                have hXisP : IsPGroup 2 X :=
                                  IsPGroup.of_card (n := 1) (by simpa using hXcard)
                                obtain ⟨R, hXR⟩ := hXisP.exists_le_sylow
                                have hxR : x ∈ (R : Subgroup H) :=
                                  hXR (by exact Subgroup.mem_zpowers x)
                                have hnormalizerXcard4 :
                                    Nat.card (Subgroup.normalizer (X : Set H)) = 4 := by
                                  obtain ⟨A, hxA, _hAunique⟩ :=
                                    huppert_II_8_22_unique_family hFcard H Z
                                      hcyclic hnontrivial hcoprime hmaximal
                                      hrepresentative hdistinct x hxne
                                  rcases A with Qp | z
                                  · have hxdvd : orderOf x ∣ Nat.card Qp :=
                                      (Qp : Subgroup H).orderOf_dvd_natCard hxA
                                    have hQpcard : Nat.card Qp = 1 := by
                                      calc
                                        Nat.card Qp = Nat.card P :=
                                          Nat.card_congr (Sylow.equiv Qp P).toEquiv
                                        _ = 1 := by simpa using hPcard
                                    rw [hxorder, hQpcard] at hxdvd
                                    norm_num at hxdvd
                                  · have hxdvd : orderOf x ∣ Nat.card z.2.1 :=
                                      z.2.1.orderOf_dvd_natCard hxA
                                    obtain ⟨g, hg⟩ := z.2.2
                                    have hzcard :
                                        Nat.card z.2.1 = Nat.card (Z z.1) := by
                                      rw [hg, Subgroup.card_map_of_injective
                                        (MulAut.conj g).injective]
                                    have huniv :
                                        ({i, j, k} : Finset (Fin 3)) =
                                          Finset.univ := by
                                      apply
                                        (Finset.card_eq_iff_eq_univ
                                          ({i, j, k} : Finset (Fin 3))).mp
                                      simp [hij, hik, hjk]
                                    have hz_cases :
                                        z.1 = i ∨ z.1 = j ∨ z.1 = k := by
                                      have hzmem :
                                          z.1 ∈ ({i, j, k} : Finset (Fin 3)) := by
                                        rw [huniv]
                                        simp
                                      simpa [Finset.mem_insert,
                                        Finset.mem_singleton] using hzmem
                                    rcases hz_cases with hza | hza | hza
                                    · rw [hxorder, hzcard, hza, hzi_five] at hxdvd
                                      norm_num at hxdvd
                                    · rw [hxorder, hzcard, hza, hzj_three] at hxdvd
                                      norm_num at hxdvd
                                    · have hgk :
                                          z.2.1 = (Z k).map
                                            (MulAut.conj g).toMonoidHom := by
                                        simpa [hza] using hg
                                      have hWcard : Nat.card z.2.1 = 2 := by
                                        rw [hzcard, hza, hzk_two]
                                      have hXeqW : X = z.2.1 :=
                                        Subgroup.eq_of_le_of_card_ge (by
                                          exact Subgroup.zpowers_le.2 hxA) (by
                                            rw [hXcard, hWcard])
                                      rw [hXeqW, hgk]
                                      rw [← Subgroup.map_normalizer_eq_of_bijective
                                        (Z k) (MulAut.conj g).bijective,
                                        Subgroup.card_map_of_injective
                                          (MulAut.conj g).injective]
                                      simpa [NZ] using hNZkcard4
                                have hSylow_eq_normalizer (S : Sylow 2 H)
                                    (hxS : x ∈ (S : Subgroup H)) :
                                    (S : Subgroup H) =
                                      Subgroup.normalizer (X : Set H) := by
                                  have hScard : Nat.card S = 2 ^ 2 := by
                                    norm_num [hSylow2card4 S]
                                  let : CommGroup S :=
                                    IsPGroup.commGroupOfCardEqPrimeSq hScard
                                  have hXleS : X ≤ (S : Subgroup H) := by
                                    exact Subgroup.zpowers_le.2 hxS
                                  have hnormal :
                                      (X.subgroupOf (S : Subgroup H)).Normal :=
                                    inferInstance
                                  have hSle :
                                      (S : Subgroup H) ≤
                                        Subgroup.normalizer (X : Set H) :=
                                    (Subgroup.normal_subgroupOf_iff_le_normalizer
                                      hXleS).mp hnormal
                                  exact Subgroup.eq_of_le_of_card_ge hSle (by
                                    rw [hSylow2card4 S, hnormalizerXcard4])
                                refine ⟨R, hxR, ?_⟩
                                intro S hxS
                                apply Sylow.ext
                                exact (hSylow_eq_normalizer S hxS).trans
                                  (hSylow_eq_normalizer R hxR).symm
                              let Zodd : Fin 2 → Subgroup H := ![Z i, Z j]
                              have hunique2 : ∀ x : H, x ≠ 1 →
                                  ∃! A : (Sylow 2 H) ⊕
                                      (Σ a : Fin 2,
                                        {W : Subgroup H // ∃ g : H,
                                          W = (Zodd a).map
                                            (MulAut.conj g).toMonoidHom}),
                                    x ∈ match A with
                                      | Sum.inl R => (R : Subgroup H)
                                      | Sum.inr z => (z.2.1 : Subgroup H) := by
                                intro x hxne
                                obtain ⟨A, hxA, hAunique⟩ :=
                                  huppert_II_8_22_unique_family hFcard H Z
                                    hcyclic hnontrivial hcoprime hmaximal
                                    hrepresentative hdistinct x hxne
                                rcases A with Qp | z
                                · have hxdvd : orderOf x ∣ Nat.card Qp :=
                                    (Qp : Subgroup H).orderOf_dvd_natCard hxA
                                  have hQpcard : Nat.card Qp = 1 := by
                                    calc
                                      Nat.card Qp = Nat.card P :=
                                        Nat.card_congr (Sylow.equiv Qp P).toEquiv
                                      _ = 1 := by simpa using hPcard
                                  have hxorder_one : orderOf x = 1 :=
                                    Nat.eq_one_of_dvd_one (by
                                      simpa [hQpcard] using hxdvd)
                                  exact
                                    (hxne (orderOf_eq_one_iff.mp hxorder_one)).elim
                                · obtain ⟨g, hg⟩ := z.2.2
                                  have hzcard :
                                      Nat.card z.2.1 = Nat.card (Z z.1) := by
                                    rw [hg, Subgroup.card_map_of_injective
                                      (MulAut.conj g).injective]
                                  have huniv :
                                      ({i, j, k} : Finset (Fin 3)) =
                                        Finset.univ := by
                                    apply
                                      (Finset.card_eq_iff_eq_univ
                                        ({i, j, k} : Finset (Fin 3))).mp
                                    simp [hij, hik, hjk]
                                  have hz_cases :
                                      z.1 = i ∨ z.1 = j ∨ z.1 = k := by
                                    have hzmem :
                                        z.1 ∈ ({i, j, k} : Finset (Fin 3)) := by
                                      rw [huniv]
                                      simp
                                    simpa [Finset.mem_insert,
                                      Finset.mem_singleton] using hzmem
                                  rcases hz_cases with hza | hza | hza
                                  · let W0 :
                                        {W : Subgroup H // ∃ g : H,
                                          W = (![Z i, Z j] 0).map
                                            (MulAut.conj g).toMonoidHom} :=
                                      ⟨z.2.1, by simpa [hza] using z.2.2⟩
                                    refine ⟨Sum.inr ⟨0, W0⟩, hxA, ?_⟩
                                    intro B hxB
                                    rcases B with R | ⟨b, V⟩
                                    · have hxorder : orderOf x = 2 :=
                                        hsylow2_order_two R hxB hxne
                                      have hxdvd :
                                          orderOf x ∣ Nat.card z.2.1 :=
                                        z.2.1.orderOf_dvd_natCard hxA
                                      rw [hxorder, hzcard, hza, hzi_five]
                                        at hxdvd
                                      norm_num at hxdvd
                                    · fin_cases b
                                      · let V0 :
                                            {W : Subgroup H // ∃ g : H,
                                              W = (Z i).map
                                                (MulAut.conj g).toMonoidHom} :=
                                          ⟨V.1, by simpa [Zodd] using V.2⟩
                                        have heq :=
                                          hAunique (Sum.inr ⟨i, V0⟩) hxB
                                        cases heq
                                        rfl
                                      · let V1 :
                                            {W : Subgroup H // ∃ g : H,
                                              W = (Z j).map
                                                (MulAut.conj g).toMonoidHom} :=
                                          ⟨V.1, by simpa [Zodd] using V.2⟩
                                        have heq :=
                                          hAunique (Sum.inr ⟨j, V1⟩) hxB
                                        have hjza : j = z.1 :=
                                          congrArg (fun C => match C with
                                            | Sum.inl _ => i
                                            | Sum.inr w => w.1) heq
                                        have hij' : j = i := hjza.trans hza
                                        exact (hij hij'.symm).elim
                                  · let W1 :
                                        {W : Subgroup H // ∃ g : H,
                                          W = (![Z i, Z j] 1).map
                                            (MulAut.conj g).toMonoidHom} :=
                                      ⟨z.2.1, by simpa [hza] using z.2.2⟩
                                    refine ⟨Sum.inr ⟨1, W1⟩, hxA, ?_⟩
                                    intro B hxB
                                    rcases B with R | ⟨b, V⟩
                                    · have hxorder : orderOf x = 2 :=
                                        hsylow2_order_two R hxB hxne
                                      have hxdvd :
                                          orderOf x ∣ Nat.card z.2.1 :=
                                        z.2.1.orderOf_dvd_natCard hxA
                                      rw [hxorder, hzcard, hza, hzj_three]
                                        at hxdvd
                                      norm_num at hxdvd
                                    · fin_cases b
                                      · let V0 :
                                            {W : Subgroup H // ∃ g : H,
                                              W = (Z i).map
                                                (MulAut.conj g).toMonoidHom} :=
                                          ⟨V.1, by simpa [Zodd] using V.2⟩
                                        have heq :=
                                          hAunique (Sum.inr ⟨i, V0⟩) hxB
                                        have hiza : i = z.1 :=
                                          congrArg (fun C => match C with
                                            | Sum.inl _ => j
                                            | Sum.inr w => w.1) heq
                                        have hji' : i = j := hiza.trans hza
                                        exact (hij hji').elim
                                      · let V1 :
                                            {W : Subgroup H // ∃ g : H,
                                              W = (Z j).map
                                                (MulAut.conj g).toMonoidHom} :=
                                          ⟨V.1, by simpa [Zodd] using V.2⟩
                                        have heq :=
                                          hAunique (Sum.inr ⟨j, V1⟩) hxB
                                        cases heq
                                        rfl
                                  · have hxdvd :
                                        orderOf x ∣ Nat.card z.2.1 :=
                                      z.2.1.orderOf_dvd_natCard hxA
                                    have hxorder : orderOf x = 2 := by
                                      have hpos : 0 < orderOf x := orderOf_pos x
                                      have hne_one : orderOf x ≠ 1 :=
                                        fun h => hxne (orderOf_eq_one_iff.mp h)
                                      have hdvd2 : orderOf x ∣ 2 := by
                                        simpa [hzcard, hza, hzk_two] using hxdvd
                                      have hle : orderOf x ≤ 2 :=
                                        Nat.le_of_dvd (by norm_num) hdvd2
                                      omega
                                    obtain ⟨R, hxR, hRunique⟩ :=
                                      hinvolution_unique_sylow x hxorder
                                    refine ⟨Sum.inl R, hxR, ?_⟩
                                    intro B hxB
                                    rcases B with S | ⟨b, V⟩
                                    · exact congrArg Sum.inl (hRunique S hxB)
                                    · fin_cases b
                                      · have hxdvdV :
                                            orderOf x ∣ Nat.card V.1 :=
                                          V.1.orderOf_dvd_natCard hxB
                                        obtain ⟨a, ha⟩ := V.2
                                        have hVcard :
                                            Nat.card V.1 = Nat.card (Z i) := by
                                          rw [ha, Subgroup.card_map_of_injective
                                            (MulAut.conj a).injective]
                                          simp [Zodd]
                                        rw [hxorder, hVcard, hzi_five] at hxdvdV
                                        norm_num at hxdvdV
                                      · have hxdvdV :
                                            orderOf x ∣ Nat.card V.1 :=
                                          V.1.orderOf_dvd_natCard hxB
                                        obtain ⟨a, ha⟩ := V.2
                                        have hVcard :
                                            Nat.card V.1 = Nat.card (Z j) := by
                                          rw [ha, Subgroup.card_map_of_injective
                                            (MulAut.conj a).injective]
                                          simp [Zodd]
                                        rw [hxorder, hVcard, hzj_three] at hxdvdV
                                        norm_num at hxdvdV
                              have hP2card : Nat.card P2 = 2 ^ 2 := by
                                change Nat.card (NZ k) = 2 ^ 2
                                norm_num [hNZkcard4]
                              have hcount2 :
                                  Nat.card H =
                                    1 + (2 ^ 2 - 1) *
                                        (Subgroup.normalizer (P2 : Set H)).index +
                                      ∑ a, (Nat.card (Zodd a) - 1) *
                                        (Subgroup.normalizer
                                          (Zodd a : Set H)).index := by
                                apply
                                  huppert_II_8_22_partition_count_of_unique_family
                                    P2 hP2card Zodd
                                intro x hx
                                convert hunique2 x hx using 1
                                funext A
                                rcases A with R | z <;> rfl
                              have hP2normalizer_index :
                                  (Subgroup.normalizer (P2 : Set H)).index =
                                    Nat.card (Sylow 2 H) :=
                                P2.card_eq_index_normalizer.symm
                              rw [hP2normalizer_index] at hcount2
                              simp [Zodd, Fin.sum_univ_two, NZ, hHcard60,
                                hzi_five, hzj_three, hindices_five.1,
                                hindices_five.2.1] at hcount2
                              constructor
                              · omega
                              · exact hinvolution_unique_sylow
                            have hSylow2card5 : Nat.card (Sylow 2 H) = 5 :=
                              hSylow2_data.1
                            have hinvolution_unique_sylow :
                                ∀ x : H, orderOf x = 2 →
                                  ∃! R : Sylow 2 H,
                                    x ∈ (R : Subgroup H) :=
                              hSylow2_data.2
                            let Ω2 := Sylow 2 H
                            let := Fintype.ofFinite Ω2
                            have hΩ2card : Fintype.card Ω2 = 5 := by
                              simpa [Ω2, Nat.card_eq_fintype_card] using hSylow2card5
                            let act2 := MulAction.toPermHom H Ω2
                            have hact2_inj : Function.Injective act2 := by
                              rw [← MonoidHom.ker_eq_bot_iff]
                              have hker_le_normalizer (R : Sylow 2 H) :
                                  act2.ker ≤
                                    Subgroup.normalizer (R : Set H) := by
                                intro x hx
                                have hxperm : act2 x = 1 := hx
                                have hxfix : x • R = R := by
                                  have h := DFunLike.congr_fun hxperm R
                                  simpa [act2] using h
                                exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
                              have hnormalizer_card_twelve :
                                  Nat.card
                                      (Subgroup.normalizer (P2 : Set H)) = 12 := by
                                have hP2index :
                                    (Subgroup.normalizer (P2 : Set H)).index = 5 := by
                                  calc
                                    (Subgroup.normalizer (P2 : Set H)).index =
                                        Nat.card (Sylow 2 H) :=
                                      P2.card_eq_index_normalizer.symm
                                    _ = 5 := hSylow2card5
                                have hmul :=
                                  (Subgroup.normalizer
                                    (P2 : Set H)).card_mul_index
                                rw [hP2index, hHcard60] at hmul
                                omega
                              have hker_card_dvd_twelve :
                                  Nat.card act2.ker ∣ 12 := by
                                simpa [hnormalizer_card_twelve] using
                                  Subgroup.card_dvd_of_le
                                    (hker_le_normalizer P2)
                              have hker_has_no_involution :
                                  ∀ x : act2.ker, orderOf x ≠ 2 := by
                                intro x hxorder
                                have hxHorder : orderOf (x : H) = 2 :=
                                  (Subgroup.orderOf_coe x).trans hxorder
                                obtain ⟨R, hxR, hRunique⟩ :=
                                  hinvolution_unique_sylow (x : H) hxHorder
                                obtain ⟨S, hSR⟩ :=
                                  Fintype.exists_ne_of_one_lt_card
                                    (by omega : 1 < Fintype.card Ω2) R
                                let X : Subgroup H :=
                                  Subgroup.zpowers (x : H)
                                have hXcard : Nat.card X = 2 := by
                                  simpa [X] using
                                    (Nat.card_zpowers (x : H)).trans hxHorder
                                have hXisP : IsPGroup 2 X :=
                                  IsPGroup.of_card (n := 1) (by
                                    simpa using hXcard)
                                have hXnormalizesS :
                                    X ≤ Subgroup.normalizer (S : Set H) := by
                                  exact Subgroup.zpowers_le.2
                                    (hker_le_normalizer S x.2)
                                have hsupP :
                                    IsPGroup 2
                                      (X ⊔ (S : Subgroup H) : Subgroup H) :=
                                  hXisP.to_sup_of_normal_right'
                                    S.isPGroup' hXnormalizesS
                                have hsup_eq :
                                    X ⊔ (S : Subgroup H) = S :=
                                  S.is_maximal' hsupP le_sup_right
                                have hxS : (x : H) ∈ (S : Subgroup H) := by
                                  have hxjoin :
                                      (x : H) ∈ X ⊔ (S : Subgroup H) :=
                                    (show X ≤ X ⊔ (S : Subgroup H) from
                                      le_sup_left) (by
                                        exact Subgroup.mem_zpowers (x : H))
                                  rw [hsup_eq] at hxjoin
                                  exact hxjoin
                                exact hSR (hRunique S hxS)
                              have htwo_not_dvd_ker :
                                  ¬ 2 ∣ Nat.card act2.ker := by
                                intro htwo
                                obtain ⟨x, hxorder⟩ :=
                                  exists_prime_orderOf_dvd_card' 2 htwo
                                exact hker_has_no_involution x hxorder
                              have hker_card_cases :
                                  Nat.card act2.ker = 1 ∨
                                    Nat.card act2.ker = 3 := by
                                have hpos : 0 < Nat.card act2.ker := Nat.card_pos
                                have hle : Nat.card act2.ker ≤ 12 :=
                                  Nat.le_of_dvd (by norm_num)
                                    hker_card_dvd_twelve
                                interval_cases h : Nat.card act2.ker
                                · omega
                                · exfalso
                                  apply htwo_not_dvd_ker
                                  norm_num [h]
                                · omega
                                · exfalso
                                  apply htwo_not_dvd_ker
                                  norm_num [h]
                                · norm_num [h] at hker_card_dvd_twelve
                                · exfalso
                                  apply htwo_not_dvd_ker
                                  norm_num [h]
                                · norm_num [h] at hker_card_dvd_twelve
                                · exfalso
                                  apply htwo_not_dvd_ker
                                  norm_num [h]
                                · norm_num [h] at hker_card_dvd_twelve
                                · exfalso
                                  apply htwo_not_dvd_ker
                                  norm_num [h]
                                · norm_num [h] at hker_card_dvd_twelve
                                · exfalso
                                  apply htwo_not_dvd_ker
                                  norm_num [h]
                              rcases hker_card_cases with hker_one | hker_three
                              · exact Subgroup.card_eq_one.mp hker_one
                              · have hSylow3card10 :
                                    Nat.card (Sylow 3 H) = 10 := by
                                  let : Fact (Nat.Prime 3) := ⟨by decide⟩
                                  have hZjIndex20 : (Z j).index = 20 := by
                                    have hmul := (Z j).card_mul_index
                                    rw [hzj_three, hHcard60] at hmul
                                    omega
                                  let hZjP : IsPGroup 3 (Z j) :=
                                    IsPGroup.of_card (n := 1) (by
                                      simpa using hzj_three)
                                  let Q3 : Sylow 3 H := hZjP.toSylow (by
                                    rw [hZjIndex20]
                                    norm_num)
                                  calc
                                    Nat.card (Sylow 3 H) =
                                        (Subgroup.normalizer
                                          (Q3 : Set H)).index :=
                                      Q3.card_eq_index_normalizer
                                    _ = (NZ j).index := by rfl
                                    _ = 10 := hindices_five.2.1
                                have hker_is_sylow_three :
                                    ∃ R : Sylow 3 H,
                                      (R : Subgroup H) = act2.ker := by
                                  let : Fact (Nat.Prime 3) := ⟨by decide⟩
                                  have hkerP : IsPGroup 3 act2.ker :=
                                    IsPGroup.of_card (n := 1) (by
                                      simpa using hker_three)
                                  have hkerIndex20 : act2.ker.index = 20 := by
                                    have hmul := act2.ker.card_mul_index
                                    rw [hker_three, hHcard60] at hmul
                                    omega
                                  let R3 : Sylow 3 H := hkerP.toSylow (by
                                    rw [hkerIndex20]
                                    norm_num)
                                  exact ⟨R3, rfl⟩
                                obtain ⟨R3, hR3⟩ := hker_is_sylow_three
                                have hR3normal : (R3 : Subgroup H).Normal := by
                                  rw [hR3]
                                  exact inferInstance
                                let : Unique (Sylow 3 H) :=
                                  Sylow.unique_of_normal R3 hR3normal
                                have hSylow3card1 :
                                    Nat.card (Sylow 3 H) = 1 := Nat.card_unique
                                omega
                            let eΩ2 : Ω2 ≃ Fin 5 :=
                              Fintype.equivFinOfCardEq hΩ2card
                            let actFin2 : H →* Equiv.Perm (Fin 5) :=
                              (Equiv.permCongrHom eΩ2).toMonoidHom.comp act2
                            have hactFin2_inj : Function.Injective actFin2 := by
                              intro x y hxy
                              apply hact2_inj
                              apply (Equiv.permCongrHom eΩ2).injective
                              simpa [actFin2] using hxy
                            let K2 : Subgroup (Equiv.Perm (Fin 5)) := actFin2.range
                            have hrange2_inj :
                                Function.Injective actFin2.rangeRestrict := by
                              intro x y hxy
                              exact hactFin2_inj (congrArg Subtype.val hxy)
                            let eRange2 : H ≃* K2 :=
                              MulEquiv.ofBijective actFin2.rangeRestrict
                                ⟨hrange2_inj,
                                  MonoidHom.rangeRestrict_surjective actFin2⟩
                            have hK2card : Nat.card K2 = 60 := by
                              calc
                                Nat.card K2 = Nat.card H :=
                                  (Nat.card_congr eRange2.toEquiv).symm
                                _ = 60 := hHcard60
                            have hperm5card :
                                Nat.card (Equiv.Perm (Fin 5)) = 120 := by
                              norm_num [Fintype.card_perm, Nat.factorial]
                            have hK2index : K2.index = 2 := by
                              have hmul := K2.index_mul_card
                              rw [hK2card, hperm5card] at hmul
                              omega
                            have hK2alt : K2 = alternatingGroup (Fin 5) :=
                              Equiv.Perm.eq_alternatingGroup_of_index_eq_two hK2index
                            exact ⟨eRange2.trans (MulEquiv.subgroupCongr hK2alt)⟩
                          exact hA5_via_sylow_two
                      exact Or.inr hexceptional
                  exact hclassification
                by_cases h01 : Nat.card (Z 0) ≤ Nat.card (Z 1)
                · by_cases h12 : Nat.card (Z 1) ≤ Nat.card (Z 2)
                  · rcases hordered 2 1 0 (by decide) (by decide) (by decide)
                        h12 h01 with hdih | hS4 | hA5
                    · exact Or.inr (Or.inl hdih)
                    · exact Or.inr (Or.inr (Or.inr (Or.inl hS4)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr hA5)))
                  · by_cases h02 : Nat.card (Z 0) ≤ Nat.card (Z 2)
                    · rcases hordered 1 2 0 (by decide) (by decide) (by decide)
                          (by omega) h02 with hdih | hS4 | hA5
                      · exact Or.inr (Or.inl hdih)
                      · exact Or.inr (Or.inr (Or.inr (Or.inl hS4)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr hA5)))
                    · rcases hordered 1 0 2 (by decide) (by decide) (by decide)
                          h01 (by omega) with hdih | hS4 | hA5
                      · exact Or.inr (Or.inl hdih)
                      · exact Or.inr (Or.inr (Or.inr (Or.inl hS4)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr hA5)))
                · by_cases h02 : Nat.card (Z 0) ≤ Nat.card (Z 2)
                  · rcases hordered 2 0 1 (by decide) (by decide) (by decide)
                        h02 (by omega) with hdih | hS4 | hA5
                    · exact Or.inr (Or.inl hdih)
                    · exact Or.inr (Or.inr (Or.inr (Or.inl hS4)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr hA5)))
                  · by_cases h12 : Nat.card (Z 1) ≤ Nat.card (Z 2)
                    · rcases hordered 0 2 1 (by decide) (by decide) (by decide)
                          (by omega) h12 with hdih | hS4 | hA5
                      · exact Or.inr (Or.inl hdih)
                      · exact Or.inr (Or.inr (Or.inr (Or.inl hS4)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr hA5)))
                    · rcases hordered 0 1 2 (by decide) (by decide) (by decide)
                          (by omega) (by omega) with hdih | hS4 | hA5
                      · exact Or.inr (Or.inl hdih)
                      · exact Or.inr (Or.inr (Or.inr (Or.inl hS4)))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr hA5)))
              exact h824_three_shape
          exact h824_two_or_three_shape
      exact h824_positive_shape
  have h824_A4_restriction
      (hA4 : Nonempty (H ≃* alternatingGroup (Fin 4))) :
      p ≠ 2 ∨ Even f := by
    left
    intro hp2
    subst p
    apply hp_not_dvd_card_H
    have hc := Nat.card_congr hA4.some.toEquiv
    have hA4card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup]
      norm_num [Nat.factorial]
    rw [hc, hA4card]
    norm_num
  have h824_S4_restriction
      (hS4 : Nonempty (H ≃* Equiv.Perm (Fin 4))) :
      16 ∣ p ^ (2 * f) - 1 := by
    have hS4_p_ne_two : p ≠ 2 := by
      intro hp2
      subst p
      apply hp_not_dvd_card_H
      have hHcard : Nat.card H = 24 := by
        calc
          Nat.card H = Nat.card (Equiv.Perm (Fin 4)) :=
            Nat.card_congr hS4.some.toEquiv
          _ = 24 := by norm_num [Fintype.card_perm, Nat.factorial]
      rw [hHcard]
      norm_num
    have hS4_cycle_four : ∃ x : H, orderOf x = 4 := by
      refine ⟨hS4.some.symm (Fin.cycleRange (3 : Fin 4)), ?_⟩
      rw [hS4.some.symm.orderOf_eq]
      rw [← Equiv.Perm.lcm_cycleType,
        Fin.cycleType_cycleRange (by decide : (3 : Fin 4) ≠ 0)]
      norm_num
    have hS4_cycle_four_family :
        ∃ a : Fin r, 4 ∣ Nat.card (Z a) := by
      obtain ⟨x, hxorder⟩ := hS4_cycle_four
      have hxne : x ≠ 1 := by
        intro hx
        rw [hx, orderOf_one] at hxorder
        norm_num at hxorder
      obtain ⟨A, hxA, _hAunique⟩ :=
        huppert_II_8_22_unique_family hFcard H Z
          hcyclic hnontrivial hcoprime hmaximal
          hrepresentative hdistinct x hxne
      rcases A with Qp | z
      · have hxdvd : orderOf x ∣ Nat.card Qp :=
          (Qp : Subgroup H).orderOf_dvd_natCard hxA
        have hQpcard : Nat.card Qp = 1 := by
          calc
            Nat.card Qp = Nat.card P :=
              Nat.card_congr (Sylow.equiv Qp P).toEquiv
            _ = 1 := by simpa using hPcard
        rw [hxorder, hQpcard] at hxdvd
        norm_num at hxdvd
      · have hxdvd : orderOf x ∣ Nat.card z.2.1 :=
          z.2.1.orderOf_dvd_natCard hxA
        obtain ⟨g, hg⟩ := z.2.2
        have hzcard : Nat.card z.2.1 = Nat.card (Z z.1) := by
          rw [hg, Subgroup.card_map_of_injective
            (MulAut.conj g).injective]
        refine ⟨z.1, ?_⟩
        simpa [hxorder, hzcard] using hxdvd
    have hS4_four_torus :
        4 ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∨
          4 ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 := by
      obtain ⟨a, ha⟩ := hS4_cycle_four_family
      rcases hdivides a with hsplit | hnonsplit
      · exact Or.inl (dvd_trans ha hsplit)
      · exact Or.inr (dvd_trans ha hnonsplit)
    have hS4_q_odd : Odd (Nat.card F) := by
      rw [hFcard]
      exact ((Fact.out : p.Prime).odd_of_ne_two hS4_p_ne_two).pow
    have hS4_two_dvd_sub : 2 ∣ Nat.card F - 1 := by
      rcases hS4_q_odd with ⟨k, hk⟩
      use k
      omega
    have hS4_two_dvd_add : 2 ∣ Nat.card F + 1 := by
      exact hS4_q_odd.add_one.two_dvd
    have hS4_gcd_two : Nat.gcd (Nat.card F - 1) 2 = 2 := by
      exact Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
        (Nat.dvd_gcd hS4_two_dvd_sub (dvd_refl 2))
    have hS4_eight_torus :
        8 ∣ Nat.card F - 1 ∨ 8 ∣ Nat.card F + 1 := by
      rw [hS4_gcd_two] at hS4_four_torus
      rcases hS4_four_torus with hminus | hplus
      · left
        obtain ⟨a, ha⟩ := hminus
        use a
        calc
          Nat.card F - 1 = (Nat.card F - 1) / 2 * 2 :=
            (Nat.div_mul_cancel hS4_two_dvd_sub).symm
          _ = (4 * a) * 2 := by rw [ha]
          _ = 8 * a := by ring
      · right
        obtain ⟨a, ha⟩ := hplus
        use a
        calc
          Nat.card F + 1 = (Nat.card F + 1) / 2 * 2 :=
            (Nat.div_mul_cancel hS4_two_dvd_add).symm
          _ = (4 * a) * 2 := by rw [ha]
          _ = 8 * a := by ring
    have hS4_sixteen_q_sq_sub_one :
        16 ∣ Nat.card F ^ 2 - 1 := by
      have hfactor :
          Nat.card F ^ 2 - 1 =
            (Nat.card F - 1) * (Nat.card F + 1) := by
        simpa [mul_comm] using Nat.sq_sub_sq (Nat.card F) 1
      rw [hfactor]
      rcases hS4_eight_torus with hminus | hplus
      · have hmul := Nat.mul_dvd_mul hminus hS4_two_dvd_add
        norm_num at hmul
        exact hmul
      · have hmul := Nat.mul_dvd_mul hS4_two_dvd_sub hplus
        norm_num at hmul
        exact hmul
    rw [hFcard, ← pow_mul] at hS4_sixteen_q_sq_sub_one
    simpa [mul_comm] using hS4_sixteen_q_sq_sub_one
  have h824_A5_restriction
      (hA5 : Nonempty (H ≃* alternatingGroup (Fin 5))) :
      p = 5 ∨ 5 ∣ p ^ (2 * f) - 1 := by
    have hA5_cycle_five : ∃ x : H, orderOf x = 5 := by
      let y : alternatingGroup (Fin 5) :=
        ⟨Fin.cycleRange (4 : Fin 5), by
          rw [Equiv.Perm.mem_alternatingGroup, Fin.sign_cycleRange]
          decide⟩
      refine ⟨hA5.some.symm y, ?_⟩
      rw [hA5.some.symm.orderOf_eq, ← Subgroup.orderOf_coe y]
      change orderOf (Fin.cycleRange (4 : Fin 5)) = 5
      rw [← Equiv.Perm.lcm_cycleType,
        Fin.cycleType_cycleRange (by decide : (4 : Fin 5) ≠ 0)]
      norm_num
    have hA5_cycle_five_family :
        ∃ a : Fin r, 5 ∣ Nat.card (Z a) := by
      obtain ⟨x, hxorder⟩ := hA5_cycle_five
      have hxne : x ≠ 1 := by
        intro hx
        rw [hx, orderOf_one] at hxorder
        norm_num at hxorder
      obtain ⟨A, hxA, _hAunique⟩ :=
        huppert_II_8_22_unique_family hFcard H Z
          hcyclic hnontrivial hcoprime hmaximal
          hrepresentative hdistinct x hxne
      rcases A with Qp | z
      · have hxdvd : orderOf x ∣ Nat.card Qp :=
          (Qp : Subgroup H).orderOf_dvd_natCard hxA
        have hQpcard : Nat.card Qp = 1 := by
          calc
            Nat.card Qp = Nat.card P :=
              Nat.card_congr (Sylow.equiv Qp P).toEquiv
            _ = 1 := by simpa using hPcard
        rw [hxorder, hQpcard] at hxdvd
        norm_num at hxdvd
      · have hxdvd : orderOf x ∣ Nat.card z.2.1 :=
          z.2.1.orderOf_dvd_natCard hxA
        obtain ⟨g, hg⟩ := z.2.2
        have hzcard : Nat.card z.2.1 = Nat.card (Z z.1) := by
          rw [hg, Subgroup.card_map_of_injective
            (MulAut.conj g).injective]
        refine ⟨z.1, ?_⟩
        simpa [hxorder, hzcard] using hxdvd
    have hA5_five_torus_quotient :
        5 ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∨
          5 ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2 := by
      obtain ⟨a, ha⟩ := hA5_cycle_five_family
      rcases hdivides a with hsplit | hnonsplit
      · exact Or.inl (dvd_trans ha hsplit)
      · exact Or.inr (dvd_trans ha hnonsplit)
    have hA5_five_torus_factor :
        5 ∣ Nat.card F - 1 ∨ 5 ∣ Nat.card F + 1 := by
      have hq : 1 ≤ Nat.card F :=
        (Finite.one_lt_card (α := F)).le
      have hdvd_sub : Nat.gcd (Nat.card F - 1) 2 ∣ Nat.card F - 1 :=
        Nat.gcd_dvd_left _ _
      have hdvd_two : Nat.gcd (Nat.card F - 1) 2 ∣ 2 :=
        Nat.gcd_dvd_right _ _
      have hdvd_add : Nat.gcd (Nat.card F - 1) 2 ∣ Nat.card F + 1 := by
        have h := Nat.dvd_add hdvd_sub hdvd_two
        convert h using 1
        all_goals omega
      rcases hA5_five_torus_quotient with hminus | hplus
      · exact Or.inl
          (dvd_trans hminus (Nat.div_dvd_of_dvd hdvd_sub))
      · exact Or.inr
          (dvd_trans hplus (Nat.div_dvd_of_dvd hdvd_add))
    have hA5_five_q_sq_sub_one :
        5 ∣ Nat.card F ^ 2 - 1 := by
      have hfactor :
          Nat.card F ^ 2 - 1 =
            (Nat.card F - 1) * (Nat.card F + 1) := by
        simpa [mul_comm] using Nat.sq_sub_sq (Nat.card F) 1
      rw [hfactor]
      rcases hA5_five_torus_factor with hminus | hplus
      · exact dvd_mul_of_dvd_left hminus _
      · exact dvd_mul_of_dvd_right hplus _
    right
    rw [hFcard, ← pow_mul] at hA5_five_q_sq_sub_one
    simpa [mul_comm] using hA5_five_q_sq_sub_one
  rcases h824_shape with hcyc | hdih | hA4 | hS4 | hA5
  · exact Or.inl hcyc
  · exact Or.inr (Or.inl hdih)
  · exact Or.inr (Or.inr (Or.inl ⟨h824_A4_restriction hA4, hA4⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h824_S4_restriction hS4, hS4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h824_A5_restriction hA5, hA5⟩)))

/-- Huppert II.4.7, in the degree-six, order-sixty case used by II.8.25:
a faithful primitive permutation group of degree six and order sixty is `A5`. -/
theorem huppert_II_4_7_primitive_degree_six_order_sixty
    {G Ω : Type u} [Group G] [Finite G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω]
    (hprimitive : MulAction.IsPreprimitive G Ω)
    (hΩcard : Nat.card Ω = 6) (hGcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fintype Ω := Fintype.ofFinite Ω
  have : MulAction.IsPreprimitive G Ω := hprimitive
  have hΩfcard : Fintype.card Ω = 6 := by
    simpa [Nat.card_eq_fintype_card] using hΩcard
  let : Nonempty Ω := Fintype.card_pos_iff.mp (by rw [hΩfcard]; norm_num)
  have hnormal_transitive
      (N : Subgroup G) [N.Normal] (hN_ne_bot : N ≠ ⊥) :
      MulAction.IsPretransitive N Ω := by
    apply MulAction.IsQuasiPreprimitive.isPretransitive_of_normal
    intro hfixed
    apply hN_ne_bot
    apply le_antisymm
    · intro g hg
      have hg_one : g = 1 :=
        (faithfulSMul_iff.mp (inferInstance : FaithfulSMul G Ω)) g fun x =>
          (show x ∈ MulAction.fixedPoints N Ω by simp [hfixed]) ⟨g, hg⟩
      simp [hg_one]
    · exact bot_le
  have hnormal_card_dvd_six
      (N : Subgroup G) [N.Normal] (hN_ne_bot : N ≠ ⊥) :
      6 ∣ Nat.card N := by
    let : MulAction.IsPretransitive N Ω := hnormal_transitive N hN_ne_bot
    let a : Ω := Classical.arbitrary Ω
    have hdiv := (MulAction.stabilizer N a).index_dvd_card
    rw [MulAction.index_stabilizer_of_transitive, hΩcard] at hdiv
    exact hdiv
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hfac60_two : (Nat.factorization 60) 2 = 2 := by
    have hle : 2 ≤ (Nat.factorization 60) 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp
        (by norm_num)
    have hnle : ¬ 3 ≤ (Nat.factorization 60) 2 := by
      intro h
      have hdvd :=
        (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mpr h
      norm_num at hdvd
    omega
  have hPcard : Nat.card P = 4 := by
    rw [P.card_eq_multiplicity, hGcard]
    rw [hfac60_two]
    norm_num
  have hPindex : P.index = 15 := by
    have hmul := P.card_mul_index
    rw [hPcard, hGcard] at hmul
    omega
  have hSylow2_dvd : Nat.card (Sylow 2 G) ∣ 15 := by
    simpa [hPindex] using P.card_dvd_index
  have hSylow2_not_even : ¬ 2 ∣ Nat.card (Sylow 2 G) :=
    not_dvd_card_sylow 2 G
  have hSylow2_cases :
      Nat.card (Sylow 2 G) = 1 ∨
        Nat.card (Sylow 2 G) = 3 ∨
        Nat.card (Sylow 2 G) = 5 ∨
        Nat.card (Sylow 2 G) = 15 := by
    have hpos : 0 < Nat.card (Sylow 2 G) := Nat.card_pos
    have hle : Nat.card (Sylow 2 G) ≤ 15 :=
      Nat.le_of_dvd (by norm_num) hSylow2_dvd
    interval_cases h : Nat.card (Sylow 2 G) <;> norm_num [h] at *
  have hSylow2card5 : Nat.card (Sylow 2 G) = 5 := by
    rcases hSylow2_cases with hcard1 | hcard3 | hcard5 | hcard15
    · have : Subsingleton (Sylow 2 G) :=
        (Nat.card_eq_one_iff_unique.mp hcard1).1
      let : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
      have hP_ne_bot : (P : Subgroup G) ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hPcard]
        norm_num
      have hdiv := hnormal_card_dvd_six (P : Subgroup G) hP_ne_bot
      rw [hPcard] at hdiv
      norm_num at hdiv
    · let act3 := MulAction.toPermHom G (Sylow 2 G)
      have hker_le_normalizer (Q : Sylow 2 G) :
          act3.ker ≤
            Subgroup.normalizer (Q : Set G) := by
        intro x hx
        have hxperm : act3 x = 1 := hx
        have hxfix : x • Q = Q := by
          have h := DFunLike.congr_fun hxperm Q
          simpa [act3] using h
        exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
      have hnormalizer_card_twenty :
          Nat.card (Subgroup.normalizer (P : Set G)) = 20 := by
        have hindex :
            (Subgroup.normalizer (P : Set G)).index = 3 := by
          calc
            (Subgroup.normalizer (P : Set G)).index =
                Nat.card (Sylow 2 G) := P.card_eq_index_normalizer.symm
            _ = 3 := hcard3
        have hmul :=
          (Subgroup.normalizer (P : Set G)).card_mul_index
        rw [hindex, hGcard] at hmul
        omega
      have hker_card_dvd_twenty : Nat.card act3.ker ∣ 20 := by
        have hcard := Subgroup.card_dvd_of_le (hker_le_normalizer P)
        rw [hnormalizer_card_twenty] at hcard
        exact hcard
      have hker_bot : act3.ker = ⊥ := by
        by_contra hker
        have hdiv6 := hnormal_card_dvd_six act3.ker hker
        have : 6 ∣ 20 := dvd_trans hdiv6 hker_card_dvd_twenty
        norm_num at this
      have hact3_inj : Function.Injective act3 := by
        rw [← MonoidHom.ker_eq_bot_iff]
        exact hker_bot
      let : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
      have hSylow2fcard : Fintype.card (Sylow 2 G) = 3 := by
        simpa [Nat.card_eq_fintype_card] using hcard3
      have hcard_le := Nat.card_le_card_of_injective act3 hact3_inj
      have hperm_card : Nat.card (Equiv.Perm (Sylow 2 G)) = 6 := by
        rw [Nat.card_eq_fintype_card]
        simp [Fintype.card_perm, hSylow2fcard, Nat.factorial]
      rw [hGcard, hperm_card] at hcard_le
      omega
    · exact hcard5
    · have hnormalizer_card_four :
          Nat.card (Subgroup.normalizer (P : Set G)) = 4 := by
        have hindex :
            (Subgroup.normalizer (P : Set G)).index = 15 := by
          calc
            (Subgroup.normalizer (P : Set G)).index =
                Nat.card (Sylow 2 G) := P.card_eq_index_normalizer.symm
            _ = 15 := hcard15
        have hmul :=
          (Subgroup.normalizer (P : Set G)).card_mul_index
        rw [hindex, hGcard] at hmul
        omega
      have hnormalizer_eq :
          Subgroup.normalizer (P : Set G) =
            (P : Subgroup G) := by
        symm
        apply Subgroup.eq_of_le_of_card_ge
          (show (P : Subgroup G) ≤ Subgroup.normalizer (P : Set G) from
            Subgroup.le_normalizer)
        rw [hnormalizer_card_four, hPcard]
      have hnormalizer_le_centralizer :
          Subgroup.normalizer (P : Set G) ≤
            Subgroup.centralizer (P : Set G) := by
        rw [hnormalizer_eq]
        intro x hx
        rw [Subgroup.mem_centralizer_iff]
        intro y hy
        let xP : P := ⟨x, hx⟩
        let yP : P := ⟨y, hy⟩
        let : IsMulCommutative P :=
          IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) (by
            calc
              Nat.card P = 4 := by simpa only [P.coe_coe] using hPcard
              _ = 2 ^ 2 := by norm_num)
        exact congrArg Subtype.val
          ((@IsMulCommutative.is_comm P _ inferInstance).comm yP xP)
      let K : Subgroup G :=
        (MonoidHom.transferSylow P hnormalizer_le_centralizer).ker
      let : K.Normal := inferInstance
      have hcomp : K.IsComplement' P := by
        exact MonoidHom.ker_transferSylow_isComplement'
          P hnormalizer_le_centralizer
      have hKcard : Nat.card K = 15 := by
        have hmul := hcomp.card_mul_card
        rw [hPcard, hGcard] at hmul
        omega
      have hK_ne_bot : K ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hKcard]
        norm_num
      have hdiv := hnormal_card_dvd_six K hK_ne_bot
      rw [hKcard] at hdiv
      norm_num at hdiv
  let act2 := MulAction.toPermHom G (Sylow 2 G)
  have hker_le_normalizer (Q : Sylow 2 G) :
      act2.ker ≤ Subgroup.normalizer (Q : Set G) := by
    intro x hx
    have hxperm : act2 x = 1 := hx
    have hxfix : x • Q = Q := by
      have h := DFunLike.congr_fun hxperm Q
      simpa [act2] using h
    exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
  have hnormalizer_card_twelve :
      Nat.card (Subgroup.normalizer (P : Set G)) = 12 := by
    have hindex :
        (Subgroup.normalizer (P : Set G)).index = 5 := by
      calc
        (Subgroup.normalizer (P : Set G)).index =
            Nat.card (Sylow 2 G) := P.card_eq_index_normalizer.symm
        _ = 5 := hSylow2card5
    have hmul :=
      (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [hindex, hGcard] at hmul
    omega
  have hker_card_dvd_twelve : Nat.card act2.ker ∣ 12 := by
    have hcard := Subgroup.card_dvd_of_le (hker_le_normalizer P)
    rw [hnormalizer_card_twelve] at hcard
    exact hcard
  have hker_bot : act2.ker = ⊥ := by
    by_contra hker_ne_bot
    have hdiv6 := hnormal_card_dvd_six act2.ker hker_ne_bot
    have hker_cases : Nat.card act2.ker = 6 ∨ Nat.card act2.ker = 12 := by
      have hpos : 0 < Nat.card act2.ker := Nat.card_pos
      have hle : Nat.card act2.ker ≤ 12 :=
        Nat.le_of_dvd (by norm_num) hker_card_dvd_twelve
      interval_cases h : Nat.card act2.ker <;> norm_num [h] at *
    rcases hker_cases with hker6 | hker12
    · let K : Subgroup G := act2.ker
      let : K.Normal := inferInstance
      let : Fact (Nat.Prime 3) := ⟨by decide⟩
      let Q : Sylow 3 K := default
      have hfac6_three : (Nat.factorization 6) 3 = 1 := by
        rw [show 6 = 3 * 2 by norm_num,
          Nat.factorization_mul_apply_of_coprime (by norm_num : Nat.Coprime 3 2),
          Nat.prime_three.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2)]
      have hQcard : Nat.card Q = 3 := by
        rw [Q.card_eq_multiplicity, show Nat.card K = 6 from hker6]
        rw [hfac6_three]
        norm_num
      have hQindex : Q.index = 2 := by
        have hmul := Q.card_mul_index
        rw [hQcard, show Nat.card K = 6 from hker6] at hmul
        omega
      have hSylow3_dvd : Nat.card (Sylow 3 K) ∣ 2 := by
        simpa [hQindex] using Q.card_dvd_index
      have hSylow3_mod := card_sylow_modEq_one 3 K
      have hSylow3card1 : Nat.card (Sylow 3 K) = 1 := by
        have hpos : 0 < Nat.card (Sylow 3 K) := Nat.card_pos
        have hle : Nat.card (Sylow 3 K) ≤ 2 :=
          Nat.le_of_dvd (by norm_num) hSylow3_dvd
        interval_cases h : Nat.card (Sylow 3 K)
        · rfl
        · have hfalse : ¬(2 : ℕ) ≡ 1 [MOD 3] := by decide
          exact (hfalse (h ▸ hSylow3_mod)).elim
      have : Subsingleton (Sylow 3 K) :=
        (Nat.card_eq_one_iff_unique.mp hSylow3card1).1
      let : (Q : Subgroup K).Characteristic :=
        Sylow.characteristic_of_subsingleton Q
      let QG : Subgroup G := (Q : Subgroup K).map K.subtype
      let : QG.Normal := inferInstance
      have hQGcard : Nat.card QG = 3 := by
        rw [Subgroup.card_map_of_injective K.subtype_injective, hQcard]
      have hQG_ne_bot : QG ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hQGcard]
        norm_num
      have hdiv := hnormal_card_dvd_six QG hQG_ne_bot
      rw [hQGcard] at hdiv
      norm_num at hdiv
    · let K : Subgroup G := act2.ker
      let : K.Normal := inferInstance
      let Q : Sylow 2 K := default
      have hfac12_two : (Nat.factorization 12) 2 = 2 := by
        have hle : 2 ≤ (Nat.factorization 12) 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mp
            (by norm_num)
        have hnle : ¬ 3 ≤ (Nat.factorization 12) 2 := by
          intro h
          have hdvd :=
            (Nat.prime_two.pow_dvd_iff_le_factorization (by norm_num)).mpr h
          norm_num at hdvd
        omega
      have hQcard : Nat.card Q = 4 := by
        rw [Q.card_eq_multiplicity, show Nat.card K = 12 from hker12]
        rw [hfac12_two]
        norm_num
      obtain ⟨R, hQR⟩ := Q.exists_comap_subtype_eq
      have hK_le_normalizer : K ≤ Subgroup.normalizer (R : Set G) :=
        hker_le_normalizer R
      have hQnormal : (Q : Subgroup K).Normal := by
        rw [← hQR]
        change (R.subgroupOf K).Normal
        exact Subgroup.normal_subgroupOf_of_le_normalizer hK_le_normalizer
      let : (Q : Subgroup K).Characteristic :=
        Sylow.characteristic_of_normal Q hQnormal
      let QG : Subgroup G := (Q : Subgroup K).map K.subtype
      let : QG.Normal := inferInstance
      have hQGcard : Nat.card QG = 4 := by
        rw [Subgroup.card_map_of_injective K.subtype_injective, hQcard]
      have hQG_ne_bot : QG ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hQGcard]
        norm_num
      have hdiv := hnormal_card_dvd_six QG hQG_ne_bot
      rw [hQGcard] at hdiv
      norm_num at hdiv
  have hact2_inj : Function.Injective act2 := by
    rw [← MonoidHom.ker_eq_bot_iff]
    exact hker_bot
  let : Fintype (Sylow 2 G) := Fintype.ofFinite (Sylow 2 G)
  have hSylow2fcard : Fintype.card (Sylow 2 G) = 5 := by
    simpa [Nat.card_eq_fintype_card] using hSylow2card5
  let eΩ2 : Sylow 2 G ≃ Fin 5 := Fintype.equivFinOfCardEq hSylow2fcard
  let actFin2 : G →* Equiv.Perm (Fin 5) :=
    (Equiv.permCongrHom eΩ2).toMonoidHom.comp act2
  have hactFin2_inj : Function.Injective actFin2 := by
    intro x y hxy
    apply hact2_inj
    apply (Equiv.permCongrHom eΩ2).injective
    simpa [actFin2] using hxy
  let A : Subgroup (Equiv.Perm (Fin 5)) := actFin2.range
  let eRange : G ≃* A :=
    MulEquiv.ofBijective actFin2.rangeRestrict
      ⟨fun x y hxy => hactFin2_inj (congrArg Subtype.val hxy),
        MonoidHom.rangeRestrict_surjective actFin2⟩
  have hAcard : Nat.card A = 60 := by
    rw [← Nat.card_congr eRange.toEquiv, hGcard]
  have hperm5card : Nat.card (Equiv.Perm (Fin 5)) = 120 := by
    norm_num [Fintype.card_perm, Nat.factorial]
  have hAindex : A.index = 2 := by
    have hmul := A.index_mul_card
    rw [hAcard, hperm5card] at hmul
    omega
  have hAalt : A = alternatingGroup (Fin 5) :=
    Equiv.Perm.eq_alternatingGroup_of_index_eq_two hAindex
  exact ⟨eRange.trans (MulEquiv.subgroupCongr hAalt)⟩

/-- Huppert II.8.25: a faithful transitive permutation group of degree six
and order sixty is `A5`. -/
theorem huppert_II_8_25_transitive_degree_six_order_sixty
    {G Ω : Type u} [Group G] [Finite G] [MulAction G Ω] [Finite Ω]
    [FaithfulSMul G Ω]
    (htransitive : MulAction.IsPretransitive G Ω)
    (hΩcard : Nat.card Ω = 6) (hGcard : Nat.card G = 60) :
    Nonempty (G ≃* alternatingGroup (Fin 5)) := by
  have htwo_transitive : MulAction.IsMultiplyPretransitive G Ω 2 := by
    classical
    let := Fintype.ofFinite Ω
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hΩfcard : Fintype.card Ω = 6 := by
      simpa [Nat.card_eq_fintype_card] using hΩcard
    have hfive : 5 ∣ Nat.card G := by
      rw [hGcard]
      norm_num
    obtain ⟨g, hgorder⟩ := exists_prime_orderOf_dvd_card' 5 hfive
    let σ : Equiv.Perm Ω := MulAction.toPerm g
    have hσorder : orderOf σ = 5 := by
      calc
        orderOf σ = orderOf g :=
          orderOf_injective (MulAction.toPermHom G Ω)
            (MulAction.toPerm_injective : Function.Injective
              (MulAction.toPerm : G → Equiv.Perm Ω)) g
        _ = 5 := hgorder
    have hσcycle : σ.IsCycle :=
      Equiv.Perm.isCycle_of_prime_order'
        (by simpa [hσorder] using (Fact.out : Nat.Prime 5))
        (by rw [hΩfcard, hσorder]; norm_num)
    have hfixed_card : Nat.card (Function.fixedPoints σ) = 1 := by
      rw [Nat.card_eq_fintype_card, σ.card_fixedPoints, hσcycle.cycleType,
        Multiset.sum_singleton, ← hσcycle.orderOf, hσorder, hΩfcard]
    have hfixed_nonempty : Nonempty (Function.fixedPoints σ) :=
      Finite.card_pos_iff.mp (by rw [hfixed_card]; norm_num)
    obtain ⟨x, hx⟩ := hfixed_nonempty
    have hσx : σ x = x := hx
    have hfixed_unique {y : Ω} (hy : σ y = y) : y = x := by
      have hsub : Subsingleton (Function.fixedPoints σ) :=
        (Nat.card_eq_one_iff_unique.mp hfixed_card).1
      exact congrArg Subtype.val
        (hsub.elim (⟨y, hy⟩ : Function.fixedPoints σ) ⟨x, hx⟩)
    rw [MulAction.is_two_pretransitive_iff]
    intro a b c d hab hcd
    obtain ⟨u, hu⟩ := htransitive.exists_smul_eq a x
    obtain ⟨v, hv⟩ := htransitive.exists_smul_eq x c
    have hub_ne : u • b ≠ x := by
      intro hub
      exact hab (smul_left_cancel u (hu.trans hub.symm))
    have hvd_ne : v⁻¹ • d ≠ x := by
      intro hvd
      apply hcd
      calc
        c = v • x := hv.symm
        _ = v • (v⁻¹ • d) := by rw [hvd]
        _ = d := smul_inv_smul v d
    have hσub : σ (u • b) ≠ u • b := by
      intro hfix
      exact hub_ne (hfixed_unique hfix)
    have hσvd : σ (v⁻¹ • d) ≠ v⁻¹ • d := by
      intro hfix
      exact hvd_ne (hfixed_unique hfix)
    obtain ⟨n, hn⟩ := hσcycle.exists_pow_eq hσub hσvd
    have hperm_pow : MulAction.toPerm (g ^ n) = σ ^ n := by
      change (MulAction.toPermHom G Ω) (g ^ n) = σ ^ n
      rw [map_pow]
      rfl
    have hgpow_b : (g ^ n) • (u • b) = v⁻¹ • d := by
      change (MulAction.toPerm (g ^ n)) (u • b) = v⁻¹ • d
      rw [hperm_pow]
      exact hn
    have hσpow_x (k : ℕ) : (σ ^ k) x = x := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [pow_succ, Equiv.Perm.mul_apply, hσx, ih]
    have hgpow_x : (g ^ n) • x = x := by
      change (MulAction.toPerm (g ^ n)) x = x
      rw [hperm_pow]
      exact hσpow_x n
    refine ⟨v * g ^ n * u, ?_, ?_⟩
    · simp only [mul_smul]
      rw [hu, hgpow_x, hv]
    · simp only [mul_smul]
      rw [hgpow_b, smul_inv_smul]
  have hprimitive : MulAction.IsPreprimitive G Ω :=
    MulAction.isPreprimitive_of_is_two_pretransitive htwo_transitive
  exact huppert_II_4_7_primitive_degree_six_order_sixty
    hprimitive hΩcard hGcard

/-- The II.8.2(a) consequence used in II.8.26: a Sylow subgroup of a
subgroup of `PSL(2,p^f)` is elementary abelian. -/
private theorem h826_sylow_elementary
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) :
    IsElementaryAbelian p P := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let : CharP F p :=
    charP_of_card_eq_prime_pow (by simpa using hFcard)
  obtain ⟨Q, hQcomap⟩ := P.exists_comap_subtype_eq
  have hPmemQ (x : P) :
      (((x : P) : H) : PSL2MatrixGroup F) ∈ (Q : Subgroup _) := by
    have hx :
        (x : H) ∈ (Q : Subgroup (PSL2MatrixGroup F)).comap H.subtype := by
      rw [hQcomap]
      exact x.property
    exact hx
  have hFieldElementary : IsElementaryAbelian p (Multiplicative F) := by
    refine
      { toIsMulCommutative :=
          { is_comm := ⟨fun x y => mul_comm x y⟩ }
        exponent_dvd_p := ?_ }
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    change Multiplicative.ofAdd x.toAdd ^ p = 1
    rw [← ofAdd_nsmul]
    simp
  obtain ⟨eQ⟩ := huppert_II_8_2_a_sylow_equiv_additive hFcard Q
  have hQElementary : IsElementaryAbelian p Q := by
    refine
      { toIsMulCommutative :=
          { is_comm := ⟨fun x y => ?_⟩ }
        exponent_dvd_p := ?_ }
    · apply eQ.symm.injective
      simpa using
        hFieldElementary.toIsMulCommutative.is_comm.comm
          (eQ.symm x) (eQ.symm y)
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      intro x
      apply eQ.symm.injective
      have hx : (eQ.symm x) ^ p = 1 :=
        Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
          hFieldElementary.exponent_dvd_p (eQ.symm x)
      simpa using hx
  refine
    { toIsMulCommutative :=
        { is_comm := ⟨fun x y => ?_⟩ }
      exponent_dvd_p := ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    let xQ : Q := ⟨((x : H) : PSL2MatrixGroup F), hPmemQ x⟩
    let yQ : Q := ⟨((y : H) : PSL2MatrixGroup F), hPmemQ y⟩
    have hxy := congrArg Subtype.val
      (hQElementary.toIsMulCommutative.is_comm.comm xQ yQ)
    simpa [xQ, yQ] using hxy
  · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    apply Subtype.ext
    apply Subtype.ext
    let xQ : Q := ⟨((x : H) : PSL2MatrixGroup F), hPmemQ x⟩
    have hxpow : xQ ^ p = 1 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mp
        hQElementary.exponent_dvd_p xQ
    simpa [xQ] using congrArg Subtype.val hxpow

private theorem h826_card_actor_dvd_two_mul_card_of_stabilizer_card_le_two
    {A X : Type*} [Group A] [MulAction A X] [Finite A] [Finite X]
    (hstab : ∀ x : X, Nat.card (MulAction.stabilizer A x) ≤ 2) :
    Nat.card A ∣ 2 * Nat.card X := by
  classical
  let : Fintype A := Fintype.ofFinite A
  let : Fintype X := Fintype.ofFinite X
  let Ω := Quotient (MulAction.orbitRel A X)
  let : Fintype Ω := Fintype.ofFinite Ω
  have hterm (ω : Ω) :
      Nat.card A ∣
        2 * (Nat.card A /
          Nat.card (MulAction.stabilizer A ω.out)) := by
    have hspos : 0 < Nat.card (MulAction.stabilizer A ω.out) :=
      Nat.card_pos
    have hsle := hstab ω.out
    have hscases :
        Nat.card (MulAction.stabilizer A ω.out) = 1 ∨
          Nat.card (MulAction.stabilizer A ω.out) = 2 := by
      omega
    rcases hscases with hs | hs
    · rw [hs]
      simp
    · rw [hs]
      have hdS :
          Nat.card (MulAction.stabilizer A ω.out) ∣ Nat.card A :=
        Subgroup.card_subgroup_dvd_card (MulAction.stabilizer A ω.out)
      have hd : 2 ∣ Nat.card A := by
        rw [hs] at hdS
        exact hdS
      obtain ⟨k, hk⟩ := hd
      rw [hk]
      simp
  have hsum : Nat.card A ∣
      ∑ ω : Ω, 2 * (Nat.card A /
        Nat.card (MulAction.stabilizer A ω.out)) :=
    Finset.dvd_sum fun ω _hω => hterm ω
  have hformula : Nat.card X =
      ∑ ω : Ω, Nat.card A /
        Nat.card (MulAction.stabilizer A ω.out) := by
    simpa [Nat.card_eq_fintype_card] using
      MulAction.card_eq_sum_card_group_div_card_stabilizer A X
  rw [← Finset.mul_sum, ← hformula] at hsum
  exact hsum

private theorem h826_subgroup_card_le_two_of_disjoint_le_normalizer
    {G : Type*} [Group G] [Finite G] (Q S : Subgroup G)
    (hSle : S ≤ Subgroup.normalizer (Q : Set G))
    (hdisjoint : Disjoint S Q)
    (hNcard : Nat.card (Subgroup.normalizer (Q : Set G)) =
      2 * Nat.card Q) :
    Nat.card S ≤ 2 := by
  classical
  let N : Subgroup G := Subgroup.normalizer (Q : Set G)
  let QN : Subgroup N := Q.subgroupOf N
  let SN : Subgroup N := S.subgroupOf N
  let : QN.Normal := by
    dsimp only [QN]
    exact Subgroup.normal_subgroupOf_of_le_normalizer (by
      simp [N])
  let φ : SN →* N ⧸ QN :=
    (QuotientGroup.mk' QN).comp SN.subtype
  have hφinj : Function.Injective φ := by
    intro x y hxy
    have hker : φ (x * y⁻¹) = 1 := by
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have hQmem : (x : N) * (y : N)⁻¹ ∈ QN :=
      (QuotientGroup.eq_one_iff ((x : N) * (y : N)⁻¹)).mp hker
    have hQmemG : (x : G) * (y : G)⁻¹ ∈ Q := hQmem
    have hSmemG : (x : G) * (y : G)⁻¹ ∈ S :=
      S.mul_mem x.property (S.inv_mem y.property)
    have honeG : (x : G) * (y : G)⁻¹ = 1 :=
      Subgroup.disjoint_def.mp hdisjoint hSmemG hQmemG
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_eq_one.mp honeG
  have hcardSN_dvd : Nat.card SN ∣ Nat.card (N ⧸ QN) :=
    Subgroup.card_dvd_of_injective φ hφinj
  have hQNcard : Nat.card QN = Nat.card Q := by
    dsimp only [QN]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
  have hSNcard : Nat.card SN = Nat.card S := by
    dsimp only [SN]
    exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hSle).toEquiv
  have hquotient_card : Nat.card (N ⧸ QN) = 2 := by
    have hfactor := Subgroup.card_eq_card_quotient_mul_card_subgroup QN
    change Nat.card N = Nat.card (N ⧸ QN) * Nat.card QN at hfactor
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := Q))
    calc
      Nat.card (N ⧸ QN) * Nat.card Q = Nat.card N := by
        rw [← hQNcard]
        exact hfactor.symm
      _ = 2 * Nat.card Q := by simpa [N] using hNcard
  rw [hSNcard, hquotient_card] at hcardSN_dvd
  exact Nat.le_of_dvd (by norm_num) hcardSN_dvd

private theorem h826_conjugacy_class_card_divisibility
    {G : Type*} [Group G] [Finite G] (A B : Subgroup G)
    (hA_normalizer : Nat.card (Subgroup.normalizer (A : Set G)) =
      2 * Nat.card A)
    (hdisjoint : ∀ g : G,
      Disjoint B (A.map (MulAut.conj g).toMonoidHom)) :
    Nat.card B ∣ 2 * (Subgroup.normalizer (A : Set G)).index := by
  classical
  let : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj
  have hsmul_normalizer (g : G) (Q : Subgroup G) :
      g • Q = Q ↔ g ∈ Subgroup.normalizer (Q : Set G) := by
    rw [eq_comm, SetLike.ext_iff,
      ← inv_mem_iff (G := G) (H := Subgroup.normalizer Q),
      Subgroup.mem_normalizer_iff, inv_inv]
    exact forall_congr' fun h => iff_congr Iff.rfl
      ⟨fun ⟨a, b, c⟩ => c ▸ by simpa [mul_assoc] using b,
        fun hh => ⟨(MulAut.conj g)⁻¹ h, hh,
          MulAut.apply_inv_self G (MulAut.conj g) h⟩⟩
  have hstabA : MulAction.stabilizer G A =
      Subgroup.normalizer (A : Set G) := by
    ext g
    change g • A = A ↔ g ∈ Subgroup.normalizer (A : Set G)
    exact hsmul_normalizer g A
  let q : MulAction.orbitRel.Quotient G (Subgroup G) := Quotient.mk'' A
  let C := MulAction.orbitRel.Quotient.orbit q
  let : MulAction B C := MulAction.compHom C B.subtype
  have hCcard : Nat.card C =
      (Subgroup.normalizer (A : Set G)).index := by
    change Nat.card ↥(MulAction.orbitRel.Quotient.orbit q) = _
    rw [show MulAction.orbitRel.Quotient.orbit q = MulAction.orbit G A by
      simp [q], Nat.card_coe_set_eq, ← MulAction.index_stabilizer G A, hstabA]
  have hstabilizer (x : C) :
      Nat.card (MulAction.stabilizer B x) ≤ 2 := by
    let St : Subgroup B := MulAction.stabilizer B x
    let S : Subgroup G := St.map B.subtype
    have hQconj : ∃ g : G,
        (x : Subgroup G) = A.map (MulAut.conj g).toMonoidHom := by
      have hx := x.property
      change (x : Subgroup G) ∈
        MulAction.orbitRel.Quotient.orbit q at hx
      rw [show MulAction.orbitRel.Quotient.orbit q = MulAction.orbit G A by
        simp [q]] at hx
      rcases hx with ⟨g, hg⟩
      exact ⟨g, hg.symm⟩
    have hSleN : S ≤
        Subgroup.normalizer ((x : Subgroup G) : Set G) := by
      rintro y ⟨z, hz, rfl⟩
      have hfix : z • x = x := MulAction.mem_stabilizer_iff.mp hz
      have hfix' : (z : G) • (x : Subgroup G) = (x : Subgroup G) :=
        congrArg Subtype.val hfix
      exact (hsmul_normalizer (z : G) (x : Subgroup G)).mp hfix'
    have hSleB : S ≤ B := by
      rintro y ⟨z, _hz, rfl⟩
      exact z.property
    obtain ⟨g, hg⟩ := hQconj
    have hdisjBQ : Disjoint B (x : Subgroup G) := by
      rw [hg]
      exact hdisjoint g
    have hdisjSQ : Disjoint S (x : Subgroup G) :=
      hdisjBQ.mono hSleB le_rfl
    have hQnormalizer :
        Nat.card (Subgroup.normalizer ((x : Subgroup G) : Set G)) =
          2 * Nat.card (x : Subgroup G) := by
      rw [hg,
        ← Subgroup.map_normalizer_eq_of_bijective A (MulAut.conj g).bijective,
        Subgroup.card_map_of_injective (MulAut.conj g).injective,
        Subgroup.card_map_of_injective (MulAut.conj g).injective]
      exact hA_normalizer
    calc
      Nat.card St = Nat.card S := by
        symm
        exact Subgroup.card_map_of_injective B.subtype_injective
      _ ≤ 2 := h826_subgroup_card_le_two_of_disjoint_le_normalizer
        (x : Subgroup G) S hSleN hdisjSQ hQnormalizer
  have hdiv :=
    h826_card_actor_dvd_two_mul_card_of_stabilizer_card_le_two hstabilizer
  rwa [hCcard] at hdiv

private theorem h826_punctured_conjugacy_class_card_divisibility
    {G : Type*} [Group G] [Finite G] (A : Subgroup G)
    (hA_normalizer : Nat.card (Subgroup.normalizer (A : Set G)) =
      2 * Nat.card A)
    (hdisjoint : ∀ g : G,
      A.map (MulAut.conj g).toMonoidHom ≠ A →
        Disjoint A (A.map (MulAut.conj g).toMonoidHom)) :
    Nat.card A ∣
      2 * ((Subgroup.normalizer (A : Set G)).index - 1) := by
  classical
  let : MulAction G (Subgroup G) := MulAction.compHom _ MulAut.conj
  have hsmul_normalizer (g : G) (Q : Subgroup G) :
      g • Q = Q ↔ g ∈ Subgroup.normalizer (Q : Set G) := by
    rw [eq_comm, SetLike.ext_iff,
      ← inv_mem_iff (G := G) (H := Subgroup.normalizer Q),
      Subgroup.mem_normalizer_iff, inv_inv]
    exact forall_congr' fun h => iff_congr Iff.rfl
      ⟨fun ⟨a, b, c⟩ => c ▸ by simpa [mul_assoc] using b,
        fun hh => ⟨(MulAut.conj g)⁻¹ h, hh,
          MulAut.apply_inv_self G (MulAut.conj g) h⟩⟩
  have hstabA : MulAction.stabilizer G A =
      Subgroup.normalizer (A : Set G) := by
    ext g
    change g • A = A ↔ g ∈ Subgroup.normalizer (A : Set G)
    exact hsmul_normalizer g A
  let q : MulAction.orbitRel.Quotient G (Subgroup G) := Quotient.mk'' A
  let C := MulAction.orbitRel.Quotient.orbit q
  let base : C := ⟨A, by simp [C, q]⟩
  let X := {x : C // x ≠ base}
  let : MulAction A C := MulAction.compHom C A.subtype
  have hbase_fixed (a : A) : a • base = base := by
    apply Subtype.ext
    change (a : G) • A = A
    exact (hsmul_normalizer (a : G) A).mpr
      (Subgroup.le_normalizer a.property)
  let : MulAction A X :=
    { smul := fun a x => ⟨a • (x : C), by
        intro h
        apply x.2
        have hax : a • (x : C) = base := h
        calc
          (x : C) = a⁻¹ • (a • (x : C)) :=
            (inv_smul_smul a (x : C)).symm
          _ = a⁻¹ • base := congrArg (fun y : C => a⁻¹ • y) hax
          _ = base := hbase_fixed a⁻¹⟩
      one_smul := by
        intro x
        apply Subtype.ext
        exact one_smul A (x : C)
      mul_smul := by
        intro a b x
        apply Subtype.ext
        exact mul_smul a b (x : C) }
  have hCcard : Nat.card C =
      (Subgroup.normalizer (A : Set G)).index := by
    change Nat.card ↥(MulAction.orbitRel.Quotient.orbit q) = _
    rw [show MulAction.orbitRel.Quotient.orbit q = MulAction.orbit G A by
      simp [q], Nat.card_coe_set_eq, ← MulAction.index_stabilizer G A, hstabA]
  have hXcard : Nat.card X = Nat.card C - 1 := by
    let : Fintype C := Fintype.ofFinite C
    let : Fintype X := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card {x : C // x ≠ base} = Fintype.card C - 1
    simp
  have hstabilizer (x : X) :
      Nat.card (MulAction.stabilizer A x) ≤ 2 := by
    let St : Subgroup A := MulAction.stabilizer A x
    let S : Subgroup G := St.map A.subtype
    have hQconj : ∃ g : G,
        (((x : X) : C) : Subgroup G) =
          A.map (MulAut.conj g).toMonoidHom := by
      have hx := ((x : X) : C).property
      change (((x : X) : C) : Subgroup G) ∈
        MulAction.orbitRel.Quotient.orbit q at hx
      rw [show MulAction.orbitRel.Quotient.orbit q = MulAction.orbit G A by
        simp [q]] at hx
      rcases hx with ⟨g, hg⟩
      exact ⟨g, hg.symm⟩
    have hSleN : S ≤ Subgroup.normalizer
        ((((x : X) : C) : Subgroup G) : Set G) := by
      rintro y ⟨z, hz, rfl⟩
      have hfix : z • x = x := MulAction.mem_stabilizer_iff.mp hz
      have hfixC : z • ((x : X) : C) = ((x : X) : C) :=
        congrArg Subtype.val hfix
      have hfix' : (z : G) • (((x : X) : C) : Subgroup G) =
          (((x : X) : C) : Subgroup G) := congrArg Subtype.val hfixC
      exact (hsmul_normalizer (z : G)
        (((x : X) : C) : Subgroup G)).mp hfix'
    have hSleA : S ≤ A := by
      rintro y ⟨z, _hz, rfl⟩
      exact z.property
    obtain ⟨g, hg⟩ := hQconj
    have hQne : (((x : X) : C) : Subgroup G) ≠ A := by
      intro heq
      apply x.2
      apply Subtype.ext
      exact heq
    have hmap_ne : A.map (MulAut.conj g).toMonoidHom ≠ A := by
      rw [← hg]
      exact hQne
    have hdisjAQ : Disjoint A (((x : X) : C) : Subgroup G) := by
      rw [hg]
      exact hdisjoint g hmap_ne
    have hdisjSQ : Disjoint S (((x : X) : C) : Subgroup G) :=
      hdisjAQ.mono hSleA le_rfl
    have hQnormalizer : Nat.card (Subgroup.normalizer
        ((((x : X) : C) : Subgroup G) : Set G)) =
        2 * Nat.card (((x : X) : C) : Subgroup G) := by
      rw [hg,
        ← Subgroup.map_normalizer_eq_of_bijective A (MulAut.conj g).bijective,
        Subgroup.card_map_of_injective (MulAut.conj g).injective,
        Subgroup.card_map_of_injective (MulAut.conj g).injective]
      exact hA_normalizer
    calc
      Nat.card St = Nat.card S := by
        symm
        exact Subgroup.card_map_of_injective A.subtype_injective
      _ ≤ 2 := h826_subgroup_card_le_two_of_disjoint_le_normalizer
        (((x : X) : C) : Subgroup G) S hSleN hdisjSQ hQnormalizer
  have hdiv :=
    h826_card_actor_dvd_two_mul_card_of_stabilizer_card_le_two hstabilizer
  rwa [hXcard, hCcard] at hdiv

private theorem h826_distinct_torus_conjugates_disjoint
    {F : Type*} [Field F] [Finite F] {p f r : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (Z : Fin r → Subgroup H)
    (hcyclic : ∀ i, IsCyclic (Z i))
    (hnontrivial : ∀ i, 1 < Nat.card (Z i))
    (hcoprime : ∀ i, Nat.Coprime p (Nat.card (Z i)))
    (hmaximal : ∀ i (W : Subgroup H),
      IsCyclic W → Z i ≤ W → W = Z i)
    (hrepresentative : ∀ W : Subgroup H,
      IsCyclic W → 1 < Nat.card W →
      Nat.Coprime p (Nat.card W) →
      (∀ V : Subgroup H, IsCyclic V → W ≤ V → V = W) →
      ∃ i g, W = (Z i).map (MulAut.conj g).toMonoidHom)
    (hdistinct : ∀ i j g,
      (Z i).map (MulAut.conj g).toMonoidHom = Z j → i = j)
    {i j : Fin r} {A B : Subgroup H}
    (hA : ∃ g, A = (Z i).map (MulAut.conj g).toMonoidHom)
    (hB : ∃ g, B = (Z j).map (MulAut.conj g).toMonoidHom)
    (hAB : A ≠ B) :
    Disjoint A B := by
  rw [Subgroup.disjoint_def]
  intro x hxA hxB
  by_contra hx
  have hu := huppert_II_8_22_unique_family hFcard H Z hcyclic
    hnontrivial hcoprime hmaximal hrepresentative hdistinct x hx
  let a : (Sylow p H) ⊕
      (Σ k : Fin r, {W : Subgroup H // ∃ g : H,
        W = (Z k).map (MulAut.conj g).toMonoidHom}) :=
    Sum.inr ⟨i, ⟨A, hA⟩⟩
  let b : (Sylow p H) ⊕
      (Σ k : Fin r, {W : Subgroup H // ∃ g : H,
        W = (Z k).map (MulAut.conj g).toMonoidHom}) :=
    Sum.inr ⟨j, ⟨B, hB⟩⟩
  have ha : x ∈ match a with
      | Sum.inl Q => (Q : Subgroup H)
      | Sum.inr z => (z.2.1 : Subgroup H) := hxA
  have hb : x ∈ match b with
      | Sum.inl Q => (Q : Subgroup H)
      | Sum.inr z => (z.2.1 : Subgroup H) := hxB
  have hab : a = b := hu.unique ha hb
  have hab' := Sum.inr.inj hab
  have hsub : A = B := congrArg
    (fun z : Σ k : Fin r, {W : Subgroup H // ∃ g : H,
      W = (Z k).map (MulAut.conj g).toMonoidHom} =>
        (z.2.1 : Subgroup H)) hab'
  exact hAB hsub

private theorem h826_card_actor_dvd_group_card_sub_one
    {A E : Type*} [Group A] [Finite A] [Group E] [Finite E]
    [MulDistribMulAction A E]
    (hfree : ∀ a : A, a ≠ 1 → ∀ e : E, a • e = e → e = 1) :
    Nat.card A ∣ Nat.card E - 1 := by
  classical
  let X := {e : E // e ≠ 1}
  let : MulAction A X :=
    { smul := fun a e => ⟨a • (e : E), by
        intro h
        apply e.2
        have h' := congrArg (fun x : E => a⁻¹ • x) h
        simpa using h'⟩
      one_smul := by
        intro e
        apply Subtype.ext
        change (1 : A) • (e : E) = (e : E)
        exact one_smul A (e : E)
      mul_smul := by
        intro a b e
        apply Subtype.ext
        change (a * b) • (e : E) = a • (b • (e : E))
        exact mul_smul a b (e : E) }
  have hstab : ∀ e : X, MulAction.stabilizer A e = ⊥ := by
    intro e
    rw [eq_bot_iff]
    intro a ha
    have hae : a • e = e := by
      simpa [MulAction.mem_stabilizer_iff] using ha
    by_contra ha_ne_one
    have hfix : a • (e : E) = (e : E) := congrArg Subtype.val hae
    exact e.2 (hfree a ha_ne_one (e : E) hfix)
  have hcard := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab)
  have hXcard : Nat.card X = Nat.card E - 1 := by
    let : Fintype E := Fintype.ofFinite E
    let : Fintype X := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    change Fintype.card {e : E // e ≠ 1} = Fintype.card E - 1
    simp
  rw [hXcard, Nat.card_prod] at hcard
  exact ⟨Nat.card (Quotient (MulAction.orbitRel A X)), by
    rw [mul_comm]
    exact hcard⟩

private theorem h826_card_actor_dvd_two_mul_card
    {A X : Type*} [Group A] [Finite A] [Finite X] [MulAction A X]
    (hstab : ∀ x : X, Nat.card (MulAction.stabilizer A x) ≤ 2) :
    Nat.card A ∣ 2 * Nat.card X := by
  classical
  let Ω := Quotient (MulAction.orbitRel A X)
  let : Fintype Ω := Fintype.ofFinite Ω
  have horbit (ω : Ω) :
      Nat.card A ∣ 2 * Nat.card (MulAction.orbit A ω.out) := by
    let : Fintype A := Fintype.ofFinite A
    let : Fintype (MulAction.orbit A ω.out) := Fintype.ofFinite _
    let : Fintype (MulAction.stabilizer A ω.out) := Fintype.ofFinite _
    have hmul :
        Nat.card (MulAction.orbit A ω.out) *
            Nat.card (MulAction.stabilizer A ω.out) = Nat.card A := by
      simpa [Nat.card_eq_fintype_card] using
        MulAction.card_orbit_mul_card_stabilizer_eq_card_group A ω.out
    have hstab_cases :
        Nat.card (MulAction.stabilizer A ω.out) = 1 ∨
          Nat.card (MulAction.stabilizer A ω.out) = 2 := by
      have hpos : 0 < Nat.card (MulAction.stabilizer A ω.out) := Nat.card_pos
      have hle := hstab ω.out
      omega
    rcases hstab_cases with hs | hs
    · rw [hs, mul_one] at hmul
      rw [← hmul]
      exact ⟨2, by ring⟩
    · rw [hs] at hmul
      rw [← hmul]
      exact ⟨1, by ring⟩
  have hcardX :
      Nat.card X = ∑ ω : Ω, Nat.card (MulAction.orbit A ω.out) := by
    calc
      Nat.card X =
          Nat.card (Σ ω : Ω, MulAction.orbit A ω.out) :=
        Nat.card_congr (MulAction.selfEquivSigmaOrbits A X)
      _ = ∑ ω : Ω, Nat.card (MulAction.orbit A ω.out) := Nat.card_sigma
  have hsum :
      Nat.card A ∣
        ∑ ω : Ω, 2 * Nat.card (MulAction.orbit A ω.out) := by
    exact Finset.dvd_sum fun ω _hω => horbit ω
  simpa only [hcardX, Finset.mul_sum] using hsum

private theorem h826_card_pgl2
    {K : Type u} [Field K] [Finite K] :
    Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let GL2 := GL (Fin 2) K
  let PGL2 := Matrix.ProjGenLinGroup (Fin 2) K
  let centerGL := Subgroup.center GL2
  have hscalar_inj : Function.Injective
      (Matrix.GeneralLinearGroup.scalar (Fin 2) : Kˣ → GL2) := by
    intro x y hxy
    apply Units.ext
    have h := congrArg (fun A : GL2 =>
      ((A : Matrix (Fin 2) (Fin 2) K) 0 0)) hxy
    simpa [Matrix.GeneralLinearGroup.scalar] using h
  have hcenter : Nat.card centerGL = Nat.card K - 1 := by
    dsimp [centerGL, GL2]
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
    calc
      Nat.card
          (Matrix.GeneralLinearGroup.scalar (Fin 2)).range =
          Nat.card Kˣ :=
        (Nat.card_congr (Equiv.ofInjective
          (Matrix.GeneralLinearGroup.scalar (Fin 2)) hscalar_inj)).symm
      _ = Nat.card K - 1 := by
        simpa [Nat.card_eq_fintype_card] using Fintype.card_units K
  have hGL : Nat.card GL2 =
      (Nat.card K ^ 2 - 1) *
        (Nat.card K ^ 2 - Nat.card K) := by
    simpa [GL2, Fin.prod_univ_two] using
      (Matrix.card_GL_field (𝔽 := K) 2)
  let mkPGL : GL2 →* PGL2 := Matrix.ProjGenLinGroup.mk
  have hrange : mkPGL.range = ⊤ :=
    MonoidHom.range_eq_top.mpr Matrix.ProjGenLinGroup.mk_surjective
  have hindex : centerGL.index = Nat.card PGL2 := by
    calc
      centerGL.index = mkPGL.ker.index := by
        rw [Matrix.ProjGenLinGroup.ker_mk]
      _ = Nat.card mkPGL.range := Subgroup.index_ker mkPGL
      _ = Nat.card PGL2 := by rw [hrange]; simp
  have hmul := centerGL.index_mul_card
  rw [hindex, hcenter, hGL] at hmul
  have hdiff : Nat.card K ^ 2 - Nat.card K =
      Nat.card K * (Nat.card K - 1) := by
    rw [pow_two]
    calc
      Nat.card K * Nat.card K - Nat.card K =
          Nat.card K * Nat.card K - Nat.card K * 1 := by simp
      _ = Nat.card K * (Nat.card K - 1) :=
        (Nat.mul_sub_left_distrib _ _ _).symm
  rw [hdiff] at hmul
  apply Nat.eq_of_mul_eq_mul_left
    (Nat.sub_pos_iff_lt.mpr (Finite.one_lt_card (α := K)))
  calc
    (Nat.card K - 1) * Nat.card PGL2 =
        Nat.card PGL2 * (Nat.card K - 1) := by ac_rfl
    _ = (Nat.card K ^ 2 - 1) *
        (Nat.card K * (Nat.card K - 1)) := hmul
    _ = (Nat.card K - 1) *
        (Nat.card K * (Nat.card K ^ 2 - 1)) := by ring

def h826_pglMap
    {K : Type u} {F : Type v} [Field K] [Field F]
    (e : K →+* F) :
    Matrix.ProjGenLinGroup (Fin 2) K →*
      Matrix.ProjGenLinGroup (Fin 2) F := by
  let f : GL (Fin 2) K →*
      Matrix.ProjGenLinGroup (Fin 2) F :=
    Matrix.ProjGenLinGroup.mk.comp
      (Matrix.GeneralLinearGroup.map e)
  apply Matrix.ProjGenLinGroup.lift f
  ext a
  change Matrix.ProjGenLinGroup.mk
      (Matrix.GeneralLinearGroup.map e
        (Matrix.GeneralLinearGroup.scalar (Fin 2) a)) = 1
  rw [← MonoidHom.mem_ker, Matrix.ProjGenLinGroup.ker_mk,
    Matrix.GeneralLinearGroup.center_eq_range_scalar]
  refine ⟨Units.map e a, ?_⟩
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.map,
      Matrix.GeneralLinearGroup.scalar]

set_option backward.isDefEq.respectTransparency false in
theorem h826_pglMap_mk
    {K : Type u} {F : Type v} [Field K] [Field F]
    (e : K →+* F) (A : GL (Fin 2) K) :
    h826_pglMap e (Matrix.ProjGenLinGroup.mk A) =
      Matrix.ProjGenLinGroup.mk
        (Matrix.GeneralLinearGroup.map e A) := by
  unfold h826_pglMap
  exact Matrix.ProjGenLinGroup.lift_mk _ A

theorem h826_pglMap_injective
    {K : Type u} {F : Type v} [Field K] [Field F]
    (e : K →+* F) (he : Function.Injective e) :
    Function.Injective (h826_pglMap e) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  ext x
  constructor
  · intro hx
    rcases Matrix.ProjGenLinGroup.mk_surjective x with ⟨A, rfl⟩
    rw [MonoidHom.mem_ker, h826_pglMap_mk] at hx
    have hcenterF :
        Matrix.GeneralLinearGroup.map e A ∈
          Subgroup.center (GL (Fin 2) F) := by
      rw [← Matrix.ProjGenLinGroup.ker_mk, MonoidHom.mem_ker]
      exact hx
    rcases
        Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
          hcenterF with ⟨c, hc⟩
    have hc00 :
        c = e ((A : Matrix (Fin 2) (Fin 2) K) 0 0) := by
      have h := congrFun (congrFun hc (0 : Fin 2)) (0 : Fin 2)
      simpa [Matrix.GeneralLinearGroup.map_apply] using h
    have hcenterK : A ∈ Subgroup.center (GL (Fin 2) K) := by
      rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
      refine ⟨(A : Matrix (Fin 2) (Fin 2) K) 0 0, ?_⟩
      ext i j
      apply he
      have h := congrFun (congrFun hc i) j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.map_apply, hc00] at h ⊢ <;>
        exact h
    rw [Subgroup.mem_bot, ← MonoidHom.mem_ker,
      Matrix.ProjGenLinGroup.ker_mk]
    exact hcenterK
  · intro hx
    rw [Subgroup.mem_bot] at hx
    simp [hx]

def h826_pslToPGL
    {K : Type u} [Field K] :
    PSL2MatrixGroup K →*
      Matrix.ProjGenLinGroup (Fin 2) K := by
  let f : Matrix.SpecialLinearGroup (Fin 2) K →*
      Matrix.ProjGenLinGroup (Fin 2) K :=
    Matrix.ProjGenLinGroup.mk.comp
      Matrix.SpecialLinearGroup.toGL
  apply QuotientGroup.lift
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) f
  intro A hA
  rw [MonoidHom.mem_ker]
  change Matrix.ProjGenLinGroup.mk
      (Matrix.SpecialLinearGroup.toGL A) = 1
  rw [← MonoidHom.mem_ker, Matrix.ProjGenLinGroup.ker_mk]
  apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.2
  rcases Matrix.SpecialLinearGroup.mem_center_iff.mp hA with
    ⟨c, _, hc⟩
  exact ⟨c, by simpa using hc⟩

theorem h826_pslToPGL_mk
    {K : Type u} [Field K]
    (A : Matrix.SpecialLinearGroup (Fin 2) K) :
    h826_pslToPGL
        (QuotientGroup.mk'
          (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) K)) A) =
      Matrix.ProjGenLinGroup.mk
        (Matrix.SpecialLinearGroup.toGL A) := by
  rfl

theorem h826_pslToPGL_injective
    {K : Type u} [Field K] :
    Function.Injective (h826_pslToPGL (K := K)) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  ext x
  constructor
  · intro hx
    rcases QuotientGroup.mk'_surjective
        (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) K)) x with ⟨A, rfl⟩
    rw [MonoidHom.mem_ker, h826_pslToPGL_mk] at hx
    have hcenterGL :
        Matrix.SpecialLinearGroup.toGL A ∈
          Subgroup.center (GL (Fin 2) K) := by
      rw [← Matrix.ProjGenLinGroup.ker_mk, MonoidHom.mem_ker]
      exact hx
    rcases
        Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp
          hcenterGL with ⟨c, hc⟩
    have hc_sq : c ^ 2 = 1 := by
      have hc' :
          Matrix.scalar (Fin 2) c =
            (A : Matrix (Fin 2) (Fin 2) K) := by
        simpa using hc
      have hdet := A.property
      rw [← hc'] at hdet
      simpa [Matrix.det_diagonal, Fin.prod_univ_two, pow_two] using hdet
    have hcenterSL :
        A ∈ Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) K) := by
      rw [Matrix.SpecialLinearGroup.mem_center_iff]
      exact ⟨c, by simpa using hc_sq, by simpa using hc⟩
    exact (QuotientGroup.eq_one_iff A).mpr hcenterSL
  · intro hx
    rw [Subgroup.mem_bot] at hx
    simp [hx]

/-- The concrete subfield retained by the large-normalizer branch of
Dickson's classification.  After one projective conjugation, the ambient
inclusion of `H` is the scalar-extension of a faithful projective
representation over `K`. -/
structure SubfieldConjugacyWitness
    {F : Type u} [Field F] (p m : ℕ)
    (H : Subgroup (PSL2MatrixGroup F)) where
  K : Subfield F
  card_eq : Nat.card K = p ^ m
  phi : H →* Matrix.ProjGenLinGroup (Fin 2) K
  phi_injective : Function.Injective phi
  conjugator : Matrix.ProjGenLinGroup (Fin 2) F
  map_phi (h : H) :
    h826_pglMap K.subtype (phi h) =
      conjugator * h826_pslToPGL (h : PSL2MatrixGroup F) * conjugator⁻¹

private def h826_slEquiv
    {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K ≃+* L) :
    Matrix.SpecialLinearGroup (Fin 2) K ≃*
      Matrix.SpecialLinearGroup (Fin 2) L := by
  let f : Matrix.SpecialLinearGroup (Fin 2) K →*
      Matrix.SpecialLinearGroup (Fin 2) L :=
    Matrix.SpecialLinearGroup.map e.toRingHom
  let g : Matrix.SpecialLinearGroup (Fin 2) L →*
      Matrix.SpecialLinearGroup (Fin 2) K :=
    Matrix.SpecialLinearGroup.map e.symm.toRingHom
  apply MonoidHom.toMulEquiv f g
  · apply MonoidHom.ext
    intro A
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp [f, g, Matrix.SpecialLinearGroup.map_apply_coe]
  · apply MonoidHom.ext
    intro A
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp [f, g, Matrix.SpecialLinearGroup.map_apply_coe]

def h826_pslEquiv
    {K : Type u} {L : Type v} [Field K] [Field L]
    (e : K ≃+* L) :
    PSL2MatrixGroup K ≃* PSL2MatrixGroup L := by
  let eSL := h826_slEquiv e
  apply QuotientGroup.congr
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) L)) eSL
  ext A
  constructor
  · rintro ⟨B, hB, rfl⟩
    exact (MulEquivClass.apply_mem_center_iff eSL).2 hB
  · intro hA
    refine ⟨eSL.symm A, ?_, eSL.apply_symm_apply A⟩
    exact (MulEquivClass.apply_mem_center_iff eSL.symm).2 hA

set_option backward.isDefEq.respectTransparency false in
private theorem h826_pslToPGL_range_le_of_index_two
    {K : Type u} [Field K] [Finite K]
    (htwo : (2 : K) ≠ 0)
    (M : Subgroup (Matrix.ProjGenLinGroup (Fin 2) K))
    (hMindex : M.index = 2) :
    (h826_pslToPGL (K := K)).range ≤ M := by
  classical
  intro x hx
  rcases hx with ⟨y, rfl⟩
  induction y using QuotientGroup.induction_on with
  | _ A =>
      change h826_pslToPGL
          (QuotientGroup.mk'
            (Subgroup.center
              (Matrix.SpecialLinearGroup (Fin 2) K)) A) ∈ M
      rw [h826_pslToPGL_mk]
      let PMatrix : Matrix (Fin 2) (Fin 2) K → Prop := fun B =>
        ∃ hB : Matrix.det B = 1,
          Matrix.ProjGenLinGroup.mk
            (Matrix.SpecialLinearGroup.toGL
              (⟨B, hB⟩ : Matrix.SpecialLinearGroup (Fin 2) K)) ∈ M
      have hP : PMatrix (A : Matrix (Fin 2) (Fin 2) K) := by
        apply Matrix.diagonal_transvection_induction PMatrix
        · intro D hdet
          have hDdet : Matrix.det (Matrix.diagonal D) = 1 :=
            hdet.trans A.property
          let AD : Matrix.SpecialLinearGroup (Fin 2) K :=
            ⟨Matrix.diagonal D, hDdet⟩
          have hDprod : D 0 * D 1 = 1 := by
            simpa [Matrix.det_diagonal, Fin.prod_univ_two] using hDdet
          have hD0ne : D 0 ≠ 0 := by
            intro hzero
            rw [hzero, zero_mul] at hDprod
            exact zero_ne_one hDprod
          let B : GL (Fin 2) K :=
            Matrix.GeneralLinearGroup.mkOfDetNeZero
              !![D 0, 0; 0, 1]
              (by simp [Matrix.det_fin_two, hD0ne])
          let d0 : Kˣ := Units.mk0 (D 0) hD0ne
          have hmat :
              B * B =
                Matrix.GeneralLinearGroup.scalar (Fin 2) d0 *
                  Matrix.SpecialLinearGroup.toGL AD := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j
            fin_cases i <;> fin_cases j <;>
              simp [B, d0, AD, Matrix.GeneralLinearGroup.scalar,
                Matrix.mul_apply, hDprod]
          refine ⟨hDdet, ?_⟩
          have hsquare :=
            Subgroup.sq_mem_of_index_two hMindex
              (Matrix.ProjGenLinGroup.mk B)
          rw [pow_two, ← map_mul, hmat, map_mul,
            Matrix.ProjGenLinGroup.mk_scalar, one_mul] at hsquare
          exact hsquare
        · intro t
          let thalf : Matrix.TransvectionStruct (Fin 2) K :=
            ⟨t.i, t.j, t.hij, t.c / 2⟩
          let B : Matrix.SpecialLinearGroup (Fin 2) K :=
            ⟨thalf.toMatrix, thalf.det⟩
          let C : Matrix.SpecialLinearGroup (Fin 2) K :=
            ⟨t.toMatrix, t.det⟩
          have hc : t.c / 2 + t.c / 2 = t.c := by
            field_simp
            ring
          have hBC : B * B = C := by
            apply Subtype.ext
            change Matrix.transvection t.i t.j (t.c / 2) *
                Matrix.transvection t.i t.j (t.c / 2) =
              Matrix.transvection t.i t.j t.c
            rw [Matrix.transvection_mul_transvection_same
              t.i t.j t.hij, hc]
          refine ⟨t.det, ?_⟩
          have hsquare :=
            Subgroup.sq_mem_of_index_two hMindex
              (Matrix.ProjGenLinGroup.mk
                (Matrix.SpecialLinearGroup.toGL B))
          rw [pow_two, ← map_mul, ← map_mul, hBC] at hsquare
          exact hsquare
        · rintro B C ⟨hBdet, hB⟩ ⟨hCdet, hC⟩
          have hBCdet : Matrix.det (B * C) = 1 := by
            simp [hBdet, hCdet]
          let Bs : Matrix.SpecialLinearGroup (Fin 2) K := ⟨B, hBdet⟩
          let Cs : Matrix.SpecialLinearGroup (Fin 2) K := ⟨C, hCdet⟩
          let BCs : Matrix.SpecialLinearGroup (Fin 2) K :=
            ⟨B * C, hBCdet⟩
          have hmul : Bs * Cs = BCs := by rfl
          refine ⟨hBCdet, ?_⟩
          change Matrix.ProjGenLinGroup.mk
              (Matrix.SpecialLinearGroup.toGL BCs) ∈ M
          rw [← hmul, map_mul, map_mul]
          exact M.mul_mem hB hC
      rcases hP with ⟨hdet, hmem⟩
      have hAeq :
          (⟨(A : Matrix (Fin 2) (Fin 2) K), hdet⟩ :
            Matrix.SpecialLinearGroup (Fin 2) K) = A :=
        Subtype.ext rfl
      rw [hAeq] at hmem
      exact hmem

theorem h826_pslToPGL_range_index_eq_two
    {K : Type u} [Field K] [Finite K]
    (hneg : (-1 : K) ≠ 1) :
    (h826_pslToPGL (K := K)).range.index = 2 := by
  let iota := h826_pslToPGL (K := K)
  have hcenter :
      Nat.card
          (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) K)) = 2 :=
    huppert614_card_center_of_neg_one_ne_one hneg
  have hPSLmul := huppert614_card_psl_mul_center (K := K)
  rw [hcenter] at hPSLmul
  have hPGLcard := h826_card_pgl2 (K := K)
  have hrangeCard :
      Nat.card (PSL2MatrixGroup K) = Nat.card iota.range :=
    Nat.card_congr (MonoidHom.ofInjective h826_pslToPGL_injective).toEquiv
  have hindex := iota.range.index_mul_card
  rw [← hrangeCard, hPGLcard, ← hPSLmul] at hindex
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := PSL2MatrixGroup K))
  calc
    iota.range.index * Nat.card (PSL2MatrixGroup K) =
        Nat.card (PSL2MatrixGroup K) * 2 := hindex
    _ = 2 * Nat.card (PSL2MatrixGroup K) := by ring

private theorem h826_index_two_subgroup_eq_pslRange
    {K : Type u} [Field K] [Finite K]
    (htwo : (2 : K) ≠ 0)
    (M : Subgroup (Matrix.ProjGenLinGroup (Fin 2) K))
    (hMindex : M.index = 2)
    (hPSLindex : (h826_pslToPGL (K := K)).range.index = 2) :
    M = (h826_pslToPGL (K := K)).range := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let R := (h826_pslToPGL (K := K)).range
  let : Finite (Matrix.ProjGenLinGroup (Fin 2) K) :=
    Finite.of_surjective Matrix.ProjGenLinGroup.mk
      Matrix.ProjGenLinGroup.mk_surjective
  let : Finite M := Finite.of_injective M.subtype M.subtype_injective
  let : Finite R := Finite.of_injective R.subtype R.subtype_injective
  have hRleM : R ≤ M :=
    h826_pslToPGL_range_le_of_index_two htwo M hMindex
  have hMcard := M.card_mul_index
  have hRcard := R.card_mul_index
  rw [hMindex] at hMcard
  rw [hPSLindex] at hRcard
  have hcardEq : Nat.card M = Nat.card R := by
    apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2)
    exact hMcard.trans hRcard.symm
  exact (Subgroup.eq_of_le_of_card_ge hRleM (by rw [hcardEq])).symm

private def h826_scalarStabilizer
    {F : Type*} [Field F] [Finite F] (W : AddSubgroup F) :
    Subfield F where
  carrier := {a | ∀ x : F, x ∈ W → a * x ∈ W}
  zero_mem' := by
    intro x hx
    simp
  one_mem' := by
    intro x hx
    simpa using hx
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact W.add_mem (ha x hx) (hb x hx)
  neg_mem' := by
    intro a ha x hx
    rw [neg_mul]
    exact W.neg_mem (ha x hx)
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha (b * x) (hb x hx)
  inv_mem' := by
    intro a ha
    by_cases ha0 : a = 0
    · subst a
      intro x hx
      simp
    · let φ : W → W := fun x => ⟨a * (x : F), ha x x.property⟩
      have hφinj : Function.Injective φ := by
        intro x y hxy
        apply Subtype.ext
        have hval := congrArg Subtype.val hxy
        exact mul_left_cancel₀ ha0 hval
      have hφsurj : Function.Surjective φ :=
        Finite.injective_iff_surjective.mp hφinj
      intro x hx
      obtain ⟨y, hy⟩ := hφsurj ⟨x, hx⟩
      have hyval : a * (y : F) = x := congrArg Subtype.val hy
      have heq : a⁻¹ * x = (y : F) := by
        rw [← hyval]
        field_simp
      rw [heq]
      exact y.property

theorem h826_exponent_dvd_of_pow_sub_one_dvd
    {p m f : ℕ} (hp : 2 ≤ p)
    (h : p ^ m - 1 ∣ p ^ f - 1) :
    m ∣ f := by
  have hgcd :
      Nat.gcd (p ^ m - 1) (p ^ f - 1) = p ^ m - 1 :=
    Nat.gcd_eq_left_iff_dvd.mpr h
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at hgcd
  have hleft : 1 ≤ p ^ Nat.gcd m f := one_le_pow₀ (by omega)
  have hright : 1 ≤ p ^ m := one_le_pow₀ (by omega)
  have hpow : p ^ Nat.gcd m f = p ^ m := by omega
  have heq : Nat.gcd m f = m := Nat.pow_right_injective hp hpow
  rw [← heq]
  exact Nat.gcd_dvd_right m f

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
private theorem h826_group_order_cases
    (q a b n u v w : ℕ)
    (hq : 1 < q) (ha : 1 < a) (hb : 1 < b)
    (hqa : Nat.Coprime q a) (hqb : Nat.Coprime q b)
    (hadiv : a ∣ q - 1) (hgcd : Nat.gcd a b ∣ 2)
    (hnlcm : n = Nat.lcm (q * a) (Nat.lcm (2 * a) (2 * b)))
    (hqu : (q * a) * u = n)
    (hav : (2 * a) * v = n)
    (hbw : (2 * b) * w = n)
    (hcount :
      n = 1 + (q - 1) * u + (a - 1) * v + (b - 1) * w) :
    (q = 3 ∧ a = 2 ∧ b = 5 ∧ n = 60) ∨
      (a = q - 1 ∧ b = q + 1 ∧
        n = (q + 1) * q * (q - 1)) ∨
      (Nat.Coprime q 2 ∧
        a = (q - 1) / 2 ∧ b = (q + 1) / 2 ∧
        n = ((q + 1) * q * (q - 1)) / Nat.gcd (q - 1) 2) := by
  have hqpos : 0 < q := by omega
  have hap : 0 < a := by omega
  have hbp : 0 < b := by omega
  have hab_dvd_inner : a * b ∣ Nat.lcm (2 * a) (2 * b) := by
    calc
      a * b = Nat.gcd a b * Nat.lcm a b := (Nat.gcd_mul_lcm a b).symm
      _ ∣ 2 * Nat.lcm a b :=
        Nat.mul_dvd_mul_right hgcd (Nat.lcm a b)
      _ = Nat.lcm (2 * a) (2 * b) := (Nat.lcm_mul_left 2 a b).symm
  have hab_dvd_c :
      a * b ∣ Nat.lcm (q * a) (Nat.lcm (2 * a) (2 * b)) :=
    dvd_trans hab_dvd_inner (Nat.dvd_lcm_right _ _)
  have hq_dvd_c :
      q ∣ Nat.lcm (q * a) (Nat.lcm (2 * a) (2 * b)) :=
    dvd_trans (dvd_mul_right q a) (Nat.dvd_lcm_left _ _)
  have hqab_dvd_c :
      q * (a * b) ∣ Nat.lcm (q * a) (Nat.lcm (2 * a) (2 * b)) :=
    (hqa.mul_right hqb).mul_dvd_of_dvd_of_dvd hq_dvd_c hab_dvd_c
  have hc_dvd_twoqab :
      Nat.lcm (q * a) (Nat.lcm (2 * a) (2 * b)) ∣
        2 * q * a * b := by
    apply Nat.lcm_dvd
    · exact ⟨2 * b, by ring⟩
    · apply Nat.lcm_dvd
      · exact ⟨q * b, by ring⟩
      · exact ⟨q * a, by ring⟩
  have hnshape : n = q * a * b ∨ n = 2 * q * a * b := by
    let c := Nat.lcm (q * a) (Nat.lcm (2 * a) (2 * b))
    have hqab_dvd : q * a * b ∣ c := by
      simpa [c, mul_assoc] using hqab_dvd_c
    obtain ⟨k, hk⟩ := hqab_dvd
    have hc_dvd : c ∣ 2 * (q * a * b) := by
      simpa [c, mul_assoc] using hc_dvd_twoqab
    have hk_dvd_two : k ∣ 2 := by
      apply Nat.dvd_of_mul_dvd_mul_left
        (by positivity : 0 < q * a * b)
      have : (q * a * b) * k ∣ (q * a * b) * 2 := by
        rw [← hk]
        simpa [mul_assoc, mul_left_comm, mul_comm] using hc_dvd
      exact this
    have hcpos : 0 < c :=
      Nat.lcm_pos (by positivity)
        (Nat.lcm_pos (by positivity) (by positivity))
    have hkpos : 0 < k := by
      by_contra hk0
      have hkzero : k = 0 := Nat.eq_zero_of_not_pos hk0
      rw [hkzero, mul_zero] at hk
      exact (Nat.ne_of_gt hcpos) hk
    have hkcases : k = 1 ∨ k = 2 := by
      have hkle : k ≤ 2 := Nat.le_of_dvd (by norm_num) hk_dvd_two
      omega
    rcases hkcases with rfl | rfl
    · left
      rw [hnlcm]
      simpa [c, mul_assoc] using hk
    · right
      rw [hnlcm]
      convert hk using 1
      all_goals ring
  rcases hnshape with hn | hn
  · have hu : u = b := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q * a)
      calc
        (q * a) * u = n := hqu
        _ = (q * a) * b := by simpa [mul_assoc] using hn
    have hv : 2 * v = q * b := by
      apply Nat.eq_of_mul_eq_mul_left hap
      calc
        a * (2 * v) = (2 * a) * v := by ring
        _ = n := hav
        _ = a * (q * b) := by rw [hn]; ring
    have hw : 2 * w = q * a := by
      apply Nat.eq_of_mul_eq_mul_left hbp
      calc
        b * (2 * w) = (2 * b) * w := by ring
        _ = n := hbw
        _ = b * (q * a) := by rw [hn]; ring
    have hrel : q * a + 2 * (b - 1) = q * b := by
      have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
      have hasub : a - 1 + 1 = a := Nat.sub_add_cancel ha.le
      have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel hb.le
      have htwosub : 2 * b - 1 + 1 = 2 * b :=
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * b)
      zify at hn hu hv hw hcount hqsub hasub hbsub htwosub ⊢
      nlinarith
    have hab : a < b := by
      by_contra hnot
      have hle : b ≤ a := by omega
      have hmul_le := Nat.mul_le_mul_left q hle
      have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel hb.le
      zify at hrel hle hmul_le hbsub ⊢
      nlinarith
    have hrel' : (b - a) * q = 2 * (b - 1) := by
      have hsub : b - a + a = b := Nat.sub_add_cancel hab.le
      have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel hb.le
      zify at hrel hsub hbsub ⊢
      nlinarith
    have hq_dvd_twice : q ∣ 2 * (b - 1) :=
      ⟨b - a, by simpa [mul_comm] using hrel'.symm⟩
    have hq_dvd_bsub : q ∣ b - 1 := by
      rcases Nat.coprime_or_dvd_of_prime Nat.prime_two q with h2q | h2q
      · exact h2q.symm.dvd_of_dvd_mul_left hq_dvd_twice
      · have ha_not_even : ¬ Even a := by
          intro hae
          have htwo_one : 2 ∣ 1 := by
            rw [← hqa.gcd_eq_one]
            exact Nat.dvd_gcd h2q (even_iff_two_dvd.mp hae)
          norm_num at htwo_one
        have hb_not_even : ¬ Even b := by
          intro hbe
          have htwo_one : 2 ∣ 1 := by
            rw [← hqb.gcd_eq_one]
            exact Nat.dvd_gcd h2q (even_iff_two_dvd.mp hbe)
          norm_num at htwo_one
        have hdelta_even : 2 ∣ b - a := by
          rw [← even_iff_two_dvd, Nat.even_sub hab.le]
          constructor
          · exact fun hbe => (hb_not_even hbe).elim
          · exact fun hae => (ha_not_even hae).elim
        obtain ⟨k, hk⟩ := hdelta_even
        refine ⟨k, ?_⟩
        have hcancel : k * q = b - 1 := by
          rw [hk] at hrel'
          have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel hb.le
          zify at hrel' hbsub ⊢
          nlinarith
        simpa [mul_comm] using hcancel.symm
    obtain ⟨k, hk⟩ := hq_dvd_bsub
    have hbk : b = 1 + q * k := by
      have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel hb.le
      zify at hk hbsub ⊢
      nlinarith
    have hdelta : b - a = 2 * k := by
      apply Nat.eq_of_mul_eq_mul_right hqpos
      calc
        (b - a) * q = 2 * (b - 1) := hrel'
        _ = 2 * (q * k) := by rw [hk]
        _ = (2 * k) * q := by ring
    have hale : a ≤ q - 1 := Nat.le_of_dvd (by omega) hadiv
    have hq3 : 3 ≤ q := by omega
    have hqsub_two : q - 2 + 2 = q :=
      Nat.sub_add_cancel (by omega : 2 ≤ q)
    have hak : a = 1 + k * (q - 2) := by
      zify at hbk hdelta hqsub_two ⊢
      nlinarith
    have hkpos : 0 < k := by omega
    have hk_le_one : k ≤ 1 := by
      have hmul_le : k * (q - 2) ≤ 1 * (q - 2) := by
        have hqsub_one : q - 2 + 1 = q - 1 := by omega
        zify at hak hale hqsub_one ⊢
        nlinarith
      exact (Nat.mul_le_mul_right_iff (by omega : 0 < q - 2)).mp hmul_le
    have hkone : k = 1 := by omega
    right
    left
    have haeq : a = q - 1 := by
      simp [hkone] at hak
      omega
    have hbeq : b = q + 1 := by omega
    refine ⟨haeq, hbeq, ?_⟩
    rw [hn, haeq, hbeq]
    ring
  · have hqodd : Nat.Coprime q 2 := by
      rcases Nat.coprime_or_dvd_of_prime Nat.prime_two q with h2q | h2q
      · exact h2q.symm
      · exfalso
        have hc_dvd_qab :
            Nat.lcm (q * a) (Nat.lcm (2 * a) (2 * b)) ∣
              q * a * b := by
          apply Nat.lcm_dvd
          · exact ⟨b, by ring⟩
          · apply Nat.lcm_dvd
            · obtain ⟨q2, hq2⟩ := h2q
              exact ⟨q2 * b, by rw [hq2]; ring⟩
            · obtain ⟨q2, hq2⟩ := h2q
              exact ⟨q2 * a, by rw [hq2]; ring⟩
        have hdiv : 2 * q * a * b ∣ q * a * b := by
          rw [← hn, hnlcm]
          exact hc_dvd_qab
        have hpos : 0 < q * a * b := by positivity
        have hle := Nat.le_of_dvd hpos hdiv
        have hdouble : 2 * (q * a * b) ≤ q * a * b := by
          simpa [mul_assoc] using hle
        omega
    have hu : u = 2 * b := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < q * a)
      calc
        (q * a) * u = n := hqu
        _ = (q * a) * (2 * b) := by rw [hn]; ring
    have hv : v = q * b := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * a)
      calc
        (2 * a) * v = n := hav
        _ = (2 * a) * (q * b) := by rw [hn]; ring
    have hw : w = q * a := by
      apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 * b)
      calc
        (2 * b) * w = n := hbw
        _ = (2 * b) * (q * a) := by rw [hn]; ring
    have hrel : q * a + (2 * b - 1) = q * b := by
      have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
      have hasub : a - 1 + 1 = a := Nat.sub_add_cancel ha.le
      have hbsub : b - 1 + 1 = b := Nat.sub_add_cancel hb.le
      have htwosub : 2 * b - 1 + 1 = 2 * b :=
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * b)
      zify at hn hu hv hw hcount hqsub hasub hbsub htwosub ⊢
      nlinarith
    have hab : a < b := by
      by_contra hnot
      have hle : b ≤ a := by omega
      have hmul_le := Nat.mul_le_mul_left q hle
      have htwosub : 2 * b - 1 + 1 = 2 * b :=
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * b)
      zify at hrel hle hmul_le htwosub ⊢
      nlinarith
    have hrel' : (b - a) * q = 2 * b - 1 := by
      have hsub : b - a + a = b := Nat.sub_add_cancel hab.le
      have htwob : 1 ≤ 2 * b := by omega
      have htwosub : 2 * b - 1 + 1 = 2 * b :=
        Nat.sub_add_cancel htwob
      zify at hrel hsub htwosub ⊢
      nlinarith
    have hq_dvd : q ∣ 2 * b - 1 :=
      ⟨b - a, by simpa [mul_comm] using hrel'.symm⟩
    obtain ⟨k, hk⟩ := hq_dvd
    have htwo_b : 2 * b = 1 + q * k := by omega
    have hdelta : b - a = k := by
      apply Nat.eq_of_mul_eq_mul_right hqpos
      calc
        (b - a) * q = 2 * b - 1 := hrel'
        _ = q * k := hk
        _ = k * q := by ring
    have hak : a + k = b := by omega
    have hale : a ≤ q - 1 := Nat.le_of_dvd (by omega) hadiv
    have hkpos : 0 < k := by omega
    have hqodd' : Odd q := hqodd.odd_of_right
    have hkodd : Odd k := by
      rw [← Nat.not_even_iff_odd]
      intro hkeven
      have hqkeven : Even (q * k) := hkeven.mul_left q
      rcases hqkeven with ⟨r, hr⟩
      omega
    have hkle : k ≤ 3 := by
      have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
      have htwosub : 2 * b - 1 + 1 = 2 * b :=
        Nat.sub_add_cancel (by omega : 1 ≤ 2 * b)
      zify at htwo_b hak hale hqsub htwosub ⊢
      nlinarith
    have hkcases : k = 1 ∨ k = 3 := by
      rcases hkodd with ⟨j, hj⟩
      omega
    rcases hkcases with hk1 | hk3
    · right
      right
      have hqgcd : Nat.gcd (q - 1) 2 = 2 := by
        apply Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
        apply Nat.dvd_gcd
        · rcases hqodd' with ⟨r, hr⟩
          exact ⟨r, by simp [hr]⟩
        · exact dvd_refl 2
      have htwoa : 2 * a = q - 1 := by
        have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
        zify at hk1 hak htwo_b hqsub ⊢
        nlinarith
      have htwobb : 2 * b = q + 1 := by
        zify at hk1 htwo_b ⊢
        nlinarith
      have hqsub_even : 2 ∣ q - 1 := ⟨a, htwoa.symm⟩
      have hqadd_even : 2 ∣ q + 1 := ⟨b, htwobb.symm⟩
      have haeq : a = (q - 1) / 2 := by
        rw [← htwoa]
        simp
      have hbeq : b = (q + 1) / 2 := by
        rw [← htwobb]
        simp
      refine ⟨hqodd, haeq, hbeq, ?_⟩
      rw [hn, hqgcd, haeq, hbeq]
      obtain ⟨x, hx⟩ := hqsub_even
      obtain ⟨y, hy⟩ := hqadd_even
      rw [hx, hy]
      simp
      rw [show 2 * y * q * (2 * x) = (2 * q * x * y) * 2 by ring]
      simp
    · left
      have hqle : q ≤ 3 := by
        have hqsub : q - 1 + 1 = q := Nat.sub_add_cancel hq.le
        have hqsub_two : q - 2 + 2 = q :=
          Nat.sub_add_cancel (by omega : 2 ≤ q)
        simp [hk3] at hak htwo_b
        zify at hak htwo_b hale hqsub hqsub_two ⊢
        nlinarith
      have hqeq : q = 3 := by omega
      subst q
      have haeq : a = 2 := by omega
      have hbeq : b = 5 := by omega
      exact ⟨rfl, haeq, hbeq, by simp [hn, haeq, hbeq]⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- Huppert II.8.26: the Dickson case with a larger Sylow p-normalizer. -/
theorem huppert_II_8_26_dickson_case_p_part_normalizer_large_with_subfield
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hP_nontrivial : Nat.card P ≠ 1)
    (hnormalizer : Subgroup.normalizer (P : Set H) ≠ (P : Subgroup H)) :
    (∃ m t : ℕ,
      t ∣ p ^ m - 1 ∧
      t ∣ (p ^ f - 1) / Nat.gcd (p ^ f - 1) 2 ∧
      ∃ N C : Subgroup H,
        N.Normal ∧ IsElementaryAbelian p N ∧ Nat.card N = p ^ m ∧
        IsCyclic C ∧ Nat.card C = t ∧ Disjoint N C ∧ N ⊔ C = ⊤) ∨
    (∃ m : ℕ, p ^ m = 3 ∧
      (p = 5 ∨ 5 ∣ p ^ (2 * f) - 1) ∧
      Nonempty (H ≃* alternatingGroup (Fin 5))) ∨
    (∃ m : ℕ, m ≠ 0 ∧ 2 * m ∣ f ∧
      Nonempty (H ≃* Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m)) ∧
      Nonempty (SubfieldConjugacyWitness p m H)) ∨
    (∃ m : ℕ, m ≠ 0 ∧ m ∣ f ∧
      Nonempty (H ≃* PSL2MatrixGroup (GaloisField p m)) ∧
      Nonempty (SubfieldConjugacyWitness p m H)) := by
  obtain ⟨m, hPm⟩ := P.isPGroup'.exists_card_eq
  have hm_ne_zero : m ≠ 0 := by
    intro hm
    subst m
    apply hP_nontrivial
    simpa using hPm
  have h826_counting_shapes :
      Nat.card H = Nat.card (Subgroup.normalizer (P : Set H)) ∨
      (p ^ m = 3 ∧ Nat.card H = 60 ∧
        (p = 5 ∨ 5 ∣ p ^ (2 * f) - 1) ∧
        Nat.card (Sylow 5 H) = 6 ∧
        Function.Injective (MulAction.toPermHom H (Sylow 5 H))) ∨
      (2 * m ∣ f ∧ Nonempty
        (H ≃* Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m)) ∧
        Nonempty (SubfieldConjugacyWitness p m H)) ∨
      (m ∣ f ∧ Nonempty
        (H ≃* PSL2MatrixGroup (GaloisField p m)) ∧
        Nonempty (SubfieldConjugacyWitness p m H)) := by
    classical
    let : Fintype F := Fintype.ofFinite F
    let : CharP F p :=
      charP_of_card_eq_prime_pow (by simpa using hFcard)
    rcases huppert_II_8_22_dickson_counting hFcard H P hPm with
      ⟨r, Z, s, hcyclic, hnontrivial, hcoprime, hmaximal,
        hrepresentative, hdistinct, hs, hnormalizerZ, _hdihedral,
        hnormalizerP, hdivides, _hcounting⟩
    let NP : Subgroup H := Subgroup.normalizer (P : Set H)
    let NZ : Fin r → Subgroup H := fun i =>
      Subgroup.normalizer (Z i : Set H)
    let term : Fin r → ℕ := fun i =>
      (Nat.card (Z i) - 1) * (NZ i).index
    have hpartition_count :
        Nat.card H =
          1 + (p ^ m - 1) * NP.index + ∑ i, term i := by
      dsimp only [NP, NZ, term]
      apply huppert_II_8_22_partition_count_of_unique_family P hPm Z
      intro x hx
      convert huppert_II_8_22_unique_family hFcard H Z hcyclic hnontrivial
        hcoprime hmaximal hrepresentative hdistinct x hx using 1
      funext A
      rcases A with Q | z <;> rfl
    have hz_index_factor :
        ∀ i, (Nat.card (Z i) * s i) * (NZ i).index = Nat.card H := by
      intro i
      have hNZcard : Nat.card (NZ i) = Nat.card (Z i) * s i := by
        dsimp only [NZ]
        exact hnormalizerZ i
      calc
        (Nat.card (Z i) * s i) * (NZ i).index =
            Nat.card (NZ i) * (NZ i).index := by rw [hNZcard]
        _ = Nat.card H := (NZ i).card_mul_index
    have hterm_factor (i : Fin r) :
        term i + (NZ i).index =
          Nat.card (Z i) * (NZ i).index := by
      dsimp only [term]
      calc
        (Nat.card (Z i) - 1) * (NZ i).index + (NZ i).index =
            (Nat.card (Z i) - 1 + 1) * (NZ i).index := by ring
        _ = Nat.card (Z i) * (NZ i).index := by
          rw [Nat.sub_add_cancel (hnontrivial i).le]
    have hterm_bound (i : Fin r) :
        Nat.card H ≤ 4 * term i := by
      have hzbound :
          Nat.card (Z i) * s i ≤ 4 * (Nat.card (Z i) - 1) := by
        calc
          Nat.card (Z i) * s i ≤ Nat.card (Z i) * 2 :=
            Nat.mul_le_mul_left (Nat.card (Z i)) (hs i).2
          _ ≤ (2 * (Nat.card (Z i) - 1)) * 2 :=
            Nat.mul_le_mul_right 2 (by
              have hzi := hnontrivial i
              omega)
          _ = 4 * (Nat.card (Z i) - 1) := by ring
      calc
        Nat.card H = (Nat.card (Z i) * s i) * (NZ i).index :=
          (hz_index_factor i).symm
        _ ≤ (4 * (Nat.card (Z i) - 1)) * (NZ i).index :=
          Nat.mul_le_mul_right (NZ i).index hzbound
        _ = 4 * term i := by simp only [term]; ring
    have hfamily_bound : r ≤ 3 := by
      let T := ∑ i, term i
      have hrs : r * Nat.card H ≤ 4 * T := by
        calc
          r * Nat.card H = Finset.univ.sum fun _ : Fin r => Nat.card H := by simp
          _ ≤ Finset.univ.sum fun i : Fin r => 4 * term i :=
            Finset.sum_le_sum fun i _hi => hterm_bound i
          _ = 4 * T := by simp [T, Finset.mul_sum]
      have hTlt : T < Nat.card H := by
        have hcount : Nat.card H =
            1 + (p ^ m - 1) * NP.index + T := by
          simpa only [T] using hpartition_count
        omega
      have hcancel : r * Nat.card H < 4 * Nat.card H :=
        hrs.trans_lt ((Nat.mul_lt_mul_left (by norm_num : 0 < 4)).2 hTlt)
      have hrlt : r < 4 :=
        (Nat.mul_lt_mul_right (Nat.card_pos (α := H))).mp hcancel
      omega
    have hpm_gt : 1 < p ^ m := by
      exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero,
          fun h => hP_nontrivial (hPm.trans h)⟩
    obtain ⟨i0, hNPcard⟩ :
        ∃ i, Nat.card NP = p ^ m * Nat.card (Z i) := by
      rcases hnormalizerP hpm_gt with hsmall | hlarge
      · exfalso
        have hPN : (P : Subgroup H) = NP := by
          apply Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
          have hsmall' : Nat.card NP = p ^ m := by
            simpa only [NP] using hsmall
          have hcard_ge : Nat.card NP ≤ Nat.card (P : Subgroup H) := by
            rw [hsmall', hPm]
          exact hcard_ge
        exact hnormalizer (by simpa [NP] using hPN.symm)
      · exact hlarge
    have hNP_index_factor :
        (p ^ m * Nat.card (Z i0)) * NP.index = Nat.card H := by
      calc
        (p ^ m * Nat.card (Z i0)) * NP.index =
            Nat.card NP * NP.index := by rw [hNPcard]
        _ = Nat.card H := NP.card_mul_index
    have hpre_shape :
        Nat.card H = Nat.card NP ∨ (r = 2 ∧ ∀ i, s i = 2) := by
      let rest : Fin r → ℕ := fun i =>
        ∑ j ∈ Finset.univ.erase i, term j
      have hsum_rest (i : Fin r) :
          (∑ j, term j) = term i + rest i := by
        simpa only [rest, add_comm] using
          (Finset.sum_erase_add Finset.univ term (Finset.mem_univ i)).symm
      have hNPindex_pos : 0 < NP.index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hNZindex_pos (i : Fin r) : 0 < (NZ i).index :=
        Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
      have hq_ge_two : 2 ≤ p ^ m := hpm_gt
      have hindex_one (hsi : s i0 = 1) :
          (NZ i0).index = p ^ m * NP.index := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Z i0))
        calc
          Nat.card (Z i0) * (NZ i0).index = Nat.card H := by
            simpa [hsi] using hz_index_factor i0
          _ = (p ^ m * Nat.card (Z i0)) * NP.index :=
            hNP_index_factor.symm
          _ = Nat.card (Z i0) * (p ^ m * NP.index) := by ring
      have hindex_two (hsi : s i0 = 2) :
          p ^ m * NP.index = 2 * (NZ i0).index := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Z i0))
        calc
          Nat.card (Z i0) * (p ^ m * NP.index) = Nat.card H := by
            rw [← hNP_index_factor]
            ring
          _ = (Nat.card (Z i0) * 2) * (NZ i0).index := by
            simpa [hsi] using (hz_index_factor i0).symm
          _ = Nat.card (Z i0) * (2 * (NZ i0).index) := by ring
      have hq_term :
          (p ^ m - 1) * NP.index + NP.index = p ^ m * NP.index := by
        calc
          (p ^ m - 1) * NP.index + NP.index =
              (p ^ m - 1 + 1) * NP.index := by ring
          _ = p ^ m * NP.index := by
            rw [Nat.sub_add_cancel hpm_gt.le]
      have hrest_eq_of_one (hsi : s i0 = 1) :
          NP.index = 1 + rest i0 := by
        have hcount := hpartition_count
        rw [hsum_rest i0] at hcount
        have hzfactor :
            Nat.card (Z i0) * (NZ i0).index = Nat.card H := by
          simpa [hsi] using hz_index_factor i0
        have hidx := hindex_one hsi
        have hrel := hterm_factor i0
        omega
      have hrest_lt_of_two (hsi : s i0 = 2) :
          rest i0 < Nat.card (Z i0) * (NZ i0).index := by
        have hcount := hpartition_count
        rw [hsum_rest i0] at hcount
        have hzfactor :
            2 * (Nat.card (Z i0) * (NZ i0).index) = Nat.card H := by
          calc
            2 * (Nat.card (Z i0) * (NZ i0).index) =
                (Nat.card (Z i0) * 2) * (NZ i0).index := by ring
            _ = (Nat.card (Z i0) * s i0) * (NZ i0).index := by rw [hsi]
            _ = Nat.card H := hz_index_factor i0
        have hidx := hindex_two hsi
        have hNPindex_le : NP.index ≤ (NZ i0).index := by
          have hmul := Nat.mul_le_mul_right NP.index hq_ge_two
          rw [hidx] at hmul
          omega
        have hrel := hterm_factor i0
        omega
      have hother_lower_one (hsi : s i0 = 1)
          (j : Fin r) (hji : j ≠ i0) : NP.index ≤ term j := by
        have hfour_le :
            4 * NP.index ≤ Nat.card H := by
          have hqz : 4 ≤ p ^ m * Nat.card (Z i0) :=
            Nat.mul_le_mul hq_ge_two (hnontrivial i0)
          calc
            4 * NP.index ≤
                (p ^ m * Nat.card (Z i0)) * NP.index :=
              Nat.mul_le_mul_right NP.index hqz
            _ = Nat.card H := hNP_index_factor
        have hj := hterm_bound j
        omega
      have hother_lower_two (hsi : s i0 = 2)
          (j : Fin r) (hji : j ≠ i0) :
          Nat.card (Z i0) * (NZ i0).index ≤ 2 * term j := by
        have hzfactor :
            2 * (Nat.card (Z i0) * (NZ i0).index) = Nat.card H := by
          calc
            2 * (Nat.card (Z i0) * (NZ i0).index) =
                (Nat.card (Z i0) * 2) * (NZ i0).index := by ring
            _ = (Nat.card (Z i0) * s i0) * (NZ i0).index := by rw [hsi]
            _ = Nat.card H := hz_index_factor i0
        have hj := hterm_bound j
        omega
      have hr_pos : 0 < r := Nat.zero_lt_of_lt i0.isLt
      have hr_cases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases hr_cases with hr_one | hr_two | hr_three
      · subst r
        have hi0 : i0 = (0 : Fin 1) := Subsingleton.elim _ _
        subst i0
        rcases (show s 0 = 1 ∨ s 0 = 2 by have h := hs 0; omega) with
          hs0 | hs0
        · left
          have hrest : rest 0 = 0 := by simp [rest]
          have hindex : NP.index = 1 := by
            have h : NP.index = 1 + rest 0 := by
              simpa using hrest_eq_of_one hs0
            omega
          calc
            Nat.card H = Nat.card NP * NP.index := NP.card_mul_index.symm
            _ = Nat.card NP := by rw [hindex, mul_one]
        · exfalso
          have hcount := hpartition_count
          rw [hsum_rest 0] at hcount
          have hrest : rest 0 = 0 := by simp [rest]
          have hzfactor :
              2 * (Nat.card (Z 0) * (NZ 0).index) = Nat.card H := by
            calc
              2 * (Nat.card (Z 0) * (NZ 0).index) =
                  (Nat.card (Z 0) * 2) * (NZ 0).index := by ring
              _ = (Nat.card (Z 0) * s 0) * (NZ 0).index := by rw [hs0]
              _ = Nat.card H := hz_index_factor 0
          have hidx : p ^ m * NP.index = 2 * (NZ 0).index := by
            simpa using hindex_two hs0
          have hNPindex_le : NP.index ≤ (NZ 0).index := by
            have hmul := Nat.mul_le_mul_right NP.index hq_ge_two
            rw [hidx] at hmul
            omega
          have hrel := hterm_factor 0
          have hz_lower :
              2 * (NZ 0).index ≤ Nat.card (Z 0) * (NZ 0).index :=
            Nat.mul_le_mul_right (NZ 0).index (hnontrivial 0)
          omega
      · right
        refine ⟨hr_two, ?_⟩
        subst r
        fin_cases i0
        · have hs0_two : s 0 = 2 := by
            rcases (show s 0 = 1 ∨ s 0 = 2 by have h := hs 0; omega) with
              hs0 | hs0
            · have hrest : NP.index = 1 + rest 0 := by
                simpa using hrest_eq_of_one hs0
              have hlower := hother_lower_one hs0 1 (by decide)
              have hrest_term : rest 0 = term 1 := by
                change (∑ j ∈ Finset.univ.erase (0 : Fin 2), term j) = term 1
                rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide]
                simp
              omega
            · exact hs0
          have hs1_two : s 1 = 2 := by
            rcases (show s 1 = 1 ∨ s 1 = 2 by have h := hs 1; omega) with
              hs1 | hs1
            · have hrest_lt :
                  rest 0 < Nat.card (Z 0) * (NZ 0).index := by
                simpa using hrest_lt_of_two hs0_two
              have hrest_term : rest 0 = term 1 := by
                change (∑ j ∈ Finset.univ.erase (0 : Fin 2), term j) = term 1
                rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide]
                simp
              have hzfactor0 :
                  2 * (Nat.card (Z 0) * (NZ 0).index) = Nat.card H := by
                calc
                  2 * (Nat.card (Z 0) * (NZ 0).index) =
                      (Nat.card (Z 0) * 2) * (NZ 0).index := by ring
                  _ = (Nat.card (Z 0) * s 0) * (NZ 0).index := by rw [hs0_two]
                  _ = Nat.card H := hz_index_factor 0
              have hzfactor1 :
                  Nat.card (Z 1) * (NZ 1).index = Nat.card H := by
                simpa [hs1] using hz_index_factor 1
              have hrel1 := hterm_factor 1
              have hk1_bound :
                  2 * (NZ 1).index ≤ Nat.card H := by
                calc
                  2 * (NZ 1).index ≤
                      Nat.card (Z 1) * (NZ 1).index :=
                    Nat.mul_le_mul_right (NZ 1).index (hnontrivial 1)
                  _ = Nat.card H := hzfactor1
              omega
            · exact hs1
          intro i
          fin_cases i
          · exact hs0_two
          · exact hs1_two
        · have hs1_two : s 1 = 2 := by
            rcases (show s 1 = 1 ∨ s 1 = 2 by have h := hs 1; omega) with
              hs1 | hs1
            · have hrest : NP.index = 1 + rest 1 := by
                simpa using hrest_eq_of_one hs1
              have hlower := hother_lower_one hs1 0 (by decide)
              have hrest_term : rest 1 = term 0 := by
                change (∑ j ∈ Finset.univ.erase (1 : Fin 2), term j) = term 0
                rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide]
                simp
              omega
            · exact hs1
          have hs0_two : s 0 = 2 := by
            rcases (show s 0 = 1 ∨ s 0 = 2 by have h := hs 0; omega) with
              hs0 | hs0
            · have hrest_lt :
                  rest 1 < Nat.card (Z 1) * (NZ 1).index := by
                simpa using hrest_lt_of_two hs1_two
              have hrest_term : rest 1 = term 0 := by
                change (∑ j ∈ Finset.univ.erase (1 : Fin 2), term j) = term 0
                rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide]
                simp
              have hzfactor1 :
                  2 * (Nat.card (Z 1) * (NZ 1).index) = Nat.card H := by
                calc
                  2 * (Nat.card (Z 1) * (NZ 1).index) =
                      (Nat.card (Z 1) * 2) * (NZ 1).index := by ring
                  _ = (Nat.card (Z 1) * s 1) * (NZ 1).index := by rw [hs1_two]
                  _ = Nat.card H := hz_index_factor 1
              have hzfactor0 :
                  Nat.card (Z 0) * (NZ 0).index = Nat.card H := by
                simpa [hs0] using hz_index_factor 0
              have hrel0 := hterm_factor 0
              have hk0_bound :
                  2 * (NZ 0).index ≤ Nat.card H := by
                calc
                  2 * (NZ 0).index ≤
                      Nat.card (Z 0) * (NZ 0).index :=
                    Nat.mul_le_mul_right (NZ 0).index (hnontrivial 0)
                  _ = Nat.card H := hzfactor0
              omega
            · exact hs0
          intro i
          fin_cases i
          · exact hs0_two
          · exact hs1_two
      · exfalso
        subst r
        rcases (show s i0 = 1 ∨ s i0 = 2 by have h := hs i0; omega) with
          hsi | hsi
        · have hrest := hrest_eq_of_one hsi
          have hlower : 2 * NP.index ≤ rest i0 := by
            calc
              2 * NP.index =
                  ∑ j ∈ Finset.univ.erase i0, NP.index := by simp
              _ ≤ ∑ j ∈ Finset.univ.erase i0, term j :=
                Finset.sum_le_sum fun j hj =>
                  hother_lower_one hsi j (Finset.ne_of_mem_erase hj)
              _ = rest i0 := rfl
          omega
        · have hrest := hrest_lt_of_two hsi
          have hlower :
              Nat.card (Z i0) * (NZ i0).index ≤ rest i0 := by
            have hsum :
                2 * (Nat.card (Z i0) * (NZ i0).index) ≤
                  2 * rest i0 := by
              calc
                2 * (Nat.card (Z i0) * (NZ i0).index) =
                    ∑ j ∈ Finset.univ.erase i0,
                      Nat.card (Z i0) * (NZ i0).index := by simp
                _ ≤ ∑ j ∈ Finset.univ.erase i0, 2 * term j :=
                  Finset.sum_le_sum fun j hj =>
                    hother_lower_two hsi j (Finset.ne_of_mem_erase hj)
                _ = 2 * rest i0 := by simp [rest, Finset.mul_sum]
            omega
          omega
    rcases hpre_shape with hnormal | ⟨hr, hs_two⟩
    · exact Or.inl (by simpa [NP] using hnormal)
    · subst r
      have hP_ne_bot : (P : Subgroup H) ≠ ⊥ := by
        rw [← Subgroup.one_lt_card_iff_ne_bot, hPm]
        exact hpm_gt
      let PN : Subgroup NP := (P : Subgroup H).subgroupOf NP
      let : PN.Normal :=
        Subgroup.normal_subgroupOf_of_le_normalizer (by
          simp [NP])
      obtain ⟨hquotient_cyclic, hquotient_card_dvd,
          hNormalizer_fixedPointFree, U, T, conjH, hconjH_injective,
          hconjH_conj,
          hU_commutative, hT_cyclic, hTcard, hT_fixedPointFree,
          hP_map_conjH_le_U, hB_le_normalizer, hB_conjugate_torus,
          hNP_maps_B, hU_preimage, unipotent, splitTorus,
          h_unipotent_injective, hU_range, hT_range, hsplit_conj,
          hunipotent_matrix, hsplitTorus_matrix⟩ :=
        h821_borel_quotient_data hFcard H P hP_ne_bot NP rfl PN rfl
      have hi0_divisors :
          Nat.card (Z i0) ∣ p ^ m - 1 ∧
          Nat.card (Z i0) ∣
            (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
        have hquotient_card_dvd_sub_one :
            Nat.card (NP ⧸ PN) ∣ Nat.card F - 1 :=
          dvd_trans hquotient_card_dvd
            (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Nat.card F - 1) 2))
        have hf_ne_zero : f ≠ 0 :=
          huppert_II_8_27_field_exponent_ne_zero hFcard
        have hp_dvd_cardF : p ∣ Nat.card F := by
          rw [hFcard]
          exact dvd_pow_self p hf_ne_zero
        have hp_not_dvd_cardF_sub_one : ¬ p ∣ Nat.card F - 1 := by
          intro hp_sub
          have hp_one : p ∣ 1 := by
            have hd := Nat.dvd_sub hp_dvd_cardF hp_sub
            have hsub : Nat.card F - (Nat.card F - 1) = 1 := by
              have hcard_pos : 0 < Nat.card F := Nat.card_pos
              omega
            rwa [hsub] at hd
          exact (Fact.out : p.Prime).not_dvd_one hp_one
        have hcop_p_quotient : Nat.Coprime p (Nat.card (NP ⧸ PN)) :=
          Nat.Coprime.of_dvd_right hquotient_card_dvd_sub_one
            ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
              hp_not_dvd_cardF_sub_one)
        have hPNcard : Nat.card PN = p ^ m := by
          calc
            Nat.card PN = Nat.card P :=
              Nat.card_congr
                (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
            _ = p ^ m := hPm
        have hPNindex : PN.index = Nat.card (NP ⧸ PN) := rfl
        have hPN_coprime_index : Nat.Coprime (Nat.card PN) PN.index := by
          rw [hPNcard, hPNindex]
          exact hcop_p_quotient.pow_left m
        obtain ⟨C, hcomp⟩ :=
          Subgroup.exists_right_complement'_of_coprime hPN_coprime_index
        have hCcard : Nat.card C = Nat.card (Z i0) := by
          have hmul := hcomp.card_mul_card
          rw [hPNcard, hNPcard] at hmul
          exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hpm_gt) hmul
        let : MulDistribMulAction C PN :=
          MulDistribMulAction.compHom PN
            ((MulAut.conjNormal (H := PN)).comp C.subtype)
        have hfree :
            ∀ c : C, c ≠ 1 → ∀ x : PN, c • x = x → x = 1 := by
          intro c hc x hfix
          by_contra hx
          have hc_not_PN : (c : NP) ∉ PN := by
            intro hcPN
            have hc_one : (c : NP) = 1 :=
              Subgroup.disjoint_def.mp hcomp.disjoint hcPN c.property
            apply hc
            apply Subtype.ext
            exact hc_one
          have hx_mem_P : ((x : NP) : H) ∈ (P : Subgroup H) := by
            have hx_mem := x.property
            change ((x : NP) : H) ∈ (P : Subgroup H) at hx_mem
            exact hx_mem
          let xP : P := ⟨((x : NP) : H), hx_mem_P⟩
          have hxP_ne : xP ≠ 1 := by
            intro hxP
            apply hx
            apply Subtype.ext
            apply Subtype.ext
            exact congrArg (fun y : P => (y : H)) hxP
          have hfixNP := congrArg Subtype.val hfix
          change (c : NP) * (x : NP) * (c : NP)⁻¹ = (x : NP) at hfixNP
          have hfixH := congrArg Subtype.val hfixNP
          exact (hNormalizer_fixedPointFree (c : NP) hc_not_PN xP hxP_ne hfixH).elim
        have hCdiv : Nat.card C ∣ p ^ m - 1 := by
          have hdiv := h826_card_actor_dvd_group_card_sub_one hfree
          rwa [hPNcard] at hdiv
        have hCquotient : Nat.card C = Nat.card (NP ⧸ PN) := by
          calc
            Nat.card C = PN.index := hcomp.symm.index_eq_card.symm
            _ = Nat.card (NP ⧸ PN) := rfl
        constructor
        · rwa [← hCcard]
        · rw [← hCcard, hCquotient]
          exact hquotient_card_dvd
      have hi0_dvd_sub_one := hi0_divisors.1
      have hi0_dvd_ambient := hi0_divisors.2
      let i1 : Fin 2 := if i0 = 0 then 1 else 0
      have hi1_ne_i0 : i1 ≠ i0 := by
        fin_cases i0 <;> simp [i1]
      have hi0_ne_i1 : i0 ≠ i1 := Ne.symm hi1_ne_i0
      have huniv_pair : ({i0, i1} : Finset (Fin 2)) = Finset.univ := by
        ext j
        fin_cases i0 <;> fin_cases j <;> simp [i1]
      have htorus_inf_eq_bot (i j : Fin 2) (g : H)
          (hne : Z i ≠ (Z j).map (MulAut.conj g).toMonoidHom) :
          Z i ⊓ (Z j).map (MulAut.conj g).toMonoidHom = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        by_cases hx_one : x = 1
        · simp [hx_one]
        · exfalso
          obtain ⟨A, hxA, hAunique⟩ :=
            huppert_II_8_22_unique_family hFcard H Z hcyclic hnontrivial
              hcoprime hmaximal hrepresentative hdistinct x hx_one
          let Ai : (Sylow p H) ⊕
              (Σ k : Fin 2, {W : Subgroup H // ∃ a : H,
                W = (Z k).map (MulAut.conj a).toMonoidHom}) :=
            Sum.inr ⟨i, ⟨Z i, ⟨1, by ext y; simp⟩⟩⟩
          let Aj : (Sylow p H) ⊕
              (Σ k : Fin 2, {W : Subgroup H // ∃ a : H,
                W = (Z k).map (MulAut.conj a).toMonoidHom}) :=
            Sum.inr ⟨j, ⟨(Z j).map (MulAut.conj g).toMonoidHom, ⟨g, rfl⟩⟩⟩
          have hxAi : x ∈ match Ai with
              | Sum.inl Q => (Q : Subgroup H)
              | Sum.inr z => (z.2.1 : Subgroup H) := by
            simpa [Ai] using hx.1
          have hxAj : x ∈ match Aj with
              | Sum.inl Q => (Q : Subgroup H)
              | Sum.inr z => (z.2.1 : Subgroup H) := by
            simpa [Aj] using hx.2
          have hAiAj : Ai = Aj :=
            (hAunique Ai hxAi).trans (hAunique Aj hxAj).symm
          have hcarrier := congrArg
            (fun B => match B with
              | Sum.inl Q => (Q : Subgroup H)
              | Sum.inr z => (z.2.1 : Subgroup H)) hAiAj
          exact hne (by simpa [Ai, Aj] using hcarrier)
      let : MulAction H (Subgroup H) := MulAction.compHom _ MulAut.conj
      let X := MulAction.orbit H (Z i0)
      let base : X := ⟨Z i0, MulAction.mem_orbit_self (Z i0)⟩
      let : Nonempty X := ⟨base⟩
      have hbase_fixed (a : Z i0) : a • base = base := by
        apply Subtype.ext
        change MulAut.conj (a : H) • Z i0 = Z i0
        exact Subgroup.conj_smul_eq_self_of_mem a.property
      let X0 : SubMulAction (Z i0) X :=
        { carrier := {W | W ≠ base}
          smul_mem' := by
            intro a W hW haW
            apply hW
            calc
              W = a⁻¹ • (a • W) := (inv_smul_smul a W).symm
              _ = a⁻¹ • base := congrArg (fun Y : X => a⁻¹ • Y) haW
              _ = base := hbase_fixed a⁻¹ }
      have hstab_normalizer (W : Subgroup H) :
          MulAction.stabilizer H W =
            Subgroup.normalizer (W : Set H) := by
        ext g
        change g • W = W ↔ g ∈ Subgroup.normalizer (W : Set H)
        rw [eq_comm, SetLike.ext_iff,
          ← inv_mem_iff (G := H) (H := Subgroup.normalizer W),
          Subgroup.mem_normalizer_iff, inv_inv]
        exact
          forall_congr' fun h =>
            iff_congr Iff.rfl
              ⟨fun ⟨a, b, c⟩ => c ▸ by simpa [mul_assoc] using b,
                fun hh => ⟨(MulAut.conj g)⁻¹ h, hh,
                  MulAut.apply_inv_self H (MulAut.conj g) h⟩⟩
      have horbit_normalizer_card (W : X) :
          Nat.card (Subgroup.normalizer ((W : Subgroup H) : Set H)) =
            2 * Nat.card (W : Subgroup H) := by
        rcases W.property with ⟨g, hg⟩
        have hgmap :
            (W : Subgroup H) =
              (Z i0).map (MulAut.conj g).toMonoidHom := by
          change (W : Subgroup H) = g • Z i0
          exact hg.symm
        calc
          Nat.card (Subgroup.normalizer ((W : Subgroup H) : Set H)) =
              Nat.card (Subgroup.normalizer (Z i0 : Set H)) := by
            rw [hgmap, ← Subgroup.map_equiv_normalizer_eq,
              Subgroup.card_map_of_injective (MulAut.conj g).injective]
          _ = Nat.card (Z i0) * 2 := by rw [hnormalizerZ i0, hs_two i0]
          _ = 2 * Nat.card (W : Subgroup H) := by
            rw [hgmap,
              Subgroup.card_map_of_injective (MulAut.conj g).injective]
            ring
      have hrestricted_stabilizer_card_le_two
          (A : Subgroup H) (W : X)
          (hAW : A ⊓ (W : Subgroup H) = ⊥) :
          Nat.card (MulAction.stabilizer A W) ≤ 2 := by
        let B : Subgroup H :=
          A ⊓ Subgroup.normalizer (((W : Subgroup H)) : Set H)
        have hWB :
            (W : Subgroup H) ⊓ B = ⊥ := by
          calc
            (W : Subgroup H) ⊓ B =
                (A ⊓ (W : Subgroup H)) ⊓
                  Subgroup.normalizer (((W : Subgroup H)) : Set H) := by
              dsimp only [B]
              ac_rfl
            _ = ⊥ := by simp [hAW]
        have hWindex :
            (W : Subgroup H).relIndex
                (Subgroup.normalizer (((W : Subgroup H)) : Set H)) = 2 :=
          relIndex_eq_two_of_card_eq_two_mul
            (W : Subgroup H)
            (Subgroup.normalizer (((W : Subgroup H)) : Set H))
            Subgroup.le_normalizer (horbit_normalizer_card W)
        have hBrel : (⊥ : Subgroup H).relIndex B ≤ 2 :=
          relIndex_le_two_of_inter_eq
            (W : Subgroup H) B
            (Subgroup.normalizer (((W : Subgroup H)) : Set H)) ⊥
            inf_le_right hWB hWindex
        have hBcard : Nat.card B ≤ 2 := by
          simpa only [Subgroup.relIndex_bot_left] using hBrel
        have hstab_eq :
            MulAction.stabilizer A W =
              (Subgroup.normalizer (((W : Subgroup H)) : Set H)).subgroupOf A := by
          ext a
          rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf]
          constructor
          · intro ha
            have haval := congrArg Subtype.val ha
            change (a : H) • (W : Subgroup H) = (W : Subgroup H) at haval
            have hamem :
                (a : H) ∈ MulAction.stabilizer H (W : Subgroup H) := by
              simpa [MulAction.mem_stabilizer_iff] using haval
            rwa [hstab_normalizer] at hamem
          · intro ha
            apply Subtype.ext
            change (a : H) • (W : Subgroup H) = (W : Subgroup H)
            have hamem :
                (a : H) ∈ MulAction.stabilizer H (W : Subgroup H) := by
              rwa [hstab_normalizer]
            simpa [MulAction.mem_stabilizer_iff] using hamem
        rw [hstab_eq]
        calc
          Nat.card
                ((Subgroup.normalizer (((W : Subgroup H)) : Set H)).subgroupOf A) =
              Nat.card
                (((Subgroup.normalizer (((W : Subgroup H)) : Set H)).subgroupOf A).map
                  A.subtype) :=
            (Subgroup.card_map_of_injective A.subtype_injective).symm
          _ = Nat.card
                ↥((Subgroup.normalizer (((W : Subgroup H)) : Set H) : Subgroup H) ⊓ A) := by
            rw [Subgroup.subgroupOf_map_subtype]
          _ = Nat.card B := by
            apply congrArg (fun K : Subgroup H => Nat.card K)
            dsimp only [B]
            exact inf_comm _ _
          _ ≤ 2 := hBcard
      have hstab_X0 (W : X0) :
          Nat.card (MulAction.stabilizer (Z i0) W) ≤ 2 := by
        have hW_ne : (W : X) ≠ base := W.property
        rcases (W : X).property with ⟨g, hg⟩
        have hgmap :
            ((W : X) : Subgroup H) =
              (Z i0).map (MulAut.conj g).toMonoidHom := by
          change ((W : X) : Subgroup H) = g • Z i0
          exact hg.symm
        have hinter :
            Z i0 ⊓ ((W : X) : Subgroup H) = ⊥ := by
          rw [hgmap]
          apply htorus_inf_eq_bot
          intro heq
          apply hW_ne
          apply Subtype.ext
          exact (heq.trans hgmap.symm).symm
        have hle :=
          hrestricted_stabilizer_card_le_two (Z i0) (W : X) hinter
        have hstab_eq :
            MulAction.stabilizer (Z i0) W =
              MulAction.stabilizer (Z i0) (W : X) := by
          ext a
          simp only [MulAction.mem_stabilizer_iff]
          constructor
          · exact fun h => congrArg Subtype.val h
          · exact fun h => Subtype.ext h
        rwa [hstab_eq]
      have hi0_dvd_orbit_punctured :
          Nat.card (Z i0) ∣ 2 * Nat.card X0 :=
        h826_card_actor_dvd_two_mul_card hstab_X0
      have hX0card : Nat.card X0 = Nat.card X - 1 := by
        change Nat.card {W : X // W ≠ base} = Nat.card X - 1
        let : Fintype X := Fintype.ofFinite X
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        simp
      have hi0_dvd_orbit :
          Nat.card (Z i0) ∣ 2 * (Nat.card X - 1) := by
        rwa [hX0card] at hi0_dvd_orbit_punctured
      have hstab_i1 (W : X) :
          Nat.card (MulAction.stabilizer (Z i1) W) ≤ 2 := by
        rcases W.property with ⟨g, hg⟩
        have hgmap :
            (W : Subgroup H) =
              (Z i0).map (MulAut.conj g).toMonoidHom := by
          change (W : Subgroup H) = g • Z i0
          exact hg.symm
        have hne : Z i1 ≠
            (Z i0).map (MulAut.conj g).toMonoidHom := by
          intro heq
          apply hi0_ne_i1
          exact hdistinct i0 i1 g heq.symm
        have hinter : Z i1 ⊓ (W : Subgroup H) = ⊥ := by
          rw [hgmap]
          exact htorus_inf_eq_bot i1 i0 g hne
        exact hrestricted_stabilizer_card_le_two (Z i1) W hinter
      have hi1_dvd_orbit :
          Nat.card (Z i1) ∣ 2 * Nat.card X :=
        h826_card_actor_dvd_two_mul_card hstab_i1
      have htorus_gcd :
          Nat.gcd (Nat.card (Z i0)) (Nat.card (Z i1)) ∣ 2 := by
        have hleft :
            Nat.gcd (Nat.card (Z i0)) (Nat.card (Z i1)) ∣
              2 * (Nat.card X - 1) :=
          dvd_trans (Nat.gcd_dvd_left _ _) hi0_dvd_orbit
        have hright :
            Nat.gcd (Nat.card (Z i0)) (Nat.card (Z i1)) ∣
              2 * Nat.card X :=
          dvd_trans (Nat.gcd_dvd_right _ _) hi1_dvd_orbit
        have hsub := Nat.dvd_sub hright hleft
        have hXpos : 0 < Nat.card X := Nat.card_pos
        have hdiff : 2 * Nat.card X - 2 * (Nat.card X - 1) = 2 := by
          omega
        rwa [hdiff] at hsub
      let c := Nat.lcm (p ^ m * Nat.card (Z i0))
        (Nat.lcm (2 * Nat.card (Z i0)) (2 * Nat.card (Z i1)))
      have hi0_factor :
          (2 * Nat.card (Z i0)) * (NZ i0).index = Nat.card H := by
        calc
          (2 * Nat.card (Z i0)) * (NZ i0).index =
              (Nat.card (Z i0) * 2) * (NZ i0).index := by ring
          _ = (Nat.card (Z i0) * s i0) * (NZ i0).index := by
            rw [hs_two i0]
          _ = Nat.card H := hz_index_factor i0
      have hi1_factor :
          (2 * Nat.card (Z i1)) * (NZ i1).index = Nat.card H := by
        calc
          (2 * Nat.card (Z i1)) * (NZ i1).index =
              (Nat.card (Z i1) * 2) * (NZ i1).index := by ring
          _ = (Nat.card (Z i1) * s i1) * (NZ i1).index := by
            rw [hs_two i1]
          _ = Nat.card H := hz_index_factor i1
      have hqa_dvd_c : p ^ m * Nat.card (Z i0) ∣ c := by
        exact Nat.dvd_lcm_left _ _
      have h2a_dvd_c : 2 * Nat.card (Z i0) ∣ c := by
        exact dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_right _ _)
      have h2b_dvd_c : 2 * Nat.card (Z i1) ∣ c := by
        exact dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_right _ _)
      have hc_dvd_H : c ∣ Nat.card H := by
        apply Nat.lcm_dvd
        · exact ⟨NP.index, hNP_index_factor.symm⟩
        · apply Nat.lcm_dvd
          · exact ⟨(NZ i0).index, hi0_factor.symm⟩
          · exact ⟨(NZ i1).index, hi1_factor.symm⟩
      have hquotient_dvd_NP : Nat.card H / c ∣ NP.index := by
        have hdiv := Nat.div_dvd_div_left hc_dvd_H hqa_dvd_c
        have hindex : NP.index =
            Nat.card H / (p ^ m * Nat.card (Z i0)) :=
          Nat.eq_div_of_mul_eq_right
            (Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_of_lt hpm_gt)
              (Nat.card_pos (α := Z i0)))) hNP_index_factor
        rwa [← hindex] at hdiv
      have hquotient_dvd_NZi0 : Nat.card H / c ∣ (NZ i0).index := by
        have hdiv := Nat.div_dvd_div_left hc_dvd_H h2a_dvd_c
        have hindex : (NZ i0).index =
            Nat.card H / (2 * Nat.card (Z i0)) :=
          Nat.eq_div_of_mul_eq_right
            (Nat.ne_of_gt (Nat.mul_pos (by norm_num)
              (Nat.card_pos (α := Z i0)))) hi0_factor
        rwa [← hindex] at hdiv
      have hquotient_dvd_NZi1 : Nat.card H / c ∣ (NZ i1).index := by
        have hdiv := Nat.div_dvd_div_left hc_dvd_H h2b_dvd_c
        have hindex : (NZ i1).index =
            Nat.card H / (2 * Nat.card (Z i1)) :=
          Nat.eq_div_of_mul_eq_right
            (Nat.ne_of_gt (Nat.mul_pos (by norm_num)
              (Nat.card_pos (α := Z i1)))) hi1_factor
        rwa [← hindex] at hdiv
      have hsum_pair :
          (∑ i, term i) = term i0 + term i1 := by
        rw [← huniv_pair]
        simp [hi0_ne_i1]
      have hcount_pair : Nat.card H =
          1 + (p ^ m - 1) * NP.index +
            (Nat.card (Z i0) - 1) * (NZ i0).index +
            (Nat.card (Z i1) - 1) * (NZ i1).index := by
        rw [hpartition_count, hsum_pair]
        simp only [term]
        ring
      have hquotient_dvd_tail : Nat.card H / c ∣
          (p ^ m - 1) * NP.index +
            (Nat.card (Z i0) - 1) * (NZ i0).index +
            (Nat.card (Z i1) - 1) * (NZ i1).index := by
        exact Nat.dvd_add
          (Nat.dvd_add
            (dvd_mul_of_dvd_right hquotient_dvd_NP _)
            (dvd_mul_of_dvd_right hquotient_dvd_NZi0 _))
          (dvd_mul_of_dvd_right hquotient_dvd_NZi1 _)
      have hquotient_dvd_H : Nat.card H / c ∣ Nat.card H :=
        Nat.div_dvd_of_dvd hc_dvd_H
      have hquotient_dvd_one : Nat.card H / c ∣ 1 := by
        have hsub := Nat.dvd_sub hquotient_dvd_H hquotient_dvd_tail
        have htail_eq : Nat.card H -
            ((p ^ m - 1) * NP.index +
              (Nat.card (Z i0) - 1) * (NZ i0).index +
              (Nat.card (Z i1) - 1) * (NZ i1).index) = 1 := by
          omega
        rwa [htail_eq] at hsub
      have hquotient_one : Nat.card H / c = 1 :=
        Nat.eq_one_of_dvd_one hquotient_dvd_one
      have hH_eq_c : Nat.card H = c := by
        have hmul := Nat.div_mul_cancel hc_dvd_H
        rw [hquotient_one, one_mul] at hmul
        exact hmul.symm
      have hPNcard : Nat.card PN = p ^ m := by
        calc
          Nat.card PN = Nat.card P :=
            Nat.card_congr
              (Subgroup.subgroupOfEquivOfLe Subgroup.le_normalizer).toEquiv
          _ = p ^ m := hPm
      have hPNindex : PN.index = Nat.card (Z i0) := by
        have hmul := PN.card_mul_index
        rw [hPNcard, hNPcard] at hmul
        exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt hpm_gt) hmul
      have hPN_coprime_index : Nat.Coprime (Nat.card PN) PN.index := by
        rw [hPNcard, hPNindex]
        exact (hcoprime i0).pow_left m
      obtain ⟨C, hcomp⟩ :=
        Subgroup.exists_right_complement'_of_coprime hPN_coprime_index
      have hCcyclic : IsCyclic C := by
        let eC : NP ⧸ PN ≃* C := hcomp.symm.QuotientMulEquiv
        let : IsCyclic (NP ⧸ PN) := hquotient_cyclic
        exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
      have hCcard : Nat.card C = Nat.card (Z i0) := by
        calc
          Nat.card C = PN.index := hcomp.symm.index_eq_card.symm
          _ = Nat.card (Z i0) := hPNindex
      let : IsCyclic C := hCcyclic
      obtain ⟨cgen, hcgen⟩ := IsCyclic.exists_generator (α := C)
      have hcgen_ne_one : cgen ≠ 1 := by
        intro hc
        have hsub : Subsingleton C := by
          constructor
          intro x y
          rcases hcgen x with ⟨i, hi⟩
          rcases hcgen y with ⟨j, hj⟩
          rw [hc] at hi hj
          simp only [one_zpow] at hi hj
          exact hi.symm.trans hj
        have hcard_one : Nat.card C = 1 := Nat.card_eq_one_iff_unique.mpr
          ⟨hsub, ⟨1⟩⟩
        rw [hCcard] at hcard_one
        exact (hnontrivial i0).ne hcard_one.symm
      let cN : NP := (cgen : C)
      have hcN_not_PN : cN ∉ PN := by
        intro hcPN
        have hcC : cN ∈ C := cgen.property
        have hc_one : cN = 1 :=
          Subgroup.disjoint_def.mp hcomp.disjoint hcPN hcC
        exact hcgen_ne_one (Subtype.ext hc_one)
      have hcN_not_U : conjH (cN : H) ∉ U := by
        intro hcU
        exact hcN_not_PN ((hU_preimage cN).mp hcU)
      obtain ⟨u, huU, hc_torus⟩ :=
        hB_conjugate_torus (conjH (cN : H))
          (hNP_maps_B cN) hcN_not_U
      rcases hc_torus with ⟨t, htT, ht⟩
      change u * t * u⁻¹ = conjH (cN : H) at ht
      let conjH' : H →* PSL2MatrixGroup F :=
        (MulAut.conj u⁻¹).toMonoidHom.comp conjH
      have hconjH'_injective : Function.Injective conjH' :=
        (MulAut.conj u⁻¹).injective.comp hconjH_injective
      have hP_map_conjH'_le_U : (P : Subgroup H).map conjH' ≤ U := by
        rintro y ⟨x, hxP, rfl⟩
        change u⁻¹ * conjH x * (u⁻¹)⁻¹ ∈ U
        exact U.mul_mem
          (U.mul_mem (U.inv_mem huU)
            (hP_map_conjH_le_U (Subgroup.mem_map_of_mem conjH hxP)))
          (by simpa using huU)
      have hcgen_image : conjH' (cN : H) = t := by
        dsimp only [conjH']
        change u⁻¹ * conjH (cN : H) * (u⁻¹)⁻¹ = t
        rw [← ht]
        group
      rw [hT_range] at htT
      rcases htT with ⟨r, hr⟩
      have hcgen_split : conjH' (cN : H) = splitTorus r := by
        rw [hcgen_image, hr]
      let P0 : Subgroup (PSL2MatrixGroup F) :=
        (P : Subgroup H).map conjH'
      let W : AddSubgroup F :=
        { carrier := {x | unipotent x ∈ P0}
          zero_mem' := by
            change unipotent 0 ∈ P0
            simp
          add_mem' := by
            intro x y hx hy
            change unipotent (x + y) ∈ P0
            rw [unipotent.map_add_eq_mul]
            exact P0.mul_mem hx hy
          neg_mem' := by
            intro x hx
            change unipotent (-x) ∈ P0
            rw [unipotent.map_neg_eq_inv]
            exact P0.inv_mem hx }
      have hWcard : Nat.card W = p ^ m := by
        let eW : W ≃ P0 := Equiv.ofBijective
          (fun x : W => (⟨unipotent (x : F), x.property⟩ : P0)) (by
            constructor
            · intro x y hxy
              apply Subtype.ext
              apply h_unipotent_injective
              exact congrArg Subtype.val hxy
            · intro y
              have hyU : (y : PSL2MatrixGroup F) ∈ U := by
                apply hP_map_conjH'_le_U
                exact y.property
              rw [hU_range] at hyU
              rcases hyU with ⟨x, hx⟩
              refine ⟨⟨x, ?_⟩, ?_⟩
              · change unipotent.toMonoidHom x ∈ P0
                rw [hx]
                exact y.property
              · apply Subtype.ext
                exact hx)
        calc
          Nat.card W = Nat.card P0 := Nat.card_congr eW
          _ = Nat.card P :=
            Subgroup.card_map_of_injective hconjH'_injective
          _ = p ^ m := hPm
      have hW_ne_bot : W ≠ ⊥ := by
        rw [← AddSubgroup.one_lt_card_iff_ne_bot, hWcard]
        exact hpm_gt
      obtain ⟨x0, hx0_ne_zero⟩ :=
        AddSubgroup.ne_bot_iff_exists_ne_zero.mp hW_ne_bot
      have hx0_val_ne_zero : (x0 : F) ≠ 0 := by
        intro hx
        exact hx0_ne_zero (Subtype.ext hx)
      have hx0_unipotent_ne_one : unipotent (x0 : F) ≠ 1 := by
        intro hx
        have hxzero := h_unipotent_injective
          (hx.trans unipotent.map_zero_eq_one.symm)
        exact hx0_ne_zero (Subtype.ext hxzero)
      have hlambda_mem_W :
          ∀ x : F, x ∈ W → (r : F) ^ 2 * x ∈ W := by
        intro x hxW
        change unipotent ((r : F) ^ 2 * x) ∈ P0
        rw [← hsplit_conj]
        rcases hxW with ⟨y, hyP, hy⟩
        have hc_normalizes :
            (cN : H) ∈ Subgroup.normalizer (P : Set H) := cN.property
        have hcyP :
            (cN : H) * y * (cN : H)⁻¹ ∈ (P : Subgroup H) :=
          (Subgroup.mem_normalizer_iff.mp hc_normalizes y).mp hyP
        refine ⟨(cN : H) * y * (cN : H)⁻¹, hcyP, ?_⟩
        rw [map_mul, map_mul, map_inv, hcgen_split, hy]
      let K : Subfield F := h826_scalarStabilizer W
      have hlambda_mem_K : (r : F) ^ 2 ∈ K := hlambda_mem_W
      have hK_le_W_card : Nat.card K ≤ Nat.card W := by
        let φ : K → W := fun a =>
          ⟨(a : F) * (x0 : F), a.property (x0 : F) x0.property⟩
        have hφinj : Function.Injective φ := by
          intro a b hab
          apply Subtype.ext
          have hval := congrArg Subtype.val hab
          exact mul_right_cancel₀ hx0_val_ne_zero hval
        exact Nat.card_le_card_of_injective φ hφinj
      have hK_le_q : Nat.card K ≤ p ^ m := by
        rw [← hWcard]
        exact hK_le_W_card
      have hcgen_order : orderOf cgen = Nat.card C :=
        orderOf_eq_card_of_forall_mem_zpowers hcgen
      have hsplit_order :
          orderOf (splitTorus r) = Nat.card (Z i0) := by
        calc
          orderOf (splitTorus r) = orderOf (conjH' (cN : H)) := by
            rw [hcgen_split]
          _ = orderOf (cN : H) :=
            orderOf_injective conjH' hconjH'_injective (cN : H)
          _ = orderOf cN := Subgroup.orderOf_coe cN
          _ = orderOf cgen := Subgroup.orderOf_coe cgen
          _ = Nat.card C := hcgen_order
          _ = Nat.card (Z i0) := hCcard
      let lambdaU : Fˣ := r ^ 2
      have hsplit_pow_fixed (j : ℕ) :
          (splitTorus r) ^ j * unipotent (x0 : F) *
              ((splitTorus r) ^ j)⁻¹ =
            unipotent ((lambdaU ^ j : Fˣ) * (x0 : F)) := by
        calc
          (splitTorus r) ^ j * unipotent (x0 : F) *
                ((splitTorus r) ^ j)⁻¹ =
              splitTorus (r ^ j) * unipotent (x0 : F) *
                (splitTorus (r ^ j))⁻¹ := by rw [map_pow]
          _ = unipotent (((r ^ j : Fˣ) : F) ^ 2 * (x0 : F)) :=
            hsplit_conj (r ^ j) (x0 : F)
          _ = unipotent ((lambdaU ^ j : Fˣ) * (x0 : F)) := by
            congr 2
            simp only [lambdaU, Units.val_pow_eq_pow_val]
            ring
      have hlambda_pow_of_split_pow {j : ℕ}
          (hj : (splitTorus r) ^ j = 1) :
          lambdaU ^ j = 1 := by
        have hfix := hsplit_pow_fixed j
        rw [hj] at hfix
        simp only [one_mul, mul_one, inv_one] at hfix
        have hcoord :
            (x0 : F) = (lambdaU ^ j : Fˣ) * (x0 : F) :=
          h_unipotent_injective hfix
        apply Units.ext
        apply mul_right_cancel₀ hx0_val_ne_zero
        simpa using hcoord.symm
      have hsplit_pow_of_lambda_pow {j : ℕ}
          (hj : lambdaU ^ j = 1) :
          (splitTorus r) ^ j = 1 := by
        have hfix := hsplit_pow_fixed j
        rw [hj] at hfix
        simp only [Units.val_one, one_mul] at hfix
        have hsplit_mem : splitTorus r ∈ T := by
          rw [hT_range]
          exact ⟨r, rfl⟩
        rcases hT_fixedPointFree
            ((splitTorus r) ^ j) (T.pow_mem hsplit_mem j)
            (unipotent (x0 : F))
            (hP_map_conjH'_le_U x0.property) hfix with ht | hx
        · exact ht
        · exact (hx0_unipotent_ne_one hx).elim
      have hlambda_order :
          orderOf lambdaU = Nat.card (Z i0) := by
        apply Nat.dvd_antisymm
        · apply orderOf_dvd_of_pow_eq_one
          apply hlambda_pow_of_split_pow
          rw [← hsplit_order]
          exact pow_orderOf_eq_one (splitTorus r)
        · rw [← hsplit_order]
          apply orderOf_dvd_of_pow_eq_one
          apply hsplit_pow_of_lambda_pow
          exact pow_orderOf_eq_one lambdaU
      let lambdaK0 : K := ⟨(lambdaU : F), hlambda_mem_K⟩
      have hlambdaK0_ne_zero : lambdaK0 ≠ 0 := by
        intro hzero
        have hval := congrArg Subtype.val hzero
        exact Units.ne_zero lambdaU hval
      let lambdaK : Kˣ := Units.mk0 lambdaK0 hlambdaK0_ne_zero
      let inclUnits : Kˣ →* Fˣ :=
        Units.map (K.subtype : K →+* F)
      have hinclUnits_injective : Function.Injective inclUnits :=
        Units.map_injective K.subtype_injective
      have hlambda_map :
          inclUnits lambdaK = lambdaU := by
        apply Units.ext
        rfl
      have hlambdaK_order :
          orderOf lambdaK = Nat.card (Z i0) := by
        calc
          orderOf lambdaK = orderOf (inclUnits lambdaK) :=
            (orderOf_injective inclUnits hinclUnits_injective lambdaK).symm
          _ = orderOf lambdaU := congrArg orderOf hlambda_map
          _ = Nat.card (Z i0) := hlambda_order
      have hKunits_card : Nat.card Kˣ = Nat.card K - 1 := by
        let : Fintype K := Fintype.ofFinite K
        simpa [Nat.card_eq_fintype_card] using Fintype.card_units K
      have hCcard_dvd_K_sub_one : Nat.card (Z i0) ∣ Nat.card K - 1 := by
        rw [← hKunits_card, ← hlambdaK_order]
        exact orderOf_dvd_natCard lambdaK
      have hK_lower : Nat.card (Z i0) + 1 ≤ Nat.card K := by
        have hKcard_gt : 1 < Nat.card K := Finite.one_lt_card
        have hle := Nat.le_of_dvd (by omega) hCcard_dvd_K_sub_one
        calc
          Nat.card (Z i0) + 1 ≤ (Nat.card K - 1) + 1 :=
            Nat.add_le_add_right hle 1
          _ = Nat.card K := Nat.sub_add_cancel hKcard_gt.le
      let Point := ℙ F (Fin 2 → F)
      let inf : Point :=
        Projectivization.mk F ![(1 : F), 0] (by simp)
      let zero : Point :=
        Projectivization.mk F ![(0 : F), 1] (by simp)
      let affine (x : F) : Point :=
        Projectivization.mk F ![x, 1] (by simp)
      obtain ⟨rho, hrho, hrho_apply, _hrho_two_transitive⟩ :=
        huppert_II_6_11_projective_action (K := F) 2 (by omega)
      let : MulAction (PSL2MatrixGroup F) Point :=
        MulAction.compHom Point rho
      have hunipotent_fixes_inf (x : F) :
          unipotent x • inf = inf := by
        rw [hunipotent_matrix]
        change rho
            (QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F)) inf = inf
        rw [hrho_apply]
        dsimp only [inf]
        rw [Projectivization.smul_mk]
        apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
        refine ⟨1, ?_⟩
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct]
      have hsplit_fixes_inf (a : Fˣ) :
          splitTorus a • inf = inf := by
        rw [hsplitTorus_matrix]
        change rho
            (QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![(a : F), 0; 0, (a⁻¹ : F)],
                  by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F)) inf = inf
        rw [hrho_apply]
        dsimp only [inf]
        rw [Projectivization.smul_mk]
        apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
        refine ⟨(a : F), ?_⟩
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct]
      have hsplit_fixes_zero (a : Fˣ) :
          splitTorus a • zero = zero := by
        rw [hsplitTorus_matrix]
        change rho
            (QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![(a : F), 0; 0, (a⁻¹ : F)],
                  by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F)) zero = zero
        rw [hrho_apply]
        dsimp only [zero]
        rw [Projectivization.smul_mk]
        apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
        refine ⟨(a⁻¹ : F), ?_⟩
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct]
      have hunipotent_affine (w x : F) :
          unipotent w • affine x = affine (x + w) := by
        rw [hunipotent_matrix]
        change rho
            (QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![1, w; 0, 1], by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F)) (affine x) =
          affine (x + w)
        rw [hrho_apply]
        dsimp only [affine]
        rw [Projectivization.smul_mk]
        apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
        refine ⟨1, ?_⟩
        ext i
        fin_cases i <;>
          simp [Matrix.mulVec, dotProduct, add_comm]
      have hunipotent_fixed_eq_inf
          (w : F) (hw : w ≠ 0) (z : Point)
          (hfix : unipotent w • z = z) :
          z = inf := by
        rw [← Projectivization.mk_rep z] at hfix
        rw [hunipotent_matrix] at hfix
        change rho
            (QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![1, w; 0, 1], by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F))
              (Projectivization.mk F z.rep z.rep_nonzero) =
            Projectivization.mk F z.rep z.rep_nonzero at hfix
        rw [hrho_apply, Projectivization.smul_mk] at hfix
        rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hfix with
          ⟨a, ha⟩
        have h0 := congrFun ha (0 : Fin 2)
        have h1 := congrFun ha (1 : Fin 2)
        simp [Matrix.mulVec, dotProduct] at h0 h1
        by_cases hz1 : z.rep 1 = 0
        · rw [← Projectivization.mk_rep z]
          dsimp only [inf]
          apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
          refine ⟨z.rep 0, ?_⟩
          ext i
          fin_cases i
          · simp
          · simp [hz1]
        · have ha_one : a = 1 := by
            apply mul_right_cancel₀ hz1
            simpa using h1
          rw [ha_one, one_mul] at h0
          have hprod : w * z.rep 1 = 0 := by
            linear_combination -h0
          exact (mul_ne_zero hw hz1 hprod).elim
      have hB_fixes_inf :
          U ⊔ T ≤ MulAction.stabilizer (PSL2MatrixGroup F) inf := by
        apply sup_le
        · intro g hg
          rw [MulAction.mem_stabilizer_iff]
          rw [hU_range] at hg
          rcases hg with ⟨x, rfl⟩
          exact hunipotent_fixes_inf x
        · intro g hg
          rw [MulAction.mem_stabilizer_iff]
          rw [hT_range] at hg
          rcases hg with ⟨a, rfl⟩
          exact hsplit_fixes_inf a
      have hfix_inf_mem_B
          (g : PSL2MatrixGroup F) (hfix : g • inf = inf) :
          g ∈ U ⊔ T := by
        refine QuotientGroup.induction_on g ?_ hfix
        intro A hAfix
        have hA10 :
            (A : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 := by
          change rho
              (QuotientGroup.mk'
                (Subgroup.center
                  (Matrix.SpecialLinearGroup (Fin 2) F)) A) inf = inf at hAfix
          rw [hrho_apply] at hAfix
          dsimp only [inf] at hAfix
          rw [Projectivization.smul_mk] at hAfix
          rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hAfix with
            ⟨a, ha⟩
          have h1 := congrFun ha (1 : Fin 2)
          simpa [Matrix.GeneralLinearGroup.toLin_apply,
            Matrix.mulVec, dotProduct] using h1.symm
        have hdet :
            (A : Matrix (Fin 2) (Fin 2) F) 0 0 *
                (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := by
          have h := A.property
          rw [Matrix.det_fin_two, hA10, mul_zero, sub_zero] at h
          exact h
        have ha_zero :
            (A : Matrix (Fin 2) (Fin 2) F) 0 0 ≠ 0 :=
          left_ne_zero_of_mul_eq_one hdet
        let aU : Fˣ :=
          Units.mk0 ((A : Matrix (Fin 2) (Fin 2) F) 0 0) ha_zero
        have hd_inv :
            (A : Matrix (Fin 2) (Fin 2) F) 1 1 = (aU⁻¹ : F) := by
          simpa [aU] using eq_inv_of_mul_eq_one_right hdet
        let Bsl : Matrix.SpecialLinearGroup (Fin 2) F :=
          ⟨!![1,
              (A : Matrix (Fin 2) (Fin 2) F) 0 1 *
                (A : Matrix (Fin 2) (Fin 2) F) 0 0;
              0, 1], by simp [Matrix.det_fin_two]⟩
        let Dsl : Matrix.SpecialLinearGroup (Fin 2) F :=
          ⟨!![(aU : F), 0; 0, (aU⁻¹ : F)],
            by simp [Matrix.det_fin_two]⟩
        have hfactor : A = Bsl * Dsl := by
          apply Subtype.ext
          ext i j
          fin_cases i <;> fin_cases j
          · simp [Bsl, Dsl, Matrix.mul_apply, aU]
          · simp [Bsl, Dsl, Matrix.mul_apply, aU, ha_zero]
          · simpa [Bsl, Dsl, Matrix.mul_apply, aU] using hA10
          · simpa [Bsl, Dsl, Matrix.mul_apply, aU] using hd_inv
        have hBsl :
            QuotientGroup.mk'
                (Subgroup.center
                  (Matrix.SpecialLinearGroup (Fin 2) F)) Bsl =
              unipotent
                ((A : Matrix (Fin 2) (Fin 2) F) 0 1 *
                  (A : Matrix (Fin 2) (Fin 2) F) 0 0) := by
          rw [hunipotent_matrix]
        have hDsl :
            QuotientGroup.mk'
                (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F)) Dsl =
              splitTorus aU := by
          rw [hsplitTorus_matrix]
        change QuotientGroup.mk'
            (Subgroup.center
              (Matrix.SpecialLinearGroup (Fin 2) F)) A ∈ U ⊔ T
        rw [hfactor, map_mul, hBsl, hDsl]
        exact (U ⊔ T).mul_mem
          ((show U ≤ U ⊔ T from le_sup_left)
            (by rw [hU_range]; exact ⟨_, rfl⟩))
          ((show T ≤ U ⊔ T from le_sup_right)
            (by rw [hT_range]; exact ⟨_, rfl⟩))
      have hmem_NP_of_image_mem_B
          (g : H) (hgB : conjH' g ∈ U ⊔ T) :
          g ∈ NP := by
        let Qg : Subgroup H :=
          (P : Subgroup H).map (MulAut.conj g).toMonoidHom
        have hg_normalizes_U :
            conjH' g ∈ Subgroup.normalizer (U : Set (PSL2MatrixGroup F)) :=
          hB_le_normalizer hgB
        have hQg_map_le_U : Qg.map conjH' ≤ U := by
          rintro y ⟨z, ⟨x, hxP, rfl⟩, rfl⟩
          change conjH' (g * x * g⁻¹) ∈ U
          rw [map_mul, map_mul, map_inv]
          exact
            (Subgroup.mem_normalizer_iff.mp hg_normalizes_U
              (conjH' x)).mp
              (hP_map_conjH'_le_U
                (Subgroup.mem_map_of_mem conjH' hxP))
        have hP_normalizes_Qg :
            (P : Subgroup H) ≤ Subgroup.normalizer (Qg : Set H) := by
          intro x hxP
          rw [Subgroup.mem_normalizer_iff]
          intro y
          have hxU : conjH' x ∈ U :=
            hP_map_conjH'_le_U (Subgroup.mem_map_of_mem conjH' hxP)
          have hzU (z : H) (hz : z ∈ Qg) : conjH' z ∈ U :=
            hQg_map_le_U (Subgroup.mem_map_of_mem conjH' hz)
          have hcomm (z : H) (hz : z ∈ Qg) : Commute x z := by
            let : IsMulCommutative U := hU_commutative
            apply hconjH'_injective
            simpa only [map_mul] using setLike_mul_comm hxU (hzU z hz)
          constructor
          · intro hy
            have hxy : x * y * x⁻¹ = y := by
              calc
                x * y * x⁻¹ = y * x * x⁻¹ := by
                  rw [(hcomm y hy).eq]
                _ = y := by simp
            rwa [hxy]
          · intro hy
            have hzcomm : Commute x (x * y * x⁻¹) :=
              hcomm (x * y * x⁻¹) hy
            have hy_eq : y = x * y * x⁻¹ := by
              calc
                y = x⁻¹ * (x * y * x⁻¹) * x := by group
                _ = x⁻¹ * (x * (x * y * x⁻¹)) := by
                  rw [mul_assoc, hzcomm.eq.symm]
                _ = x * y * x⁻¹ := by simp
            rw [hy_eq]
            exact hy
        have hQg_isPGroup : IsPGroup p Qg :=
          P.isPGroup'.map (MulAut.conj g).toMonoidHom
        have hsup_isPGroup :
            IsPGroup p ((P : Subgroup H) ⊔ Qg : Subgroup H) :=
          P.isPGroup'.to_sup_of_normal_right' hQg_isPGroup hP_normalizes_Qg
        have hsup_eq_P :
            (P : Subgroup H) ⊔ Qg = (P : Subgroup H) :=
          P.is_maximal' hsup_isPGroup le_sup_left
        have hQg_le_P : Qg ≤ (P : Subgroup H) := by
          calc
            Qg ≤ (P : Subgroup H) ⊔ Qg := le_sup_right
            _ = (P : Subgroup H) := hsup_eq_P
        have hQg_card : Nat.card Qg = Nat.card P :=
          Subgroup.card_map_of_injective (MulAut.conj g).injective
        have hQg_eq_P : Qg = (P : Subgroup H) :=
          Subgroup.eq_of_le_of_card_ge hQg_le_P (by rw [hQg_card])
        apply (Subgroup.conjAct_pointwise_smul_iff
          (H := (P : Subgroup H)) (g := g)).mp
        change Qg = (P : Subgroup H)
        exact hQg_eq_P
      let rhoH : H →* Equiv.Perm Point := rho.comp conjH'
      let : MulAction H Point := MulAction.compHom Point rhoH
      have hstabilizer_inf :
          MulAction.stabilizer H inf = NP := by
        ext g
        rw [MulAction.mem_stabilizer_iff]
        constructor
        · intro hfix
          apply hmem_NP_of_image_mem_B g
          apply hfix_inf_mem_B (conjH' g)
          exact hfix
        · intro hgNP
          have hgB0 : conjH (g : H) ∈ U ⊔ T :=
            hNP_maps_B ⟨g, hgNP⟩
          have hgB : conjH' g ∈ U ⊔ T := by
            change u⁻¹ * conjH g * (u⁻¹)⁻¹ ∈ U ⊔ T
            exact (U ⊔ T).mul_mem
              ((U ⊔ T).mul_mem
                ((show U ≤ U ⊔ T from le_sup_left) (U.inv_mem huU)) hgB0)
              ((show U ≤ U ⊔ T from le_sup_left) (by simpa using huU))
          apply hB_fixes_inf
          exact hgB
      let S := MulAction.orbit H inf
      let baseS : S := ⟨inf, MulAction.mem_orbit_self inf⟩
      have hstabilizer_base :
          MulAction.stabilizer H baseS = NP := by
        ext g
        rw [MulAction.mem_stabilizer_iff]
        constructor
        · intro hfix
          have hfix_val := congrArg Subtype.val hfix
          have : g • inf = inf := by
            rw [MulAction.orbit.coe_smul] at hfix_val
            exact hfix_val
          rw [← MulAction.mem_stabilizer_iff, hstabilizer_inf] at this
          exact this
        · intro hg
          apply Subtype.ext
          change g • inf = inf
          rw [← MulAction.mem_stabilizer_iff, hstabilizer_inf]
          exact hg
      have hsplit_fixed_eq_inf_or_zero
          (a : Fˣ) (ha : splitTorus a ≠ 1) (z : Point)
          (hfix : splitTorus a • z = z) :
          z = inf ∨ z = zero := by
        rw [← Projectivization.mk_rep z] at hfix
        rw [hsplitTorus_matrix] at hfix
        change rho
            (QuotientGroup.mk'
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (⟨!![(a : F), 0; 0, (a⁻¹ : F)],
                  by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F))
              (Projectivization.mk F z.rep z.rep_nonzero) =
            Projectivization.mk F z.rep z.rep_nonzero at hfix
        rw [hrho_apply, Projectivization.smul_mk] at hfix
        rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hfix with
          ⟨c0, hc0⟩
        have h0 := congrFun hc0 (0 : Fin 2)
        have h1 := congrFun hc0 (1 : Fin 2)
        simp [Matrix.mulVec, dotProduct] at h0 h1
        by_cases hz0 : z.rep 0 = 0
        · right
          rw [← Projectivization.mk_rep z]
          dsimp only [zero]
          apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
          refine ⟨z.rep 1, ?_⟩
          ext i
          fin_cases i
          · simp [hz0]
          · simp
        · by_cases hz1 : z.rep 1 = 0
          · left
            rw [← Projectivization.mk_rep z]
            dsimp only [inf]
            apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
            refine ⟨z.rep 0, ?_⟩
            ext i
            fin_cases i
            · simp
            · simp [hz1]
          · exfalso
            have hc_eq_a : c0 = (a : F) := by
              apply mul_right_cancel₀ hz0
              simpa using h0
            have hc_eq_ainv : c0 = (a⁻¹ : F) := by
              apply mul_right_cancel₀ hz1
              simpa using h1
            have ha_sq : (a : F) ^ 2 = 1 := by
              have hai : (a : F) = (a⁻¹ : F) :=
                hc_eq_a.symm.trans hc_eq_ainv
              calc
                (a : F) ^ 2 = (a : F) * (a : F) := pow_two _
                _ = (a : F) * (a⁻¹ : F) :=
                  congrArg (fun z : F => (a : F) * z) hai
                _ = 1 := mul_inv_cancel₀ (Units.ne_zero a)
            have hfix_x0 :
                splitTorus a * unipotent (x0 : F) *
                    (splitTorus a)⁻¹ =
                  unipotent (x0 : F) := by
              rw [hsplit_conj, ha_sq, one_mul]
            have haT : splitTorus a ∈ T := by
              rw [hT_range]
              exact ⟨a, rfl⟩
            rcases hT_fixedPointFree
                (splitTorus a) haT (unipotent (x0 : F))
                (hP_map_conjH'_le_U x0.property) hfix_x0 with ha1 | hx1
            · exact ha ha1
            · exact hx0_unipotent_ne_one hx1
      have hzero_mem_S
          (hS_card : Nat.card S = p ^ m + 1) :
          zero ∈ S := by
        by_contra hzero_not
        let cToH : C →* H := NP.subtype.comp C.subtype
        let : MulAction C S := MulAction.compHom S cToH
        have hbase_fixed (d : C) : d • baseS = baseS := by
          apply Subtype.ext
          change (cToH d) • inf = inf
          apply MulAction.mem_stabilizer_iff.mp
          rw [hstabilizer_inf]
          exact (d : NP).property
        let S0 : SubMulAction C S :=
          { carrier := {y | y ≠ baseS}
            smul_mem' := by
              intro d y hy hdy
              apply hy
              calc
                y = d⁻¹ • (d • y) := (inv_smul_smul d y).symm
                _ = d⁻¹ • baseS := congrArg (fun z : S => d⁻¹ • z) hdy
                _ = baseS := hbase_fixed d⁻¹ }
        have hstab (y : S0) :
            MulAction.stabilizer C y = ⊥ := by
          rw [eq_bot_iff]
          intro d hd
          by_contra hd_ne_one
          have hdy : d • (y : S) = (y : S) := by
            have hdy0 : d • y = y :=
              MulAction.mem_stabilizer_iff.mp hd
            simpa only [SubMulAction.val_smul] using
              congrArg Subtype.val hdy0
          have hpoint_fixed :
              conjH' (cToH d) • ((y : S) : Point) = ((y : S) : Point) := by
            have hval := congrArg Subtype.val hdy
            exact hval
          rcases hcgen d with ⟨j, hj⟩
          have himage :
              conjH' (cToH d) = splitTorus (r ^ j) := by
            calc
              conjH' (cToH d) = conjH' (cToH (cgen ^ j)) := by rw [← hj]
              _ = (conjH' (cToH cgen)) ^ j := map_zpow conjH' _ _
              _ = (splitTorus r) ^ j := by
                have hcToH : cToH cgen = (cN : H) := rfl
                rw [hcToH, hcgen_split]
              _ = splitTorus (r ^ j) := (map_zpow splitTorus r j).symm
          have himage_ne : splitTorus (r ^ j) ≠ 1 := by
            intro himage_one
            apply hd_ne_one
            apply Subtype.ext
            apply Subtype.ext
            apply hconjH'_injective
            change conjH' (cToH d) = conjH' (cToH 1)
            rw [himage, himage_one]
            exact (map_one conjH').symm
          have hfixed_cases :=
            hsplit_fixed_eq_inf_or_zero (r ^ j) himage_ne
              ((y : S) : Point) (by rwa [← himage])
          rcases hfixed_cases with hyinf | hyzero
          · apply y.property
            apply Subtype.ext
            exact hyinf
          · apply hzero_not
            rw [← hyzero]
            exact (y : S).property
        have hC_dvd_S0 : Nat.card C ∣ Nat.card S0 := by
          have hcard :=
            Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hstab)
          rw [Nat.card_prod] at hcard
          exact ⟨Nat.card (Quotient (MulAction.orbitRel C S0)), by
            rw [mul_comm]
            exact hcard⟩
        have hS0card : Nat.card S0 = p ^ m := by
          have hsub : Nat.card S0 = Nat.card S - 1 := by
            change Nat.card {y : S // y ≠ baseS} = Nat.card S - 1
            let : Fintype S := Fintype.ofFinite S
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            simp
          rw [hsub, hS_card]
          omega
        have hzi0_dvd_q : Nat.card (Z i0) ∣ p ^ m := by
          rw [← hCcard, ← hS0card]
          exact hC_dvd_S0
        have hzi0_dvd_one : Nat.card (Z i0) ∣ 1 := by
          have hsub := Nat.dvd_sub hzi0_dvd_q hi0_dvd_sub_one
          have hdiff : p ^ m - (p ^ m - 1) = 1 := by omega
          rwa [hdiff] at hsub
        have hzi0_one := Nat.eq_one_of_dvd_one hzi0_dvd_one
        exact (hnontrivial i0).ne hzi0_one.symm
      have haffine_injective : Function.Injective affine := by
        intro x y hxy
        dsimp only [affine] at hxy
        rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hxy with
          ⟨a, ha⟩
        have h0 := congrFun ha (0 : Fin 2)
        have h1 := congrFun ha (1 : Fin 2)
        simp at h1
        simpa [h1] using h0.symm
      have hsubline_swap
          (hS_card : Nat.card S = p ^ m + 1) :
          ∃ h : H,
            h • inf = zero ∧ h • zero = inf ∧
            (∀ z : S, (z : Point) ≠ inf →
              ∃ w : W, (z : Point) = affine (w : F)) ∧
            NP ⊔ Subgroup.zpowers h = ⊤ := by
        have hzeroS : zero ∈ S := hzero_mem_S hS_card
        have hzero_ne_inf : zero ≠ inf := by
          intro hzero_inf
          dsimp only [zero, inf] at hzero_inf
          rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp
              hzero_inf with ⟨a, ha⟩
          have h0 := congrFun ha (0 : Fin 2)
          have h1 := congrFun ha (1 : Fin 2)
          simp at h1
        let zeroS : S := ⟨zero, hzeroS⟩
        let S0 := {z : S // z ≠ baseS}
        have hS0card : Nat.card S0 = p ^ m := by
          have hsub : Nat.card S0 = Nat.card S - 1 := by
            change Nat.card {z : S // z ≠ baseS} = Nat.card S - 1
            let : Fintype S := Fintype.ofFinite S
            rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
            simp
          rw [hsub, hS_card]
          omega
        have haffine_mem_S (w : W) : affine (w : F) ∈ S := by
          rcases w.property with ⟨g, hgP, hg⟩
          rcases hzeroS with ⟨h0, hh0⟩
          change h0 • inf = zero at hh0
          refine ⟨g * h0, ?_⟩
          change (g * h0) • inf = affine (w : F)
          rw [mul_smul, hh0]
          change rho (conjH' g) zero = affine (w : F)
          rw [hg]
          change unipotent (w : F) • affine 0 = affine (w : F)
          simpa using hunipotent_affine (w : F) 0
        have haffine_ne_inf (w : W) : affine (w : F) ≠ inf := by
          intro hwi
          dsimp only [affine, inf] at hwi
          rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hwi with
            ⟨a, ha⟩
          have h1 := congrFun ha (1 : Fin 2)
          simp at h1
        let affineW : W → S0 := fun w =>
          ⟨⟨affine (w : F), haffine_mem_S w⟩, by
            intro heq
            apply haffine_ne_inf w
            exact congrArg Subtype.val heq⟩
        have haffineW_inj : Function.Injective affineW := by
          intro x y hxy
          apply Subtype.ext
          apply haffine_injective
          exact congrArg (fun z : S0 => ((z : S) : Point)) hxy
        have haffineW_card : Nat.card W = Nat.card S0 := by
          rw [hWcard, hS0card]
        have haffineW_surj : Function.Surjective affineW :=
          (Nat.bijective_iff_injective_and_card affineW).mpr
            ⟨haffineW_inj, haffineW_card⟩ |>.2
        have hcover :
            ∀ z : S, (z : Point) ≠ inf →
              ∃ w : W, (z : Point) = affine (w : F) := by
          intro z hz
          have hzbase : z ≠ baseS := by
            intro heq
            exact hz (congrArg Subtype.val heq)
          obtain ⟨w, hw⟩ := haffineW_surj ⟨z, hzbase⟩
          refine ⟨w, ?_⟩
          exact congrArg (fun y : S0 => ((y : S) : Point)) hw.symm
        have hP_trans :
            ∀ y z : S0, ∃ g : P, (g : H) • (y : S) = (z : S) := by
          intro y z
          obtain ⟨wy, hwy⟩ := hcover (y : S) (by
            intro hy
            exact y.property (Subtype.ext hy))
          obtain ⟨wz, hwz⟩ := hcover (z : S) (by
            intro hz
            exact z.property (Subtype.ext hz))
          have hdiff_mem : unipotent ((wz : F) - (wy : F)) ∈ P0 := by
            change (wz : F) - (wy : F) ∈ W
            exact W.sub_mem wz.property wy.property
          rcases hdiff_mem with ⟨g, hgP, hg⟩
          refine ⟨⟨g, hgP⟩, ?_⟩
          apply Subtype.ext
          change rho (conjH' g) ((y : S) : Point) = ((z : S) : Point)
          rw [hwy, hwz, hg]
          change unipotent ((wz : F) - (wy : F)) • affine (wy : F) =
            affine (wz : F)
          rw [hunipotent_affine]
          congr 2
          ring
        have htwo :
            MulAction.IsMultiplyPretransitive H S 2 := by
          rw [MulAction.is_two_pretransitive_iff]
          intro a b c d hab hcd
          let : MulAction.IsPretransitive H S := inferInstance
          obtain ⟨g, hg⟩ :=
            (inferInstance : MulAction.IsPretransitive H S).exists_smul_eq
              a baseS
          obtain ⟨k, hk⟩ :=
            (inferInstance : MulAction.IsPretransitive H S).exists_smul_eq
              baseS c
          have hgb : g • b ≠ baseS := by
            intro hgb
            exact hab (smul_left_cancel g (hg.trans hgb.symm))
          have hkd : k⁻¹ • d ≠ baseS := by
            intro hkd
            apply hcd
            calc
              c = k • baseS := hk.symm
              _ = k • (k⁻¹ • d) := by rw [hkd]
              _ = d := smul_inv_smul k d
          obtain ⟨p0, hp0⟩ :=
            hP_trans ⟨g • b, hgb⟩ ⟨k⁻¹ • d, hkd⟩
          refine ⟨k * (p0 : H) * g, ?_, ?_⟩
          · simp only [mul_smul]
            have hpbase : (p0 : H) • baseS = baseS := by
              apply Subtype.ext
              change (p0 : H) • inf = inf
              rw [← MulAction.mem_stabilizer_iff, hstabilizer_inf]
              exact Subgroup.le_normalizer p0.property
            rw [hg, hpbase, hk]
          · simp only [mul_smul]
            rw [hp0, smul_inv_smul]
        have hzeroS_ne_base : zeroS ≠ baseS := by
          intro heq
          exact hzero_ne_inf (congrArg Subtype.val heq)
        let : Nontrivial S :=
          ⟨⟨zeroS, baseS, hzeroS_ne_base⟩⟩
        have htwo' := (MulAction.is_two_pretransitive_iff.mp htwo)
          hzeroS_ne_base.symm hzeroS_ne_base
        rcases htwo' with ⟨h, hinf, hzero⟩
        have : MulAction.IsPreprimitive H S :=
          MulAction.isPreprimitive_of_is_two_pretransitive htwo
        have hcoatom :
            IsCoatom (MulAction.stabilizer H baseS) :=
          MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive H baseS
        rw [hstabilizer_base] at hcoatom
        have hgen : NP ⊔ Subgroup.zpowers h = ⊤ := by
          rcases hcoatom.le_iff.mp le_sup_left with htop | heq
          · exact htop
          · exfalso
            have hhNP : h ∈ NP := by
              rw [← heq]
              exact (show Subgroup.zpowers h ≤ NP ⊔ Subgroup.zpowers h from
                le_sup_right) (Subgroup.mem_zpowers h)
            have hhfix : h • inf = inf := by
              rw [← MulAction.mem_stabilizer_iff, hstabilizer_inf]
              exact hhNP
            exact hzero_ne_inf ((congrArg Subtype.val hinf).symm.trans hhfix)
        refine ⟨h, congrArg Subtype.val hinf,
          congrArg Subtype.val hzero, hcover, hgen⟩
      have hPGL_embedding
          (hKcard : Nat.card K = p ^ m)
          (hswap : H) (hswap_inf : hswap • inf = zero)
          (hswap_zero : hswap • zero = inf)
          (hcover : ∀ z : S, (z : Point) ≠ inf →
            ∃ w : W, (z : Point) = affine (w : F))
          (hgen : NP ⊔ Subgroup.zpowers hswap = ⊤) :
          ∃ phi : H →* Matrix.ProjGenLinGroup (Fin 2) K,
            Function.Injective phi ∧
              ∃ c : Matrix.ProjGenLinGroup (Fin 2) F, ∀ h : H,
                h826_pglMap K.subtype (phi h) =
                  c * h826_pslToPGL (h : PSL2MatrixGroup F) * c⁻¹ := by
        let scalarMap : K → W := fun a =>
          ⟨(a : F) * (x0 : F), a.property (x0 : F) x0.property⟩
        have hscalarMap_inj : Function.Injective scalarMap := by
          intro a b hab
          apply Subtype.ext
          have hval := congrArg Subtype.val hab
          exact mul_right_cancel₀ hx0_val_ne_zero hval
        have hscalarMap_card : Nat.card K = Nat.card W := by
          rw [hKcard, hWcard]
        have hscalarMap_surj : Function.Surjective scalarMap :=
          (Nat.bijective_iff_injective_and_card scalarMap).mpr
            ⟨hscalarMap_inj, hscalarMap_card⟩ |>.2
        have hW_span (w : W) :
            ∃ k : K, (w : F) = (k : F) * (x0 : F) := by
          obtain ⟨k, hk⟩ := hscalarMap_surj w
          exact ⟨k, congrArg Subtype.val hk.symm⟩
        have haffine_ne_inf (w : W) : affine (w : F) ≠ inf := by
          intro hwi
          dsimp only [affine, inf] at hwi
          rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hwi with
            ⟨a, ha⟩
          have h1 := congrFun ha (1 : Fin 2)
          simp at h1
        let D : GL (Fin 2) F :=
          Matrix.GeneralLinearGroup.mkOfDetNeZero
            !![(x0 : F), 0; 0, 1]
            (by simp [Matrix.det_fin_two, hx0_val_ne_zero])
        let Di : GL (Fin 2) F :=
          Matrix.GeneralLinearGroup.mkOfDetNeZero
            !![(x0 : F)⁻¹, 0; 0, 1]
            (by simp [Matrix.det_fin_two, hx0_val_ne_zero])
        have hDi : Di = D⁻¹ := by
          apply eq_inv_of_mul_eq_one_right
          apply Matrix.GeneralLinearGroup.ext
          intro i j
          fin_cases i <;> fin_cases j <;>
            simp [D, Di, Matrix.mul_apply, hx0_ne_zero]
        let iotaF : PSL2MatrixGroup F →*
            Matrix.ProjGenLinGroup (Fin 2) F :=
          h826_pslToPGL
        let dPGL : Matrix.ProjGenLinGroup (Fin 2) F :=
          Matrix.ProjGenLinGroup.mk D
        let toF : H →* Matrix.ProjGenLinGroup (Fin 2) F :=
          (MulAut.conj dPGL⁻¹).toMonoidHom.comp
            (iotaF.comp conjH')
        let j : Matrix.ProjGenLinGroup (Fin 2) K →*
            Matrix.ProjGenLinGroup (Fin 2) F :=
          h826_pglMap K.subtype
        have hj_injective : Function.Injective j :=
          h826_pglMap_injective K.subtype K.subtype_injective
        let L : Subgroup H := j.range.comap toF
        have hP_le_L : (P : Subgroup H) ≤ L := by
          intro x hxP
          have hxU : conjH' x ∈ U :=
            hP_map_conjH'_le_U
              (Subgroup.mem_map_of_mem conjH' hxP)
          rw [hU_range] at hxU
          rcases hxU with ⟨w, hw⟩
          have hwW : w ∈ W := by
            change unipotent.toMonoidHom w ∈ P0
            rw [hw]
            exact Subgroup.mem_map_of_mem conjH' hxP
          obtain ⟨k, hk⟩ := hW_span ⟨w, hwW⟩
          let Usl : Matrix.SpecialLinearGroup (Fin 2) F :=
            ⟨!![1, w; 0, 1], by simp [Matrix.det_fin_two]⟩
          let Ak : GL (Fin 2) K :=
            Matrix.GeneralLinearGroup.mkOfDetNeZero
              !![1, k; 0, 1] (by simp [Matrix.det_fin_two])
          have hmat :
              Di * Matrix.SpecialLinearGroup.toGL Usl * D =
                Matrix.GeneralLinearGroup.map K.subtype Ak := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j0
            fin_cases i
            all_goals fin_cases j0
            all_goals simp [D, Di, Usl, Ak, Matrix.mul_apply,
              hx0_ne_zero, mul_comm]
            all_goals field_simp
            simpa [mul_comm] using hk
          change toF x ∈ j.range
          refine ⟨Matrix.ProjGenLinGroup.mk Ak, ?_⟩
          rw [h826_pglMap_mk]
          have hiota :
              iotaF (conjH' x) =
                Matrix.ProjGenLinGroup.mk
                  (Matrix.SpecialLinearGroup.toGL Usl) := by
            rw [← hw]
            change iotaF (unipotent (w : F)) =
              Matrix.ProjGenLinGroup.mk
                (Matrix.SpecialLinearGroup.toGL Usl)
            rw [hunipotent_matrix]
            exact h826_pslToPGL_mk Usl
          change
            Matrix.ProjGenLinGroup.mk
                (Matrix.GeneralLinearGroup.map K.subtype Ak) =
              dPGL⁻¹ * iotaF (conjH' x) * (dPGL⁻¹)⁻¹
          rw [hiota]
          have hd_inv :
              dPGL⁻¹ = Matrix.ProjGenLinGroup.mk Di := by
            dsimp only [dPGL]
            rw [← map_inv, ← hDi]
          have hd_inv_inv :
              (Matrix.ProjGenLinGroup.mk Di)⁻¹ =
                Matrix.ProjGenLinGroup.mk D := by
            rw [← map_inv, hDi, inv_inv]
          rw [hd_inv, hd_inv_inv]
          change
            Matrix.ProjGenLinGroup.mk
                (Matrix.GeneralLinearGroup.map K.subtype Ak) =
              Matrix.ProjGenLinGroup.mk Di *
                Matrix.ProjGenLinGroup.mk
                  (Matrix.SpecialLinearGroup.toGL Usl) *
                Matrix.ProjGenLinGroup.mk D
          rw [← map_mul, ← map_mul, hmat]
        have hcgen_mem_L : (cN : H) ∈ L := by
          let Bk : GL (Fin 2) K :=
            Matrix.GeneralLinearGroup.mkOfDetNeZero
              !![lambdaK0, 0; 0, 1]
              (by simp [Matrix.det_fin_two, hlambdaK0_ne_zero])
          let BF : GL (Fin 2) F :=
            Matrix.GeneralLinearGroup.mkOfDetNeZero
              !![(lambdaU : F), 0; 0, 1]
              (by simp [Matrix.det_fin_two])
          let Rgl : GL (Fin 2) F :=
            Matrix.SpecialLinearGroup.toGL
              (⟨!![(r : F), 0; 0, (r⁻¹ : F)],
                  by simp [Matrix.det_fin_two]⟩ :
                Matrix.SpecialLinearGroup (Fin 2) F)
          have hmap_Bk :
              Matrix.GeneralLinearGroup.map K.subtype Bk = BF := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j0
            fin_cases i <;> fin_cases j0 <;>
              simp [Bk, BF, lambdaK0, lambdaU]
          have hBF_scalar :
              BF =
                Matrix.GeneralLinearGroup.scalar (Fin 2) r * Rgl := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j0
            fin_cases i <;> fin_cases j0 <;>
              simp [BF, Rgl, lambdaU,
                Matrix.GeneralLinearGroup.scalar, Matrix.mul_apply, pow_two]
          have hBF_comm_D : Di * BF * D = BF := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j0
            fin_cases i
            all_goals fin_cases j0
            all_goals simp [D, Di, BF, Matrix.mul_apply]
            all_goals field_simp
          change toF (cN : H) ∈ j.range
          refine ⟨Matrix.ProjGenLinGroup.mk Bk, ?_⟩
          rw [h826_pglMap_mk, hmap_Bk]
          have hiota :
              iotaF (conjH' (cN : H)) =
                Matrix.ProjGenLinGroup.mk BF := by
            rw [hcgen_split, hsplitTorus_matrix,
              h826_pslToPGL_mk]
            rw [hBF_scalar, map_mul,
              Matrix.ProjGenLinGroup.mk_scalar, one_mul]
          change
            Matrix.ProjGenLinGroup.mk BF =
              dPGL⁻¹ * iotaF (conjH' (cN : H)) * (dPGL⁻¹)⁻¹
          rw [hiota]
          have hd_inv :
              dPGL⁻¹ = Matrix.ProjGenLinGroup.mk Di := by
            dsimp only [dPGL]
            rw [← map_inv, ← hDi]
          have hd_inv_inv :
              (Matrix.ProjGenLinGroup.mk Di)⁻¹ =
                Matrix.ProjGenLinGroup.mk D := by
            rw [← map_inv, hDi, inv_inv]
          rw [hd_inv, hd_inv_inv]
          change Matrix.ProjGenLinGroup.mk BF =
            Matrix.ProjGenLinGroup.mk Di *
              Matrix.ProjGenLinGroup.mk BF *
                Matrix.ProjGenLinGroup.mk D
          rw [← map_mul, ← map_mul, hBF_comm_D]
        have hswap_mem_L : hswap ∈ L := by
          rcases QuotientGroup.mk'_surjective
              (Subgroup.center
                (Matrix.SpecialLinearGroup (Fin 2) F))
              (conjH' hswap) with ⟨A, hA⟩
          have hA00 :
              (A : Matrix (Fin 2) (Fin 2) F) 0 0 = 0 := by
            have hfix := hswap_inf
            change rho (conjH' hswap) inf = zero at hfix
            rw [← hA, hrho_apply] at hfix
            dsimp only [inf, zero] at hfix
            rw [Projectivization.smul_mk] at hfix
            rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hfix with
              ⟨a, ha⟩
            have h0 := congrFun ha (0 : Fin 2)
            simpa [Matrix.GeneralLinearGroup.toLin_apply,
              Matrix.mulVec, dotProduct] using h0.symm
          have hA11 :
              (A : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 := by
            have hfix := hswap_zero
            change rho (conjH' hswap) zero = inf at hfix
            rw [← hA, hrho_apply] at hfix
            dsimp only [inf, zero] at hfix
            rw [Projectivization.smul_mk] at hfix
            rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hfix with
              ⟨a, ha⟩
            have h1 := congrFun ha (1 : Fin 2)
            simpa [Matrix.GeneralLinearGroup.toLin_apply,
              Matrix.mulVec, dotProduct] using h1.symm
          have hA10_ne :
              (A : Matrix (Fin 2) (Fin 2) F) 1 0 ≠ 0 := by
            intro hc
            have hdet := A.property
            rw [Matrix.det_fin_two, hA00, hA11, hc] at hdet
            norm_num at hdet
          have haffine_x0_mem : affine (x0 : F) ∈ S := by
            rcases x0.property with ⟨g, hgP, hg⟩
            refine ⟨g * hswap, ?_⟩
            change (g * hswap) • inf = affine (x0 : F)
            rw [mul_smul, hswap_inf]
            change rho (conjH' g) zero = affine (x0 : F)
            rw [hg]
            change unipotent (x0 : F) • affine 0 = affine (x0 : F)
            simpa using hunipotent_affine (x0 : F) 0
          let zswap : S :=
            ⟨hswap • affine (x0 : F), by
              rcases haffine_x0_mem with ⟨g, hg⟩
              change g • inf = affine (x0 : F) at hg
              refine ⟨hswap * g, ?_⟩
              change (hswap * g) • inf = hswap • affine (x0 : F)
              rw [mul_smul, hg]⟩
          have hzswap_ne_inf : (zswap : Point) ≠ inf := by
            intro hz
            have hzero_eq :
                hswap • zero = hswap • affine (x0 : F) := by
              change hswap • zero = (zswap : Point)
              rw [hswap_zero, hz]
            have hzero_affine : zero = affine (x0 : F) :=
              smul_left_cancel hswap hzero_eq
            have hxzero : (0 : F) = (x0 : F) := by
              apply haffine_injective
              simpa [affine, zero] using hzero_affine
            exact hx0_ne_zero (Subtype.ext hxzero.symm)
          obtain ⟨w, hw⟩ := hcover zswap hzswap_ne_inf
          obtain ⟨k, hk⟩ := hW_span w
          have hk_ne_zero : k ≠ 0 := by
            intro hk0
            have hwzero : (w : F) = 0 := by simp [hk, hk0]
            have hz_zero : (zswap : Point) = zero := by
              rw [hw, hwzero]
            have hinf_affine :
                hswap • inf = hswap • affine (x0 : F) := by
              rw [hswap_inf, ← hz_zero]
            have hia : inf = affine (x0 : F) :=
              smul_left_cancel hswap hinf_affine
            exact (haffine_ne_inf x0) hia.symm
          have hact :
              rho (QuotientGroup.mk'
                (Subgroup.center
                  (Matrix.SpecialLinearGroup (Fin 2) F)) A)
                  (affine (x0 : F)) =
                affine (w : F) := by
            rw [hA]
            exact hw
          dsimp only [affine] at hact
          rw [hrho_apply, Projectivization.smul_mk] at hact
          rcases (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp hact with
            ⟨a0, ha0⟩
          have ha0_0 := congrFun ha0 (0 : Fin 2)
          have ha0_1 := congrFun ha0 (1 : Fin 2)
          simp [Matrix.mulVec, dotProduct, hA00, hA11] at ha0_0 ha0_1
          let Ak : GL (Fin 2) K :=
            Matrix.GeneralLinearGroup.mkOfDetNeZero
              !![0, k; 1, 0]
              (by simp [Matrix.det_fin_two, hk_ne_zero])
          let scale : Fˣ := Units.mk0
            ((A : Matrix (Fin 2) (Fin 2) F) 1 0 * (x0 : F))
            (mul_ne_zero hA10_ne hx0_val_ne_zero)
          have hmat :
              Di * Matrix.SpecialLinearGroup.toGL A * D =
                Matrix.GeneralLinearGroup.scalar (Fin 2) scale *
                  Matrix.GeneralLinearGroup.map K.subtype Ak := by
            apply Matrix.GeneralLinearGroup.ext
            intro i j0
            fin_cases i <;> fin_cases j0
            · simp [D, Di, Ak, scale, Matrix.mul_apply, Matrix.vecMul,
                dotProduct, hA00]
            · simp [D, Di, Ak, scale, Matrix.mul_apply, Matrix.vecMul,
                dotProduct, hA00]
              rw [← ha0_0, ha0_1, hk]
              field_simp
            · simp [D, Di, Ak, scale, Matrix.mul_apply, Matrix.vecMul,
                dotProduct, hA11]
            · simp [D, Di, Ak, scale, Matrix.mul_apply, Matrix.vecMul,
                dotProduct, hA11]
          change toF hswap ∈ j.range
          refine ⟨Matrix.ProjGenLinGroup.mk Ak, ?_⟩
          rw [h826_pglMap_mk]
          have hiota :
              iotaF (conjH' hswap) =
                Matrix.ProjGenLinGroup.mk
                  (Matrix.SpecialLinearGroup.toGL A) := by
            rw [← hA]
            exact h826_pslToPGL_mk A
          change
            Matrix.ProjGenLinGroup.mk
                (Matrix.GeneralLinearGroup.map K.subtype Ak) =
              dPGL⁻¹ * iotaF (conjH' hswap) * (dPGL⁻¹)⁻¹
          rw [hiota]
          have hd_inv :
              dPGL⁻¹ = Matrix.ProjGenLinGroup.mk Di := by
            dsimp only [dPGL]
            rw [← map_inv, ← hDi]
          have hd_inv_inv :
              (Matrix.ProjGenLinGroup.mk Di)⁻¹ =
                Matrix.ProjGenLinGroup.mk D := by
            rw [← map_inv, hDi, inv_inv]
          rw [hd_inv, hd_inv_inv]
          change
            Matrix.ProjGenLinGroup.mk
                (Matrix.GeneralLinearGroup.map K.subtype Ak) =
              Matrix.ProjGenLinGroup.mk Di *
                Matrix.ProjGenLinGroup.mk
                  (Matrix.SpecialLinearGroup.toGL A) *
                Matrix.ProjGenLinGroup.mk D
          rw [← map_mul, ← map_mul, hmat, map_mul,
            Matrix.ProjGenLinGroup.mk_scalar, one_mul]
        have hNP_le_L : NP ≤ L := by
          have hPN_le : PN ≤ L.comap NP.subtype := by
            intro n hn
            apply hP_le_L
            exact hn
          have hC_le : C ≤ L.comap NP.subtype := by
            intro d hd
            let dc : C := ⟨d, hd⟩
            rcases hcgen dc with ⟨z, hz⟩
            have hzNP : (cgen : NP) ^ z = d :=
              congrArg Subtype.val hz
            have hzH : ((cgen : NP) : H) ^ z = (d : H) :=
              congrArg Subtype.val hzNP
            change ((d : NP) : H) ∈ L
            rw [← hzH]
            simpa only [cN] using L.zpow_mem hcgen_mem_L z
          have htop_le : (⊤ : Subgroup NP) ≤ L.comap NP.subtype := by
            rw [← hcomp.sup_eq_top]
            exact sup_le hPN_le hC_le
          intro n hn
          change (⟨n, hn⟩ : NP) ∈ L.comap NP.subtype
          exact htop_le (Subgroup.mem_top (⟨n, hn⟩ : NP))
        have hLtop : L = ⊤ := by
          apply top_unique
          rw [← hgen]
          exact sup_le hNP_le_L
            (Subgroup.zpowers_le.mpr hswap_mem_L)
        have htoF_range : ∀ x : H, toF x ∈ j.range := by
          intro x
          change x ∈ L
          rw [hLtop]
          trivial
        let toRange : H →* j.range :=
          toF.codRestrict j.range htoF_range
        let eJ : Matrix.ProjGenLinGroup (Fin 2) K ≃* j.range :=
          MulEquiv.ofBijective j.rangeRestrict
            ⟨fun a b hab => hj_injective (congrArg Subtype.val hab),
              MonoidHom.rangeRestrict_surjective j⟩
        let phi : H →* Matrix.ProjGenLinGroup (Fin 2) K :=
          eJ.symm.toMonoidHom.comp toRange
        have hphi_injective : Function.Injective phi := by
          intro x y hxy
          apply hconjH'_injective
          apply h826_pslToPGL_injective
          apply (MulAut.conj dPGL⁻¹).injective
          change toF x = toF y
          have hrange : toRange x = toRange y := by
            apply eJ.symm.injective
            exact hxy
          exact congrArg Subtype.val hrange
        obtain ⟨gH, hgH⟩ := hconjH_conj
        let c : Matrix.ProjGenLinGroup (Fin 2) F :=
          dPGL⁻¹ * iotaF (u⁻¹ * gH)
        refine ⟨phi, hphi_injective, c, ?_⟩
        intro h
        have hphi_eq : j (phi h) = toF h := by
          have he := eJ.apply_symm_apply (toRange h)
          have he' : eJ (phi h) = toRange h := by
            simp [phi]
          exact congrArg Subtype.val he'
        change j (phi h) = c * iotaF (h : PSL2MatrixGroup F) * c⁻¹
        rw [hphi_eq]
        change
          dPGL⁻¹ * iotaF (u⁻¹ * conjH h * (u⁻¹)⁻¹) * (dPGL⁻¹)⁻¹ =
            (dPGL⁻¹ * iotaF (u⁻¹ * gH)) *
              iotaF (h : PSL2MatrixGroup F) *
                (dPGL⁻¹ * iotaF (u⁻¹ * gH))⁻¹
        rw [hgH]
        simp only [map_mul, map_inv]
        group
      have htwo_torus_core :
          (p ^ m = 3 ∧ Nat.card H = 60 ∧
            (p = 5 ∨ 5 ∣ p ^ (2 * f) - 1) ∧
            Nat.card (Sylow 5 H) = 6 ∧
            Function.Injective (MulAction.toPermHom H (Sylow 5 H))) ∨
          (2 * m ∣ f ∧ Nonempty
            (H ≃* Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m)) ∧
            Nonempty (SubfieldConjugacyWitness p m H)) ∨
          (m ∣ f ∧ Nonempty
            (H ≃* PSL2MatrixGroup (GaloisField p m)) ∧
            Nonempty (SubfieldConjugacyWitness p m H)) := by
        have horder_cases :=
          h826_group_order_cases
            (p ^ m) (Nat.card (Z i0)) (Nat.card (Z i1))
            (Nat.card H) NP.index (NZ i0).index (NZ i1).index
            hpm_gt (hnontrivial i0) (hnontrivial i1)
            ((hcoprime i0).pow_left m) ((hcoprime i1).pow_left m)
            hi0_dvd_sub_one htorus_gcd
            (by simpa only [c] using hH_eq_c)
            hNP_index_factor hi0_factor hi1_factor hcount_pair
        rcases horder_cases with hsmall | hfull | hhalf
        · left
          rcases hsmall with ⟨hpm3, hi0card, hi1card, hcard60⟩
          have hrestriction : p = 5 ∨ 5 ∣ p ^ (2 * f) - 1 := by
            by_cases hp5 : p = 5
            · exact Or.inl hp5
            · right
              have hfive_torus :
                  5 ∣ (Nat.card F - 1) /
                      Nat.gcd (Nat.card F - 1) 2 ∨
                    5 ∣ (Nat.card F + 1) /
                      Nat.gcd (Nat.card F - 1) 2 := by
                have h := hdivides i1
                rw [hi1card] at h
                exact h
              have hgcd_dvd_add :
                  Nat.gcd (Nat.card F - 1) 2 ∣ Nat.card F + 1 := by
                have hadd := Nat.dvd_add
                  (Nat.gcd_dvd_left (Nat.card F - 1) 2)
                  (Nat.gcd_dvd_right (Nat.card F - 1) 2)
                have hFpos : 0 < Nat.card F := Nat.card_pos
                convert hadd using 1
                all_goals omega
              have hfive_factor :
                  5 ∣ Nat.card F - 1 ∨ 5 ∣ Nat.card F + 1 := by
                rcases hfive_torus with hminus | hplus
                · exact Or.inl (dvd_trans hminus
                    (Nat.div_dvd_of_dvd
                      (Nat.gcd_dvd_left (Nat.card F - 1) 2)))
                · exact Or.inr (dvd_trans hplus
                    (Nat.div_dvd_of_dvd hgcd_dvd_add))
              have hfive_sq : 5 ∣ Nat.card F ^ 2 - 1 := by
                have hfactor :
                    Nat.card F ^ 2 - 1 =
                      (Nat.card F - 1) * (Nat.card F + 1) := by
                  simpa [mul_comm] using Nat.sq_sub_sq (Nat.card F) 1
                rw [hfactor]
                rcases hfive_factor with hminus | hplus
                · exact dvd_mul_of_dvd_left hminus _
                · exact dvd_mul_of_dvd_right hplus _
              rw [hFcard, ← pow_mul] at hfive_sq
              simpa [mul_comm] using hfive_sq
          have hi1index : (Z i1).index = 12 := by
            have hmul := (Z i1).card_mul_index
            rw [hi1card, hcard60] at hmul
            apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 5)
            simpa using hmul
          have hNZi1index : (NZ i1).index = 6 := by
            have hfactor := hi1_factor
            rw [hi1card, hcard60] at hfactor
            apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 10)
            norm_num at hfactor ⊢
            exact hfactor
          let : Fact (Nat.Prime 5) := ⟨by decide⟩
          let hZi1P : IsPGroup 5 (Z i1) :=
            IsPGroup.of_card (n := 1) (by simpa using hi1card)
          let Q : Sylow 5 H := hZi1P.toSylow (by
            rw [hi1index]
            norm_num)
          have hSylow5 : Nat.card (Sylow 5 H) = 6 := by
            calc
              Nat.card (Sylow 5 H) =
                  (Subgroup.normalizer (Q : Set H)).index :=
                Q.card_eq_index_normalizer
              _ = (NZ i1).index := by rfl
              _ = 6 := hNZi1index
          let act := MulAction.toPermHom H (Sylow 5 H)
          have hker_le_normalizer (R : Sylow 5 H) :
              act.ker ≤ Subgroup.normalizer (R : Set H) := by
            intro x hx
            have hxperm : act x = 1 := hx
            have hxfix : x • R = R := by
              have h := DFunLike.congr_fun hxperm R
              simpa [act] using h
            exact Sylow.smul_eq_iff_mem_normalizer.mp hxfix
          have hnormalizer_card_ten :
              Nat.card (Subgroup.normalizer (Q : Set H)) = 10 := by
            have hQindex :
                (Subgroup.normalizer (Q : Set H)).index = 6 := by
              calc
                (Subgroup.normalizer (Q : Set H)).index =
                    Nat.card (Sylow 5 H) :=
                  Q.card_eq_index_normalizer.symm
                _ = 6 := hSylow5
            have hmul :=
              (Subgroup.normalizer (Q : Set H)).card_mul_index
            rw [hQindex, hcard60] at hmul
            apply Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 6)
            simpa using hmul
          have hker_card_dvd_ten : Nat.card act.ker ∣ 10 := by
            have hdvd : Nat.card act.ker ∣
                Nat.card (Subgroup.normalizer (Q : Set H)) :=
              Subgroup.card_dvd_of_le (hker_le_normalizer Q)
            rw [hnormalizer_card_ten] at hdvd
            exact hdvd
          have hno_sylow_le_ker (R : Sylow 5 H) :
              ¬ (R : Subgroup H) ≤ act.ker := by
            intro hRker
            let : Fintype (Sylow 5 H) := Fintype.ofFinite _
            obtain ⟨S, hSR⟩ :=
              Fintype.exists_ne_of_one_lt_card
                (by simpa [Nat.card_eq_fintype_card] using
                  (show 1 < Nat.card (Sylow 5 H) by
                    rw [hSylow5]
                    norm_num)) R
            have hRnormalizesS :
                (R : Subgroup H) ≤ Subgroup.normalizer (S : Set H) := by
              intro x hx
              exact hker_le_normalizer S (hRker hx)
            have hsupP :
                IsPGroup 5
                  ((R : Subgroup H) ⊔ (S : Subgroup H) : Subgroup H) :=
              R.isPGroup'.to_sup_of_normal_right' S.isPGroup' hRnormalizesS
            have hsup_eq :
                (R : Subgroup H) ⊔ (S : Subgroup H) = S :=
              S.is_maximal' hsupP le_sup_right
            have hRleS : (R : Subgroup H) ≤ S := by
              calc
                (R : Subgroup H) ≤ (R : Subgroup H) ⊔ (S : Subgroup H) :=
                  le_sup_left
                _ = S := hsup_eq
            exact hSR (Sylow.ext (R.is_maximal' S.isPGroup' hRleS))
          have hfive_not_dvd_ker : ¬ 5 ∣ Nat.card act.ker := by
            intro hfive
            obtain ⟨x, hxorder⟩ :=
              exists_prime_orderOf_dvd_card' 5 hfive
            have hxHorder : orderOf (x : H) = 5 :=
              (Subgroup.orderOf_coe x).trans hxorder
            have hXisP : IsPGroup 5 (Subgroup.zpowers (x : H)) :=
              IsPGroup.of_card
                (((Nat.card_zpowers (x : H)).trans hxHorder).trans
                  (pow_one 5).symm)
            obtain ⟨R, hXR⟩ := hXisP.exists_le_sylow
            have hXcard : Nat.card (Subgroup.zpowers (x : H)) = 5 :=
              (Nat.card_zpowers (x : H)).trans hxHorder
            have hRcard : Nat.card R = 5 := by
              calc
                Nat.card R = Nat.card Q :=
                  Nat.card_congr (Sylow.equiv R Q).toEquiv
                _ = 5 := by
                  change Nat.card (Z i1) = 5
                  exact hi1card
            have hXR_eq :
                Subgroup.zpowers (x : H) = (R : Subgroup H) :=
              Subgroup.eq_of_le_of_card_ge hXR (by rw [hXcard, hRcard])
            apply hno_sylow_le_ker R
            rw [← hXR_eq]
            intro y hy
            rcases hy with ⟨j, rfl⟩
            exact act.ker.zpow_mem x.2 j
          have hker_card_cases :
              Nat.card act.ker = 1 ∨ Nat.card act.ker = 2 := by
            have hpos : 0 < Nat.card act.ker := Nat.card_pos
            have hle : Nat.card act.ker ≤ 10 :=
              Nat.le_of_dvd (by norm_num) hker_card_dvd_ten
            interval_cases h : Nat.card act.ker <;> norm_num [h] at *
          have hker_bot : act.ker = ⊥ := by
            rcases hker_card_cases with hker_one | hker_two
            · exact Subgroup.card_eq_one.mp hker_one
            · exfalso
              obtain ⟨y, hyorder⟩ :=
                exists_prime_orderOf_dvd_card' 5 (by
                  rw [hcard60]
                  norm_num)
              obtain ⟨c0, hc0order⟩ :=
                exists_prime_orderOf_dvd_card' 2 (by rw [hker_two])
              have hc0ne : c0 ≠ 1 := by
                intro hc
                rw [hc, orderOf_one] at hc0order
                norm_num at hc0order
              obtain ⟨c1, hc1ne, hc1unique⟩ :=
                (Nat.card_eq_two_iff' (1 : act.ker)).mp hker_two
              have hc0eq : c0 = c1 := hc1unique c0 hc0ne
              have hc0central : (c0 : H) ∈ Subgroup.center H := by
                rw [Subgroup.mem_center_iff]
                intro g
                let d : act.ker :=
                  ⟨g * (c0 : H) * g⁻¹,
                    (inferInstance : act.ker.Normal).conj_mem
                      (c0 : H) c0.2 g⟩
                have hdne : d ≠ 1 := by
                  intro hd
                  have hdval := congrArg Subtype.val hd
                  change g * (c0 : H) * g⁻¹ = 1 at hdval
                  apply hc0ne
                  apply Subtype.ext
                  calc
                    (c0 : H) = g⁻¹ * (g * (c0 : H) * g⁻¹) * g := by group
                    _ = 1 := by rw [hdval]; simp
                have hdeq : d = c0 := by
                  rw [hc0eq]
                  exact hc1unique d hdne
                have hdval := congrArg Subtype.val hdeq
                change g * (c0 : H) * g⁻¹ = (c0 : H) at hdval
                calc
                  g * (c0 : H) = (g * (c0 : H) * g⁻¹) * g := by group
                  _ = (c0 : H) * g := by rw [hdval]
              have hc0Horder : orderOf (c0 : H) = 2 :=
                (Subgroup.orderOf_coe c0).trans hc0order
              have hyHorder : orderOf (y : H) = 5 :=
                hyorder
              have hcomm : Commute (c0 : H) (y : H) :=
                (Subgroup.mem_center_iff.mp hc0central (y : H)).symm
              have hcop :
                  Nat.Coprime (orderOf (c0 : H)) (orderOf (y : H)) := by
                rw [hc0Horder, hyHorder]
                norm_num
              let x : H := (c0 : H) * (y : H)
              have hxorder : orderOf x = 10 := by
                dsimp only [x]
                rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop,
                  hc0Horder, hyHorder]
              have hxne : x ≠ 1 := by
                intro hx
                rw [hx, orderOf_one] at hxorder
                norm_num at hxorder
              obtain ⟨A, hxA, _⟩ :=
                huppert_II_8_22_unique_family hFcard H Z
                  hcyclic hnontrivial hcoprime hmaximal
                  hrepresentative hdistinct x hxne
              rcases A with Qp | z
              · have hxdvd : orderOf x ∣ Nat.card Qp :=
                  (Qp : Subgroup H).orderOf_dvd_natCard hxA
                have hQpcard : Nat.card Qp = 3 := by
                  calc
                    Nat.card Qp = Nat.card P :=
                      Nat.card_congr (Sylow.equiv Qp P).toEquiv
                    _ = 3 := hPm.trans hpm3
                rw [hxorder, hQpcard] at hxdvd
                norm_num at hxdvd
              · have hxdvd : orderOf x ∣ Nat.card z.2.1 :=
                  z.2.1.orderOf_dvd_natCard hxA
                obtain ⟨g, hg⟩ := z.2.2
                have hzcard : Nat.card z.2.1 = Nat.card (Z z.1) := by
                  rw [hg, Subgroup.card_map_of_injective
                    (MulAut.conj g).injective]
                have hz_cases : z.1 = i0 ∨ z.1 = i1 := by
                  have hzmem : z.1 ∈ ({i0, i1} : Finset (Fin 2)) := by
                    rw [huniv_pair]
                    simp
                  simpa using hzmem
                rw [hxorder, hzcard] at hxdvd
                rcases hz_cases with hzi0 | hzi1
                · rw [hzi0, hi0card] at hxdvd
                  norm_num at hxdvd
                · rw [hzi1, hi1card] at hxdvd
                  norm_num at hxdvd
          have hfaithful : Function.Injective act := by
            rw [← MonoidHom.ker_eq_bot_iff]
            exact hker_bot
          exact ⟨hpm3, hcard60, hrestriction, hSylow5, hfaithful⟩
        · have hKcard : Nat.card K = p ^ m := by
            apply Nat.le_antisymm hK_le_q
            calc
              p ^ m = (p ^ m - 1) + 1 :=
                (Nat.sub_add_cancel (Nat.zero_lt_of_lt hpm_gt)).symm
              _ = Nat.card (Z i0) + 1 := by rw [hfull.1]
              _ ≤ Nat.card K := hK_lower
          have hS_card : Nat.card S = p ^ m + 1 := by
            have hNPindex : NP.index = p ^ m + 1 := by
              have hqsubpos : 0 < p ^ m - 1 := by omega
              apply Nat.eq_of_mul_eq_mul_left
                (Nat.mul_pos (Nat.zero_lt_of_lt hpm_gt)
                  hqsubpos)
              calc
                (p ^ m * (p ^ m - 1)) * NP.index =
                    Nat.card NP * NP.index := by rw [hNPcard, hfull.1]
                _ = Nat.card H := NP.card_mul_index
                _ = (p ^ m + 1) * p ^ m * (p ^ m - 1) := hfull.2.2
                _ = (p ^ m * (p ^ m - 1)) * (p ^ m + 1) := by ring
            have hindex_card :=
              MulAction.index_stabilizer_of_transitive H baseS
            rw [hstabilizer_base, hNPindex] at hindex_card
            exact hindex_card.symm
          obtain ⟨hswap, hswap_inf, hswap_zero, hcover, hgen⟩ :=
            hsubline_swap hS_card
          have hmdiv : m ∣ f := by
            have hsplit_dvd :
                p ^ m - 1 ∣
                  (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
              rw [← hfull.1]
              exact hi0_dvd_ambient
            have hpowdiv : p ^ m - 1 ∣ p ^ f - 1 := by
              rw [← hFcard]
              exact dvd_trans hsplit_dvd
                (Nat.div_dvd_of_dvd
                  (Nat.gcd_dvd_left (Nat.card F - 1) 2))
            exact h826_exponent_dvd_of_pow_sub_one_dvd
              (Fact.out : p.Prime).two_le hpowdiv
          obtain ⟨phi, hphi, conjugator, hphi_conj⟩ :=
            hPGL_embedding hKcard hswap hswap_inf hswap_zero hcover hgen
          have hwitness : Nonempty (SubfieldConjugacyWitness p m H) :=
            ⟨{ K := K
               card_eq := hKcard
               phi := phi
               phi_injective := hphi
               conjugator := conjugator
               map_phi := hphi_conj }⟩
          have hPGLcard :
              Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) =
                p ^ m * ((p ^ m) ^ 2 - 1) := by
            rw [h826_card_pgl2, hKcard]
          have hfactor :
              (p ^ m) ^ 2 - 1 =
                (p ^ m - 1) * (p ^ m + 1) := by
            simpa [mul_comm] using Nat.sq_sub_sq (p ^ m) 1
          have hFullCardEq :
              Nat.card H =
                Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) := by
            rw [hfull.2.2, hPGLcard, hfactor]
            ring
          let : Fintype K := Fintype.ofFinite K
          let : Finite (Matrix.ProjGenLinGroup (Fin 2) K) :=
            Finite.of_surjective Matrix.ProjGenLinGroup.mk
              Matrix.ProjGenLinGroup.mk_surjective
          let eHPGL :
              H ≃* Matrix.ProjGenLinGroup (Fin 2) K :=
            MulEquiv.ofBijective phi
              ((Nat.bijective_iff_injective_and_card phi).2
                ⟨hphi, hFullCardEq⟩)
          by_cases hp_two : p = 2
          · subst p
            let : CharP K 2 :=
              charP_of_card_eq_prime_pow (by simpa using hKcard)
            let : Algebra (ZMod 2) K := ZMod.algebra K 2
            have htwozero : (2 : K) = 0 :=
              CharP.cast_eq_zero K 2
            have hneg_one : (-1 : K) = 1 := by
              apply (neg_eq_iff_add_eq_zero).2
              rw [show (1 : K) + 1 = 2 by norm_num, htwozero]
            have hcenter :
                Nat.card
                    (Subgroup.center
                      (Matrix.SpecialLinearGroup (Fin 2) K)) = 1 :=
              huppert614_card_center_of_neg_one_eq_one hneg_one
            have hPSLcard := huppert614_card_psl_mul_center (K := K)
            rw [hcenter, mul_one] at hPSLcard
            have hPSLPGLcard :
                Nat.card (PSL2MatrixGroup K) =
                  Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) :=
              hPSLcard.trans (h826_card_pgl2 (K := K)).symm
            let ePSLPGL :
                PSL2MatrixGroup K ≃*
                  Matrix.ProjGenLinGroup (Fin 2) K :=
              MulEquiv.ofBijective h826_pslToPGL
                ((Nat.bijective_iff_injective_and_card
                    (h826_pslToPGL (K := K))).2
                  ⟨h826_pslToPGL_injective, hPSLPGLcard⟩)
            let eK :=
              GaloisField.algEquivGaloisField 2 m hKcard
            let eHPSL : H ≃* PSL2MatrixGroup K :=
              eHPGL.trans ePSLPGL.symm
            exact Or.inr (Or.inr
              ⟨hmdiv, ⟨eHPSL.trans (h826_pslEquiv eK.toRingEquiv)⟩,
                hwitness⟩)
          · have hp_odd : Odd p :=
              (Fact.out : p.Prime).odd_of_ne_two hp_two
            have hFodd : Odd (Nat.card F) := by
              rw [hFcard]
              exact hp_odd.pow
            have hF_two_dvd : 2 ∣ Nat.card F - 1 :=
              even_iff_two_dvd.mp (Nat.Odd.sub_odd hFodd odd_one)
            have hFgcd : Nat.gcd (Nat.card F - 1) 2 = 2 :=
              Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
                (Nat.dvd_gcd hF_two_dvd (dvd_refl 2))
            have hsplit_dvd :
                p ^ m - 1 ∣ (p ^ f - 1) / 2 := by
              rw [← hFcard, ← hFgcd, ← hfull.1]
              exact hi0_dvd_ambient
            have hpow_two_dvd : 2 ∣ p ^ f - 1 := by
              rwa [← hFcard]
            have htwo_split_dvd :
                2 * (p ^ m - 1) ∣ p ^ f - 1 :=
              Nat.mul_dvd_of_dvd_div hpow_two_dvd hsplit_dvd
            have hqminus_dvd : p ^ m - 1 ∣ p ^ f - 1 :=
              dvd_trans hsplit_dvd
                (Nat.div_dvd_of_dvd hpow_two_dvd)
            have htwo_dvd_quot :
                2 ∣ (p ^ f - 1) / (p ^ m - 1) :=
              (Nat.dvd_div_iff_mul_dvd hqminus_dvd).2
                (by simpa [mul_comm] using htwo_split_dvd)
            obtain ⟨k, hfk⟩ := hmdiv
            have hquotEven :
                Even (((p ^ m) ^ k - 1) / (p ^ m - 1)) := by
              rw [hfk, pow_mul] at htwo_dvd_quot
              exact even_iff_two_dvd.mpr htwo_dvd_quot
            have hsumEven :
                Even (∑ i ∈ Finset.range k, (p ^ m) ^ i) := by
              rw [Nat.geomSum_eq (by omega)]
              exact hquotEven
            have hkEven : Even k := by
              rw [Finset.even_sum_iff_even_card_odd] at hsumEven
              simpa [(hp_odd.pow : Odd (p ^ m)).pow] using hsumEven
            have htwo_m_div : 2 * m ∣ f := by
              rcases hkEven with ⟨r0, hr0⟩
              refine ⟨r0, ?_⟩
              rw [hfk, hr0]
              ring
            let : Algebra (ZMod p) K := ZMod.algebra K p
            let eK :=
              GaloisField.algEquivGaloisField p m hKcard
            let pglHom :
                Matrix.ProjGenLinGroup (Fin 2) K →*
                  Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m) :=
              h826_pglMap eK.toRingEquiv.toRingHom
            let : Finite
                (Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m)) :=
              Finite.of_surjective Matrix.ProjGenLinGroup.mk
                Matrix.ProjGenLinGroup.mk_surjective
            have hPGLFieldCard :
                Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) =
                  Nat.card
                    (Matrix.ProjGenLinGroup (Fin 2)
                      (GaloisField p m)) := by
              rw [h826_card_pgl2, h826_card_pgl2,
                Nat.card_congr eK.toEquiv]
            let ePGL :
                Matrix.ProjGenLinGroup (Fin 2) K ≃*
                  Matrix.ProjGenLinGroup (Fin 2)
                    (GaloisField p m) :=
              MulEquiv.ofBijective pglHom
                ((Nat.bijective_iff_injective_and_card pglHom).2
                  ⟨h826_pglMap_injective _
                    eK.injective, hPGLFieldCard⟩)
            exact Or.inr (Or.inl
              ⟨htwo_m_div, ⟨eHPGL.trans ePGL⟩, hwitness⟩)
        · have hqodd : Odd (p ^ m) := hhalf.1.odd_of_right
          have hp_ne_two : p ≠ 2 := by
            intro hp
            subst p
            have hnot : ¬ 2 ∣ 2 ^ m :=
              Nat.prime_two.coprime_iff_not_dvd.mp hhalf.1.symm
            exact hnot (dvd_pow_self 2 hm_ne_zero)
          have hp_three : 3 ≤ p := by
            have hpgt := (Fact.out : p.Prime).one_lt
            omega
          have hq_two_dvd : 2 ∣ p ^ m - 1 :=
            even_iff_two_dvd.mp (Nat.Odd.sub_odd hqodd odd_one)
          have hzi0_twice :
              2 * Nat.card (Z i0) = p ^ m - 1 := by
              rw [hhalf.2.1, mul_comm]
              exact Nat.div_mul_cancel hq_two_dvd
          let : Algebra (ZMod p) K := ZMod.algebra K p
          have hKcard : Nat.card K = p ^ m := by
            let e := Module.finrank (ZMod p) K
            have hKpow : p ^ e = Nat.card K :=
              FiniteField.pow_finrank_eq_natCard p K
            have he_le_m : e ≤ m := by
              rw [← Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt,
                hKpow]
              exact hK_le_q
            obtain ⟨m0, hm0⟩ :=
              Nat.exists_eq_succ_of_ne_zero hm_ne_zero
            have hqeq : p ^ m = p ^ m0 * p := by
              rw [hm0, pow_succ]
            have hprev_lt_K : p ^ m0 < Nat.card K := by
              have hp_bound :
                  3 * p ^ m0 ≤ p ^ m := by
                rw [hqeq]
                simpa [mul_comm] using
                  Nat.mul_le_mul_left (p ^ m0) hp_three
              omega
            have heq : e = m := by
              by_contra hne
              have he_lt : e < m := lt_of_le_of_ne he_le_m hne
              have he_le_m0 : e ≤ m0 := by omega
              have hpow_le : p ^ e ≤ p ^ m0 :=
                Nat.pow_le_pow_right (Fact.out : p.Prime).pos he_le_m0
              rw [hKpow] at hpow_le
              omega
            rw [← hKpow, heq]
          have hS_card : Nat.card S = p ^ m + 1 := by
            have hcard_rewrite :
                Nat.card H =
                  (p ^ m + 1) * p ^ m * ((p ^ m - 1) / 2) := by
              rw [hhalf.2.2.2, show Nat.gcd (p ^ m - 1) 2 = 2 from
                Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
                  (Nat.dvd_gcd hq_two_dvd (dvd_refl 2))]
              exact Nat.mul_div_assoc ((p ^ m + 1) * p ^ m)
                hq_two_dvd
            have hNPindex : NP.index = p ^ m + 1 := by
              have hhalfpos : 0 < (p ^ m - 1) / 2 :=
                Nat.div_pos (by omega) (by norm_num)
              apply Nat.eq_of_mul_eq_mul_left
                (Nat.mul_pos (Nat.zero_lt_of_lt hpm_gt)
                  hhalfpos)
              calc
                (p ^ m * ((p ^ m - 1) / 2)) * NP.index =
                    Nat.card NP * NP.index := by
                      rw [hNPcard, hhalf.2.1]
                _ = Nat.card H := NP.card_mul_index
                _ = (p ^ m + 1) * p ^ m * ((p ^ m - 1) / 2) :=
                  hcard_rewrite
                _ = (p ^ m * ((p ^ m - 1) / 2)) * (p ^ m + 1) := by ring
            have hindex_card :=
              MulAction.index_stabilizer_of_transitive H baseS
            rw [hstabilizer_base, hNPindex] at hindex_card
            exact hindex_card.symm
          obtain ⟨hswap, hswap_inf, hswap_zero, hcover, hgen⟩ :=
            hsubline_swap hS_card
          have hmdiv : m ∣ f := by
            have hf_ne_zero :=
              huppert_II_8_27_field_exponent_ne_zero hFcard
            have hFodd : Odd (Nat.card F) := by
              rw [hFcard]
              exact ((Fact.out : p.Prime).odd_of_ne_two hp_ne_two).pow
            have hF_two_dvd : 2 ∣ Nat.card F - 1 :=
              even_iff_two_dvd.mp (Nat.Odd.sub_odd hFodd odd_one)
            have hFgcd : Nat.gcd (Nat.card F - 1) 2 = 2 :=
              Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
                (Nat.dvd_gcd hF_two_dvd (dvd_refl 2))
            have hhalf_dvd :
                (p ^ m - 1) / 2 ∣ (Nat.card F - 1) / 2 := by
              calc
                (p ^ m - 1) / 2 = Nat.card (Z i0) := hhalf.2.1.symm
                _ ∣ (Nat.card F - 1) /
                    Nat.gcd (Nat.card F - 1) 2 := hi0_dvd_ambient
                _ = (Nat.card F - 1) / 2 := by rw [hFgcd]
            obtain ⟨k, hk⟩ := hhalf_dvd
            have hpowdiv_card : p ^ m - 1 ∣ Nat.card F - 1 := by
              refine ⟨k, ?_⟩
              calc
                Nat.card F - 1 =
                    ((Nat.card F - 1) / 2) * 2 :=
                  (Nat.div_mul_cancel hF_two_dvd).symm
                _ = (((p ^ m - 1) / 2) * k) * 2 := by rw [hk]
                _ = (p ^ m - 1) * k := by
                  rw [mul_assoc, mul_comm k 2, ← mul_assoc,
                    Nat.div_mul_cancel hq_two_dvd]
            have hpowdiv : p ^ m - 1 ∣ p ^ f - 1 := by
              rwa [hFcard] at hpowdiv_card
            exact h826_exponent_dvd_of_pow_sub_one_dvd
              (Fact.out : p.Prime).two_le hpowdiv
          obtain ⟨phi, hphi, conjugator, hphi_conj⟩ :=
            hPGL_embedding hKcard hswap hswap_inf hswap_zero hcover hgen
          have hwitness : Nonempty (SubfieldConjugacyWitness p m H) :=
            ⟨{ K := K
               card_eq := hKcard
               phi := phi
               phi_injective := hphi
               conjugator := conjugator
               map_phi := hphi_conj }⟩
          have hcharF_ne_two : ringChar F ≠ 2 := by
            rw [ringChar.eq F p]
            exact hp_ne_two
          have hnegF : (-1 : F) ≠ 1 :=
            Ring.neg_one_ne_one_of_char_ne_two hcharF_ne_two
          have hnegK : (-1 : K) ≠ 1 := by
            intro hneg
            apply hnegF
            simpa using congrArg Subtype.val hneg
          have htwoK : (2 : K) ≠ 0 := by
            intro htwo
            apply hnegK
            apply (neg_eq_iff_add_eq_zero).2
            simpa [show (1 : K) + 1 = 2 by norm_num] using htwo
          have hcardH :
              Nat.card H =
                (p ^ m + 1) * p ^ m * ((p ^ m - 1) / 2) := by
            rw [hhalf.2.2.2, show Nat.gcd (p ^ m - 1) 2 = 2 from
              Nat.dvd_antisymm (Nat.gcd_dvd_right _ _)
                (Nat.dvd_gcd hq_two_dvd (dvd_refl 2))]
            exact Nat.mul_div_assoc ((p ^ m + 1) * p ^ m)
              hq_two_dvd
          have hPGLcard :
              Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) =
                p ^ m * ((p ^ m) ^ 2 - 1) := by
            rw [h826_card_pgl2, hKcard]
          have hfactor :
              (p ^ m) ^ 2 - 1 = (p ^ m - 1) * (p ^ m + 1) := by
            simpa [mul_comm] using Nat.sq_sub_sq (p ^ m) 1
          have hPGLtwice :
              Nat.card (Matrix.ProjGenLinGroup (Fin 2) K) =
                Nat.card H * 2 := by
            rw [hPGLcard, hfactor, hcardH]
            obtain ⟨r0, hr0⟩ := hq_two_dvd
            rw [hr0]
            simp
            ring
          have hRangeCard :
              Nat.card H = Nat.card phi.range :=
            Nat.card_congr (MonoidHom.ofInjective hphi).toEquiv
          let : Fintype K := Fintype.ofFinite K
          let : Finite (Matrix.ProjGenLinGroup (Fin 2) K) :=
            Finite.of_surjective Matrix.ProjGenLinGroup.mk
              Matrix.ProjGenLinGroup.mk_surjective
          let : Finite phi.range :=
            Finite.of_injective phi.range.subtype
              phi.range.subtype_injective
          have hphiIndex : phi.range.index = 2 := by
            have hindex := phi.range.index_mul_card
            rw [← hRangeCard, hPGLtwice] at hindex
            apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := H))
            calc
              phi.range.index * Nat.card H = Nat.card H * 2 := hindex
              _ = 2 * Nat.card H := by ring
          have hPSLindex :=
            h826_pslToPGL_range_index_eq_two hnegK
          have hRangeEq :=
            h826_index_two_subgroup_eq_pslRange
              htwoK phi.range hphiIndex hPSLindex
          let eHRange : H ≃* phi.range :=
            MonoidHom.ofInjective hphi
          let ePSLRange :
              PSL2MatrixGroup K ≃*
                (h826_pslToPGL (K := K)).range :=
            MonoidHom.ofInjective h826_pslToPGL_injective
          let eHK : H ≃* PSL2MatrixGroup K :=
            eHRange.trans
              ((MulEquiv.subgroupCongr hRangeEq).trans ePSLRange.symm)
          let eK :=
            GaloisField.algEquivGaloisField p m hKcard
          exact Or.inr (Or.inr
            ⟨hmdiv, ⟨eHK.trans (h826_pslEquiv eK.toRingEquiv)⟩,
              hwitness⟩)
      exact Or.inr htwo_torus_core
  have h826_semidirect_structure
      (hcard : Nat.card H =
        Nat.card (Subgroup.normalizer (P : Set H))) :
      ∃ t : ℕ,
        t ∣ p ^ m - 1 ∧
        t ∣ (p ^ f - 1) / Nat.gcd (p ^ f - 1) 2 ∧
        ∃ N C : Subgroup H,
          N.Normal ∧ IsElementaryAbelian p N ∧ Nat.card N = p ^ m ∧
          IsCyclic C ∧ Nat.card C = t ∧ Disjoint N C ∧ N ⊔ C = ⊤ := by
    have hPnormal : (P : Subgroup H).Normal := by
      apply Subgroup.normalizer_eq_top_iff.mp
      exact Subgroup.eq_top_of_card_eq
        (H := Subgroup.normalizer (P : Set H)) hcard.symm
    have hPelementary : IsElementaryAbelian p P :=
      h826_sylow_elementary hFcard H P
    have h826_cyclic_complement :
        ∃ C : Subgroup H,
          IsCyclic C ∧ Disjoint (P : Subgroup H) C ∧
            (P : Subgroup H) ⊔ C = ⊤ ∧
            Nat.card C ∣
              (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 ∧
            (∀ c : C, c ≠ 1 →
              ∀ x : (P : Subgroup H), x ≠ 1 →
              (c : H) * (x : H) * (c : H)⁻¹ ≠ (x : H)) := by
      classical
      let N : Subgroup H := Subgroup.normalizer (P : Set H)
      have hN : N = Subgroup.normalizer (P : Set H) := rfl
      have hNtop : N = ⊤ := by
        exact Subgroup.eq_top_of_card_eq (H := N) hcard.symm
      have hP_le_N : (P : Subgroup H) ≤ N := Subgroup.le_normalizer
      let PN : Subgroup N := (P : Subgroup H).subgroupOf N
      let : PN.Normal :=
        Subgroup.normal_subgroupOf_of_le_normalizer (by
          simp [N])
      obtain ⟨hquotient_cyclic, hquotient_card_dvd,
          hNormalizer_fixedPointFree, _⟩ :=
        h821_borel_quotient_data hFcard H P
          (by rw [← Subgroup.one_lt_card_iff_ne_bot, hPm]
              exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
                ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero,
                  fun h => hP_nontrivial (hPm.trans h)⟩)
          N hN PN rfl
      have hquotient_card_dvd_sub_one :
          Nat.card (N ⧸ PN) ∣ Nat.card F - 1 :=
        dvd_trans hquotient_card_dvd
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (Nat.card F - 1) 2))
      have hf_ne_zero : f ≠ 0 :=
        huppert_II_8_27_field_exponent_ne_zero hFcard
      have hp_dvd_cardF : p ∣ Nat.card F := by
        rw [hFcard]
        exact dvd_pow_self p hf_ne_zero
      have hp_not_dvd_cardF_sub_one : ¬ p ∣ Nat.card F - 1 := by
        intro hp_sub
        have hp_one : p ∣ 1 := by
          have hd := Nat.dvd_sub hp_dvd_cardF hp_sub
          have hcard_pos : 0 < Nat.card F := Nat.card_pos
          have hsub : Nat.card F - (Nat.card F - 1) = 1 := by
            omega
          rwa [hsub] at hd
        exact (Fact.out : p.Prime).not_dvd_one hp_one
      have hcop_p_quotient :
          Nat.Coprime p (Nat.card (N ⧸ PN)) :=
        Nat.Coprime.of_dvd_right hquotient_card_dvd_sub_one
          ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr
            hp_not_dvd_cardF_sub_one)
      have hPNcard : Nat.card PN = p ^ m := by
        calc
          Nat.card PN = Nat.card P :=
            Nat.card_congr
              (Subgroup.subgroupOfEquivOfLe hP_le_N).toEquiv
          _ = p ^ m := hPm
      have hPNindex : PN.index = Nat.card (N ⧸ PN) := rfl
      have hPN_coprime_index : Nat.Coprime (Nat.card PN) PN.index := by
        rw [hPNcard, hPNindex]
        exact hcop_p_quotient.pow_left m
      obtain ⟨CN, hcomp⟩ :=
        Subgroup.exists_right_complement'_of_coprime hPN_coprime_index
      have hCNcyclic : IsCyclic CN := by
        let eC : N ⧸ PN ≃* CN := hcomp.symm.QuotientMulEquiv
        let : IsCyclic (N ⧸ PN) := hquotient_cyclic
        exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
      let C : Subgroup H := CN.map N.subtype
      have hCcyclic : IsCyclic C := by
        let eC : CN ≃* C :=
          Subgroup.equivMapOfInjective CN N.subtype N.subtype_injective
        let : IsCyclic CN := hCNcyclic
        exact isCyclic_of_surjective eC.toMonoidHom eC.surjective
      have hPNmap : PN.map N.subtype = (P : Subgroup H) := by
        exact Subgroup.map_subgroupOf_eq_of_le hP_le_N
      have hdisjoint : Disjoint (P : Subgroup H) C := by
        rw [← hPNmap]
        exact Subgroup.disjoint_map N.subtype_injective hcomp.disjoint
      have hsup : (P : Subgroup H) ⊔ C = ⊤ := by
        rw [← hPNmap, ← Subgroup.map_sup, hcomp.sup_eq_top]
        rw [← MonoidHom.range_eq_map, N.range_subtype, hNtop]
      have hCNcard : Nat.card CN = Nat.card (N ⧸ PN) := by
        calc
          Nat.card CN = PN.index := hcomp.symm.index_eq_card.symm
          _ = Nat.card (N ⧸ PN) := hPNindex
      have hCcard : Nat.card C = Nat.card (N ⧸ PN) := by
        calc
          Nat.card C = Nat.card CN :=
            Subgroup.card_map_of_injective N.subtype_injective
          _ = Nat.card (N ⧸ PN) := hCNcard
      have hCdiv : Nat.card C ∣
          (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2 := by
        rw [hCcard]
        exact hquotient_card_dvd
      have hCfixedPointFree :
          ∀ c : C, c ≠ 1 →
            ∀ x : (P : Subgroup H), x ≠ 1 →
            (c : H) * (x : H) * (c : H)⁻¹ ≠ (x : H) := by
        intro c hc x hx
        rcases c.property with ⟨n, hnCN, hn⟩
        have hnPN : n ∉ PN := by
          intro hnmem
          have hn_one : n = 1 :=
            Subgroup.disjoint_def.mp hcomp.disjoint hnmem hnCN
          apply hc
          apply Subtype.ext
          change (c : H) = 1
          rw [← hn, hn_one]
          rfl
        have hnfree := hNormalizer_fixedPointFree n hnPN x hx
        intro hfix
        apply hnfree
        have hn' : (n : H) = (c : H) := hn
        rw [hn']
        exact hfix
      exact ⟨C, hCcyclic, hdisjoint, hsup, hCdiv,
        hCfixedPointFree⟩
    obtain ⟨C, hCcyclic, hPCdisjoint, hPCsup, hCdiv,
        hCfixedPointFree⟩ :=
      h826_cyclic_complement
    have h826_complement_order_divides_sylow :
        Nat.card C ∣ p ^ m - 1 := by
      let : (P : Subgroup H).Normal := hPnormal
      let : MulDistribMulAction C P :=
        MulDistribMulAction.compHom P
          ((MulAut.conjNormal (H := (P : Subgroup H))).comp C.subtype)
      have hfree :
          ∀ c : C, c ≠ 1 →
            ∀ x : (P : Subgroup H), c • x = x → x = 1 := by
        intro c hc x hfix
        by_contra hx
        have hconj :
            (c : H) * (x : H) * (c : H)⁻¹ = (x : H) := by
          have hconj' := congrArg Subtype.val hfix
          change (c : H) * (x : H) * (c : H)⁻¹ = (x : H) at hconj'
          exact hconj'
        exact hCfixedPointFree c hc x hx hconj
      have hdiv := h826_card_actor_dvd_group_card_sub_one hfree
      rwa [hPm] at hdiv
    have h826_complement_order_divides_ambient :
        Nat.card C ∣ (p ^ f - 1) / Nat.gcd (p ^ f - 1) 2 := by
      rw [← hFcard]
      exact hCdiv
    exact ⟨Nat.card C, h826_complement_order_divides_sylow,
      h826_complement_order_divides_ambient, P, C, hPnormal,
      hPelementary, hPm, hCcyclic, rfl, hPCdisjoint, hPCsup⟩
  have h826_A5_order_sixty
      (hcard60 : Nat.card H = 60)
      (hSylow5 : Nat.card (Sylow 5 H) = 6)
      (hfaithful : Function.Injective
        (MulAction.toPermHom H (Sylow 5 H))) :
      Nonempty (H ≃* alternatingGroup (Fin 5)) := by
    let : Fact (Nat.Prime 5) := ⟨by decide⟩
    let : FaithfulSMul H (Sylow 5 H) := by
      rw [faithfulSMul_iff]
      intro g hg
      apply hfaithful
      apply DFunLike.ext _ _
      intro Q
      simpa using hg Q
    exact huppert_II_8_25_transitive_degree_six_order_sixty
      (Sylow.isPretransitive_of_finite (p := 5) (G := H)) hSylow5 hcard60
  rcases h826_counting_shapes with hsemidirect | hA5 | hPGL | hPSL
  · obtain ⟨t, ht_subfield, ht_ambient, N, C, hNnormal, hNelem,
      hNcard, hCcyclic, hCcard, hdisjoint, hsup⟩ :=
      h826_semidirect_structure hsemidirect
    exact Or.inl ⟨m, t, ht_subfield, ht_ambient, N, C, hNnormal,
      hNelem, hNcard, hCcyclic, hCcard, hdisjoint, hsup⟩
  · rcases hA5 with
      ⟨hpm3, hcard60, hrestriction, hSylow5, hfaithful⟩
    have hHA5 := h826_A5_order_sixty hcard60 hSylow5 hfaithful
    exact Or.inr (Or.inl ⟨m, hpm3, hrestriction, hHA5⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨m, hm_ne_zero, hPGL.1, hPGL.2⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨m, hm_ne_zero, hPSL.1, hPSL.2⟩))

/-- Backward-compatible projection of the concrete II.8.26 endpoint. -/
theorem huppert_II_8_26_dickson_case_p_part_normalizer_large
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F))
    (P : Sylow p H) (hP_nontrivial : Nat.card P ≠ 1)
    (hnormalizer : Subgroup.normalizer (P : Set H) ≠ (P : Subgroup H)) :
    (∃ m t : ℕ,
      t ∣ p ^ m - 1 ∧
      t ∣ (p ^ f - 1) / Nat.gcd (p ^ f - 1) 2 ∧
      ∃ N C : Subgroup H,
        N.Normal ∧ IsElementaryAbelian p N ∧ Nat.card N = p ^ m ∧
        IsCyclic C ∧ Nat.card C = t ∧ Disjoint N C ∧ N ⊔ C = ⊤) ∨
    (∃ m : ℕ, p ^ m = 3 ∧
      (p = 5 ∨ 5 ∣ p ^ (2 * f) - 1) ∧
      Nonempty (H ≃* alternatingGroup (Fin 5))) ∨
    (∃ m : ℕ, m ≠ 0 ∧ 2 * m ∣ f ∧
      Nonempty (H ≃* Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m))) ∨
    (∃ m : ℕ, m ≠ 0 ∧ m ∣ f ∧
      Nonempty (H ≃* PSL2MatrixGroup (GaloisField p m))) := by
  rcases
      huppert_II_8_26_dickson_case_p_part_normalizer_large_with_subfield
        hFcard H P hP_nontrivial hnormalizer with
    hsemidirect | hA5 | hPGL | hPSL
  · exact Or.inl hsemidirect
  · exact Or.inr (Or.inl hA5)
  · rcases hPGL with ⟨m, hm, hmdiv, hiso, _hw⟩
    exact Or.inr (Or.inr (Or.inl ⟨m, hm, hmdiv, hiso⟩))
  · rcases hPSL with ⟨m, hm, hmdiv, hiso, _hw⟩
    exact Or.inr (Or.inr (Or.inr ⟨m, hm, hmdiv, hiso⟩))
/--
Huppert II, Main Theorem 8.27 (Dickson), stated as the direct subgroup
classification for `PSL(2,p^f)`.  The eight alternatives are written in the
statement itself rather than hidden behind a local classification-data type.
-/
theorem huppert_II_8_27_dickson_psl2_subgroup_classification_with_subfield
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F)) :
    IsElementaryAbelian p H ∨
      (∃ z : ℕ,
        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
        Nat.card H = z ∧ IsCyclic H) ∨
      (∃ z : ℕ,
        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
        Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
      ((p ≠ 2 ∨ Even f) ∧ Nonempty (H ≃* alternatingGroup (Fin 4))) ∨
      ((16 ∣ p ^ (2 * f) - 1) ∧ Nonempty (H ≃* Equiv.Perm (Fin 4))) ∨
      ((p = 5 ∨ 5 ∣ p ^ (2 * f) - 1) ∧
        Nonempty (H ≃* alternatingGroup (Fin 5))) ∨
      (∃ m t : ℕ,
        t ∣ p ^ m - 1 ∧
        t ∣ (p ^ f - 1) / Nat.gcd (p ^ f - 1) 2 ∧
        ∃ N C : Subgroup H,
          N.Normal ∧ IsElementaryAbelian p N ∧ Nat.card N = p ^ m ∧
          IsCyclic C ∧ Nat.card C = t ∧ Disjoint N C ∧ N ⊔ C = ⊤) ∨
      (∃ m : ℕ, m ≠ 0 ∧ m ∣ f ∧
        Nonempty (H ≃* PSL2MatrixGroup (GaloisField p m)) ∧
        Nonempty (SubfieldConjugacyWitness p m H)) ∨
      (∃ m : ℕ, m ≠ 0 ∧ 2 * m ∣ f ∧
        Nonempty (H ≃* Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m)) ∧
        Nonempty (SubfieldConjugacyWitness p m H)) := by
  let P : Sylow p H := default
  obtain ⟨m, hPm⟩ := P.isPGroup'.exists_card_eq
  by_cases hP_trivial : p ^ m = 1
  · have hp_not_dvd_card_H : ¬ p ∣ Nat.card H := by
      intro hpdiv
      have hpdvdP : p ∣ Nat.card P := P.dvd_card_of_dvd_card hpdiv
      rw [hPm, hP_trivial] at hpdvdP
      exact (Fact.out : p.Prime).not_dvd_one hpdvdP
    rcases huppert_II_8_24_dickson_case_no_p_part hFcard H hp_not_dvd_card_H with
      h | h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · have hP_nontrivial : Nat.card P ≠ 1 := by
      intro hPone
      apply hP_trivial
      rw [← hPm, hPone]
    by_cases hnormalizer :
        Subgroup.normalizer (P : Set H) = (P : Subgroup H)
    · have hpm : 1 < p ^ m := by
        exact Nat.one_lt_iff_ne_zero_and_ne_one.mpr
          ⟨pow_ne_zero m (Fact.out : p.Prime).ne_zero, hP_trivial⟩
      rcases huppert_II_8_23_dickson_case_p_part_normalizer_self
          hFcard H P hPm hpm hnormalizer with h | h | h
      · exact Or.inl h.2
      · rcases h with ⟨hpm2, z, hzodd, hzdiv, hHcard, hHdihedral⟩
        exact Or.inr (Or.inr (Or.inl ⟨z, hzdiv, hHcard, hHdihedral⟩))
      · rcases h with ⟨hpm3, hHA4⟩
        have hp_ne_two : p ≠ 2 := by
          intro hp
          subst p
          cases m with
          | zero => norm_num at hpm3
          | succ m =>
              rw [pow_succ] at hpm3
              omega
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl hp_ne_two, hHA4⟩)))
    · rcases huppert_II_8_26_dickson_case_p_part_normalizer_large_with_subfield
          hFcard H P hP_nontrivial hnormalizer with h | h | h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
      · rcases h with ⟨m, _hpm3, hrestriction, hA5⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl ⟨hrestriction, hA5⟩)))))
      · exact Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))
      · exact Or.inr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))

/-- Backward-compatible projection of Dickson's subgroup classification. -/
theorem huppert_II_8_27_dickson_psl2_subgroup_classification
    {F : Type u} [Field F] [Finite F] {p f : ℕ} [Fact p.Prime]
    (hFcard : Nat.card F = p ^ f) (H : Subgroup (PSL2MatrixGroup F)) :
    IsElementaryAbelian p H ∨
      (∃ z : ℕ,
        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
        Nat.card H = z ∧ IsCyclic H) ∨
      (∃ z : ℕ,
        ((z ∣ (Nat.card F - 1) / Nat.gcd (Nat.card F - 1) 2) ∨
          (z ∣ (Nat.card F + 1) / Nat.gcd (Nat.card F - 1) 2)) ∧
        Nat.card H = 2 * z ∧ Nonempty (H ≃* DihedralGroup z)) ∨
      ((p ≠ 2 ∨ Even f) ∧ Nonempty (H ≃* alternatingGroup (Fin 4))) ∨
      ((16 ∣ p ^ (2 * f) - 1) ∧ Nonempty (H ≃* Equiv.Perm (Fin 4))) ∨
      ((p = 5 ∨ 5 ∣ p ^ (2 * f) - 1) ∧
        Nonempty (H ≃* alternatingGroup (Fin 5))) ∨
      (∃ m t : ℕ,
        t ∣ p ^ m - 1 ∧
        t ∣ (p ^ f - 1) / Nat.gcd (p ^ f - 1) 2 ∧
        ∃ N C : Subgroup H,
          N.Normal ∧ IsElementaryAbelian p N ∧ Nat.card N = p ^ m ∧
          IsCyclic C ∧ Nat.card C = t ∧ Disjoint N C ∧ N ⊔ C = ⊤) ∨
      (∃ m : ℕ, m ≠ 0 ∧ m ∣ f ∧
        Nonempty (H ≃* PSL2MatrixGroup (GaloisField p m))) ∨
      (∃ m : ℕ, m ≠ 0 ∧ 2 * m ∣ f ∧
        Nonempty (H ≃* Matrix.ProjGenLinGroup (Fin 2) (GaloisField p m))) := by
  rcases
      huppert_II_8_27_dickson_psl2_subgroup_classification_with_subfield
        hFcard H with
    hElementary | hCyclic | hDihedral | hA4 | hS4 | hA5 |
      hSemidirect | hPSL | hPGL
  · exact Or.inl hElementary
  · exact Or.inr (Or.inl hCyclic)
  · exact Or.inr (Or.inr (Or.inl hDihedral))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hA4)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hS4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hA5)))))
  · exact Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hSemidirect))))))
  · rcases hPSL with ⟨m, hm, hmdiv, hiso, _hw⟩
    exact Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl ⟨m, hm, hmdiv, hiso⟩)))))))
  · rcases hPGL with ⟨m, hm, hmdiv, hiso, _hw⟩
    exact Or.inr
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr ⟨m, hm, hmdiv, hiso⟩)))))))
end Dickson
end CFSG.Glauberman

end

/-! ## from CFSG/Quasithin/Background/DicksonPerfectBasic.lean (70 lines) -/
section
namespace CFSG.Quasithin.Dickson

open scoped commutatorElement

-- PORT: backfill. Commutative groups are solvable (an instance upstream, absent at our pin).
instance (priority := 100) isSolvable_of_isMulCommutative_backfill (G : Type*) [Group G]
    [IsMulCommutative G] : Group.IsSolvable G :=
  Group.isSolvable_of_comm (isMulCommutative_iff.1 inferInstance)

def dihedralSign (n : ℕ) : DihedralGroup n →* Multiplicative (ZMod 2) where
  toFun x := match x with
    | .r _ => 1
    | .sr _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' := by
    rintro (a | a) (b | b)
    · simp [DihedralGroup.r_mul_r]
    · simp [DihedralGroup.r_mul_sr]
    · simp [DihedralGroup.sr_mul_r]
    · simp only [DihedralGroup.sr_mul_sr]
      rw [← ofAdd_add]
      rfl

theorem isSolvable_dihedral (n : ℕ) : Group.IsSolvable (DihedralGroup n) := by
  have hr : ∀ a : DihedralGroup n, dihedralSign n a = 1 → ∃ i, a = DihedralGroup.r i := by
    rintro (i | i) h
    · exact ⟨i, rfl⟩
    · exfalso
      have h1 : dihedralSign n (DihedralGroup.sr i) = Multiplicative.ofAdd (1 : ZMod 2) := rfl
      rw [h1] at h
      exact absurd (congrArg Multiplicative.toAdd h) (by decide)
  have hker : IsMulCommutative (dihedralSign n).ker := ⟨⟨fun a b => by
    obtain ⟨i, hi⟩ := hr a a.2
    obtain ⟨j, hj⟩ := hr b b.2
    apply Subtype.ext
    change (a : DihedralGroup n) * b = b * a
    rw [hi, hj, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]⟩⟩
  have hquot : IsMulCommutative (DihedralGroup n ⧸ (dihedralSign n).ker) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
      (Abelianization.commutator_subset_ker _)
  exact (Group.isSolvable_iff_subgroup_quotient (dihedralSign n).ker).2 ⟨inferInstance, inferInstance⟩
    -- PORT: `isSolvable_of_subgroup_quotient` is `isSolvable_iff_subgroup_quotient` at our pin

theorem sl2_three_perfect_eq_bot (K : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)))
    (hK : ⁅K, K⁆ = K) : K = ⊥ := by
  have hmul : ∀ a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3),
      a ^ 4 = 1 → b ^ 4 = 1 → (a * b) ^ 4 = 1 := by decide +kernel
  have hcomm : ∀ a b : Matrix.SpecialLinearGroup (Fin 2) (ZMod 3), ⁅a, b⁆ ^ 4 = 1 := by
    decide +kernel
  let T : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
    { carrier := {x | x ^ 4 = 1}
      mul_mem' := fun {a b} ha hb => hmul a b ha hb
      one_mem' := one_pow 4
      inv_mem' := fun {a} ha => by
        have : a ^ 4 = 1 := ha
        change a⁻¹ ^ 4 = 1
        rw [inv_pow, this, inv_one] }
  have hKT : K ≤ T := by
    rw [← hK]
    exact Subgroup.commutator_le.mpr fun a _ b _ => hcomm a b
  by_contra hne
  have : Nontrivial K := (Subgroup.nontrivial_iff_ne_bot K).2 hne
  have hperf : Group.IsPerfect K := Subgroup.isPerfect_iff.mpr hK
  have hp : IsPGroup 2 K := fun x => ⟨2, Subtype.ext (hKT x.2)⟩
  have := hp.isNilpotent
  exact Group.IsPerfect.not_isNilpotent K ‹_›

end CFSG.Quasithin.Dickson

end

/-! ## PORT shim: the two CFSG-internal names `PSL2Cardinality` takes from `GorensteinWalter.Classification`
(`CFSG/ThirdParty/QiuzhenCFSG/GorensteinWalter/Classification.lean`, not pulled: it drags in 59 files).
Bodies are copied verbatim from there. -/
section
open Matrix
namespace CFSG.GorensteinWalter
universe u
/-- `PSL(2,K)`. -/
abbrev PSL2 (K : Type u) [CommRing K] :=
  ProjectiveSpecialLinearGroup (Fin 2) K
/-- A positive power of an odd prime. -/
def IsOddPrimePower (q : ℕ) : Prop :=
  ∃ p n : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ n ∧ q = p ^ n
end CFSG.GorensteinWalter
end

/-! ## from CFSG/ThirdParty/QiuzhenCFSG/GorensteinWalter/PSL2Cardinality.lean (199 lines) -/
section
namespace CFSG
end CFSG
open CFSG

/-!
# Cardinalities of `SL₂` and `PSL₂` over finite fields

This module records the order calculations used by the odd-characteristic
`PSL₂` Sylow analysis.  The `SL₂` formula is obtained from the determinant
kernel in `GL₂`; in odd characteristic the scalar center has the two roots
of unity `±1`, so quotienting gives the usual `PSL₂` formula.
-/

noncomputable section

open Matrix
open scoped MatrixGroups

namespace CFSG.GorensteinWalter

private lemma specialLinearGroup_fin_two_card_eq_det_ker
    (K : Type*) [Field K] [Fintype K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) =
      Nat.card ((Matrix.GeneralLinearGroup.det :
        Matrix.GeneralLinearGroup (Fin 2) K →* Kˣ).ker) := by
  let f : Matrix.SpecialLinearGroup (Fin 2) K →*
      (Matrix.GeneralLinearGroup.det :
        Matrix.GeneralLinearGroup (Fin 2) K →* Kˣ).ker :=
    Matrix.SpecialLinearGroup.toGL.codRestrict _ (by
      intro A
      exact MonoidHom.mem_ker.mpr
        (Matrix.SpecialLinearGroup.coeToGL_det A))
  have hf_inj : Function.Injective f := by
    intro A B h
    apply Matrix.SpecialLinearGroup.toGL_injective
    exact congrArg Subtype.val h
  have hf_surj : Function.Surjective f := by
    intro A
    refine ⟨⟨(A : Matrix.GeneralLinearGroup (Fin 2) K).1, ?_⟩, ?_⟩
    · have hdet := MonoidHom.mem_ker.mp A.property
      change ((A : Matrix.GeneralLinearGroup (Fin 2) K).1).det = 1
      simpa [Matrix.GeneralLinearGroup.val_det_apply] using
        congrArg Units.val hdet
    · apply Subtype.ext
      apply Units.ext
      rfl
  exact Nat.card_congr (MulEquiv.ofBijective f ⟨hf_inj, hf_surj⟩).toEquiv

/-- The order formula `|SL₂(K)| = q(q² - 1)` for a finite field of order
`q = Nat.card K`. -/
theorem sl2_card_formula (K : Type*) [Field K] [Finite K] :
    Nat.card (Matrix.SpecialLinearGroup (Fin 2) K) =
      Nat.card K * (Nat.card K ^ 2 - 1) := by
  classical
  let : Fintype K := Fintype.ofFinite K
  let d : Matrix.GeneralLinearGroup (Fin 2) K →* Kˣ :=
    Matrix.GeneralLinearGroup.det
  have hdet_surj : Function.Surjective d :=
    Matrix.GeneralLinearGroup.det_surjective
  have hidx : d.ker.index = Nat.card Kˣ := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hdet_surj,
      Subgroup.card_top]
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) =
      (Fintype.card K ^ 2 - 1) *
        (Fintype.card K ^ 2 - Fintype.card K) := by
    rw [Matrix.card_GL_field]
    norm_num [Fintype.card_fin]
  have hker : Nat.card d.ker * d.ker.index =
      Nat.card (Matrix.GeneralLinearGroup (Fin 2) K) :=
    Subgroup.card_mul_index d.ker
  have hunit : Fintype.card Kˣ = Fintype.card K - 1 :=
    Fintype.card_units K
  have hGL' : Fintype.card (Matrix.GeneralLinearGroup (Fin 2) K) =
      (Fintype.card K ^ 2 - 1) *
        (Fintype.card K ^ 2 - Fintype.card K) := by
    simpa only [Nat.card_eq_fintype_card] using hGL
  have hker' : Nat.card d.ker * (Fintype.card K - 1) =
      (Fintype.card K ^ 2 - 1) *
        (Fintype.card K ^ 2 - Fintype.card K) := by
    simpa [hidx, hunit, hGL'] using hker
  have hq : 1 < Fintype.card K :=
    Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hqsub : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt hq
  have hfactor : Fintype.card K ^ 2 - Fintype.card K =
      Fintype.card K * (Fintype.card K - 1) := by
    rw [pow_two, Nat.mul_sub_left_distrib]
    simp
  have hker'' : Nat.card d.ker * (Fintype.card K - 1) =
      (Fintype.card K * (Fintype.card K ^ 2 - 1)) *
        (Fintype.card K - 1) := by
    calc
      Nat.card d.ker * (Fintype.card K - 1) =
          (Fintype.card K ^ 2 - 1) *
            (Fintype.card K ^ 2 - Fintype.card K) := hker'
      _ = (Fintype.card K * (Fintype.card K ^ 2 - 1)) *
          (Fintype.card K - 1) := by rw [hfactor]; ac_rfl
  have hcardker : Nat.card d.ker =
      Fintype.card K * (Fintype.card K ^ 2 - 1) :=
    Nat.eq_of_mul_eq_mul_right hqsub hker''
  rw [specialLinearGroup_fin_two_card_eq_det_ker, hcardker]
  simp only [Nat.card_eq_fintype_card]

/-- Over a field of characteristic different from two, the two square roots
of one are exactly `1` and `-1`. -/
theorem rootsOfUnity_two_of_char_ne_two
    (K : Type*) [Field K] [Finite K] (hchar : (2 : K) ≠ 0) :
    Nat.card (rootsOfUnity 2 K) = 2 := by
  let : Fintype K := Fintype.ofFinite K
  let z : rootsOfUnity 2 K :=
    ⟨(-1 : Kˣ), by
      rw [mem_rootsOfUnity]
      apply Units.ext
      simp [pow_two]⟩
  have hz : z ≠ (1 : rootsOfUnity 2 K) := by
    intro hz
    have hvU : (-1 : Kˣ) = 1 := by
      simpa [z] using
        congrArg (fun x : rootsOfUnity 2 K ↦ (x : Kˣ)) hz
    have hv' : (-1 : K) = 1 := congrArg Units.val hvU
    apply hchar
    calc
      (2 : K) = 1 - (-1) := by ring
      _ = 1 - 1 := by rw [hv']
      _ = 0 := by ring
  apply (Nat.card_eq_two_iff' (1 : rootsOfUnity 2 K)).2
  refine ⟨z, hz, ?_⟩
  intro y hy
  have hyPow : (y : Kˣ) ^ 2 = 1 :=
    (mem_rootsOfUnity 2 (y : Kˣ)).mp y.property
  let a : K := ((y : Kˣ) : K)
  have hyPow' : a ^ 2 = 1 := by
    simpa [a] using congrArg Units.val hyPow
  have hfactor : (a - 1) * (a + 1) = 0 := by
    calc
      (a - 1) * (a + 1) = a ^ 2 - 1 := by ring
      _ = 0 := by rw [hyPow']; ring
  rcases mul_eq_zero.mp hfactor with hminus | hplus
  · exfalso
    apply hy
    apply Subtype.ext
    apply Units.ext
    change a = 1
    exact sub_eq_zero.mp hminus
  · apply Subtype.ext
    apply Units.ext
    change a = -1
    exact eq_neg_of_add_eq_zero_left hplus

/-- The order formula `|PSL₂(K)| = q(q² - 1) / 2` when the finite field
order `q = Nat.card K` is an odd prime power. -/
theorem psl2_card_formula
    (K : Type*) [Field K] [Finite K]
    (hodd : IsOddPrimePower (Nat.card K)) :
    Nat.card (PSL2 K) = Nat.card K * (Nat.card K ^ 2 - 1) / 2 := by
  let : Fintype K := Fintype.ofFinite K
  rcases hodd with ⟨p, n, hp, hpOdd, _hn, hcard⟩
  have hcardF : Fintype.card K = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact hcard
  let : Fact p.Prime := ⟨hp⟩
  let : CharP K p := charP_of_card_eq_prime_pow hcardF
  have hchar : (2 : K) ≠ 0 := by
    intro h2
    have hpdiv : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp h2
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hpdiv
    subst p
    rcases hpOdd with ⟨k, hk⟩
    omega
  have hc : Nat.card (Subgroup.center
      (Matrix.SpecialLinearGroup (Fin 2) K)) = 2 := by
    let e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity'
      (i := (0 : Fin 2)) (R := K)
    rw [Nat.card_congr e.toEquiv]
    exact rootsOfUnity_two_of_char_ne_two K hchar
  change Nat.card (Matrix.SpecialLinearGroup (Fin 2) K ⧸
    Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)) = _
  rw [← Subgroup.index_eq_card]
  have hi := Subgroup.index_mul_card
    (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K))
  rw [hc, sl2_card_formula] at hi
  have heq : Nat.card K * (Nat.card K ^ 2 - 1) =
      2 * (Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) K)).index := by
    calc
      Nat.card K * (Nat.card K ^ 2 - 1) =
          (Subgroup.center
            (Matrix.SpecialLinearGroup (Fin 2) K)).index * 2 := hi.symm
      _ = 2 * (Subgroup.center
          (Matrix.SpecialLinearGroup (Fin 2) K)).index := Nat.mul_comm _ _
  have hdvd : 2 ∣ Nat.card K * (Nat.card K ^ 2 - 1) := ⟨_, heq⟩
  exact ((Nat.div_eq_iff_eq_mul_right (by norm_num) hdvd).2 heq).symm

end CFSG.GorensteinWalter
end
end

/-! ## from CFSG/Quasithin/Background/DicksonPerfectPSL2.lean (93 lines) -/
section
namespace CFSG.Quasithin.Dickson

open CFSG.Glauberman.Dickson CFSG.GorensteinWalter
open scoped commutatorElement

-- PORT: backfill. `Equiv.Perm (Fin 4)` is solvable (`Equiv.Perm.isSolvable` / `alternatingGroup.isSolvable`
-- upstream, absent at our pin): the chain `⊤ ≥ A₄ ≥ V₄ ≥ ⊥` has each commutator step inside the next term,
-- checked by `decide +kernel` over the 24 permutations.
open scoped commutatorElement in
theorem isSolvable_perm_four_backfill : Group.IsSolvable (Equiv.Perm (Fin 4)) := by
  have d0 : ∀ a b : Equiv.Perm (Fin 4), (a * a = 1 ∧ Equiv.Perm.sign a = 1) →
      (b * b = 1 ∧ Equiv.Perm.sign b = 1) → (a * b) * (a * b) = 1 ∧ Equiv.Perm.sign (a * b) = 1 := by
    decide +kernel
  have d0' : ∀ a : Equiv.Perm (Fin 4), (a * a = 1 ∧ Equiv.Perm.sign a = 1) →
      (a⁻¹ * a⁻¹ = 1 ∧ Equiv.Perm.sign a⁻¹ = 1) := by
    decide +kernel
  have d1 : ∀ x y : Equiv.Perm (Fin 4), Equiv.Perm.sign ⁅x, y⁆ = 1 := by decide +kernel
  have d2 : ∀ x y : Equiv.Perm (Fin 4), Equiv.Perm.sign x = 1 → Equiv.Perm.sign y = 1 →
      (⁅x, y⁆ * ⁅x, y⁆ = 1 ∧ Equiv.Perm.sign ⁅x, y⁆ = 1) := by decide +kernel
  have d3 : ∀ x y : Equiv.Perm (Fin 4), (x * x = 1 ∧ Equiv.Perm.sign x = 1) →
      (y * y = 1 ∧ Equiv.Perm.sign y = 1) → ⁅x, y⁆ = 1 := by decide +kernel
  let V : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {σ | σ * σ = 1 ∧ Equiv.Perm.sign σ = 1}
      mul_mem' := fun {a b} ha hb => d0 a b ha hb
      one_mem' := by decide +kernel
      inv_mem' := fun {a} ha => d0' a ha }
  have h1 : ⁅(⊤ : Subgroup (Equiv.Perm (Fin 4))), ⊤⁆ ≤ alternatingGroup (Fin 4) := by
    rw [Subgroup.commutator_le]
    intro x _ y _
    exact Equiv.Perm.mem_alternatingGroup.2 (d1 x y)
  have h2 : ⁅alternatingGroup (Fin 4), alternatingGroup (Fin 4)⁆ ≤ V := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    exact d2 x y (Equiv.Perm.mem_alternatingGroup.1 hx) (Equiv.Perm.mem_alternatingGroup.1 hy)
  have h3 : ⁅V, V⁆ ≤ ⊥ := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    exact d3 x y hx hy
  refine ⟨⟨3, ?_⟩⟩
  rw [eq_bot_iff]
  have e1 : derivedSeries (Equiv.Perm (Fin 4)) 1 ≤ alternatingGroup (Fin 4) := by
    rw [derivedSeries_succ, derivedSeries_zero]; exact h1
  have e2 : derivedSeries (Equiv.Perm (Fin 4)) 2 ≤ V := by
    rw [derivedSeries_succ]
    exact (Subgroup.commutator_mono e1 e1).trans h2
  rw [derivedSeries_succ]
  exact (Subgroup.commutator_mono e2 e2).trans h3

theorem not_isSolvable_alt_five : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  have hnc : ¬ ∀ a b : alternatingGroup (Fin 5), a * b = b * a := by decide +kernel
  exact fun h => hnc ((IsSimpleGroup.comm_iff_isSolvable (G := alternatingGroup (Fin 5))).2 h)
  -- PORT: `G` made explicit, the old elaboration order no longer infers it

theorem card_alt_five : Nat.card (alternatingGroup (Fin 5)) = 60 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

theorem dickson_prime_cases {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (L : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))) :
    Group.IsSolvable L ∨ L = ⊤ ∨
      (Nonempty (L ≃* alternatingGroup (Fin 5)) ∧ (p = 5 ∨ 5 ∣ p ^ 2 - 1)) := by
  have hF : Nat.card (ZMod p) = p ^ 1 := by rw [Nat.card_zmod, pow_one]
  rcases huppert_II_8_27_dickson_psl2_subgroup_classification hF L with
    h1 | ⟨z, -, -, hcyc⟩ | ⟨z, -, -, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, ⟨e⟩⟩ | ⟨h5, ⟨e⟩⟩ |
      ⟨m, t, -, -, N, C, hN, hNel, -, hC, -, -, hsup⟩ | ⟨m, hm, hmf, ⟨e⟩⟩ | ⟨m, hm, hmf, -⟩
  · have := h1.toIsMulCommutative
    exact Or.inl inferInstance
  · exact Or.inl inferInstance
  · have := isSolvable_dihedral z
    exact Or.inl (Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective)
  · have : Group.IsSolvable (Equiv.Perm (Fin 4)) := isSolvable_perm_four_backfill
    -- PORT: `alternatingGroup (Fin 4)` is a subgroup of the solvable `Perm (Fin 4)`
    exact Or.inl (Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective)
  · have : Group.IsSolvable (Equiv.Perm (Fin 4)) := isSolvable_perm_four_backfill -- PORT: backfill, see above
    exact Or.inl (Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective)
  · exact Or.inr (Or.inr ⟨⟨e⟩, by simpa using h5⟩)
  · left
    have := hN
    have hcomm : commutator L ≤ N :=
      Subgroup.Normal.commutator_le_of_self_sup_commutative_eq_top hsup inferInstance
    have hNs : Group.IsSolvable N := by
      have := hNel.toIsMulCommutative
      infer_instance
    have hQs : Group.IsSolvable (L ⧸ N) := by
      have : IsMulCommutative (L ⧸ N) :=
        Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hcomm
      infer_instance
    exact (Group.isSolvable_iff_subgroup_quotient N).2 ⟨hNs, hQs⟩ -- PORT: `isSolvable_of_subgroup_quotient` is `isSolvable_iff_subgroup_quotient` at our pin
  · right; left
    have hm1 : m = 1 := Nat.dvd_one.mp hmf
    subst hm1
    have hK : Nat.card (GaloisField p 1) = p ^ 1 := GaloisField.card p 1 one_ne_zero
    have hodd : Odd p := hp.out.odd_of_ne_two hp2
    have hc1 := psl2_card_formula (GaloisField p 1) ⟨p, 1, hp.out, hodd, le_rfl, hK⟩
    have hc2 := psl2_card_formula (ZMod p) ⟨p, 1, hp.out, hodd, le_rfl, hF⟩
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_congr e.toEquiv, hc1, hc2, hK, hF]
  · exfalso
    have := Nat.le_of_dvd one_pos hmf
    omega

theorem perfect_subgroup_psl2_prime
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (L : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)))
    (hperf : ⁅L, L⁆ = L) (hne : L ≠ ⊥) :
    L = ⊤ ∨ (Nonempty (L ≃* alternatingGroup (Fin 5)) ∧ (p = 5 ∨ 5 ∣ p ^ 2 - 1)) := by
  have hLp : Group.IsPerfect L := Subgroup.isPerfect_iff.mpr hperf
  have : Nontrivial L := (Subgroup.nontrivial_iff_ne_bot L).2 hne
  rcases dickson_prime_cases hp2 L with hs | h | h
  · exact (Group.IsPerfect.not_isSolvable L hs).elim
  · exact Or.inl h
  · exact Or.inr h

theorem overgroup_alternating_five_psl2_prime
    {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {M L : Subgroup (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod p))} (hML : M ≤ L)
    (hM : Nonempty (M ≃* alternatingGroup (Fin 5))) : L = ⊤ ∨ Nat.card L = 60 := by
  obtain ⟨eM⟩ := hM
  rcases dickson_prime_cases hp2 L with hs | h | ⟨⟨e⟩, -⟩
  · exfalso
    have hMs : Group.IsSolvable M :=
      Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion hML)
        (Subgroup.inclusion_injective hML)
    exact not_isSolvable_alt_five
      (Group.isSolvable_of_isSolvable_injective (f := eM.symm.toMonoidHom) eM.symm.injective)
  · exact Or.inl h
  · right
    rw [Nat.card_congr e.toEquiv, card_alt_five]

end CFSG.Quasithin.Dickson

end

/-! ## Anthropic FLT closure (PORT: pasted, see the header) -/

section AnthropicFLT


/-! ### BEGIN pasted: Definitions_Def_Compat_Mathlib430.lean -/
/-
Copyright: the vendored blocks below are verbatim copies from Mathlib (Apache-2.0; see Mathlib's LICENSE),
release v4.30.0 = leanprover-community/mathlib4 commit c5ea00351c28e24afc9f0f84379aa41082b1188f, with declarations
RENAMED (suffix `Finsupp` / trailing prime) so they do not clash with Mathlib v4.33.0. Bodies are the Mathlib v4.30.0 text
with its docstrings omitted, otherwise byte-identical unless a line is marked `-- [port]`.
-/

set_option autoImplicit false

/-! ## Block A — Mathlib v4.30.0 Mathlib/RepresentationTheory/Basic.lean:391-419 (section MulAction), names suffixed `Finsupp` -/

namespace Representation

section MulAction

variable (k : Type*) [Semiring k] (G : Type*) [Monoid G] (H : Type*) [MulAction G H]

noncomputable def ofMulActionFinsupp : Representation k G (H →₀ k) where
  toFun g := Finsupp.lmapDomain k k (g • ·)
  map_one' := by
    ext x y
    simp
  map_mul' x y := by
    ext z w
    simp [mul_smul]

noncomputable abbrev leftRegularFinsupp := ofMulActionFinsupp k G G

noncomputable abbrev diagonalFinsupp (n : ℕ) := ofMulActionFinsupp k G (Fin n → G)

variable {k G H}

theorem ofMulActionFinsupp_def (g : G) : ofMulActionFinsupp k G H g = Finsupp.lmapDomain k k (g • ·) :=
  rfl

@[simp]
theorem ofMulActionFinsupp_single (g : G) (x : H) (r : k) :
    ofMulActionFinsupp k G H g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

end MulAction

/-! ## Block B — Mathlib v4.30.0 Mathlib/RepresentationTheory/Basic.lean:472-483 (section Group) -/

section Group

variable {k G V : Type*} [Semiring k] [Group G] [AddCommMonoid V] [Module k V]
  (ρ : Representation k G V)
@[simp]
theorem ofMulActionFinsupp_apply {H : Type*} [MulAction G H] (g : G) (f : H →₀ k) (h : H) :
    ofMulActionFinsupp k G H g f h = f (g⁻¹ • h) := by
  conv_lhs => rw [← smul_inv_smul g h]
  let h' := g⁻¹ • h
  change ofMulActionFinsupp k G H g f (g • h') = f h'
  have hg : Function.Injective (g • · : H → H) := by
    intro h₁ h₂
    simp
  simp only [ofMulActionFinsupp_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_apply, hg]

end Group

section Bridge

variable (k : Type*) [Semiring k] (G : Type*) [Monoid G] (H : Type*) [MulAction G H]

noncomputable def ofMulActionFinsuppEquiv : (ofMulActionFinsupp k G H).Equiv (ofMulAction k G H) :=
  Equiv.mk (MonoidAlgebra.coeffLinearEquiv k).symm fun g => by
    rw [ofMulAction_def, ofMulActionFinsupp_def]
    ext
    simp

end Bridge

end Representation

/-! ## Block C — Mathlib v4.30.0 Mathlib/RepresentationTheory/Rep/Basic.lean:336-346 and 404-412, names suffixed `Finsupp` -/

namespace Rep

open CategoryTheory

universe w' u v

variable {k : Type u} {G : Type v} [Ring k] [Monoid G]

section

variable (k G)

noncomputable abbrev ofMulActionFinsupp (H : Type w') [MulAction G H] : Rep k G := -- [port] `noncomputable` added (4.30 file had a noncomputable section)
  of <| Representation.ofMulActionFinsupp k G H

noncomputable abbrev leftRegularFinsupp : Rep k G := -- [port] noncomputable
  ofMulActionFinsupp k G G

noncomputable abbrev diagonalFinsupp (n : ℕ) : Rep k G := -- [port] noncomputable
  ofMulActionFinsupp k G (Fin n → G)

noncomputable def ofMulActionFinsuppIso (H : Type w') [MulAction G H] :
    ofMulActionFinsupp k G H ≅ ofMulAction k G H :=
  mkIso (Representation.ofMulActionFinsuppEquiv k G H)

end

noncomputable abbrev leftRegularHomFinsupp (A : Rep k G) (x : A) : leftRegularFinsupp k G ⟶ A := -- [port] noncomputable
  Rep.ofHom ⟨Finsupp.lift A k G fun g ↦ A.ρ g x, fun g ↦ by ext; simp⟩

theorem leftRegularHomFinsupp_hom_single {A : Rep k G} (g : G) (x : A) (r : k) :
    (leftRegularHomFinsupp A x).hom (.single g r) = r • A.ρ g x := by
  simp [leftRegularHomFinsupp]

end Rep

/-! ## Block D — AddAut: Mathlib v4.30.0 Mathlib/Algebra/Group/End.lean:746-801 (+ GroupWithZero/Action/Basic.lean:89-92 and :104-112, Ring/AddAut.lean:32), lemma names primed -/

namespace AddAut

section Compat430

variable (A : Type*) [Add A]

instance : Group (AddAut A) where
  mul g h := AddEquiv.trans h g
  one := AddEquiv.refl _
  inv := AddEquiv.symm
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl
  inv_mul_cancel := AddEquiv.self_trans_symm

/- The following thirteen lemmas are Mathlib v4.30.0 `Mathlib/Algebra/Group/End.lean:758-801`
verbatim except that each name carries a trailing prime. -/

@[simp]
theorem coe_mul' (e₁ e₂ : AddAut A) : ⇑(e₁ * e₂) = e₁ ∘ e₂ :=
  rfl

@[simp]
theorem coe_one' : ⇑(1 : AddAut A) = id :=
  rfl

@[simp]
theorem coe_inv' (e : AddAut A) : ⇑e⁻¹ = e.symm := rfl

theorem mul_def' (e₁ e₂ : AddAut A) : e₁ * e₂ = e₂.trans e₁ :=
  rfl

theorem one_def' : (1 : AddAut A) = AddEquiv.refl _ :=
  rfl

theorem inv_def' (e₁ : AddAut A) : e₁⁻¹ = e₁.symm :=
  rfl

@[simp]
theorem mul_apply' (e₁ e₂ : AddAut A) (a : A) : (e₁ * e₂) a = e₁ (e₂ a) :=
  rfl

@[simp]
theorem one_apply' (a : A) : (1 : AddAut A) a = a :=
  rfl

@[simp]
theorem inv_symm' (e : AddAut A) : e⁻¹.symm = e := rfl

@[simp]
theorem symm_inv' (e : AddAut A) : e.symm⁻¹ = e := rfl

@[simp]
theorem inv_apply' (e : AddAut A) (a : A) : e⁻¹ a = e.symm a := rfl

theorem inv_apply_self' (e : AddAut A) (a : A) : e⁻¹ (e a) = a :=
  AddEquiv.apply_symm_apply _ _

theorem apply_inv_self' (e : AddAut A) (a : A) : e (e⁻¹ a) = a :=
  AddEquiv.apply_symm_apply _ _

example (e₁ e₂ : AddAut A) : e₁ * e₂ = e₁ + e₂ := rfl
example : (1 : AddAut A) = 0 := rfl
example (e : AddAut A) : e⁻¹ = -e := rfl

end Compat430

end AddAut

@[simps]
def DistribMulAction.toAddAut' (G A : Type*) [Group G] [AddMonoid A] [DistribMulAction G A] :
    G →* AddAut A where
  toFun := DistribMulAction.toAddEquiv A
  map_one' := AddEquiv.ext (one_smul _)
  map_mul' _ _ := AddEquiv.ext (mul_smul _ _)

@[simps! +simpRhs]
def AddAut.mulLeft' {R : Type*} [Semiring R] : Rˣ →* AddAut R :=
  DistribMulAction.toAddAut' _ _

/-! ### Block D (continued) — Mathlib v4.30.0 Mathlib/Algebra/GroupWithZero/Action/Basic.lean:104-112: the tautological `DistribMulAction (AddAut A) A`
(`AddAut.applyDistribMulAction`, its `smul_def` and `apply_faithfulSMul`), dropped in v4.33.0 together with the multiplicative structure;
vendored with primed names on top of the Group instance above. -/

namespace AddAut
instance applyDistribMulAction' {A : Type*} [AddMonoid A] : DistribMulAction (AddAut A) A where
  smul := (· <| ·)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero := AddEquiv.map_zero
  smul_add := AddEquiv.map_add

@[simp] protected theorem smul_def' {A : Type*} [AddMonoid A] (f : AddAut A) (a : A) : f • a = f a := rfl

instance apply_faithfulSMul' {A : Type*} [AddMonoid A] : FaithfulSMul (AddAut A) A :=
  ⟨fun h => AddEquiv.ext h⟩
end AddAut

/-! ## Block E — elliptic (divisibility) sequence predicates: Mathlib v4.30.0
Mathlib/NumberTheory/EllipticDivisibilitySequence.lean:78-110 (verbatim; names primed). Vendored because Mathlib v4.33.0 (db584cd6,
same file :286-295) RENAMED AND REDEFINED them (`IsEllipticSequence W := ∀ p q r, IsEllipticNet.rel W p q r 0 = 0`,
`IsDvdSequence` over ℤ instead of ℕ) and kept the 4.30 names only as deprecated aliases of the NEW predicates. -/

section IsEllDivSequence430

universe u

variable {R : Type u} [CommRing R]

variable (W : ℤ → R)

def IsEllSequence' : Prop :=
  ∀ m n r : ℤ, W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

def IsDivSequence' : Prop :=
  ∀ m n : ℕ, m ∣ n → W m ∣ W n

def IsEllDivSequence' : Prop :=
  IsEllSequence' W ∧ IsDivSequence' W

lemma isEllSequence'_id : IsEllSequence' id :=
  fun _ _ _ => by simp_rw [id_eq]; ring1

lemma isDivSequence'_id : IsDivSequence' id :=
  fun _ _ => Int.ofNat_dvd.mpr

theorem isEllDivSequence'_id : IsEllDivSequence' id :=
  ⟨isEllSequence'_id, isDivSequence'_id⟩

variable {W}

lemma IsEllSequence'.smul (h : IsEllSequence' W) (x : R) : IsEllSequence' (x • W) :=
  fun m n r => by
    linear_combination (norm := (simp_rw [Pi.smul_apply, smul_eq_mul]; ring1)) x ^ 4 * h m n r

lemma IsDivSequence'.smul (h : IsDivSequence' W) (x : R) : IsDivSequence' (x • W) :=
  fun m n r => mul_dvd_mul_left x <| h m n r

lemma IsEllDivSequence'.smul (h : IsEllDivSequence' W) (x : R) : IsEllDivSequence' (x • W) :=
  ⟨h.left.smul x, h.right.smul x⟩

end IsEllDivSequence430


/-! ## Block F — notation `α ^+ M` for `FixedPoints.addSubgroup M α`: Mathlib v4.30.0 Mathlib/Algebra/Ring/Action/Submonoid.lean:43
(verbatim). Mathlib v4.33.0 removed the notation line; the definition itself is unchanged, so re-declaring the notation keeps
every tree statement that uses it textually and semantically identical. -/

notation α "^+" M:51 => FixedPoints.addSubgroup M α

/-! ## Block G — ramification/inertia cardinality lemmas under the separability hypothesis (adapted from Mathlib v4.30.0,
Mathlib/NumberTheory/RamificationInertia/Galois.lean; v4.33.0 restates them assuming PerfectField of the residue field). Theorems only,
primed names; no definitions involved. -/

namespace Ideal

section inertia430

variable {R S G : Type*} [CommRing R] [CommRing S] [Algebra R S] [Group G]
  [MulSemiringAction G S] [IsGaloisGroup G R S] [Finite G]

open scoped Pointwise


attribute [local instance] Ideal.Quotient.field in
theorem card_stabilizer_eq_card_inertia_mul_finrank' (p : Ideal R) [p.IsMaximal]
    (P : Ideal S) [P.LiesOver p] [P.IsMaximal] [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    Nat.card (MulAction.stabilizer G P) = Nat.card (inertia G P) *
      Module.finrank (R ⧸ p) (S ⧸ P) := by
  have : IsGalois (R ⧸ p) (S ⧸ P) := { __ := Ideal.Quotient.normal (A := R) G p P }
  have := Ideal.Quotient.finite_of_isInvariant G p P
  have : Subgroup.index _ = _ := Nat.card_congr
    (Quotient.stabilizerQuotientInertiaEquiv G p P).toEquiv
  rw [← IsGalois.card_aut_eq_finrank, ← this,
    ← ((inertia G P).subgroupOf (MulAction.stabilizer G P)).card_mul_index,
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe (inertia_le_stabilizer (M := G) P)).toEquiv,
    AddSubgroup.subgroupOf_inertia]

lemma ncard_primesOver_mul_card_inertia_mul_finrank' (p : Ideal R) [p.IsMaximal]
    (P : Ideal S) [P.LiesOver p] [P.IsMaximal] [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    (p.primesOver S).ncard * Nat.card (P.inertia G) *
      Module.finrank (R ⧸ p) (S ⧸ P) = Nat.card G := by
  rw [mul_assoc, ← card_stabilizer_eq_card_inertia_mul_finrank',
    ← Algebra.IsInvariant.orbit_eq_primesOver R S G p P]
  simpa using Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G P)

attribute [local instance] Ideal.Quotient.field in
lemma card_inertia_eq_ramificationIdxIn'
    [IsDedekindDomain R] [IsDedekindDomain S] [Module.Finite R S]
    [Module.IsTorsionFree R S]
    (p : Ideal R) (hp : p ≠ ⊥)
    (P : Ideal S) [P.LiesOver p] [P.IsMaximal] [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    Nat.card (P.inertia G) = Ideal.ramificationIdxIn p S := by
  have := (show p.IsPrime from P.over_def p ▸ inferInstance).isMaximal hp
  have H := ncard_primesOver_mul_card_inertia_mul_finrank' (G := G) p P
  refine mul_right_injective₀ (IsDedekindDomain.primesOver_ncard_ne_zero p S) ?_
  refine mul_left_injective₀ (b := Module.finrank (R ⧸ p) (S ⧸ P)) ?_ ?_
  · intro e; simp [e, eq_comm, Nat.card_eq_zero, ‹Finite G›.not_infinite] at H
  dsimp only
  rw [H, mul_assoc, ← inertiaDeg_eq_of_isMaximal p P, ← inertiaDegIn_eq_inertiaDeg p P G,
    ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p S G]

attribute [local instance] Ideal.Quotient.field in
lemma card_stabilizer_eq' [IsDedekindDomain R] [IsDedekindDomain S] [Module.Finite R S]
    [Module.IsTorsionFree R S] (p : Ideal R) (hp : p ≠ ⊥) (P : Ideal S) [P.LiesOver p] [P.IsMaximal]
    [Algebra.IsSeparable (R ⧸ p) (S ⧸ P)] :
    Nat.card (MulAction.stabilizer G P) = p.ramificationIdxIn S * p.inertiaDegIn S := by
  have := (show p.IsPrime from P.over_def p ▸ inferInstance).isMaximal hp
  rw [card_stabilizer_eq_card_inertia_mul_finrank' p P, card_inertia_eq_ramificationIdxIn' p hp,
    inertiaDegIn_eq_inertiaDeg p P G, inertiaDeg_eq_of_isMaximal p P]

end inertia430

end Ideal

/-! ### END pasted: Definitions_Def_Compat_Mathlib430.lean -/

/-! ### BEGIN pasted: Definitions_Def_WeierstrassCurve_EDSEngine.lean -/

namespace WeierstrassCurve.Affine

scoped notation3:max W' "⟮" S "⟯" =>
  WeierstrassCurve.Affine.Point (WeierstrassCurve.Affine.baseChange W' S)

end WeierstrassCurve.Affine

namespace WeierstrassCurve

instance instIsEllipticBaseChange {R : Type*} {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (W : WeierstrassCurve R) [W.IsElliptic] : (W.baseChange A).IsElliptic :=
  inferInstanceAs <| (W.map (algebraMap R A)).IsElliptic

end WeierstrassCurve


section PortEllSequenceCore

universe u v w

variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (W : ℤ → R)
variable {F} [FunLike F R S] [RingHomClass F R S] (f : F)

open scoped nonZeroDivisors

namespace EllSequence

def addMulSub (m n : ℤ) : R := W ((m + n).tdiv 2) * W ((m - n).tdiv 2)

def rel₄ (a b c d : ℤ) : R :=
  addMulSub W a b * addMulSub W c d
    - addMulSub W a c * addMulSub W b d + addMulSub W a d * addMulSub W b c

def net (p q r s : ℤ) : R :=
  W (p + q + s) * W (p - q) * W (r + s) * W r
    - W (p + r + s) * W (p - r) * W (q + s) * W q
    + W (q + r + s) * W (q - r) * W (p + s) * W p

variable {W} in
lemma net_eq_rel₄ {p q r s : ℤ} :
    net W p q r s = rel₄ W (2 * p + s) (2 * q + s) (2 * r + s) s := by
  simp_rw [net, rel₄, addMulSub, add_add_add_comm _ s, add_sub_add_comm, sub_self, add_zero,
    add_assoc, ← two_mul, add_sub_cancel_right, ← left_distrib, ← mul_sub_left_distrib,
    Int.mul_tdiv_cancel_left _ two_ne_zero]
  ring

def Rel₃ (m n r : ℤ) : Prop :=
  W (m + n) * W (m - n) * W r ^ 2 =
    W (m + r) * W (m - r) * W n ^ 2 - W (n + r) * W (n - r) * W m ^ 2

lemma _root_.isEllSequence_iff_rel₃ : IsEllSequence' W ↔ ∀ m n r : ℤ, Rel₃ W m n r :=
  Iff.rfl

def invarNum (s n : ℤ) : R :=
  (W (n + 2 * s) * W (n - s) ^ 2 + W (n + s) ^ 2 * W (n - 2 * s)) * W s ^ 2
    + W n ^ 3 * W (2 * s) ^ 2

def invarDenom (s n : ℤ) : R := W (n + s) * W n * W (n - s)

theorem invar_of_net (net_eq_zero : ∀ p q r s, net W p q r s = 0) (s m n : ℤ) :
    invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m := by
  simp_rw [invarNum, invarDenom]
  linear_combination (norm := (simp_rw [net]; ring_nf))
    net_eq_zero m n s 0 * W m * W n * W (2 * s) ^ 2
      - (net_eq_zero m n s s * W (m - s) * W (n - s)
        + net_eq_zero (m - s) (n - s) s s * W (m + s) * W (n + s)
        - net_eq_zero (n + s) n (n - s) (m - n) * W (m - n) * W (2 * s)) * W s ^ 2

lemma net_add_sub_iff (m n : ℤ) :
    net W (m + n) m (m - n) n = 0 ↔
      W (2 * (m + n)) * W (m - n) * W m * W n =
        (W (2 * m + n) * W (2 * n) * W m - W (m + 2 * n) * W (2 * m) * W n) * W (m + n) := by
  rw [net]; conv_rhs => rw [← sub_eq_zero]
  ring_nf

lemma addMulSub_two_zero : addMulSub W 2 0 = W 1 ^ 2 := (sq _).symm
lemma addMulSub_three_one : addMulSub W 3 1 = W 2 * W 1 := rfl

lemma addMulSub_even (m n : ℤ) : addMulSub W (2 * m) (2 * n) = W (m + n) * W (m - n) := by
  simp_rw [addMulSub, ← left_distrib, ← mul_sub_left_distrib, Int.mul_tdiv_cancel_left _ two_ne_zero]

lemma addMulSub_odd (m n : ℤ) :
    addMulSub W (2 * m + 1) (2 * n + 1) = W (m + n + 1) * W (m - n) := by
  have h k := Int.mul_tdiv_cancel_left k two_ne_zero
  rw [addMulSub, ← h (m + n + 1), ← h (m - n)]; congr <;> ring

lemma addMulSub_same (zero : W 0 = 0) (m : ℤ) : addMulSub W m m = 0 := by
  rw [addMulSub, sub_self, Int.zero_tdiv, zero, mul_zero]

lemma addMulSub_neg₀ (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W (-m) n = addMulSub W m n := by
  simp_rw [addMulSub, ← neg_add', neg_add_eq_sub, ← neg_sub m, Int.neg_tdiv, neg]; ring

lemma addMulSub_neg₁ (m n : ℤ) : addMulSub W m (-n) = addMulSub W m n := by
  rw [addMulSub, addMulSub, mul_comm]; abel_nf

lemma addMulSub_abs₀ (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W |m| n = addMulSub W m n := by
  obtain h | h := abs_choice m <;> simp only [h, addMulSub_neg₀ W neg]

lemma addMulSub_abs₁ (m n : ℤ) : addMulSub W m |n| = addMulSub W m n := by
  obtain h | h := abs_choice n <;> simp only [h, addMulSub_neg₁]

lemma addMulSub_swap (neg : ∀ k, W (-k) = -W k) (m n : ℤ) :
    addMulSub W m n = - addMulSub W n m := by
  rw [addMulSub, addMulSub, ← neg_sub, Int.neg_tdiv, neg]; ring_nf

section transf

variable (a b c d : ℤ)

def StrictAnti₄ : Prop := 0 ≤ d ∧ d < c ∧ c < b ∧ b < a

def HaveSameParity₄ : Prop :=
  a.negOnePow = b.negOnePow ∧ b.negOnePow = c.negOnePow ∧ c.negOnePow = d.negOnePow

def avg₄ : ℤ := (a + b + c + d) / 2

namespace HaveSameParity₄
open Int Equiv

variable {W a b c d} (same : HaveSameParity₄ a b c d)

include same in
lemma rel₄_eq_net : rel₄ W a b c d = net W ((a - d) / 2) ((b - d) / 2) ((c - d) / 2) d := by
  have h := @Int.two_mul_ediv_two_of_even
  rw [net_eq_rel₄, h, h, h]; · simp_rw [sub_add_cancel]
  all_goals simp only [← negOnePow_eq_iff, same.1, same.2.1, same.2.2]

include same in
lemma even_sum : Even (a + b + c + d) := by
  simp_rw [← negOnePow_eq_one_iff, negOnePow_add,
    same.1, same.2.1, same.2.2, units_mul_self, one_mul, units_mul_self]

include same in
lemma avg₄_add_avg₄ : avg₄ a b c d + avg₄ a b c d = a + b + c + d := by
  rw [← two_mul]; exact Int.mul_ediv_cancel' same.even_sum.two_dvd

include same in
lemma same₀₃ : a.negOnePow = d.negOnePow := by rw [same.1, same.2.1, same.2.2]

include same in
protected lemma abs : HaveSameParity₄ |a| |b| |c| |d| := by
  simpa only [HaveSameParity₄, negOnePow_abs] using same

lemma perm (σ : Perm (Fin 4)) :
    ∀ t : Fin 4 → ℤ, HaveSameParity₄ (t 0) (t 1) (t 2) (t 3) →
      HaveSameParity₄ (t (σ 0)) (t (σ 1)) (t (σ 2)) (t (σ 3)) := by
  have := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  refine Submonoid.closure_induction ?_ (fun _ ↦ id) (fun σ τ _ _ hσ hτ t same ↦ ?_) this
  on_goal 2 => simp_rw [Perm.mul_apply]; exact hτ (t ∘ σ) (hσ _ same)
  rintro _ ⟨i, rfl⟩ t ⟨h₀₁, h₁₂, h₂₃⟩; fin_cases i
  exacts [⟨h₀₁.symm, h₀₁ ▸ h₁₂, h₂₃⟩, ⟨h₀₁ ▸ h₁₂, h₁₂.symm, h₁₂ ▸ h₂₃⟩, ⟨h₀₁, h₁₂ ▸ h₂₃, h₂₃.symm⟩]
include same in
lemma six_le_of_strictAnti₄ (anti : StrictAnti₄ a b c d) : 6 ≤ a := by
  simp_rw [HaveSameParity₄, negOnePow_eq_iff] at same
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  rw [← add_two_le_iff_lt_of_even_sub] at hdc hcb hba
  · linarith
  exacts [same.1, same.2.1, same.2.2]

variable (W) in

def addMulSub₄ (a b c d : ℤ) : R := W ((a + b).tdiv 2) * W ((c - d).tdiv 2)

lemma addMulSub₄_mul_addMulSub₄ :
    addMulSub₄ W a b c d * addMulSub₄ W c d a b = addMulSub W a b * addMulSub W c d := by
  simp_rw [addMulSub₄, addMulSub]; ring

include same in
lemma addMulSub_transf :
    addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - c) = addMulSub₄ W a b c d ∧
      addMulSub W (avg₄ a b c d - d) (avg₄ a b c d - b) = addMulSub₄ W a c b d ∧
      addMulSub W (avg₄ a b c d - d) |avg₄ a b c d - a| = addMulSub₄ W b c a d ∧
      addMulSub W (avg₄ a b c d - c) (avg₄ a b c d - b) = addMulSub₄ W a d b c ∧
      addMulSub W (avg₄ a b c d - c) |avg₄ a b c d - a| = addMulSub₄ W b d a c ∧
      addMulSub W (avg₄ a b c d - b) |avg₄ a b c d - a| = addMulSub₄ W c d a b := by
  simp_rw [addMulSub_abs₁, addMulSub, addMulSub₄, sub_add_sub_comm, same.avg₄_add_avg₄]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring_nf

include same in
theorem rel₄_transf :
    rel₄ W (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| =
      rel₄ W a b c d := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := same.addMulSub_transf (W := W)
  simp_rw [rel₄, h₁, h₂, h₃, h₄, h₅, h₆, addMulSub₄_mul_addMulSub₄, mul_comm]

include same in
theorem transf : HaveSameParity₄
    (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  simp_rw [HaveSameParity₄, negOnePow_abs, negOnePow_sub, same.1, same.2.1, same.2.2, true_and]

include same in
theorem strictAnti₄_transf (anti : StrictAnti₄ a b c d) :
    StrictAnti₄ (avg₄ a b c d - d) (avg₄ a b c d - c) (avg₄ a b c d - b) |avg₄ a b c d - a| := by
  obtain ⟨hd, hdc, hcb, hba⟩ := anti
  refine ⟨abs_nonneg _, abs_lt.mpr ⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [← sub_pos]
  · rw [sub_neg_eq_add, sub_add_sub_comm, same.avg₄_add_avg₄]; linarith only [hd, hdc]
  all_goals linarith only [hdc, hcb, hba]

end HaveSameParity₄

end transf

def rel₆ (k l a b c d : ℤ) : R := addMulSub W k l * rel₄ W a b c d

lemma rel₃_iff₄ (m n r : ℤ) :
    Rel₃ W m n r ↔ rel₄ W (2 * m) (2 * n) (2 * r) 0 = 0 := by
  rw [rel₄, ← mul_zero 2, Rel₃]
  simp_rw [addMulSub_even, add_zero, sub_zero]
  convert sub_eq_zero.symm using 2; ring

lemma rel₆_eq₃ (c d m n r : ℤ) :
    rel₆ W c d m n r c = rel₆ W m c n r c d - rel₆ W n c m r c d + rel₆ W r c m n c d := by
  simp_rw [rel₆, rel₄]; ring

lemma rel₆_eq₃' (c d m n r : ℤ) :
    rel₆ W c d m n r d = rel₆ W m d n r c d - rel₆ W n d m r c d + rel₆ W r d m n c d := by
  simp_rw [rel₆, rel₄]; ring

theorem rel₆_eq₁₀ (c d m n r s : ℤ) :
    rel₆ W c d m n r s =
      rel₆ W n d m r s c - rel₆ W r d m n s c + rel₆ W s d m n r c
      + rel₆ W n c m r s d - rel₆ W r c m n s d + rel₆ W s c m n r d
      + rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d
      - 2 * rel₆ W m d n r s c := by
  simp_rw [rel₆, rel₄]; ring

theorem addMulSub_sq_mul_rel₄_eq₉ (c d m n r s : ℤ) :
    (addMulSub W c d) ^ 2 * rel₄ W m n r s =
      addMulSub W m c * (rel₆ W n d r s c d - rel₆ W r d n s c d + rel₆ W s d n r c d)

      - addMulSub W m d * (rel₆ W n c r s c d - rel₆ W r c n s c d + rel₆ W s c n r c d)
      + addMulSub W c d * (rel₆ W n r m s c d - rel₆ W n s m r c d + rel₆ W r s m n c d) := by

  simp_rw [rel₆, rel₄]; ring

def OddRec (m : ℤ) : Prop :=
  W (2 * m + 1) * W 1 ^ 3 = W (m + 2) * W m ^ 3 - W (m - 1) * W (m + 1) ^ 3

def EvenRec (m : ℤ) : Prop :=
  W (2 * m) * W 2 * W 1 ^ 2 = W m * (W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2)

lemma rel₃_iff_oddRec (m : ℤ) : Rel₃ W (m + 1) m 1 ↔ OddRec W m := by
  rw [Rel₃, OddRec]; ring_nf

lemma rel₃_iff_evenRec (m : ℤ) : Rel₃ W (m + 1) (m - 1) 1 ↔ EvenRec W m := by
  rw [Rel₃, EvenRec]; ring_nf

lemma rel₄_iff_evenRec (m : ℤ) : rel₄ W (2 * m + 1) (2 * m - 1) 3 1 = 0 ↔ EvenRec W m := by
  rw [iff_comm, EvenRec, ← sub_eq_zero, show 2 * m - 1 = 2 * (m - 1) + 1 by ring]
  change _ ↔ rel₄ W (2 * m + 1) (2 * (m - 1) + 1) (2 * 1 + 1) (2 * 0 + 1) = 0
  simp_rw [rel₄, addMulSub_odd]; ring_nf

def dMin (a : ℤ) : ℤ := if Even a then 0 else 1

def cMin (a : ℤ) : ℤ := dMin a + 2

lemma dMin_nonneg (a : ℤ) : 0 ≤ dMin a := by rw [dMin]; split_ifs <;> decide

lemma dMin_lt_cMin (a : ℤ) : dMin a < cMin a := lt_add_of_pos_right _ zero_lt_two

lemma negOnePow_cMin_eq_dMin (a : ℤ) : (cMin a).negOnePow = (dMin a).negOnePow := by
  rw [cMin, Int.negOnePow_add]; exact mul_one _

lemma negOnePow_dMin (a : ℤ) : (dMin a).negOnePow = a.negOnePow := by
  rw [dMin]; split_ifs with h
  · simp [Int.negOnePow_even a h]
  · simp [Int.negOnePow_odd a (Int.not_even_iff_odd.mp h)]
lemma negOnePow_cMin (a : ℤ) : (cMin a).negOnePow = a.negOnePow := by
  rw [negOnePow_cMin_eq_dMin, negOnePow_dMin]

variable {W}
lemma addMulSub_mem_nonZeroDivisors (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰) (a : ℤ) :
    addMulSub W (cMin a) (dMin a) ∈ R⁰ := by
  rw [cMin, dMin]; split_ifs; exacts [mul_mem one one, mul_mem two one]

lemma dMin_le {a b : ℤ} (same : a.negOnePow = b.negOnePow) (h : 0 ≤ b) : dMin a ≤ b := by
  rw [dMin]; split_ifs with odd
  exacts [h, h.lt_of_ne (by rintro rfl; exact odd (a.negOnePow_eq_one_iff.mp same))]

open Int

section Rel₄OfValid

variable (W) in

def Rel₄OfValid (a b c d : ℤ) : Prop :=
  HaveSameParity₄ a b c d → StrictAnti₄ a b c d → rel₄ W a b c d = 0

variable {a c₀ d₀ : ℤ} (par : c₀.negOnePow = d₀.negOnePow) (le : 0 ≤ d₀) (lt : d₀ < c₀)
  (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b c₀ d₀) (mem : addMulSub W c₀ d₀ ∈ R⁰)

include par le lt rel mem in

lemma rel₄_fix₁_of_fix₂ (b c : ℤ) :
    Rel₄OfValid W a b c c₀ ∧ (c₀ < c → Rel₄OfValid W a b c d₀) := by
  refine ⟨fun same anti ↦ (mem_nonZeroDivisors_iff.mp mem).2 _ ?_,
    fun _hc same anti ↦ (mem_nonZeroDivisors_iff.mp mem).2 _ ?_⟩ <;> rw [mul_comm, ← rel₆]
  on_goal 1 => rw [rel₆_eq₃]; have _hc := trivial
  on_goal 2 => rw [rel₆_eq₃']
  all_goals simp_rw [rel₆]; rw [rel le_rfl, rel le_rfl, rel anti.2.2.2.le]
  iterate 2
    simp_rw [mul_zero, add_zero, sub_zero]
    iterate 3
      simp only [HaveSameParity₄, par, same.1, same.2.1, same.2.2, true_and]
      refine ⟨le, lt, ?_, ?_⟩ <;> linarith only [_hc, anti.2.1, anti.2.2.1, anti.2.2.2]
include par le lt rel mem in

lemma rel₄_of_fix₂ (b c d : ℤ) (hc : c₀ < d) (par' : d.negOnePow = d₀.negOnePow) :
    Rel₄OfValid W a b c d := fun same ⟨_, hdc, hcb, hba⟩ ↦
      (mem_nonZeroDivisors_iff.mp mem).2 _ <| by
  rw [mul_comm, ← rel₆, rel₆_eq₁₀]; simp_rw [rel₆]
  have fix₁ b c := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).1
  have fix₂ {b c} := (rel₄_fix₁_of_fix₂ par le lt rel mem b c).2
  rw [fix₁, fix₁, fix₁, fix₂ hc, fix₂ hc, fix₂ (hc.trans hdc), rel le_rfl, rel le_rfl,
    rel le_rfl, (rel₄_fix₁_of_fix₂ par le lt (fun h ↦ rel <| h.trans hba.le) mem _ _).1]
  · simp_rw [mul_zero, add_zero, sub_zero]
  iterate 10
    simp only [HaveSameParity₄, par, par', same.1, same.2.1, same.2.2, true_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hc, le, lt, hdc, hcb, hba]

theorem rel₄_of_min₂ (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (rel : ∀ {a' b}, a' ≤ a → Rel₄OfValid W a' b (cMin a) (dMin a)) (b c d : ℤ) :
    Rel₄OfValid W a b c d := fun same anti ↦ by
  obtain hc|hc := lt_or_ge (cMin a) d
  · refine rel₄_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
      (addMulSub_mem_nonZeroDivisors one two a) _ _ _ hc ?_ same anti
    rw [negOnePow_dMin, same.1, same.2.1, same.2.2]
  have fix := rel₄_fix₁_of_fix₂ (negOnePow_cMin_eq_dMin a) (dMin_nonneg a) (dMin_lt_cMin a) rel
    (addMulSub_mem_nonZeroDivisors one two a) b c
  obtain rfl|hc := (show d ≤ cMin a from hc).eq_or_lt
  · exact fix.1 same anti
  obtain rfl : dMin a = d := (dMin_le same.same₀₃ anti.1).antisymm <| by
    rwa [← add_two_le_iff_lt_of_even_sub, cMin, add_le_add_iff_right] at hc
    rw [← negOnePow_eq_iff, negOnePow_cMin, same.same₀₃]
  obtain rfl|hc : cMin a = c ∨ _ := ((add_two_le_iff_lt_of_even_sub <| by
    rw [← negOnePow_eq_iff, negOnePow_dMin, same.1, same.2.1]).mpr anti.2.1).eq_or_lt
  exacts [rel le_rfl same anti, fix.2 hc same anti]
theorem rel₄_of_anti_oddRec_evenRec (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m) :
    ∀ ⦃a b c d : ℤ⦄, Rel₄OfValid W a b c d :=
  Int.strongRec (m := 6)
    (fun a ha b c d same anti ↦
      absurd (ha.trans_le (same.six_le_of_strictAnti₄ anti)) (lt_irrefl a))
    fun a h6 ih ↦ rel₄_of_min₂ one two fun {a' b} haa same anti ↦ by
  obtain ha'|ha' := haa.lt_or_eq
  · exact ih _ ha' same anti
  obtain hba|rfl := lt_or_eq_of_le <| show b + 2 ≤ a' from
    (add_two_le_iff_lt_of_even_sub <| (negOnePow_eq_iff _ _).1 same.1).mpr anti.2.2.2
  · rw [← same.rel₄_transf]
    refine ih _ ?_ same.transf (same.strictAnti₄_transf anti)
    rw [avg₄, sub_lt_iff_lt_add, Int.ediv_lt_iff_lt_mul zero_lt_two, ← ha', cMin]
    linarith only [hba]
  obtain ⟨m, rfl|rfl⟩ := b.even_or_odd'
  · have ea : Even a := by rw [← ha']; exact (even_two_mul _).add even_two
    simp_rw [cMin, dMin, if_pos ea]
    have hm : m ≥ 2 := by linarith only [h6, ha']
    convert (rel₃_iff₄ W (m + 1) m 1).mp ((rel₃_iff_oddRec W m).mpr <| oddRec _ hm) using 2
    all_goals ring
  · have nea : ¬ Even a := by
      rw [← ha', Int.not_even_iff_odd]; convert odd_two_mul_add_one (m + 1) using 1; ring
    simp_rw [cMin, dMin, if_neg nea]
    have hm : m + 1 ≥ 3 := by linarith only [h6, ha']
    convert (rel₄_iff_evenRec W (m + 1)).mpr (evenRec _ hm) using 2
    all_goals ring
end Rel₄OfValid

section Perm

variable (neg : ∀ k, W (-k) = -W k)

include neg in
lemma rel₄_abs {m n r s : ℤ} : rel₄ W |m| |n| |r| |s| = rel₄ W m n r s := by
  simp_rw [rel₄, addMulSub_abs₀ W neg, addMulSub_abs₁]

include neg in
lemma rel₄_swap₀₁ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W n m r s := by
  simp_rw [rel₄, addMulSub_swap W neg n m]; ring

include neg in
lemma rel₄_swap₁₂ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m r n s := by
  simp_rw [rel₄, addMulSub_swap W neg r n]; ring

include neg in
lemma rel₄_swap₂₃ {m n r s : ℤ} : rel₄ W m n r s = - rel₄ W m n s r := by
  simp_rw [rel₄, addMulSub_swap W neg s r]; ring

open Equiv

variable (W) in

def relFin4 (t : Fin 4 → ℤ) : R := rel₄ W (t 0) (t 1) (t 2) (t 3)

include neg in

theorem relFin4_perm (σ : Perm (Fin 4)) : ∀ t, relFin4 W (t ∘ σ) = Perm.sign σ • relFin4 W t := by
  have := (Perm.mclosure_swap_castSucc_succ 3).symm ▸ Submonoid.mem_top σ
  refine Submonoid.closure_induction ?_ (by simp) (fun σ τ _ _ hσ hτ t ↦ ?_) this
  · rintro _ ⟨i, rfl⟩ t; fin_cases i <;>
      rw [Perm.sign_swap (Fin.castSucc_lt_succ).ne, Units.neg_smul, one_smul]
    exacts [rel₄_swap₀₁ neg, rel₄_swap₁₂ neg, rel₄_swap₂₃ neg]
  rw [Perm.coe_mul, ← Function.comp_assoc, hτ, hσ, map_mul, mul_comm, mul_smul]
include neg in
lemma relFin4_perm' (σ : Perm (Fin 4)) (t) : Perm.sign σ • relFin4 W (t ∘ σ) = relFin4 W t := by
  rw [relFin4_perm neg, ← mul_smul, Int.units_mul_self, one_smul]
variable (zero : W 0 = 0)

include zero in
lemma rel₄_same₀₁ (m r s : ℤ) : rel₄ W m m r s = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

include zero in
lemma rel₄_same₁₂ (m n s : ℤ) : rel₄ W m n n s = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

include zero in
lemma rel₄_same₂₃ (m n r : ℤ) : rel₄ W m n r r = 0 := by
  simp_rw [rel₄, addMulSub_same W zero]; ring

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (oddRec : ∀ m ≥ 2, OddRec W m) (evenRec : ∀ m ≥ 3, EvenRec W m)

include neg zero one two oddRec evenRec in

theorem rel₄_of_oddRec_evenRec {a b c d : ℤ} (same : HaveSameParity₄ a b c d) :
    rel₄ W a b c d = 0 := by
  let t := ![|a|, |b|, |c|, |d|]
  have nonneg i : 0 ≤ t i := by fin_cases i <;> exact abs_nonneg _
  let σ := Fin.revPerm.trans (Tuple.sort t)
  have anti : Antitone (t ∘ σ) := by
    simp_rw [σ, coe_trans, ← Function.comp_assoc]
    exact (Tuple.monotone_sort t).comp_antitone fun _ _ ↦ Fin.rev_le_rev.mpr
  clear_value σ
  rw [← rel₄_abs neg]; change relFin4 W t = 0
  rw [← relFin4_perm' neg σ, relFin4]; simp_rw [Function.comp]
  by_cases h₃₂ : t (σ 3) = t (σ 2); · rw [h₃₂, rel₄_same₂₃ zero, smul_zero]
  by_cases h₂₁ : t (σ 2) = t (σ 1); · rw [h₂₁, rel₄_same₁₂ zero, smul_zero]
  by_cases h₁₀ : t (σ 1) = t (σ 0); · rw [h₁₀, rel₄_same₀₁ zero, smul_zero]
  rw [rel₄_of_anti_oddRec_evenRec one two oddRec evenRec (same.abs.perm _ _), smul_zero]
  exact ⟨nonneg _, (anti <| by decide).lt_of_ne h₃₂,
    (anti <| by decide).lt_of_ne h₂₁, (anti <| by decide).lt_of_ne h₁₀⟩
include neg zero one two oddRec evenRec in

theorem _root_.IsEllSequence'.of_oddRec_evenRec : IsEllSequence' W := by
  rw [isEllSequence_iff_rel₃]
  intro m n r
  rw [rel₃_iff₄, rel₄_of_oddRec_evenRec neg zero one two oddRec evenRec]
  refine ⟨?_, ?_, ?_⟩ <;> simp only [negOnePow_two_mul, negOnePow_zero]
end Perm

end EllSequence

open EllSequence

variable {W}

lemma IsEllSequence'.map (h : IsEllSequence' W) : IsEllSequence' (f ∘ W) :=
  fun m n r => by simpa using congr_arg f (h m n r)

lemma IsDivSequence'.map (h : IsDivSequence' W) : IsDivSequence' (f ∘ W) :=
  (map_dvd f <| h · · ·)

lemma IsEllDivSequence'.map (h : IsEllDivSequence' W) : IsEllDivSequence' (f ∘ W) :=
  ⟨h.1.map f, h.2.map f⟩

namespace IsEllSequence'

open EllSequence

variable (ell : IsEllSequence' W)

include ell in
lemma oddRec (m : ℤ) : OddRec W m := (rel₃_iff_oddRec W m).mp (ell _ _ _)
include ell in
lemma evenRec (m : ℤ) : EvenRec W m := (rel₃_iff_evenRec W m).mp (ell _ _ _)

include ell in
lemma zero' [IsReduced R] : W 0 = 0 := by
  have := ell 0 0 0
  simp_rw [add_zero, sub_self, mul_assoc, ← pow_succ'] at this
  exact IsReduced.eq_zero _ ⟨_, this⟩
include ell in

lemma zero (m : ℤ) (mem : W (2 * m) ∈ R⁰) : W 0 = 0 := by
  have := ell m m (2 * m)
  rw [add_comm, sub_self, sub_self, ← two_mul, mul_comm (W _)] at this
  exact (mem_nonZeroDivisors_iff.mp mem).2 _
    ((mem_nonZeroDivisors_iff.mp (pow_mem mem 2)).2 _ this)
include ell in
lemma sub_add_neg_sub_mul_eq_zero (m n r : ℤ) :
    (W (m - n) + W (-(m - n))) * W (m + n) * W r ^ 2 = 0 := by
  have := congr($(ell m n r) + $(ell n m r))
  rw [add_comm n, ← right_distrib, ← left_distrib, mul_comm (W _)] at this
  convert this using 4 <;> ring_nf

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)

include ell one two in

lemma neg (m : ℤ) : W (-m) = - W m := by
  rw [eq_neg_iff_add_eq_zero]
  obtain ⟨m, rfl|rfl⟩ := m.even_or_odd'
  on_goal 1 => apply (mem_nonZeroDivisors_iff.mp two).2
  on_goal 2 => apply (mem_nonZeroDivisors_iff.mp one).2
  all_goals apply (mem_nonZeroDivisors_iff.mp (pow_mem one 2)).2
  · convert sub_add_neg_sub_mul_eq_zero ell (1 - m) (m + 1) 1 using 2; ring_nf
  · convert sub_add_neg_sub_mul_eq_zero ell (-m) (m + 1) 1 using 2; ring_nf
include ell one two in
protected lemma rel₄ {a b c d : ℤ} (same : HaveSameParity₄ a b c d) : rel₄ W a b c d = 0 :=
  rel₄_of_oddRec_evenRec (ell.neg one two) (ell.zero 1 two) one two
    (fun _ _ ↦ ell.oddRec _) (fun _ _ ↦ ell.evenRec _) same
include ell one two in
protected lemma net (p q r s : ℤ) : net W p q r s = 0 := by
  rw [net_eq_rel₄]
  refine ell.rel₄ one two ?_
  simp_rw [HaveSameParity₄, Int.negOnePow_add, Int.negOnePow_two_mul, one_mul, true_and]
include ell in
include one two in
lemma invar (s m n : ℤ) : invarNum W s m * invarDenom W s n = invarNum W s n * invarDenom W s m :=
  invar_of_net _ (ell.net one two) _ _ _
end IsEllSequence'

variable (b c d : R)

lemma invarNum_normEDS (n : ℤ) : letI W := normEDS b c d
    invarNum W 1 n = W (n + 2) * W (n - 1) ^ 2 + W (n + 1) ^ 2 * W (n - 2) + W n ^ 3 * b ^ 2 := by
  simp [invarNum]
lemma invarNum_normEDS_two : invarNum (normEDS b c d) 1 2 = (d + b ^ 4) * b := by
  simp [invarNum, right_distrib, ← pow_succ, ← pow_add]
lemma invarDenom_normEDS_two : invarDenom (normEDS b c d) 1 2 = c * b := by simp [invarDenom]

section Complement

variable (b c d : R) (m : ℤ)

def compl₂EDSAux : R :=
  preNormEDS (b ^ 4) c d (m - 2) * preNormEDS (b ^ 4) c d (m + 1) ^ 2 * if Even m then 1 else b

@[simp] lemma compl₂EDSAux_zero : compl₂EDSAux b c d 0 = -1 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_one : compl₂EDSAux b c d 1 = -b := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_neg_one : compl₂EDSAux b c d (-1) = 0 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_two : compl₂EDSAux b c d 2 = 0 := by simp [compl₂EDSAux]
@[simp] lemma compl₂EDSAux_neg_two : compl₂EDSAux b c d (-2) = -d := by simp [compl₂EDSAux]

lemma compl₂EDSAux_mul_b :
    compl₂EDSAux b c d m * b = normEDS b c d (m - 2) * normEDS b c d (m + 1) ^ 2 := by
  simp_rw [compl₂EDSAux, normEDS, Int.even_add, Int.even_sub, Int.not_even_one, even_two,
    iff_false, iff_true]; split_ifs <;> ring

def compl₂EDS : R :=
  letI p := preNormEDS (b ^ 4) c d
  (p (m - 1) ^ 2 * p (m + 2) - p (m - 2) * p (m + 1) ^ 2) * if Even m then 1 else b

lemma compl₂EDSAux_neg : compl₂EDSAux b c d (-m) = -compl₂EDS b c d m - compl₂EDSAux b c d m := by
  simp_rw [compl₂EDSAux, compl₂EDS, neg_sub_left, neg_add_eq_sub, ← neg_sub m,
    preNormEDS_neg, even_neg]; ring_nf

@[simp] lemma compl₂EDS_zero : compl₂EDS b c d 0 = 2 := by simp [compl₂EDS, one_add_one_eq_two]
@[simp] lemma compl₂EDS_one : compl₂EDS b c d 1 = b := by simp [compl₂EDS]
@[simp] lemma compl₂EDS_two : compl₂EDS b c d 2 = d := by simp [compl₂EDS]

@[simp] lemma compl₂EDS_neg : compl₂EDS b c d (-m) = compl₂EDS b c d m := by
  simp_rw [compl₂EDS, neg_sub_left, neg_add_eq_sub, ← neg_sub m, preNormEDS_neg, even_neg]; ring_nf

lemma normEDS_mul_compl₂EDS :
    normEDS b c d m * compl₂EDS b c d m = normEDS b c d (2 * m) := by
  rw [show compl₂EDS b c d m = complEDS₂ b c d m from rfl]
  exact normEDS_mul_complEDS₂ b c d m

lemma normEDS_dvd_two_mul : normEDS b c d m ∣ normEDS b c d (2 * m) :=
  ⟨_, (normEDS_mul_compl₂EDS b c d m).symm⟩

lemma compl₂EDS_mul_b : letI W := normEDS b c d
    compl₂EDS b c d m * b = W (m - 1) ^ 2 * W (m + 2) - W (m - 2) * W (m + 1) ^ 2 := by
  rw [show compl₂EDS b c d m = complEDS₂ b c d m from rfl]
  exact complEDS₂_mul_b b c d m

lemma normEDS_six_eq_mul : normEDS b c d 6 = (normEDS b c d 5 - d ^ 2) * b * c := by
  rw [show (6 : ℤ) = 2 * 3 by rfl, ← normEDS_mul_compl₂EDS, compl₂EDS, if_neg (by decide)]
  simp_rw [Int.reduceAdd, Int.reduceSub, normEDS_three, normEDS]
  rw [preNormEDS_one, preNormEDS_two, preNormEDS_four, if_neg (by decide)]
  ring

namespace EllSequence

variable (W₁ compl₂ : ℤ → R) (m : ℤ)

def compl' : ℕ → R
  | 0 => 0
  | 1 => 1
  | (n + 2) => letI k := n / 2 + 1
    have : k < n + 2 := by omega
    if hn : Even n
      then compl₂ ((k : ℤ) * m) * compl' k
      else
        have : k + 1 < n + 2 := by
          obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hn; omega
        W₁ (((k : ℤ) + 1) * m + 1) * W₁ (((k : ℤ) + 1) * m - 1) * compl' k ^ 2
      - W₁ ((k : ℤ) * m + 1) * W₁ ((k : ℤ) * m - 1) * compl' (k + 1) ^ 2

def compl (n : ℤ) : R := (n.sign : ℤ) * compl' W₁ compl₂ m n.natAbs

lemma compl_ofNat (n : ℕ) : compl W₁ compl₂ m n = compl' W₁ compl₂ m n := by
  by_cases hn : n = 0
  · simp [hn, compl, compl']
  · simp [compl, Int.sign_natCast_of_ne_zero hn]

lemma compl_neg (n : ℤ) : compl W₁ compl₂ m (-n) = -compl W₁ compl₂ m n := by
  simp [compl]

def complEDS := compl (normEDS b c d) (compl₂EDS b c d) m

end EllSequence

end Complement

section Map

variable {b c d}

lemma map_compl₂EDS (n : ℤ) : f (compl₂EDS b c d n) = compl₂EDS (f b) (f c) (f d) n :=
  map_complEDS₂ f b c d n

lemma EllSequence.map_compl' (W₁ compl₂ : ℤ → R) (m : ℤ) (n : ℕ) :
    f (compl' W₁ compl₂ m n) = compl' (f ∘ W₁) (f ∘ compl₂) m n := by
  refine n.strong_induction_on fun n ih ↦ ?_
  obtain _|_|n := n
  iterate 2 simp [compl']
  rw [compl']; conv_rhs => rw [compl']
  split_ifs with hn
  · rw [map_mul, ih _ (by omega)]; rfl
  simp_rw [map_sub, map_mul, map_pow]
  rw [ih _ (by omega), ih]; · rfl
  have := (Nat.not_even_iff_odd.mp hn).pos
  omega

lemma EllSequence.map_compl (W₁ compl₂ : ℤ → R) (m n : ℤ) :
    f (compl W₁ compl₂ m n) = compl (f ∘ W₁) (f ∘ compl₂) m n := by
  simp [compl, map_compl']

private lemma map_normEDS_fl (n : ℤ) : f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
  map_normEDS f b c d n

lemma EllSequence.map_complEDS (m n : ℤ) :
    f (EllSequence.complEDS b c d m n) = EllSequence.complEDS (f b) (f c) (f d) m n := by
  simp_rw [EllSequence.complEDS, EllSequence.map_compl, Function.comp_def, map_normEDS_fl,
    map_compl₂EDS]

lemma map_addMulSub (m n : ℤ) : f (addMulSub W m n) = addMulSub (f ∘ W) m n := by
  simp_rw [addMulSub, map_mul, Function.comp]

lemma map_rel₄ (p q r s : ℤ) : f (rel₄ W p q r s) = rel₄ (f ∘ W) p q r s := by
  simp_rw [rel₄, map_add, map_sub, map_mul, map_addMulSub]

lemma map_net (p q r s : ℤ) : f (net W p q r s) = net (f ∘ W) p q r s := by
  simp_rw [net_eq_rel₄, map_rel₄]

lemma map_invarNum (s m : ℤ) : f (invarNum W s m) = invarNum (f ∘ W) s m := by
  simp only [invarNum, map_add, map_mul, map_pow, Function.comp]

lemma map_invarDenom (s m : ℤ) : f (invarDenom W s m) = invarDenom (f ∘ W) s m := by
  simp only [invarDenom, map_mul, Function.comp_apply]

inductive Param : Type | B : Param | C : Param | D : Param

open Param MvPolynomial

noncomputable def universalNormEDS : ℤ → MvPolynomial Param ℤ := normEDS (X B) (X C) (X D)

lemma normEDS_eq_aeval : normEDS b c d = (aeval (Param.rec b c d) <| universalNormEDS ·) := by
  simp_rw [universalNormEDS, map_normEDS_fl, aeval_X]

lemma compl₂EDS_eq_aeval :
    compl₂EDS b c d =
      (aeval (Param.rec b c d) <| compl₂EDS (X (R := ℤ) B) (X C) (X D) ·) := by
  simp_rw [map_compl₂EDS, aeval_X]

lemma complEDS_eq_aeval :
    EllSequence.complEDS b c d =
      (aeval (Param.rec b c d) <| EllSequence.complEDS (X (R := ℤ) B) (X C) (X D) · ·) := by
  simp_rw [EllSequence.map_complEDS, aeval_X]

end Map

section

variable {b c d} {U : ℤ → R} (ellW : IsEllSequence' W) (ellU : IsEllSequence' U)
open MvPolynomial

private lemma normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) : IsEllSequence' (normEDS b c d) :=
  IsEllSequence'.of_oddRec_evenRec (normEDS_neg b c d) (normEDS_zero b c d)
    (by rw [normEDS_one]; exact one_mem _) (by rwa [normEDS_two])
    (fun m _ => by simp only [OddRec, normEDS_one, one_pow, mul_one]; exact normEDS_odd b c d m)
    (fun m _ => by
      simp only [EvenRec, normEDS_one, normEDS_two, one_pow, mul_one]
      rw [normEDS_even]; ring)

protected lemma IsEllSequence'.normEDS : IsEllSequence' (normEDS b c d) := by
  rw [normEDS_eq_aeval]
  exact IsEllSequence'.map _
    (normEDS_of_mem_nonZeroDivisors <| mem_nonZeroDivisors_of_ne_zero <| X_ne_zero _)

include ellW ellU in

protected lemma IsEllSequence'.ext (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
    (h1 : W 1 = U 1) (h2 : W 2 = U 2) (h3 : W 3 = U 3) (h4 : W 4 = U 4) : W = U := by
  funext n
  induction n using Int.negInduction with
  | nat n =>
    refine normEDSRec ?_ h1 h2 h3 h4 (fun m h₁ h₂ h₃ h₄ h₅ ↦ ?_) (fun m h₁ h₂ h₃ h₄ ↦ ?_) n
    · rw [Nat.cast_zero, ellW.zero 1 two, ellU.zero 1 (h2 ▸ two)]
    · erw [← mul_cancel_right_mem_nonZeroDivisors (mul_mem two <| pow_mem one 2), ← mul_assoc,
        ← mul_assoc, Nat.cast_mul, Nat.cast_add, ellW.evenRec, h1, h2, ellU.evenRec]
      convert congr($h₃ * ($h₂ ^ 2 * $h₅ - $h₁ * $h₄ ^ 2)) <;> omega
    · rw [← mul_cancel_right_mem_nonZeroDivisors (pow_mem one 3)]
      erw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, ellW.oddRec, h1, ellU.oddRec]
      convert congr($h₄ * $h₂ ^ 3 - $h₁ * $h₃ ^ 3) <;> omega
  | neg ih n => rw [ellW.neg one two, ellU.neg (h1 ▸ one) (h2 ▸ two), ih]

lemma normEDS_two_three_two : normEDS 2 3 2 = id := by
  apply IsEllSequence'.normEDS.ext isEllSequence'_id <;>
    simp only [normEDS_one, normEDS_two, normEDS_three, normEDS_four]
  exacts [mem_nonZeroDivisors_of_ne_zero one_ne_zero,
    mem_nonZeroDivisors_of_ne_zero two_ne_zero, rfl, rfl, rfl, rfl]

lemma compl₂EDS_two_three_two (n : ℤ) : compl₂EDS (2 : ℤ) 3 2 n = 2 := by
  obtain rfl | hn := eq_or_ne n 0
  · exact compl₂EDS_zero ..
  · have := normEDS_mul_compl₂EDS (2 : ℤ) 3 2 n
    rwa [normEDS_two_three_two, id_eq, id_eq, mul_comm,
      mul_cancel_right_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hn)] at this

lemma universalNormEDS_ne_zero {n : ℤ} (hn : n ≠ 0) : universalNormEDS n ≠ 0 := by
  intro h
  refine hn ?_
  apply_fun aeval (Param.rec (2 : ℤ) 3 2) at h
  simpa [universalNormEDS, map_normEDS_fl, normEDS_two_three_two] using h

lemma universalNormEDS_mem_nonZeroDivisors {n : ℤ} (hn : n ≠ 0) :
    universalNormEDS n ∈ (MvPolynomial Param ℤ)⁰ :=
  mem_nonZeroDivisors_of_ne_zero (universalNormEDS_ne_zero hn)

section Divisibility

variable (one : W 1 ∈ R⁰) (two : W 2 ∈ R⁰)
  (dvd₁₂ : W 1 ∣ W 2) (dvd₁₃ : W 1 ∣ W 3) (dvd₂₄ : W 2 ∣ W 4)

include ellW one two dvd₁₂ dvd₁₃ dvd₂₄ in
theorem IsEllSequence'.eq_normEDS_of_dvd : ∃ b c d, W = (W 1 * normEDS b c d ·) := by
  obtain ⟨b, h₁₂⟩ := dvd₁₂
  obtain ⟨c, h₁₃⟩ := dvd₁₃
  obtain ⟨d, h₂₄⟩ := dvd₂₄
  exact ⟨b, c, d, ellW.ext (IsEllSequence'.normEDS.smul _) one two (by simp) (by simp [h₁₂])
    (by simp [h₁₃]) (by rw [h₂₄, h₁₂, normEDS_four]; ring)⟩

include one two in

theorem IsEllDivSequence'.eq_normEDS (h : IsEllDivSequence' W) :
    ∃ b c d, W = (W 1 * normEDS b c d ·) :=
  h.1.eq_normEDS_of_dvd one two (h.2 _ _ ⟨2, rfl⟩) (h.2 _ _ ⟨3, rfl⟩) (h.2 _ _ ⟨2, rfl⟩)

section Complement

variable (W₁ compl₂ : ℤ → R)
  (h₁ : ∀ m, W 1 * W₁ m = W m) (h₂ : ∀ m, W m * compl₂ m = W (2 * m)) (m n : ℤ)

include ellW one two h₁ h₂ in

lemma IsEllSequence'.mul_compl_eq_apply_mul_of_mem_nonZeroDivisors (mem : W m ∈ R⁰) :
    W m * compl W₁ compl₂ m n = W (n * m) := by
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _ | n := n
    · simp [EllSequence.compl, ellW.zero 1 two]
    obtain _ | n := n
    · simp [EllSequence.compl, compl']
    rw [EllSequence.compl, Int.sign_eq_one_of_pos (by omega),
      Int.natAbs_natCast, compl', Int.cast_one, one_mul]
    obtain ⟨k, rfl|rfl⟩ := n.even_or_odd'
    · rw [dif_pos (even_two_mul _), k.mul_div_cancel_left zero_lt_two, mul_comm (compl₂ _),
        ← mul_assoc, ← compl_ofNat, ih _ (by omega), h₂, ← mul_assoc, add_assoc, ← two_mul,
        ← left_distrib, Nat.cast_mul]; rfl
    simp_rw [dif_neg (Nat.not_even_two_mul_add_one _), show (2 * k + 1) / 2 = k by omega]
    rw [← mul_cancel_right_mem_nonZeroDivisors (mul_mem mem <| pow_mem one 2)]
    have := (ellW ((k + 1 + 1) * m) ((k + 1) * m) 1).symm
    simp_rw [← right_distrib, ← mul_sub_right_distrib, add_sub_cancel_left,
      ← h₁ (_ + 1), ← h₁ (_ - 1), ← Nat.cast_one (R := ℤ), ← Nat.cast_add] at this
    rw [← ih _ (by omega), ← ih _ (by omega)] at this
    simp_rw [compl_ofNat, Nat.cast_add] at this ⊢
    convert this using 1
    · ring_nf
    rw [Nat.cast_mul]; ring_nf
  | neg hn n => rw [neg_mul, ellW.neg one two, compl_neg, mul_neg, hn]

lemma normEDS_mul_complEDS (m n : ℤ) :
    normEDS b c d m * EllSequence.complEDS b c d m n = normEDS b c d (n * m) := by
  obtain rfl|hm := eq_or_ne m 0
  · simp
  rw [normEDS_eq_aeval, universalNormEDS, complEDS_eq_aeval, ← map_mul]; congr 1
  have := @universalNormEDS_mem_nonZeroDivisors
  exact IsEllSequence'.normEDS.mul_compl_eq_apply_mul_of_mem_nonZeroDivisors (this one_ne_zero)
    (this two_ne_zero) _ _ (fun _ ↦ by simp) (fun _ ↦ normEDS_mul_compl₂EDS _ _ _ _) _ _ (this hm)

lemma normEDS_mul_complEDS_div (hm : m ≠ 0) (n : ℤ) (dvd : m ∣ n) :
    normEDS b c d m * EllSequence.complEDS b c d m (n / m) = normEDS b c d n := by
  obtain ⟨n, rfl⟩ := dvd
  rw [Int.mul_ediv_cancel_left _ hm, normEDS_mul_complEDS, mul_comm]

namespace EllSequence

variable (b c d)

def redInvarNum : R :=
  compl₂EDS b c d m + normEDS b c d m ^ 3 * b + 2 * compl₂EDSAux b c d m

lemma compl₂EDS_eq_redInvarNum_sub :
    compl₂EDS b c d m =
      redInvarNum b c d m - normEDS b c d m ^ 3 * b - 2 * compl₂EDSAux b c d m := by
  rw [redInvarNum]; ring

lemma invarNum_eq_redInvarNum_mul : invarNum (normEDS b c d) 1 m = redInvarNum b c d m * b := by
  simp_rw [redInvarNum, right_distrib, compl₂EDS_mul_b, mul_assoc 2 _ b,
    compl₂EDSAux_mul_b, invarNum_normEDS]; ring

def redInvarDenom : R :=
  letI C := complEDS b c d
  letI W := normEDS b c d
  letI r₆ := normEDS b c d 5 - d ^ 2
  if m % 6 = 0 then r₆ * C 6 (m / 6) * W (m + 1) * W (m - 1) else
  if m % 6 = 1 then r₆ * C 6 ((m - 1) / 6) * W (m + 1) * W m else
  if m % 6 = 5 then r₆ * C 6 ((m + 1) / 6) * W m * W (m - 1) else
  if m % 6 = 2 then C 3 ((m + 1) / 3) * C 2 (m / 2) * W (m - 1) else
  if m % 6 = 4 then C 3 ((m - 1) / 3) * C 2 (m / 2) * W (m + 1) else
  if m % 6 = 3 then C 3 (m / 3) * C 2 ((m - 1) / 2) * W (m + 1) else 0

lemma invarDenom_eq_redInvarDenom_mul :
    invarDenom (normEDS b c d) 1 m = redInvarDenom b c d m * b * c := by
  have h6 : (6 : ℤ) ≠ 0 := by decide
  have h3 : (3 : ℤ) ≠ 0 := by decide
  have hd (k m : ℤ) (dvd : k ∣ 6) (eq : m % 6 % k = 0) : k ∣ m :=
    Int.dvd_iff_emod_eq_zero.mpr ((Int.emod_emod_of_dvd m dvd).symm.trans eq)
  have hd2 {m} := hd 2 m ⟨3, rfl⟩
  have hd3 {m} := hd 3 m ⟨2, rfl⟩

  have dvd_sub {a b c : ℤ} (h : a % b = c) : b ∣ a - c := by
    rw [← h, Int.emod_def, sub_sub_cancel]
    exact dvd_mul_right _ _
  have mul_eq := @normEDS_mul_complEDS_div _ _ b c d
  rw [invarDenom, redInvarDenom]; split_ifs with h h h h h h
  · rw [← mul_eq _ h6 _ (Int.dvd_of_emod_eq_zero h), normEDS_six_eq_mul]; ring
  · rw [← mul_eq _ h6 _ (dvd_sub h), normEDS_six_eq_mul]; ring
  · rw [show m + 1 = m + 6 - 5 by abel, ← mul_eq _ h6, normEDS_six_eq_mul]; ring
    exact dvd_sub (show (m + 6) % 6 = 5 by omega)
  on_goal 1 => rw [← mul_eq _ h3 _ (hd3 <| by simp [h, Int.add_emod]),
    ← mul_eq _ two_ne_zero m (hd2 <| by simp [h])]
  on_goal 2 => rw [← mul_eq _ h3 (m - 1) (hd3 <| by simp [h, Int.sub_emod]),
    ← mul_eq _ two_ne_zero m (hd2 <| by simp [h])]
  on_goal 3 => rw [← mul_eq _ h3 m (hd3 <| by simp [h]),
    ← mul_eq _ two_ne_zero (m - 1) (hd2 <| by simp [h, Int.sub_emod])]
  on_goal 4 =>
    have h0 := Int.emod_nonneg m h6
    have lt := Int.emod_lt_of_pos m (show 0 < 6 by decide)
    interval_cases m % 6 <;> contradiction
  all_goals rw [normEDS_three, normEDS_two]; ring

@[simp] lemma redInvarDenom_zero : redInvarDenom b c d 0 = 0 := by
  simp [redInvarDenom, complEDS, compl', compl]

@[simp] lemma redInvarDenom_one : redInvarDenom b c d 1 = 0 := by
  simp [redInvarDenom, complEDS, compl', compl]

@[simp] lemma redInvarDenom_two : redInvarDenom b c d 2 = 1 := by
  simp [redInvarDenom, complEDS, compl', compl]

lemma map_compl₂EDSAux : f (compl₂EDSAux b c d m) = compl₂EDSAux (f b) (f c) (f d) m := by
  have mp : ∀ n : ℤ, f (preNormEDS (b ^ 4) c d n) = preNormEDS (f b ^ 4) (f c) (f d) n :=
    fun n ↦ by
      rw [show f b ^ 4 = f (b ^ 4) from (map_pow f b 4).symm]
      exact map_preNormEDS f (b ^ 4) c d n
  simp [compl₂EDSAux, apply_ite f, mp]

lemma map_redInvarNum : f (redInvarNum b c d m) = redInvarNum (f b) (f c) (f d) m := by
  have mn : ∀ n : ℤ, f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
    fun n ↦ map_normEDS f b c d n
  simp [redInvarNum, map_compl₂EDS, mn, map_compl₂EDSAux, map_ofNat]

lemma map_redInvarDenom : f (redInvarDenom b c d m) = redInvarDenom (f b) (f c) (f d) m := by
  have mn : ∀ n : ℤ, f (normEDS b c d n) = normEDS (f b) (f c) (f d) n :=
    fun n ↦ map_normEDS f b c d n
  simp [redInvarDenom, apply_ite f, mn, map_complEDS]

end EllSequence

end Complement

protected theorem IsDivSequence'.normEDS : IsDivSequence' (normEDS b c d) := by
  rintro m _ ⟨n, rfl⟩
  rw [Nat.cast_mul, mul_comm (m : ℤ), ← normEDS_mul_complEDS]
  exact dvd_mul_right _ _

protected theorem IsEllDivSequence'.normEDS : IsEllDivSequence' (normEDS b c d) :=
  ⟨IsEllSequence'.normEDS, IsDivSequence'.normEDS⟩

include ellW one two dvd₁₂ dvd₁₃ dvd₂₄ in

lemma IsEllSequence'.isDivSequence_of_dvd : IsDivSequence' W := by
  obtain ⟨b, c, d, h⟩ := ellW.eq_normEDS_of_dvd one two dvd₁₂ dvd₁₃ dvd₂₄
  rw [h]; exact IsDivSequence'.normEDS.smul _

include ellW one two dvd₁₂ dvd₁₃ dvd₂₄ in
lemma IsEllSequence'.isEllDivSequence_of_dvd : IsEllDivSequence' W :=
  ⟨ellW, ellW.isDivSequence_of_dvd one two dvd₁₂ dvd₁₃ dvd₂₄⟩

end Divisibility

section

lemma net_normEDS (p q r s : ℤ) : net (normEDS b c d) p q r s = 0 := by
  rw [normEDS_eq_aeval, ← Function.comp_def, ← map_net,
    universalNormEDS, IsEllSequence'.normEDS.net, map_zero] <;>
    apply mem_nonZeroDivisors_of_ne_zero <;>
    simp only [normEDS_one, normEDS_two] <;>
    first
      | exact one_ne_zero
      | exact MvPolynomial.X_ne_zero _

lemma rel₄_normEDS (p q r s : ℤ) (same : HaveSameParity₄ p q r s) :
    rel₄ (normEDS b c d) p q r s = 0 := by
  rw [same.rel₄_eq_net, net_normEDS]

lemma invar_normEDS (s m n : ℤ) :
    invarNum (normEDS b c d) s m * invarDenom (normEDS b c d) s n =
      invarNum (normEDS b c d) s n * invarDenom (normEDS b c d) s m :=
  invar_of_net _ net_normEDS _ _ _

private lemma invar₂_normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) (m : ℤ) :
    invarNum (normEDS b c d) 1 m * c = invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, mul_assoc, mul_assoc, mul_comm (invarDenom _ _ _)]
  convert invar_normEDS 1 m 2 <;> simp only [invarNum_normEDS_two, invarDenom_normEDS_two]

open MvPolynomial Param in
lemma invar₂_normEDS {m : ℤ} :
    invarNum (normEDS b c d) 1 m * c = invarDenom (normEDS b c d) 1 m * (d + b ^ 4) := by
  have := congr(aeval (Param.rec b c d) $(invar₂_normEDS_of_mem_nonZeroDivisors
    (c := X Param.C) (d := X D) (mem_nonZeroDivisors_of_ne_zero <| X_ne_zero (R := ℤ) B) m))
  rw [← universalNormEDS] at this
  simpa only [map_mul, map_invarNum, map_invarDenom,
    Function.comp_def, ← normEDS_eq_aeval, map_add, map_pow, aeval_X] using this

private lemma redInvar_normEDS_of_mem_nonZeroDivisors (hb : b ∈ R⁰) (hc : c ∈ R⁰) (m : ℤ) :
    redInvarNum b c d m = redInvarDenom b c d m * (d + b ^ 4) := by
  rw [← mul_cancel_right_mem_nonZeroDivisors hb, ← mul_cancel_right_mem_nonZeroDivisors hc,
    ← invarNum_eq_redInvarNum_mul, invar₂_normEDS, invarDenom_eq_redInvarDenom_mul]
  ring

open MvPolynomial Param in
lemma redInvar_normEDS (m : ℤ) :
    redInvarNum b c d m = redInvarDenom b c d m * (d + b ^ 4) := by
  have := congr(aeval (Param.rec b c d) $(redInvar_normEDS_of_mem_nonZeroDivisors
    (b := X (R := ℤ) B) (c := X Param.C) (d := X D) ?_ ?_ m))
  · simpa only [map_redInvarNum, map_mul, map_add, map_pow, map_redInvarDenom, aeval_X] using this
  all_goals exact mem_nonZeroDivisors_of_ne_zero (X_ne_zero _)
end

end

end PortEllSequenceCore

section PortEllSequenceUniversal

noncomputable section

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

inductive Coeff : Type | A₁ : Coeff | A₂ : Coeff | A₃ : Coeff | A₄ : Coeff | A₆ : Coeff

namespace Affine.CoordinateRing

lemma algebraMap_injective' {R : Type*} [CommRing R] (W : Affine R) :
    Function.Injective (algebraMap R W.CoordinateRing) := by
  have h : Function.Injective (algebraMap (Polynomial R) W.CoordinateRing) :=
    (injective_iff_map_eq_zero _).mpr fun p hp ↦ And.left <|
      smul_basis_eq_zero (W' := W) (q := 0) <| by
        rw [smul, smul, mul_one, Polynomial.C_0, map_zero, zero_mul, add_zero]
        exact hp
  exact h.comp Polynomial.C_injective

end Affine.CoordinateRing

namespace Univ

open scoped Polynomial Polynomial.Bivariate
open Coeff

open MvPolynomial (X) in

def curve : Affine (MvPolynomial Coeff ℤ) :=
  { a₁ := X A₁, a₂ := X A₂, a₃ := X A₃, a₄ := X A₄, a₆ := X A₆ }

lemma Δ_curve_ne_zero : curve.Δ ≠ 0 := fun h ↦ by
  simp_rw [Δ, b₂, b₄, b₆, b₈, curve] at h
  apply_fun MvPolynomial.eval (Coeff.rec 0 0 0 0 1) at h
  simp at h

abbrev Poly : Type := (MvPolynomial Coeff ℤ)[X][Y]

protected abbrev Ring : Type := curve.CoordinateRing

protected abbrev Field : Type := FractionRing Univ.Ring

instance : CommRing Poly := Polynomial.commRing

lemma Poly.two_ne_zero : (2 : Poly) ≠ 0 :=
  Polynomial.C_ne_zero.mpr <| Polynomial.C_ne_zero.mpr fun h ↦ two_ne_zero' (α := ℤ) <|
    MvPolynomial.C_injective _ _ <| by rwa [← MvPolynomial.C_0] at h

def polyToField : Poly →+* Univ.Field := (algebraMap Univ.Ring _).comp <| AdjoinRoot.mk _

lemma polyToField_apply (p : Poly) :
    polyToField p = algebraMap Univ.Ring _ (AdjoinRoot.mk _ p) := rfl

lemma algebraMap_field_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Univ.Field = polyToField.comp (algebraMap _ _) := rfl

lemma algebraMap_ring_eq_comp :
    algebraMap (MvPolynomial Coeff ℤ) Univ.Ring = (AdjoinRoot.mk _).comp (algebraMap _ _) :=
  rfl

@[simp] lemma polyToField_polynomial : polyToField curve.polynomial = 0 := by
  rw [polyToField_apply, AdjoinRoot.mk_self, map_zero]

lemma algebraMap_field_injective :
    Function.Injective (algebraMap (MvPolynomial Coeff ℤ) Univ.Field) :=
  (IsFractionRing.injective Univ.Ring Univ.Field).comp
    (Affine.CoordinateRing.algebraMap_injective' _)

abbrev pointedCurve : WeierstrassCurve Univ.Field :=
  baseChange curve Univ.Field

instance : pointedCurve.IsElliptic where
  isUnit := isUnit_iff_ne_zero.mpr <| by

    simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
      using Δ_curve_ne_zero

open Polynomial in
lemma equation_point : pointedCurve.toAffine.Equation (polyToField (C X)) (polyToField Y) := by
  simp_rw [Affine.Equation, pointedCurve, baseChange, algebraMap_field_eq_comp, ← map_map,
    Affine.map_polynomial, map_mapRingHom_evalEval, evalEval, eval_map,
    eval_C_X_eval₂_map_C_X, polyToField_polynomial]

open Polynomial Affine in

def Affine.point : curve⟮Univ.Field⟯ :=
  .some (polyToField (C X)) (polyToField Y)
    ((pointedCurve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (by simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
        using Δ_curve_ne_zero)).mp equation_point)

def Jacobian.point : Jacobian.Point (WeierstrassCurve.baseChange curve Univ.Field) :=
  Jacobian.Point.fromAffine Affine.point

open Polynomial (CC)

@[simp] lemma pointedCurve_a₁ : pointedCurve.a₁ = polyToField (CC curve.a₁) := rfl
@[simp] lemma pointedCurve_a₂ : pointedCurve.a₂ = polyToField (CC curve.a₂) := rfl
@[simp] lemma pointedCurve_a₃ : pointedCurve.a₃ = polyToField (CC curve.a₃) := rfl
@[simp] lemma pointedCurve_a₄ : pointedCurve.a₄ = polyToField (CC curve.a₄) := rfl
@[simp] lemma pointedCurve_a₆ : pointedCurve.a₆ = polyToField (CC curve.a₆) := rfl

abbrev curvePoly : WeierstrassCurve Poly := WeierstrassCurve.baseChange curve Poly

abbrev curveRing : WeierstrassCurve Univ.Ring :=
  WeierstrassCurve.baseChange curve Univ.Ring

abbrev curveField : WeierstrassCurve Univ.Field :=
  WeierstrassCurve.baseChange curve Univ.Field

lemma curveField_eq : curveField = pointedCurve := rfl

end Univ

def cusp : Affine ℤ := { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := 0, a₆ := 0 }

lemma cusp_equation_one_one : cusp.Equation 1 1 := by
  simp [Affine.Equation, Affine.polynomial, cusp, Polynomial.evalEval]

open Univ
variable {R} [CommRing R] (W : WeierstrassCurve R)

def specialize : MvPolynomial Coeff ℤ →+* R :=
  (MvPolynomial.aeval <| Coeff.rec W.a₁ W.a₂ W.a₃ W.a₄ W.a₆).toRingHom

lemma map_specialize : WeierstrassCurve.map Univ.curve W.specialize = W := by
  simp [specialize, curve, map]

namespace Univ

variable (x y : R)

open Polynomial (eval₂RingHom) in

def polyEval : Poly →+* R := eval₂RingHom (eval₂RingHom W.specialize x) y

open Polynomial in
lemma polyEval_apply (p : Poly) :
    polyEval W x y p = (p.map <| mapRingHom W.specialize).evalEval x y :=
  eval₂_eval₂RingHom_apply _ _ _ _

variable {W x y} (eqn : Affine.Equation W x y)

open Polynomial in

def ringEval : Univ.Ring →+* R :=
  AdjoinRoot.lift (eval₂RingHom W.specialize x) y <| by
    simp_rw [← coe_eval₂RingHom, eval₂RingHom_eval₂RingHom, RingHom.comp_apply, coe_mapRingHom]

    rw [← Affine.map_polynomial]
    simpa only [Affine.map, map_specialize, Affine.Equation, evalEval, coe_evalRingHom] using eqn

lemma ringEval_mk (p : Poly) : ringEval eqn (AdjoinRoot.mk _ p) = polyEval W x y p :=
  AdjoinRoot.lift_mk _ p

lemma ringEval_comp_mk : (ringEval eqn).comp (AdjoinRoot.mk _) = polyEval W x y :=
  RingHom.ext (ringEval_mk eqn)

lemma polyEval_comp_eq_specialize : (polyEval W x y).comp (algebraMap _ _) = W.specialize := by
  ext <;> simp [polyEval]

lemma ringEval_comp_eq_specialize : (ringEval eqn).comp (algebraMap _ _) = W.specialize := by
  rw [algebraMap_ring_eq_comp, ← RingHom.comp_assoc, ringEval_comp_mk, polyEval_comp_eq_specialize]

protected lemma Field.two_ne_zero : (2 : Univ.Field) ≠ 0 := by
  rw [← map_ofNat (algebraMap Univ.Ring _), map_ne_zero_iff _ (IsFractionRing.injective _ _)]
  intro h; replace h := congr(ringEval cusp_equation_one_one $h)
  rw [map_ofNat, map_zero] at h; cases h

lemma curveRing_map_ringEval : curveRing.map (ringEval eqn) = W := by
  rw [curveRing, WeierstrassCurve.baseChange, map_map, ringEval_comp_eq_specialize, map_specialize]

end Univ

end WeierstrassCurve

end

end PortEllSequenceUniversal

section PortEllSequenceDivisionPolys

open Polynomial
open scoped Polynomial.Bivariate

local macro "C_simp" : tactic =>
  `(tactic| simp only [map_ofNat, C_0, C_1, C_neg, C_add, C_sub, C_mul, C_pow])

namespace WeierstrassCurve

variable {R : Type*} {S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R)

noncomputable section

def invar : R[X] := 6 * X ^ 2 + C W.b₂ * X + C W.b₄

def ψc : ℤ → R[X][Y] := compl₂EDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄)

open Affine (polynomial polynomialX polynomialY negPolynomial)
open EllSequence

lemma C_Ψ₃_eq :
    C W.Ψ₃ = (3 * C X + CC W.a₂) * C W.Ψ₂Sq - polynomialX W ^ 2
      + CC W.a₁ * W.ψ₂ * polynomialX W - CC W.a₁ ^ 2 * polynomial W := by
  simp_rw [Ψ₃, Ψ₂Sq, polynomial, polynomialX, ψ₂, polynomialY, b₂, b₄, b₆, b₈, CC]; C_simp; ring

lemma preΨ₄_add_Ψ₂Sq_sq : W.preΨ₄ + W.Ψ₂Sq ^ 2 = W.invar * W.Ψ₃ := by
  rw [preΨ₄, Ψ₂Sq, invar, Ψ₃]
  linear_combination (norm := (C_simp; ring_nf)) congr(C $W.b_relation) * (@X R _) ^ 2

lemma preΨ₄_add_ψ₂_pow_four : C W.preΨ₄ + W.ψ₂ ^ 4 =
    C (W.invar * W.Ψ₃) + 8 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq) := by
  simp_rw [show 4 = 2 * 2 by rfl, pow_mul, ψ₂_sq, add_sq,
    ← add_assoc, ← C_pow, ← C_add, preΨ₄_add_Ψ₂Sq_sq]; C_simp; ring

lemma φ_mul_ψ (n : ℤ) : W.φ n * W.ψ n = C X * W.ψ n ^ 3 - invarDenom W.ψ 1 n := by
  rw [WeierstrassCurve.φ, invarDenom]; ring

protected def ωe (n : ℤ) : R[X][Y] :=
  redInvarDenom W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n *
    ((CC W.a₁ * polynomialY W - polynomialX W) * C W.Ψ₃
      + 4 * polynomial W * (2 * polynomial W + C W.Ψ₂Sq))
  - compl₂EDSAux W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) n + negPolynomial W * W.ψ n ^ 3

lemma ωe_spec (n : ℤ) :
    2 * W.ωe n + CC W.a₁ * W.φ n * W.ψ n + CC W.a₃ * W.ψ n ^ 3 = W.ψc n := by
  have hψ : W.ψ = normEDS W.ψ₂ (C W.Ψ₃) (C W.preΨ₄) := rfl
  rw [ψc, compl₂EDS_eq_redInvarNum_sub, redInvar_normEDS, preΨ₄_add_ψ₂_pow_four,
    mul_assoc (C _), φ_mul_ψ, hψ, invarDenom_eq_redInvarDenom_mul, WeierstrassCurve.ωe, ← hψ,
    invar, b₂, b₄, ψ₂, Affine.polynomialY, Affine.polynomialX, Affine.negPolynomial]
  C_simp; ring

lemma two_mul_ωe (n : ℤ) :
    2 * W.ωe n = W.ψc n - CC W.a₁ * W.φ n * W.ψ n - CC W.a₃ * W.ψ n ^ 3 := by
  rw [← ωe_spec]; abel

lemma ψc_spec (n : ℤ) : W.ψ n * W.ψc n = W.ψ (2 * n) := normEDS_mul_compl₂EDS _ _ _ _

@[simp] lemma ωe_zero : W.ωe 0 = 1 := by simp [WeierstrassCurve.ωe]

@[simp] lemma ωe_one : W.ωe 1 = Y := by simp [WeierstrassCurve.ωe, ψ₂, ← Affine.Y_sub_polynomialY]

@[simp] lemma ψc_neg (n : ℤ) : W.ψc (-n) = W.ψc n := by simp [ψc]

end

section Map

variable (f : R →+* S)

lemma map_ψc (n : ℤ) : (W.map f).ψc n = (W.ψc n).map (mapRingHom f) := by
  simp only [ψc, ← coe_mapRingHom, map_compl₂EDS, map_ψ₂, map_Ψ₃, map_preΨ₄]
  simp only [coe_mapRingHom, map_C]

lemma map_invar : (W.map f).invar = W.invar.map f := by
  simp only [invar, map_b₂, map_b₄]
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    map_C, map_X]

open Affine EllSequence in
lemma map_ωe (n : ℤ) : (W.map f).ωe n = (W.ωe n).map (mapRingHom f) := by
  simp_rw [WeierstrassCurve.ωe, ← coe_mapRingHom, map_add, map_sub, map_mul, map_redInvarDenom,
    map_compl₂EDSAux, map_polynomial, map_polynomialX, map_polynomialY, map_negPolynomial,
    map_ψ₂, map_Ψ₃, map_preΨ₄, map_Ψ₂Sq, map_ψ]; simp

end Map

end WeierstrassCurve

end PortEllSequenceDivisionPolys

section PortEllSequenceZSMul

open scoped Polynomial.Bivariate

namespace WeierstrassCurve

open Polynomial

variable {R S : Type*} [CommRing R] [CommRing S] (W : WeierstrassCurve R) (f : R →+* S)

noncomputable section

variable {x y : R}

namespace Univ

lemma evalEval_ψ₂ : W.ψ₂.evalEval x y = polyEval W x y curve.ψ₂ := by
  simp_rw [polyEval_apply, ← map_ψ₂, map_specialize]

lemma evalEval_Ψ₃ : (C W.Ψ₃).evalEval x y = polyEval W x y (C curve.Ψ₃) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_Ψ₃, map_specialize]

lemma evalEval_preΨ₄ : (C W.preΨ₄).evalEval x y = polyEval W x y (C curve.preΨ₄) := by
  simp_rw [polyEval_apply, map_C, coe_mapRingHom, ← map_preΨ₄, map_specialize]

variable {m n : ℤ}

lemma evalEval_ψ : (W.ψ n).evalEval x y = polyEval W x y (curve.ψ n) := by
  simp_rw [polyEval_apply, ← map_ψ, map_specialize]

lemma evalEval_φ : (W.φ n).evalEval x y = polyEval W x y (curve.φ n) := by
  simp_rw [polyEval_apply, ← map_φ, map_specialize]

lemma evalEval_ωe : (W.ωe n).evalEval x y =  polyEval W x y (curve.ωe n) := by
  simp_rw [polyEval_apply, ← map_ωe, map_specialize]

open WeierstrassCurve (ψ φ ωe)

lemma cusp_ψ₂ : cusp.ψ₂ = 2 * Y := by
  simp [cusp, ψ₂, Affine.polynomialY, map_ofNat]

lemma cusp_Ψ₃ : cusp.Ψ₃ = 3 * X ^ 4 := by simp [cusp, Ψ₃, b₂, b₄, b₆, b₈]
lemma cusp_preΨ₄ : cusp.preΨ₄ = 2 * X ^ 6 := by simp [cusp, preΨ₄, b₂, b₄, b₆, b₈]

lemma polyEval_cusp_ψ : polyEval cusp 1 1 (curve.ψ n) = n := by
  rw [ψ, map_normEDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄, cusp_ψ₂, cusp_Ψ₃, cusp_preΨ₄]
  simp [evalEval, normEDS_two_three_two]

lemma polyEval_cusp_φ : polyEval cusp 1 1 (curve.φ n) = 1 := by
  simp_rw [φ, map_sub, map_mul, map_pow, polyEval_cusp_ψ, polyEval]
  simp only [coe_eval₂RingHom, eval₂_C, eval₂_X]; ring

lemma polyEval_cusp_ψc : polyEval cusp 1 1 (curve.ψc n) = 2 := by
  rw [ψc, map_compl₂EDS, ← evalEval_ψ₂, ← evalEval_Ψ₃, ← evalEval_preΨ₄]
  simp [cusp_ψ₂, cusp_Ψ₃, cusp_preΨ₄, evalEval, compl₂EDS_two_three_two]

lemma polyEval_cusp_ωe : polyEval cusp 1 1 (curve.ωe n) = 1 := by
  have := congr(polyEval cusp 1 1 $(curve.two_mul_ωe n))
  simp_rw [map_sub, map_mul, map_ofNat, polyEval_cusp_ψc] at this
  simpa [cusp, polyEval, specialize, curve] using this

abbrev ψᵤ (n : ℤ) : Univ.Field := polyToField (curve.ψ n)

lemma ψᵤ_eq_normEDS :
    ψᵤ = normEDS
      (polyToField curve.ψ₂) (polyToField <| C curve.Ψ₃) (polyToField <| C curve.preΨ₄) := by
  ext; rw [← map_normEDS]; rfl

lemma isEllSequence_ψᵤ : IsEllSequence' ψᵤ := by rw [ψᵤ_eq_normEDS]; exact IsEllSequence'.normEDS
lemma net_ψᵤ (p q r s) : EllSequence.net ψᵤ p q r s = 0 := by rw [ψᵤ_eq_normEDS]; apply net_normEDS

lemma ψᵤ_ne_zero (h0 : n ≠ 0) : ψᵤ n ≠ 0 := fun h ↦ by
  rw [ψᵤ, polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_ψ, map_zero] at h
  exact h0 h

lemma polyToField_φ_ne_zero : polyToField (curve.φ n) ≠ 0 := fun h ↦ by
  rw [polyToField_apply, map_eq_zero_iff _ (IsFractionRing.injective _ _)] at h
  replace h := congr(ringEval cusp_equation_one_one $h)
  rw [ringEval_mk, polyEval_cusp_φ, map_zero] at h
  exact one_ne_zero h

lemma polyToField_ψ₂Sq : polyToField (C curve.Ψ₂Sq) = ψᵤ 2 ^ 2 := by
  rw [← map_pow, ψ_two, ψ₂_sq, map_add, map_mul, polyToField_polynomial, mul_zero, add_zero]

namespace Affine

variable (n)

def smulX : Univ.Field := polyToField (curve.φ n) / (ψᵤ n) ^ 2

def smulY : Univ.Field := polyToField (curve.ωe n) / (ψᵤ n) ^ 3
variable {n}

@[simp] lemma smulX_zero : smulX 0 = 0 := by simp [smulX, ψᵤ]
@[simp] lemma smulY_zero : smulY 0 = 0 := by simp [smulY, ψᵤ]
@[simp] lemma smulX_one : smulX 1 = polyToField (C X) := by simp [smulX, ψᵤ]
@[simp] lemma smulY_one : smulY 1 = polyToField Y := by simp [smulY, ψᵤ]

lemma smulX_eq (hn : n ≠ 0) :
    smulX n = smulX 1 - ψᵤ (n + 1) * ψᵤ (n - 1) / (ψᵤ n) ^ 2 := by
  rw [smulX, smulX_one, φ, map_sub, sub_div, map_mul, map_pow, mul_div_cancel_right₀, map_mul]
  exact pow_ne_zero _ (ψᵤ_ne_zero hn)

lemma smulX_two : smulX 2 = smulX 1 - ψᵤ 3 / (ψᵤ 2) ^ 2 := by
  simp [smulX_eq two_ne_zero, ψᵤ]

lemma smulX_sub_smulX (hm : m ≠ 0) (hn : n ≠ 0) :
    smulX m - smulX n = (ψᵤ (n + m) * ψᵤ (n - m)) / (ψᵤ n * ψᵤ m) ^ 2 := by
  rw [smulX_eq hm, smulX_eq hn, sub_sub_sub_cancel_left, div_sub_div]
  · rw [mul_pow]; congr; convert (isEllSequence_ψᵤ n m 1).symm using 1
    · ring
    · simp [ψᵤ]
  all_goals exact pow_ne_zero _ (ψᵤ_ne_zero <| by assumption)

lemma smulX_sub_sub_smulX_add (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    smulX (n - m) - smulX (n + m) = (ψᵤ (2 * n) * ψᵤ (2 * m)) / (ψᵤ (n + m) * ψᵤ (n - m)) ^ 2 := by
  rw [smulX_sub_smulX sub_ne add_ne]; ring_nf

lemma smulX_neg : smulX (-n) = smulX n := by simp_rw [smulX, φ_neg, ψᵤ, ψ_neg, ← map_pow, neg_sq]

lemma smulX_ne_zero (h0 : n ≠ 0) : smulX n ≠ 0 :=
  div_ne_zero polyToField_φ_ne_zero (pow_ne_zero _ <| ψᵤ_ne_zero h0)

lemma smulX_ne_smulX (ne : m ≠ n) (ne_neg : m ≠ -n) : smulX m ≠ smulX n := by
  obtain rfl | hm := eq_or_ne m 0
  · rw [smulX_zero]; exact (smulX_ne_zero ne.symm).symm
  obtain rfl | hn := eq_or_ne n 0
  · rw [smulX_zero]; exact smulX_ne_zero ne
  rw [← sub_ne_zero, smulX_sub_smulX hm hn]
  rw [ne_comm, ← sub_ne_zero] at ne
  rw [Ne, ← add_eq_zero_iff_eq_neg, add_comm] at ne_neg
  refine div_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero _ <| mul_ne_zero ?_ ?_) <;>
    apply ψᵤ_ne_zero <;> assumption

lemma smulX_eq_smulX_iff : smulX m = smulX n ↔ m = n ∨ m = -n := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · contrapose! h; exact smulX_ne_smulX h.1 h.2
  · rintro (rfl|rfl); exacts [rfl, smulX_neg]

private lemma smulY_sub_negY_aux {F} [Field F] {a₁ a₃ x y z : F} (h0 : z ≠ 0) :
    y / z ^ 3 - (-(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃) =
      z * (2 * y + a₁ * x * z + a₃ * z ^ 3) / z ^ 4 := by
  field_simp; ring

lemma smulY_sub_negY (h0 : n ≠ 0) :
    smulY n - pointedCurve.toAffine.negY (smulX n) (smulY n) = ψᵤ (2 * n) / (ψᵤ n) ^ 4 := by
  simp_rw [Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulX, smulY, ψᵤ, ← ψc_spec, ← ωe_spec,
    map_mul, map_add, map_mul, map_pow, map_ofNat]
  exact smulY_sub_negY_aux (ψᵤ_ne_zero h0)

lemma smulY_one_sub_negY :
    smulY 1 - pointedCurve.toAffine.negY (smulX 1) (smulY 1) = ψᵤ 2 := by
  rw [smulY_sub_negY one_ne_zero, mul_one, ψᵤ, ψᵤ, ψ_one, map_one, one_pow, div_one]

lemma smulY_one_ne_negY : smulY 1 ≠ pointedCurve.toAffine.negY (smulX 1) (smulY 1) := by
  rw [← sub_ne_zero, smulY_one_sub_negY]; exact ψᵤ_ne_zero two_ne_zero

def slopeOne : Univ.Field :=
  pointedCurve.toAffine.slope (smulX 1) (smulX 1) (smulY 1) (smulY 1)

lemma slopeOne_eq_neg_div : slopeOne = -polyToField curve.polynomialX / ψᵤ 2 := by
  rw [slopeOne, Affine.slope_of_Y_ne rfl smulY_one_ne_negY, smulY_one_sub_negY, Affine.polynomialX]
  congr
  simp [algebraMap_field_eq_comp, Polynomial.algebraMap_apply, map_ofNat]

private lemma addX_smul_one_smul_one_aux {F} [Field F] {a₁ a₂ x dx dy : F} (h0 : dy ≠ 0) :
    (-dx / dy) ^ 2 + a₁ * (-dx / dy) - a₂ - x - x - x =
      (dx ^ 2 - a₁ * dx * dy - (3 * x + a₂) * dy ^ 2) / dy ^ 2 := by

  field_simp; ring

lemma addX_smul_one_smul_one :
    pointedCurve.toAffine.addX (smulX 1) (smulX 1) slopeOne = smulX 2 := .symm <| by
  rw [smulX_two, Affine.addX, sub_eq_neg_add, ← eq_sub_iff_add_eq, ← neg_div _ (polyToField _),
    slopeOne_eq_neg_div, addX_smul_one_smul_one_aux (ψᵤ_ne_zero two_ne_zero)]
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, polyToField_ψ₂Sq, ψᵤ,
    ψ_two, ψ_three, C_Ψ₃_eq, polyToField_polynomial, pointedCurve_a₁, pointedCurve_a₂, smulX_one]
  ring

private lemma addY_smul_one_smul_one_aux {F} [Field F] {a₁ a₃ dx dy x y ψ₃ t : F} (h0 : dy ≠ 0) :
    ((a₁ * dy - dx) * ψ₃ + 0 * t + (-y - (a₁ * x + a₃)) * dy ^ 3) / dy ^ 3 =
      -(-dx / dy * (x - ψ₃ / dy ^ 2 - x) + y) - a₁ * (x - ψ₃ / dy ^ 2) - a₃ := by
  field_simp; ring

open EllSequence in
lemma addY_smul_one_smul_one :
    pointedCurve.toAffine.addY (smulX 1) (smulX 1) (smulY 1) slopeOne = smulY 2 := .symm <| by
  rw [smulY, ωe, redInvarDenom_two, one_mul, compl₂EDSAux_two, sub_zero, Affine.addY,
    Affine.negAddY, addX_smul_one_smul_one, smulX_two, Affine.negY, Affine.negPolynomial,
    slopeOne_eq_neg_div, ← ψ₂, ← ψ_two, smulX_one, smulY_one, ψᵤ, ψᵤ, ψ_three]
  simp only [map_add, map_sub, map_mul, map_pow, map_neg, polyToField_polynomial, mul_zero]
  exact addY_smul_one_smul_one_aux (ψᵤ_ne_zero two_ne_zero)

private lemma smulY_neg_aux {F} [Field F] {a₁ a₃ x y z : F} (hz : z ≠ 0) :
    (y + a₁ * x * z + a₃ * z ^ 3) / (-z) ^ 3 = -(y / z ^ 3) - a₁ * (x / z ^ 2) - a₃ := by
  rw [neg_pow]; field_simp; ring

open Polynomial (CC) in

lemma ωe_neg' : curve.ωe (-n) =
    curve.ωe n + CC curve.a₁ * curve.φ n * curve.ψ n + CC curve.a₃ * curve.ψ n ^ 3 := by
  rw [← mul_cancel_left_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero Poly.two_ne_zero)]
  simp_rw [left_distrib, two_mul_ωe, ψc_neg, ψ_neg, φ_neg]; ring

lemma smulY_neg (h0 : n ≠ 0) :
    smulY (-n) = pointedCurve.toAffine.negY (smulX n) (smulY n) := by
  simp only [Affine.negY, pointedCurve_a₁, pointedCurve_a₃, smulX, smulY, ψ_neg, ωe_neg',
    map_add, map_neg, map_mul, map_pow, ψᵤ]
  exact smulY_neg_aux (ψᵤ_ne_zero h0)

private lemma smulX_add_aux {F} [Field F] {m n m₂ n₂ a s : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    n₂ / n ^ 4 * (m₂ / m ^ 4) / (a * s / (n * m) ^ 2) ^ 2 = n₂ * m₂ / (a * s) ^ 2 := by
  field_simp

lemma smulX_add (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    smulX (n + m) = smulX (n - m) -
      ψ₂ (smulX n) (smulY n) * ψ₂ (smulX m) (smulY m) / (smulX m - smulX n) ^ 2 := by
  rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', smulX_sub_sub_smulX_add add_ne sub_ne]
  simp_rw [smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hm hn]
  apply smulX_add_aux <;> apply ψᵤ_ne_zero <;> assumption

private lemma smulY_add_sub_negY_aux {F} [Field F] {m n m₂ n₂ a s am an : F}
    (hm : m ≠ 0) (hn : n ≠ 0) (ha : a ≠ 0) (hs : s ≠ 0) :
    (m₂ / m ^ 4 * (an * m / (a * n) ^ 2) - n₂ / n ^ 4 * (am * n / (a * m) ^ 2))
      / (a * s / (n * m) ^ 2)
      = (an * m₂ * n - am * n₂ * m) * a / (s * n * m) / a ^ 4 := by

  field_simp

lemma smulY_add_sub_negY (hm : m ≠ 0) (hn : n ≠ 0) (add_ne : n + m ≠ 0) (sub_ne : n - m ≠ 0) :
    let ψ₂ x y := y - pointedCurve.toAffine.negY x y
    ψ₂ (smulX (n + m)) (smulY (n + m)) =
      (ψ₂ (smulX m) (smulY m) * (smulX n - smulX (n + m))
        - ψ₂ (smulX n) (smulY n) * (smulX m - smulX (n + m))) / (smulX m - smulX n) := by
  simp_rw [smulY_sub_negY add_ne, smulY_sub_negY hm, smulY_sub_negY hn, smulX_sub_smulX hn add_ne,
    smulX_sub_smulX hm add_ne, smulX_sub_smulX hm hn, add_sub_cancel_left, add_sub_cancel_right]
  rw [smulY_add_sub_negY_aux]
  · congr; rw [eq_div_iff]
    · linear_combination (norm := ring_nf) (EllSequence.net_add_sub_iff _ n m).mp (net_ψᵤ _ _ _ _)
    apply_rules [mul_ne_zero, ψᵤ_ne_zero]
  all_goals apply ψᵤ_ne_zero; assumption

open Affine.Point

open WeierstrassCurve.Affine in
instance : AddGroup (curve⟮Univ.Field⟯) := inferInstance

theorem zsmul_point_eq_smulX_smulY : n ≠ 0 →
    ∃ h : Affine.Nonsingular curveField (smulX n) (smulY n),
      n • Affine.point = .some (smulX n) (smulY n) h := by

  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih h0 ↦ ?_
    obtain _|_|_|n := n
    · exact (h0 rfl).elim
    · simp_rw [zero_add, Nat.cast_one, one_zsmul, smulX_one, smulY_one]
      exact ⟨(pointedCurve.toAffine.equation_iff_nonsingular_of_Δ_ne_zero
        (by simpa only [pointedCurve, baseChange, map_Δ, map_ne_zero_iff _ algebraMap_field_injective]
          using Δ_curve_ne_zero)).mp equation_point, rfl⟩
    all_goals obtain ⟨ns, eq⟩ := ih 1 (by omega) one_ne_zero
    · erw [← addX_smul_one_smul_one, ← addY_smul_one_smul_one, zero_add, add_zsmul _ 1 1, eq]
      exact ⟨Affine.nonsingular_add ns ns fun h ↦ smulY_one_ne_negY h.2,
        dif_neg fun h ↦ smulY_one_ne_negY h.2⟩
    set n2 := n + 1 + 1
    obtain ⟨ns1, eq1⟩ := ih (n + 1) (by omega) (by omega)
    obtain ⟨ns2, eq2⟩ := ih n2 (by omega) (by omega)
    have ne : smulX n2 ≠ smulX 1 := smulX_ne_smulX (by omega) (by omega)
    simp_rw [show (n + 1 : ℕ) = n2 + (-1 : ℤ) by omega, add_zsmul, neg_smul] at eq1
    let _U := pointedCurve.toAffine
    erw [eq2, eq, add_of_X_ne ne, Affine.Point.some.injEq] at eq1
    let L := _U.slope (smulX n2) (smulX 1) (smulY n2) (smulY 1)
    have X_eq : smulX (n2 + 1 : ℕ) = _U.addX (smulX n2) (smulX 1) L := by
      rw [Nat.cast_add, Nat.cast_one, smulX_add one_ne_zero (by omega) (by omega) (by omega),
        Affine.addX_eq_addX_negY_sub _ _ ne, sub_eq_add_neg (n2 : ℤ), ← eq1.1]; rfl
    have Y_eq : smulY (n2 + 1 : ℕ) = _U.addY (smulX n2) (smulX 1) (smulY n2) L := by
      rw [← mul_cancel_left_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero Field.two_ne_zero),
        ← add_right_cancel_iff (a := _U.a₁ * smulX (n2 + 1 : ℕ) + _U.a₃)]
      convert smulY_add_sub_negY (n := n2) one_ne_zero (by omega) (by omega) (by omega) using 1
      · simp_rw [Affine.negY, Nat.cast_add]; simp only [_U]; ring_nf
      convert _U.addY_sub_negY_addY (smulY n2) (smulY 1) ne using 1
      · rw [Affine.negY, ← X_eq]; ring
      · rw [← X_eq]; rfl
    rw [X_eq, Y_eq, n2.cast_add, add_zsmul, eq, eq2]
    exact ⟨Affine.nonsingular_add ns2 ns fun h ↦ (ne h.1).elim, add_of_X_ne ne⟩
  | neg hn n =>
    rw [neg_ne_zero]; intro h0
    obtain ⟨ns, eq⟩ := hn n h0
    simp_rw [smulX_neg, smulY_neg h0, neg_smul, eq, neg_some]
    exact ⟨(Affine.nonsingular_neg ..).mpr ns, trivial⟩

lemma nonsingular_smulX_smulY (hn : n ≠ 0) : Affine.Nonsingular curveField (smulX n) (smulY n) := by
  exact (zsmul_point_eq_smulX_smulY hn).1

lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Affine.point ≠ 0 := by
  obtain ⟨ns, eq⟩ := zsmul_point_eq_smulX_smulY h0
  rw [eq]; exact Affine.Point.some_ne_zero ns

end Affine

namespace Jacobian

open WeierstrassCurve.Jacobian

open Point in
lemma zsmul_point_ne_zero (h0 : n ≠ 0) : n • Jacobian.point ≠ 0 := by
  rw [Jacobian.point, ← toAffineAddEquiv_symm_apply, ← map_zsmul (toAffineAddEquiv _).symm,
    Ne, map_eq_zero_iff _ (toAffineAddEquiv _).symm.injective]
  exact Affine.zsmul_point_ne_zero h0

lemma zsmul_point_ne (h : m ≠ n) : m • Jacobian.point ≠ n • Jacobian.point := by
  rw [← sub_ne_zero, sub_eq_add_neg, ← sub_zsmul]
  exact zsmul_point_ne_zero (sub_ne_zero.mpr h)

lemma point_point : Jacobian.point.point = ⟦![polyToField (C X), polyToField Y, 1]⟧ := rfl

abbrev smulPoly (n : ℤ) : Fin 3 → Poly := ![curve.φ n, curve.ωe n, curve.ψ n]

abbrev smulRing (n : ℤ) : Fin 3 → Univ.Ring := AdjoinRoot.mk _ ∘ smulPoly n

abbrev smulField (n : ℤ) : Fin 3 → Univ.Field := polyToField ∘ smulPoly n

lemma algebraMap_comp_smulRing (n : ℤ) : algebraMap _ _ ∘ smulRing n = smulField n := by
  ext i; fin_cases i <;> rfl

theorem zsmul_point_eq_smulField : (n • Jacobian.point).point = ⟦smulField n⟧ := by
  rw [← fin3_def (smulField n), smulField, smulPoly]
  simp_rw [Function.comp, fin3_def_ext]
  obtain rfl | hn := eq_or_ne n 0
  · simp_rw [zero_zsmul, φ_zero, ωe_zero, ψ_zero, map_zero, map_one]; rfl
  obtain ⟨ns, eq⟩ := Affine.zsmul_point_eq_smulX_smulY hn
  change (n • (Point.toAffineAddEquiv _).symm Affine.point).point = _
  rw [← map_zsmul, eq]
  have := ψᵤ_ne_zero hn
  refine Quotient.sound ⟨.mk0 _ (inv_ne_zero this), ?_⟩
  simp_rw [Units.smul_def, Jacobian.smul_fin3]
  ext i; fin_cases i <;>
    simp only [Units.val_mk0, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    field_simp [Affine.smulX, Affine.smulY, this] <;> rfl

lemma dblZ_smulPoly : dblZ curvePoly (smulPoly n) = curve.ψ (2 * n) := by
  simp_rw [dblZ, smulPoly, negY, fin3_def_ext, curvePoly, baseChange, map, coe_algebraMap_eq_CC]
  rw [← ψc_spec _ n]; congr; convert curve.ωe_spec n using 1; ring

lemma nonsingular_smulField : Nonsingular curveField (smulField n) := by
  simpa only [zsmul_point_eq_smulField, Jacobian.nonsingularLift_iff] using (n • Jacobian.point).nonsingular

lemma dblXYZ_smulField : dblXYZ curveField (smulField n) = smulField (2 * n) := by
  obtain rfl | hn := eq_or_ne n 0
  ·

    rw [mul_zero]
    have h0 : smulField (0 : ℤ) = ![1, 1, 0] := by
      ext i
      fin_cases i <;> simp [smulField, smulPoly, φ_zero, ωe_zero, ψ_zero]
    rw [h0, dblXYZ_of_Z_eq_zero equation_zero rfl]
    simp

  have h2 : ((2 : ℤ) • (n • Jacobian.point)).point =
      ⟦dblXYZ curveField (smulField n)⟧ := by
    rw [two_zsmul, Point.add_point, zsmul_point_eq_smulField, addMap_eq, add_self]
  refine (equiv_iff_eq_of_Z_eq ?_ (ψᵤ_ne_zero <| mul_ne_zero two_ne_zero hn)).mp
    (Quotient.exact ?_)
  · simp only [smulField, smulPoly, fin3_def_ext, Function.comp, ← dblZ_smulPoly, ← map_dblZ]
    rfl
  rw [← h2, ← mul_zsmul]
  exact zsmul_point_eq_smulField

lemma dblXYZ_smulRing : dblXYZ curveRing (smulRing n) = smulRing (2 * n) :=
  (IsFractionRing.injective _ Univ.Field).comp_left <| by
    simp_rw [← map_dblXYZ]; exact dblXYZ_smulField

lemma addZ_smulPoly : addZ (smulPoly m) (smulPoly n) = curve.ψ (n + m) * curve.ψ (n - m) := by
  have hES : IsEllSequence' (WeierstrassCurve.ψ curve) := IsEllSequence'.normEDS
  simp_rw [addZ, smulPoly, φ]; convert (hES n m 1).symm using 1
  · simp only [fin3_def_ext]; ring
  · rw [ψ_one]; ring

lemma ωe_neg_eq_neg_negY : curve.ωe (-n) = -negY curvePoly (smulPoly n) := by

  simp_rw [Affine.ωe_neg' (n := n), negY, smulPoly, fin3_def_ext, curvePoly, baseChange, map,
    coe_algebraMap_eq_CC]
  ring

lemma smulPoly_neg : smulPoly (-n) = (-1 : Poly) • neg curvePoly (smulPoly n) := by
  simp [smulPoly, ωe_neg_eq_neg_negY, neg, smul_fin3, (show Odd 3 by decide).neg_pow]

lemma smulRing_neg : smulRing (-n) = (-1 : Univ.Ring) • neg curveRing (smulRing n) := by
  simp_rw [smulRing, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulField_neg : smulField (-n) = (-1 : Univ.Field) • neg curveField (smulField n) := by
  simp_rw [smulField, smulPoly_neg, Jacobian.comp_smul, ← Jacobian.map_neg, map_neg, map_one]; rfl

lemma smulPoly_zero : smulPoly 0 = ![1, 1, 0] := by simp [smulPoly]
lemma smulField_zero : smulField 0 = ![1, 1, 0] := by simp [smulField, smulPoly_zero, comp_fin3]

lemma addXYZ_smulField :
    addXYZ curveField (smulField m) (smulField n) =
      polyToField (curve.ψ (n - m)) • smulField (n + m) := by
  obtain rfl | h := eq_or_ne m n
  · rw [sub_self, ψ_zero, map_zero, smul_fin3,
      addXYZ_self nonsingular_smulField.1, zero_pow two_ne_zero, zero_pow (by decide)]
    simp_rw [zero_mul]
  obtain rfl | ne_neg := eq_or_ne n (-m)
  · rw [← one_smul (M := Univ.Field) (smulField m), smulField_neg, neg_add_cancel,
      addXYZ_smul, one_mul, neg_one_sq (R := Univ.Field), addXYZ_neg nonsingular_smulField.1,
      one_smul, ← neg_add', ← two_mul, ψ_neg, map_neg, ← dblZ_smulPoly, ← map_dblZ, smulField_zero]
    rfl
  have hne : ¬ smulField m ≈ smulField n := fun heq ↦ zsmul_point_ne h <| by
    rw [Point.ext_iff, zsmul_point_eq_smulField, zsmul_point_eq_smulField]
    exact Quotient.sound heq
  have key : (m • Jacobian.point + n • Jacobian.point).point =
      ⟦addXYZ curveField (smulField m) (smulField n)⟧ := by
    rw [Point.add_point, zsmul_point_eq_smulField, zsmul_point_eq_smulField, addMap_eq,
      add_of_not_equiv hne]
  erw [← equiv_iff_eq_of_Z_eq]
  · exact Quotient.exact (by
      rw [smul_eq _ (ψᵤ_ne_zero <| sub_ne_zero_of_ne h.symm).isUnit,
        ← zsmul_point_eq_smulField, add_comm, add_zsmul, key])
  · conv_rhs => rw [smulField, comp_fin3, smul_fin3, (fin3_def_ext _ _ _).2.2, mul_comm]
    simp_rw [addXYZ, fin3_def_ext, ← map_mul, ← addZ_smulPoly, ← map_addZ]
  · rw [(smul_fin3_ext _ _).2.2]
    apply mul_ne_zero <;> apply ψᵤ_ne_zero <;> omega

lemma addXYZ_smulRing :
    addXYZ curveRing (smulRing m) (smulRing n) =
      AdjoinRoot.mk curve.polynomial (curve.ψ (n - m)) • smulRing (n + m) :=
  (IsFractionRing.injective Univ.Ring Univ.Field).comp_left <| by
    simp_rw [← map_addXYZ, Jacobian.comp_smul]; exact addXYZ_smulField

lemma addXYZ_smulField₁ :
    addXYZ curveField (smulField n) (smulField (n + 1)) = smulField (2 * n + 1) := by
  rw [addXYZ_smulField, add_sub_cancel_left, ψ_one, map_one, one_smul, two_mul, add_comm, add_assoc]

lemma addXYZ_smulRing₁ :
    addXYZ curveRing (smulRing n) (smulRing (n + 1)) = smulRing (2 * n + 1) := by
  rw [addXYZ_smulRing, add_sub_cancel_left, ψ_one, map_one, one_smul, two_mul, add_comm, add_assoc]

end Jacobian

end Univ

variable (x y) in

abbrev smulEval (n : ℤ) : Fin 3 → R := evalEval x y ∘ ![W.φ n, W.ωe n, W.ψ n]

variable {W} (eqn : W.toAffine.Equation x y)

open Univ Jacobian

lemma ringEval_comp_smulRing (n : ℤ) : ringEval eqn ∘ smulRing n = smulEval W x y n := by

  conv_rhs => rw [smulEval, ← W.map_specialize, map_φ, map_ωe, map_ψ, ← coe_mapRingHom,
    ← Jacobian.comp_fin3, ← Function.comp_assoc, ← smulPoly, ← coe_evalEvalRingHom,
    ← RingHom.coe_comp, ← eval₂RingHom_eval₂RingHom]
  rw [smulRing, ← Function.comp_assoc, ← RingHom.coe_comp, ringEval_comp_mk, polyEval]

lemma ringEval_ψ (n : ℤ) :
    ringEval eqn (AdjoinRoot.mk _ <| curve.ψ n) = evalEval x y (W.ψ n) :=
  congr_fun (ringEval_comp_smulRing eqn n) 2

include eqn in
lemma dblXYZ_smulEval (n : ℤ) : dblXYZ W (smulEval W x y n) = smulEval W x y (2 * n) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← dblXYZ_smulRing, ← map_dblXYZ, curveRing_map_ringEval]

include eqn in
lemma addXYZ_smulEval (m n : ℤ) :
    addXYZ W (smulEval W x y m) (smulEval W x y n) =
      evalEval x y (W.ψ (n - m)) • smulEval W x y (n + m) := by

  simp_rw [← ringEval_comp_smulRing eqn, ← ringEval_ψ eqn]
  rw [← Jacobian.comp_smul, ← addXYZ_smulRing, ← map_addXYZ]

  simp_rw [curveRing_map_ringEval]

include eqn in
lemma addXYZ_smulEval₁ (n : ℤ) :
    addXYZ W (smulEval W x y n) (smulEval W x y (n + 1)) = smulEval W x y (2 * n + 1) := by
  simp_rw [← ringEval_comp_smulRing eqn, ← addXYZ_smulRing₁, ← map_addXYZ, curveRing_map_ringEval]

variable {F : Type*} [Field F] (W : WeierstrassCurve F)

open Univ

theorem zsmul_eq_smulEval {x y : F} (h : Affine.Nonsingular W x y) (n : ℤ) :
    (n • Point.fromAffine (Affine.Point.some x y h)).point = ⟦smulEval W x y n⟧ := by

  have add_point_eq : ∀ (P Q : Jacobian.Point W) (P' Q' : Fin 3 → F),
      P.point = ⟦P'⟧ → Q.point = ⟦Q'⟧ → (P + Q).point = ⟦Jacobian.add W P' Q'⟧ := by
    intro P Q P' Q' hP hQ
    rw [Point.add_point, hP, hQ, addMap_eq]
  have two_zsmul_point : ∀ (P : Jacobian.Point W) (P' : Fin 3 → F), P.point = ⟦P'⟧ →
      (2 • P).point = ⟦dblXYZ W P'⟧ := by
    intro P P' hP
    rw [two_smul, add_point_eq P P P' P' hP hP, Jacobian.add_self]
  have add_point_of_ne : ∀ (P Q : Jacobian.Point W) (P' Q' : Fin 3 → F), P.point = ⟦P'⟧ →
      Q.point = ⟦Q'⟧ → P ≠ Q → (P + Q).point = ⟦addXYZ W P' Q'⟧ := by
    intro P Q P' Q' hP hQ ne
    rw [add_point_eq P Q P' Q' hP hQ, Jacobian.add_of_not_equiv fun h' ↦
      ne (Point.ext <| hP.trans <| (Quotient.sound h').trans hQ.symm)]
  induction n using Int.negInduction with
  | nat n =>
    refine n.strong_induction_on fun n ih ↦ ?_
    obtain _|_|n := n
    · rw [Nat.cast_zero, zero_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    · rw [Nat.cast_one, one_smul, smulEval, comp_fin3]; congrm(⟦?_⟧); simp [evalEval]
    obtain ⟨n, rfl|rfl⟩ := n.even_or_odd'
    · rw [add_assoc, ← two_mul, ← left_distrib, Nat.cast_mul, mul_smul, natCast_zsmul,
        two_zsmul_point _ _ (ih _ <| by omega), dblXYZ_smulEval h.1]; rfl
    · rw [show 2 * n + 1 + 1 + 1 = (n + 1) + (n + 1 + 1) by omega, Nat.cast_add, add_smul,
        add_point_of_ne _ _ _ _ (ih _ <| by omega) (ih _ <| by omega), Nat.cast_add (n + 1),
        Nat.cast_one, addXYZ_smulEval₁ h.1, ← add_assoc, two_mul]
      simp_rw [Nat.cast_add]
      rw [ne_comm, ← sub_ne_zero, ← sub_smul, add_sub_cancel_left, Nat.cast_one, one_smul]
      apply Point.fromAffine_some_ne_zero
  | neg hn n =>
    simp_rw [_root_.neg_smul, Point.neg_point, hn, eq_comm]
    refine Quotient.sound ⟨-1, ?_⟩
    simp_rw [← ringEval_comp_smulRing h.1, smulRing_neg, Jacobian.comp_smul, ← Jacobian.map_neg,
      curveRing_map_ringEval, map_neg, map_one]
    rfl

end

end WeierstrassCurve

end PortEllSequenceZSMul

section PortEllSequenceAffineBridge

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve F)

omit [DecidableEq F] in

theorem evalEval_ψ_sq {x y : F} (h : W.toAffine.Equation x y) (n : ℤ) :
    ((W.ψ n).evalEval x y) ^ 2 = (W.ΨSq n).eval x := by
  have h0 : W.toAffine.polynomial.eval₂ (evalRingHom x) y = 0 := by
    rw [eval₂_evalRingHom]; exact h
  let e : W.toAffine.CoordinateRing →+* F := AdjoinRoot.lift (evalRingHom x) y h0
  have he : ∀ p : F[X][Y], e (Affine.CoordinateRing.mk W p) = p.evalEval x y := fun p ↦ by
    show AdjoinRoot.lift (evalRingHom x) y h0 (AdjoinRoot.mk _ p) = _
    rw [AdjoinRoot.lift_mk, eval₂_evalRingHom]
  calc ((W.ψ n).evalEval x y) ^ 2
      = e (Affine.CoordinateRing.mk W (W.ψ n)) ^ 2 := by rw [he]
    _ = e (Affine.CoordinateRing.mk W (W.ψ n) ^ 2) := (map_pow e _ 2).symm
    _ = e (Affine.CoordinateRing.mk W (C (W.ΨSq n))) := by
        rw [Affine.CoordinateRing.mk_ψ, Affine.CoordinateRing.mk_Ψ_sq]
    _ = (C (W.ΨSq n)).evalEval x y := he _
    _ = (W.ΨSq n).eval x := evalEval_C x y _

omit [DecidableEq F] in

theorem evalEval_φ {x y : F} (h : W.toAffine.Equation x y) (n : ℤ) :
    (W.φ n).evalEval x y = (W.Φ n).eval x := by
  obtain ⟨p, hp⟩ := AdjoinRoot.mk_eq_mk.mp (Affine.CoordinateRing.mk_φ W n)
  have h0 : (W.toAffine.polynomial).evalEval x y = 0 := h
  have h1 := congrArg (evalEval x y) hp
  rw [evalEval_sub, evalEval_mul, h0, zero_mul, sub_eq_zero, evalEval_C] at h1
  exact h1

theorem smul_eq_zero_iff_evalEval_ψ {x y : F} (h : W.toAffine.Nonsingular x y) (n : ℤ) :
    n • (Affine.Point.some x y h) = 0 ↔ (W.ψ n).evalEval x y = 0 := by
  have key := zsmul_eq_smulEval (W := W) h n
  have hQns := (n • Jacobian.Point.fromAffine (Affine.Point.some x y h)).nonsingular
  rw [key] at hQns
  calc n • (Affine.Point.some x y h) = 0
      ↔ (Jacobian.Point.toAffineAddEquiv W).symm (n • Affine.Point.some x y h) =
        (Jacobian.Point.toAffineAddEquiv W).symm 0 := (AddEquiv.injective _).eq_iff.symm
    _ ↔ n • Jacobian.Point.fromAffine (Affine.Point.some x y h) = 0 := by
        rw [map_zsmul, map_zero, Jacobian.Point.toAffineAddEquiv_symm_apply]
    _ ↔ (⟦smulEval W x y n⟧ : Jacobian.PointClass F) = ⟦![1, 1, 0]⟧ := by
        rw [Jacobian.Point.ext_iff, key, Jacobian.Point.zero_point]
    _ ↔ (W.ψ n).evalEval x y = 0 := by
        constructor
        · intro heq
          have hz := (Jacobian.Z_eq_zero_of_equiv (Quotient.eq.mp heq)).mpr rfl
          simpa only [smulEval, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons] using hz
        · intro hz
          refine Quotient.eq.mpr (Jacobian.equiv_zero_of_Z_eq_zero
            ((Jacobian.nonsingularLift_iff _).mp hQns) ?_)
          simpa only [smulEval, Function.comp_apply, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons] using hz

end WeierstrassCurve

end PortEllSequenceAffineBridge

/-! ### END pasted: Definitions_Def_WeierstrassCurve_EDSEngine.lean -/

/-! ### BEGIN pasted: Definitions_Def_FLTPrelim_GaloisRep.lean -/
/-
Copyright (c) 2024 Imperial College London FLT project contributors.
Released under Apache 2.0 license.
Adapted from the Imperial College London FLT formalization
(https://github.com/ImperialCollegeLondon/FLT).
-/

set_option autoImplicit false

universe r s v

namespace WeierstrassCurve.Affine.Point

open WeierstrassCurve

variable {R : Type r} {S : Type s} {K : Type v} [CommRing R] [CommRing S] [Field K]
  [DecidableEq K] {W' : Affine R} [Algebra R S] [Algebra R K] [Algebra S K]
  [IsScalarTower R S K]

noncomputable instance instSMulAlgEquiv : SMul (K ≃ₐ[S] K) (W'⁄K).Point :=
  ⟨fun σ P => Point.map σ.toAlgHom P⟩

lemma algEquiv_smul_def (σ : K ≃ₐ[S] K) (P : (W'⁄K).Point) :
    σ • P = Point.map σ.toAlgHom P :=
  rfl

noncomputable instance instDistribMulActionAlgEquiv :
    DistribMulAction (K ≃ₐ[S] K) (W'⁄K).Point where
  one_smul P := by cases P <;> rfl
  mul_smul σ τ P := by cases P <;> rfl
  smul_zero _ := rfl
  smul_add σ P Q := (Point.map σ.toAlgHom).map_add P Q

lemma algEquiv_smul_zsmul (σ : K ≃ₐ[S] K) (m : ℤ) (P : (W'⁄K).Point) :
    σ • (m • P) = m • (σ • P) :=
  (Point.map σ.toAlgHom).map_zsmul m P

lemma smul_mem_torsionBy {n : ℕ} (σ : K ≃ₐ[S] K) {P : (W'⁄K).Point}
    (hP : P ∈ Submodule.torsionBy ℤ (W'⁄K).Point n) :
    σ • P ∈ Submodule.torsionBy ℤ (W'⁄K).Point n := by
  rw [Submodule.mem_torsionBy_iff] at hP ⊢
  rw [← algEquiv_smul_zsmul, hP, smul_zero]

noncomputable instance instSMulTorsionBy (n : ℕ) :
    SMul (K ≃ₐ[S] K) (Submodule.torsionBy ℤ (W'⁄K).Point n) :=
  ⟨fun σ P => ⟨σ • (P : (W'⁄K).Point), smul_mem_torsionBy σ P.property⟩⟩

noncomputable instance instDistribMulActionTorsionBy (n : ℕ) :
    DistribMulAction (K ≃ₐ[S] K) (Submodule.torsionBy ℤ (W'⁄K).Point n) where
  one_smul P := Subtype.ext <| one_smul _ (P : (W'⁄K).Point)
  mul_smul σ τ P := Subtype.ext <| mul_smul σ τ (P : (W'⁄K).Point)
  smul_zero σ := Subtype.ext <| smul_zero (A := (W'⁄K).Point) σ
  smul_add σ P Q := Subtype.ext <| smul_add σ (P : (W'⁄K).Point) (Q : (W'⁄K).Point)

noncomputable instance instModuleZModTorsionBy (n : ℕ) :
    Module (ZMod n) (Submodule.torsionBy ℤ (W'⁄K).Point n) :=
  AddCommGroup.zmodModule fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℤ n x]
    exact Submodule.smul_torsionBy _ x

variable (S) in

def IsGaloisStable {n : ℕ}
    (N : Submodule (ZMod n) (Submodule.torsionBy ℤ (W'⁄K).Point n)) : Prop :=
  ∀ (σ : K ≃ₐ[S] K), ∀ x ∈ N, σ • x ∈ N

variable (S) in

def GaloisRepIsIrreducible (W' : Affine R) (n : ℕ) : Prop :=
  Nontrivial (Submodule.torsionBy ℤ (W'⁄K).Point n) ∧
    ∀ N : Submodule (ZMod n) (Submodule.torsionBy ℤ (W'⁄K).Point n),
      IsGaloisStable S N → N = ⊥ ∨ N = ⊤

end WeierstrassCurve.Affine.Point

noncomputable instance instDecEqAlgebraicClosureRat :
    DecidableEq (AlgebraicClosure ℚ) :=
  Classical.decEq _

/-! ### END pasted: Definitions_Def_FLTPrelim_GaloisRep.lean -/

/-! ### BEGIN pasted: P2M_Sol_S_WeierstrassCurve_card_torsion_of_isAlgClosed.lean -/
namespace P2MW.S_WeierstrassCurve_card_torsion_of_isAlgClosed

section PortTorsionSmulFormulaEngine

namespace Deep

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open scoped WeierstrassCurve.Affine

section Engine

variable {F : Type*} [Field F] [DecidableEq F] (W : WeierstrassCurve.Affine F)

omit [DecidableEq F] in

theorem sub_negY_sq_eq_Ψ₂Sq_eval {x y : F} (e : W.Equation x y) :
    (y - W.negY x y) ^ 2 = (WeierstrassCurve.Ψ₂Sq W).eval x := by
  rw [equation_iff] at e
  simp only [negY, WeierstrassCurve.Ψ₂Sq, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  linear_combination 4 * e

end Engine

end Deep

end PortTorsionSmulFormulaEngine

section PortGenNetIdentities

namespace Deep
namespace Gen

open WeierstrassCurve Polynomial

variable {F K : Type*} [Field F] [Field K] [Algebra F K]
variable (W : WeierstrassCurve F)

theorem ΨSq_eval_eq_zero_of_preΨ {m : ℕ} {x₀ : K}
    (h : ((W.baseChange K).preΨ (m : ℤ)).eval x₀ = 0) :
    ((W.baseChange K).ΨSq m).eval x₀ = 0 := by
  rw [preΨ_ofNat] at h
  rw [ΨSq_ofNat, eval_mul, eval_pow, h, zero_pow two_ne_zero, zero_mul]

variable [IsAlgClosed K] [DecidableEq K]

theorem isCoprime_ΨSq_succ [W.IsElliptic] (n : ℕ) :
    IsCoprime ((W.baseChange K).ΨSq n) ((W.baseChange K).ΨSq (n + 1)) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K)]
  intro x₀
  by_contra hcon
  push Not at hcon
  obtain ⟨hn0, hn1⟩ := hcon
  rw [coe_aeval_eq_eval] at hn0 hn1

  obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root
    (C (1 : K) * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X +
      C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
        (W.baseChange K).a₆)))
    (by rw [Polynomial.degree_quadratic one_ne_zero]; decide)
  have heq : (W.baseChange K).toAffine.Equation x₀ y₀ := by
    rw [Affine.equation_iff]
    simp only [IsRoot.def, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hy₀
    linear_combination hy₀
  have hns : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    (Affine.equation_iff_nonsingular).mp heq

  have hψ0 : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ = 0 := by
    have h2 := evalEval_ψ_sq (W.baseChange K) heq (n : ℤ)
    rw [hn0] at h2
    exact (pow_eq_zero_iff two_ne_zero).mp h2
  have hψ1 : ((W.baseChange K).ψ ((n : ℤ) + 1)).evalEval x₀ y₀ = 0 := by
    have h2 := evalEval_ψ_sq (W.baseChange K) heq ((n : ℤ) + 1)
    rw [hn1] at h2
    exact (pow_eq_zero_iff two_ne_zero).mp h2

  have h0 : (n : ℤ) • (Affine.Point.some x₀ y₀ hns) = 0 :=
    (smul_eq_zero_iff_evalEval_ψ (W.baseChange K) hns (n : ℤ)).mpr hψ0
  have h1 : ((n : ℤ) + 1) • (Affine.Point.some x₀ y₀ hns) = 0 :=
    (smul_eq_zero_iff_evalEval_ψ (W.baseChange K) hns ((n : ℤ) + 1)).mpr hψ1
  have hP : (Affine.Point.some x₀ y₀ hns : (W.baseChange K).toAffine.Point) = 0 := by
    have hsub := sub_smul ((n : ℤ) + 1) (n : ℤ) (Affine.Point.some x₀ y₀ hns)
    rw [h1, h0, sub_zero, add_sub_cancel_left, one_smul] at hsub
    exact hsub
  exact Affine.Point.some_ne_zero hns hP

end Deep.Gen

end PortGenNetIdentities

section PortGenInduction

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open scoped WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

theorem smul_formula_or_zero [W.IsElliptic] {n : ℕ} (_hn : 0 < n) {x₀ y₀ : K}
    (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀) :
    (((W.baseChange K).ΨSq n).eval x₀ ≠ 0 →
      ∃ (x' y' : K) (h' : (W.baseChange K).toAffine.Nonsingular x' y'),
        n • (Point.some x₀ y₀ h : W.toAffine⟮K⟯) = Point.some x' y' h' ∧
          x' * ((W.baseChange K).ΨSq n).eval x₀ = ((W.baseChange K).Φ n).eval x₀) ∧
    (((W.baseChange K).ΨSq n).eval x₀ = 0 →
      n • (Point.some x₀ y₀ h : W.toAffine⟮K⟯) = 0) := by
  have heq : (W.baseChange K).toAffine.Equation x₀ y₀ := h.left
  have hψsq := (W.baseChange K).evalEval_ψ_sq heq (n : ℤ)
  constructor
  ·
    intro hΨ
    have hψ : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ ≠ 0 := by
      intro h0
      exact hΨ (by rw [← hψsq, h0]; exact zero_pow two_ne_zero)
    have key := zsmul_eq_smulEval (W.baseChange K) h (n : ℤ)
    have hVz : smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ≠ 0 := hψ
    have hV := key ▸ ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)).nonsingular
    have hQeq : ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)) =
        Jacobian.Point.mk hV := Jacobian.Point.ext key
    refine ⟨smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 0 /
        smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ^ 2,
      smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 1 /
        smulEval (W.baseChange K) x₀ y₀ (n : ℤ) 2 ^ 3,
      (Jacobian.nonsingular_of_Z_ne_zero hVz).mp hV, ?_, ?_⟩
    · calc n • (Point.some x₀ y₀ h : W.toAffine⟮K⟯)
          = Jacobian.Point.toAffineAddEquiv (W.baseChange K)
            ((n : ℤ) • Jacobian.Point.fromAffine (Point.some x₀ y₀ h)) := by
            rw [map_zsmul, ← Jacobian.Point.toAffineAddEquiv_symm_apply,
              AddEquiv.apply_symm_apply, natCast_zsmul]
        _ = _ := by
            rw [hQeq, Jacobian.Point.toAffineAddEquiv_apply]
            exact Jacobian.Point.toAffineLift_of_Z_ne_zero hVz
    · show ((W.baseChange K).φ (n : ℤ)).evalEval x₀ y₀ /
          ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ ^ 2 *
          ((W.baseChange K).ΨSq (n : ℤ)).eval x₀ =
          ((W.baseChange K).Φ (n : ℤ)).eval x₀
      rw [← hψsq, div_mul_cancel₀ _ (pow_ne_zero 2 hψ),
        (W.baseChange K).evalEval_φ heq]
  ·
    intro hΨ
    have hψ0 : ((W.baseChange K).ψ (n : ℤ)).evalEval x₀ y₀ = 0 :=
      sq_eq_zero_iff.mp (hψsq.trans hΨ)
    rw [← natCast_zsmul]
    exact ((W.baseChange K).smul_eq_zero_iff_evalEval_ψ h (n : ℤ)).mpr hψ0

end Deep.Gen

end PortGenInduction

section PortGenSmulFormula

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open scoped WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

theorem smul_x_eq [W.IsElliptic] {n : ℕ} (hn : 0 < n) {x₀ y₀ : K}
    (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀)
    (hns : ((W.baseChange K).ΨSq n).eval x₀ ≠ 0) :
    ∃ (x' y' : K) (h' : (W.baseChange K).toAffine.Nonsingular x' y'),
      n • (Point.some x₀ y₀ h : W.toAffine⟮K⟯) = Point.some x' y' h' ∧
        x' * ((W.baseChange K).ΨSq n).eval x₀ = ((W.baseChange K).Φ n).eval x₀ :=
  (smul_formula_or_zero W hn h).1 hns

omit [DecidableEq K] in

private lemma eval_ne_of_isCoprime {f g : Polynomial K} (h : IsCoprime f g) {x₀ : K}
    (hf : f.eval x₀ = 0) (hg : g.eval x₀ = 0) : False := by
  obtain ⟨a, b, hab⟩ := h
  have h1 := congrArg (Polynomial.eval x₀) hab
  simp only [eval_add, eval_mul, hf, hg, mul_zero, add_zero, eval_one] at h1
  exact zero_ne_one h1

theorem isCoprime_Φ_ΨSq [IsAlgClosed K] [W.IsElliptic] {n : ℕ} (hn : 0 < n) :
    IsCoprime ((W.baseChange K).Φ n) ((W.baseChange K).ΨSq n) := by
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := K) (K := K)]
  intro x₀
  by_contra hcon
  push Not at hcon
  obtain ⟨hΦ0, hΨ0⟩ := hcon
  rw [coe_aeval_eq_eval] at hΦ0 hΨ0
  have hΦdef : (W.baseChange K).Φ (n : ℤ) =
      X * (W.baseChange K).ΨSq (n : ℤ) -
        (W.baseChange K).preΨ ((n : ℤ) + 1) * (W.baseChange K).preΨ ((n : ℤ) - 1) *
          (if Even (n : ℤ) then 1 else (W.baseChange K).Ψ₂Sq) := rfl
  have h0 : ((W.baseChange K).preΨ ((n : ℤ) + 1)).eval x₀ *
      ((W.baseChange K).preΨ ((n : ℤ) - 1)).eval x₀ *
      (if Even (n : ℤ) then (1 : K) else ((W.baseChange K).Ψ₂Sq).eval x₀) = 0 := by
    have h1 := congrArg (Polynomial.eval x₀) hΦdef
    rw [hΦ0] at h1
    simp only [eval_sub, eval_mul, eval_X, apply_ite (Polynomial.eval x₀), eval_one, hΨ0,
      mul_zero, zero_sub] at h1
    linear_combination h1
  rcases mul_eq_zero.mp h0 with h12 | hG
  · rcases mul_eq_zero.mp h12 with hE | hF
    ·
      have hb : ((W.baseChange K).ΨSq ((n : ℤ) + 1)).eval x₀ = 0 := by
        have h2 := ΨSq_eval_eq_zero_of_preΨ W (m := n + 1) (K := K)
          (by rwa [Nat.cast_add, Nat.cast_one])
        rwa [Nat.cast_add, Nat.cast_one] at h2
      exact eval_ne_of_isCoprime (isCoprime_ΨSq_succ W n) hΨ0 hb
    ·
      have hb : ((W.baseChange K).ΨSq ((n - 1 : ℕ) : ℤ)).eval x₀ = 0 :=
        ΨSq_eval_eq_zero_of_preΨ W (m := n - 1) (K := K)
          (by rwa [Nat.cast_sub hn, Nat.cast_one])
      have hA := isCoprime_ΨSq_succ W (K := K) (n - 1)
      have hc : ((n - 1 : ℕ) : ℤ) + 1 = (n : ℤ) := by omega
      rw [hc] at hA
      exact eval_ne_of_isCoprime hA hb hΨ0
  ·
    by_cases hev : Even (n : ℤ)
    · rw [if_pos hev] at hG
      exact one_ne_zero hG
    · rw [if_neg hev] at hG
      have hnodd : ¬Even n := fun h => hev (by exact_mod_cast h)
      have hb : ((W.baseChange K).ΨSq ((n : ℤ) + 1)).eval x₀ = 0 := by
        have h2 : ((W.baseChange K).ΨSq ((n + 1 : ℕ) : ℤ)).eval x₀ = 0 := by
          rw [ΨSq_ofNat, if_pos (Nat.even_add_one.mpr hnodd), eval_mul, hG, mul_zero]
        rwa [Nat.cast_add, Nat.cast_one] at h2
      exact eval_ne_of_isCoprime (isCoprime_ΨSq_succ W n) hΨ0 hb

theorem smul_eq_zero_of_ΨSq_eval_eq_zero [W.IsElliptic] {n : ℕ} (hn : 0 < n)
    {x₀ y₀ : K} (h : (W.baseChange K).toAffine.Nonsingular x₀ y₀)
    (hz : ((W.baseChange K).ΨSq n).eval x₀ = 0) :
    n • (Point.some x₀ y₀ h : W.toAffine⟮K⟯) = 0 :=
  (smul_formula_or_zero W hn h).2 hz

omit [DecidableEq K] in

theorem ΨSq_odd_eq_sq {n : ℕ} (hodd : Odd n) :
    (W.baseChange K).ΨSq n = ((W.baseChange K).preΨ' n) ^ 2 := by
  rw [ΨSq_ofNat, if_neg (Nat.not_even_iff_odd.mpr hodd), mul_one]

theorem smul_eq_zero_iff_preΨ'_eval [W.IsElliptic] {n : ℕ} (hodd : Odd n)
    (hn : 0 < n) {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) :
    n • (Point.some x y h : W.toAffine⟮K⟯) = 0 ↔
      ((W.baseChange K).preΨ' n).eval x = 0 := by
  constructor
  · intro hsmul
    by_contra hne
    have hns : ((W.baseChange K).ΨSq n).eval x ≠ 0 := by
      rw [ΨSq_odd_eq_sq W hodd, eval_pow]
      exact pow_ne_zero 2 hne
    obtain ⟨x', y', h', heq, -⟩ := smul_x_eq W hn h hns
    rw [hsmul] at heq
    exact Point.some_ne_zero h' heq.symm
  · intro hz
    have hz' : ((W.baseChange K).ΨSq n).eval x = 0 := by
      rw [ΨSq_odd_eq_sq W hodd, eval_pow, hz]
      exact zero_pow two_ne_zero
    exact smul_eq_zero_of_ΨSq_eval_eq_zero W hn h hz'

end Deep.Gen

end PortGenSmulFormula

section PortGenCardViaFibers

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open scoped WeierstrassCurve.Affine

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

def nTorsion (n : ℕ) : AddSubgroup W.toAffine⟮K⟯ where
  carrier := {P | n • P = 0}
  zero_mem' := smul_zero n
  add_mem' {P Q} hP hQ := by
    have hP' : n • P = 0 := hP
    have hQ' : n • Q = 0 := hQ
    show n • (P + Q) = 0
    calc n • (P + Q) = n • P + n • Q := smul_add n P Q
    _ = 0 := by rw [hP', hQ', add_zero]
  neg_mem' {P} hP := by
    have hP' : n • P = 0 := hP
    show n • (-P) = 0
    calc n • (-P) = -(n • P) := smul_neg n P
    _ = 0 := by rw [hP', neg_zero]

theorem squarefree_roots_nodup {R : Type*} [CommRing R] [IsDomain R] {p : R[X]}
    (hsq : Squarefree p) : p.roots.Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a
  rw [count_roots]
  by_contra h
  push Not at h
  have h2 : (X - C a) * (X - C a) ∣ p := by
    calc (X - C a) * (X - C a) = (X - C a) ^ 2 := (sq _).symm
      _ ∣ (X - C a) ^ rootMultiplicity a p := pow_dvd_pow _ h
      _ ∣ p := pow_rootMultiplicity_dvd p a
  exact not_isUnit_X_sub_C a (hsq _ h2)

theorem separable_of_splits_of_squarefree {L : Type*} [Field L] {p : L[X]}
    (hp : p ≠ 0) (hs : p.Splits) (hsq : Squarefree p) : p.Separable :=
  (nodup_roots_iff_of_splits hp hs).mp (squarefree_roots_nodup hsq)

omit [DecidableEq K] in

theorem wronskian_Φ_ΨSq_ne_zero [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    derivative ((W.baseChange K).Φ n) * (W.baseChange K).ΨSq n -
      (W.baseChange K).Φ n * derivative ((W.baseChange K).ΨSq n) ≠ 0 := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain rfl | h2 : n = 1 ∨ 2 ≤ n := by omega
  · simp [Φ_one, ΨSq_one]
  · set E := W.baseChange K with hE
    have hnQ : ((n : ℕ) : K) ≠ 0 := hn
    have hm4 : 4 ≤ n ^ 2 := by nlinarith

    have hFlc : (E.Φ n).coeff (n ^ 2) = 1 := by
      simpa using WeierstrassCurve.coeff_Φ E (n : ℤ)
    have hGlc : (E.ΨSq n).coeff (n ^ 2 - 1) = (n : K) ^ 2 := by
      simpa using WeierstrassCurve.coeff_ΨSq E (n : ℤ)
    have hF'c : (derivative (E.Φ n)).coeff (n ^ 2 - 1) =
        ((n ^ 2 - 1 : ℕ) : K) + 1 := by
      rw [coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ n ^ 2), hFlc, one_mul]
    have hG'c : (derivative (E.ΨSq n)).coeff (n ^ 2 - 2) =
        (n : K) ^ 2 * (((n ^ 2 - 2 : ℕ) : K) + 1) := by
      rw [coeff_derivative, (by omega : n ^ 2 - 2 + 1 = n ^ 2 - 1), hGlc]

    have hFdegle : (E.Φ n).natDegree ≤ n ^ 2 := by
      have h := WeierstrassCurve.natDegree_Φ_le E (n : ℤ)
      rwa [Int.natAbs_natCast] at h
    have hGdegle : (E.ΨSq n).natDegree ≤ n ^ 2 - 1 := by
      have h := WeierstrassCurve.natDegree_ΨSq_le E (n : ℤ)
      rwa [Int.natAbs_natCast] at h
    have hF'le : (derivative (E.Φ n)).natDegree ≤ n ^ 2 - 1 := by
      have h := natDegree_derivative_le (E.Φ (n : ℤ))
      omega
    have hG'le : (derivative (E.ΨSq n)).natDegree ≤ n ^ 2 - 2 := by
      have h := natDegree_derivative_le (E.ΨSq (n : ℤ))
      omega
    intro hzero
    have hco : (derivative (E.Φ n) * E.ΨSq n - E.Φ n * derivative (E.ΨSq n)).coeff
        (2 * n ^ 2 - 2) = 0 := by rw [hzero, coeff_zero]
    have e1 : (derivative (E.Φ n) * E.ΨSq n).coeff (2 * n ^ 2 - 2) =
        (((n ^ 2 - 1 : ℕ) : K) + 1) * (n : K) ^ 2 := by
      rw [(by omega : 2 * n ^ 2 - 2 = (n ^ 2 - 1) + (n ^ 2 - 1)),
        coeff_mul_add_eq_of_natDegree_le hF'le hGdegle, hF'c, hGlc]
    have e2 : (E.Φ n * derivative (E.ΨSq n)).coeff (2 * n ^ 2 - 2) =
        1 * ((n : K) ^ 2 * (((n ^ 2 - 2 : ℕ) : K) + 1)) := by
      rw [(by omega : 2 * n ^ 2 - 2 = n ^ 2 + (n ^ 2 - 2)),
        coeff_mul_add_eq_of_natDegree_le hFdegle hG'le, hFlc, hG'c]
    rw [coeff_sub, e1, e2] at hco
    have c1 : ((n ^ 2 - 1 : ℕ) : K) = (n : K) ^ 2 - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ n ^ 2)]
      ring
    have c2 : ((n ^ 2 - 2 : ℕ) : K) = (n : K) ^ 2 - 2 := by
      push_cast [Nat.cast_sub (by omega : 2 ≤ n ^ 2)]
      ring
    rw [c1, c2] at hco
    exact pow_ne_zero 2 hnQ (by linear_combination hco)

theorem finite_not_squarefree_fiber [IsAlgClosed K] [W.IsElliptic] {n : ℕ}
    (hn : (n : K) ≠ 0) :
    {c : K | ¬ Squarefree
      ((W.baseChange K).Φ n - C c * (W.baseChange K).ΨSq n)}.Finite := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hWr : derivative F' * G - F' * derivative G ≠ 0 := wronskian_Φ_ΨSq_ne_zero W hn
  have hroots : {x : K | (derivative F' * G - F' * derivative G).IsRoot x}.Finite :=
    finite_setOf_isRoot hWr
  refine Set.Finite.subset (hroots.image (fun x => F'.eval x / G.eval x)) ?_
  intro c hc
  rw [Set.mem_setOf_eq] at hc
  unfold Squarefree at hc
  push Not at hc
  obtain ⟨q, hq2, hqu⟩ := hc
  have hqdeg : q.degree ≠ 0 := fun h => hqu (isUnit_iff_degree_eq_zero.mpr h)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hqdeg
  have hdvd : (X - C x) * (X - C x) ∣ F' - C c * G :=
    dvd_trans (mul_dvd_mul (dvd_iff_isRoot.mpr hx) (dvd_iff_isRoot.mpr hx)) hq2
  obtain ⟨r, hr⟩ := hdvd
  have hpx : (F' - C c * G).eval x = 0 := by rw [hr]; simp
  have hp'x : (derivative (F' - C c * G)).eval x = 0 := by
    rw [hr]
    simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
  have hFx : F'.eval x = c * G.eval x := by
    have h := hpx
    simp only [eval_sub, eval_mul, eval_C] at h
    exact sub_eq_zero.mp h
  have hF'x : (derivative F').eval x = c * (derivative G).eval x := by
    have h := hp'x
    rw [derivative_sub, derivative_C_mul] at h
    simp only [eval_sub, eval_mul, eval_C] at h
    exact sub_eq_zero.mp h
  have hGx : G.eval x ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x = 0 := by rw [hFx, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  refine ⟨x, ?_, ?_⟩
  · show (derivative F' * G - F' * derivative G).IsRoot x
    simp only [IsRoot, eval_sub, eval_mul]
    rw [hFx, hF'x]
    ring
  · show F'.eval x / G.eval x = c
    rw [hFx, mul_div_assoc, div_self hGx, mul_one]

section AlgClosed

variable [IsAlgClosed K]

theorem smul_surjective [W.IsElliptic] {n : ℕ} (hodd : Odd n) (hn : (n : K) ≠ 0) :
    Function.Surjective (fun P : W.toAffine⟮K⟯ => n • P) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  intro Q
  rcases Q with _ | ⟨xQ, yQ, hQ⟩
  · refine ⟨0, ?_⟩
    show n • (0 : W.toAffine⟮K⟯) = Point.zero
    rw [nsmul_zero]
    exact Point.zero_def
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ
  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have h1n : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
  set p : K[X] := F' - C xQ * G with hpdef
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le xQ G) ?_
    rw [hFdeg, hGdeg]
    omega
  have hpdegne : p.degree ≠ 0 := by
    have hpos' : 0 < p.natDegree := by rw [hpdeg]; omega
    exact (natDegree_pos_iff_degree_pos.mp hpos').ne'
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hpdegne
  have hpx : p.eval x₀ = 0 := hx₀
  have hroot : F'.eval x₀ = xQ * G.eval x₀ := by
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hpx
    exact hpx
  have hGx : G.eval x₀ ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x₀ = 0 := by rw [hroot, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x₀) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1

  obtain ⟨y₀, hy₀⟩ : ∃ y : K, (W.baseChange K).toAffine.Equation x₀ y := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
      (C 1 * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X
        + C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
            (W.baseChange K).a₆)))
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hy
    linear_combination hy
  have h₀ : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hy₀
  obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h₀ hGx
  rw [← hFdef, ← hGdef] at hx'
  have hx'Q : x' = xQ := by
    rw [hroot] at hx'
    exact mul_right_cancel₀ hGx hx'
  subst hx'Q
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQ.1 rfl with rfl | rfl
  · exact ⟨Point.some x₀ y₀ h₀, hsmul⟩
  · have hnegQ : -(Point.some x' yQ hQ : W.toAffine⟮K⟯) =
        Point.some x' ((W.baseChange K).toAffine.negY x' yQ)
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQ) := Point.neg_some hQ
    have hprev : n • (Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) =
        -(Point.some x' yQ hQ) := by
      rw [hnegQ]
      exact hsmul
    have hsn : n • -(Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) =
        -(n • (Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯)) :=
      neg_nsmul (Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) n
    refine ⟨-(Point.some x₀ y₀ h₀), ?_⟩
    show n • -(Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) = Point.some x' yQ hQ
    rw [hsn, hprev, neg_neg]

theorem card_smul_fiber [W.IsElliptic] {n : ℕ} (hodd : Odd n) (hn : (n : K) ≠ 0)
    (Q : W.toAffine⟮K⟯) :
    Nat.card {P : W.toAffine⟮K⟯ // n • P = Q} = Nat.card (nTorsion W (K := K) n) := by
  obtain ⟨P₀, hP₀⟩ := smul_surjective W hodd hn Q
  have hP₀' : n • P₀ = Q := hP₀
  have e : nTorsion W (K := K) n ≃ {P : W.toAffine⟮K⟯ // n • P = Q} := by
    refine Equiv.subtypeEquiv (Equiv.addRight P₀) fun P => ?_
    show (P ∈ nTorsion W n) ↔ n • (P + P₀) = Q
    have hsa : n • (P + P₀) = n • P + n • P₀ := nsmul_add P P₀ n
    rw [hsa, hP₀']
    constructor
    · intro h
      have h' : n • P = 0 := h
      rw [h', zero_add]
    · intro h
      show n • P = 0
      exact add_right_cancel (h.trans (zero_add Q).symm)
  exact (Nat.card_congr e).symm

private noncomputable def qpoly (x : K) : K[X] :=
  X ^ 2 + (C ((W.baseChange K).a₁ * x + (W.baseChange K).a₃) * X +
    C (-(x ^ 3 + (W.baseChange K).a₂ * x ^ 2 + (W.baseChange K).a₄ * x +
      (W.baseChange K).a₆)))

omit [DecidableEq K] [IsAlgClosed K] in
private lemma degree_qpoly (x : K) : (qpoly W x).degree = 2 := by
  have hlt : (C ((W.baseChange K).a₁ * x + (W.baseChange K).a₃) * X +
      C (-(x ^ 3 + (W.baseChange K).a₂ * x ^ 2 + (W.baseChange K).a₄ * x +
        (W.baseChange K).a₆))).degree < ((X : K[X]) ^ 2).degree := by
    refine lt_of_le_of_lt degree_linear_le ?_
    rw [degree_X_pow]
    exact_mod_cast one_lt_two
  unfold qpoly
  rw [degree_add_eq_left_of_degree_lt hlt, degree_X_pow]
  exact Nat.cast_ofNat

omit [DecidableEq K] [IsAlgClosed K] in
private lemma qpoly_ne_zero (x : K) : qpoly W x ≠ 0 := by
  intro h
  have hd := degree_qpoly W x
  rw [h, degree_zero] at hd
  simp at hd

omit [DecidableEq K] [IsAlgClosed K] in
private lemma isRoot_qpoly_iff (x y : K) :
    (qpoly W x).IsRoot y ↔ (W.baseChange K).toAffine.Equation x y := by
  rw [WeierstrassCurve.Affine.equation_iff]
  unfold qpoly
  simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  constructor <;> intro h <;> linear_combination h

omit [DecidableEq K] in
private lemma exists_equation_y (x : K) :
    ∃ y : K, (W.baseChange K).toAffine.Equation x y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (qpoly W x)
    (by rw [degree_qpoly]; norm_num)
  exact ⟨y, (isRoot_qpoly_iff W x y).mp hy⟩

private noncomputable def coords : W.toAffine⟮K⟯ → K × K
  | .zero => (0, 0)
  | .some x y _ => (x, y)

omit [DecidableEq K] [IsAlgClosed K] in

theorem Ψ₂Sq_ne_zero_of_isElliptic [W.IsElliptic] : (W.baseChange K).Ψ₂Sq ≠ 0 := by
  intro h0
  set E := W.baseChange K with hE
  rw [Ψ₂Sq_eq, Cubic.toPoly_eq_zero_iff] at h0
  have h4 : (4 : K) = 0 := congrArg Cubic.a h0
  have hb₂ : E.b₂ = 0 := congrArg Cubic.b h0
  have hb₆ : E.b₆ = 0 := congrArg Cubic.d h0
  have h2 : (2 : K) = 0 := by
    have h22 : (2 : K) * 2 = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h22 with h | h <;> exact h
  have hΔ : E.Δ = 0 := by
    rw [show E.Δ = -E.b₂ ^ 2 * E.b₈ - 8 * E.b₄ ^ 3 - 27 * E.b₆ ^ 2 +
        9 * E.b₂ * E.b₄ * E.b₆ from rfl]
    linear_combination (-E.b₂ * E.b₈ + 9 * E.b₄ * E.b₆) * hb₂ +
      (-27 * E.b₆) * hb₆ + (-4 * E.b₄ ^ 3) * h2
  exact E.isUnit_Δ.ne_zero hΔ

theorem exists_double_fiber_card [W.IsElliptic] {n : ℕ} (hodd : Odd n)
    (hn : (n : K) ≠ 0) :
    ∃ Q : W.toAffine⟮K⟯,
      Nat.card {P : W.toAffine⟮K⟯ // n • P = Q ∨ n • P = -Q} = 2 * n ^ 2 := by
  classical
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ

  have hB : {c : K | ¬ Squarefree (F' - C c * G)}.Finite := finite_not_squarefree_fiber W hn
  have hΨ₂ne : (W.baseChange K).Ψ₂Sq ≠ 0 := Ψ₂Sq_ne_zero_of_isElliptic W
  have hB' : ((fun x => F'.eval x / G.eval x) ''
      {x : K | (W.baseChange K).Ψ₂Sq.IsRoot x}).Finite :=
    (finite_setOf_isRoot hΨ₂ne).image _
  obtain ⟨c, hc⟩ := (hB.union hB').infinite_compl.nonempty
  rw [Set.mem_compl_iff, Set.mem_union] at hc
  push Not at hc
  obtain ⟨hcB, hcB'⟩ := hc
  have hsqf : Squarefree (F' - C c * G) := not_not.mp hcB

  obtain ⟨yQ, hyQ⟩ := exists_equation_y W c
  have hQns : (W.baseChange K).toAffine.Nonsingular c yQ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hyQ
  refine ⟨Point.some c yQ hQns, ?_⟩
  set p : K[X] := F' - C c * G with hpdef

  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le c G) ?_
    rw [hFdeg, hGdeg]
    have : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
    omega
  have hpco : p.coeff (n ^ 2) = 1 := by
    have hF1 : F'.coeff (n ^ 2) = 1 := by
      have h := WeierstrassCurve.coeff_Φ (W.baseChange K) (n : ℤ)
      rw [Int.natAbs_natCast] at h
      rw [hFdef, h]
    have hG0 : G.coeff (n ^ 2) = 0 := by
      refine coeff_eq_zero_of_natDegree_lt ?_
      rw [hGdeg]
      have : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
      omega
    rw [hpdef, coeff_sub, coeff_C_mul, hF1, hG0, mul_zero, sub_zero]
  have hpne : p ≠ 0 := by
    intro h
    rw [h, coeff_zero] at hpco
    exact zero_ne_one hpco

  have hnodup : p.roots.Nodup := squarefree_roots_nodup hsqf
  have hroots_card : p.roots.toFinset.card = n ^ 2 := by
    rw [Multiset.toFinset_card_of_nodup hnodup,
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hpdeg]

  have key_F : ∀ x : K, p.eval x = 0 → F'.eval x = c * G.eval x := by
    intro x hx
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hx
    exact hx
  have key_G : ∀ x : K, p.eval x = 0 → G.eval x ≠ 0 := by
    intro x hx hG0
    have hF0 : F'.eval x = 0 := by rw [key_F x hx, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  have key_Ψ₂ : ∀ x : K, p.eval x = 0 → (W.baseChange K).Ψ₂Sq.eval x ≠ 0 := by
    intro x hx h2
    refine hcB' ⟨x, h2, ?_⟩
    show F'.eval x / G.eval x = c
    rw [key_F x hx, mul_div_assoc, div_self (key_G x hx), mul_one]

  set R2fin : Finset (K × K) := p.roots.toFinset.biUnion
    (fun x => (qpoly W x).roots.toFinset.image (fun y => (x, y))) with hR2def
  have hmemR2 : ∀ z : K × K, z ∈ R2fin ↔
      p.eval z.1 = 0 ∧ (W.baseChange K).toAffine.Equation z.1 z.2 := by
    intro z
    rw [hR2def, Finset.mem_biUnion]
    constructor
    · rintro ⟨x, hx, hz⟩
      rw [Finset.mem_image] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      rw [Multiset.mem_toFinset, mem_roots hpne] at hx
      rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W x)] at hy
      exact ⟨hx, (isRoot_qpoly_iff W x y).mp hy⟩
    · rintro ⟨h1, h2⟩
      refine ⟨z.1, ?_, ?_⟩
      · rw [Multiset.mem_toFinset, mem_roots hpne]
        exact h1
      · rw [Finset.mem_image]
        exact ⟨z.2, by
          rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W z.1)]
          exact (isRoot_qpoly_iff W z.1 z.2).mpr h2, rfl⟩

  have hfiber2 : ∀ x ∈ p.roots.toFinset,
      ((qpoly W x).roots.toFinset.image (fun y => (x, y))).card = 2 := by
    intro x hx
    rw [Multiset.mem_toFinset, mem_roots hpne] at hx
    obtain ⟨y₀, hy₀⟩ := exists_equation_y W x
    have hny₀ : (W.baseChange K).toAffine.Equation x
        ((W.baseChange K).toAffine.negY x y₀) :=
      (WeierstrassCurve.Affine.equation_neg x y₀).mpr hy₀
    have hyne : y₀ ≠ (W.baseChange K).toAffine.negY x y₀ := by
      intro hy
      refine key_Ψ₂ x hx ?_
      have hsq := sub_negY_sq_eq_Ψ₂Sq_eval ((W.baseChange K).toAffine) hy₀
      rw [← hsq, ← hy, sub_self]
      ring
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.ext_iff.mp hab).2)]
    refine le_antisymm ?_ ?_
    · refine le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) ?_)
      rw [natDegree_eq_of_degree_eq_some (degree_qpoly W x)]
    · have hsub : ({y₀, (W.baseChange K).toAffine.negY x y₀} : Finset K) ⊆
          (qpoly W x).roots.toFinset := by
        intro y hy
        rw [Finset.mem_insert, Finset.mem_singleton] at hy
        rw [Multiset.mem_toFinset, mem_roots (qpoly_ne_zero W x)]
        rcases hy with rfl | rfl
        · exact (isRoot_qpoly_iff W x y).mpr hy₀
        · exact (isRoot_qpoly_iff W x _).mpr hny₀
      calc 2 = ({y₀, (W.baseChange K).toAffine.negY x y₀} : Finset K).card :=
            (Finset.card_pair hyne).symm
        _ ≤ _ := Finset.card_le_card hsub

  have hR2card : R2fin.card = 2 * n ^ 2 := by
    rw [hR2def, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl hfiber2, Finset.sum_const, smul_eq_mul, hroots_card,
        mul_comm]
    · intro x₁ hx₁ x₂ hx₂ hne
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro z hz₁ hz₂
      rw [Finset.mem_image] at hz₁ hz₂
      obtain ⟨y₁, -, rfl⟩ := hz₁
      obtain ⟨y₂, -, hz⟩ := hz₂
      exact hne ((Prod.ext_iff.mp hz).1.symm)

  set Q : W.toAffine⟮K⟯ := Point.some c yQ hQns with hQdef
  have hQ0 : Q ≠ 0 := Point.some_ne_zero hQns
  have hnegQ : -Q = Point.some c ((W.baseChange K).toAffine.negY c yQ)
      ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQns) := Point.neg_some hQns
  have hPne0 : ∀ P : W.toAffine⟮K⟯, (n • P = Q ∨ n • P = -Q) → P ≠ 0 := by
    rintro P hP rfl
    rw [nsmul_zero] at hP
    rcases hP with h | h
    · exact hQ0 h.symm
    · exact hQ0 (neg_eq_zero.mp h.symm)

  have hmaps : Set.MapsTo (coords W) {P : W.toAffine⟮K⟯ | n • P = Q ∨ n • P = -Q}
      ↑R2fin := by
    rintro P hP
    have hP0 : P ≠ 0 := hPne0 P hP
    rcases P with _ | ⟨x, y, h⟩
    · exact absurd Point.zero_def.symm hP0
    · have hP' : n • (Point.some x y h : W.toAffine⟮K⟯) = Q ∨
          n • (Point.some x y h : W.toAffine⟮K⟯) = -Q := hP
      have hGx : G.eval x ≠ 0 := by
        intro hG0
        have hz : n • (Point.some x y h : W.toAffine⟮K⟯) = 0 :=
          smul_eq_zero_of_ΨSq_eval_eq_zero W hpos h hG0
        rw [hz] at hP'
        rcases hP' with h' | h'
        · exact hQ0 h'.symm
        · exact hQ0 (neg_eq_zero.mp h'.symm)
      obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h hGx
      have hx'c : x' = c := by
        rw [hsmul] at hP'
        rcases hP' with h'' | h''
        · rw [hQdef] at h''
          exact (Point.some.inj h'').1
        · rw [hnegQ] at h''
          exact (Point.some.inj h'').1
      have hpx : p.eval x = 0 := by
        rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero, ← hx'c]
        exact hx'.symm
      rw [Finset.mem_coe, hmemR2]
      exact ⟨hpx, h.1⟩
  have hinj : Set.InjOn (coords W) {P : W.toAffine⟮K⟯ | n • P = Q ∨ n • P = -Q} := by
    rintro P₁ hP₁ P₂ hP₂ hco
    rcases P₁ with _ | ⟨x₁, y₁, h₁⟩
    · exact absurd Point.zero_def.symm (hPne0 _ hP₁)
    · rcases P₂ with _ | ⟨x₂, y₂, h₂⟩
      · exact absurd Point.zero_def.symm (hPne0 _ hP₂)
      · simp only [coords] at hco
        obtain ⟨hx, hy⟩ := Prod.ext_iff.mp hco
        subst hx
        subst hy
        rfl
  have hsurj : Set.SurjOn (coords W) {P : W.toAffine⟮K⟯ | n • P = Q ∨ n • P = -Q}
      ↑R2fin := by
    rintro z hz
    rw [Finset.mem_coe, hmemR2] at hz
    obtain ⟨hz1, hz2⟩ := hz
    obtain ⟨x, y⟩ := z
    have h : (W.baseChange K).toAffine.Nonsingular x y :=
      WeierstrassCurve.Affine.equation_iff_nonsingular.mp hz2
    have hGx : G.eval x ≠ 0 := key_G x hz1
    obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h hGx
    have hx'c : x' = c := by
      have hFc := key_F x hz1
      rw [hFc] at hx'
      exact mul_right_cancel₀ hGx hx'
    subst hx'c
    have hy' := WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQns.1 rfl
    refine ⟨Point.some x y h, ?_, rfl⟩
    rcases hy' with rfl | rfl
    · exact Or.inl hsmul
    · refine Or.inr ?_
      rw [hnegQ]
      exact hsmul

  have hbij : Set.BijOn (coords W) {P : W.toAffine⟮K⟯ | n • P = Q ∨ n • P = -Q}
      ↑R2fin := ⟨hmaps, hinj, hsurj⟩
  calc Nat.card {P : W.toAffine⟮K⟯ // n • P = Q ∨ n • P = -Q}
      = Set.ncard {P : W.toAffine⟮K⟯ | n • P = Q ∨ n • P = -Q} :=
        Nat.card_coe_set_eq _
    _ = (coords W '' {P : W.toAffine⟮K⟯ | n • P = Q ∨ n • P = -Q}).ncard :=
        (hbij.injOn.ncard_image).symm
    _ = (↑R2fin : Set (K × K)).ncard := by rw [hbij.image_eq]
    _ = R2fin.card := Set.ncard_coe_finset _
    _ = 2 * n ^ 2 := hR2card

theorem card_nTorsion_odd_fibers [W.IsElliptic] {n : ℕ} (hodd : Odd n)
    (hn : (n : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) n) = n ^ 2 := by
  classical
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨Q, hQ⟩ := exists_double_fiber_card W hodd hn
  by_cases hQQ : Q = -Q
  ·
    exfalso
    simp only [← hQQ, or_self] at hQ
    rw [card_smul_fiber W hodd hn Q] at hQ
    have hfin : Finite (nTorsion W (K := K) n) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hQ]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0)
    have hdvd : 2 ∣ Nat.card (nTorsion W (K := K) n) := by
      rw [hQ]; exact dvd_mul_right 2 _
    have hfact : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card' 2 hdvd
    have hcoe : addOrderOf (g : W.toAffine⟮K⟯) = 2 :=
      (AddSubgroup.addOrderOf_coe g).trans hg
    have hgn : n • (g : W.toAffine⟮K⟯) = 0 := g.2
    have hdvdn : addOrderOf (g : W.toAffine⟮K⟯) ∣ n :=
      addOrderOf_dvd_of_nsmul_eq_zero hgn
    rw [hcoe] at hdvdn
    have hodd' := Nat.odd_iff.mp hodd
    omega
  ·
    have hdisj : Disjoint (fun P : W.toAffine⟮K⟯ => n • P = Q)
        (fun P : W.toAffine⟮K⟯ => n • P = -Q) := by
      rw [Pi.disjoint_iff]
      intro P
      rw [Prop.disjoint_iff]
      rintro ⟨h1, h2⟩
      exact hQQ (h1 ▸ h2)
    have e := subtypeOrEquiv (fun P : W.toAffine⟮K⟯ => n • P = Q)
      (fun P : W.toAffine⟮K⟯ => n • P = -Q) hdisj
    rw [Nat.card_congr e] at hQ
    haveI hfinsum : Finite ({P : W.toAffine⟮K⟯ // n • P = Q} ⊕
        {P : W.toAffine⟮K⟯ // n • P = -Q}) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [hQ]
      exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hn0)
    haveI : Finite {P : W.toAffine⟮K⟯ // n • P = Q} :=
      Finite.of_injective
        (Sum.inl : {P : W.toAffine⟮K⟯ // n • P = Q} →
          {P : W.toAffine⟮K⟯ // n • P = Q} ⊕ {P : W.toAffine⟮K⟯ // n • P = -Q})
        Sum.inl_injective
    haveI : Finite {P : W.toAffine⟮K⟯ // n • P = -Q} :=
      Finite.of_injective
        (Sum.inr : {P : W.toAffine⟮K⟯ // n • P = -Q} →
          {P : W.toAffine⟮K⟯ // n • P = Q} ⊕ {P : W.toAffine⟮K⟯ // n • P = -Q})
        Sum.inr_injective
    rw [Nat.card_sum, card_smul_fiber W hodd hn Q, card_smul_fiber W hodd hn (-Q),
      ← two_mul] at hQ
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hQ

end AlgClosed

end Deep.Gen

end PortGenCardViaFibers

section PortGenCard

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open scoped WeierstrassCurve.Affine

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

theorem mem_nTorsion_two_iff {x y : K} (h : (W.baseChange K).toAffine.Nonsingular x y) :
    (Point.some x y h : W.toAffine⟮K⟯) ∈ nTorsion W 2 ↔
      y = (W.baseChange K).toAffine.negY x y := by
  show 2 • (Point.some x y h : W.toAffine⟮K⟯) = 0 ↔ _
  rw [two_nsmul, add_eq_zero_iff_eq_neg, Point.neg_some, Point.some.injEq]
  simp

end

end Deep.Gen

end PortGenCard

section PortGenCardAll

namespace Deep
namespace Gen

open WeierstrassCurve WeierstrassCurve.Affine Polynomial

open scoped WeierstrassCurve.Affine

noncomputable section

variable {F K : Type*} [Field F] [Field K] [Algebra F K] [DecidableEq K]
variable (W : WeierstrassCurve F)

section AlgClosed

variable [IsAlgClosed K]

theorem smul_surjective_all [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    Function.Surjective (fun P : W.toAffine⟮K⟯ => n • P) := by
  have hpos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  intro Q
  rcases Q with _ | ⟨xQ, yQ, hQ⟩
  · refine ⟨0, ?_⟩
    show n • (0 : W.toAffine⟮K⟯) = Point.zero
    rw [nsmul_zero]
    exact Point.zero_def
  set F' := (W.baseChange K).Φ n with hFdef
  set G := (W.baseChange K).ΨSq n with hGdef
  have hnQ : ((n : ℕ) : K) ≠ 0 := hn
  have hnZ : (((n : ℕ) : ℤ) : K) ≠ 0 := by exact_mod_cast hnQ
  have hFdeg : F'.natDegree = n ^ 2 := by
    have h := WeierstrassCurve.natDegree_Φ (W.baseChange K) (n : ℤ)
    rw [Int.natAbs_natCast] at h
    rw [hFdef, h]
  have hGdeg : G.natDegree = n ^ 2 - 1 := by
    have h := WeierstrassCurve.natDegree_ΨSq (W.baseChange K) hnZ
    rw [Int.natAbs_natCast] at h
    rw [hGdef, h]
  have h1n : 1 ≤ n ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hpos.ne')
  set p : K[X] := F' - C xQ * G with hpdef
  have hpdeg : p.natDegree = n ^ 2 := by
    rw [hpdef]
    rw [natDegree_sub_eq_left_of_natDegree_lt, hFdeg]
    refine lt_of_le_of_lt (natDegree_C_mul_le xQ G) ?_
    rw [hFdeg, hGdeg]
    omega
  have hpdegne : p.degree ≠ 0 := by
    have hpos' : 0 < p.natDegree := by rw [hpdeg]; omega
    exact (natDegree_pos_iff_degree_pos.mp hpos').ne'
  obtain ⟨x₀, hx₀⟩ := IsAlgClosed.exists_root p hpdegne
  have hpx : p.eval x₀ = 0 := hx₀
  have hroot : F'.eval x₀ = xQ * G.eval x₀ := by
    rw [hpdef, eval_sub, eval_mul, eval_C, sub_eq_zero] at hpx
    exact hpx
  have hGx : G.eval x₀ ≠ 0 := by
    intro hG0
    have hF0 : F'.eval x₀ = 0 := by rw [hroot, hG0, mul_zero]
    obtain ⟨a, b, hab⟩ := isCoprime_Φ_ΨSq W (K := K) hpos
    rw [← hFdef, ← hGdef] at hab
    have h1 := congrArg (Polynomial.eval x₀) hab
    rw [eval_add, eval_mul, eval_mul, eval_one, hF0, hG0, mul_zero, mul_zero,
      add_zero] at h1
    exact zero_ne_one h1
  obtain ⟨y₀, hy₀⟩ : ∃ y : K, (W.baseChange K).toAffine.Equation x₀ y := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_root
      (C 1 * X ^ 2 + C ((W.baseChange K).a₁ * x₀ + (W.baseChange K).a₃) * X
        + C (-(x₀ ^ 3 + (W.baseChange K).a₂ * x₀ ^ 2 + (W.baseChange K).a₄ * x₀ +
            (W.baseChange K).a₆)))
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    refine ⟨y, ?_⟩
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X, one_mul] at hy
    linear_combination hy
  have h₀ : (W.baseChange K).toAffine.Nonsingular x₀ y₀ :=
    WeierstrassCurve.Affine.equation_iff_nonsingular.mp hy₀
  obtain ⟨x', y', h', hsmul, hx'⟩ := smul_x_eq W hpos h₀ hGx
  rw [← hFdef, ← hGdef] at hx'
  have hx'Q : x' = xQ := by
    rw [hroot] at hx'
    exact mul_right_cancel₀ hGx hx'
  subst hx'Q
  rcases WeierstrassCurve.Affine.Y_eq_of_X_eq h'.1 hQ.1 rfl with rfl | rfl
  · exact ⟨Point.some x₀ y₀ h₀, hsmul⟩
  · have hnegQ : -(Point.some x' yQ hQ : W.toAffine⟮K⟯) =
        Point.some x' ((W.baseChange K).toAffine.negY x' yQ)
          ((WeierstrassCurve.Affine.nonsingular_neg ..).mpr hQ) := Point.neg_some hQ
    have hprev : n • (Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) =
        -(Point.some x' yQ hQ) := by
      rw [hnegQ]
      exact hsmul
    have hsn : n • -(Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) =
        -(n • (Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯)) :=
      neg_nsmul (Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) n
    refine ⟨-(Point.some x₀ y₀ h₀), ?_⟩
    show n • -(Point.some x₀ y₀ h₀ : W.toAffine⟮K⟯) = Point.some x' yQ hQ
    rw [hsn, hprev, neg_neg]

theorem card_smul_fiber_all [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0)
    (Q : W.toAffine⟮K⟯) :
    Nat.card {P : W.toAffine⟮K⟯ // n • P = Q} = Nat.card (nTorsion W (K := K) n) := by
  obtain ⟨P₀, hP₀⟩ := smul_surjective_all W hn Q
  have hP₀' : n • P₀ = Q := hP₀
  have e : nTorsion W (K := K) n ≃ {P : W.toAffine⟮K⟯ // n • P = Q} := by
    refine Equiv.subtypeEquiv (Equiv.addRight P₀) fun P => ?_
    show (P ∈ nTorsion W n) ↔ n • (P + P₀) = Q
    have hsa : n • (P + P₀) = n • P + n • P₀ := nsmul_add P P₀ n
    rw [hsa, hP₀']
    constructor
    · intro h
      have h' : n • P = 0 := h
      rw [h', zero_add]
    · intro h
      show n • P = 0
      exact add_right_cancel (h.trans (zero_add Q).symm)
  exact (Nat.card_congr e).symm

theorem card_nTorsion_two [W.IsElliptic] (h2 : (2 : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) 2) = 4 := by
  classical
  set E := W.baseChange K with hE

  have ha : E.twoTorsionPolynomial.a ≠ 0 := by
    show (4 : K) ≠ 0
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  have hd : E.twoTorsionPolynomial.discr ≠ 0 :=
    E.twoTorsionPolynomial_discr_ne_zero_of_isElliptic (isUnit_iff_ne_zero.mpr h2)
  have hsplits : (E.twoTorsionPolynomial.toPoly.map (RingHom.id K)).Splits := by
    rw [Polynomial.map_id]; exact IsAlgClosed.splits _
  have hmap : Cubic.map (RingHom.id K) E.twoTorsionPolynomial = E.twoTorsionPolynomial := rfl
  have hcard3 : E.twoTorsionPolynomial.roots.toFinset.card = 3 := by
    have h := Cubic.card_roots_of_discr_ne_zero ha hsplits hd
    rwa [hmap] at h

  have hroot_iff : ∀ x : K, x ∈ E.twoTorsionPolynomial.roots ↔
      4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 :=
    fun x => Cubic.mem_roots_iff (Cubic.ne_zero_of_a_ne_zero ha) x

  set yy : K → K := fun x => -(E.a₁ * x + E.a₃) / 2 with hyy
  have hyneg : ∀ x : K, yy x = E.toAffine.negY x (yy x) := by
    intro x
    simp only [hyy, negY]
    field_simp
    ring

  have hEq : ∀ x : K, 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 →
      E.toAffine.Equation x (yy x) := by
    intro x hx
    rw [equation_iff]
    simp only [hyy]
    simp only [b₂, b₄, b₆] at hx
    field_simp
    linear_combination -hx

  have hEval : ∀ x y : K, E.toAffine.Equation x y → y = E.toAffine.negY x y →
      (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ = 0 ∧ y = yy x) := by
    intro x y heq hy
    rw [equation_iff] at heq
    simp only [negY] at hy
    have hy2 : 2 * y + E.a₁ * x + E.a₃ = 0 := by linear_combination hy
    constructor
    · simp only [b₂, b₄, b₆]
      linear_combination (-4 : K) * heq + (2 * y + E.a₁ * x + E.a₃) * hy2
    · simp only [hyy]
      field_simp
      linear_combination hy2

  have hns : ∀ x ∈ E.twoTorsionPolynomial.roots.toFinset, E.toAffine.Nonsingular x (yy x) :=
    fun x hx =>
      equation_iff_nonsingular.mp (hEq x ((hroot_iff x).mp (Multiset.mem_toFinset.mp hx)))

  set T : Finset (W.toAffine⟮K⟯) :=
    insert 0 ((E.twoTorsionPolynomial.roots.toFinset.attach).image
      fun p => Point.some p.1 (yy p.1) (hns p.1 p.2)) with hT
  have hsetEq : ((nTorsion W (K := K) 2 : AddSubgroup (W.toAffine⟮K⟯)) :
      Set (W.toAffine⟮K⟯)) = ↑T := by
    ext P
    rw [SetLike.mem_coe, Finset.mem_coe, hT, Finset.mem_insert, Finset.mem_image]
    cases P with
    | zero =>
      exact iff_of_true (AddSubgroup.zero_mem _) (Or.inl rfl)
    | @some x y h =>
      rw [mem_nTorsion_two_iff]
      constructor
      · intro hy
        obtain ⟨hx0, hyx⟩ := hEval x y h.left hy
        refine Or.inr ⟨⟨x, Multiset.mem_toFinset.mpr ((hroot_iff x).mpr hx0)⟩,
          Finset.mem_attach _ _, ?_⟩
        simp [hyx.symm]
      · rintro (h0 | ⟨⟨x', hx'⟩, -, hPeq⟩)
        · exact absurd h0 (Point.some_ne_zero h)
        · rw [Point.some.injEq] at hPeq
          obtain ⟨hxx, hyy'⟩ := hPeq
          subst hxx
          rw [← hyy']
          exact hyneg x'
  have hcount : Nat.card (nTorsion W (K := K) 2) =
      ((nTorsion W (K := K) 2 : Set (W.toAffine⟮K⟯))).ncard :=
    Nat.card_coe_set_eq _
  rw [hcount, hsetEq, Set.ncard_coe_finset]
  have h0T : (0 : W.toAffine⟮K⟯) ∉
      (E.twoTorsionPolynomial.roots.toFinset.attach).image
        (fun p => Point.some p.1 (yy p.1) (hns p.1 p.2)) := by
    simp only [Finset.mem_image]
    rintro ⟨p, -, hp⟩
    exact Point.some_ne_zero _ hp
  rw [hT, Finset.card_insert_of_notMem h0T, Finset.card_image_of_injOn, Finset.card_attach,
    hcard3]
  intro p _ q _ hpq
  rw [Point.some.injEq] at hpq
  exact Subtype.ext hpq.left

omit [IsAlgClosed K] in

theorem card_nTorsion_one : Nat.card (nTorsion W (K := K) 1) = 1 := by
  have hbot : nTorsion W (K := K) 1 = ⊥ := by
    ext P
    rw [AddSubgroup.mem_bot]
    show 1 • P = 0 ↔ P = 0
    rw [one_nsmul]
  rw [hbot]
  exact AddSubgroup.card_bot

theorem card_nTorsion_prime [W.IsElliptic] {p : ℕ} (hp : p.Prime) (hn : (p : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) p) = p ^ 2 := by
  rcases hp.eq_two_or_odd' with rfl | hodd
  · rw [card_nTorsion_two W (by exact_mod_cast hn)]
    norm_num
  · exact card_nTorsion_odd_fibers W hodd hn

theorem card_nTorsion_prime_pow [W.IsElliptic] {p : ℕ} (hp : p.Prime)
    (hn : (p : K) ≠ 0) (k : ℕ) :
    Nat.card (nTorsion W (K := K) (p ^ k)) = p ^ (2 * k) := by
  induction k with
  | zero => simpa using card_nTorsion_one W (K := K)
  | succ k ih =>
    have hpk : ((p ^ k : ℕ) : K) ≠ 0 := by push_cast; exact pow_ne_zero _ hn
    have hpfin : Finite (nTorsion W (K := K) p) := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [card_nTorsion_prime W hp hn]
      exact pow_ne_zero 2 hp.pos.ne'
    haveI := Fintype.ofFinite (nTorsion W (K := K) p)
    have hfib : ∀ Q : W.toAffine⟮K⟯, Nat.card {P : W.toAffine⟮K⟯ // p ^ k • P = Q} =
        Nat.card (nTorsion W (K := K) (p ^ k)) := fun Q => card_smul_fiber_all W hpk Q
    haveI hfibfin : ∀ Q : nTorsion W (K := K) p,
        Finite {P : W.toAffine⟮K⟯ // p ^ k • P = (Q : W.toAffine⟮K⟯)} := by
      intro Q
      refine Nat.finite_of_card_ne_zero ?_
      rw [hfib, ih]
      exact pow_ne_zero _ hp.pos.ne'

    have e : nTorsion W (K := K) (p ^ (k + 1)) ≃
        Σ Q : nTorsion W (K := K) p,
          {P : W.toAffine⟮K⟯ // p ^ k • P = (Q : W.toAffine⟮K⟯)} := by
      refine ⟨fun P => ⟨⟨p ^ k • (P : W.toAffine⟮K⟯), ?_⟩, ⟨(P : W.toAffine⟮K⟯), rfl⟩⟩,
        fun x => ⟨x.2.1, ?_⟩, fun P => ?_, fun x => ?_⟩
      · show p • (p ^ k • (P : W.toAffine⟮K⟯)) = 0
        rw [smul_smul, ← pow_succ']
        exact P.2
      · show p ^ (k + 1) • (x.2.1 : W.toAffine⟮K⟯) = 0
        rw [pow_succ', ← smul_smul, x.2.2]
        exact x.1.2
      · exact Subtype.ext rfl
      · obtain ⟨⟨Qv, hQ⟩, ⟨P, hP⟩⟩ := x
        dsimp only at hP
        subst hP
        rfl
    rw [Nat.card_congr e, Nat.card_sigma]
    have hsum : ∀ Q : nTorsion W (K := K) p,
        Nat.card {P : W.toAffine⟮K⟯ // p ^ k • P = (Q : W.toAffine⟮K⟯)} = p ^ (2 * k) :=
      fun Q => (hfib _).trans ih
    rw [Finset.sum_congr rfl (fun Q _ => hsum Q), Finset.sum_const, smul_eq_mul,
      Finset.card_univ, ← Nat.card_eq_fintype_card, card_nTorsion_prime W hp hn,
      ← pow_add]
    congr 1
    omega

end AlgClosed

theorem card_nTorsion_mul_of_coprime {m n : ℕ} (hmn : Nat.Coprime m n) :
    Nat.card (nTorsion W (K := K) (m * n)) =
      Nat.card (nTorsion W (K := K) m) * Nat.card (nTorsion W (K := K) n) := by
  set a : ℤ := Nat.gcdA m n with ha
  set b : ℤ := Nat.gcdB m n with hb
  have hBez : (m : ℤ) * a + (n : ℤ) * b = 1 := by
    have h := Nat.gcd_eq_gcd_ab m n
    rw [hmn.gcd_eq_one] at h
    exact_mod_cast h.symm
  have e : nTorsion W (K := K) (m * n) ≃
      nTorsion W (K := K) m × nTorsion W (K := K) n := by
    refine ⟨fun P => (⟨((n : ℤ) * b) • (P : W.toAffine⟮K⟯), ?_⟩,
        ⟨((m : ℤ) * a) • (P : W.toAffine⟮K⟯), ?_⟩),
      fun x => ⟨(x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯), ?_⟩,
      fun P => ?_, fun x => ?_⟩
    ·
      show m • (((n : ℤ) * b) • (P : W.toAffine⟮K⟯)) = 0
      have hP : ((m : ℤ) * (n : ℤ)) • (P : W.toAffine⟮K⟯) = 0 := by
        have h := P.2
        show _ = _
        rw [show (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) by push_cast; ring,
          natCast_zsmul]
        exact h
      rw [← natCast_zsmul, smul_smul,
        show (m : ℤ) * ((n : ℤ) * b) = b * ((m : ℤ) * (n : ℤ)) by ring,
        ← smul_smul, hP, smul_zero]
    ·
      show n • (((m : ℤ) * a) • (P : W.toAffine⟮K⟯)) = 0
      have hP : ((m : ℤ) * (n : ℤ)) • (P : W.toAffine⟮K⟯) = 0 := by
        have h := P.2
        rw [show (m : ℤ) * (n : ℤ) = ((m * n : ℕ) : ℤ) by push_cast; ring,
          natCast_zsmul]
        exact h
      rw [← natCast_zsmul, smul_smul,
        show (n : ℤ) * ((m : ℤ) * a) = a * ((m : ℤ) * (n : ℤ)) by ring,
        ← smul_smul, hP, smul_zero]
    ·
      show (m * n) • ((x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯)) = 0
      have hx1 : m • (x.1 : W.toAffine⟮K⟯) = 0 := x.1.2
      have hx2 : n • (x.2 : W.toAffine⟮K⟯) = 0 := x.2.2
      rw [smul_add]
      have h1 : (m * n) • (x.1 : W.toAffine⟮K⟯) = 0 := by
        rw [mul_comm, ← smul_smul, hx1, smul_zero]
      have h2 : (m * n) • (x.2 : W.toAffine⟮K⟯) = 0 := by
        rw [← smul_smul, hx2, smul_zero]
      rw [h1, h2, add_zero]
    ·
      apply Subtype.ext
      show ((n : ℤ) * b) • (P : W.toAffine⟮K⟯) + ((m : ℤ) * a) • (P : W.toAffine⟮K⟯) =
        (P : W.toAffine⟮K⟯)
      rw [← add_zsmul, show (n : ℤ) * b + (m : ℤ) * a = 1 by linarith [hBez], one_zsmul]
    ·
      have hm1 : (m : ℤ) • (x.1 : W.toAffine⟮K⟯) = 0 := by
        rw [natCast_zsmul]; exact x.1.2
      have hn2 : (n : ℤ) • (x.2 : W.toAffine⟮K⟯) = 0 := by
        rw [natCast_zsmul]; exact x.2.2
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
      · show ((n : ℤ) * b) • ((x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯)) =
          (x.1 : W.toAffine⟮K⟯)
        rw [smul_add]
        have e2 : ((n : ℤ) * b) • (x.2 : W.toAffine⟮K⟯) = 0 := by
          rw [show (n : ℤ) * b = b * (n : ℤ) by ring, ← smul_smul, hn2, smul_zero]
        have e1 : ((n : ℤ) * b) • (x.1 : W.toAffine⟮K⟯) = (x.1 : W.toAffine⟮K⟯) := by
          rw [show (n : ℤ) * b = 1 - (m : ℤ) * a by linarith [hBez], sub_smul, one_zsmul,
            show (m : ℤ) * a = a * (m : ℤ) by ring, ← smul_smul, hm1, smul_zero, sub_zero]
        rw [e1, e2, add_zero]
      · show ((m : ℤ) * a) • ((x.1 : W.toAffine⟮K⟯) + (x.2 : W.toAffine⟮K⟯)) =
          (x.2 : W.toAffine⟮K⟯)
        rw [smul_add]
        have e1 : ((m : ℤ) * a) • (x.1 : W.toAffine⟮K⟯) = 0 := by
          rw [show (m : ℤ) * a = a * (m : ℤ) by ring, ← smul_smul, hm1, smul_zero]
        have e2 : ((m : ℤ) * a) • (x.2 : W.toAffine⟮K⟯) = (x.2 : W.toAffine⟮K⟯) := by
          rw [show (m : ℤ) * a = 1 - (n : ℤ) * b by linarith [hBez], sub_smul, one_zsmul,
            show (n : ℤ) * b = b * (n : ℤ) by ring, ← smul_smul, hn2, smul_zero, sub_zero]
        rw [e1, e2, zero_add]
  rw [Nat.card_congr e, Nat.card_prod]

theorem card_nTorsion [IsAlgClosed K] [W.IsElliptic] (n : ℕ) (hn : (n : K) ≠ 0) :
    Nat.card (nTorsion W (K := K) n) = n ^ 2 := by
  revert hn
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro hn
    have hpK : (p : K) ≠ 0 := by
      intro h0
      apply hn
      push_cast
      rw [h0]
      exact zero_pow hk.ne'
    rw [card_nTorsion_prime_pow W hp hpK k, ← pow_mul,
      Nat.mul_comm]
  | zero =>
    intro hn
    simp at hn
  | one =>
    intro _
    simpa using card_nTorsion_one W (K := K)
  | coprime a b ha hb hab iha ihb =>
    intro hn
    have haK : (a : K) ≠ 0 := by
      intro h0; apply hn; push_cast; rw [h0, zero_mul]
    have hbK : (b : K) ≠ 0 := by
      intro h0; apply hn; push_cast; rw [h0, mul_zero]
    rw [card_nTorsion_mul_of_coprime W hab, iha haK, ihb hbK, mul_pow]

end

end Deep.Gen

end PortGenCardAll

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem solution {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) : Nat.card (Submodule.torsionBy ℤ (W⁄K).Point n) = n ^ 2 := by
  rw [← Deep.Gen.card_nTorsion W (K := K) n hn]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun P => ?_)
  change P ∈ Submodule.torsionBy ℤ (W⁄K).Point (n : ℤ) ↔ P ∈ Deep.Gen.nTorsion W (K := K) n
  rw [Submodule.mem_torsionBy_iff, natCast_zsmul]
  rfl

/-! ### END pasted: P2M_Sol_S_WeierstrassCurve_card_torsion_of_isAlgClosed.lean -/


/-! ### Bridge to Anthropic FLT's `Theorems/` layer (PORT)
In FLT, `Theorems/Thm_WeierstrassCurve_card_torsion_of_isAlgClosed.lean` states the theorem below and closes it with
`p2m_exact_reverting @P2MW.S_WeierstrassCurve_card_torsion_of_isAlgClosed.solution`; here the statement is copied and
closed by the pasted solution directly (PORT: no `p2m_exact_reverting`, no `attribute [-instance]` lines).
`S_WeierstrassCurve_finrank_torsionBy_of_isAlgClosed` is then pasted verbatim (its body), as `finrank_torsionBy_eq_two_FLT`. -/

end P2MW.S_WeierstrassCurve_card_torsion_of_isAlgClosed -- PORT: the pasted solution file leaves its namespace open

section FLTBridge

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point

theorem WeierstrassCurve.card_torsion_of_isAlgClosed {F : Type*} {K : Type*} [Field F] [Field K] [Algebra F K]
    [IsAlgClosed K] [DecidableEq K] (W : WeierstrassCurve F) [W.IsElliptic] {n : ℕ} (hn : (n : K) ≠ 0) :
    Nat.card (Submodule.torsionBy ℤ (W⁄K).Point n) = n ^ 2 :=
  P2MW.S_WeierstrassCurve_card_torsion_of_isAlgClosed.solution W hn -- PORT: was `p2m_exact_reverting @...solution`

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

/-! ## Wiring (2026-10-31): Galois images → Dickson's list
Any 2-dimensional mod-`ℓ` representation `ρ : G →* GL₂(𝔽_ℓ)` (e.g. Galois acting on `E[ℓ]` once a basis is fixed —
Anthropic FLT `Def_FLTPrelim_GaloisRep`, which compiles verbatim at this pin) has a special projective image
`PSL₂`-subgroup, and Dickson's classification places it in the Platonic ladder: elementary abelian, cyclic, dihedral,
`A₄`, `S₄`, `A₅`, Borel-type, or a subfield `PSL₂`/`PGL₂`. -/

namespace RH.Wiring
open Matrix

/-- The special projective image of `ρ`: the image of `ρ`, intersected with `SL₂`, pushed to `PSL₂`. -/
def specialProjImage {G : Type*} [Group G] {p : ℕ} (ρ : G →* GL (Fin 2) (ZMod p)) :
    Subgroup (ProjectiveSpecialLinearGroup (Fin 2) (ZMod p)) :=
  (ρ.range.comap (Matrix.SpecialLinearGroup.toGL)).map (QuotientGroup.mk' _)

/-- **Dickson for Galois images (odd `ℓ`).** The special projective image of a 2-dimensional mod-`ℓ` representation is
solvable, all of `PSL₂(𝔽_ℓ)`, or `A₅` (the icosahedral rung, possible only when `ℓ = 5` or `5 ∣ ℓ² − 1`). -/
theorem specialProjImage_cases {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (ρ : G →* GL (Fin 2) (ZMod p)) :
    Group.IsSolvable (specialProjImage ρ) ∨ specialProjImage ρ = ⊤ ∨
      (Nonempty (specialProjImage ρ ≃* alternatingGroup (Fin 5)) ∧ (p = 5 ∨ 5 ∣ p ^ 2 - 1)) :=
  CFSG.Quasithin.Dickson.dickson_prime_cases hp2 _

/-- The full ladder: the special projective image of `ρ` is one of Dickson's nine types (the proof term; its type is the verbatim Dickson disjunction at `F = 𝔽_ℓ`, `f = 1`). -/
def specialProjImage_dickson {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (ρ : G →* GL (Fin 2) (ZMod p)) :=
  CFSG.Glauberman.Dickson.huppert_II_8_27_dickson_psl2_subgroup_classification
    (F := ZMod p) (p := p) (f := 1) (by rw [Nat.card_zmod, pow_one]) (specialProjImage ρ)

end RH.Wiring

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

/-- The `ℓ`-torsion `E[ℓ](K)` of `W` over `K`, with FLT's `𝔽_ℓ`-module structure. -/
abbrev EllTors (W : WeierstrassCurve F) (K : Type*) [Field K] [DecidableEq K] [Algebra F K] (ℓ : ℕ) :=
  Submodule.torsionBy ℤ (W⁄K).Point ℓ

variable (W : WeierstrassCurve F) (ℓ : ℕ)

/-- `σ ∈ Aut(K/F)` acts on `E[ℓ]` `𝔽_ℓ`-linearly (it is additive, and `𝔽_ℓ`-linearity of an additive map is automatic). -/
noncomputable def galoisLin (σ : K ≃ₐ[F] K) : EllTors W K ℓ →ₗ[ZMod ℓ] EllTors W K ℓ :=
  AddMonoidHom.toZModLinearMap ℓ (DistribSMul.toAddMonoidHom (EllTors W K ℓ) σ)

@[simp] theorem galoisLin_apply (σ : K ≃ₐ[F] K) (x : EllTors W K ℓ) : galoisLin W ℓ σ x = σ • x := rfl

/-- The Galois action on `E[ℓ]` as a monoid hom into `𝔽_ℓ`-linear endomorphisms. -/
noncomputable def galoisEnd : (K ≃ₐ[F] K) →* Module.End (ZMod ℓ) (EllTors W K ℓ) where
  toFun := galoisLin W ℓ
  map_one' := by ext x; simp
  map_mul' σ τ := by ext x; simp [mul_smul]

/-- **The mod-`ℓ` Galois representation of `W` in a chosen `𝔽_ℓ`-basis `b` of `E[ℓ]`.** -/
noncomputable def torsionGaloisRep (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) :
    (K ≃ₐ[F] K) →* GL (Fin 2) (ZMod ℓ) :=
  ((LinearMap.toMatrixAlgEquiv b : Module.End (ZMod ℓ) (EllTors W K ℓ) ≃ₐ[ZMod ℓ] Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :
      Module.End (ZMod ℓ) (EllTors W K ℓ) →* Matrix (Fin 2) (Fin 2) (ZMod ℓ)).comp (galoisEnd W ℓ) |>.toHomUnits

/-- The matrix of `ρ σ` is the matrix of `x ↦ σ • x` in the basis `b`. -/
theorem torsionGaloisRep_val (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) (σ : K ≃ₐ[F] K) :
    ((torsionGaloisRep W ℓ b σ : GL (Fin 2) (ZMod ℓ)) : Matrix (Fin 2) (Fin 2) (ZMod ℓ)) =
      LinearMap.toMatrix b b (galoisLin W ℓ σ) := rfl

/-- Coordinates: `ρ σ` acts on coordinate vectors of `E[ℓ]` as `σ` acts on points. -/
theorem torsionGaloisRep_mulVec (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) (σ : K ≃ₐ[F] K)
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
theorem finrank_torsion_eq_two (hℓ : (ℓ : K) ≠ 0) : Module.finrank (ZMod ℓ) (EllTors W K ℓ) = 2 :=
  WeierstrassCurve.finrank_torsionBy_eq_two_FLT W hℓ

/-- A chosen `𝔽_ℓ`-basis of `E[ℓ]`. -/
noncomputable def torsionBasis (hℓ : (ℓ : K) ≠ 0) : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ) :=
  haveI : Module.Finite (ZMod ℓ) (EllTors W K ℓ) :=
    Module.finite_of_finrank_pos (by rw [finrank_torsion_eq_two W ℓ hℓ]; norm_num)
  Module.finBasisOfFinrankEq (ZMod ℓ) (EllTors W K ℓ) (finrank_torsion_eq_two W ℓ hℓ)

/-- **The mod-`ℓ` Galois representation** `Aut(K/F) →* GL₂(𝔽_ℓ)` of an elliptic curve `W` over `F`, `K ⊇ F`
algebraically closed with `ℓ ≠ 0` in `K`. -/
noncomputable def galoisRep (hℓ : (ℓ : K) ≠ 0) : (K ≃ₐ[F] K) →* GL (Fin 2) (ZMod ℓ) :=
  torsionGaloisRep W ℓ (torsionBasis W ℓ hℓ)

end Rank2


section Over

variable {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K] [IsAlgClosed K]
  (W : WeierstrassCurve F) [W.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Dickson for Galois images (odd `ℓ`), for a chosen basis.** The special projective image of the mod-`ℓ`
representation on `E[ℓ]` is solvable, all of `PSL₂(𝔽_ℓ)`, or `A₅` (only if `ℓ = 5` or `5 ∣ ℓ² − 1`). -/
theorem galoisImage_cases (hℓ2 : ℓ ≠ 2) (hℓ : (ℓ : K) ≠ 0) :
    Group.IsSolvable (specialProjImage (galoisRep W ℓ hℓ)) ∨ specialProjImage (galoisRep W ℓ hℓ) = ⊤ ∨
      (Nonempty (specialProjImage (galoisRep W ℓ hℓ) ≃* alternatingGroup (Fin 5)) ∧ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1)) :=
  specialProjImage_cases hℓ2 (galoisRep W ℓ hℓ)

/-- The same for any `𝔽_ℓ`-basis `b` of `E[ℓ]` (no algebraic-closure or characteristic hypothesis needed:
the basis is the hypothesis). -/
theorem galoisImage_cases_of_basis (hℓ2 : ℓ ≠ 2) (b : Module.Basis (Fin 2) (ZMod ℓ) (EllTors W K ℓ)) :
    Group.IsSolvable (specialProjImage (torsionGaloisRep W ℓ b)) ∨ specialProjImage (torsionGaloisRep W ℓ b) = ⊤ ∨
      (Nonempty (specialProjImage (torsionGaloisRep W ℓ b) ≃* alternatingGroup (Fin 5)) ∧
        (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1)) :=
  specialProjImage_cases hℓ2 (torsionGaloisRep W ℓ b)

/-- The full nine-type Dickson ladder for the Galois image (the proof term; its type is the verbatim Dickson
disjunction at `F = 𝔽_ℓ`, `f = 1`). -/
noncomputable def galoisImage_dickson (hℓ : (ℓ : K) ≠ 0) := specialProjImage_dickson (galoisRep W ℓ hℓ)

end Over

section OverQ

/-- The mod-`ℓ` Galois representation `Gal(ℚ̄/ℚ) →* GL₂(𝔽_ℓ)` of an elliptic curve over `ℚ` (basis chosen). -/
noncomputable def galoisRepQ (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] :
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) (ZMod ℓ) :=
  galoisRep (K := AlgebraicClosure ℚ) E ℓ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

/-- **Dickson for `Gal(ℚ̄/ℚ)` acting on `E[ℓ]`, `ℓ` odd.** -/
theorem galoisImage_cases_Q (E : WeierstrassCurve ℚ) [E.IsElliptic] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ2 : ℓ ≠ 2) :
    Group.IsSolvable (specialProjImage (galoisRepQ E ℓ)) ∨ specialProjImage (galoisRepQ E ℓ) = ⊤ ∨
      (Nonempty (specialProjImage (galoisRepQ E ℓ) ≃* alternatingGroup (Fin 5)) ∧ (ℓ = 5 ∨ 5 ∣ ℓ ^ 2 - 1)) :=
  specialProjImage_cases hℓ2 (galoisRepQ E ℓ)

end OverQ

end RH.Wiring

/-
Axiom lines (checked 2026-10-31 with `timeout 1800 lake env lean` on this file, ~4 min, 0 errors; all
`[propext, Classical.choice, Quot.sound]`):
#print axioms WeierstrassCurve.card_torsion_of_isAlgClosed       -- [propext, Classical.choice, Quot.sound]
#print axioms WeierstrassCurve.finrank_torsionBy_eq_two_FLT      -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionGaloisRep                         -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionGaloisRep_val                     -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionGaloisRep_mulVec                  -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.finrank_torsion_eq_two                   -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.torsionBasis                             -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisRep                                -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.specialProjImage_cases                   -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.specialProjImage_dickson                 -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_cases                        -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_cases_of_basis               -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_dickson                      -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisRepQ                               -- [propext, Classical.choice, Quot.sound]
#print axioms RH.Wiring.galoisImage_cases_Q                      -- [propext, Classical.choice, Quot.sound]
-/
