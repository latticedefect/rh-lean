-- VENDORED from intake/raw/plans_2026-11-07/weil_deligne/ESWeilFromWeil.lean@9b2d499f (whole file, sealed as it is; source sha256 4f12748424d996195d56dc0f18250a838db1adf794c945724df306aac07b39d2): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Theorems.Thm_RH_EsTower_ESWeilDatum_hecke_eigenvalue_bound
/-! ## Test (rh-lean, 2026-11-07): AxiomMath's Weil conjectures fill the `weil` field of `RH.EsTower.ESWeilDatum`.
Cited: AxiomMath/Weil @ 27cdb20, `Weil/LeanEval/WeilConjectures.lean`,
`LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures` (proved there on the standard axioms; Freitag–Kiehl;
Deligne, Weil II). Here its statement is taken verbatim as the hypothesis `hW`. Not part of the build. -/

open CategoryTheory AlgebraicGeometry

namespace RHIntake.WeilDeligne

/-- The statement of AxiomMath/Weil's `weil_conjectures`, verbatim (universe-fixed to `Type`). -/
def WeilConjecturesStatement : Prop :=
  ∀ (F : Type) [Finite F] [Field F]
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom],
    ∃ A : ℕ → Multiset ℂ, A 0 = {1} ∧
      (∀ i ≤ 2 * d, A (2 * d - i) = (A i).map (Nat.card F ^ d / · : ℂ → ℂ) ∧
        (∀ φ : ℂ ≃+* ℂ, (A i).map φ = A i) ∧
        ∀ α ∈ A i, IsIntegral ℤ α ∧ ‖α‖ = √(Nat.card F ^ i)) ∧
      ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E],
        Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) =
        ∑ i ∈ Finset.Iic (2 * d), (-1) ^ i * ((A i).map (· ^ Module.finrank F E)).sum

/-- **Weil fills the `weil` field.** For a smooth proper geometrically irreducible curve `X` over a field with `ℓ`
elements, AxiomMath's theorem gives the Frobenius multiset `A 1`. Any `Fr, Ver` on a finite-dimensional `V` with
`Fr Ver = Ver Fr = ℓ` and the eigenvalues of `Fr` in `A 1` (the identification of `V` with `H¹` — for `J₀(q) mod ℓ`,
the Tate module) is then an `ESWeilDatum ℓ`, and our sealed `hecke_eigenvalue_bound` gives Ramanujan for
`T = Fr + Ver`: every eigenvalue is real of absolute value at most `2 √ℓ`. -/
theorem test_ramanujan_of_weil (hW : WeilConjecturesStatement) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] :
    ∃ A : ℕ → Multiset ℂ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (Fr Ver : Module.End ℂ V), Fr * Ver = (ℓ : Module.End ℂ V) → Ver * Fr = (ℓ : Module.End ℂ V) →
      (∀ α : ℂ, Module.End.HasEigenvalue Fr α → α ∈ A 1) →
      ∀ a : ℂ, Module.End.HasEigenvalue (Fr + Ver) a → a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ := by
  obtain ⟨A, -, hA, -⟩ := hW F X 1
  refine ⟨A, fun V _ _ _ Fr Ver hFV hVF hsub a ha => ?_⟩
  have hweil : ∀ α : ℂ, Module.End.HasEigenvalue Fr α → ‖α‖ = Real.sqrt ℓ := by
    intro α hα
    have := ((hA 1 (by norm_num)).2.2 α (hsub α hα)).2
    simpa [hF] using this
  let D : RH.EsTower.ESWeilDatum ℓ :=
    { V := V, Fr := Fr, Ver := Ver, Fr_Ver := hFV, Ver_Fr := hVF, T := Fr + Ver, T_eq := rfl, weil := hweil }
  exact RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound D hℓ a ha

end RHIntake.WeilDeligne

#print axioms RHIntake.WeilDeligne.test_ramanujan_of_weil
