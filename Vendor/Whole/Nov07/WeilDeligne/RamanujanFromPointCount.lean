-- MOVED from intake/raw/plans_2026-11-07/weil_deligne/RamanujanFromPointCount.lean@b7e95cc6c (whole file, raw).
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums
/-! ## Test (rh-lean, 2026-11-07): Ramanujan for the Brandt cusp eigenvalues from the Weil conjectures and one point count.
No Tate realization `ρ`, no embedding `φ`, no `Pic⁰`, no Weil pairing. Laid out after the Stacks copy (`layout.sh` rules).
Cited, taken as hypotheses:
* `hW`: AxiomMath/Weil @ 27cdb20 `weil_conjectures`, statement verbatim (for `X`, the curve `X₀(q)` over `𝔽_ℓ`).
* `hLef` (rh-lean's wording): for every `m ≥ 1` an extension `E` of degree `m` with
  `#X(E) = 1 + ℓ^m - ∑_k (α k ^ m + β k ^ m)`, where `α k + β k` runs over the cusp eigenvalues of the Brandt matrix
  `B_ℓ(q)` (Eichler–Shimura's point count of `X₀(q) mod ℓ` through the Brandt module).
Used, compiled: Deligne's Lemme 1.5.2 (`Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg`).
Not part of the build. -/

open CategoryTheory AlgebraicGeometry Filter

namespace RHIntake.PointCount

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

/-- Every cusp eigenvalue `α k + β k` of `B_ℓ(q)` has absolute value at most `2 √ℓ`, and `‖α k‖, ‖β k‖ ≤ √ℓ`. -/
theorem test_ramanujan_of_pointCount (hW : WeilConjecturesStatement) {ℓ : ℕ}
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom] {κ : Type} [Fintype κ] (α β : κ → ℂ)
    (hLef : ∀ m : ℕ, 0 < m → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = m ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 + (ℓ : ℂ) ^ m - ∑ k, (α k ^ m + β k ^ m)) (k : κ) :
    ‖α k‖ ≤ Real.sqrt ℓ ∧ ‖β k‖ ≤ Real.sqrt ℓ ∧ ‖α k + β k‖ ≤ 2 * Real.sqrt ℓ := by
  classical
  obtain ⟨A, hA0, hA, hcount⟩ := hW F X 1
  have hA1 : ∀ x ∈ A 1, ‖x‖ = Real.sqrt ℓ := fun x hx => by
    simpa [hF] using ((hA 1 (by norm_num)).2.2 x hx).2
  have hA2 : A 2 = {(ℓ : ℂ)} := by
    have := (hA 0 (by norm_num)).1
    simpa [hA0, hF] using this
  have hsumA : ∀ n : ℕ, ((A 1).map (· ^ n)).sum = ∑ x : (A 1), (x : ℂ) ^ n := fun n => by
    rw [Finset.sum_eq_multiset_sum]
    exact (congrArg Multiset.sum (Multiset.map_univ (A 1) (· ^ n))).symm
  have hps : ∀ m : ℕ, 0 < m → ∑ k, (α k ^ m + β k ^ m) = ((A 1).map (· ^ m)).sum := by
    intro m hm
    obtain ⟨E, _, _, _, hdeg, hE⟩ := hLef m hm
    have h2 := hcount E
    rw [hdeg] at h2
    have hIic : (Finset.Iic (2 * 1) : Finset ℕ) = {0, 1, 2} := by decide
    rw [hIic, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, hA0, hA2] at h2
    have h3 : (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 - ((A 1).map (· ^ m)).sum + (ℓ : ℂ) ^ m := by
      rw [h2]; push_cast; simp; ring
    rw [h3] at hE
    linear_combination hE
  have h' : ∀ᶠ n : ℕ in atTop,
      0 ≤ (∑ x : (A 1), (x : ℂ) ^ n - ∑ j : κ ⊕ κ, (Sum.elim α β j) ^ n).re := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib, hps n hn, hsumA]
    simp
  have hb := fun j => Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg
    (a := fun x : (A 1) => (x : ℂ)) (Real.sqrt_nonneg _) (fun x => (hA1 x (Multiset.coe_mem)).le) h' j
  have h1 : ‖α k‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inl k)
  have h2 : ‖β k‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inr k)
  exact ⟨h1, h2, (norm_add_le _ _).trans (by linarith)⟩

end RHIntake.PointCount

#print axioms RHIntake.PointCount.test_ramanujan_of_pointCount
