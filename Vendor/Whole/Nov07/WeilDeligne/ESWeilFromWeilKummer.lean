-- MOVED from intake/raw/plans_2026-11-07/weil_deligne/ESWeilFromWeilKummer.lean@b7e95cc6c (whole file, raw).
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import Theorems.Thm_RH_EsTower_ESWeilDatum_hecke_eigenvalue_bound
import Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums
/-! ## Test (rh-lean, 2026-11-07): the `weil` field of `RH.EsTower.ESWeilDatum` derived, not assumed.
Cited, taken as hypotheses:
* `hW`: AxiomMath/Weil @ 27cdb20 `LeanEval.AlgebraicGeometry.WeilConjectures.weil_conjectures`, statement verbatim.
* `hLef`: the Lefschetz count on the Tate module `V` (rh-lean's wording): for every `m ≥ 1` an extension `E` of degree
  `m` with `#X(E) = 1 + ℓ^m - ∑ λ^m` over the roots `λ` of the characteristic polynomial of `Fr` on `V`. In AxiomMath/Weil
  this rests on the Kummer sequence `Stacks.Kummer.exact_globalUnits_sheafH_rootsOfUnity_picard_of_smoothCurve`
  (`H¹(X, μ_n) → Pic X →ⁿ Pic X`, so `H¹(X_k̄, μ_n) ≅ Pic[n]`) and the Grothendieck trace formula.
* `hdual`: the Weil pairing on `V`: the roots are stable under `λ ↦ ℓ / λ`.
Used, compiled: AxiomMath/Stacks @ 012108f `Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg`
(Deligne, Weil II, Lemme 1.5.2). Not part of the build. -/

open CategoryTheory AlgebraicGeometry Polynomial Filter

namespace RHIntake.WeilKummer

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

theorem sum_map_pow_eq (C : Multiset ℂ) (n : ℕ) : (C.map (· ^ n)).sum = ∑ x : C, (x : ℂ) ^ n := by
  classical
  rw [Finset.sum_eq_multiset_sum]
  exact (congrArg Multiset.sum (Multiset.map_univ C (· ^ n))).symm

/-- From the Weil conjectures, the Lefschetz count on `V` and the Weil pairing, the eigenvalues of `Fr` all have
absolute value `√ℓ` (Deligne's Lemme 1.5.2 for the upper bound, the pairing for the lower), so `V, Fr, Ver` is an
`ESWeilDatum ℓ` and the sealed `hecke_eigenvalue_bound` gives Ramanujan for `T = Fr + Ver`. -/
theorem test_ramanujan_of_weil_kummer (hW : WeilConjecturesStatement) {ℓ : ℕ} (hℓ : 0 < ℓ)
    (F : Type) [Finite F] [Field F] (hF : Nat.card F = ℓ)
    (X : Over (Spec (.of F))) [GeometricallyIrreducible X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 X.hom]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (Fr Ver : Module.End ℂ V) (hFV : Fr * Ver = (ℓ : Module.End ℂ V)) (hVF : Ver * Fr = (ℓ : Module.End ℂ V))
    (hLef : ∀ m : ℕ, 0 < m → ∃ (E : Type) (_ : Field E) (_ : Algebra F E) (_ : FiniteDimensional F E),
      Module.finrank F E = m ∧
      (Nat.card (Over.mk (Spec.map <| CommRingCat.ofHom <| algebraMap F E) ⟶ X) : ℂ) =
        1 + (ℓ : ℂ) ^ m - (((LinearMap.charpoly Fr).roots).map (· ^ m)).sum)
    (hdual : ((LinearMap.charpoly Fr).roots).map (fun z => (ℓ : ℂ) / z) = (LinearMap.charpoly Fr).roots) :
    ∀ a : ℂ, Module.End.HasEigenvalue (Fr + Ver) a → a.im = 0 ∧ |a.re| ≤ 2 * Real.sqrt ℓ := by
  classical
  obtain ⟨A, hA0, hA, hcount⟩ := hW F X 1
  set e := (LinearMap.charpoly Fr).roots with he
  have hsq : (0 : ℝ) ≤ Real.sqrt ℓ := Real.sqrt_nonneg _
  have hA1 : ∀ x ∈ A 1, ‖x‖ = Real.sqrt ℓ := fun x hx => by
    simpa [hF] using ((hA 1 (by norm_num)).2.2 x hx).2
  have hA2 : A 2 = {(ℓ : ℂ)} := by
    have := (hA 0 (by norm_num)).1
    simpa [hA0, hF] using this
  have hps : ∀ m : ℕ, 0 < m → (e.map (· ^ m)).sum = ((A 1).map (· ^ m)).sum := by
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
  have hle : ∀ z ∈ e, ‖z‖ ≤ Real.sqrt ℓ := by
    intro z hz
    have key := Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg
      (a := fun x : (A 1) => (x : ℂ)) (b := fun y : e => (y : ℂ)) hsq
      (fun x => (hA1 x (Multiset.coe_mem)).le) (by
        filter_upwards [eventually_gt_atTop 0] with n hn
        rw [← sum_map_pow_eq, ← sum_map_pow_eq, hps n hn, sub_self, Complex.zero_re])
      ⟨z, ⟨0, Multiset.count_pos.mpr hz⟩⟩
    simpa using key
  have hweil : ∀ α : ℂ, Module.End.HasEigenvalue Fr α → ‖α‖ = Real.sqrt ℓ := by
    intro α hα
    have hαe : α ∈ e := by
      rw [he, Polynomial.mem_roots (LinearMap.charpoly_monic Fr).ne_zero]
      exact (Module.End.hasEigenvalue_iff_isRoot_charpoly Fr α).1 hα
    have hα0 : α ≠ 0 := by
      rintro rfl
      obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
      have h1 : Fr v = 0 := by simpa using hv.apply_eq_smul
      have h2 : (Ver * Fr) v = (ℓ : ℂ) • v := by rw [hVF]; simp [Nat.cast_smul_eq_nsmul]
      rw [Module.End.mul_apply, h1, map_zero] at h2
      have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
      exact hv.2 (smul_eq_zero.1 h2.symm |>.resolve_left this)
    have hinv : (ℓ : ℂ) / α ∈ e := by rw [← hdual]; exact Multiset.mem_map_of_mem _ hαe
    have hup := hle α hαe
    have hlo := hle _ hinv
    have hnα : 0 < ‖α‖ := norm_pos_iff.2 hα0
    rw [norm_div, Complex.norm_natCast] at hlo
    have hs : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (Nat.cast_nonneg _)
    have : Real.sqrt ℓ ≤ ‖α‖ := by
      rw [div_le_iff₀ hnα] at hlo
      nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
    exact le_antisymm hup this
  let D : RH.EsTower.ESWeilDatum ℓ :=
    { V := V, Fr := Fr, Ver := Ver, Fr_Ver := hFV, Ver_Fr := hVF, T := Fr + Ver, T_eq := rfl, weil := hweil }
  exact RH.EsTower.ESWeilDatum.hecke_eigenvalue_bound D hℓ

end RHIntake.WeilKummer
