-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/Intertwiner.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: Intertwiner): the module laid out at Gate A as Plans.Dec12.Intertwiner, minus the
-- declarations frozen in ['Def_U67_Intertwiner'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit67. Do not edit; regenerate.
import Vendor.Dec12.IndexTwo
import Lib.GaloisRep.Pseudocharacter.SemisimpleReps
import Definitions.Def_U67_Intertwiner
import Theorems.Thm_RH_GluedGenus_HasGaloisRep_congr
import Theorems.Thm_RH_GluedGenus_exists_extension_galE
import Theorems.Thm_RH_GluedGenus_index_galE

/-!
# Producing `B`: Brauer–Nesbitt and Schur

The extension of `IndexTwo` needs `B` with `ρ(g₀ h g₀⁻¹) = B ρ(h) B⁻¹` and `B² = ρ(g₀²)`. For `ρ` irreducible over `ℚ̄_ℓ`
(in Burnside's form: `ρ(H)` spans all matrices) whose traces are invariant under conjugation by `g₀`:
- `isTraceNondeg_of_span_top`: `ρ` has non-degenerate trace form (grh-compact's `IsTraceNondeg`, its semisimplicity);
- `exists_intertwiner`: grh-compact's Brauer–Nesbitt (`IsTraceNondeg.exists_conj_of_trace_eq`, ported in `grh_port/`)
  gives `A` with `ρ(g₀ h g₀⁻¹) = A ρ(h) A⁻¹`;
- `exists_B_of_span_top`: `ρ(g₀²)⁻¹ A²` commutes with `ρ(H)`, hence with every matrix, so it is a scalar `λ`; with
  `μ² = λ`, `B = μ⁻¹ A` has `B² = ρ(g₀²)`;
- `exists_extension_of_irreducible`: so `ρ` extends to a continuous representation of `Gal(ℚ̄/ℚ)`.
-/

namespace RH.GluedGenus

variable {n ℓ D : ℕ} [Fact ℓ.Prime]




theorem conjE_surjective_vendored (hD : 0 < D) (g0 : Field.absoluteGaloisGroup ℚ) : Function.Surjective (conjE hD g0) :=
  fun h => ⟨⟨g0⁻¹ * h * g0, by
    simpa using (Subgroup.normal_of_index_eq_two (index_galE hD)).conj_mem h h.2 g0⁻¹⟩, by
    ext; simp [conjE]; group⟩

/-- An irreducible representation (its image spans all matrices) has non-degenerate trace form. -/
theorem isTraceNondeg_of_span_top_vendored {G : Type} [Group G] {r : G →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)}
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun g => (r g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤) :
    IsTraceNondeg r := by
  intro x _ hx
  have hall : ∀ y : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ), (x * y).trace = 0 := by
    intro y
    have hy : y ∈ Submodule.span (PadicAlgCl ℓ)
        (Set.range fun g => (r g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := hirr ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ hm => obtain ⟨g, rfl⟩ := hm; exact hx g
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.trace_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mul_smul, Matrix.trace_smul, ha, smul_zero]
  exact Matrix.ext_iff_trace_mul_right.2 fun y => by rw [hall y, Matrix.zero_mul, Matrix.trace_zero]

/-- **The intertwiner (Brauer–Nesbitt).** A representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` with non-degenerate trace form, whose
traces are invariant under conjugation by `g₀`, is conjugate to its `g₀`-conjugate: `ρ(g₀ h g₀⁻¹) = A ρ(h) A⁻¹`. -/
theorem exists_intertwiner_vendored (hD : 0 < D) (g0 : Field.absoluteGaloisGroup ℚ)
    (ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) (hss : IsTraceNondeg ρ)
    (ht : ∀ h, (ρ (conjE hD g0 h) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace =
      (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace) :
    ∃ A : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), ∀ h, ρ (conjE hD g0 h) = A * ρ h * A⁻¹ := by
  have hr : IsTraceNondeg (ρ.comp (conjE hD g0)) :=
    hss.comp (conjE hD g0) (by rw [MonoidHom.range_eq_top.2 (conjE_surjective_vendored hD g0)]; infer_instance)
  obtain ⟨P, hP⟩ := hr.exists_conj_of_trace_eq (AlgHom.id (PadicAlgCl ℓ) (Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ := (Units.coeHom _).comp ρ) hss.hasSemiprimeSpan (fun g => by simpa using ht g)
  refine ⟨P, fun h => Units.ext ?_⟩
  have e := hP h
  simp only [MonoidHom.comp_apply, Units.coeHom_apply, AlgHom.id_apply] at e
  rw [Units.val_mul, Units.val_mul, ← e, mul_assoc, Units.mul_inv, mul_one]

/-- **Schur's normalization.** For `ρ` irreducible (its image spans all matrices) and an intertwiner `A` of `ρ` with its
`g₀`-conjugate, `ρ(g₀²)⁻¹ A²` is a scalar `λ`, and `B = μ⁻¹ A` with `μ² = λ` satisfies both conditions of the extension. -/
theorem exists_B_of_span_top_vendored (hD : 0 < D) {g0 : Field.absoluteGaloisGroup ℚ}
    (ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (A : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) (hA : ∀ h, ρ (conjE hD g0 h) = A * ρ h * A⁻¹) :
    ∃ B : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      (∀ h, h ∈ galE D → extendOne ρ (g0 * h * g0⁻¹) = B * extendOne ρ h * B⁻¹) ∧
      B * B = extendOne ρ (g0 * g0) := by
  have hsqm : g0 * g0 ∈ galE D := by rw [Subgroup.mul_mem_iff_of_index_two (index_galE hD)]
  have hext : ∀ h (hh : h ∈ galE D), extendOne ρ (g0 * h * g0⁻¹) = ρ (conjE hD g0 ⟨h, hh⟩) := fun h hh =>
    extendOne_of_mem ρ _
  rw [extendOne_of_mem ρ hsqm]
  set s := ρ ⟨g0 * g0, hsqm⟩ with hs
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, fun _ _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  -- `C = s⁻¹ A²` commutes with `ρ(H)`
  have h2 : ∀ h, ρ (conjE hD g0 (conjE hD g0 h)) = s * ρ h * s⁻¹ := fun h => by
    rw [hs, ← map_inv, ← map_mul, ← map_mul]
    congr 1
  have hcomm : ∀ h, (s⁻¹ * A * A) * ρ h = ρ h * (s⁻¹ * A * A) := fun h => by
    have h1 : A * A * ρ h = s * ρ h * s⁻¹ * (A * A) := by
      rw [← h2, hA, hA]; group
    calc s⁻¹ * A * A * ρ h = s⁻¹ * (A * A * ρ h) := by group
      _ = ρ h * (s⁻¹ * A * A) := by rw [h1]; group
  set C : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ) := ((s⁻¹ * A * A : Matrix.GeneralLinearGroup _ _) :
    Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) with hC
  have hCall : ∀ y : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ), Commute y C := by
    intro y
    have hy : y ∈ Submodule.span (PadicAlgCl ℓ)
        (Set.range fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := hirr ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨h, rfl⟩ := hm
      have := congrArg Units.val (hcomm h)
      simp only [Units.val_mul] at this
      show (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) * C = C * ρ h
      rw [hC, Units.val_mul, Units.val_mul]
      exact this.symm
    | zero => exact Commute.zero_left C
    | add a b _ _ ha hb => exact ha.add_left hb
    | smul c a _ ha => exact ha.smul_left c
  obtain ⟨lam, hlam⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => hCall _
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    have : C = 0 := by rw [← hlam]; simp
    exact (s⁻¹ * A * A).ne_zero this
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_eq_mul_self lam
  have hμ0 : μ ≠ 0 := by rintro rfl; exact hlam0 (by simpa using hμ)
  let U : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) :=
    Units.map (Matrix.scalar (Fin n) : PadicAlgCl ℓ →+* _).toMonoidHom (Units.mk0 μ hμ0)
  have hUval : (U : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = Matrix.scalar (Fin n) μ := rfl
  have hUc : ∀ X : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), U * X = X * U := fun X => Units.ext (by
    rw [Units.val_mul, Units.val_mul, hUval]; exact (Matrix.scalar_commute μ (fun r => mul_comm μ r) _))
  have hUU : U * U = s⁻¹ * A * A := Units.ext (by
    rw [Units.val_mul, hUval, ← hC, ← hlam, hμ, map_mul])
  refine ⟨U⁻¹ * A, fun h hh => ?_, ?_⟩
  · rw [hext h hh, extendOne_of_mem ρ hh, hA]
    have hUi : ∀ X : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), U⁻¹ * X = X * U⁻¹ := fun X => by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hUc X, mul_assoc, mul_inv_cancel, mul_one]
    have key : U⁻¹ * (A * ρ ⟨h, hh⟩ * A⁻¹) * U = A * ρ ⟨h, hh⟩ * A⁻¹ := by
      rw [hUi, mul_assoc, inv_mul_cancel, mul_one]
    rw [mul_inv_rev, inv_inv, ← key]
    group
  · have hUi : ∀ X : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), U⁻¹ * X = X * U⁻¹ := fun X => by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hUc X, mul_assoc, mul_inv_cancel, mul_one]
    calc U⁻¹ * A * (U⁻¹ * A) = (U * U)⁻¹ * (A * A) := by
          rw [mul_assoc U⁻¹ A, ← mul_assoc A, ← hUi A, mul_inv_rev]; group
      _ = s := by
          have hAA : A * A = s * (U * U) := by rw [hUU]; group
          have hc : s * (U * U) = U * U * s := by
            rw [← mul_assoc, ← hUc s, mul_assoc, ← hUc s, ← mul_assoc]
          rw [hAA, hc]
          group

/-- **The extension for an irreducible representation.** A continuous representation `ρ` of `Gal(ℚ̄/ℚ(√-D))` into
`GL_n(ℚ̄_ℓ)` that is irreducible (its image spans all matrices) and whose traces are invariant under conjugation by some
`g₀ ∉ Gal(ℚ̄/ℚ(√-D))` extends to a continuous representation of `Gal(ℚ̄/ℚ)`. On the proof path it is the extension step of
`QuadraticDescent` for the irreducible pieces. -/
theorem exists_extension_of_irreducible_vendored (hD : 0 < D) {g0 : Field.absoluteGaloisGroup ℚ} (hg0 : g0 ∉ galE D)
    (ρ : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ : Continuous fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun h => (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (ht : ∀ h, (ρ (conjE hD g0 h) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace =
      (ρ h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).trace) :
    ∃ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      Continuous (fun σ => (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧ ∀ h : galE D, ρ' h = ρ h := by
  obtain ⟨A, hA⟩ := exists_intertwiner_vendored hD g0 ρ (isTraceNondeg_of_span_top_vendored hirr) ht
  obtain ⟨B, hconj, hsq⟩ := exists_B_of_span_top_vendored hD ρ hirr A hA
  obtain ⟨ρ', hc, hres, -⟩ := exists_extension_galE hD hg0 ρ hρ B hconj hsq
  exact ⟨ρ', hc, hres⟩

end RH.GluedGenus

#print axioms RH.GluedGenus.conjE_surjective_vendored
#print axioms RH.GluedGenus.isTraceNondeg_of_span_top_vendored
#print axioms RH.GluedGenus.exists_intertwiner_vendored
#print axioms RH.GluedGenus.exists_B_of_span_top_vendored
#print axioms RH.GluedGenus.exists_extension_of_irreducible_vendored
