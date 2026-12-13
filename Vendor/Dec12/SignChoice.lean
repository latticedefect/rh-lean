-- VENDORED from intake/raw/plans_2026-12-12/glued_genus/SignChoice.lean@5319d6615 (whole file; commit 5319d6615, plans 2026-12-12/glued genus: SignChoice): the module laid out at Gate A as Plans.Dec12.SignChoice, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit67. Do not edit; regenerate.
import Vendor.Dec12.Invariance
import Theorems.Thm_RH_GluedGenus_index_galE
import Theorems.Thm_RH_GluedGenus_isOpen_galE
import Theorems.Thm_RH_GluedGenus_sqrtNeg_sq

/-!
# The sign at the inert primes

The extension `ρ̃` of a representation `ρ_D` of `Gal(ℚ̄/ℚ(√-D))` to `Gal(ℚ̄/ℚ)` is one of two: `ρ̃` and `ρ̃ ⊗ χ_D`, `χ_D` the
sign of `Gal(ℚ̄/ℚ)/Gal(ℚ̄/ℚ(√-D))`. At the primes inert in `ℚ(√-D)` they have opposite traces. A second field `ℚ(√-D')`
decides between them on the primes split there:
- `sign_of_two_extensions` (any group): two representations that agree in trace on an index-2 subgroup `K`, the first
  irreducible on `K` and the second semisimple there, differ off `K` by a sign: `tr r₂(σ) = c · tr r₁(σ)`, `c² = 1`
  (grh-compact's Brauer–Nesbitt on `K`, then Schur);
- `eq_of_frob_open`: Chebotarev on any open subgroup of `Gal(ℚ̄/ℚ)`;
- `sign_choice_two_fields`: for `ρ̃` (Frobenius traces `a p` on `Gal(ℚ̄/ℚ(√-D))`) and `ρ'` (Frobenius traces `a p` on
  `Gal(ℚ̄/ℚ(√-D'))`), there is `c = ±1` with `tr ρ'(σ) = c · tr ρ̃(σ)` off `Gal(ℚ̄/ℚ(√-D))`. So at every prime split in
  `ℚ(√-D')` and inert in `ℚ(√-D)`, `c · tr ρ̃(Frob) = a p`: `ρ̃` (for `c = 1`) or `ρ̃ ⊗ χ_D` (for `c = -1`) has the right
  traces there.
- `trace_eq_two_fields`, `trace_eq_zero_of_sign_ne`: two second fields `D'`, `D''` agree in trace on
  `Gal(ℚ̄/ℚ(√-D')) ∩ Gal(ℚ̄/ℚ(√-D''))`, so if their signs differ, `tr ρ̃` vanishes there outside `Gal(ℚ̄/ℚ(√-D))`;
- `exists_trace_ne_zero_of_span`, `sign_eq_of_span_three`: a representation irreducible on a subgroup `K` has, for every
  `x`, some `x κ` (`κ ∈ K`) of nonzero trace; so if `ρ̃` is irreducible on the intersection of the three subgroups, and
  some element lies in the second two but not in the first, the two signs are equal.

- `mem_galE_of_mul`, `sign_eq_four_fields`: with `D D' D'' = s² D'''`, an element fixing exactly one of `√-D`, `√-D'`,
  `√-D''` fixes `√-D'''`; so a fourth field `ℚ(√-D''')` makes the two signs equal with `ρ̃` irreducible only on
  `Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D'))` and `Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D''))`, as `sign_choice_two_fields` asks.

- `exists_mem_galE_not_mem`: for `D D'`, `D D''` not squares (distinct squarefree `D, D', D''`), some element lies in
  `Gal(ℚ̄/ℚ(√-D'))` and `Gal(ℚ̄/ℚ(√-D''))` but not in `Gal(ℚ̄/ℚ(√-D))`; `sign_choice_pair` puts it all together.

Not here: the index-2 hypothesis of `sign_choice_two_fields`, the assembly at every inert prime, and the reducible case.
-/

namespace RH.GluedGenus

section Generic

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {n : Type} [Fintype n]

omit [CharZero k] [IsAlgClosed k] in
/-- An irreducible representation (its image spans all matrices) has non-degenerate trace form. -/
theorem isTraceNondeg_of_span_top'_vendored {G : Type} [Group G] {r : G →* Matrix.GeneralLinearGroup n k}
    (hirr : Submodule.span k (Set.range fun g => (r g : Matrix n n k)) = ⊤) : IsTraceNondeg r := by
  intro x _ hx
  have hall : ∀ y : Matrix n n k, (x * y).trace = 0 := by
    intro y
    have hy : y ∈ Submodule.span k (Set.range fun g => (r g : Matrix n n k)) := hirr ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ hm => obtain ⟨g, rfl⟩ := hm; exact hx g
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.trace_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mul_smul, Matrix.trace_smul, ha, smul_zero]
  exact Matrix.ext_iff_trace_mul_right.2 fun y => by rw [hall y, Matrix.zero_mul, Matrix.trace_zero]

/-- **Two extensions differ by a sign.** Two representations `r₁, r₂` of a group, equal in trace on an index-2 subgroup
`K`, with `r₁` irreducible on `K` (its image spans all matrices) and `r₂` semisimple on `K` (non-degenerate trace form),
have `tr r₂(σ) = c · tr r₁(σ)` for every `σ ∉ K`, for one `c` with `c² = 1`. -/
theorem sign_of_two_extensions_vendored [Nonempty n] {G : Type} [Group G] (K : Subgroup G) (hK : K.index = 2)
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup n k)
    (hirr : Submodule.span k (Set.range fun κ : K => (r₁ κ : Matrix n n k)) = ⊤)
    (hss : IsTraceNondeg (r₂.comp K.subtype))
    (ht : ∀ κ : K, (r₂ κ : Matrix n n k).trace = (r₁ κ : Matrix n n k).trace) :
    ∃ c : k, c * c = 1 ∧ ∀ σ, σ ∉ K → (r₂ σ : Matrix n n k).trace = c * (r₁ σ : Matrix n n k).trace := by
  have hss1 : IsTraceNondeg (r₁.comp K.subtype) := isTraceNondeg_of_span_top'_vendored hirr
  obtain ⟨P, hP⟩ := hss.exists_conj_of_trace_eq (AlgHom.id k (Matrix n n k))
    (ρ := (Units.coeHom _).comp (r₁.comp K.subtype)) hss1.hasSemiprimeSpan (fun κ => by simpa using ht κ)
  -- `r₂ κ = P r₁ κ P⁻¹` on `K`
  have hK2 : ∀ κ : K, r₂ κ = P * r₁ κ * P⁻¹ := fun κ => Units.ext (by
    have e := hP κ
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coeHom_apply, AlgHom.id_apply] at e
    rw [Units.val_mul, Units.val_mul, ← e, mul_assoc, Units.mul_inv, mul_one])
  have hnorm : K.Normal := Subgroup.normal_of_index_eq_two hK
  obtain ⟨σ0, hσ0⟩ : ∃ σ0, σ0 ∉ K := by
    by_contra h
    simp only [not_exists, not_not] at h
    have : K = ⊤ := eq_top_iff.2 fun x _ => h x
    rw [this, Subgroup.index_top] at hK
    exact absurd hK (by norm_num)
  set C := (r₁ σ0)⁻¹ * P⁻¹ * r₂ σ0 * P with hCdef
  -- `C` commutes with `r₁(K)`
  have hcomm : ∀ κ : K, C * r₁ κ = r₁ κ * C := fun κ => by
    have hc : σ0 * κ * σ0⁻¹ ∈ K := hnorm.conj_mem κ κ.2 σ0
    have e1 : r₂ (σ0 * κ * σ0⁻¹) = P * r₁ (σ0 * κ * σ0⁻¹) * P⁻¹ := hK2 ⟨_, hc⟩
    simp only [map_mul, map_inv] at e1
    rw [hK2 κ] at e1
    rw [hCdef]
    calc (r₁ σ0)⁻¹ * P⁻¹ * r₂ σ0 * P * r₁ κ
        = (r₁ σ0)⁻¹ * P⁻¹ * (r₂ σ0 * (P * r₁ κ * P⁻¹) * (r₂ σ0)⁻¹) * r₂ σ0 * P := by group
      _ = (r₁ σ0)⁻¹ * P⁻¹ * (P * (r₁ σ0 * r₁ κ * (r₁ σ0)⁻¹) * P⁻¹) * r₂ σ0 * P := by rw [e1]
      _ = r₁ κ * ((r₁ σ0)⁻¹ * P⁻¹ * r₂ σ0 * P) := by group
  -- so `C` commutes with every matrix, hence is a scalar
  have hCall : ∀ y : Matrix n n k, Commute y (C : Matrix n n k) := by
    intro y
    have hy : y ∈ Submodule.span k (Set.range fun κ : K => (r₁ κ : Matrix n n k)) := hirr ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨κ, rfl⟩ := hm
      have := congrArg Units.val (hcomm κ)
      simp only [Units.val_mul] at this
      exact this.symm
    | zero => exact Commute.zero_left _
    | add a b _ _ ha hb => exact ha.add_left hb
    | smul c a _ ha => exact ha.smul_left c
  obtain ⟨c, hc⟩ := Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => hCall _
  -- `P⁻¹ r₂(σ0) P = c • r₁(σ0)`
  have hconj0 : P⁻¹ * r₂ σ0 * P = r₁ σ0 * C := by rw [hCdef]; group
  have hσ0' : ((P⁻¹ * r₂ σ0 * P : Matrix.GeneralLinearGroup n k) : Matrix n n k) = c • (r₁ σ0 : Matrix n n k) := by
    rw [hconj0, Units.val_mul, ← hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, Matrix.mul_smul,
      Matrix.mul_one]
  -- every `σ ∉ K` is `κ σ0` with `κ ∈ K`
  have hoff : ∀ σ, σ ∉ K →
      ((P⁻¹ * r₂ σ * P : Matrix.GeneralLinearGroup n k) : Matrix n n k) = c • (r₁ σ : Matrix n n k) := by
    intro σ hσ
    have hκ : σ * σ0⁻¹ ∈ K := mul_inv_mem_of_not_mem hK hσ hσ0
    have h2 : r₂ (σ * σ0⁻¹) = P * r₁ (σ * σ0⁻¹) * P⁻¹ := hK2 ⟨_, hκ⟩
    have e : P⁻¹ * r₂ σ * P = r₁ (σ * σ0⁻¹) * (P⁻¹ * r₂ σ0 * P) := by
      have hs : r₂ σ = r₂ (σ * σ0⁻¹) * r₂ σ0 := by rw [← map_mul, inv_mul_cancel_right]
      rw [hs, h2]; group
    have hr : (r₁ (σ * σ0⁻¹) : Matrix n n k) * (r₁ σ0 : Matrix n n k) = (r₁ σ : Matrix n n k) := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel_right]
    rw [e, Units.val_mul, hσ0', Matrix.mul_smul, hr]
  have htr : ∀ σ, (r₂ σ : Matrix n n k).trace =
      ((P⁻¹ * r₂ σ * P : Matrix.GeneralLinearGroup n k) : Matrix n n k).trace := fun σ => by
    rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      Matrix.one_mul]
  -- `c² = 1`, from `σ0² ∈ K`
  have hsq : σ0 * σ0 ∈ K := by rw [Subgroup.mul_mem_iff_of_index_two hK]
  have hcc : c * c = 1 := by
    have e1 : P⁻¹ * r₂ (σ0 * σ0) * P = r₁ (σ0 * σ0) := by
      have h : r₂ (σ0 * σ0) = P * r₁ (σ0 * σ0) * P⁻¹ := hK2 ⟨σ0 * σ0, hsq⟩
      rw [h]; group
    have e2 : P⁻¹ * r₂ (σ0 * σ0) * P = (P⁻¹ * r₂ σ0 * P) * (P⁻¹ * r₂ σ0 * P) := by rw [map_mul]; group
    have e4 := congrArg Units.val (e2.symm.trans e1)
    rw [Units.val_mul, hσ0', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Units.val_mul, ← map_mul] at e4
    have e5 : ((c * c) - 1) • (r₁ (σ0 * σ0) : Matrix n n k) = 0 := by rw [sub_smul, e4, one_smul, sub_self]
    rcases smul_eq_zero.1 e5 with h | h
    · exact sub_eq_zero.1 h
    · exact absurd h (r₁ (σ0 * σ0)).ne_zero
  exact ⟨c, hcc, fun σ hσ => by rw [htr σ, hoff σ hσ, Matrix.trace_smul, smul_eq_mul]⟩

omit [CharZero k] [IsAlgClosed k] in
/-- If the image of a subgroup `K` under `r` spans all matrices, then for every `x` some `x κ` with `κ ∈ K` has nonzero
trace: otherwise `tr (r(x) · Y) = 0` for every matrix `Y`, so `r(x) = 0`. -/
theorem exists_trace_ne_zero_of_span_vendored [Nonempty n] {G : Type} [Group G] (r : G →* Matrix.GeneralLinearGroup n k)
    (K : Subgroup G) (hirr : Submodule.span k (Set.range fun κ : K => (r κ : Matrix n n k)) = ⊤) (x : G) :
    ∃ κ : K, (r (x * κ) : Matrix n n k).trace ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hall : ∀ y : Matrix n n k, ((r x : Matrix n n k) * y).trace = 0 := by
    intro y
    have hy : y ∈ Submodule.span k (Set.range fun κ : K => (r κ : Matrix n n k)) := hirr ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem _ hm => obtain ⟨κ, rfl⟩ := hm; rw [← Units.val_mul, ← map_mul]; exact h κ
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mul_add, Matrix.trace_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mul_smul, Matrix.trace_smul, ha, smul_zero]
  have h0 : (r x : Matrix n n k) = 0 :=
    Matrix.ext_iff_trace_mul_right.2 fun y => by rw [hall y, Matrix.zero_mul, Matrix.trace_zero]
  exact (r x).ne_zero h0

end Generic

/-- **Chebotarev on an open subgroup** of `Gal(ℚ̄/ℚ)`: two continuous functions on it, into a Hausdorff space, that agree
at its Frobenius elements outside a finite set agree everywhere. -/
theorem eq_of_frob_open_vendored {X : Type*} [TopologicalSpace X] [T2Space X] {U : Subgroup (Field.absoluteGaloisGroup ℚ)}
    (hU : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ))) {f₁ f₂ : U → X}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ S → ∀ σ : U, IsFrobeniusAt σ p → f₁ σ = f₂ σ) : f₁ = f₂ := by
  by_contra hne
  obtain ⟨σ0, hσ0⟩ := Function.ne_iff.1 hne
  have hV : IsOpen {τ : U | f₁ τ ≠ f₂ τ} := (isClosed_eq h₁ h₂).isOpen_compl
  have hV' : IsOpen (((↑) : U → Field.absoluteGaloisGroup ℚ) '' {τ : U | f₁ τ ≠ f₂ τ}) :=
    hU.isOpenMap_subtype_val _ hV
  obtain ⟨p, hpS, hp, σ, ⟨τ, hτ, rfl⟩, hσ⟩ := chebotarev_frob_vendored hV' ⟨σ0, σ0, hσ0, rfl⟩ S
  exact hτ (h p hp hpS τ hσ)

/-- **The sign choice against a second field.** Let `ρ̃` be a continuous representation of `Gal(ℚ̄/ℚ)` whose Frobenius
elements in `Gal(ℚ̄/ℚ(√-D))` at `p ∤ 2Dℓ` have trace `a p`, and `ρ'` a continuous representation of `Gal(ℚ̄/ℚ(√-D'))`
whose Frobenius elements at `p ∤ 2D'ℓ` have trace `a p`. If `Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D'))` has index 2 in
`Gal(ℚ̄/ℚ(√-D'))`, `ρ̃` is irreducible on it and `ρ'` semisimple on it, then for one `c` with `c² = 1`, every
`σ ∈ Gal(ℚ̄/ℚ(√-D'))` outside `Gal(ℚ̄/ℚ(√-D))` has `tr ρ'(σ) = c · tr ρ̃(σ)`. On the proof path it is the sign choice of
`QuadraticDescent`: `ρ̃` (for `c = 1`) or `ρ̃ ⊗ χ_D` (for `c = -1`) has trace `a p` at the primes split in `ℚ(√-D')` and
inert in `ℚ(√-D)`. -/
theorem sign_choice_two_fields_vendored {n ℓ D D' : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hD : 0 < D) (hD' : 0 < D')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρt : Continuous fun σ => (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr : ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ, σ ∈ galE D → IsFrobeniusAt σ p →
      Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hK : ((galE D).subgroupOf (galE D')).index = 2)
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D') =>
      (ρt ((κ : galE D') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hss : IsTraceNondeg (ρ'.comp ((galE D).subgroupOf (galE D')).subtype)) :
    ∃ c : PadicAlgCl ℓ, c * c = 1 ∧ ∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set K := (galE D).subgroupOf (galE D')
  let r₁ : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) := ρt.comp (galE D').subtype
  -- traces agree on `K`, by Chebotarev on `U = Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D'))`
  let U := galE D ⊓ galE D'
  have hU : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) := (isOpen_galE D).inter (isOpen_galE D')
  have hne : 2 * D * D' * ℓ ≠ 0 := by
    have := (Fact.out : ℓ.Prime).pos
    positivity
  have heq := eq_of_frob_open_vendored hU
    (f₁ := fun u => Matrix.trace (ρ' ⟨u.1, (Subgroup.mem_inf.1 u.2).2⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (f₂ := fun u => Matrix.trace (ρt u.1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hρ'.comp (continuous_subtype_val.subtype_mk _)).matrix_trace (hρt.comp continuous_subtype_val).matrix_trace
    (2 * D * D' * ℓ).primeFactors (fun p hp hpS σ hσ => by
      have hpd : ¬ p ∣ 2 * D * D' * ℓ := fun hd => hpS (Nat.mem_primeFactors.2 ⟨hp, hd, hne⟩)
      have hpD : ¬ p ∣ 2 * D * ℓ := fun hd => hpd (by
        rcases hd with ⟨m, hm⟩; exact ⟨m * D', by rw [show 2 * D * D' * ℓ = 2 * D * ℓ * D' by ring, hm]; ring⟩)
      have hpD' : ¬ p ∣ 2 * D' * ℓ := fun hd => hpd (by
        rcases hd with ⟨m, hm⟩; exact ⟨m * D, by rw [show 2 * D * D' * ℓ = 2 * D' * ℓ * D by ring, hm]; ring⟩)
      show Matrix.trace (ρ' ⟨σ.1, (Subgroup.mem_inf.1 σ.2).2⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρt σ.1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
      rw [htr' p hp hpD' ⟨σ.1, (Subgroup.mem_inf.1 σ.2).2⟩ hσ, htr p hp hpD σ.1 (Subgroup.mem_inf.1 σ.2).1 hσ])
  have ht : ∀ κ : K, Matrix.trace (ρ' κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (r₁ κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := fun κ => by
    have hmem : ((κ : galE D') : Field.absoluteGaloisGroup ℚ) ∈ galE D := Subgroup.mem_subgroupOf.1 κ.2
    exact congrFun heq ⟨((κ : galE D') : Field.absoluteGaloisGroup ℚ), Subgroup.mem_inf.2 ⟨hmem, (κ : galE D').2⟩⟩
  obtain ⟨c, hcc, hc⟩ := sign_of_two_extensions_vendored K hK r₁ ρ' hirr hss ht
  exact ⟨c, hcc, fun σ hσ => hc σ (fun hk => hσ (Subgroup.mem_subgroupOf.1 hk))⟩

/-- **Two second fields agree in trace on their common part.** Continuous representations `ρ'` of `Gal(ℚ̄/ℚ(√-D'))` and
`ρ''` of `Gal(ℚ̄/ℚ(√-D''))` whose Frobenius elements have trace `a p` (at `p ∤ 2D'ℓ`, resp. `p ∤ 2D''ℓ`) have equal
traces on `Gal(ℚ̄/ℚ(√-D')) ∩ Gal(ℚ̄/ℚ(√-D''))`, by Chebotarev on that open subgroup. On the proof path it compares the
signs that two second fields give in `sign_choice_two_fields`. -/
theorem trace_eq_two_fields_vendored {n ℓ D' D'' : ℕ} [Fact ℓ.Prime] (hD' : 0 < D') (hD'' : 0 < D'')
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (σ : Field.absoluteGaloisGroup ℚ) (h' : σ ∈ galE D') (h'' : σ ∈ galE D'') :
    Matrix.trace (ρ' ⟨σ, h'⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = Matrix.trace (ρ'' ⟨σ, h''⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  let U := galE D' ⊓ galE D''
  have hU : IsOpen (U : Set (Field.absoluteGaloisGroup ℚ)) := (isOpen_galE D').inter (isOpen_galE D'')
  have hne : 2 * D' * D'' * ℓ ≠ 0 := by
    have := (Fact.out : ℓ.Prime).pos
    positivity
  have heq := eq_of_frob_open_vendored hU
    (f₁ := fun u => Matrix.trace (ρ' ⟨u.1, (Subgroup.mem_inf.1 u.2).1⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (f₂ := fun u => Matrix.trace (ρ'' ⟨u.1, (Subgroup.mem_inf.1 u.2).2⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hρ'.comp (continuous_subtype_val.subtype_mk _)).matrix_trace
    (hρ''.comp (continuous_subtype_val.subtype_mk _)).matrix_trace
    (2 * D' * D'' * ℓ).primeFactors (fun p hp hpS τ hτ => by
      have hpd : ¬ p ∣ 2 * D' * D'' * ℓ := fun hd => hpS (Nat.mem_primeFactors.2 ⟨hp, hd, hne⟩)
      have hpD' : ¬ p ∣ 2 * D' * ℓ := fun hd => hpd (by
        rcases hd with ⟨m, hm⟩; exact ⟨m * D'', by rw [show 2 * D' * D'' * ℓ = 2 * D' * ℓ * D'' by ring, hm]; ring⟩)
      have hpD'' : ¬ p ∣ 2 * D'' * ℓ := fun hd => hpd (by
        rcases hd with ⟨m, hm⟩; exact ⟨m * D', by rw [show 2 * D' * D'' * ℓ = 2 * D'' * ℓ * D' by ring, hm]; ring⟩)
      show Matrix.trace (ρ' ⟨τ.1, (Subgroup.mem_inf.1 τ.2).1⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρ'' ⟨τ.1, (Subgroup.mem_inf.1 τ.2).2⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
      rw [htr' p hp hpD' ⟨τ.1, (Subgroup.mem_inf.1 τ.2).1⟩ hτ, htr'' p hp hpD'' ⟨τ.1, (Subgroup.mem_inf.1 τ.2).2⟩ hτ])
  exact congrFun heq ⟨σ, Subgroup.mem_inf.2 ⟨h', h''⟩⟩

/-- **The three-field step.** Let `ρ'`, `ρ''` be as in `trace_eq_two_fields`, and let them give the signs `c'`, `c''`
against `ρ̃` (the conclusion of `sign_choice_two_fields`): `tr ρ' = c' · tr ρ̃` on `Gal(ℚ̄/ℚ(√-D'))` outside
`Gal(ℚ̄/ℚ(√-D))`, and `tr ρ'' = c'' · tr ρ̃` on `Gal(ℚ̄/ℚ(√-D''))` outside it. If `c' ≠ c''`, then `tr ρ̃ = 0` on
`Gal(ℚ̄/ℚ(√-D')) ∩ Gal(ℚ̄/ℚ(√-D''))` outside `Gal(ℚ̄/ℚ(√-D))`. On the proof path it is the step towards one sign for
every second field in `QuadraticDescent`. -/
theorem trace_eq_zero_of_sign_ne_vendored {n ℓ D D' D'' : ℕ} [Fact ℓ.Prime] (hD' : 0 < D') (hD'' : 0 < D'')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (c' c'' : PadicAlgCl ℓ)
    (hc' : ∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc'' : ∀ σ : galE D'', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D → Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c'' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hne : c' ≠ c'') (σ : Field.absoluteGaloisGroup ℚ) (h' : σ ∈ galE D') (h'' : σ ∈ galE D'') (hσ : σ ∉ galE D) :
    Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = 0 := by
  have e := trace_eq_two_fields_vendored hD' hD'' ρ' hρ' ρ'' hρ'' a htr' htr'' σ h' h''
  rw [hc' ⟨σ, h'⟩ hσ, hc'' ⟨σ, h''⟩ hσ] at e
  by_contra h0
  exact hne (mul_right_cancel₀ h0 e)

/-- **The two signs agree.** In the setting of `trace_eq_zero_of_sign_ne`, if some `x` lies in `Gal(ℚ̄/ℚ(√-D'))` and
`Gal(ℚ̄/ℚ(√-D''))` but not in `Gal(ℚ̄/ℚ(√-D))`, and `ρ̃` is irreducible on the intersection of the three subgroups (its
image spans all matrices), then `c' = c''`: some `x κ` with `κ` in the intersection has nonzero trace
(`exists_trace_ne_zero_of_span`), and `x κ` lies where `trace_eq_zero_of_sign_ne` would make the trace vanish. On the
proof path it makes the sign of `sign_choice_two_fields` the same for two second fields. -/
theorem sign_eq_of_span_three_vendored {n ℓ D D' D'' : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hD' : 0 < D') (hD'' : 0 < D'')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (c' c'' : PadicAlgCl ℓ)
    (hc' : ∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc'' : ∀ σ : galE D'', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D → Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = c'' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (x : Field.absoluteGaloisGroup ℚ) (hx' : x ∈ galE D') (hx'' : x ∈ galE D'') (hx : x ∉ galE D)
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D ⊓ galE D' ⊓ galE D'' : Subgroup (Field.absoluteGaloisGroup ℚ)) =>
      (ρt κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤) :
    c' = c'' := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hne
  obtain ⟨κ, hκ⟩ := exists_trace_ne_zero_of_span_vendored ρt _ hirr x
  obtain ⟨hκ12, hκD''⟩ := Subgroup.mem_inf.1 κ.2
  obtain ⟨hκD, hκD'⟩ := Subgroup.mem_inf.1 hκ12
  refine hκ (trace_eq_zero_of_sign_ne_vendored hD' hD'' ρt ρ' hρ' ρ'' hρ'' a htr' htr'' c' c'' hc' hc'' hne (x * κ)
    (mul_mem hx' hκD') (mul_mem hx'' hκD'') fun hxk => hx ?_)
  have := mul_mem hxk (inv_mem hκD)
  rwa [mul_inv_cancel_right] at this

/-! ## The fourth field -/

/-- `σ ∈ Gal(ℚ̄/ℚ(√-D))` exactly when `σ` fixes `√-D`. -/
theorem mem_galE_iff_vendored {D : ℕ} {σ : Field.absoluteGaloisGroup ℚ} : σ ∈ galE D ↔ σ • sqrtNeg D = sqrtNeg D :=
  MulAction.mem_stabilizer_iff

/-- Every `σ ∈ Gal(ℚ̄/ℚ)` sends `√-D` to `√-D` or `-√-D`: both square to `-D`. -/
theorem smul_sqrtNeg_vendored (σ : Field.absoluteGaloisGroup ℚ) (D : ℕ) :
    σ • sqrtNeg D = sqrtNeg D ∨ σ • sqrtNeg D = -sqrtNeg D := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  have hτ : σ • sqrtNeg D = τ (sqrtNeg D) := rfl
  have h1 : (σ • sqrtNeg D) ^ 2 = sqrtNeg D ^ 2 := by
    rw [hτ, ← map_pow, sqrtNeg_sq, map_neg, map_natCast]
  have h2 : (σ • sqrtNeg D - sqrtNeg D) * (σ • sqrtNeg D + sqrtNeg D) = 0 := by linear_combination h1
  rcases mul_eq_zero.1 h2 with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- Outside `Gal(ℚ̄/ℚ(√-D))`, `σ` sends `√-D` to `-√-D`. -/
theorem smul_sqrtNeg_of_not_mem_vendored {D : ℕ} {σ : Field.absoluteGaloisGroup ℚ} (h : σ ∉ galE D) :
    σ • sqrtNeg D = -sqrtNeg D :=
  (smul_sqrtNeg_vendored σ D).resolve_left fun e => h (mem_galE_iff_vendored.2 e)

/-- **The product of three signs.** If `D D' D'' = s² D'''` with `s ≠ 0`, and `σ` fixes the product
`√-D · √-D' · √-D''`, then `σ` fixes `√-D'''`: that product is `±s √-D'''`, since both square to `-s² D'''`. So
`χ_{D'''} = χ_D χ_{D'} χ_{D''}` on `Gal(ℚ̄/ℚ)`. On the proof path it places the fourth field of `sign_eq_four_fields`. -/
theorem mem_galE_of_mul_vendored {D D' D'' D''' s : ℕ} (hs : D * D' * D'' = s ^ 2 * D''') (hs0 : s ≠ 0)
    (σ : Field.absoluteGaloisGroup ℚ)
    (h : (σ • sqrtNeg D) * (σ • sqrtNeg D') * (σ • sqrtNeg D'') = sqrtNeg D * sqrtNeg D' * sqrtNeg D'') :
    σ ∈ galE D''' := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  have hτ : ∀ x, σ • x = τ x := fun x => rfl
  rw [mem_galE_iff_vendored, hτ]
  simp only [hτ] at h
  have hP : τ (sqrtNeg D * sqrtNeg D' * sqrtNeg D'') = sqrtNeg D * sqrtNeg D' * sqrtNeg D'' := by
    rw [map_mul, map_mul]; exact h
  have hsq : (sqrtNeg D * sqrtNeg D' * sqrtNeg D'') ^ 2 = ((s : AlgebraicClosure ℚ) * sqrtNeg D''') ^ 2 := by
    have hc : ((D : AlgebraicClosure ℚ) * D' * D'') = (s : AlgebraicClosure ℚ) ^ 2 * D''' := by exact_mod_cast hs
    have e : (sqrtNeg D * sqrtNeg D' * sqrtNeg D'') ^ 2 = sqrtNeg D ^ 2 * sqrtNeg D' ^ 2 * sqrtNeg D'' ^ 2 := by ring
    rw [e, mul_pow, sqrtNeg_sq, sqrtNeg_sq, sqrtNeg_sq, sqrtNeg_sq]
    linear_combination (-1 : AlgebraicClosure ℚ) * hc
  generalize sqrtNeg D * sqrtNeg D' * sqrtNeg D'' = P at hP hsq
  have hs' : (s : AlgebraicClosure ℚ) ≠ 0 := Nat.cast_ne_zero.2 hs0
  have hτs : τ ((s : AlgebraicClosure ℚ) * sqrtNeg D''') = s * τ (sqrtNeg D''') := by rw [map_mul, map_natCast]
  have hfac : (P - s * sqrtNeg D''') * (P + s * sqrtNeg D''') = 0 := by linear_combination hsq
  rcases mul_eq_zero.1 hfac with h1 | h1
  · have hPe : P = s * sqrtNeg D''' := by linear_combination h1
    rw [hPe, hτs] at hP
    exact mul_left_cancel₀ hs' hP
  · have hPe : P = -(s * sqrtNeg D''') := by linear_combination h1
    rw [hPe, map_neg, hτs] at hP
    exact mul_left_cancel₀ hs' (neg_inj.1 hP)

/-- The image of `H ∩ H'` under `f` is the image of `H` read inside `H'` (`H.subgroupOf H'`). It lets
`sign_eq_four_fields` take the irreducibility hypothesis in the form `sign_choice_two_fields` asks it. -/
theorem range_inf_eq_range_subgroupOf_vendored {G α : Type*} [Group G] (f : G → α) (H H' : Subgroup G) :
    Set.range (fun κ : (H ⊓ H' : Subgroup G) => f κ) = Set.range (fun κ : H.subgroupOf H' => f ((κ : H') : G)) := by
  ext y
  constructor
  · rintro ⟨κ, rfl⟩
    exact ⟨⟨⟨κ.1, (Subgroup.mem_inf.1 κ.2).2⟩, Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.1 κ.2).1⟩, rfl⟩
  · rintro ⟨κ, rfl⟩
    exact ⟨⟨κ.1.1, Subgroup.mem_inf.2 ⟨Subgroup.mem_subgroupOf.1 κ.2, κ.1.2⟩⟩, rfl⟩

/-- **One sign for two second fields, by a fourth.** Let `ρ'`, `ρ''`, `ρ'''` be continuous representations of
`Gal(ℚ̄/ℚ(√-D'))`, `Gal(ℚ̄/ℚ(√-D''))`, `Gal(ℚ̄/ℚ(√-D'''))` with Frobenius traces `a p`, where `D D' D'' = s² D'''`, giving
signs `c'`, `c''`, `c'''` against `ρ̃` (the conclusion of `sign_choice_two_fields` for each). If some `x` lies in
`Gal(ℚ̄/ℚ(√-D'))` and `Gal(ℚ̄/ℚ(√-D''))` but not in `Gal(ℚ̄/ℚ(√-D))`, and `ρ̃` is irreducible on
`Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D'))` and on `Gal(ℚ̄/ℚ(√-D)) ∩ Gal(ℚ̄/ℚ(√-D''))` (where `sign_choice_two_fields` already
asks it), then `c' = c''`. Otherwise `c'''` differs from `c'` or from `c''`, `tr ρ̃` vanishes on the three-field sets of
both disagreeing pairs (`trace_eq_zero_of_sign_ne`), and with `mem_galE_of_mul` these cover `x · (H ∩ H')` or
`x · (H ∩ H'')`, against `exists_trace_ne_zero_of_span`. On the proof path it makes the sign of
`sign_choice_two_fields` the same for two second fields that meet off `Gal(ℚ̄/ℚ(√-D))`. -/
theorem sign_eq_four_fields_vendored {n ℓ D D' D'' D''' s : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hD : 0 < D) (hD' : 0 < D')
    (hD'' : 0 < D'') (hs : D * D' * D'' = s ^ 2 * D''')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (ρ''' : galE D''' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ''' : Continuous fun h => (ρ''' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (htr''' : ∀ p, p.Prime → ¬ p ∣ 2 * D''' * ℓ → ∀ σ : galE D''', IsFrobeniusAt σ p →
      Matrix.trace (ρ''' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (c' c'' c''' : PadicAlgCl ℓ)
    (hc' : ∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        c' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc'' : ∀ σ : galE D'', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        c'' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc''' : ∀ σ : galE D''', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
      Matrix.trace (ρ''' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        c''' * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (x : Field.absoluteGaloisGroup ℚ) (hx' : x ∈ galE D') (hx'' : x ∈ galE D'') (hx : x ∉ galE D)
    (hirr' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D') =>
      (ρt ((κ : galE D') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hirr'' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D'') =>
      (ρt ((κ : galE D'') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤) :
    c' = c'' := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hirr'2 : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : (galE D ⊓ galE D' : Subgroup (Field.absoluteGaloisGroup ℚ)) =>
        (ρt κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤ := by
    rw [← hirr']
    exact congrArg _ (range_inf_eq_range_subgroupOf_vendored (fun g => (ρt g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) _ _)
  have hirr''2 : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : (galE D ⊓ galE D'' : Subgroup (Field.absoluteGaloisGroup ℚ)) =>
        (ρt κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤ := by
    rw [← hirr'']
    exact congrArg _ (range_inf_eq_range_subgroupOf_vendored (fun g => (ρt g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) _ _)
  have hpos : 0 < s ^ 2 * D''' := by rw [← hs]; positivity
  have hs0 : s ≠ 0 := by rintro rfl; simp at hpos
  have hD''' : 0 < D''' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  -- `√-D'''` is fixed where exactly one of `√-D`, `√-D'`, `√-D''` is
  have rel1 : ∀ σ, σ ∉ galE D → σ ∈ galE D' → σ ∉ galE D'' → σ ∈ galE D''' := fun σ h1 h2 h3 =>
    mem_galE_of_mul_vendored hs hs0 σ (by
      rw [smul_sqrtNeg_of_not_mem_vendored h1, mem_galE_iff_vendored.1 h2, smul_sqrtNeg_of_not_mem_vendored h3]; ring)
  have rel2 : ∀ σ, σ ∉ galE D → σ ∉ galE D' → σ ∈ galE D'' → σ ∈ galE D''' := fun σ h1 h2 h3 =>
    mem_galE_of_mul_vendored hs hs0 σ (by
      rw [smul_sqrtNeg_of_not_mem_vendored h1, smul_sqrtNeg_of_not_mem_vendored h2, mem_galE_iff_vendored.1 h3]; ring)
  by_contra hne
  have z12 := trace_eq_zero_of_sign_ne_vendored hD' hD'' ρt ρ' hρ' ρ'' hρ'' a htr' htr'' c' c'' hc' hc'' hne
  by_cases h3 : c''' = c'
  · -- `c'' ≠ c'''`: irreducibility on `H ∩ H''`
    have z23 := trace_eq_zero_of_sign_ne_vendored hD'' hD''' ρt ρ'' hρ'' ρ''' hρ''' a htr'' htr''' c'' c''' hc'' hc'''
      (fun e => hne (h3.symm.trans e.symm))
    obtain ⟨κ, hκ⟩ := exists_trace_ne_zero_of_span_vendored ρt _ hirr''2 x
    obtain ⟨hκD, hκD''⟩ := Subgroup.mem_inf.1 κ.2
    have hxk : x * κ ∉ galE D := fun h => hx (by
      have := mul_mem h (inv_mem hκD); rwa [mul_inv_cancel_right] at this)
    have hxk'' : x * κ ∈ galE D'' := mul_mem hx'' hκD''
    apply hκ
    by_cases hxk' : x * κ ∈ galE D'
    · exact z12 _ hxk' hxk'' hxk
    · exact z23 _ hxk'' (rel2 _ hxk hxk' hxk'') hxk
  · -- `c' ≠ c'''`: irreducibility on `H ∩ H'`
    have z13 := trace_eq_zero_of_sign_ne_vendored hD' hD''' ρt ρ' hρ' ρ''' hρ''' a htr' htr''' c' c''' hc' hc'''
      (fun e => h3 e.symm)
    obtain ⟨κ, hκ⟩ := exists_trace_ne_zero_of_span_vendored ρt _ hirr'2 x
    obtain ⟨hκD, hκD'⟩ := Subgroup.mem_inf.1 κ.2
    have hxk : x * κ ∉ galE D := fun h => hx (by
      have := mul_mem h (inv_mem hκD); rwa [mul_inv_cancel_right] at this)
    have hxk' : x * κ ∈ galE D' := mul_mem hx' hκD'
    apply hκ
    by_cases hxk'' : x * κ ∈ galE D''
    · exact z12 _ hxk' hxk'' hxk
    · exact z13 _ hxk' (rel1 _ hxk hxk' hxk'') hxk

/-! ## The element of `(H' ∩ H'') \ H` -/

/-- Two squarefree numbers whose product is a square are equal. On the proof path it turns distinct squarefree `D`,
`D'` into the hypothesis `¬ IsSquare (D * D')` of `exists_mem_galE_not_mem`. -/
theorem eq_of_isSquare_mul_vendored {D D' : ℕ} (hD : Squarefree D) (hD' : Squarefree D') (h : IsSquare (D * D')) :
    D = D' := by
  obtain ⟨m, hm⟩ := h
  have key : ∀ {A B : ℕ}, Squarefree A → A * B = m * m → ∀ p, p.Prime → p ∣ A → p ∣ B := by
    intro A B hA hAB p hp hpA
    by_contra hpB
    have hpm : p ∣ m := (hp.dvd_mul.1 (by rw [← hAB]; exact dvd_mul_of_dvd_left hpA B)).elim id id
    have hpp : p * p ∣ A * B := by rw [hAB]; exact mul_dvd_mul hpm hpm
    have hcop : Nat.Coprime (p * p) B :=
      Nat.Coprime.mul_left (hp.coprime_iff_not_dvd.2 hpB) (hp.coprime_iff_not_dvd.2 hpB)
    exact hp.one_lt.ne' (Nat.isUnit_iff.1 (hA p (hcop.dvd_of_dvd_mul_right hpp)))
  exact (Nat.Squarefree.ext_iff hD hD').2 fun p hp =>
    ⟨key hD hm p hp, key hD' (by rw [mul_comm]; exact hm) p hp⟩

/-- An element `z` of `ℚ̄` whose square is a rational `q` that is not a square in `ℚ` is moved by some
`σ ∈ Gal(ℚ̄/ℚ)`: the elements of `ℚ̄` fixed by all of `Gal(ℚ̄/ℚ)` are the rationals. On the proof path it gives the
elements moving `√-D √-D'`, `√-D √-D''`, `√-D √-D' √-D''` in `exists_mem_galE_not_mem`. -/
theorem exists_smul_ne_of_sq_vendored {z : AlgebraicClosure ℚ} {q : ℚ}
    (hz : z ^ 2 = algebraMap ℚ (AlgebraicClosure ℚ) q) (hq : ¬ IsSquare q) :
    ∃ σ : Field.absoluteGaloisGroup ℚ, σ • z ≠ z := by
  by_contra h
  simp only [not_exists, not_not] at h
  have hgal := @InfiniteGalois.mem_range_algebraMap_iff_fixed ℚ (AlgebraicClosure ℚ) _ _
    (AlgebraicClosure.instAlgebra ℚ)
    (@IsAlgClosure.isGalois ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) inferInstance _) z
  obtain ⟨r, hr⟩ := hgal.2 fun f => h f
  have hr' : algebraMap ℚ (AlgebraicClosure ℚ) r = z := hr
  apply hq
  refine ⟨r, FaithfulSMul.algebraMap_injective ℚ (AlgebraicClosure ℚ) ?_⟩
  rw [map_mul, hr', ← sq, hz]

/-- `σ` multiplies `√-D` by `1` on `Gal(ℚ̄/ℚ(√-D))` and by `-1` off it. On the proof path it computes `σ` on products of
the square roots in `exists_mem_galE_not_mem`. -/
theorem smul_sqrtNeg_eq_ite_vendored (σ : Field.absoluteGaloisGroup ℚ) (D : ℕ) :
    σ • sqrtNeg D = (if σ ∈ galE D then 1 else -1) * sqrtNeg D := by
  split_ifs with h
  · rw [one_mul, mem_galE_iff_vendored.1 h]
  · rw [smul_sqrtNeg_of_not_mem_vendored h, neg_one_mul]

/-- `σ` fixes `√-D · √-D'` when it lies in both `Gal(ℚ̄/ℚ(√-D))`, `Gal(ℚ̄/ℚ(√-D'))` or in neither. On the proof path:
an element moving `√-D √-D'` lies in exactly one of them (`exists_mem_galE_not_mem`). -/
theorem smul_sqrtNeg_mul_of_iff_vendored {D D' : ℕ} {σ : Field.absoluteGaloisGroup ℚ} (h : σ ∈ galE D ↔ σ ∈ galE D') :
    σ • (sqrtNeg D * sqrtNeg D') = sqrtNeg D * sqrtNeg D' := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  have hτ : ∀ x, σ • x = τ x := fun x => rfl
  rw [hτ, map_mul, ← hτ, ← hτ, smul_sqrtNeg_eq_ite_vendored, smul_sqrtNeg_eq_ite_vendored]
  by_cases h1 : σ ∈ galE D
  · simp only [h1, h.1 h1, if_true, one_mul]
  · have h2 : σ ∉ galE D' := fun h' => h1 (h.2 h')
    simp only [h1, h2, if_false]; ring

/-- `σ` fixes `√-D · √-D' · √-D''` when it lies outside an even number of `Gal(ℚ̄/ℚ(√-D))`, `Gal(ℚ̄/ℚ(√-D'))`,
`Gal(ℚ̄/ℚ(√-D''))`. On the proof path: an element moving `√-D √-D' √-D''` lies outside an odd number of them
(`exists_mem_galE_not_mem`). -/
theorem smul_sqrtNeg_mul_mul_of_iff_vendored {D D' D'' : ℕ} {σ : Field.absoluteGaloisGroup ℚ}
    (h : σ ∈ galE D ↔ (σ ∈ galE D' ↔ σ ∈ galE D'')) :
    σ • (sqrtNeg D * sqrtNeg D' * sqrtNeg D'') = sqrtNeg D * sqrtNeg D' * sqrtNeg D'' := by
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  have hτ : ∀ x, σ • x = τ x := fun x => rfl
  rw [hτ, map_mul, map_mul, ← hτ, ← hτ, ← hτ, smul_sqrtNeg_eq_ite_vendored, smul_sqrtNeg_eq_ite_vendored, smul_sqrtNeg_eq_ite_vendored]
  by_cases h1 : σ ∈ galE D <;> by_cases h2 : σ ∈ galE D' <;> by_cases h3 : σ ∈ galE D'' <;>
    simp only [h1, h2, h3, if_true, if_false] <;> first | ring1 | exact absurd h (by tauto)

/-- **A group is not the union of three index-2 subgroups whose characters multiply to a nontrivial one.**
`P`, `Q`, `R` are memberships in subgroups of index at most 2 (`P (g h) ↔ (P g ↔ P h)`). If each misses some element and
some `s` lies in an even number of them, then some `x` lies in none. On the proof path it produces the element of
`exists_mem_galE_not_mem` from the three moved products. -/
theorem exists_not_three_vendored {G : Type*} [Group G] (P Q R : G → Prop)
    (hP : ∀ g h, P (g * h) ↔ (P g ↔ P h)) (hQ : ∀ g h, Q (g * h) ↔ (Q g ↔ Q h))
    (hR : ∀ g h, R (g * h) ↔ (R g ↔ R h))
    {a b c s : G} (ha : ¬ P a) (hb : ¬ Q b) (hc : ¬ R c) (hs : ¬ (P s ↔ (Q s ↔ R s))) :
    ∃ x, ¬ P x ∧ ¬ Q x ∧ ¬ R x := by
  obtain ⟨y, hyP, hyQ⟩ : ∃ y, ¬ P y ∧ ¬ Q y := by
    by_cases haQ : Q a
    · by_cases hbP : P b
      · exact ⟨a * b, by rw [hP]; tauto, by rw [hQ]; tauto⟩
      · exact ⟨b, hbP, hb⟩
    · exact ⟨a, ha, haQ⟩
  by_contra hno
  simp only [not_exists, not_and, not_not] at hno
  have hRy := hno y hyP hyQ
  have h1 := hno s
  have h2 := hno (y * s)
  have h3 := hno c
  have h4 := hno (y * c)
  have h5 := hno (c * s)
  have h6 := hno (y * c * s)
  simp only [hP, hQ, hR] at h2 h4 h5 h6
  clear hno hP hQ hR
  by_cases hPs : P s <;> by_cases hQs : Q s <;> by_cases hRs : R s <;> by_cases hPc : P c <;>
    by_cases hQc : Q c <;> simp_all

/-- **The element exists.** For `D, D', D'' > 0` with `D D'` and `D D''` not squares, some `x` lies in
`Gal(ℚ̄/ℚ(√-D'))` and `Gal(ℚ̄/ℚ(√-D''))` but not in `Gal(ℚ̄/ℚ(√-D))`: `√-D ∉ ℚ(√-D', √-D'')`. The products
`√-D √-D'`, `√-D √-D''` are not rational (their squares `D D'`, `D D''` are not rational squares), nor is
`√-D √-D' √-D''` (its square `-D D' D''` is negative), so some `σ` moves each (`exists_smul_ne_of_sq`); then
`exists_not_three`. On the proof path it is the element `sign_eq_four_fields` asks for. -/
theorem exists_mem_galE_not_mem_vendored {D D' D'' : ℕ} (hD : 0 < D) (hD' : 0 < D') (hD'' : 0 < D'')
    (h1 : ¬ IsSquare (D * D')) (h2 : ¬ IsSquare (D * D'')) :
    ∃ x, x ∈ galE D' ∧ x ∈ galE D'' ∧ x ∉ galE D := by
  have l : ∀ {E : ℕ}, 0 < E → ∀ g k : Field.absoluteGaloisGroup ℚ,
      g * k ∈ galE E ↔ (g ∈ galE E ↔ k ∈ galE E) :=
    fun hE _ _ => Subgroup.mul_mem_iff_of_index_two (index_galE hE)
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hD'q : (0 : ℚ) < D' := by exact_mod_cast hD'
  have hD''q : (0 : ℚ) < D'' := by exact_mod_cast hD''
  obtain ⟨a, ha⟩ : ∃ a, a ∉ galE D := by
    obtain ⟨σ, hσ⟩ := exists_smul_ne_of_sq_vendored (z := sqrtNeg D) (q := -(D : ℚ))
      (by rw [sqrtNeg_sq, map_neg, map_natCast])
      (fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r])
    exact ⟨σ, fun h => hσ (mem_galE_iff_vendored.1 h)⟩
  obtain ⟨b, hb⟩ : ∃ b, ¬ (b ∈ galE D ↔ b ∈ galE D') := by
    obtain ⟨σ, hσ⟩ := exists_smul_ne_of_sq_vendored (z := sqrtNeg D * sqrtNeg D') (q := ((D * D' : ℕ) : ℚ))
      (by rw [mul_pow, sqrtNeg_sq, sqrtNeg_sq, map_natCast]; push_cast; ring)
      (by rwa [Rat.isSquare_natCast_iff])
    exact ⟨σ, fun h => hσ (smul_sqrtNeg_mul_of_iff_vendored h)⟩
  obtain ⟨c, hc⟩ : ∃ c, ¬ (c ∈ galE D ↔ c ∈ galE D'') := by
    obtain ⟨σ, hσ⟩ := exists_smul_ne_of_sq_vendored (z := sqrtNeg D * sqrtNeg D'') (q := ((D * D'' : ℕ) : ℚ))
      (by rw [mul_pow, sqrtNeg_sq, sqrtNeg_sq, map_natCast]; push_cast; ring)
      (by rwa [Rat.isSquare_natCast_iff])
    exact ⟨σ, fun h => hσ (smul_sqrtNeg_mul_of_iff_vendored h)⟩
  obtain ⟨s, hs⟩ : ∃ s, ¬ (s ∈ galE D ↔ (s ∈ galE D' ↔ s ∈ galE D'')) := by
    obtain ⟨σ, hσ⟩ := exists_smul_ne_of_sq_vendored (z := sqrtNeg D * sqrtNeg D' * sqrtNeg D'')
      (q := -((D : ℚ) * D' * D''))
      (by rw [mul_pow, mul_pow, sqrtNeg_sq, sqrtNeg_sq, sqrtNeg_sq, map_neg, map_mul, map_mul, map_natCast,
        map_natCast, map_natCast]; ring)
      (fun ⟨r, hr⟩ => by nlinarith [mul_self_nonneg r, mul_pos (mul_pos hDq hD'q) hD''q])
    exact ⟨σ, fun h => hσ (smul_sqrtNeg_mul_mul_of_iff_vendored h)⟩
  have xnor : ∀ {E E' : ℕ}, 0 < E → 0 < E' → ∀ g k : Field.absoluteGaloisGroup ℚ,
      (g * k ∈ galE E ↔ g * k ∈ galE E') ↔ ((g ∈ galE E ↔ g ∈ galE E') ↔ (k ∈ galE E ↔ k ∈ galE E')) := by
    intro E E' hE hE' g k
    rw [l hE, l hE']
    by_cases a1 : g ∈ galE E <;> by_cases a2 : g ∈ galE E' <;> by_cases a3 : k ∈ galE E <;>
      by_cases a4 : k ∈ galE E' <;> simp [a1, a2, a3, a4]
  have hs' : ¬ (s ∈ galE D ↔ ((s ∈ galE D ↔ s ∈ galE D') ↔ (s ∈ galE D ↔ s ∈ galE D''))) := by
    by_cases a1 : s ∈ galE D <;> by_cases a2 : s ∈ galE D' <;> by_cases a3 : s ∈ galE D'' <;>
      simp_all
  obtain ⟨x, hx1, hx2, hx3⟩ := exists_not_three_vendored (fun σ => σ ∈ galE D) (fun σ => σ ∈ galE D ↔ σ ∈ galE D')
    (fun σ => σ ∈ galE D ↔ σ ∈ galE D'') (l hD) (xnor hD hD') (xnor hD hD'') ha hb hc hs'
  refine ⟨x, ?_, ?_, hx1⟩
  · by_contra h'; exact hx2 ⟨fun h => absurd h hx1, fun h => absurd h h'⟩
  · by_contra h'; exact hx3 ⟨fun h => absurd h hx1, fun h => absurd h h'⟩

/-- **The element exists, for distinct squarefree `D, D', D''`.** On the proof path it is the form
`QuadraticDescent`'s fields (squarefree `D`) give. -/
theorem exists_mem_galE_not_mem_of_squarefree_vendored {D D' D'' : ℕ} (hD : Squarefree D) (hD' : Squarefree D')
    (hD'' : Squarefree D'') (h1 : D ≠ D') (h2 : D ≠ D'') :
    ∃ x, x ∈ galE D' ∧ x ∈ galE D'' ∧ x ∉ galE D :=
  exists_mem_galE_not_mem_vendored (Nat.pos_of_ne_zero hD.ne_zero) (Nat.pos_of_ne_zero hD'.ne_zero)
    (Nat.pos_of_ne_zero hD''.ne_zero) (fun h => h1 (eq_of_isSquare_mul_vendored hD hD' h))
    (fun h => h2 (eq_of_isSquare_mul_vendored hD hD'' h))

/-- **The sign choice, one sign for two second fields.** With the inputs of `sign_choice_two_fields` for each of
`ℚ(√-D')`, `ℚ(√-D'')` and `ℚ(√-D''')`, `D D' D'' = s² D'''`, and `D D'`, `D D''` not squares, one `c` with `c² = 1` has `tr ρ' = c · tr ρ̃` on
`Gal(ℚ̄/ℚ(√-D'))` and `tr ρ'' = c · tr ρ̃` on `Gal(ℚ̄/ℚ(√-D''))`, both outside `Gal(ℚ̄/ℚ(√-D))`. On the proof path
it is the sign choice of `QuadraticDescent` for a pair of second fields: `ρ̃` (for `c = 1`) or `ρ̃ ⊗ χ_D` (for `c = -1`)
has trace `a p` at the primes inert in `ℚ(√-D)` and split in either. -/
theorem sign_choice_pair_vendored {n ℓ D D' D'' D''' s : ℕ} [Fact ℓ.Prime] (hn : 0 < n) (hD : 0 < D) (hD' : 0 < D')
    (hD'' : 0 < D'') (hs : D * D' * D'' = s ^ 2 * D''')
    (ρt : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρt : Continuous fun σ => (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (a : ℕ → ℚ)
    (htr : ∀ p, p.Prime → ¬ p ∣ 2 * D * ℓ → ∀ σ, σ ∈ galE D → IsFrobeniusAt σ p →
      Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (ρ' : galE D' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ' : Continuous fun h => (ρ' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (htr' : ∀ p, p.Prime → ¬ p ∣ 2 * D' * ℓ → ∀ σ : galE D', IsFrobeniusAt σ p →
      Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hK' : ((galE D).subgroupOf (galE D')).index = 2)
    (hirr' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D') =>
      (ρt ((κ : galE D') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hss' : IsTraceNondeg (ρ'.comp ((galE D).subgroupOf (galE D')).subtype))
    (ρ'' : galE D'' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ'' : Continuous fun h => (ρ'' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (htr'' : ∀ p, p.Prime → ¬ p ∣ 2 * D'' * ℓ → ∀ σ : galE D'', IsFrobeniusAt σ p →
      Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hK'' : ((galE D).subgroupOf (galE D'')).index = 2)
    (hirr'' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D'') =>
      (ρt ((κ : galE D'') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hss'' : IsTraceNondeg (ρ''.comp ((galE D).subgroupOf (galE D'')).subtype))
    (ρ''' : galE D''' →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ''' : Continuous fun h => (ρ''' h : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (htr''' : ∀ p, p.Prime → ¬ p ∣ 2 * D''' * ℓ → ∀ σ : galE D''', IsFrobeniusAt σ p →
      Matrix.trace (ρ''' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hK''' : ((galE D).subgroupOf (galE D''')).index = 2)
    (hirr''' : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (galE D).subgroupOf (galE D''') =>
      (ρt ((κ : galE D''') : Field.absoluteGaloisGroup ℚ) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (hss''' : IsTraceNondeg (ρ'''.comp ((galE D).subgroupOf (galE D''')).subtype))
    (hsq' : ¬ IsSquare (D * D')) (hsq'' : ¬ IsSquare (D * D'')) :
    ∃ c : PadicAlgCl ℓ, c * c = 1 ∧
      (∀ σ : galE D', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
        Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
          c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) ∧
      (∀ σ : galE D'', (σ : Field.absoluteGaloisGroup ℚ) ∉ galE D →
        Matrix.trace (ρ'' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
          c * Matrix.trace (ρt σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) := by
  have hpos : 0 < s ^ 2 * D''' := by rw [← hs]; positivity
  have hD''' : 0 < D''' := Nat.pos_of_ne_zero (by rintro rfl; simp at hpos)
  obtain ⟨x, hx', hx'', hx⟩ := exists_mem_galE_not_mem_vendored hD hD' hD'' hsq' hsq''
  obtain ⟨c', hc'1, hc'⟩ := sign_choice_two_fields_vendored hn hD hD' ρt hρt ρ' hρ' a htr htr' hK' hirr' hss'
  obtain ⟨c'', -, hc''⟩ := sign_choice_two_fields_vendored hn hD hD'' ρt hρt ρ'' hρ'' a htr htr'' hK'' hirr'' hss''
  obtain ⟨c''', -, hc'''⟩ := sign_choice_two_fields_vendored hn hD hD''' ρt hρt ρ''' hρ''' a htr htr''' hK''' hirr''' hss'''
  have he := sign_eq_four_fields_vendored hn hD hD' hD'' hs ρt ρ' hρ' ρ'' hρ'' ρ''' hρ''' a htr' htr'' htr''' c' c'' c'''
    hc' hc'' hc''' x hx' hx'' hx hirr' hirr''
  exact ⟨c', hc'1, hc', he ▸ hc''⟩

end RH.GluedGenus

#print axioms RH.GluedGenus.isTraceNondeg_of_span_top'_vendored
#print axioms RH.GluedGenus.sign_of_two_extensions_vendored
#print axioms RH.GluedGenus.eq_of_frob_open_vendored
#print axioms RH.GluedGenus.sign_choice_two_fields_vendored
#print axioms RH.GluedGenus.exists_trace_ne_zero_of_span_vendored
#print axioms RH.GluedGenus.trace_eq_two_fields_vendored
#print axioms RH.GluedGenus.trace_eq_zero_of_sign_ne_vendored
#print axioms RH.GluedGenus.sign_eq_of_span_three_vendored
#print axioms RH.GluedGenus.mem_galE_iff_vendored
#print axioms RH.GluedGenus.smul_sqrtNeg_vendored
#print axioms RH.GluedGenus.smul_sqrtNeg_of_not_mem_vendored
#print axioms RH.GluedGenus.mem_galE_of_mul_vendored
#print axioms RH.GluedGenus.range_inf_eq_range_subgroupOf_vendored
#print axioms RH.GluedGenus.sign_eq_four_fields_vendored
#print axioms RH.GluedGenus.eq_of_isSquare_mul_vendored
#print axioms RH.GluedGenus.exists_smul_ne_of_sq_vendored
#print axioms RH.GluedGenus.smul_sqrtNeg_eq_ite_vendored
#print axioms RH.GluedGenus.smul_sqrtNeg_mul_of_iff_vendored
#print axioms RH.GluedGenus.smul_sqrtNeg_mul_mul_of_iff_vendored
#print axioms RH.GluedGenus.exists_not_three_vendored
#print axioms RH.GluedGenus.exists_mem_galE_not_mem_vendored
#print axioms RH.GluedGenus.exists_mem_galE_not_mem_of_squarefree_vendored
#print axioms RH.GluedGenus.sign_choice_pair_vendored
