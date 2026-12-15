import Vendor.Whole.Dec15.FamilyNodes.QuadDescent
import Vendor.Whole.Dec14.ShellDoor.ShellDoor
import Vendor.Whole.Dec14.MassCongruence.MassCongruence
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily

/-!
# The twist mod 5040: what grh-compact's fields leave is one Dirichlet character, and it is unique

grh-compact attaches representations only over CM fields containing `ζ₅₀₄₀` (`StablyUnram`), so a representation of
`Gal(ℚ̄/ℚ)` built from it is seen only on `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` (`RH.RhoDelta.tear`, `wovenAt5040_iff`). The 14 December
work pinned the twist by the shells 2, 3, 5, 7 (`RH.ShellDoor.twist_eq_of_shells`) and by the mass congruence
(`RH.MassCongruence.twist_rigid_galois`), each stated for `ρ` against `ρ ⊗ galChar χ`. The shell-door notes name the
missing door: *the representations agreeing with a given `ρ` over `ℚ(ζ₅₀₄₀)` are the twists `ρ ⊗ galChar χ`*. It is
proved here, and the two uniqueness results are joined to it.

* `exists_twist_conj_of_normal` (any group, any normal subgroup `K`): two representations with equal traces on `K`, the
  first irreducible there, are conjugate up to a character trivial on `K` (Brauer–Nesbitt on `K`, from the port, then
  Schur). The second one's semisimplicity is not assumed: it follows (`span_eq_top_of_trace_eq`).
* `cyc_surjective` (the cyclotomic polynomial is irreducible over `ℚ`, `Normal.minpoly_eq_iff_mem_orbit`) and
  `exists_galChar`: a character of `Gal(ℚ̄/ℚ)` trivial on `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` is `galChar χ` for a Dirichlet character
  `χ` mod 5040.
* `twists_of_agree5040`: **the door.** Continuous representations agreeing in trace over `ℚ(ζ₅₀₄₀)`, the first
  irreducible there, are conjugate up to `ρ ⊗ galChar χ`.
* `conj_of_agree5040_shells`, `conj_of_agree5040_mass`: with the shells (unramified at 2, 3, 5, 7, `ShellInertia`), or
  with the mass congruence, the twist is trivial: the two are conjugate.
* `trace_eq_on_fixer_of_woven5040`: two continuous representations woven to `τ` over `ℚ(ζ₅₀₄₀)` agree in trace there
  (Chebotarev on the open fixer).
* `deligneDeltaShells_iff_mend`: given **one** continuous `ρ` woven to `τ` over `ℚ(ζ₅₀₄₀)`, irreducible there and
  unramified at the shells, a Deligne representation unramified at the shells exists exactly when `ρ` itself is mended.

What this does not do: produce `ρ`. Its existence (grh-compact over `E = ℚ(√-D, ζ₅₀₄₀)`, a transfer of `Δ` to a unitary
group, and the extension from `Gal(ℚ̄/E)` through the non-cyclic layer `ℚ(ζ₅₀₄₀)` to `Gal(ℚ̄/ℚ)`) stays a hypothesis, and
so does `Mend` (the traces at `p ≢ 1 (mod 5040)`): uniqueness does not give existence.
-/

set_option autoImplicit false

namespace RH.FamilyNodes

open RH.GluedGenus RH.RhoDelta RH.ShellDoor

/-! ## Schur for a normal subgroup -/

/-- **Schur for a normal subgroup.** Let `K` be normal in `G`, and `r₁`, `r₂` representations into `GL_ι(k)` (`k`
algebraically closed of characteristic 0) with equal traces on `K`, `r₁` irreducible on `K` (its image spans all
matrices). Then there are a character `c` of `G` trivial on `K` and `P` with `r₂(σ) = P (c(σ) r₁(σ)) P⁻¹` for all `σ`. -/
theorem exists_twist_conj_of_normal {G : Type} [Group G] (K : Subgroup G) [hKn : K.Normal]
    {ι : Type} [Fintype ι] [inst : DecidableEq ι] [Nonempty ι] {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    (r₁ r₂ : G →* Matrix.GeneralLinearGroup ι k)
    (hirr : Submodule.span k (Set.range fun κ : K => (r₁ κ : Matrix ι ι k)) = ⊤)
    (ht : ∀ κ : K, (r₂ κ : Matrix ι ι k).trace = (r₁ κ : Matrix ι ι k).trace) :
    ∃ c : G →* kˣ, (∀ κ : K, c κ = 1) ∧ ∃ P : Matrix.GeneralLinearGroup ι k,
      ∀ σ, r₂ σ = P * (Units.map (Matrix.scalar ι : k →+* Matrix ι ι k).toMonoidHom (c σ) * r₁ σ) * P⁻¹ := by
  obtain rfl : inst = Classical.decEq ι := Subsingleton.elim _ _
  have hirr2 : Submodule.span k (Set.range fun κ : K => (r₂ κ : Matrix ι ι k)) = ⊤ :=
    span_eq_top_of_trace_eq (r₁ := r₁.comp K.subtype) (r₂ := r₂.comp K.subtype) hirr ht
  have hss1 : IsTraceNondeg (r₁.comp K.subtype) := isTraceNondeg_of_span_top' hirr
  have hss : IsTraceNondeg (r₂.comp K.subtype) := isTraceNondeg_of_span_top' hirr2
  obtain ⟨P, hP⟩ := hss.exists_conj_of_trace_eq (AlgHom.id k (Matrix ι ι k))
    (ρ := (Units.coeHom _).comp (r₁.comp K.subtype)) hss1.hasSemiprimeSpan (fun κ => by simpa using ht κ)
  have hK2 : ∀ κ : K, r₂ κ = P * r₁ κ * P⁻¹ := fun κ => Units.ext (by
    have e := hP κ
    simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, Units.coeHom_apply, AlgHom.id_apply] at e
    rw [Units.val_mul, Units.val_mul, ← e, mul_assoc, Units.mul_inv, mul_one])
  obtain ⟨C, hC⟩ : ∃ C : G → Matrix.GeneralLinearGroup ι k, C = fun σ => (r₁ σ)⁻¹ * P⁻¹ * r₂ σ * P := ⟨_, rfl⟩
  have hcomm : ∀ σ (κ : K), C σ * r₁ κ = r₁ κ * C σ := fun σ κ => by
    have hc : σ * κ * σ⁻¹ ∈ K := hKn.conj_mem κ κ.2 σ
    have e1 : r₂ (σ * κ * σ⁻¹) = P * r₁ (σ * κ * σ⁻¹) * P⁻¹ := hK2 ⟨_, hc⟩
    simp only [map_mul, map_inv] at e1
    rw [hK2 κ] at e1
    simp only [hC]
    calc (r₁ σ)⁻¹ * P⁻¹ * r₂ σ * P * r₁ κ
        = (r₁ σ)⁻¹ * P⁻¹ * (r₂ σ * (P * r₁ κ * P⁻¹) * (r₂ σ)⁻¹) * r₂ σ * P := by group
      _ = (r₁ σ)⁻¹ * P⁻¹ * (P * (r₁ σ * r₁ κ * (r₁ σ)⁻¹) * P⁻¹) * r₂ σ * P := by rw [e1]
      _ = r₁ κ * ((r₁ σ)⁻¹ * P⁻¹ * r₂ σ * P) := by group
  have hscalar : ∀ σ, ∃ c : k, Matrix.scalar ι c = (C σ : Matrix ι ι k) := fun σ => by
    have hCall : ∀ y : Matrix ι ι k, Commute y (C σ : Matrix ι ι k) := by
      intro y
      have hy : y ∈ Submodule.span k (Set.range fun κ : K => (r₁ κ : Matrix ι ι k)) := hirr ▸ Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨κ, rfl⟩ := hm
        have := congrArg Units.val (hcomm σ κ)
        simp only [Units.val_mul] at this
        exact this.symm
      | zero => exact Commute.zero_left _
      | add a b _ _ ha hb => exact ha.add_left hb
      | smul c a _ ha => exact ha.smul_left c
    exact Matrix.mem_range_scalar_iff_commute_single'.2 fun i j => hCall _
  choose c hc using hscalar
  have hcent : ∀ σ (X : Matrix.GeneralLinearGroup ι k), C σ * X = X * C σ := fun σ X => Units.ext (by
    rw [Units.val_mul, Units.val_mul, ← hc σ]
    exact Matrix.scalar_commute _ (fun r => Commute.all _ r) _)
  have hCmul : ∀ σ τ, C (σ * τ) = C σ * C τ := fun σ τ => by
    have e1 : C (σ * τ) = (r₁ τ)⁻¹ * C σ * (P⁻¹ * r₂ τ * P) := by
      simp only [hC, map_mul, mul_inv_rev]; group
    rw [e1, ← hcent σ (r₁ τ)⁻¹]
    simp only [hC]; group
  have hc0 : ∀ σ, c σ ≠ 0 := fun σ h0 => (C σ).ne_zero (by rw [← hc σ, h0, map_zero])
  have hcmul : ∀ σ τ, c (σ * τ) = c σ * c τ := fun σ τ => by
    have e := congrArg Units.val (hCmul σ τ)
    rw [Units.val_mul, ← hc, ← hc, ← hc, ← map_mul] at e
    exact Matrix.scalar_inj.1 e
  have hC1 : ∀ κ : K, C κ = 1 := fun κ => by simp only [hC, hK2 κ]; group
  have hc1 : ∀ κ : K, c κ = 1 := fun κ => by
    have e := congrArg Units.val (hC1 κ)
    rw [← hc, Units.val_one, ← map_one (Matrix.scalar ι)] at e
    exact Matrix.scalar_inj.1 e
  let χ : G →* kˣ :=
    { toFun := fun σ => Units.mk0 (c σ) (hc0 σ)
      map_one' := Units.ext (by
        have := hc1 1
        simpa using this)
      map_mul' := fun σ τ => Units.ext (hcmul σ τ) }
  refine ⟨χ, fun κ => Units.ext (hc1 κ), P, fun σ => ?_⟩
  have hmap : Units.map (Matrix.scalar ι : k →+* Matrix ι ι k).toMonoidHom (χ σ) = C σ :=
    Units.ext (hc σ)
  rw [hmap, hcent σ (r₁ σ)]
  simp only [hC]; group

/-! ## The cyclotomic character mod 5040 is onto, and characters through it are Dirichlet characters -/

/-- `cyc` is onto `(ℤ/5040)ˣ`: the cyclotomic polynomial is irreducible over `ℚ`, so every primitive 5040th root of unity
is a conjugate of `ζ` (`Normal.minpoly_eq_iff_mem_orbit`). -/
theorem cyc_surjective : Function.Surjective cyc := by
  intro u
  set m := ((u : (ZMod 5040)ˣ) : ZMod 5040).val
  have hcop : Nat.Coprime m 5040 := ZMod.val_coe_unit_coprime u
  have hprim : IsPrimitiveRoot (zeta ^ m) 5040 := zeta_spec.pow_of_coprime m hcop
  have hmin : minpoly ℚ (zeta ^ m) = minpoly ℚ zeta := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hprim (by norm_num),
      ← Polynomial.cyclotomic_eq_minpoly_rat zeta_spec (by norm_num)]
  have hnorm := @IsAlgClosure.normal ℚ (AlgebraicClosure ℚ) _ _ (AlgebraicClosure.instAlgebra ℚ) inferInstance
  obtain ⟨σ, hσ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := ℚ) (E := AlgebraicClosure ℚ) (h := hnorm)
    (x := zeta ^ m) (y := zeta)).1 hmin
  refine ⟨σ, ?_⟩
  have h1 := cyc_spec σ zeta_spec.pow_eq_one
  have h2 : (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) zeta = zeta ^ m := hσ
  rw [h1] at h2
  have hfin : IsOfFinOrder zeta := isOfFinOrder_iff_pow_eq_one.2 ⟨5040, by norm_num, zeta_spec.pow_eq_one⟩
  have h3 := hfin.pow_inj_mod.1 h2
  rw [← zeta_spec.eq_orderOf] at h3
  apply Units.ext
  rw [← ZMod.natCast_zmod_val ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040), ← ZMod.natCast_zmod_val ((u : ZMod 5040))]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h3

/-- **A character trivial over `ℚ(ζ₅₀₄₀)` is a Dirichlet character mod 5040.** -/
theorem exists_galChar {ℓ : ℕ} [Fact ℓ.Prime] (ψ : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ)
    (hψ : ∀ σ, cyc σ = 1 → ψ σ = 1) : ∃ χ : DirichletCharacter (PadicAlgCl ℓ) 5040, galChar χ = ψ := by
  let χ₀ : (ZMod 5040)ˣ →* (PadicAlgCl ℓ)ˣ :=
    cyc.liftOfRightInverse (Function.surjInv cyc_surjective) (Function.rightInverse_surjInv cyc_surjective)
      ⟨ψ, fun σ hσ => hψ σ hσ⟩
  refine ⟨MulChar.ofUnitHom χ₀, MonoidHom.ext fun σ => Units.ext ?_⟩
  rw [galChar_apply, MulChar.ofUnitHom_coe]
  exact congrArg Units.val (MonoidHom.liftOfRightInverse_comp_apply cyc _ _ ⟨ψ, fun σ hσ => hψ σ hσ⟩ σ)

/-- `cyc σ = u` as soon as `σ ζ = ζ^u` for the chosen primitive 5040th root of unity `ζ`. -/
theorem cyc_eq_of_apply {σ : Field.absoluteGaloisGroup ℚ} {u : (ZMod 5040)ˣ}
    (h : (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) zeta = zeta ^ ((u : ZMod 5040)).val) :
    cyc σ = u := by
  have h1 := cyc_spec σ zeta_spec.pow_eq_one
  rw [h1] at h
  have hfin : IsOfFinOrder zeta := isOfFinOrder_iff_pow_eq_one.2 ⟨5040, by norm_num, zeta_spec.pow_eq_one⟩
  have h3 := hfin.pow_inj_mod.1 h
  rw [← zeta_spec.eq_orderOf] at h3
  apply Units.ext
  rw [← ZMod.natCast_zmod_val ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040), ← ZMod.natCast_zmod_val ((u : ZMod 5040))]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h3

/-- `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` is the kernel of `cyc`, the stabilizer of `ζ`. -/
theorem mem_ker_cyc_iff {σ : Field.absoluteGaloisGroup ℚ} :
    σ ∈ cyc.ker ↔ σ ∈ MulAction.stabilizer (Field.absoluteGaloisGroup ℚ) zeta := by
  have : Fact (1 < 5040) := ⟨by norm_num⟩
  rw [MonoidHom.mem_ker, MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    have h1 := cyc_spec σ zeta_spec.pow_eq_one
    rw [h, Units.val_one, ZMod.val_one, pow_one] at h1
    exact h1
  · intro h
    apply cyc_eq_of_apply
    rw [Units.val_one, ZMod.val_one, pow_one]
    exact h

/-- `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` is open. -/
theorem isOpen_ker_cyc : IsOpen (cyc.ker : Set (Field.absoluteGaloisGroup ℚ)) := by
  have e : (cyc.ker : Set (Field.absoluteGaloisGroup ℚ)) =
      (MulAction.stabilizer (Field.absoluteGaloisGroup ℚ) zeta : Set (Field.absoluteGaloisGroup ℚ)) :=
    Set.ext fun _ => mem_ker_cyc_iff
  rw [e]
  exact stabilizer_isOpen_of_isIntegral (K := ℚ) (L := AlgebraicClosure ℚ) zeta

/-- Conjugation does not change the trace. -/
theorem trace_conj_GL {ι : Type} [Fintype ι] [DecidableEq ι] {k : Type} [Field k]
    (P X : Matrix.GeneralLinearGroup ι k) :
    ((P⁻¹ * X * P : Matrix.GeneralLinearGroup ι k) : Matrix ι ι k).trace = (X : Matrix ι ι k).trace := by
  rw [Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.one_mul]

/-! ## The door, and the twist pinned -/

section Door

attribute [local instance 2000] instDecidableEqFin

variable {n ℓ : ℕ} [Fact ℓ.Prime]

/-- **Agreement over `ℚ(ζ₅₀₄₀)` from Frobenius traces.** Two continuous representations of `Gal(ℚ̄/ℚ)` whose Frobenius
elements at the primes `p ≡ 1 (mod 5040)` outside `S` have the same traces `a p` agree in trace on all of
`Gal(ℚ̄/ℚ(ζ₅₀₄₀))` (Chebotarev on the open subgroup; a Frobenius element there lies over `p ≡ 1 (mod 5040)` or over
2, 3, 5, 7). -/
theorem trace_eq_on_ker_of_woven5040 (ρ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hc : Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hc' : Continuous (fun σ => (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (a : ℕ → ℚ) (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD 5040] → WovenAt ρ a p)
    (h' : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD 5040] → WovenAt ρ' a p) :
    ∀ σ, cyc σ = 1 → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  have heq := eq_of_frob_open_vendored isOpen_ker_cyc
    (f₁ := fun u : cyc.ker => Matrix.trace (ρ' u : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (f₂ := fun u : cyc.ker => Matrix.trace (ρ u : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc'.comp continuous_subtype_val).matrix_trace (hc.comp continuous_subtype_val).matrix_trace
    (S ∪ {2, 3, 5, 7}) (fun p hp hpS σ hσ => by
      have hpS' : p ∉ S := fun hm => hpS (Finset.mem_union_left _ hm)
      have hp57 : p ∉ ({2, 3, 5, 7} : Finset ℕ) := fun hm => hpS (Finset.mem_union_right _ hm)
      have hpN := RH.MassCongruence.prime_not_dvd_5040 hp hp57
      have hcyc := RH.MassCongruence.cyc_frob hp hσ hpN
      rw [MonoidHom.mem_ker.1 σ.2, Units.val_one] at hcyc
      have h1 : p ≡ 1 [MOD 5040] := ((ZMod.natCast_eq_natCast_iff p 1 5040).1 (by rw [← hcyc]; simp)).symm.symm
      show Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
      rw [h' p hp hpS' h1 σ hσ, h p hp hpS' h1 σ hσ])
  intro σ hσ
  exact congrFun heq ⟨σ, hσ⟩

/-- **The door.** Continuous representations `ρ`, `ρ'` of `Gal(ℚ̄/ℚ)` with equal traces on `Gal(ℚ̄/ℚ(ζ₅₀₄₀))`, `ρ`
irreducible there, are conjugate up to a twist by a Dirichlet character mod 5040: `ρ' = P (ρ ⊗ galChar χ) P⁻¹`. -/
theorem twists_of_agree5040 (hn : 0 < n)
    (ρ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hirr : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : cyc.ker => (ρ κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (ht : ∀ σ, cyc σ = 1 → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) :
    ∃ χ : DirichletCharacter (PadicAlgCl ℓ) 5040, ∃ P : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ),
      ∀ σ, ρ' σ = P * twist ρ (galChar χ) σ * P⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨c, hc1, P, hP⟩ := exists_twist_conj_of_normal cyc.ker ρ ρ' hirr (fun κ => ht κ (MonoidHom.mem_ker.1 κ.2))
  obtain ⟨χ, hχ⟩ := exists_galChar c (fun σ hσ => hc1 ⟨σ, MonoidHom.mem_ker.2 hσ⟩)
  refine ⟨χ, P, fun σ => ?_⟩
  rw [hP σ]
  congr 2
  apply Units.ext
  show ((Units.map (Matrix.scalar (Fin n) : PadicAlgCl ℓ →+* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).toMonoidHom (c σ) *
    ρ σ : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
    ((scalarGL n ℓ (galChar χ σ) * ρ σ : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) :
      Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
  rw [Units.val_mul, Units.val_mul, scalarGL_val, hχ]
  rfl

/-- **The shells pin the twist.** In the setting of `twists_of_agree5040`, if `ρ` and `ρ'` are both unramified at 2, 3, 5
and 7, and the inertia at each fills its shell (`ShellInertia`), they are conjugate. -/
theorem conj_of_agree5040_shells (hn : 0 < n)
    (ρ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hirr : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : cyc.ker => (ρ κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (ht : ∀ σ, cyc σ = 1 → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hS2 : ShellInertia 2) (hS3 : ShellInertia 3) (hS5 : ShellInertia 5) (hS7 : ShellInertia 7)
    (hρ : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), UnramifiedAt ρ p)
    (hρ' : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), UnramifiedAt ρ' p) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), ∀ σ, ρ' σ = P * ρ σ * P⁻¹ := by
  obtain ⟨χ, P, hP⟩ := twists_of_agree5040 hn ρ ρ' hirr ht
  have hun : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), UnramifiedAt (twist ρ (galChar χ)) p := fun p hp σ hσ => by
    have e := hP σ
    rw [hρ' p hp σ hσ] at e
    calc twist ρ (galChar χ) σ = P⁻¹ * (P * twist ρ (galChar χ) σ * P⁻¹) * P := by group
      _ = 1 := by rw [← e]; group
  obtain ⟨-, htw⟩ := twist_eq_of_shells hn ρ χ hS2 hS3 hS5 hS7 (hρ 2 (by simp)) (hρ 3 (by simp)) (hρ 5 (by simp))
    (hρ 7 (by simp)) (hun 2 (by simp)) (hun 3 (by simp)) (hun 5 (by simp)) (hun 7 (by simp))
  exact ⟨P, fun σ => by rw [hP σ, htw]⟩

/-- **The mass congruence pins the twist.** In the setting of `twists_of_agree5040`, if `ρ` and `ρ'` are woven outside
`S` to integer traces `a`, `b` that both obey `ℓ' ∣ 1 + p^m − ·` at the primes `p ≡ 1 (mod ℓ')` (`ℓ'` an odd prime prime
to 5040; 691 at rank 16, the mass primes at rank 24), and Frobenius elements exist there, they are conjugate. -/
theorem conj_of_agree5040_mass {ℓ' m : ℕ} (hℓ' : ℓ'.Prime) (hℓ'2 : ℓ' ≠ 2) (hcop : Nat.Coprime 5040 ℓ') (hn : 0 < n)
    (ρ ρ' : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hirr : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : cyc.ker => (ρ κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤)
    (ht : ∀ σ, cyc σ = 1 → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
      Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (a b : ℕ → ℤ) (S : Finset ℕ) (hfrob : ∀ p, p.Prime → p ∉ S → ∃ σ, IsFrobeniusAt σ p)
    (hρ : ∀ p, p.Prime → p ∉ S → WovenAt ρ (fun q => (a q : ℚ)) p)
    (hρ' : ∀ p, p.Prime → p ∉ S → WovenAt ρ' (fun q => (b q : ℚ)) p)
    (ha : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD ℓ'] → (ℓ' : ℤ) ∣ 1 + (p : ℤ) ^ m - a p)
    (hb : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD ℓ'] → (ℓ' : ℤ) ∣ 1 + (p : ℤ) ^ m - b p) :
    ∃ P : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), ∀ σ, ρ' σ = P * ρ σ * P⁻¹ := by
  obtain ⟨χ, P, hP⟩ := twists_of_agree5040 hn ρ ρ' hirr ht
  have hχρ : ∀ p, p.Prime → p ∉ S → WovenAt (twist ρ (galChar χ)) (fun q => (b q : ℚ)) p := fun p hp hS σ hσ => by
    have e : twist ρ (galChar χ) σ = P⁻¹ * ρ' σ * P := by rw [hP σ]; group
    rw [e, trace_conj_GL]
    exact hρ' p hp hS σ hσ
  have hχ := RH.MassCongruence.twist_rigid_galois hℓ' hℓ'2 hcop ρ χ a b S hfrob hρ hχρ ha hb
  subst hχ
  refine ⟨P, fun σ => ?_⟩
  rw [hP σ]
  congr 2
  apply Units.ext
  rw [twist_apply, galChar_apply, MulChar.one_apply_coe, one_smul]

/-! ## Rank 16: Deligne's representation, given one extension unramified at the shells -/

/-- Deligne's `ρ_Δ` with what the shell door uses of it: continuous, woven to `τ` outside a finite set, and unramified
at 2, 3, 5, 7 (true of Deligne's representation for `ℓ ∉ {2, 3, 5, 7}`; cited, not proved here). -/
def DeligneDeltaShells (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∃ (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ),
    Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) ∧
    (∀ p, p.Prime → p ∉ S → WovenAt ρ (fun q => (RH.Rank16Holonomy.tau q : ℚ)) p) ∧
    ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), UnramifiedAt ρ p

theorem deligneDelta_of_shells {ℓ : ℕ} [Fact ℓ.Prime] (h : DeligneDeltaShells ℓ) :
    RH.Rank16Holonomy.DeligneDelta ℓ := by
  obtain ⟨ρ, S, hc, hw, -⟩ := h
  exact ⟨ρ, S, hc, fun p hp hS σ hσ => hw p hp hS σ hσ⟩

/-- **The shell extension decides `ρ_Δ`.** Let `ρ` be one continuous representation of `Gal(ℚ̄/ℚ)` woven to `τ` over
`ℚ(ζ₅₀₄₀)` (`WovenAt5040`), irreducible on `Gal(ℚ̄/ℚ(ζ₅₀₄₀))` and unramified at 2, 3, 5, 7 (the existence half: what
grh-compact over `ℚ(√-D, ζ₅₀₄₀)`, a transfer of `Δ`, and an extension through the `ζ₅₀₄₀` layer would supply). With the
shell inertia, a Deligne representation unramified at the shells exists exactly when `ρ` itself is mended: no other twist
can serve, and `ρ` is the only candidate. -/
theorem deligneDeltaShells_iff_mend
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hc : Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ)))) (hw : WovenAt5040 ρ S)
    (hirr : Submodule.span (PadicAlgCl ℓ)
      (Set.range fun κ : cyc.ker => (ρ κ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))) = ⊤)
    (hun : ∀ p ∈ ({2, 3, 5, 7} : Finset ℕ), UnramifiedAt ρ p)
    (hS2 : ShellInertia 2) (hS3 : ShellInertia 3) (hS5 : ShellInertia 5) (hS7 : ShellInertia 7) :
    DeligneDeltaShells ℓ ↔ ∃ S', Mend ρ S' := by
  constructor
  · rintro ⟨ρ', S', hc', hw', hun'⟩
    have ht := trace_eq_on_ker_of_woven5040 ρ ρ' hc hc' (fun q => (RH.Rank16Holonomy.tau q : ℚ)) (S ∪ S')
      (fun p hp hpS h1 => hw p hp (fun hm => hpS (Finset.mem_union_left _ hm)) h1)
      (fun p hp hpS _ => hw' p hp (fun hm => hpS (Finset.mem_union_right _ hm)))
    obtain ⟨P, hP⟩ := conj_of_agree5040_shells (by norm_num) ρ ρ' hirr ht hS2 hS3 hS5 hS7 hun hun'
    refine ⟨S', fun p hp hpS _ σ hσ => ?_⟩
    have e : ρ σ = P⁻¹ * ρ' σ * P := by rw [hP σ]; group
    rw [e, trace_conj_GL]
    exact hw' p hp hpS σ hσ
  · rintro ⟨S', hm⟩
    refine ⟨ρ, S ∪ S', hc, fun p hp hpS => ?_, hun⟩
    by_cases h1 : p ≡ 1 [MOD 5040]
    · exact hw p hp (fun h => hpS (Finset.mem_union_left _ h)) h1
    · exact hm p hp (fun h => hpS (Finset.mem_union_right _ h)) h1

/-! ## The same over `ℚ(√-D)`: the uniqueness half of `Twist5040` -/

/-- A Galois element fixes one primitive 5040th root of unity exactly when `cyc` sends it to `1`. -/
theorem cyc_eq_one_iff_fix {σ : Field.absoluteGaloisGroup ℚ} {ζ' : AlgebraicClosure ℚ} (hζ' : IsPrimitiveRoot ζ' 5040) :
    cyc σ = 1 ↔ (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) ζ' = ζ' := by
  have : Fact (1 < 5040) := ⟨by norm_num⟩
  have h1 := cyc_spec σ hζ'.pow_eq_one
  constructor
  · intro h
    rw [h1, h, Units.val_one, ZMod.val_one, pow_one]
  · intro h
    rw [h1] at h
    have hfin : IsOfFinOrder ζ' := isOfFinOrder_iff_pow_eq_one.2 ⟨5040, by norm_num, hζ'.pow_eq_one⟩
    have h3 := hfin.pow_inj_mod.1 (h.trans (pow_one ζ').symm)
    rw [← hζ'.eq_orderOf] at h3
    apply Units.ext
    rw [← ZMod.natCast_zmod_val ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040), Units.val_one, ← Nat.cast_one]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h3

/-- `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` is normal in `Gal(ℚ̄/ℚ(√-D))`. -/
theorem galE5040_normal (D : ℕ) : ((RH.ShtukaFamily.galE5040 D).subgroupOf (galE D)).Normal := by
  have hz : IsPrimitiveRoot RH.ShtukaFamily.zeta5040 5040 := Classical.choose_spec RH.ShtukaFamily.exists_zeta5040
  constructor
  intro κ hκ g
  rw [Subgroup.mem_subgroupOf] at hκ ⊢
  obtain ⟨-, hκz⟩ := Subgroup.mem_inf.1 hκ
  refine Subgroup.mem_inf.2 ⟨(g * κ * g⁻¹ : galE D).2, ?_⟩
  rw [MulAction.mem_stabilizer_iff] at hκz ⊢
  have hc : cyc ((κ : galE D) : Field.absoluteGaloisGroup ℚ) = 1 := (cyc_eq_one_iff_fix hz).2 hκz
  have hc' : cyc (((g * κ * g⁻¹ : galE D)) : Field.absoluteGaloisGroup ℚ) = 1 := by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hc, mul_one, mul_inv_cancel]
  exact (cyc_eq_one_iff_fix hz).1 hc'

/-- `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` is open. -/
theorem isOpen_galE5040 (D : ℕ) :
    IsOpen (RH.ShtukaFamily.galE5040 D : Set (Field.absoluteGaloisGroup ℚ)) := by
  rw [RH.ShtukaFamily.galE5040, Subgroup.coe_inf]
  exact (isOpen_galE D).inter (stabilizer_isOpen_of_isIntegral (K := ℚ) (L := AlgebraicClosure ℚ) _)

/-- **The uniqueness half of `Twist5040`.** Two continuous representations of `Gal(ℚ̄/ℚ(√-D))` with the same Frobenius
traces `a p` at the elements of `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))` (`p ∤ 2Dℓ·5040`), the first irreducible on that subgroup, are
conjugate up to a character of `Gal(ℚ̄/ℚ(√-D))` trivial on `Gal(ℚ̄/ℚ(√-D, ζ₅₀₄₀))`: a Dirichlet character mod 5040 read on
`ℚ(√-D)`. So the representation `Twist5040` asks for, if it exists, is unique up to that twist; which twist has the traces
`a p` at the other primes is the arithmetic content of the node. -/
theorem twist5040_unique {D : ℕ} (hn : 0 < n)
    (ρ ρ' : galE D →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hc : Continuous (fun σ => (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (hc' : Continuous (fun σ => (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))))
    (a : ℕ → ℚ) (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ S → ∀ σ : galE D, (σ : Field.absoluteGaloisGroup ℚ) ∈ RH.ShtukaFamily.galE5040 D →
      IsFrobeniusAt σ p → Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (h' : ∀ p, p.Prime → p ∉ S → ∀ σ : galE D, (σ : Field.absoluteGaloisGroup ℚ) ∈ RH.ShtukaFamily.galE5040 D →
      IsFrobeniusAt σ p → Matrix.trace (ρ' σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = algebraMap ℚ (PadicAlgCl ℓ) (a p))
    (hirr : Submodule.span (PadicAlgCl ℓ) (Set.range fun κ : (RH.ShtukaFamily.galE5040 D).subgroupOf (galE D) =>
      (ρ κ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) = ⊤) :
    ∃ c : galE D →* (PadicAlgCl ℓ)ˣ, (∀ κ : (RH.ShtukaFamily.galE5040 D).subgroupOf (galE D), c κ = 1) ∧
      ∃ P : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ), ∀ σ, ρ' σ =
        P * (Units.map (Matrix.scalar (Fin n) : PadicAlgCl ℓ →+* Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)).toMonoidHom (c σ) *
          ρ σ) * P⁻¹ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have := galE5040_normal D
  have heq := eq_of_frob_open_vendored (isOpen_galE5040 D)
    (f₁ := fun u => Matrix.trace (ρ' ⟨u.1, (Subgroup.mem_inf.1 u.2).1⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (f₂ := fun u => Matrix.trace (ρ ⟨u.1, (Subgroup.mem_inf.1 u.2).1⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)))
    (hc'.comp (continuous_subtype_val.subtype_mk _)).matrix_trace
    (hc.comp (continuous_subtype_val.subtype_mk _)).matrix_trace S (fun p hp hpS σ hσ => by
      show Matrix.trace (ρ' ⟨σ.1, _⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) =
        Matrix.trace (ρ ⟨σ.1, _⟩ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))
      rw [h' p hp hpS ⟨σ.1, (Subgroup.mem_inf.1 σ.2).1⟩ σ.2 hσ, h p hp hpS ⟨σ.1, (Subgroup.mem_inf.1 σ.2).1⟩ σ.2 hσ])
  exact exists_twist_conj_of_normal _ ρ ρ' hirr fun κ =>
    congrFun heq ⟨((κ : galE D) : Field.absoluteGaloisGroup ℚ), Subgroup.mem_subgroupOf.1 κ.2⟩

end Door

end RH.FamilyNodes
