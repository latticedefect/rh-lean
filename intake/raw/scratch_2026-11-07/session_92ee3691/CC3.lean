import Vendor.FLT.Theorems.Thm_Submodule_mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox
import Definitions.Def_QuaternionAlgebra_ClassSetHecke

/-!
# The Hecke coset conditions at `ℓ ∤ N`: hsub and hsep (2026-11-06)

Tom: "Yes, coset conditions". For an Eichler order `Λ' ≤ R` with `N R ⊆ Λ'` and no place dividing both `ℓ` and `N`,
`primeHeckeSet_subset`: FLT's `primeHeckeSet Λ' ℓ ⊆ primeHeckeSet R ℓ` (the hypothesis `hsub` of
`heckeIncidence_forget`). Through the sealed box splitting `Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox`:
at places above `ℓ` the two local boxes agree (`localBox_le_of_unit`, `N` a unit there); elsewhere `ℓ` is a unit
(`natCast_inv_mem_integers`, `mem_localBox_of_natCast_smul`, `inv_natCast_smul_mem_localBox`). `primeHeckeSet_sep`
(hsep): for an order `Λ'`, two elements of its Hecke set in the same coset of `finiteIdeleStabilizer R` are in the same
coset of `finiteIdeleStabilizer Λ'`; via `singleAdele` (the adele supported at one place) and
`localBox_mul_of_mem_stabilizer` (a global stabiliser of the box preserves every local box). Open: `hsurj`.
Intake (not built). Pure trio.
-/

open scoped TensorProduct Quaternion Pointwise
open IsDedekindDomain NumberField QuaternionAlgebra Submodule

namespace RH.FLTLaws

variable {a b : ℚ}

/-- An integer not in `v` is a unit of `O_v`. -/
theorem natCast_inv_mem_integers (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) :
    (n : v.adicCompletion ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ ∧ (n : v.adicCompletion ℚ) ≠ 0 := by
  have h := HeightOneSpectrum.valuedAdicCompletion_eq_valuation (K := ℚ) v (n : 𝓞 ℚ)
  rw [HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_eq_one_iff.mpr hn] at h
  have h1 : Valued.v (n : v.adicCompletion ℚ) = 1 := by simpa using h
  refine ⟨(HeightOneSpectrum.mem_adicCompletionIntegers _ _ v).mpr ?_, fun h0 => by simp [h0] at h1⟩
  rw [map_inv₀, h1, inv_one]

/-- The global box is monotone in the lattice. -/
theorem finiteAdeleBox_mono {D : Type*} [Ring D] [Algebra ℚ D] {Λ Λ' : Submodule ℤ D} (h : Λ' ≤ Λ) :
    finiteAdeleBox Λ' ≤ finiteAdeleBox Λ := by
  apply AddSubgroup.closure_mono
  rintro x ⟨z, hz, c, hc, rfl⟩
  exact ⟨z, h hz, c, hc, rfl⟩

/-- The local box is monotone in the lattice. -/
theorem localBox_mono {D : Type*} [Ring D] [Algebra ℚ D] {Λ Λ' : Submodule ℤ D} (h : Λ' ≤ Λ)
    (v : HeightOneSpectrum (𝓞 ℚ)) : localBox Λ' v ≤ localBox Λ v := by
  apply AddSubgroup.closure_mono
  rintro x ⟨z, hz, c, hc, rfl⟩
  exact ⟨z, h hz, c, hc, rfl⟩

/-- If `N Λ ⊆ Λ'` and `N` is a unit at `v`, the local box of `Λ` lies in that of `Λ'`. -/
theorem localBox_le_of_unit {D : Type*} [Ring D] [Algebra ℚ D] {Λ Λ' : Submodule ℤ D} (N : ℕ)
    (hN : ∀ z ∈ Λ, (N : ℤ) • z ∈ Λ') {v : HeightOneSpectrum (𝓞 ℚ)}
    (hNv : ((N : v.adicCompletion ℚ))⁻¹ ∈ v.adicCompletionIntegers ℚ) (hN0 : (N : v.adicCompletion ℚ) ≠ 0) :
    localBox Λ v ≤ localBox Λ' v := by
  apply (AddSubgroup.closure_le _).mpr
  rintro x ⟨z, hz, c, hc, rfl⟩
  refine AddSubgroup.subset_closure ⟨(N : ℤ) • z, hN z hz, (N : v.adicCompletion ℚ)⁻¹ * c, mul_mem hNv hc, ?_⟩
  rw [TensorProduct.smul_tmul]
  congr 1
  rw [zsmul_eq_mul, ← mul_assoc, Int.cast_natCast, mul_inv_cancel₀ hN0, one_mul]

/-- The local box is stable under multiplication by `1 ⊗ c`, `c` integral at `v`. -/
theorem one_tmul_mul_mem_localBox {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D}
    {v : HeightOneSpectrum (𝓞 ℚ)} {c : v.adicCompletion ℚ}
    (hc : c ∈ v.adicCompletionIntegers ℚ) {x : D ⊗[ℚ] v.adicCompletion ℚ} (hx : x ∈ localBox Λ v) :
    ((1 : D) ⊗ₜ[ℚ] c) * x ∈ localBox Λ v := by
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz, c', hc', rfl⟩ := hy
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact AddSubgroup.subset_closure ⟨z, hz, c * c', mul_mem hc hc', rfl⟩
  | zero => simp
  | add y w _ _ hy hw => rw [mul_add]; exact add_mem hy hw
  | neg y _ hy => rw [mul_neg]; exact neg_mem hy

/-- A rational scalar on `D ⊗ K_v` is multiplication by `1 ⊗ q`. -/
theorem rat_smul_eq_one_tmul_mul {D : Type*} [Ring D] [Algebra ℚ D] {v : HeightOneSpectrum (𝓞 ℚ)} (q : ℚ)
    (w : D ⊗[ℚ] v.adicCompletion ℚ) : q • w = ((1 : D) ⊗ₜ[ℚ] (q : v.adicCompletion ℚ)) * w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul z c =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
    congr 1
    rw [Algebra.smul_def, eq_ratCast]
  | add x y hx hy => rw [smul_add, hx, hy, mul_add]

/-- Dividing by an integer unit at `v` stays in the local box. -/
theorem mem_localBox_of_natCast_smul {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D}
    {v : HeightOneSpectrum (𝓞 ℚ)} (n : ℕ) (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) {w : D ⊗[ℚ] v.adicCompletion ℚ}
    (hw : (n : ℚ) • w ∈ localBox Λ v) : w ∈ localBox Λ v := by
  obtain ⟨hi, h0⟩ := natCast_inv_mem_integers v n hn
  have := one_tmul_mul_mem_localBox hi hw
  rwa [rat_smul_eq_one_tmul_mul, Rat.cast_natCast, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    inv_mul_cancel₀ h0, ← Algebra.TensorProduct.one_def, one_mul] at this

/-- Multiplying by `1/n`, `n` an integer unit at `v`, stays in the local box. -/
theorem inv_natCast_smul_mem_localBox {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D}
    {v : HeightOneSpectrum (𝓞 ℚ)} (n : ℕ) (hn : (n : 𝓞 ℚ) ∉ v.asIdeal) {w : D ⊗[ℚ] v.adicCompletion ℚ}
    (hw : w ∈ localBox Λ v) : (n : ℚ)⁻¹ • w ∈ localBox Λ v := by
  obtain ⟨hi, -⟩ := natCast_inv_mem_integers v n hn
  have hc : (((n : ℚ)⁻¹ : ℚ) : v.adicCompletion ℚ) = (n : v.adicCompletion ℚ)⁻¹ := by
    rw [← eq_ratCast (algebraMap ℚ (v.adicCompletion ℚ)), map_inv₀, map_natCast]
  rw [rat_smul_eq_one_tmul_mul, hc]
  exact one_tmul_mul_mem_localBox hi hw

/-- **hsub: the Hecke set of the Eichler order lies in that of the maximal order** at `ℓ ∤ N`. `Λ' ≤ R`, `N R ⊆ Λ'`,
and no place divides both `ℓ` and `N`. -/
theorem primeHeckeSet_subset (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg' : Λ'.FG) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (N ℓ : ℕ) (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal) :
    primeHeckeSet Λ' ℓ ⊆ primeHeckeSet R ℓ := by
  intro h hh
  rw [mem_primeHeckeSet_iff] at hh ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hh
  have hspanR : Submodule.span ℚ (R : Set ℍ[ℚ, a, b]) = ⊤ :=
    top_unique (hspan' ▸ Submodule.span_mono hle)
  have split' := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox Λ' hfg' hspan'
  have splitR := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox R hfg hspanR
  refine ⟨finiteAdeleBox_mono hle h1, finiteAdeleBox_mono hle h2, fun h3' => h3 ?_, fun h4' => h4 ?_⟩
  · rw [split']
    intro v
    by_cases hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal
    · obtain ⟨hNi, hN0⟩ := natCast_inv_mem_integers v N (hcop v hv)
      exact localBox_le_of_unit N hN hNi hN0 ((splitR _).mp h3' v)
    · have e := (split' _).mp h2 v
      rw [map_smul] at e
      exact mem_localBox_of_natCast_smul ℓ hv e
  · rw [split']
    intro v
    by_cases hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal
    · obtain ⟨hNi, hN0⟩ := natCast_inv_mem_integers v N (hcop v hv)
      exact localBox_le_of_unit N hN hNi hN0 ((splitR _).mp h4' v)
    · rw [map_smul]
      exact inv_natCast_smul_mem_localBox ℓ hv ((split' _).mp h1 v)


open Classical in
/-- The finite adele with component `c` at `v` and `0` elsewhere. -/
noncomputable def singleAdele (v : HeightOneSpectrum (𝓞 ℚ)) (c : v.adicCompletion ℚ) :
    FiniteAdeleRing (𝓞 ℚ) ℚ :=
  RestrictedProduct.mk (A := fun w : HeightOneSpectrum (𝓞 ℚ) =>
      ((w.adicCompletionIntegers ℚ : ValuationSubring _) : Set (w.adicCompletion ℚ)))
    (Pi.single (M := fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ) v c) (by
      refine Filter.eventually_cofinite.mpr ((Set.finite_singleton v).subset ?_)
      intro w hw
      by_contra hne
      apply hw
      show Pi.single (M := fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ) v c w ∈
        (w.adicCompletionIntegers ℚ : Set (w.adicCompletion ℚ))
      rw [Pi.single_eq_of_ne hne]
      exact zero_mem (w.adicCompletionIntegers ℚ))

open Classical in
theorem singleAdele_self (v : HeightOneSpectrum (𝓞 ℚ)) (c : v.adicCompletion ℚ) : singleAdele v c v = c := by
  show Pi.single (M := fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ) v c v = c
  exact Pi.single_eq_same v c

open Classical in
theorem singleAdele_ne {v w : HeightOneSpectrum (𝓞 ℚ)} (hw : w ≠ v) (c : v.adicCompletion ℚ) :
    singleAdele v c w = 0 := by
  show Pi.single (M := fun w : HeightOneSpectrum (𝓞 ℚ) => w.adicCompletion ℚ) v c w = 0
  exact Pi.single_eq_of_ne hw c

theorem singleAdele_integral {v : HeightOneSpectrum (𝓞 ℚ)} {c : v.adicCompletion ℚ}
    (hc : c ∈ v.adicCompletionIntegers ℚ) (w : HeightOneSpectrum (𝓞 ℚ)) :
    singleAdele v c w ∈ w.adicCompletionIntegers ℚ := by
  by_cases hw : w = v
  · subst hw; rw [singleAdele_self]; exact hc
  · rw [singleAdele_ne hw]; exact zero_mem _

/-- **Global stabiliser ⟹ local stabiliser.** If `u` stabilises the global box of `Λ`, then `u_v` maps the local box
of `Λ` at `v` into itself. -/
theorem localBox_mul_of_mem_stabilizer {D : Type*} [Ring D] [Algebra ℚ D] (Λ : Submodule ℤ D) (hfg : Λ.FG)
    (hspan : Submodule.span ℚ (Λ : Set D) = ⊤) {u : (D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ}
    (hu : u ∈ finiteIdeleStabilizer Λ) (v : HeightOneSpectrum (𝓞 ℚ)) {y : D ⊗[ℚ] v.adicCompletion ℚ}
    (hy : y ∈ localBox Λ v) : finiteAdeleEvalAt D v (u : D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * y ∈ localBox Λ v := by
  have hsplit := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox Λ hfg hspan
  have hstab := (mem_finiteIdeleStabilizer_iff Λ u).mp hu
  induction hy using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨z, hz, c, hc, rfl⟩ := hy
    have hx : z ⊗ₜ[ℚ] singleAdele v c ∈ finiteAdeleBox Λ :=
      AddSubgroup.subset_closure ⟨z, hz, singleAdele v c, singleAdele_integral hc, rfl⟩
    have hux : (u : D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * (z ⊗ₜ[ℚ] singleAdele v c) ∈ finiteAdeleBox Λ := by
      have : (u : D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * (z ⊗ₜ[ℚ] singleAdele v c) ∈
          u • ((finiteAdeleBox Λ : AddSubgroup _) : Set (D ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) :=
        Set.smul_mem_smul_set hx
      rwa [hstab] at this
    have := (hsplit _).mp hux v
    rwa [map_mul, finiteAdeleEvalAt_tmul, singleAdele_self] at this
  | zero => simp
  | add y w _ _ hy hw => rw [mul_add]; exact add_mem hy hw
  | neg y _ hy => rw [mul_neg]; exact neg_mem hy

/-- The local box of an order is closed under multiplication. -/
theorem localBox_mul_mem {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D}
    (hmul : ∀ x ∈ Λ, ∀ y ∈ Λ, x * y ∈ Λ) {v : HeightOneSpectrum (𝓞 ℚ)} {p q : D ⊗[ℚ] v.adicCompletion ℚ}
    (hp : p ∈ localBox Λ v) (hq : q ∈ localBox Λ v) : p * q ∈ localBox Λ v := by
  induction hp using AddSubgroup.closure_induction with
  | mem p hp =>
    obtain ⟨z, hz, c, hc, rfl⟩ := hp
    induction hq using AddSubgroup.closure_induction with
    | mem q hq =>
      obtain ⟨z', hz', c', hc', rfl⟩ := hq
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      exact AddSubgroup.subset_closure ⟨z * z', hmul z hz z' hz', c * c', mul_mem hc hc', rfl⟩
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | neg a _ ha => rw [mul_neg]; exact neg_mem ha
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | neg a _ ha => rw [neg_mul]; exact neg_mem ha


/-- A unit preserving a set and whose inverse preserves it stabilises it. -/
theorem smul_set_eq_of_maps {M : Type*} [Monoid M] {u : Mˣ} {B : Set M} (h1 : ∀ x ∈ B, (u : M) * x ∈ B)
    (h2 : ∀ x ∈ B, ((u⁻¹ : Mˣ) : M) * x ∈ B) : u • B = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact h1 y hy
  · intro hx
    refine ⟨((u⁻¹ : Mˣ) : M) * x, h2 x hx, ?_⟩
    show (u : M) * (((u⁻¹ : Mˣ) : M) * x) = x
    rw [← mul_assoc, Units.mul_inv, one_mul]

variable {a b : ℚ} in
/-- The core of hsep: for `g₁, g₂` in the Eichler Hecke set with `g₁⁻¹ g₂` in the maximal order's stabiliser,
`g₁⁻¹ g₂` maps the Eichler order's box into itself. -/
theorem mul_mem_box_of_sep (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg' : Λ'.FG) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (hmul' : ∀ x ∈ Λ', ∀ y ∈ Λ', x * y ∈ Λ')
    (N ℓ : ℕ) (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal)
    {g₁ g₂ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ} (h₁ : g₁ ∈ primeHeckeSet Λ' ℓ)
    (h₂ : g₂ ∈ primeHeckeSet Λ' ℓ) (hU : g₁⁻¹ * g₂ ∈ finiteIdeleStabilizer R)
    {x : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ} (hx : x ∈ finiteAdeleBox Λ') :
    ((g₁⁻¹ * g₂ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) * x
      ∈ finiteAdeleBox Λ' := by
  have hspanR : Submodule.span ℚ (R : Set ℍ[ℚ, a, b]) = ⊤ :=
    top_unique (hspan' ▸ Submodule.span_mono hle)
  have split' := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox Λ' hfg' hspan'
  rw [mem_primeHeckeSet_iff] at h₁ h₂
  rw [split']
  intro v
  rw [map_mul]
  by_cases hv : (ℓ : 𝓞 ℚ) ∈ v.asIdeal
  · obtain ⟨hNi, hN0⟩ := natCast_inv_mem_integers v N (hcop v hv)
    refine localBox_le_of_unit N hN hNi hN0 ?_
    exact localBox_mul_of_mem_stabilizer R hfg hspanR hU v
      (localBox_mono hle v ((split' _).mp hx v))
  · have hg₂ := (split' _).mp h₂.1 v
    have hg₁ : finiteAdeleEvalAt _ v (((g₁⁻¹ : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ)) :
        ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) ∈ localBox Λ' v := by
      have e := (split' _).mp h₁.2.1 v
      rw [map_smul] at e
      exact mem_localBox_of_natCast_smul ℓ hv e
    rw [Units.val_mul, map_mul, mul_assoc]
    exact localBox_mul_mem hmul' hg₁ (localBox_mul_mem hmul' hg₂ ((split' _).mp hx v))

variable {a b : ℚ} in
/-- **hsep**: two elements of the Eichler order's Hecke set in the same coset of the maximal order's stabiliser are in
the same coset of the Eichler order's stabiliser (at `ℓ ∤ N`). -/
theorem primeHeckeSet_sep (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg' : Λ'.FG) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (hmul' : ∀ x ∈ Λ', ∀ y ∈ Λ', x * y ∈ Λ')
    (N ℓ : ℕ) (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal)
    (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hh : h ∈ primeHeckeSet Λ' ℓ)
    (h' : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) (hh' : h' ∈ primeHeckeSet Λ' ℓ)
    (hq : (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ finiteIdeleStabilizer R) = h') :
    (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ ⧸ finiteIdeleStabilizer Λ') = h' := by
  rw [QuotientGroup.eq] at hq ⊢
  rw [mem_finiteIdeleStabilizer_iff]
  have hq' : h'⁻¹ * h ∈ finiteIdeleStabilizer R := by
    have := inv_mem hq; rwa [mul_inv_rev, inv_inv] at this
  refine smul_set_eq_of_maps (fun x hx => ?_) (fun x hx => ?_)
  · exact mul_mem_box_of_sep Λ' R hle hfg' hfg hspan' hmul' N ℓ hN hcop hh hh' hq hx
  · have := mul_mem_box_of_sep Λ' R hle hfg' hfg hspan' hmul' N ℓ hN hcop hh' hh hq' hx
    rwa [show h'⁻¹ * h = (h⁻¹ * h')⁻¹ by group] at this

end RH.FLTLaws

#print axioms RH.FLTLaws.primeHeckeSet_sep
#print axioms RH.FLTLaws.primeHeckeSet_subset
