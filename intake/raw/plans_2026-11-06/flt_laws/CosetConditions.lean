import Vendor.FLT.Theorems.Thm_Submodule_mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox
import Definitions.Def_QuaternionAlgebra_ClassSetHecke

/-!
# The Hecke law for FLT's forgetful map at `ℓ ∤ N`: the three coset conditions (2026-11-06)

Tom: "Yes, coset conditions". For an Eichler order `Λ' ≤ R` with `N R ⊆ Λ'` and no place dividing both `ℓ` and `N`,
`primeHeckeSet_subset`: FLT's `primeHeckeSet Λ' ℓ ⊆ primeHeckeSet R ℓ` (the hypothesis `hsub` of
`heckeIncidence_forget`). Through the sealed box splitting `Submodule.mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox`:
at places above `ℓ` the two local boxes agree (`localBox_le_of_unit`, `N` a unit there); elsewhere `ℓ` is a unit
(`natCast_inv_mem_integers`, `mem_localBox_of_natCast_smul`, `inv_natCast_smul_mem_localBox`). `primeHeckeSet_sep`
(hsep): for an order `Λ'`, two elements of its Hecke set in the same coset of `finiteIdeleStabilizer R` are in the same
coset of `finiteIdeleStabilizer Λ'`; via `singleAdele` (the adele supported at one place) and
`localBox_mul_of_mem_stabilizer` (a global stabiliser of the box preserves every local box). `primeHeckeSet_surj`
(hsurj): `h' = h · u`, `u = h⁻¹ P + (1 − P)` with `P = 1 ⊗ 1_S` the central idempotent of the places above `N`
(`indAdele`, `adjUnit`). `stabilizer_le`: the Eichler stabiliser lies in the maximal one. **`heckeIncidence_forget_eichler`**:
the Hecke law for the forgetful map of FLT's class sets on FLT's own `primeHeckeSet`s (`heckeIncidence_forget`, copied
verbatim from `HeckeForget.lean`, with the three conditions discharged).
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


open Classical in
/-- The finite adele `1` on `S` and `0` off `S` (an idempotent, integral everywhere). -/
noncomputable def indAdele (S : Set (HeightOneSpectrum (𝓞 ℚ))) : FiniteAdeleRing (𝓞 ℚ) ℚ :=
  RestrictedProduct.mk (A := fun w : HeightOneSpectrum (𝓞 ℚ) =>
      ((w.adicCompletionIntegers ℚ : ValuationSubring _) : Set (w.adicCompletion ℚ)))
    (fun w => if w ∈ S then (1 : w.adicCompletion ℚ) else 0) (Filter.Eventually.of_forall fun w => by
      show (if w ∈ S then (1 : w.adicCompletion ℚ) else 0) ∈ (w.adicCompletionIntegers ℚ : Set (w.adicCompletion ℚ))
      split_ifs
      · exact one_mem (w.adicCompletionIntegers ℚ)
      · exact zero_mem (w.adicCompletionIntegers ℚ))

open Classical in
theorem indAdele_apply (S : Set (HeightOneSpectrum (𝓞 ℚ))) (w : HeightOneSpectrum (𝓞 ℚ)) :
    indAdele S w = if w ∈ S then 1 else 0 := rfl

theorem indAdele_mul_self (S : Set (HeightOneSpectrum (𝓞 ℚ))) : indAdele S * indAdele S = indAdele S := by
  apply RestrictedProduct.ext
  intro w
  change indAdele S w * indAdele S w = indAdele S w
  rw [indAdele_apply]
  split_ifs <;> simp


/-- For a central idempotent `P`: `(x P + (1 − P)) (y P + (1 − P)) = x y P + (1 − P)`. -/
theorem idem_mul_idem {A : Type*} [Ring A] (P x y : A) (hPP : P * P = P) (hc : ∀ z, P * z = z * P) :
    (x * P + (1 - P)) * (y * P + (1 - P)) = x * y * P + (1 - P) := by
  have e1 : x * P * (y * P) = x * y * P := by
    rw [mul_assoc x P, ← mul_assoc P y P, hc y, mul_assoc y P P, hPP, ← mul_assoc]
  have e2 : x * P * (1 - P) = 0 := by rw [mul_sub, mul_one, mul_assoc, hPP, sub_self]
  have e3 : (1 - P) * (y * P) = 0 := by
    rw [sub_mul, one_mul, ← mul_assoc, hc y, mul_assoc, hPP, sub_self]
  have e4 : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hPP, sub_self, sub_zero]
  rw [add_mul, mul_add, mul_add, e1, e2, e3, e4]; abel

variable {a b : ℚ}


/-- `P = 1 ⊗ 1_S`. -/
noncomputable def idemS (S : Set (HeightOneSpectrum (𝓞 ℚ))) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ) := (1 : ℍ[ℚ, a, b]) ⊗ₜ[ℚ] indAdele S

theorem idemS_mul_self (S : Set (HeightOneSpectrum (𝓞 ℚ))) : idemS (a := a) (b := b) S * idemS S = idemS S := by
  rw [idemS, Algebra.TensorProduct.tmul_mul_tmul, one_mul, indAdele_mul_self]

theorem idemS_comm (S : Set (HeightOneSpectrum (𝓞 ℚ))) (z : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) : idemS S * z = z * idemS S := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x c => rw [idemS, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, mul_comm]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]

open Classical in
theorem eval_idemS (S : Set (HeightOneSpectrum (𝓞 ℚ))) (v : HeightOneSpectrum (𝓞 ℚ)) :
    finiteAdeleEvalAt ℍ[ℚ, a, b] v (idemS S) = if v ∈ S then 1 else 0 := by
  rw [idemS, finiteAdeleEvalAt_tmul, indAdele_apply]
  split_ifs
  · rfl
  · exact TensorProduct.tmul_zero _ _

/-- The unit `u = h⁻¹ P + (1 − P)`: `h⁻¹` on `S`, `1` off `S`. -/
noncomputable def adjUnit (S : Set (HeightOneSpectrum (𝓞 ℚ))) (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ where
  val := ((h⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * idemS S + (1 - idemS S)
  inv := (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * idemS S + (1 - idemS S)
  val_inv := by
    rw [idem_mul_idem _ _ _ (idemS_mul_self S) (idemS_comm S), Units.inv_mul, one_mul, add_sub_cancel]
  inv_val := by
    rw [idem_mul_idem _ _ _ (idemS_mul_self S) (idemS_comm S), Units.mul_inv, one_mul, add_sub_cancel]

open Classical in
theorem eval_ite_mul (S : Set (HeightOneSpectrum (𝓞 ℚ))) (v : HeightOneSpectrum (𝓞 ℚ)) (x : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) :
    finiteAdeleEvalAt ℍ[ℚ, a, b] v (x * idemS S + (1 - idemS S)) =
      if v ∈ S then finiteAdeleEvalAt ℍ[ℚ, a, b] v x else 1 := by
  rw [map_add, map_mul, map_sub, map_one, eval_idemS]
  split_ifs <;> simp


theorem one_mem_localBox {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D} (h1 : (1 : D) ∈ Λ)
    (v : HeightOneSpectrum (𝓞 ℚ)) : (1 : D ⊗[ℚ] v.adicCompletion ℚ) ∈ localBox Λ v :=
  AddSubgroup.subset_closure ⟨1, h1, 1, one_mem _, rfl⟩

theorem natCast_smul_mem_localBox {D : Type*} [Ring D] [Algebra ℚ D] {Λ : Submodule ℤ D}
    {v : HeightOneSpectrum (𝓞 ℚ)} (n : ℕ) {w : D ⊗[ℚ] v.adicCompletion ℚ} (hw : w ∈ localBox Λ v) :
    (n : ℚ) • w ∈ localBox Λ v := by
  rw [Nat.cast_smul_eq_nsmul ℚ n w]; exact nsmul_mem hw n

/-- **hsurj**: every element of the maximal order's Hecke set has, in its coset of the maximal order's stabiliser, an
element of the Eichler order's Hecke set (at `ℓ ∤ N`): `h' = h · u`, `u = h⁻¹` at the places above `N`, `1` elsewhere. -/
theorem primeHeckeSet_surj (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg' : Λ'.FG) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (hone' : (1 : ℍ[ℚ, a, b]) ∈ Λ')
    (hmulR : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R) (N ℓ : ℕ) (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal)
    (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (hh : h ∈ primeHeckeSet R ℓ) :
    ∃ h' ∈ primeHeckeSet Λ' ℓ, (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ finiteIdeleStabilizer R) = h' := by
  classical
  set S : Set (HeightOneSpectrum (𝓞 ℚ)) := {v | (N : 𝓞 ℚ) ∈ v.asIdeal} with hS
  set u := adjUnit (a := a) (b := b) S h with hu
  have hspanR : Submodule.span ℚ (R : Set ℍ[ℚ, a, b]) = ⊤ :=
    top_unique (hspan' ▸ Submodule.span_mono hle)
  have split' := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox Λ' hfg' hspan'
  have splitR := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox R hfg hspanR
  rw [mem_primeHeckeSet_iff] at hh
  obtain ⟨h1, h2, h3, h4⟩ := hh
  set E := finiteAdeleEvalAt ℍ[ℚ, a, b]
  have eu : ∀ v, E v (u : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) = if v ∈ S then E v ((h⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) else 1 := fun v => eval_ite_mul S v _
  have eu' : ∀ v, E v ((u⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) = if v ∈ S then E v (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) else 1 := fun v => eval_ite_mul S v _
  have ehh : ∀ v, E v (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * E v ((h⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) = 1 := fun v => by
    rw [← map_mul, Units.mul_inv, map_one]
  have hRh : ∀ v, E v (h : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ localBox R v := fun v => (splitR _).mp h1 v
  have hRhinv : ∀ v, (ℓ : 𝓞 ℚ) ∉ v.asIdeal → E v ((h⁻¹ : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ localBox R v := fun v hv => by
    have e := (splitR _).mp h2 v; rw [map_smul] at e; exact mem_localBox_of_natCast_smul ℓ hv e
  have hSℓ : ∀ v, v ∈ S → (ℓ : 𝓞 ℚ) ∉ v.asIdeal := fun v hv hl => hcop v hl hv
  have hle_loc : ∀ v, v ∉ S → localBox R v ≤ localBox Λ' v := fun v hv => by
    obtain ⟨hNi, hN0⟩ := natCast_inv_mem_integers v N hv
    exact localBox_le_of_unit N hN hNi hN0
  refine ⟨h * u, ?_, ?_⟩
  · rw [mem_primeHeckeSet_iff]
    refine ⟨?_, ?_, fun hc => h3 ?_, fun hc => h4 ?_⟩
    · rw [split']; intro v
      rw [Units.val_mul, map_mul, eu]
      split_ifs with hv
      · rw [ehh]; exact one_mem_localBox hone' v
      · rw [mul_one]; exact hle_loc v hv (hRh v)
    · rw [split']; intro v
      rw [map_smul, mul_inv_rev, Units.val_mul, map_mul, eu']
      split_ifs with hv
      · rw [ehh]; exact natCast_smul_mem_localBox ℓ (one_mem_localBox hone' v)
      · rw [one_mul, ← map_smul]; exact hle_loc v hv ((splitR _).mp h2 v)
    · rw [splitR]; intro v
      by_cases hv : v ∈ S
      · exact hRhinv v (hSℓ v hv)
      · have e := (split' _).mp hc v
        rw [mul_inv_rev, Units.val_mul, map_mul, eu', if_neg hv, one_mul] at e
        exact localBox_mono hle v e
    · rw [splitR]; intro v
      by_cases hv : v ∈ S
      · rw [map_smul]; exact inv_natCast_smul_mem_localBox ℓ (hSℓ v hv) (hRh v)
      · have e := (split' _).mp hc v
        rw [map_smul, Units.val_mul, map_mul, eu, if_neg hv, mul_one, ← map_smul] at e
        exact localBox_mono hle v e
  · rw [QuotientGroup.eq, show h⁻¹ * (h * u) = u by group, mem_finiteIdeleStabilizer_iff]
    refine smul_set_eq_of_maps (fun x hx => ?_) (fun x hx => ?_)
    · rw [SetLike.mem_coe, splitR]; intro v
      rw [map_mul, eu]
      split_ifs with hv
      · exact localBox_mul_mem hmulR (hRhinv v (hSℓ v hv)) ((splitR _).mp (SetLike.mem_coe.mp hx) v)
      · rw [one_mul]; exact (splitR _).mp hx v
    · rw [SetLike.mem_coe, splitR]; intro v
      rw [map_mul, eu']
      split_ifs with hv
      · exact localBox_mul_mem hmulR (hRh v) ((splitR _).mp (SetLike.mem_coe.mp hx) v)
      · rw [one_mul]; exact (splitR _).mp hx v

/-- **Hecke compatibility of the forgetful map `ClassSet U' → ClassSet U`** (double-coset counting, no data).
Hecke set `S'` at level `U'`, `S` at level `U`. If `S' ⊆ S`, distinct `U'`-cosets of `S'` stay distinct modulo `U`
(`hsep`), and every `U`-coset of `S` meets `S'` (`hsurj`), then the level-`U` Hecke count from `x` to `y` is the sum of
the level-`U'` counts from `x` to the classes above `y`. -/
theorem heckeIncidence_forget (U' U : Subgroup ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (hUU : U' ≤ U) (S' S : Set ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (hsub : S' ⊆ S)
    (hsep : ∀ h ∈ S', ∀ h' ∈ S', (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U) = h' → (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U') = h')
    (hsurj : ∀ h ∈ S, ∃ h' ∈ S', (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U) = h')
    (x : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (y : ClassSet U) [Fintype (ClassSet U')] [DecidableEq (ClassSet U)]
    [∀ y', Finite (HeckeIncidence U' S' x y')] :
    Nat.card (HeckeIncidence U S x y) =
      ∑ y' : {y' : ClassSet U' // ClassSet.map hUU y' = y}, Nat.card (HeckeIncidence U' S' x y'.1) := by
  let A := {c' : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U' // ∃ h ∈ S', (h : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U') = c' ∧ ClassSet.mk U (x * h) = y}
  have e1 : A ≃ HeckeIncidence U S x y := by
    refine Equiv.ofBijective (fun c' => ⟨Subgroup.quotientMapOfLE hUU c'.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨h, hh, hc, hy⟩ := c'.2
      exact ⟨h, hsub hh, by rw [← hc]; rfl, hy⟩
    · rintro ⟨c1, h1, hh1, hc1, _⟩ ⟨c2, h2, hh2, hc2, _⟩ hab
      have hv : (Subgroup.quotientMapOfLE hUU c1 : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U) = Subgroup.quotientMapOfLE hUU c2 :=
        congrArg Subtype.val hab
      apply Subtype.ext
      show c1 = c2
      rw [← hc1, ← hc2] at hv ⊢
      exact hsep h1 hh1 h2 hh2 (by simpa [Subgroup.quotientMapOfLE_apply_mk] using hv)
    · rintro ⟨c, h, hh, hc, hy⟩
      obtain ⟨h', hh', hq⟩ := hsurj h hh
      obtain ⟨u, hu⟩ : ∃ u : U, h' = h * u := ⟨⟨h⁻¹ * h', QuotientGroup.eq.mp hq⟩, by simp⟩
      have hy' : ClassSet.mk U (x * h') = y := by rw [hu, ← mul_assoc, ClassSet.mk_mul_of_mem _ _ u.2, hy]
      refine ⟨⟨(h' : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U'), h', hh', rfl, hy'⟩, Subtype.ext ?_⟩
      show Subgroup.quotientMapOfLE hUU (h' : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U') = c
      rw [← hc]; exact hq.symm
  have e2 : (Σ y' : {y' : ClassSet U' // ClassSet.map hUU y' = y}, HeckeIncidence U' S' x y'.1) ≃ A := by
    refine Equiv.ofBijective (fun p => ⟨p.2.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨h, hh, hc, hy⟩ := p.2.2
      refine ⟨h, hh, hc, ?_⟩
      rw [← p.1.2, ← hy]; rfl
    · rintro ⟨⟨y1, hy1⟩, c1, h1, hh1, hc1, hx1⟩ ⟨⟨y2, hy2⟩, c2, h2, hh2, hc2, hx2⟩ hab
      have hc : c1 = c2 := congrArg Subtype.val hab
      subst hc
      have hx1' : ClassSet.mk U' (x * h1) = y1 := hx1
      have hx2' : ClassSet.mk U' (x * h2) = y2 := hx2
      have hq : (h1 : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ ⧸ U') = h2 := hc1.trans hc2.symm
      obtain ⟨u, hu⟩ : ∃ u : U', h2 = h1 * u :=
        ⟨⟨h1⁻¹ * h2, QuotientGroup.eq.mp hq⟩, by simp⟩
      have hy : y1 = y2 := by
        rw [← hx1', ← hx2', hu, ← mul_assoc, ClassSet.mk_mul_of_mem _ _ u.2]
      subst hy
      rfl
    · rintro ⟨c, h, hh, hc, hy⟩
      refine ⟨⟨⟨ClassSet.mk U' (x * h), ?_⟩, c, h, hh, hc, rfl⟩, rfl⟩
      rw [← hy]; rfl
  rw [← Nat.card_congr e1, ← Nat.card_congr e2, Nat.card_sigma]


/-- The Eichler order's stabiliser lies in the maximal order's (`Λ'` contains `1`, `R` is closed under products). -/
theorem stabilizer_le (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (hone' : (1 : ℍ[ℚ, a, b]) ∈ Λ')
    (hmulR : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R) :
    finiteIdeleStabilizer Λ' ≤ finiteIdeleStabilizer R := by
  intro u hu
  have hspanR : Submodule.span ℚ (R : Set ℍ[ℚ, a, b]) = ⊤ :=
    top_unique (hspan' ▸ Submodule.span_mono hle)
  have splitR := mem_finiteAdeleBox_iff_forall_finiteAdeleEvalAt_mem_localBox R hfg hspanR
  have h1 : (1 : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox Λ' :=
    AddSubgroup.subset_closure ⟨1, hone', 1, fun v => one_mem _, rfl⟩
  have hmem : ∀ w ∈ finiteIdeleStabilizer Λ', (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) ∈ finiteAdeleBox R := fun w hw => by
    have : (w : (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) * 1 ∈ w • ((finiteAdeleBox Λ' : AddSubgroup _) : Set (ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)) := Set.smul_mem_smul_set h1
    rw [(mem_finiteIdeleStabilizer_iff Λ' w).mp hw, mul_one] at this
    exact finiteAdeleBox_mono hle this
  rw [mem_finiteIdeleStabilizer_iff]
  refine smul_set_eq_of_maps (fun x hx => ?_) (fun x hx => ?_)
  · rw [SetLike.mem_coe, splitR]; intro v
    rw [map_mul]
    exact localBox_mul_mem hmulR ((splitR _).mp (hmem u hu) v) ((splitR _).mp (SetLike.mem_coe.mp hx) v)
  · rw [SetLike.mem_coe, splitR]; intro v
    rw [map_mul]
    exact localBox_mul_mem hmulR ((splitR _).mp (hmem _ (inv_mem hu)) v) ((splitR _).mp (SetLike.mem_coe.mp hx) v)

/-- **The Hecke law for the forgetful map of FLT's class sets, at `ℓ ∤ N`.** For an Eichler order `Λ' ≤ R` with
`N R ⊆ Λ'`, the level-`R` Hecke count (`primeHeckeSet R ℓ`) from `x` to `y` is the sum of the level-`Λ'` counts
(`primeHeckeSet Λ' ℓ`) to the classes above `y`. -/
theorem heckeIncidence_forget_eichler (Λ' R : Submodule ℤ ℍ[ℚ, a, b]) (hle : Λ' ≤ R) (hfg' : Λ'.FG) (hfg : R.FG)
    (hspan' : Submodule.span ℚ (Λ' : Set ℍ[ℚ, a, b]) = ⊤) (hone' : (1 : ℍ[ℚ, a, b]) ∈ Λ')
    (hmul' : ∀ x ∈ Λ', ∀ y ∈ Λ', x * y ∈ Λ') (hmulR : ∀ x ∈ R, ∀ y ∈ R, x * y ∈ R)
    (N ℓ : ℕ) (hN : ∀ z ∈ R, (N : ℤ) • z ∈ Λ')
    (hcop : ∀ v : HeightOneSpectrum (𝓞 ℚ), (ℓ : 𝓞 ℚ) ∈ v.asIdeal → (N : 𝓞 ℚ) ∉ v.asIdeal)
    (x : ((ℍ[ℚ, a, b] ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ))ˣ) (y : ClassSet (finiteIdeleStabilizer R))
    [Fintype (ClassSet (finiteIdeleStabilizer Λ'))] [DecidableEq (ClassSet (finiteIdeleStabilizer R))]
    [∀ y', Finite (HeckeIncidence (finiteIdeleStabilizer Λ') (primeHeckeSet Λ' ℓ) x y')] :
    Nat.card (HeckeIncidence (finiteIdeleStabilizer R) (primeHeckeSet R ℓ) x y) =
      ∑ y' : {y' : ClassSet (finiteIdeleStabilizer Λ') //
          ClassSet.map (stabilizer_le Λ' R hle hfg hspan' hone' hmulR) y' = y},
        Nat.card (HeckeIncidence (finiteIdeleStabilizer Λ') (primeHeckeSet Λ' ℓ) x y'.1) :=
  heckeIncidence_forget _ _ (stabilizer_le Λ' R hle hfg hspan' hone' hmulR) _ _
    (primeHeckeSet_subset Λ' R hle hfg' hfg hspan' N ℓ hN hcop)
    (fun h hh h' hh' hq => primeHeckeSet_sep Λ' R hle hfg' hfg hspan' hmul' N ℓ hN hcop h hh h' hh' hq)
    (fun h hh => by
      obtain ⟨h', hh', hq⟩ := primeHeckeSet_surj Λ' R hle hfg' hfg hspan' hone' hmulR N ℓ hN hcop h hh
      exact ⟨h', hh', hq⟩) x y

end RH.FLTLaws

