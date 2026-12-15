import Mathlib.RingTheory.Invariant.Profinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Vendor.Whole.Dec14.ShellDoor.ShellDoor

/-!
# The inertia at 2, 3, 5, 7 fills its shell

`RH.ShellDoor` took `ShellInertia p` as a hypothesis for `p = 2, 3, 5, 7`: every unit `u` of `ℤ/5040` with
`u ≡ 1 (mod m_p)` (`m_p = 315, 560, 1008, 720`) is `cyc σ` for some `σ ∈ Gal(ℚ̄/ℚ)` that is inertia at `p` in the file's
sense (`σ x ≡ x` modulo a prime of the algebraic integers `Zbar` over `p`). Here it is proved
(`shellInertia_two`, `_three`, `_five`, `_seven`), and the doors of `RH.ShellDoor` are restated without it
(`twist_eq_of_shells`, `unramified_twist_iff`, `tear_ramified_at_three`).

The proof, for `5040 = m · p^k` and `η = ζ₅₀₄₀^m` a primitive `p^k`-th root of unity:
* `exists_intCast_add`: an algebraic integer fixed by `H = Gal(ℚ̄/ℚ(η))` is `n + (η − 1) y` with `n ∈ ℤ`. Its fixed field
  is `ℚ(η)` (`InfiniteGalois.fixedField_fixingSubgroup`), the integers of `ℚ(η)` are `ℤ[η]`
  (`IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow`), and `f(η) − f(1)` is a multiple of
  `η − 1`.
* `sub_one_mem_of_pow_eq_one`: `η ≡ 1` modulo every prime containing `p` (in characteristic `p`,
  `(η − 1)^{p^k} = η^{p^k} − 1 = 0`). So the fixed ring has one prime over `p` and residue field `𝔽_p`: this is the total
  ramification of `p` in `ℚ(ζ_{p^k})`.
* `exists_inertia_of_prime_pow`: for any `σ₀`, some `σ` acts on `η` as `σ₀` does and trivially modulo `Q`. It uses Mathlib's
  profinite theorems for `H` (Krull topology, compact since `ℚ̄/ℚ` is Galois) acting on the discrete `Zbar` over its fixed
  ring: transitivity on the primes over a prime (`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`) and the
  surjection of the stabilizer onto the residue automorphisms (`Ideal.Quotient.stabilizerHom_surjective_of_profinite`).
* `shellInertia_of`: take `σ₀` with `σ₀ ζ = ζ^u` (`Normal.minpoly_eq_iff_mem_orbit`, the cyclotomic polynomial being the
  minimal polynomial). The `σ` above is inertia at `p`; it acts on `η` by `u`, and on the shell by
  `RH.ShellDoor.cyc_onShell_of_inertia`; the two determine `cyc σ = u` (`units_eq_of_shell`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShellInertia

open RH.GluedGenus RH.ShellDoor Polynomial
open scoped Pointwise

local notation "Ω" => AlgebraicClosure ℚ

/-! ## The setting: `Gal(ℚ̄/ℚ)` acting on the algebraic integers -/

/-- `ℚ̄` is an algebraic closure of `ℚ`, for the `ℚ`-algebra structure that instance search finds on it (a local
instance). -/
theorem isAlgClosure_rat : IsAlgClosure ℚ Ω := ⟨inferInstance, inferInstance⟩

attribute [local instance] isAlgClosure_rat

/-- `ℚ̄/ℚ` is Galois (a local instance); so `Gal(ℚ̄/ℚ)` is compact in the Krull topology. -/
theorem isGalois_rat : IsGalois ℚ Ω := IsGalois.mk

attribute [local instance] isGalois_rat

/-- The discrete topology on the algebraic integers (a local instance). -/
@[instance_reducible] def zbarTop : TopologicalSpace Zbar := ⊥

attribute [local instance] zbarTop

theorem zbar_discrete : DiscreteTopology Zbar := ⟨rfl⟩

attribute [local instance] zbar_discrete

theorem smul_coe (σ : Ω ≃ₐ[ℚ] Ω) (x : Zbar) : ((σ • x : Zbar) : Ω) = σ (x : Ω) := rfl

theorem restrictToZbar_eq (σ : Ω ≃ₐ[ℚ] Ω) (x : Zbar) : restrictToZbar σ x = σ • x :=
  Subtype.ext (algebraMap_restrictToZbar_vendored σ x)

/-- The Krull topology makes the action on the (discrete) algebraic integers continuous. -/
theorem continuousSMul_zbar : ContinuousSMul (Ω ≃ₐ[ℚ] Ω) Zbar := by
  rw [continuousSMul_iff_stabilizer_isOpen]
  intro x
  convert stabilizer_isOpen_of_isIntegral (K := ℚ) (L := Ω) (x : Ω) using 1
  ext σ
  simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

attribute [local instance] continuousSMul_zbar

/-! ## Primes of the algebraic integers over `p` -/

/-- A root of unity of `p`-power order is `≡ 1` modulo every prime containing `p`. -/
theorem sub_one_mem_of_pow_eq_one {Q : Ideal Zbar} [hQ : Q.IsPrime] {p k : ℕ} (hp : p.Prime)
    (hpQ : (p : Zbar) ∈ Q) {η : Zbar} (hη : η ^ p ^ k = 1) : η - 1 ∈ Q := by
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (Zbar ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hpQ)
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h := sub_pow_char_pow (Ideal.Quotient.mk Q η) 1 k (p := p)
  rw [← map_pow, hη, map_one, one_pow, sub_self] at h
  rw [map_sub, map_one]
  exact (pow_eq_zero_iff (pow_ne_zero k hp.ne_zero)).mp h

/-- An integer lies in a prime containing `p` exactly when `p` divides it. -/
theorem intCast_mem_iff {Q : Ideal Zbar} [hQ : Q.IsPrime] {p : ℕ} (hp : p.Prime) (hpQ : (p : Zbar) ∈ Q)
    (n : ℤ) : (n : Zbar) ∈ Q ↔ (p : ℤ) ∣ n := by
  constructor
  · intro hn
    by_contra hnd
    obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd).mpr hnd
    have h1 : ((a * p + b * n : ℤ) : Zbar) ∈ Q := by
      push_cast
      exact Q.add_mem (Q.mul_mem_left _ hpQ) (Q.mul_mem_left _ hn)
    rw [hab, Int.cast_one] at h1
    exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1)
  · rintro ⟨t, rfl⟩
    push_cast
    exact Q.mul_mem_right _ hpQ

/-! ## The fixed ring of `Gal(ℚ̄/ℚ(η))` -/

/-- **`ℤ[η] = ℤ + (η − 1)ℤ[η]`, and it is the whole fixed ring.** An algebraic integer fixed by every automorphism that fixes
a primitive `p^k`-th root of unity `η` is an integer plus a multiple of `η − 1`. The fixed field is `ℚ(η)` (infinite Galois
theory), its integers are `ℤ[η]` (Mathlib's `isIntegralClosure_adjoin_singleton_of_prime_pow`), and `f(η) ≡ f(1)`. -/
theorem exists_intCast_add {p k : ℕ} [Fact p.Prime] {η : Zbar} (hη : IsPrimitiveRoot (η : Ω) (p ^ k))
    {x : Zbar} (hx : ∀ σ ∈ (IntermediateField.adjoin ℚ {(η : Ω)}).fixingSubgroup, σ • x = x) :
    ∃ (n : ℤ) (y : Zbar), x = n + (η - 1) * y := by
  set L := IntermediateField.adjoin ℚ {(η : Ω)}
  have hxL : (x : Ω) ∈ L := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup L, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact congrArg Subtype.val (hx σ hσ)
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have : IsCyclotomicExtension {p ^ k} ℚ L := hη.intermediateField_adjoin_isCyclotomicExtension ℚ
  let ζ : L := ⟨η, IntermediateField.mem_adjoin_simple_self ℚ _⟩
  have hζ : IsPrimitiveRoot ζ (p ^ k) := IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
  let xL : L := ⟨x, hxL⟩
  have hint : IsIntegral ℤ xL := by
    rw [← isIntegral_algebraMap_iff (algebraMap L Ω).injective]
    exact x.2
  obtain ⟨y, hy⟩ :=
    (IsCyclotomicExtension.Rat.isIntegralClosure_adjoin_singleton_of_prime_pow hζ).isIntegral_iff.mp hint
  obtain ⟨f, hf⟩ : (y : L) ∈ (aeval ζ : ℤ[X] →ₐ[ℤ] L).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact y.2
  have hxf : x = aeval η f := by
    apply Subtype.ext
    have hyx : (y : L) = xL := hy
    have h1 : (x : Ω) = algebraMap L Ω (aeval ζ f) := by
      rw [show aeval ζ f = (y : L) from hf, hyx]
      rfl
    have h2 : ((aeval η f : Zbar) : Ω) = algebraMap Zbar Ω (aeval η f) := rfl
    rw [h1, h2, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply]
    rfl
  set g := (f - C (f.eval 1)) /ₘ (X - C 1)
  have hg : (X - C 1) * g = f - C (f.eval 1) := mul_divByMonic_eq_iff_isRoot.mpr (by simp)
  refine ⟨f.eval 1, aeval η g, ?_⟩
  have h2 := congrArg (aeval η) hg
  simp only [map_mul, map_sub, aeval_X, map_one, map_intCast, eq_intCast] at h2
  rw [hxf]
  linear_combination -h2

theorem pow_eq_one_of_coe {n : ℕ} {η : Zbar} (hη : IsPrimitiveRoot (η : Ω) n) : η ^ n = 1 :=
  Subtype.ext (by push_cast; exact hη.pow_eq_one)

/-- **One prime of `ℤ[η]` over `p`.** Two primes of the algebraic integers containing `p` meet the fixed ring of
`Gal(ℚ̄/ℚ(η))` in the same set: an element `n + (η − 1)y` lies in either exactly when `p ∣ n`. -/
theorem mem_iff_of_fixed {p k : ℕ} (hp : p.Prime) {η : Zbar} (hη : IsPrimitiveRoot (η : Ω) (p ^ k))
    {Q Q' : Ideal Zbar} [Q.IsPrime] [Q'.IsPrime] (hpQ : (p : Zbar) ∈ Q) (hpQ' : (p : Zbar) ∈ Q')
    {x : Zbar} (hx : ∀ σ ∈ (IntermediateField.adjoin ℚ {(η : Ω)}).fixingSubgroup, σ • x = x) :
    x ∈ Q ↔ x ∈ Q' := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, y, rfl⟩ := exists_intCast_add hη hx
  have hη1 := pow_eq_one_of_coe hη
  rw [Q.add_mem_iff_left (Q.mul_mem_right y (sub_one_mem_of_pow_eq_one hp hpQ hη1)),
    Q'.add_mem_iff_left (Q'.mul_mem_right y (sub_one_mem_of_pow_eq_one hp hpQ' hη1)),
    intCast_mem_iff hp hpQ, intCast_mem_iff hp hpQ']

/-! ## Inertia: total ramification in `ℚ(η)`, lifted to `Gal(ℚ̄/ℚ)` -/

/-- **Inertia lifts the action on a `p`-power root of unity.** Let `η` be a primitive `p^k`-th root of unity and `Q` a prime
of the algebraic integers containing `p`. For every `σ₀ ∈ Gal(ℚ̄/ℚ)` there is `σ` acting on `η` as `σ₀` does and trivially
modulo `Q`.

The proof is the classical one, with Mathlib's profinite theorems for `H = Gal(ℚ̄/ℚ(η))` acting on the algebraic integers
over its fixed ring `A = ℤ[η]`:
* `A` has one prime over `p` (`mem_iff_of_fixed`), so `H` carries `σ₀ Q` back to `Q`
  (`Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite`); this gives `σ₁` in the stabilizer of `Q`, still sending
  `η` to `σ₀ η`;
* the residues of `A` are those of `ℤ`, so `σ₁⁻¹` acts on `Zbar/Q` as an `A/(Q ∩ A)`-automorphism; the stabilizer of `Q`
  in `H` maps onto those (`Ideal.Quotient.stabilizerHom_surjective_of_profinite`), and the correction `g` it gives makes
  `σ = g σ₁` act trivially on `Zbar/Q`. -/
theorem exists_inertia_of_prime_pow {p k : ℕ} (hp : p.Prime) {η : Zbar} (hη : IsPrimitiveRoot (η : Ω) (p ^ k))
    {Q : Ideal Zbar} [hQ : Q.IsPrime] (hpQ : (p : Zbar) ∈ Q) (σ₀ : Ω ≃ₐ[ℚ] Ω) :
    ∃ σ : Ω ≃ₐ[ℚ] Ω, σ (η : Ω) = σ₀ (η : Ω) ∧ ∀ x : Zbar, σ • x - x ∈ Q := by
  have : Fact p.Prime := ⟨hp⟩
  set L := IntermediateField.adjoin ℚ {(η : Ω)} with hL
  set H : Subgroup (Ω ≃ₐ[ℚ] Ω) := L.fixingSubgroup with hH
  have : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) (η : Ω))
  have : CompactSpace H :=
    isCompact_iff_compactSpace.mp (IntermediateField.fixingSubgroup_isClosed L).isCompact
  set A := FixedPoints.subalgebra ℤ Zbar H with hA
  have hAfix (a : A) : ∀ σ ∈ H, σ • (a : Zbar) = a := fun σ hσ => a.2 ⟨σ, hσ⟩
  have : SMulCommClass H A Zbar := ⟨fun h a b => by
    show h • ((a : Zbar) * b) = (a : Zbar) * (h • b)
    rw [smul_mul', a.2 h]⟩
  have : Algebra.IsInvariant A Zbar H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  have hη1 := pow_eq_one_of_coe hη
  -- `σ₀ η` is a power of `η`, so `H` fixes it
  have hσ₀η : σ₀ (η : Ω) ∈ L := by
    obtain ⟨i, -, hi⟩ := hη.eq_pow_of_pow_eq_one (ξ := σ₀ (η : Ω)) (by rw [← map_pow, hη.pow_eq_one, map_one])
    rw [← hi]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ _) i
  have hHfix : ∀ τ ∈ H, τ (σ₀ (η : Ω)) = σ₀ (η : Ω) := fun τ hτ =>
    (IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ _ hσ₀η
  -- step 1: `H` carries `σ₀ Q` back to `Q`
  have hp1 : (p : Zbar) ∈ σ₀ • Q := by
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← MulSemiringAction.toRingHom_apply, map_natCast]
    exact hpQ
  have hunder : (σ₀ • Q).under A = Q.under A := by
    ext a
    exact mem_iff_of_fixed hp hη hp1 hpQ (hAfix a)
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (G := H) (A := A) (σ₀ • Q) Q hunder
  set σ₁ := (h : Ω ≃ₐ[ℚ] Ω) * σ₀ with hσ₁
  have hσ₁Q : σ₁ • Q = Q := by
    rw [hσ₁, mul_smul]
    exact hh.symm
  have hσ₁η : σ₁ (η : Ω) = σ₀ (η : Ω) := by
    rw [hσ₁, AlgEquiv.mul_apply]
    exact hHfix _ h.2
  -- step 2: `σ₁⁻¹` acts on `Zbar/Q` over the residues of `A`
  have hstab : σ₁⁻¹ ∈ MulAction.stabilizer (Ω ≃ₐ[ℚ] Ω) Q := by
    rw [MulAction.mem_stabilizer_iff, inv_smul_eq_iff, hσ₁Q]
  set P := Q.under A with hP
  let e := Ideal.Quotient.stabilizerHom Q (Q.under ℤ) (Ω ≃ₐ[ℚ] Ω) ⟨σ₁⁻¹, hstab⟩
  let ψ : (Zbar ⧸ Q) ≃ₐ[A ⧸ P] (Zbar ⧸ Q) := AlgEquiv.ofRingEquiv (f := e.toRingEquiv) (by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    show Ideal.Quotient.mk Q (σ₁⁻¹ • (a : Zbar)) = Ideal.Quotient.mk Q (a : Zbar)
    rw [Ideal.Quotient.eq]
    obtain ⟨n, y, hny⟩ := exists_intCast_add hη (hAfix a)
    have hmem : (η - 1) * y ∈ Q := Q.mul_mem_right y (sub_one_mem_of_pow_eq_one hp hpQ hη1)
    have hmem' : σ₁⁻¹ • ((η - 1) * y) ∈ Q := by
      have := Ideal.smul_mem_pointwise_smul σ₁⁻¹ _ Q hmem
      rwa [show σ₁⁻¹ • Q = Q from hstab] at this
    have hn : σ₁⁻¹ • (n : Zbar) = n := by
      rw [← MulSemiringAction.toRingHom_apply, map_intCast]
    rw [hny, smul_add, hn]
    have : (n : Zbar) + σ₁⁻¹ • ((η - 1) * y) - (n + (η - 1) * y) = σ₁⁻¹ • ((η - 1) * y) - (η - 1) * y := by
      ring
    rw [this]
    exact Q.sub_mem hmem' hmem)
  -- step 3: correct `σ₁` by an element of `H` acting as `ψ` on `Zbar/Q`
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := H) P Q ψ
  refine ⟨((g : H) : Ω ≃ₐ[ℚ] Ω) * σ₁, ?_, ?_⟩
  · rw [AlgEquiv.mul_apply, hσ₁η]
    exact hHfix _ (g : H).2
  · intro x
    rw [← Ideal.Quotient.eq]
    have h1 := DFunLike.congr_fun hg (Ideal.Quotient.mk Q (σ₁ • x))
    rw [Ideal.Quotient.stabilizerHom_apply] at h1
    have h2 : ψ (Ideal.Quotient.mk Q (σ₁ • x)) = Ideal.Quotient.mk Q x := by
      show Ideal.Quotient.mk Q (σ₁⁻¹ • σ₁ • x) = _
      rw [inv_smul_smul]
    rw [mul_smul]
    exact h1.trans h2

/-! ## The shells -/

/-- A prime of the algebraic integers over `p`. -/
theorem exists_prime_over {p : ℕ} (hp : p.Prime) :
    ∃ Q : Ideal Zbar, Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} := by
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  obtain ⟨Q, -, hQ, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := Zbar) (Ideal.span {(p : ℤ)}) ⊥
    (by rw [Ideal.comap_bot_of_injective _ (algebraMap ℤ Zbar).injective_int]; exact bot_le)
  exact ⟨Q, hQ, hQu⟩

/-- Two units of `ℤ/5040` on the same shell that agree modulo `N = p^k` are equal (`N·m_p = 0`, and the idempotent
`e_p = m_p t` with `1 − e_p = N s`). -/
theorem units_eq_of_shell {p m N : ℕ} (hmN : 5040 = m * N) (hcof : shellCofactor p = m) (e t s : ZMod 5040)
    (hNm : (N : ZMod 5040) * m = 0) (he : e = m * t) (he' : 1 - e = N * s) {v u : (ZMod 5040)ˣ}
    (hv : OnShell p v) (hu : OnShell p u)
    (h : (zeta ^ m) ^ (v : ZMod 5040).val = (zeta ^ m) ^ (u : ZMod 5040).val) : v = u := by
  have hη : IsPrimitiveRoot (zeta ^ m) N := zeta_spec.pow (by norm_num) hmN
  have hN : N ≠ 0 := by rintro rfl; omega
  have h1 := (hη.isOfFinOrder hN).pow_eq_pow_iff_modEq.mp h
  rw [← hη.eq_orderOf] at h1
  obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.mp h1.symm
  have hc' : (v : ZMod 5040) - u = N * (c : ZMod 5040) := by
    have := congrArg (Int.cast : ℤ → ZMod 5040) hc
    push_cast at this
    simpa [ZMod.natCast_val, ZMod.cast_id] using this
  unfold OnShell at hv hu
  rw [hcof] at hv hu
  obtain ⟨d1, hd1⟩ := hv
  obtain ⟨d2, hd2⟩ := hu
  apply Units.ext
  linear_combination e * hc' + N * c * he + t * c * hNm + (1 - e) * (hd1 - hd2) + m * (d1 - d2) * he' +
    s * (d1 - d2) * hNm

/-- **The inertia at `p` fills the `p`-shell**, for `5040 = m_p · p^k`, given the shell algebra at `p`. -/
theorem shellInertia_of {p k m : ℕ} (hp : p.Prime) (hmN : 5040 = m * p ^ k)
    (huniq : ∀ v u : (ZMod 5040)ˣ, OnShell p v → OnShell p u →
      (zeta ^ m) ^ (v : ZMod 5040).val = (zeta ^ m) ^ (u : ZMod 5040).val → v = u)
    (hsh : ∀ σ, IsInertiaAt σ p → OnShell p (cyc σ)) : ShellInertia p := by
  intro u hu
  obtain ⟨Q, hQ, hQu⟩ := exists_prime_over hp
  have hpQ : (p : Zbar) ∈ Q := by
    have : ((p : ℤ)) ∈ Q.under ℤ := hQu ▸ Ideal.mem_span_singleton_self _
    simpa using this
  -- `σ₀ : ζ ↦ ζ^u`
  have hζu : IsPrimitiveRoot (zeta ^ (u : ZMod 5040).val) 5040 :=
    zeta_spec.pow_of_coprime _ (ZMod.val_coe_unit_coprime u)
  have hmin : minpoly ℚ (zeta ^ (u : ZMod 5040).val) = minpoly ℚ zeta := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζu (by norm_num),
      ← Polynomial.cyclotomic_eq_minpoly_rat zeta_spec (by norm_num)]
  obtain ⟨σ₀, hσ₀⟩ := (Normal.minpoly_eq_iff_mem_orbit Ω).mp hmin
  have hσ₀' : σ₀ zeta = zeta ^ (u : ZMod 5040).val := hσ₀
  -- `η = ζ^m`, a primitive `p^k`-th root of unity
  have hηint : IsIntegral ℤ (zeta ^ m) := (zeta_spec.isIntegral (by norm_num)).pow m
  let η : Zbar := ⟨zeta ^ m, hηint⟩
  have hη : IsPrimitiveRoot (η : Ω) (p ^ k) := zeta_spec.pow (by norm_num) hmN
  obtain ⟨σ, hση, hσQ⟩ := exists_inertia_of_prime_pow hp hη hpQ σ₀
  have hI : IsInertiaAt σ p := ⟨Q, hQ, hQu, fun x => by rw [restrictToZbar_eq]; exact hσQ x⟩
  refine ⟨σ, hI, huniq _ _ (hsh σ hI) hu ?_⟩
  have hpow : (zeta ^ m) ^ 5040 = 1 := by rw [← pow_mul, mul_comm, pow_mul, zeta_spec.pow_eq_one, one_pow]
  rw [← cyc_spec σ hpow]
  change σ (η : Ω) = _
  rw [hση]
  change σ₀ (zeta ^ m) = _
  rw [map_pow, hσ₀', ← pow_mul, ← pow_mul, mul_comm]

theorem shellInertia_two : ShellInertia 2 :=
  shellInertia_of (k := 4) (m := 315) Nat.prime_two (by norm_num)
    (fun _ _ hv hu h => units_eq_of_shell (m := 315) (N := 16) (by norm_num) rfl 945 3 (-59) (by decide) (by decide)
      (by decide) hv hu h)
    (fun _ hσ => cyc_onShell_of_inertia (by norm_num) hσ)

theorem shellInertia_three : ShellInertia 3 :=
  shellInertia_of (k := 2) (m := 560) Nat.prime_three (by norm_num)
    (fun _ _ hv hu h => units_eq_of_shell (m := 560) (N := 9) (by norm_num) rfl 2800 5 (-311) (by decide) (by decide)
      (by decide) hv hu h)
    (fun _ hσ => cyc_onShell_of_inertia (by norm_num) hσ)

theorem shellInertia_five : ShellInertia 5 :=
  shellInertia_of (k := 1) (m := 1008) Nat.prime_five (by norm_num)
    (fun _ _ hv hu h => units_eq_of_shell (m := 1008) (N := 5) (by norm_num) rfl 2016 2 (-403) (by decide) (by decide)
      (by decide) hv hu h)
    (fun _ hσ => cyc_onShell_of_inertia (by norm_num) hσ)

theorem shellInertia_seven : ShellInertia 7 :=
  shellInertia_of (k := 1) (m := 720) (by norm_num) (by norm_num)
    (fun _ _ hv hu h => units_eq_of_shell (m := 720) (N := 7) (by norm_num) rfl 4320 6 (-617) (by decide) (by decide)
      (by decide) hv hu h)
    (fun _ hσ => cyc_onShell_of_inertia (by norm_num) hσ)

/-- The inertia fills the shell at each of the four shell primes. -/
theorem shellInertia_of_mem {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) : ShellInertia p := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact shellInertia_two
  · exact shellInertia_three
  · exact shellInertia_five
  · exact shellInertia_seven

/-! ## The doors of `RH.ShellDoor`, with the inertia discharged -/

/-- **The shell door at one prime, unconditional.** For `ρ` unramified at `p ∈ {2, 3, 5, 7}`, the twist `ρ ⊗ χ` by a
Dirichlet character mod 5040 is unramified at `p` exactly when `χ` is trivial on the `p`-shell. -/
theorem unramified_twist_iff {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hρ : UnramifiedAt ρ p) :
    UnramifiedAt (RH.RhoDelta.twist ρ (galChar χ)) p ↔ TrivialOnShell χ p :=
  RH.ShellDoor.unramified_twist_iff hn ρ χ hp (shellInertia_of_mem hp) hρ

/-- **The shell door, unconditional.** If `ρ` and its twist `ρ ⊗ χ` by a Dirichlet character mod 5040 are both
unramified at 2, 3, 5 and 7, then `χ = 1` and `ρ ⊗ χ = ρ`. This is `RH.ShellDoor.twist_eq_of_shells` with its four
hypotheses `ShellInertia 2, 3, 5, 7` proved. -/
theorem twist_eq_of_shells {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040)
    (hρ2 : UnramifiedAt ρ 2) (hρ3 : UnramifiedAt ρ 3) (hρ5 : UnramifiedAt ρ 5) (hρ7 : UnramifiedAt ρ 7)
    (hτ2 : UnramifiedAt (RH.RhoDelta.twist ρ (galChar χ)) 2)
    (hτ3 : UnramifiedAt (RH.RhoDelta.twist ρ (galChar χ)) 3)
    (hτ5 : UnramifiedAt (RH.RhoDelta.twist ρ (galChar χ)) 5)
    (hτ7 : UnramifiedAt (RH.RhoDelta.twist ρ (galChar χ)) 7) :
    χ = 1 ∧ RH.RhoDelta.twist ρ (galChar χ) = ρ :=
  RH.ShellDoor.twist_eq_of_shells hn ρ χ shellInertia_two shellInertia_three shellInertia_five
    shellInertia_seven hρ2 hρ3 hρ5 hρ7 hτ2 hτ3 hτ5 hτ7

/-- **The tear is ramified at 3, unconditional.** If `ρ` is unramified at 3, the twist `ρ ⊗ χ₋₃` by the sign of `ℚ(√-3)`
is not. -/
theorem tear_ramified_at_three {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hρ : UnramifiedAt ρ 3) :
    ¬ UnramifiedAt (RH.RhoDelta.twist ρ (RH.RhoDelta.signChar ℓ (D := 3) three_pos)) 3 :=
  RH.ShellDoor.tear_ramified_at_three hn ρ shellInertia_three hρ

end RH.ShellInertia
