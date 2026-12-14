import Mathlib.NumberTheory.Cyclotomic.CyclotomicCharacter
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Vendor.Dec12.GluedGenus
import Vendor.Whole.Dec13.RhoDelta.Fabric

/-!
# The shell door: the twist mod 5040 lives at 2, 3, 5, 7

`5040 = 16 · 9 · 5 · 7`. A Dirichlet character `χ` mod 5040 is a product of four pieces, one per shell `16, 9, 5, 7`. The
`p`-shell is the subgroup of units `u ≡ 1` modulo the cofactor `m_p = 5040/p^{v_p}` (`315, 560, 1008, 720`).

* `eq_one_of_trivialOnShell`: `χ` trivial on the four shells is trivial. The proof uses the orthogonal idempotents
  `945, 2800, 2016, 4320` of `ℤ/5040`.
* On `Gal(ℚ̄/ℚ)` in the record's own language:
  - `cyc` is the action on the 5040th roots of unity;
  - `galChar χ` is `χ ∘ cyc`;
  - `IsInertiaAt σ p` says `σ` acts trivially modulo a prime of `ℤ̄` over `p`;
  - `UnramifiedAt ρ p` says `ρ` is trivial on every such `σ`.
* `cyc_onShell_of_inertia`: inertia at `p ∈ {2, 3, 5, 7}` acts on `ζ₅₀₄₀` by a unit of the `p`-shell (proved).
  `ShellInertia p`, the converse (every unit of the `p`-shell comes from inertia at `p`), is taken as a hypothesis. It is
  classical: `p` is totally ramified in `ℚ(ζ_{p^k})` and unramified in `ℚ(ζ_{m_p})`.
* The doors:
  - `unramified_twist_iff`: for `ρ` unramified at `p`, its twist by `χ` is unramified at `p` exactly when `χ` is trivial
    on the `p`-shell;
  - `twist_eq_of_shells`: a twist of `ρ` by a character mod 5040 that, like `ρ`, is unramified at 2, 3, 5 and 7 is `ρ`
    itself;
  - `tear_ramified_at_three`: the tear of `RH.RhoDelta.tear`, `ρ ⊗ χ₋₃`, is ramified at 3.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ShellDoor

open RH.GluedGenus RH.RhoDelta

/-! ## The four shells of `ℤ/5040` -/

/-- The cofactor of the `p`-shell: `5040/p^{v_p(5040)}` for `p = 2, 3, 5, 7`. -/
def shellCofactor : ℕ → ℕ
  | 2 => 315
  | 3 => 560
  | 5 => 1008
  | 7 => 720
  | _ => 5040

/-- The idempotent of `ℤ/5040` that is `1` modulo `p^{v_p}` and `0` modulo the cofactor. -/
def shellIdem : ℕ → ZMod 5040
  | 2 => 945
  | 3 => 2800
  | 5 => 2016
  | 7 => 4320
  | _ => 0

/-- `u` is on the `p`-shell: `u ≡ 1` modulo the cofactor of `p`. -/
def OnShell (p : ℕ) (u : (ZMod 5040)ˣ) : Prop :=
  ((shellCofactor p : ℕ) : ZMod 5040) ∣ (u : ZMod 5040) - 1

/-- `χ` is trivial on the `p`-shell. -/
def TrivialOnShell {R : Type*} [CommMonoidWithZero R] (χ : DirichletCharacter R 5040) (p : ℕ) : Prop :=
  ∀ u : (ZMod 5040)ˣ, OnShell p u → χ u = 1

theorem shellIdem_sq (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) : shellIdem p * shellIdem p = shellIdem p := by
  rcases hp with rfl | rfl | rfl | rfl <;> decide

theorem shellIdem_dvd (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) :
    ((shellCofactor p : ℕ) : ZMod 5040) ∣ shellIdem p := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨3, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨6, by decide⟩

/-- The `p`-part of a unit: `1 + e_p (u − 1)`, a unit with inverse `1 + e_p (u⁻¹ − 1)`. -/
def shellPart (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (u : (ZMod 5040)ˣ) : (ZMod 5040)ˣ where
  val := 1 + shellIdem p * ((u : ZMod 5040) - 1)
  inv := 1 + shellIdem p * ((u⁻¹ : (ZMod 5040)ˣ) - 1)
  val_inv := by
    have hab : (u : ZMod 5040) * (u⁻¹ : (ZMod 5040)ˣ) = 1 := u.mul_inv
    linear_combination shellIdem p * hab +
      ((u : ZMod 5040) - 1) * ((u⁻¹ : (ZMod 5040)ˣ) - 1) * shellIdem_sq p hp
  inv_val := by
    have hab : (u⁻¹ : (ZMod 5040)ˣ) * (u : ZMod 5040) = 1 := u.inv_mul
    linear_combination shellIdem p * hab +
      ((u⁻¹ : (ZMod 5040)ˣ) - 1) * ((u : ZMod 5040) - 1) * shellIdem_sq p hp

theorem shellPart_onShell (p : ℕ) (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) (u : (ZMod 5040)ˣ) :
    OnShell p (shellPart p hp u) := by
  show _ ∣ (1 + shellIdem p * ((u : ZMod 5040) - 1)) - 1
  rw [add_sub_cancel_left]
  exact (shellIdem_dvd p hp).mul_right _

/-- **A unit is the product of its four shell parts.** -/
theorem prod_shellParts (u : (ZMod 5040)ˣ) :
    shellPart 2 (by norm_num) u * shellPart 3 (by norm_num) u * shellPart 5 (by norm_num) u *
      shellPart 7 (by norm_num) u = u := by
  apply Units.ext
  simp only [Units.val_mul]
  show (1 + (945 : ZMod 5040) * ((u : ZMod 5040) - 1)) * (1 + 2800 * ((u : ZMod 5040) - 1)) *
    (1 + 2016 * ((u : ZMod 5040) - 1)) * (1 + 4320 * ((u : ZMod 5040) - 1)) = u
  set x := (u : ZMod 5040) - 1 with hx
  have hu : (u : ZMod 5040) = 1 + x := by rw [hx]; ring
  rw [hu]
  have hs : (945 : ZMod 5040) + 2800 + 2016 + 4320 = 1 := by decide
  have h23 : (945 : ZMod 5040) * 2800 = 0 := by decide
  have h25 : (945 : ZMod 5040) * 2016 = 0 := by decide
  have h27 : (945 : ZMod 5040) * 4320 = 0 := by decide
  have h35 : (2800 : ZMod 5040) * 2016 = 0 := by decide
  have h37 : (2800 : ZMod 5040) * 4320 = 0 := by decide
  have h57 : (2016 : ZMod 5040) * 4320 = 0 := by decide
  linear_combination x * hs + (x ^ 2 + x ^ 3 * (2016 + 4320) + x ^ 4 * 2016 * 4320) * h23 +
    (x ^ 2 + x ^ 3 * 4320) * h25 + x ^ 2 * h27 + (x ^ 2 + x ^ 3 * 4320) * h35 + x ^ 2 * h37 + x ^ 2 * h57

/-- **A Dirichlet character mod 5040 trivial on the four shells is trivial.** On the proof path: the twist ambiguity left by
grh-compact's fields (`RH.RhoDelta.tear`) is a character mod 5040, and this is the algebra that lets the four primes
2, 3, 5, 7 fix it. -/
theorem eq_one_of_trivialOnShell {R : Type*} [CommMonoidWithZero R] (χ : DirichletCharacter R 5040)
    (h2 : TrivialOnShell χ 2) (h3 : TrivialOnShell χ 3) (h5 : TrivialOnShell χ 5) (h7 : TrivialOnShell χ 7) :
    χ = 1 := by
  refine MulChar.ext fun u => ?_
  rw [MulChar.one_apply_coe, ← prod_shellParts u]
  simp only [Units.val_mul, map_mul]
  rw [h2 _ (shellPart_onShell 2 _ u), h3 _ (shellPart_onShell 3 _ u), h5 _ (shellPart_onShell 5 _ u),
    h7 _ (shellPart_onShell 7 _ u)]
  simp

/-! ## The shells in `Gal(ℚ̄/ℚ)` -/

theorem exists_zeta : ∃ ζ : AlgebraicClosure ℚ, IsPrimitiveRoot ζ 5040 := by
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic 5040 (AlgebraicClosure ℚ))
    (Polynomial.degree_cyclotomic_pos 5040 _ (by norm_num)).ne'
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero (by norm_num)).1 hζ⟩

/-- A primitive 5040th root of unity in `ℚ̄`. -/
def zeta : AlgebraicClosure ℚ := exists_zeta.choose

theorem zeta_spec : IsPrimitiveRoot zeta 5040 := exists_zeta.choose_spec

theorem card_rootsOfUnity5040 : Nat.card (rootsOfUnity 5040 (AlgebraicClosure ℚ)) = 5040 :=
  zeta_spec.card_rootsOfUnity

/-- `cyc σ`: the unit `u` of `ℤ/5040` with `σ ζ = ζ^u` for every 5040th root of unity `ζ`. -/
def cyc : Field.absoluteGaloisGroup ℚ →* (ZMod 5040)ˣ :=
  (modularCyclotomicCharacter (AlgebraicClosure ℚ) card_rootsOfUnity5040).comp
    (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ))

theorem cyc_spec (σ : Field.absoluteGaloisGroup ℚ) {t : AlgebraicClosure ℚ} (ht : t ^ 5040 = 1) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) t =
      t ^ ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040).val := by
  have h := modularCyclotomicCharacter.spec (AlgebraicClosure ℚ) card_rootsOfUnity5040
    (MulSemiringAction.toRingAut (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (AlgebraicClosure ℚ)
      (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ))
    (t := (rootsOfUnity.mkOfPowEq t ht : (AlgebraicClosure ℚ)ˣ)) (SetLike.coe_mem _)
  simp only [rootsOfUnity.val_mkOfPowEq_coe] at h
  exact h

/-- The Galois character of a Dirichlet character mod 5040: `σ ↦ χ(cyc σ)`. -/
def galChar {ℓ : ℕ} [Fact ℓ.Prime] (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) :
    Field.absoluteGaloisGroup ℚ →* (PadicAlgCl ℓ)ˣ :=
  χ.toUnitHom.comp cyc

theorem galChar_apply {ℓ : ℕ} [Fact ℓ.Prime] (χ : DirichletCharacter (PadicAlgCl ℓ) 5040)
    (σ : Field.absoluteGaloisGroup ℚ) :
    ((galChar χ σ : (PadicAlgCl ℓ)ˣ) : PadicAlgCl ℓ) = χ ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040) :=
  MulChar.coe_toUnitHom χ (cyc σ)

/-- `σ` is in an inertia group at `p`: for some prime `Q` of the algebraic integers over `p`, `σ x ≡ x (mod Q)` for every
algebraic integer `x`. -/
def IsInertiaAt (σ : Field.absoluteGaloisGroup ℚ) (p : ℕ) : Prop :=
  ∃ Q : Ideal Zbar, Q.IsPrime ∧ Q.under ℤ = Ideal.span {(p : ℤ)} ∧ ∀ x : Zbar, restrictToZbar σ x - x ∈ Q

/-- `ρ` is unramified at `p`: trivial on every inertia element at `p`. -/
def UnramifiedAt {n ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) (p : ℕ) : Prop :=
  ∀ σ, IsInertiaAt σ p → ρ σ = 1

/-- **The inertia at `p` fills the `p`-shell (hypothesis).** Every unit of the `p`-shell is `cyc σ` for some inertia
element `σ` at `p`. Classical: `p` is totally ramified in `ℚ(ζ_{p^k})` and unramified in `ℚ(ζ_{m_p})`, and inertia in
`Gal(ℚ̄/ℚ)` maps onto inertia in `Gal(ℚ(ζ₅₀₄₀)/ℚ)`. -/
def ShellInertia (p : ℕ) : Prop :=
  ∀ u : (ZMod 5040)ˣ, OnShell p u → ∃ σ, IsInertiaAt σ p ∧ cyc σ = u

/-- A ring endomorphism that is the identity modulo a prime `Q` fixes every root of unity of order invertible modulo
`Q` (the argument of Mathlib's `AlgHom.IsArithFrobAt.apply_of_pow_eq_one`, at the exponent `1`). -/
theorem fix_of_mod {S : Type*} [CommRing S] [IsDomain S] (φ : S →+* S) {Q : Ideal S} (H : ∀ x, φ x - x ∈ Q)
    {ζ : S} {m : ℕ} (hζm : ζ ^ m = 1) (hmQ : (m : S) ∉ Q) : φ ζ = ζ := by
  have hm : m ≠ 0 := by rintro rfl; exact hmQ (by simp)
  obtain ⟨k, hk, hζ⟩ := IsPrimitiveRoot.exists_pos hζm hm
  have hk' : (k : S) ∉ Q := fun h ↦ hmQ (Q.mem_of_dvd (Nat.cast_dvd_cast (hζ.2 m hζm)) h)
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨i, hi, e⟩ := hζ.eq_pow_of_pow_eq_one (ξ := φ ζ) (by rw [← map_pow, hζ.1, map_one])
  have key (j : ℕ) : 1 - ζ ^ ((1 + k - i) * j) ∈ Q := by
    rw [← Ideal.mul_unit_mem_iff_mem _ ((hζ.isUnit NeZero.out).pow (i * j))]
    have hexp : (1 + k - i) * j + i * j = j + k * j := by
      rw [← add_mul, Nat.sub_add_cancel (by omega : i ≤ 1 + k)]; ring
    have h1 : (1 - ζ ^ ((1 + k - i) * j)) * ζ ^ (i * j) = ζ ^ (i * j) - ζ ^ j := by
      rw [sub_mul, one_mul, ← pow_add, hexp, pow_add, pow_mul ζ k, hζ.1, one_pow, mul_one]
    rw [h1, pow_mul, e, ← map_pow]
    exact H _
  have h₁ := Q.sum_mem (t := Finset.range k) fun j _ ↦ key j
  have h₂ := geom_sum_mul (ζ ^ (1 + k - i)) k
  rw [pow_right_comm, hζ.1, one_pow, sub_self, mul_eq_zero, sub_eq_zero] at h₂
  rcases h₂ with h₂ | h₂
  · simp [h₂, pow_mul, hk'] at h₁
  replace h₂ := congr($h₂ * ζ ^ i)
  rw [one_mul, ← pow_add, Nat.sub_add_cancel (by omega : i ≤ 1 + k), pow_add, hζ.1, mul_one, pow_one] at h₂
  rw [← e, ← h₂]

/-- **Inertia fixes the roots of unity of order prime to `p`.** -/
theorem inertia_fixes {σ : Field.absoluteGaloisGroup ℚ} {p m : ℕ} (hσ : IsInertiaAt σ p) (hm : ¬ p ∣ m)
    {t : AlgebraicClosure ℚ} (ht : t ^ m = 1) :
    (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) t = t := by
  obtain ⟨Q, hQ, hu, hF⟩ := hσ
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hm (dvd_zero p))
  have hint : IsIntegral ℤ t := ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 hmpos.ne',
    by simp [ht]⟩
  let ζ : Zbar := ⟨t, hint⟩
  have hζ : ζ ^ m = 1 := Subtype.ext (by simp [ζ, ht])
  have hmQ : ((m : ℕ) : Zbar) ∉ Q := by
    intro h
    have : ((m : ℤ)) ∈ Q.under ℤ := by simpa [Ideal.mem_comap] using h
    rw [hu, Ideal.mem_span_singleton] at this
    exact hm (Int.natCast_dvd_natCast.mp this)
  have h1 : restrictToZbar σ ζ = ζ := fix_of_mod (restrictToZbar σ).toRingEquiv.toRingHom hF hζ hmQ
  have h2 := congrArg (algebraMap Zbar (AlgebraicClosure ℚ)) h1
  rw [algebraMap_restrictToZbar_vendored σ ζ] at h2
  exact h2

/-- Inertia at `p` acts on the 5040th roots of unity by a unit `≡ 1` modulo any `m ∣ 5040` prime to `p`. -/
theorem cyc_dvd_of_inertia {σ : Field.absoluteGaloisGroup ℚ} {p a m : ℕ} (hσ : IsInertiaAt σ p) (hm : ¬ p ∣ m)
    (h : 5040 = a * m) : ((m : ℕ) : ZMod 5040) ∣ ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040) - 1 := by
  have : Fact (1 < 5040) := ⟨by norm_num⟩
  set u := cyc σ with hu
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hη : IsPrimitiveRoot (zeta ^ a) m := zeta_spec.pow (by norm_num) h
  have hfix := inertia_fixes hσ hm hη.pow_eq_one
  have hact : (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) (zeta ^ a) =
      (zeta ^ a) ^ ((u : ZMod 5040).val) := by
    rw [map_pow, cyc_spec σ zeta_spec.pow_eq_one, ← pow_mul, ← pow_mul, mul_comm]
  have hval : 1 ≤ (u : ZMod 5040).val := by
    rw [Nat.one_le_iff_ne_zero, ne_eq, ZMod.val_eq_zero]
    exact u.ne_zero
  have hpow : (zeta ^ a) ^ ((u : ZMod 5040).val - 1) = 1 := by
    have h1 : (zeta ^ a) ^ ((u : ZMod 5040).val - 1) * zeta ^ a = zeta ^ a := by
      rw [← pow_succ, Nat.sub_add_cancel hval, ← hact, hfix]
    have hne : zeta ^ a ≠ 0 := pow_ne_zero _ (zeta_spec.ne_zero (by norm_num))
    exact (mul_eq_right₀ hne).1 h1
  obtain ⟨c, hc⟩ := (hη.pow_eq_one_iff_dvd _).1 hpow
  refine ⟨(c : ZMod 5040), ?_⟩
  have hu1 : (u : ZMod 5040) - 1 = (((u : ZMod 5040).val - 1 : ℕ) : ZMod 5040) := by
    rw [Nat.cast_sub hval, ZMod.natCast_zmod_val, Nat.cast_one]
  rw [hu1, hc]
  push_cast
  ring

/-- **Inertia at a shell prime acts by a unit of its shell.** For `p ∈ {2, 3, 5, 7}` and `σ` inertia at `p`, `cyc σ` is on
the `p`-shell. -/
theorem cyc_onShell_of_inertia {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hσ : IsInertiaAt σ p) : OnShell p (cyc σ) := by
  rcases hp with rfl | rfl | rfl | rfl
  · exact cyc_dvd_of_inertia (a := 16) (m := 315) hσ (by norm_num) (by norm_num)
  · exact cyc_dvd_of_inertia (a := 9) (m := 560) hσ (by norm_num) (by norm_num)
  · exact cyc_dvd_of_inertia (a := 5) (m := 1008) hσ (by norm_num) (by norm_num)
  · exact cyc_dvd_of_inertia (a := 7) (m := 720) hσ (by norm_num) (by norm_num)

/-! ## The doors -/

theorem scalar_eq_one {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n) {c : PadicAlgCl ℓ}
    (h : c • (1 : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = 1) : c = 1 := by
  have := congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  simpa using this

/-- **Trivial on the shell, unramified twist.** If `ρ` is unramified at `p ∈ {2, 3, 5, 7}` and `χ` is trivial on the
`p`-shell, the twist `ρ ⊗ χ` is unramified at `p`. -/
theorem unramified_twist_of_trivialOnShell {n ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hρ : UnramifiedAt ρ p) (hχ : TrivialOnShell χ p) : UnramifiedAt (twist ρ (galChar χ)) p := by
  intro σ hσ
  apply Units.ext
  rw [twist_apply, galChar_apply, hχ _ (cyc_onShell_of_inertia hp hσ), hρ σ hσ]
  simp

/-- **Unramified twist, trivial on the shell.** If `ρ` and its twist `ρ ⊗ χ` are unramified at `p`, and the inertia at
`p` fills the `p`-shell, then `χ` is trivial on the `p`-shell. -/
theorem trivialOnShell_of_unramified {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) {p : ℕ} (hS : ShellInertia p)
    (hρ : UnramifiedAt ρ p) (hτ : UnramifiedAt (twist ρ (galChar χ)) p) : TrivialOnShell χ p := by
  intro u hu
  obtain ⟨σ, hσ, rfl⟩ := hS u hu
  have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) =>
    (g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (hτ σ hσ)
  simp only [twist_apply, galChar_apply, hρ σ hσ, Units.val_one] at h
  exact scalar_eq_one hn h

/-- **The shell door at one prime.** For `ρ` unramified at `p ∈ {2, 3, 5, 7}`, with the inertia at `p` filling the
`p`-shell: the twist `ρ ⊗ χ` is unramified at `p` exactly when `χ` is trivial on the `p`-shell. On the proof path: the
`p`-piece of a twist mod 5040 is seen at `p` itself, by inertia. -/
theorem unramified_twist_iff {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) {p : ℕ} (hp : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7)
    (hS : ShellInertia p) (hρ : UnramifiedAt ρ p) :
    UnramifiedAt (twist ρ (galChar χ)) p ↔ TrivialOnShell χ p :=
  ⟨trivialOnShell_of_unramified hn ρ χ hS hρ, unramified_twist_of_trivialOnShell ρ χ hp hρ⟩

/-- **The shell door.** If `ρ` and its twist `ρ ⊗ χ` by a Dirichlet character mod 5040 are both unramified at 2, 3, 5
and 7, and the inertia at each fills its shell, then `χ = 1` and `ρ ⊗ χ = ρ`. On the proof path: of the twists that
grh-compact's fields cannot tell apart (`RH.RhoDelta.tear`), at most one is unramified at the four shell primes. So the
node `RH.RhoDelta.Mend`, a trace condition at every prime `p ≢ 1 (mod 5040)`, is pinned among those twists by a local
condition at 2, 3, 5, 7. This is uniqueness; an extension unramified at the shells is still an input. -/
theorem twist_eq_of_shells {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040)
    (hS2 : ShellInertia 2) (hS3 : ShellInertia 3) (hS5 : ShellInertia 5) (hS7 : ShellInertia 7)
    (hρ2 : UnramifiedAt ρ 2) (hρ3 : UnramifiedAt ρ 3) (hρ5 : UnramifiedAt ρ 5) (hρ7 : UnramifiedAt ρ 7)
    (hτ2 : UnramifiedAt (twist ρ (galChar χ)) 2) (hτ3 : UnramifiedAt (twist ρ (galChar χ)) 3)
    (hτ5 : UnramifiedAt (twist ρ (galChar χ)) 5) (hτ7 : UnramifiedAt (twist ρ (galChar χ)) 7) :
    χ = 1 ∧ twist ρ (galChar χ) = ρ := by
  have hχ : χ = 1 := eq_one_of_trivialOnShell χ
    (trivialOnShell_of_unramified hn ρ χ hS2 hρ2 hτ2) (trivialOnShell_of_unramified hn ρ χ hS3 hρ3 hτ3)
    (trivialOnShell_of_unramified hn ρ χ hS5 hρ5 hτ5) (trivialOnShell_of_unramified hn ρ χ hS7 hρ7 hτ7)
  refine ⟨hχ, ?_⟩
  subst hχ
  ext σ : 1
  apply Units.ext
  rw [twist_apply, galChar_apply, MulChar.one_apply_coe, one_smul]

/-- **The tear is ramified at 3.** If `ρ` is unramified at 3 and the inertia at 3 fills the 3-shell, the twist
`ρ ⊗ χ₋₃` by the sign of `ℚ(√-3)` (the torn copy of `RH.RhoDelta.tear`) is not unramified at 3. On the proof path: the two
representations that every field containing `ζ₅₀₄₀` sees as one are told apart at the shell 3. -/
theorem tear_ramified_at_three {n ℓ : ℕ} [Fact ℓ.Prime] (hn : 0 < n)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (hS : ShellInertia 3) (hρ : UnramifiedAt ρ 3) :
    ¬ UnramifiedAt (twist ρ (signChar ℓ (D := 3) three_pos)) 3 := by
  intro hτ
  let u0 : (ZMod 5040)ˣ := ⟨2801, 1121, by decide, by decide⟩
  obtain ⟨σ, hσ, hcyc⟩ := hS u0 ⟨5, by decide⟩
  let τ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ := σ
  set η := zeta ^ 1680 with hηdef
  have hη : IsPrimitiveRoot η 3 := zeta_spec.pow (by norm_num) (by norm_num)
  have hη2 : η ^ 2 + η + 1 = 0 := by
    have := hη.geom_sum_eq_zero (by norm_num)
    simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using this
  have hη3 : η ^ 3 = 1 := hη.pow_eq_one
  have hτη : τ η = η ^ 2 := by
    have h1 : τ η = η ^ 2801 := by
      show (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) (zeta ^ 1680) = (zeta ^ 1680) ^ 2801
      rw [map_pow, cyc_spec σ zeta_spec.pow_eq_one, hcyc, ← pow_mul, ← pow_mul, mul_comm]
      rfl
    rw [h1, show 2801 = 3 * 933 + 2 by norm_num, pow_add, pow_mul, hη3, one_pow, one_mul]
  set s := sqrtNeg 3 with hs
  have hs2 : s ^ 2 = -3 := by rw [hs, sqrtNeg_sq]; norm_num
  have hs0 : s ≠ 0 := by
    intro h0
    rw [h0] at hs2
    norm_num at hs2
  have hτs : τ s = -s := by
    rcases sqrtNeg_three_eq hη2 with h | h
    · rw [← hs] at h
      rw [h, map_add, map_mul, map_one, map_ofNat, hτη]
      linear_combination 2 * hη2
    · rw [← hs] at h
      rw [h, map_neg, map_add, map_mul, map_one, map_ofNat, hτη]
      linear_combination -2 * hη2
  have hnot : σ ∉ galE 3 := by
    intro hm
    have hfix : τ s = s := hm
    rw [hτs] at hfix
    exact hs0 (by linear_combination -hfix / 2)
  have h := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ) =>
    (g : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ))) (hτ σ hσ)
  simp only [twist_apply, signChar_of_not_mem ℓ three_pos hnot, hρ σ hσ, Units.val_one, Units.val_neg] at h
  have h1 := scalar_eq_one hn h
  have h2 : (2 : PadicAlgCl ℓ) = 0 := by linear_combination -h1
  exact two_ne_zero h2

end RH.ShellDoor
