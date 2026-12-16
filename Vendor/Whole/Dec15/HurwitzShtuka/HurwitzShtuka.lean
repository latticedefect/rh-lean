import Mathlib
import Vendor.Whole.Dec14.GaussianShtuka.GaussianShtuka
import Vendor.Whole.Dec14.CdBalance.CdClassOne

/-!
# The rank-4 rung: `D₄ = Λ₂` as an absolute shtuka with one leg at every odd prime, no hypothesis

The owner: "Build rank 4". The rung between `ℤ²` (`RH.GaussianShtuka.gaussShtukaInf`, at `p ≡ 1 mod 4`) and `E8`
(`RH.CdBalance.e8ShtukaInf`, every `p`) on the doubling tower `Λ₁ → Λ₂ → Λ₃` of `RH.CodeDescent.lam`, so that the run
`ℤ² → D₄ → E8` is hypothesis-free end to end (`doubling_run`).

* **The bundle** (`d4`, `mem_d4`, `d4_lattice`): `D₄ = {x ∈ ℤ⁴ : x₁ + x₂ + x₃ + x₄ even} ⊂ ℚ⁴`, the tree's `Λ₂ = lam 2`
  (Construction A of the even-weight code `[4, 3, 2]`; `mem_lam_two_iff`), with the dot product `x · y` (`dotForm`), not
  `½ x · y` (on `Λ₂` that is not integral, `RH.CodeDescent.lam_not_integral`). Integral and even (`d4_integral`,
  `d4_even`), index `2` in `ℤ⁴` (determinant `4`), `24` roots (`RH.CodeDescent.units_tower`).
* **Kneser data from a vector isotropic mod `p`** (`kneserOfIsotropic`, any symmetric form): in an even integral `L`,
  `v` with `B(v, v) = 2pm` and `y` with `B(y, v) = 1` give `v' = v − pm·y`, `B(v', v') ∈ 2p²ℤ`, and `y' = y + B(y, y)·v`
  with `B(y', v') = 1`. This is the lift `e8Kneser` does by hand.
* **The step at an odd prime** (`d4Kneser`, `d4_kneser_step`): `a² + b² ≡ −1 mod p` (`ZMod.sq_add_sq`), `a` even and
  `b` odd (shift by `p`), `v₀ = (1, a, b, 0)` and `y₀ = (1 − a, 1, 0, 0)` in `D₄` with `y₀ · v₀ = 1` and
  `v₀ · v₀ = 1 + a² + b² ∈ 2pℤ` (`exists_d4_vv`). One leg `p`, `[L : M] = [L' : M] = p`, balanced, `L'` integral and even.
  At `2` there is none (`no_d4Kneser_two`): `v · v ∈ 8ℤ` forces the coordinates of `v` to one parity, and then `y · v` is
  even on `D₄`.
* **With `∞` as a leg** (`kneserInfMod` for any form, `d4InfMod`, `d4InfMod_balancedInf`, `d4Inf_covolume`): the step
  read in `ℝ⁴`, scale `1`, `covol L' = covol D₄`.
* **The moduli** (`d4Moduli`): one class (data, as `rank8`), rank `4`, Hecke count `photonCount 4 p = (p + 1)²`
  (`photonCount_four`). **The Frobenius equation** (`d4Moduli_frobeniusEquation`) from
  `RH.ShtukaFamily.hasGaloisRep_photon 4`: `ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹` (`photonExps_four`), trace `(p + 1)²` at Frobenius
  (`trace_d4Rep_frob`). No new Galois input.
* **The shtukas** (`d4Shtuka`, `d4ShtukaInf`): an `AbsShtuka (Fin 4 → ℚ)` and an `AbsShtukaInf (Fin 4)` at every odd
  prime, no hypothesis.
* **The count** (`d4_mod_p`, `card_sumSq_eq_hyp`, `d4_isotropic_count`): at odd `p`, reduction maps `D₄` onto `𝔽_p⁴` with
  kernel `pD₄`, carrying `x · y` to the dot product; `x₀² + x₁² + x₂² + x₃²` over `𝔽_p` is isometric to the hyperbolic
  form `u · v` on `𝔽_p² × 𝔽_p²` (`x ↦ (z − αw, z + αw)`, `α = a + bi` of norm `−1`), so its nonzero isotropic vectors
  number `(p − 1) · photonCount 4 p` by `RH.ShtukaFamily.photonCount_isotropic` (`m = 1`): `(p + 1)²` isotropic lines.
* **Cited, the quaternion side** (`hurwitz_classNumberOne`): the Hurwitz order has class number one
  (`RH.CdBalance.classNumberOne_two`). It is the counterpart of the one-class moduli, not a proof that the genus of the
  lattice `D₄` has one class.

The capstone is `doubling_run`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HurwitzShtuka

open RH.AbsoluteShtuka RH.CdBalance RH.CodeDescent

/-! ## 1. The dot product on `ℚⁿ` -/

/-- The dot product `B(x, y) = x · y` on `ℚⁿ`. -/
def dotForm (n : ℕ) : LinearMap.BilinForm ℚ (Fin n → ℚ) :=
  LinearMap.mk₂ ℚ (fun x y => x ⬝ᵥ y)
    (fun x x' y => add_dotProduct x x' y)
    (fun c x y => smul_dotProduct c x y)
    (fun x y y' => dotProduct_add x y y')
    (fun c x y => dotProduct_smul c x y)

theorem dotForm_apply (n : ℕ) (x y : Fin n → ℚ) : dotForm n x y = x ⬝ᵥ y := rfl

theorem dotForm_symm (n : ℕ) (x y : Fin n → ℚ) : dotForm n x y = dotForm n y x := by
  rw [dotForm_apply, dotForm_apply, dotProduct_comm]

theorem dotForm_castVec (n : ℕ) (a b : Fin n → ℤ) :
    dotForm n (castVec n a) (castVec n b) = ((a ⬝ᵥ b : ℤ) : ℚ) := by
  rw [dotForm_apply, castVec_dot]

/-! ## 2. Kneser data from a vector isotropic mod `p` -/

section Lift

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : LinearMap.BilinForm ℚ V}

/-- **Kneser data from a vector isotropic mod `p`.** In an integral even lattice `L` for a symmetric `B`, a vector `v`
with `B(v, v) = 2pm` and `y` with `B(y, v) = 1` give Kneser data at `p`: `v' = v − pm·y` has `B(v', v') = 2p²m²e`
(`B(y, y) = 2e`), and `y' = y + 2e·v` has `B(y', v') = 1`. -/
def kneserOfIsotropic (L : AddSubgroup V) (p : ℕ) (hp : p.Prime) (v y : V) (hv : v ∈ L) (hy : y ∈ L)
    (hyv : B y v = 1) (m : ℤ) (hvv : B v v = 2 * p * m) (symm : ∀ x x', B x x' = B x' x)
    (integral : IsIntegral B L) (even : IsEven B L) : KneserData B where
  L := L
  p := p
  hp := hp
  v := v - ((p : ℤ) * m) • y
  y := y + (2 * (even y hy).choose) • v
  hv := L.sub_mem hv (L.zsmul_mem hy _)
  hy := L.add_mem hy (L.zsmul_mem hv _)
  hyv := by
    have he := (even y hy).choose_spec
    generalize (even y hy).choose = e at he ⊢
    have hvy : B v y = 1 := by rw [symm, hyv]
    simp only [map_sub, map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply, zsmul_eq_mul]
    rw [hyv, hvy, hvv, he]
    push_cast
    ring
  hvv := by
    have he := (even y hy).choose_spec
    have hvy : B v y = 1 := by rw [symm, hyv]
    generalize (even y hy).choose = e at he ⊢
    refine ⟨m ^ 2 * e, ?_⟩
    simp only [map_sub, map_zsmul, LinearMap.sub_apply, LinearMap.smul_apply, zsmul_eq_mul]
    rw [hyv, hvy, hvv, he]
    push_cast
    ring
  symm := symm
  integral := integral
  even := even

end Lift

/-! ## 3. `D₄ = Λ₂` -/

/-- Membership in `Λ₂ = lam 2`: the coordinate sum is even. -/
theorem mem_lam_two_iff (y : Fin 4 → ℤ) : y ∈ lam 2 ↔ (2 : ℤ) ∣ y 0 + y 1 + y 2 + y 3 := by
  rw [mem_lam_two]
  show ∑ i : Fin 4, RH.OpenAIERH.Tensor.redN 4 y i = 0 ↔ _
  rw [Fin.sum_univ_four]
  have h := ZMod.intCast_zmod_eq_zero_iff_dvd (y 0 + y 1 + y 2 + y 3) 2
  push_cast at h
  exact h

/-- **`D₄` in `ℚ⁴`**: the tree's `Λ₂` (`RH.CodeDescent.lam 2`, Construction A of the even-weight code `[4, 3, 2]`),
`{x ∈ ℤ⁴ : x₁ + x₂ + x₃ + x₄ even}`, with the dot product. -/
def d4 : AddSubgroup (Fin 4 → ℚ) := (lam 2).map (castVec 4)

theorem mem_d4 {x : Fin 4 → ℚ} : x ∈ d4 ↔ ∃ y : Fin 4 → ℤ, (2 : ℤ) ∣ y 0 + y 1 + y 2 + y 3 ∧ castVec 4 y = x := by
  rw [d4, AddSubgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (mem_lam_two_iff y).1 hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (mem_lam_two_iff y).2 hy, rfl⟩

theorem d4_integral : IsIntegral (dotForm 4) d4 := by
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
  exact ⟨a ⬝ᵥ b, dotForm_castVec 4 a b⟩

theorem dot_self_four (a : Fin 4 → ℤ) : a ⬝ᵥ a = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 := by
  simp [dotProduct, Fin.sum_univ_four, sq]

/-- `D₄` is even: `x · x ≡ x₁ + x₂ + x₃ + x₄ mod 2`. -/
theorem d4_even : IsEven (dotForm 4) d4 := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨k, hk⟩ := (mem_lam_two_iff a).1 ha
  obtain ⟨r0, hr0⟩ := Int.even_mul_pred_self (a 0)
  obtain ⟨r1, hr1⟩ := Int.even_mul_pred_self (a 1)
  obtain ⟨r2, hr2⟩ := Int.even_mul_pred_self (a 2)
  obtain ⟨r3, hr3⟩ := Int.even_mul_pred_self (a 3)
  refine ⟨k + r0 + r1 + r2 + r3, ?_⟩
  rw [dotForm_castVec, dot_self_four]
  have : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 2 * (k + r0 + r1 + r2 + r3) := by
    linear_combination hk + hr0 + hr1 + hr2 + hr3
  exact_mod_cast this

/-! ## 4. The Kneser step of `D₄` at an odd prime -/

theorem exists_even_shift (q x : ℤ) (hq : Odd q) : ∃ t : ℤ, Even (x + q * t) := by
  rcases Int.even_or_odd x with h | h
  · exact ⟨0, by simpa using h⟩
  · exact ⟨1, by simpa using h.add_odd hq⟩

theorem exists_odd_shift (q x : ℤ) (hq : Odd q) : ∃ t : ℤ, Odd (x + q * t) := by
  rcases Int.even_or_odd x with h | h
  · exact ⟨1, by simpa using h.add_odd hq⟩
  · exact ⟨0, by simpa using h⟩

/-- **An isotropic vector mod `p` of shape `(1, a, b, 0)`.** At an odd prime `p`, `a² + b² ≡ −1 mod p` is solvable
(`ZMod.sq_add_sq`), with `a` even and `b` odd (shift by `p`). -/
theorem exists_d4AB (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a b : ℤ, Even a ∧ Odd b ∧ (p : ℤ) ∣ 1 + a ^ 2 + b ^ 2 := by
  have := Fact.mk hp
  obtain ⟨α, β, h⟩ := ZMod.sq_add_sq p (-1)
  have hq : Odd (p : ℤ) := by
    have := hp.eq_two_or_odd'.resolve_left hp2
    exact_mod_cast this
  obtain ⟨t, ht⟩ := exists_even_shift p (α.val : ℤ) hq
  obtain ⟨s, hs⟩ := exists_odd_shift p (β.val : ℤ) hq
  refine ⟨_, _, ht, hs, ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_self, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination h

/-- The even `a` of `exists_d4AB`. -/
def d4A (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ℤ := (exists_d4AB p hp hp2).choose

/-- The odd `b` of `exists_d4AB`. -/
def d4B (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : ℤ := (exists_d4AB p hp hp2).choose_spec.choose

theorem d4AB_spec (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    Even (d4A p hp hp2) ∧ Odd (d4B p hp hp2) ∧ (p : ℤ) ∣ 1 + d4A p hp hp2 ^ 2 + d4B p hp hp2 ^ 2 :=
  (exists_d4AB p hp hp2).choose_spec.choose_spec

/-- The isotropic vector mod `p`: `v₀ = (1, a, b, 0)`. -/
def d4V0 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Fin 4 → ℤ := ![1, d4A p hp hp2, d4B p hp hp2, 0]

/-- Its partner `y₀ = (1 − a, 1, 0, 0)` in `D₄`, with `y₀ · v₀ = 1`. -/
def d4Y0 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : Fin 4 → ℤ := ![1 - d4A p hp hp2, 1, 0, 0]

theorem d4V0_mem (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : d4V0 p hp hp2 ∈ lam 2 := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, -⟩ := d4AB_spec p hp hp2
  rw [mem_lam_two_iff]
  refine ⟨r + s + 1, ?_⟩
  simp only [d4V0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hr, hs]
  ring

theorem d4Y0_mem (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : d4Y0 p hp hp2 ∈ lam 2 := by
  obtain ⟨⟨r, hr⟩, -, -⟩ := d4AB_spec p hp hp2
  rw [mem_lam_two_iff]
  refine ⟨1 - r, ?_⟩
  simp only [d4Y0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  rw [hr]
  ring

theorem d4_yv (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : d4Y0 p hp hp2 ⬝ᵥ d4V0 p hp hp2 = 1 := by
  simp [d4Y0, d4V0, dotProduct, Fin.sum_univ_four]

/-- `v₀ · v₀ = 1 + a² + b² = 2pm`. -/
theorem exists_d4_vv (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ m : ℤ, d4V0 p hp hp2 ⬝ᵥ d4V0 p hp hp2 = 2 * p * m := by
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩, ⟨c, hc⟩⟩ := d4AB_spec p hp hp2
  have hvv : d4V0 p hp hp2 ⬝ᵥ d4V0 p hp hp2 = 1 + d4A p hp hp2 ^ 2 + d4B p hp hp2 ^ 2 := by
    simp [d4V0, dotProduct, Fin.sum_univ_four, sq]
  have hq : Odd (p : ℤ) := by
    have := hp.eq_two_or_odd'.resolve_left hp2
    exact_mod_cast this
  have hev : Even ((p : ℤ) * c) := by
    rw [← hc, hr, hs]
    exact ⟨1 + 2 * r ^ 2 + 2 * s ^ 2 + 2 * s, by ring⟩
  obtain ⟨m, hm⟩ := (Int.even_mul.1 hev).resolve_left (Int.not_even_iff_odd.2 hq)
  exact ⟨m, by rw [hvv, hc, hm]; ring⟩

/-- **`D₄`'s Kneser step at an odd prime `p`**: `kneserOfIsotropic` on `v₀ = (1, a, b, 0)`, `y₀ = (1 − a, 1, 0, 0)`. -/
def d4Kneser (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : KneserData (dotForm 4) :=
  kneserOfIsotropic d4 p hp (castVec 4 (d4V0 p hp hp2)) (castVec 4 (d4Y0 p hp hp2))
    ⟨_, d4V0_mem p hp hp2, rfl⟩ ⟨_, d4Y0_mem p hp hp2, rfl⟩
    (by rw [dotForm_castVec, d4_yv]; norm_num) (exists_d4_vv p hp hp2).choose
    (by rw [dotForm_castVec]; exact_mod_cast (exists_d4_vv p hp hp2).choose_spec)
    (dotForm_symm 4) d4_integral d4_even

theorem d4Kneser_L (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : (d4Kneser p hp hp2).L = d4 := rfl

theorem d4Kneser_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : (d4Kneser p hp hp2).p = p := rfl

theorem d4Kneser_v (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (d4Kneser p hp hp2).v = castVec 4 (d4V0 p hp hp2) -
      ((p : ℤ) * (exists_d4_vv p hp hp2).choose) • castVec 4 (d4Y0 p hp hp2) := rfl

/-- **Kneser's step of `D₄` at an odd prime `p`**: legs `{p}`, `[L : M] = [L' : M] = p`, balanced prime by prime and in
total, `L ⊓ L' = M`, and the neighbour again integral and even. -/
theorem d4_kneser_step (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (d4Kneser p hp hp2).toLegModification.legs = {p} ∧ (d4Kneser p hp hp2).toLegModification.down = p ∧
      (d4Kneser p hp hp2).toLegModification.up = p ∧ (d4Kneser p hp hp2).toLegModification.Balanced ∧
      (d4Kneser p hp hp2).toLegModification.degChange = 0 ∧
      d4 ⊓ (d4Kneser p hp hp2).L' = (d4Kneser p hp hp2).M ∧ IsIntegral (dotForm 4) (d4Kneser p hp hp2).L' ∧
      IsEven (dotForm 4) (d4Kneser p hp hp2).L' :=
  (d4Kneser p hp hp2).kneser_shtuka

/-- Mod `4`: a vector of `(ℤ/4)⁴` with even coordinate sum and `Σ aᵢ² = 0` has all its coordinates of one parity
(squares mod `4` count the odd coordinates). -/
theorem sameParity_mod_four : ∀ a₀ a₁ a₂ a₃ : ZMod 4, 2 * (a₀ + a₁ + a₂ + a₃) = 0 →
    a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2 = 0 → 2 * (a₁ - a₀) = 0 ∧ 2 * (a₂ - a₀) = 0 ∧ 2 * (a₃ - a₀) = 0 := by
  decide

theorem two_dvd_of_mod_four {x : ℤ} (h : ((2 * x : ℤ) : ZMod 4) = 0) : (2 : ℤ) ∣ x := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 4).1 h
  exact ⟨k, by push_cast at hk; linarith⟩

/-- **No Kneser step of `D₄` at `2`.** `D₄` is not unimodular at `2`: a vector `v ∈ D₄` with `v · v ∈ 8ℤ` has all its
coordinates of one parity, so `y · v` is even for every `y ∈ D₄`, and no `y` has `y · v = 1`. The legs of the `D₄` rung
are exactly the odd primes (`d4Kneser` at each of them). -/
theorem no_d4Kneser_two (K : KneserData (dotForm 4)) (hL : K.L = d4) : K.p ≠ 2 := by
  intro h2
  have hv := K.hv
  have hy := K.hy
  rw [hL] at hv hy
  obtain ⟨a, ha, hav⟩ := hv
  obtain ⟨b, hb, hby⟩ := hy
  have hyv := K.hyv
  obtain ⟨z, hz⟩ := K.hvv
  rw [← hav, ← hby, dotForm_castVec] at hyv
  rw [← hav, dotForm_castVec, h2] at hz
  have hba : b ⬝ᵥ a = 1 := by exact_mod_cast hyv
  have haa : a ⬝ᵥ a = 8 * z := by
    have : ((a ⬝ᵥ a : ℤ) : ℚ) = ((8 * z : ℤ) : ℚ) := by rw [hz]; push_cast; ring
    exact_mod_cast this
  obtain ⟨k, hk⟩ := (mem_lam_two_iff a).1 ha
  obtain ⟨l, hl⟩ := (mem_lam_two_iff b).1 hb
  have hsum : 2 * ((a 0 : ZMod 4) + a 1 + a 2 + a 3) = 0 := by
    have : ((2 * (a 0 + a 1 + a 2 + a 3) : ℤ) : ZMod 4) = ((4 * k : ℤ) : ZMod 4) := by rw [hk]; ring_nf
    push_cast at this
    rw [this, show (4 : ZMod 4) = 0 from rfl, zero_mul]
  have hsq : (a 0 : ZMod 4) ^ 2 + (a 1 : ZMod 4) ^ 2 + (a 2 : ZMod 4) ^ 2 + (a 3 : ZMod 4) ^ 2 = 0 := by
    have : ((a ⬝ᵥ a : ℤ) : ZMod 4) = ((8 * z : ℤ) : ZMod 4) := by rw [haa]
    rw [dot_self_four] at this
    push_cast at this
    rw [this, show (8 : ZMod 4) = 0 from rfl, zero_mul]
  obtain ⟨e1, e2, e3⟩ := sameParity_mod_four _ _ _ _ hsum hsq
  obtain ⟨d1, hd1⟩ := two_dvd_of_mod_four (x := a 1 - a 0) (by push_cast; exact e1)
  obtain ⟨d2, hd2⟩ := two_dvd_of_mod_four (x := a 2 - a 0) (by push_cast; exact e2)
  obtain ⟨d3, hd3⟩ := two_dvd_of_mod_four (x := a 3 - a 0) (by push_cast; exact e3)
  have hexp : b ⬝ᵥ a = 2 * (a 0 * l + b 1 * d1 + b 2 * d2 + b 3 * d3) := by
    have : b ⬝ᵥ a = b 0 * a 0 + b 1 * a 1 + b 2 * a 2 + b 3 * a 3 := by simp [dotProduct, Fin.sum_univ_four]
    rw [this]
    linear_combination a 0 * hl + b 1 * hd1 + b 2 * hd2 + b 3 * hd3
  omega

/-! ## 5. With `∞` as a leg: a Kneser step read in `ℝⁿ`, for any form -/

section Inf

variable {n : ℕ}

/-- A subgroup of `ℚⁿ` with integer coordinates. -/
def IntCoords (L : AddSubgroup (Fin n → ℚ)) : Prop := ∀ x ∈ L, ∀ i, ∃ z : ℤ, x i = z

/-- A subgroup of `ℚⁿ` containing `2eᵢ` for every `i`. -/
def TwoSpans (L : AddSubgroup (Fin n → ℚ)) : Prop := ∀ i, (2 : ℚ) • (Pi.single i 1 : Fin n → ℚ) ∈ L

theorem disc_of_intCoords {L : AddSubgroup (Fin n → ℚ)} (h : IntCoords L) : DiscreteTopology (realLat n L) := by
  refine discreteTopology_of_int n 1 one_pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  choose z hz using h y hy
  exact ⟨z, fun i => by rw [castR_apply, hz i]; push_cast; ring⟩

theorem span_of_twoSpans {L : AddSubgroup (Fin n → ℚ)} (h : TwoSpans L) :
    Submodule.span ℝ ((realLat n L : Submodule ℤ (Fin n → ℝ)) : Set (Fin n → ℝ)) = ⊤ := by
  refine span_top_of_smul_single n _ 2 two_ne_zero fun i => mem_realLat.mpr ⟨_, h i, ?_⟩
  funext j
  rw [castR_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij]

variable {B : LinearMap.BilinForm ℚ (Fin n → ℚ)} (K : KneserData B)

theorem disc_L' (hi : IntCoords K.L) : DiscreteTopology (realLat n K.L') := by
  refine discreteTopology_of_int n K.p K.hp.pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  obtain ⟨u, hu, k, rfl⟩ := K.mem_L'_iff.mp hy
  choose zu hzu using hi u (K.M_le_L hu)
  choose zv hzv using hi K.v K.hv
  refine ⟨fun i => (K.p : ℤ) * zu i + k * zv i, fun i => ?_⟩
  have hp0 : (K.p : ℚ) ≠ 0 := K.p_ne_zero
  have key : (K.p : ℚ) * (u + k • K.w) i = ((K.p * zu i + k * zv i : ℤ) : ℚ) := by
    rw [Pi.add_apply, Pi.smul_apply, KneserData.w, Pi.smul_apply, hzu i, hzv i, zsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
  rw [castR_apply]
  exact_mod_cast key

theorem relIndex_real :
    ((realLat n K.L).toAddSubgroup ⊓ (realLat n K.L').toAddSubgroup).relIndex (realLat n K.L).toAddSubgroup = K.p := by
  rw [realLat, realLat, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    relIndex_map_inf_left _ _ _ (castR_injective n)]
  exact K.down_eq

theorem zlat_L (hi : IntCoords K.L) (hs : TwoSpans K.L) :
    @IsZLattice ℝ _ _ _ _ (realLat n K.L) (disc_of_intCoords hi) :=
  @IsZLattice.mk ℝ _ _ _ _ _ (disc_of_intCoords hi) (span_of_twoSpans hs)

theorem zlat_L' (hi : IntCoords K.L) (hs : TwoSpans K.L) :
    @IsZLattice ℝ _ _ _ _ (realLat n K.L') (disc_L' K hi) := by
  refine @IsZLattice.mk ℝ _ _ _ _ _ (disc_L' K hi) ?_
  have h := span_inf_eq_top (realLat n K.L) (realLat n K.L') (span_of_twoSpans hs)
    (by rw [relIndex_real]; exact K.hp.ne_zero)
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono fun _ hx => (Submodule.mem_inf.mp hx).2

/-- **A Kneser step for any form, with `∞` as a leg**: `L` and its neighbour `L'` read in `ℝⁿ` (`realLat`), the leg `p`,
scale `1`. -/
def kneserInfMod (hi : IntCoords K.L) (hs : TwoSpans K.L) : InfModification (Fin n) where
  toLegModification := mapLeg K.toLegModification (castR n) (castR_injective n)
  Lz := realLat n K.L
  L'z := realLat n K.L'
  discL := disc_of_intCoords hi
  zlatL := zlat_L K hi hs
  discL' := disc_L' K hi
  zlatL' := zlat_L' K hi hs
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := 1
  scale_pos := one_pos

variable (hi : IntCoords K.L) (hs : TwoSpans K.L)

theorem kneserInfMod_down_up : (kneserInfMod K hi hs).down = K.p ∧ (kneserInfMod K hi hs).up = K.p :=
  ⟨(mapLeg_down K.toLegModification (castR n) (castR_injective n)).trans K.down_eq,
    (mapLeg_up K.toLegModification (castR n) (castR_injective n)).trans K.up_eq⟩

/-- **Balanced with `∞` as a leg, at scale `1`**: both indices are `p`, so `covol L = covol L'`. -/
theorem kneserInfMod_balancedInf : (kneserInfMod K hi hs).BalancedInf := by
  rw [InfModification.balancedInf_iff, degChangeInf, LegModification.degChange]
  obtain ⟨hd, hu⟩ := kneserInfMod_down_up K hi hs
  have hs1 : (kneserInfMod K hi hs).scale = 1 := rfl
  rw [hd, hu, hs1, Real.log_one]
  ring

end Inf

theorem d4_intCoords : IntCoords d4 := by
  rintro _ ⟨y, -, rfl⟩ i
  exact ⟨y i, rfl⟩

theorem d4_twoSpans : TwoSpans d4 := by
  intro i
  refine mem_d4.2 ⟨(2 : ℤ) • Pi.single i 1, ?_, ?_⟩
  · fin_cases i <;> decide
  · funext j
    by_cases hij : j = i
    · subst hij
      simp [castVec]
    · simp [castVec, hij]

/-- **`D₄`'s Kneser step at an odd prime, with `∞` as a leg**: `D₄` and its `p`-neighbour in `ℝ⁴`, scale `1`. -/
def d4InfMod (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : InfModification (Fin 4) :=
  kneserInfMod (d4Kneser p hp hp2) d4_intCoords d4_twoSpans

theorem d4InfMod_down_up (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (d4InfMod p hp hp2).down = p ∧ (d4InfMod p hp hp2).up = p :=
  kneserInfMod_down_up (d4Kneser p hp hp2) d4_intCoords d4_twoSpans

theorem d4InfMod_balancedInf (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : (d4InfMod p hp hp2).BalancedInf :=
  kneserInfMod_balancedInf (d4Kneser p hp hp2) d4_intCoords d4_twoSpans

/-- **The neighbour keeps the covolume**: `covol L' = covol D₄` in `ℝ⁴`. -/
theorem d4Inf_covolume (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ZLattice.covolume (d4InfMod p hp hp2).L'z = ZLattice.covolume (d4InfMod p hp hp2).Lz := by
  have h := d4InfMod_balancedInf p hp hp2
  rw [InfModification.BalancedInf, covolume_scaleLattice] at h
  have hs : (d4InfMod p hp hp2).scale = 1 := rfl
  simp only [hs, Real.sqrt_one, abs_one, one_pow, one_mul] at h
  exact h.symm

/-! ## 6. The moduli: one class, `photonCount 4 p = (p + 1)²` one-leg modifications -/

open RH.ShtukaFamily RH.GluedGenus

/-- **`photonCount 4 p = (p + 1)²`**: `1 + p + p² + p`. -/
theorem photonCount_four (p : ℕ) : photonCount 4 p = (p + 1) ^ 2 := by
  simp [photonCount, Finset.sum_range_succ]
  ring

theorem photonCount_four_pos (p : ℕ) : 0 < photonCount 4 p := by
  rw [photonCount_four]
  positivity

/-- **The moduli of `D₄`**: one class (the genus of `D₄` has class number one; here it is data, as for `rank8`), rank
`4`, and `photonCount 4 p = (p + 1)²` one-leg modifications of the class at `p`. -/
abbrev d4Moduli : LegModuli where
  X := Fin 1
  rank := 4
  hecke p _ _ := photonCount 4 p

/-- An eigensystem of the one-leg Hecke operators of `d4Moduli` has eigenvalue `photonCount 4 p` at every prime. -/
theorem d4Moduli_eigen {f : Fin 1 → ℚ} {a : ℕ → ℚ} (h : d4Moduli.IsEigen f a) {p : ℕ} (hp : p.Prime) :
    a p = photonCount 4 p := by
  obtain ⟨hf, ha⟩ := h
  have h0 : f 0 ≠ 0 := by
    intro h0
    apply hf
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  have := congrFun (ha p hp) 0
  simp [LegModuli.heckeOp, d4Moduli, Matrix.mulVec, dotProduct] at this
  exact (this.resolve_right h0).symm

/-- **The Frobenius equation of the `D₄` moduli, with no hypothesis**: every eigensystem of its one-leg Hecke operators
is the system of Frobenius traces of the continuous `2`-adic representation `ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹`
(`RH.ShtukaFamily.hasGaloisRep_photon 4`). -/
theorem d4Moduli_frobeniusEquation : d4Moduli.FrobeniusEquation := fun _ _ h =>
  HasGaloisRep.congr_vendored (fun _ hp => (d4Moduli_eigen h hp).symm) (hasGaloisRep_photon 4 (by norm_num))

/-! ## 7. The absolute shtuka of rank 4 -/

/-- **`D₄` at an odd prime `p` is an absolute shtuka, with no hypothesis**: Kneser's step of `D₄` at `p`, the one-class
moduli with `(p + 1)²` neighbours, and its Frobenius equation by `ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹`. -/
def d4Shtuka (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : AbsShtuka (Fin 4 → ℚ) where
  toLegModification := (d4Kneser p hp hp2).toLegModification
  leg := p
  legs_eq := rfl
  balanced := (d4Kneser p hp hp2).down_eq.trans (d4Kneser p hp hp2).up_eq.symm
  moduli := d4Moduli
  cls _ := (0 : Fin 1)
  counted := photonCount_four_pos p
  frobenius := d4Moduli_frobeniusEquation

/-- **`D₄` at an odd prime `p` is an absolute shtuka with `∞` as a leg, with no hypothesis**, at scale `1`. -/
def d4ShtukaInf (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : AbsShtukaInf (Fin 4) where
  toInfModification := d4InfMod p hp hp2
  leg := p
  legs_eq := rfl
  balancedInf := d4InfMod_balancedInf p hp hp2
  moduli := d4Moduli
  cls _ := (0 : Fin 1)
  counted := photonCount_four_pos p
  frobenius := d4Moduli_frobeniusEquation

/-- `d4ShtukaInf` is balanced both ways: at the finite leg (`down = up = p`) and with `∞` as a leg. -/
theorem d4ShtukaInf_balanced (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    (d4ShtukaInf p hp hp2).Balanced ∧ degChangeInf (d4ShtukaInf p hp hp2).toLegModification 4 1 = 0 := by
  obtain ⟨hd, hu⟩ := d4InfMod_down_up p hp hp2
  refine ⟨(LegModification.balanced_iff _).mpr (hd.trans hu.symm), ?_⟩
  exact (d4ShtukaInf p hp hp2).degChangeInf_eq_zero

/-! ## 8. The count: `D₄` mod `p` is the split quaternary space, with `(p + 1)²` isotropic lines -/

/-- Reduction mod `p` on `ℤ⁴`. -/
def redP (p : ℕ) : (Fin 4 → ℤ) →+ (Fin 4 → ZMod p) := AddMonoidHom.compLeft (Int.castAddHom (ZMod p)) (Fin 4)

theorem redP_apply {p : ℕ} (y : Fin 4 → ℤ) (i : Fin 4) : redP p y i = (y i : ZMod p) := rfl

/-- Reduction carries the dot product to the dot product. -/
theorem redP_dot {p : ℕ} (y y' : Fin 4 → ℤ) : ((y ⬝ᵥ y' : ℤ) : ZMod p) = redP p y ⬝ᵥ redP p y' := by
  simp [dotProduct, redP_apply]

section Count

variable {p : ℕ} [Fact p.Prime]

theorem two_ne_zero_zmod (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 h')

/-- **The isometry to the hyperbolic space.** For `α² + β² = −1` in `𝔽_p`, with `z = (x₀, x₁)`, `w = (x₂, x₃)` and
`αw = (αx₂ − βx₃, βx₂ + αx₃)` (multiplication by `α + βi`, of norm `−1`): `x ↦ (z − αw, z + αw)`. -/
def toHyp (α β : ZMod p) (x : Fin 4 → ZMod p) : (Fin (1 + 1) → ZMod p) × (Fin (1 + 1) → ZMod p) :=
  (![x 0 - (α * x 2 - β * x 3), x 1 - (β * x 2 + α * x 3)],
    ![x 0 + (α * x 2 - β * x 3), x 1 + (β * x 2 + α * x 3)])

/-- Its inverse: `z = (u + v)/2`, `w = (α + βi)⁻¹ (v − u)/2 = −(α − βi)(v − u)/2`. -/
def ofHyp (α β : ZMod p) (uv : (Fin (1 + 1) → ZMod p) × (Fin (1 + 1) → ZMod p)) : Fin 4 → ZMod p :=
  ![(2 : ZMod p)⁻¹ * (uv.1 0 + uv.2 0), (2 : ZMod p)⁻¹ * (uv.1 1 + uv.2 1),
    -(α * ((2 : ZMod p)⁻¹ * (uv.2 0 - uv.1 0)) + β * ((2 : ZMod p)⁻¹ * (uv.2 1 - uv.1 1))),
    β * ((2 : ZMod p)⁻¹ * (uv.2 0 - uv.1 0)) - α * ((2 : ZMod p)⁻¹ * (uv.2 1 - uv.1 1))]

/-- **`x · x = u · v`**: the sum of four squares is the hyperbolic form `u₀v₀ + u₁v₁`. -/
theorem toHyp_dot {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) (x : Fin 4 → ZMod p) :
    (toHyp α β x).1 ⬝ᵥ (toHyp α β x).2 = x ⬝ᵥ x := by
  have hx : x ⬝ᵥ x = x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 := by
    simp only [dotProduct, Fin.sum_univ_four]
  rw [hx]
  simp only [toHyp, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    add_zero]
  linear_combination (-(x 2 ^ 2 + x 3 ^ 2)) * h

/-- `toHyp` as an equivalence. -/
def hypEquiv (hp2 : p ≠ 2) {α β : ZMod p} (h : α ^ 2 + β ^ 2 = -1) :
    (Fin 4 → ZMod p) ≃ ((Fin (1 + 1) → ZMod p) × (Fin (1 + 1) → ZMod p)) where
  toFun := toHyp α β
  invFun := ofHyp α β
  left_inv x := by
    have ht : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp2)
    set t := (2 : ZMod p)⁻¹
    funext i
    fin_cases i
    · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.isValue]
      linear_combination x 0 * ht
    · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.mk_one, Fin.isValue]
      linear_combination x 1 * ht
    · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
        Matrix.tail_cons, Fin.reduceFinMk, Fin.isValue]
      linear_combination (-2 * t * x 2) * h + x 2 * ht
    · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_three,
        Matrix.tail_cons, Fin.reduceFinMk, Fin.isValue]
      linear_combination (-2 * t * x 3) * h + x 3 * ht
  right_inv uv := by
    have ht : 2 * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (two_ne_zero_zmod hp2)
    set t := (2 : ZMod p)⁻¹
    obtain ⟨u, v⟩ := uv
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · fin_cases i
      · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons, Fin.zero_eta, Fin.isValue]
        linear_combination (t * (v 0 - u 0)) * h + u 0 * ht
      · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons, Fin.mk_one, Fin.isValue]
        linear_combination (t * (v 1 - u 1)) * h + u 1 * ht
    · fin_cases i
      · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons, Fin.zero_eta, Fin.isValue]
        linear_combination (-(t * (v 0 - u 0))) * h + v 0 * ht
      · simp only [toHyp, ofHyp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons, Fin.mk_one, Fin.isValue]
        linear_combination (-(t * (v 1 - u 1))) * h + v 1 * ht

/-- **The sum of four squares over `𝔽_p` is split**: its isotropic vectors are in bijection with those of the hyperbolic
form `u · v` on `𝔽_p² × 𝔽_p²`. -/
theorem card_sumSq_eq_hyp (hp2 : p ≠ 2) :
    ((Finset.univ : Finset (Fin 4 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card =
      ((Finset.univ : Finset ((Fin (1 + 1) → ZMod p) × (Fin (1 + 1) → ZMod p))).filter
        fun v => v.1 ⬝ᵥ v.2 = 0).card := by
  obtain ⟨α, β, h⟩ := ZMod.sq_add_sq p (-1)
  refine Finset.card_equiv (hypEquiv hp2 h) fun x => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [show hypEquiv hp2 h x = toHyp α β x from rfl, toHyp_dot h]

/-- **`photonCount 4 p` counts the isotropic lines of `D₄` mod `p`.** At an odd prime, the sum of four squares over `𝔽_p`
(the form of `D₄/pD₄`, `d4_mod_p`) has `(p − 1) · photonCount 4 p = (p − 1)(p + 1)²` nonzero isotropic vectors: it is
the split quaternary space of `RH.ShtukaFamily.photonCount_isotropic` (`m = 1`). -/
theorem d4_isotropic_count (hp2 : p ≠ 2) :
    ((((Finset.univ : Finset (Fin 4 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
      ((p : ℤ) - 1) * (photonCount 4 p : ℤ) ∧ photonCount 4 p = (p + 1) ^ 2 := by
  refine ⟨?_, photonCount_four p⟩
  rw [card_sumSq_eq_hyp hp2]
  exact photonCount_isotropic p 1

/-! ### `D₄/pD₄ = 𝔽_p⁴` with the sum of four squares -/

/-- **`D₄ → 𝔽_p⁴` is onto** at odd `p`: `r` is the reduction of `2 · lift(r/2) ∈ D₄`. -/
theorem redP_surjective (hp2 : p ≠ 2) (r : Fin 4 → ZMod p) : ∃ y ∈ lam 2, redP p y = r := by
  set g : Fin 4 → ℤ := fun i => ((((2 : ZMod p)⁻¹ * r i).val : ℕ) : ℤ) with hg
  refine ⟨(2 : ℤ) • g, ?_, ?_⟩
  · rw [mem_lam_two_iff]
    exact ⟨g 0 + g 1 + g 2 + g 3, by simp only [Pi.smul_apply, smul_eq_mul]; ring⟩
  · funext i
    rw [redP_apply]
    simp only [Pi.smul_apply, smul_eq_mul, hg]
    push_cast
    rw [ZMod.natCast_zmod_val, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero_zmod hp2), one_mul]

/-- **The kernel of `D₄ → 𝔽_p⁴` is `pD₄`** at odd `p`. -/
theorem redP_eq_zero_iff (hp2 : p ≠ 2) {y : Fin 4 → ℤ} (hy : y ∈ lam 2) :
    redP p y = 0 ↔ ∃ z ∈ lam 2, y = (p : ℤ) • z := by
  constructor
  · intro h
    have hd : ∀ i, (p : ℤ) ∣ y i := fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun h i)
    choose z hz using hd
    refine ⟨z, ?_, funext fun i => by rw [Pi.smul_apply, hz i, smul_eq_mul]⟩
    rw [mem_lam_two_iff] at hy ⊢
    have hs : y 0 + y 1 + y 2 + y 3 = p * (z 0 + z 1 + z 2 + z 3) := by rw [hz 0, hz 1, hz 2, hz 3]; ring
    rw [hs] at hy
    have hq : Odd (p : ℤ) := by
      have := (Fact.out : p.Prime).eq_two_or_odd'.resolve_left hp2
      exact_mod_cast this
    exact even_iff_two_dvd.1 ((Int.even_mul.1 (even_iff_two_dvd.2 hy)).resolve_left (Int.not_even_iff_odd.2 hq))
  · rintro ⟨z, -, rfl⟩
    funext i
    rw [redP_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [ZMod.natCast_self, zero_mul]
    rfl

/-- **`D₄/pD₄` is `𝔽_p⁴` with the sum of four squares**, at every odd prime: reduction mod `p` maps `D₄` onto `𝔽_p⁴`
with kernel `pD₄` and carries `x · y` to the dot product. So the isotropic lines of `D₄/pD₄` are those of
`d4_isotropic_count`: `photonCount 4 p = (p + 1)²` of them. -/
theorem d4_mod_p (hp2 : p ≠ 2) :
    (∀ r : Fin 4 → ZMod p, ∃ y ∈ lam 2, redP p y = r) ∧
      (∀ y ∈ lam 2, redP p y = 0 ↔ ∃ z ∈ lam 2, y = (p : ℤ) • z) ∧
      (∀ y y' : Fin 4 → ℤ, ((y ⬝ᵥ y' : ℤ) : ZMod p) = redP p y ⬝ᵥ redP p y') :=
  ⟨redP_surjective hp2, fun _ hy => redP_eq_zero_iff hp2 hy, redP_dot⟩

end Count

/-! ## 9. The three Frobenius representations, the tower, the Hurwitz order -/

section Reps

open RH.ShtukaFamily RH.GluedGenus RH.GaussianShtuka

/-- The exponents of the rank-4 photon: `ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹`. -/
theorem photonExps_four : photonExps 4 = ![0, 1, 2, 1] := by
  funext i
  fin_cases i <;> rfl

/-- The exponents of the rank-8 photon are E8's: `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³`. -/
theorem photonExps_eight : photonExps 8 = e8Exps := by
  funext i
  fin_cases i <;> rfl

theorem e8Exps_eq : e8Exps = ![0, 1, 2, 3, 4, 5, 6, 3] := rfl

/-- E8's neighbour count is the rank-8 photon count. -/
theorem e8Neighbours_eq (p : ℕ) : e8Neighbours p = photonCount 8 p := by
  simp [e8Neighbours, photonCount]

/-- At a split prime the Gaussian count is the rank-2 photon count, `2`. -/
theorem gaussCount_eq_photonCount_two {p : ℕ} (hp1 : p % 4 = 1) : gaussCount p = photonCount 2 p := by
  rw [gaussCount_one_mod_four hp1]
  simp [photonCount]

/-- **`1 ⊕ χ₄` at Frobenius**: trace `1 + χ₄(p)`, the Gaussian count, at every odd prime. -/
theorem trace_gaussRep_frob {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) : Matrix.trace (gaussRep σ) = ((gaussCount p : ℕ) : PadicAlgCl 2) := by
  rw [trace_gaussRep, chi4Gal_frob hp hp2 hσ,
    show ((gaussCount p : ℕ) : PadicAlgCl 2) = ((gaussCount p : ℤ) : PadicAlgCl 2) from (Int.cast_natCast _).symm,
    gaussCount_cast]
  push_cast
  ring

/-- **`ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹` at Frobenius**: trace `1 + 2p + p² = (p + 1)²`, the `D₄` count, at every odd prime. -/
theorem trace_d4Rep_frob {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) :
    Matrix.trace (diagCyc 2 (photonExps 4) σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl 2)) =
      ((photonCount 4 p : ℕ) : PadicAlgCl 2) := by
  rw [trace_diagCyc_frob 2 _ hp hp2 hσ, photonExps_four, Fin.sum_univ_four, photonCount_four]
  simp
  ring

/-- **`ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` at Frobenius**: trace `1 + p + ⋯ + p⁶ + p³`, the E8 count, at every odd prime. -/
theorem trace_e8Rep_frob {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) :
    Matrix.trace (diagCyc 2 e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl 2)) =
      ((e8Neighbours p : ℕ) : PadicAlgCl 2) := by
  rw [trace_diagCyc_frob 2 _ hp hp2 hσ, e8Exps_eq, Fin.sum_univ_eight]
  simp [e8Neighbours, Finset.sum_range_succ]

end Reps

/-- **The three bundles are the code tower's `Λ₁`, `Λ₂`, `Λ₃`** (`RH.CodeDescent.lam`): `ℤ² = Λ₁`, `D₄ = Λ₂`,
`E8 = Λ₃ = cA`, each in `ℚⁿ`. -/
theorem tower_lattices :
    RH.GaussianShtuka.gaussL = (lam 1).map (castVec 2) ∧ d4 = (lam 2).map (castVec 4) ∧
      e8 = (lam 3).map (castVec 8) := by
  refine ⟨RH.GaussianShtuka.gaussL_eq_lam, rfl, ?_⟩
  rw [lam_three]
  rfl

/-- **`D₄ = Λ₂` as a lattice**: index `2` in `ℤ⁴` (so `det = [ℤ⁴ : D₄]² = 4` for the dot product), the `24` roots of
norm `2` (`units_tower`), integral and even for `x · y`. -/
theorem d4_lattice :
    (lam 2).index = 2 ∧ {y | y ∈ lam 2 ∧ y ⬝ᵥ y = 2}.ncard = 24 ∧ IsIntegral (dotForm 4) d4 ∧
      IsEven (dotForm 4) d4 := by
  refine ⟨by rw [lam_index]; norm_num, units_tower.2.2.1, d4_integral, d4_even⟩

/-- **The quaternion side, cited**: the Hurwitz order has class number one in the class set of the FLT tree
(`RH.CdBalance.classNumberOne_two`, by Euclidean division). This is the quaternion-side counterpart of the one-class
moduli `d4Moduli`; it is not a proof that the genus of the lattice `D₄` has one class. -/
theorem hurwitz_classNumberOne :
    Subsingleton (QuaternionAlgebra.ClassSet (Submodule.finiteIdeleStabilizer RH.CdBalance.hurwitzOrder)) :=
  RH.CdBalance.classNumberOne_two

/-! ## 10. The capstone: the doubling run `ℤ² → D₄ → E8` -/

open RH.ShtukaFamily RH.GluedGenus RH.GaussianShtuka in
/-- **The doubling run `ℤ² → D₄ → E8`, hypothesis-free end to end.**
- The bundles are the code tower's `Λ₁ = ℤ²`, `Λ₂ = D₄`, `Λ₃ = E8`.
- **`ℤ²`**, at every prime `p ≡ 1 mod 4`: `gaussShtukaInf p` is an absolute shtuka with `∞` as a leg, the one finite
  leg `p`, zero change of degree with `∞` as a leg; its moduli `gaussModuli` satisfies the Frobenius equation, by
  `1 ⊕ χ₄`, whose trace at a Frobenius element at odd `p` is the count `1 + χ₄(p)` (`= 2 = photonCount 2 p` at `p`).
- **`D₄`**, at every odd prime `p`: `d4ShtukaInf p` is an absolute shtuka with `∞` as a leg, leg `p`, zero change of
  degree; its moduli `d4Moduli` satisfies the Frobenius equation, by `ε⁰ ⊕ ε¹ ⊕ ε² ⊕ ε¹`, whose trace at Frobenius is
  `photonCount 4 p = (p + 1)²`, the number of isotropic lines of `D₄/pD₄` (`(p − 1)(p + 1)²` nonzero isotropic vectors
  of `Σ xᵢ²` over `𝔽_p`). There is no Kneser step of `D₄` at `2`.
- **`E8`**, at every prime `p`: `e8ShtukaInf p` is an absolute shtuka with `∞` as a leg, leg `p`, zero change of degree;
  its moduli `ofGenus rank8` satisfies the Frobenius equation (`globalHolonomy_rank8`); `ε⁰ ⊕ ⋯ ⊕ ε⁶ ⊕ ε³` has trace
  `e8Neighbours p = photonCount 8 p` at Frobenius at odd `p`. -/
theorem doubling_run :
    (gaussL = (lam 1).map (castVec 2) ∧ d4 = (lam 2).map (castVec 4) ∧ e8 = (lam 3).map (castVec 8)) ∧
    ((∀ p (hp : p.Prime) (hp1 : p % 4 = 1),
        (gaussShtukaInf p hp hp1).leg = p ∧ (gaussShtukaInf p hp hp1).legs = {p} ∧
        (gaussShtukaInf p hp hp1).moduli = gaussModuli ∧
        degChangeInf (gaussShtukaInf p hp hp1).toLegModification 2 1 = 0 ∧
        gaussCount p = photonCount 2 p) ∧
      gaussModuli.FrobeniusEquation ∧
      gaussRep = RH.Rank16Holonomy.diagRep chi4Gal ![0, 1] ∧
      ∀ (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ 2 → IsFrobeniusAt σ p →
        Matrix.trace (gaussRep σ) = ((gaussCount p : ℕ) : PadicAlgCl 2)) ∧
    ((∀ p (hp : p.Prime) (hp2 : p ≠ 2),
        (d4ShtukaInf p hp hp2).leg = p ∧ (d4ShtukaInf p hp hp2).legs = {p} ∧
        (d4ShtukaInf p hp hp2).moduli = d4Moduli ∧
        degChangeInf (d4ShtukaInf p hp hp2).toLegModification 4 1 = 0 ∧
        photonCount 4 p = (p + 1) ^ 2) ∧
      (∀ K : KneserData (dotForm 4), K.L = d4 → K.p ≠ 2) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
        ((((Finset.univ : Finset (Fin 4 → ZMod p)).filter fun x => x ⬝ᵥ x = 0).card : ℕ) : ℤ) - 1 =
          ((p : ℤ) - 1) * (photonCount 4 p : ℤ)) ∧
      d4Moduli.FrobeniusEquation ∧
      photonExps 4 = ![0, 1, 2, 1] ∧
      ∀ (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ 2 → IsFrobeniusAt σ p →
        Matrix.trace (diagCyc 2 (photonExps 4) σ : Matrix (Fin 4) (Fin 4) (PadicAlgCl 2)) =
          ((photonCount 4 p : ℕ) : PadicAlgCl 2)) ∧
    ((∀ p (hp : p.Prime),
        (e8ShtukaInf p hp).leg = p ∧ (e8ShtukaInf p hp).legs = {p} ∧
        (e8ShtukaInf p hp).moduli = ofGenus rank8 ∧
        degChangeInf (e8ShtukaInf p hp).toLegModification 8 1 = 0 ∧
        e8Neighbours p = photonCount 8 p) ∧
      (ofGenus rank8).FrobeniusEquation ∧
      photonExps 8 = e8Exps ∧ e8Exps = ![0, 1, 2, 3, 4, 5, 6, 3] ∧
      ∀ (p : ℕ) (σ : Field.absoluteGaloisGroup ℚ), p.Prime → p ≠ 2 → IsFrobeniusAt σ p →
        Matrix.trace (diagCyc 2 e8Exps σ : Matrix (Fin 8) (Fin 8) (PadicAlgCl 2)) =
          ((e8Neighbours p : ℕ) : PadicAlgCl 2)) := by
  refine ⟨tower_lattices, ⟨fun p hp hp1 => ?_, gaussModuli_frobeniusEquation, rfl,
      fun p σ hp hp2 hσ => trace_gaussRep_frob hp hp2 hσ⟩,
    ⟨fun p hp hp2 => ?_, no_d4Kneser_two, fun p _ hp2 => (d4_isotropic_count hp2).1, d4Moduli_frobeniusEquation,
      photonExps_four,
      fun p σ hp hp2 hσ => trace_d4Rep_frob hp hp2 hσ⟩,
    ⟨fun p hp => ?_, globalHolonomy_rank8, photonExps_eight, e8Exps_eq,
      fun p σ hp hp2 hσ => trace_e8Rep_frob hp hp2 hσ⟩⟩
  · exact ⟨rfl, (gaussShtukaInf p hp hp1).legs_eq, rfl, (gaussShtukaInf p hp hp1).degChangeInf_eq_zero,
      gaussCount_eq_photonCount_two hp1⟩
  · exact ⟨rfl, rfl, rfl, (d4ShtukaInf_balanced p hp hp2).2, photonCount_four p⟩
  · exact ⟨rfl, (e8ShtukaInf p hp).legs_eq, rfl, (e8ShtukaInf_balanced p hp).2, e8Neighbours_eq p⟩

end RH.HurwitzShtuka
