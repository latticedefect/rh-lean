import Vendor.Whole.Dec14.CdBalance.CdGlobal
import Vendor.Nov06.MaximalLam1
import Vendor.Whole.Nov07.MaximalLam0
import Vendor.Oct31.FLTAtkinLehner

/-!
# The global `γ` exists: `j` generates the prime above `p`

`RH.CdBalance.cd_frobenius_global_of_cerednikDrinfeld` and `cd_global_balanced` take a global `γ` with
`γR = {h ∈ R | h = 0 ∨ p ∣ nrd h}`. For the record's two explicit maximal orders this `γ` is `j`, and it is proved here with
no hypothesis on the algebra:

* **`Lam1 m`** (the square order `ℤ⟨1, i, (1+j)/2, (i+k)/2⟩` in `(−1, −p)`, `p = 4m + 3` prime, maximal by
  `RH.MaximalLam1.isMaximalOrder_Lam1_vendored`): `j·Lam1 = {h ∈ Lam1 | h = 0 ∨ p ∣ nrd h}` (`jB_smul_Lam1`). In
  coordinates `4 nrd h = (2a + c)² + (2b + d)² + p(c² + d²)`, and `−1` is not a square mod `p`
  (`RH.MaximalLam1.dvd_of_sq_add_sq_vendored`), so `p ∣ nrd h` forces `p ∣ 2a + c`, `p ∣ 2b + d`, and `j⁻¹h` has integer
  coordinates (`jB_mul_witness`).
* **`Lam0 m`** (the hexagonal order `ℤ⟨1, (1+i)/2, (j+k)/2, (i+k)/3⟩` in `(−3, −p)`, `p = 3m + 2` an odd prime, maximal by
  `RH.MaximalLam0.isMaximalOrder_Lam0`): `j·Lam0 = {h ∈ Lam0 | h = 0 ∨ p ∣ nrd h}` (`jA_smul_Lam0`), from
  `36 nrd h = (6a + 3b)² + 3(3b + 2d)² + p(…)` and `−3` not a square mod `p` (`RH.MaximalLam0.dvd_of_sq_add_three_sq`).
* **the class-number-one primes the two families reach** (`gamma_three`, `gamma_five`, `gamma_seven`): `3 = 4·0 + 3`,
  `5 = 3·1 + 2`, `7 = 4·1 + 3`.
* **Čerednik–Drinfeld** (`cd_shift_jB`, `cd_shift_jA`): with the algebra definite and ramified exactly at `p`, the class-set
  shift by the FLT tree's adelic `π` is the shift by the global `j`.

The families give `γ` at every prime `p ≡ 3 (mod 4)` and every odd `p ≡ 2 (mod 3)`, whatever the class number. The
class-number-one primes `2` and `13` are in neither family.
-/

set_option autoImplicit false

noncomputable section

open scoped Pointwise Quaternion TensorProduct
open IsDedekindDomain NumberField QuaternionAlgebra CerednikDrinfeld RH.Thesis.Ricci.CMOrders
  RH.Thesis.Ricci.FLTAtkinLehner

namespace RH.CdBalance

section Lam1

/-- The reduced norm of `a f₀ + b f₁ + c f₂ + d f₃` in `Lam1 m`: `a² + ac + b² + bd + (m+1)(c² + d²)`, an integer. -/
theorem nrd_Lam1_coords (m a b c d : ℤ) :
    nrd (a • f0 m + b • f1 m + c • f2 m + d • f3 m) =
      ((a ^ 2 + a * c + b ^ 2 + b * d + (m + 1) * (c ^ 2 + d ^ 2) : ℤ) : ℚ) := by
  simp [nrd, f0, f1, f2, f3]
  ring

/-- The witness: `j · ((2(m+1)s − a) f₀ + (b − 2(m+1)t) f₁ − s f₂ + t f₃)` is the element with coordinates
`a, b, ps − 2a, pt − 2b` (`p = 4m + 3`). -/
theorem jB_mul_witness (m a b s t : ℤ) :
    jB m * ((2 * (m + 1) * s - a) • f0 m + (b - 2 * (m + 1) * t) • f1 m + (-s) • f2 m + t • f3 m) =
      a • f0 m + b • f1 m + ((4 * m + 3) * s - 2 * a) • f2 m + ((4 * m + 3) * t - 2 * b) • f3 m := by
  ext <;> simp [jB, f0, f1, f2, f3] <;> ring

/-- `(−1, −p)` is definite: `nrd x = 0` only at `x = 0`. -/
theorem eq_zero_of_nrd_eq_zero_BB (m : ℤ) (hm : 0 < 4 * (m : ℚ) + 3) (x : BB m) (h : nrd x = 0) : x = 0 := by
  have e : nrd x = x.re ^ 2 + x.imI ^ 2 + (4 * (m : ℚ) + 3) * x.imJ ^ 2 + (4 * (m : ℚ) + 3) * x.imK ^ 2 := by
    simp [nrd]; ring
  rw [e] at h
  have h0 : x.re ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h1 : x.imI ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  ext <;> simp_all

/-- **`j` generates the prime of `Lam1` above `p`.** For `p = 4m + 3` prime:
`j · Lam1 m = {h ∈ Lam1 m | h = 0 ∨ p ∣ nrd h}`, with no hypothesis on the algebra. -/
theorem jB_smul_Lam1 (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3)
    (hP : 4 * (m : ℚ) + 3 ≠ 0) (h : BB m) :
    h ∈ (jBUnit m hP) • Lam1 m ↔ h ∈ Lam1 m ∧ (h = 0 ∨ 1 ≤ padicValRat p (nrd h)) := by
  have hpq : (p : ℚ) = 4 * m + 3 := by exact_mod_cast hpm
  have hpos : (0 : ℚ) < 4 * m + 3 := by rw [← hpq]; exact_mod_cast hp.out.pos
  constructor
  · intro hh
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hh
    have hxm : (jBUnit m hP) • x = jB m * x := rfl
    rw [hxm]
    refine ⟨(isOrder_Lam1_vendored m).mul_mem (jB_mem_Lam1_vendored m) hx, ?_⟩
    by_cases hx0 : x = 0
    · left; rw [hx0, mul_zero]
    · right
      obtain ⟨a, b, c, d, rfl⟩ := mem_Lam1_vendored.mp hx
      have hN : nrd (jB m * (a • f0 m + b • f1 m + c • f2 m + d • f3 m)) =
          (p : ℚ) * ((a ^ 2 + a * c + b ^ 2 + b * d + (m + 1) * (c ^ 2 + d ^ 2) : ℤ) : ℚ) := by
        rw [nrd_mul, nrd_Lam1_coords, hpq]
        simp [nrd, jB]
      set N : ℤ := a ^ 2 + a * c + b ^ 2 + b * d + (m + 1) * (c ^ 2 + d ^ 2)
      have hN0 : (N : ℚ) ≠ 0 := by
        rw [← nrd_Lam1_coords]
        intro h0
        exact hx0 (eq_zero_of_nrd_eq_zero_BB m hpos _ h0)
      rw [hN, padicValRat.mul (by exact_mod_cast hp.out.ne_zero) hN0, padicValRat.self hp.out.one_lt,
        padicValRat.of_int]
      have : (0 : ℤ) ≤ padicValInt p N := Int.natCast_nonneg _
      linarith
  · rintro ⟨hh, h0 | hv⟩
    · rw [h0]; exact Submodule.zero_mem _
    · obtain ⟨a, b, c, d, rfl⟩ := mem_Lam1_vendored.mp hh
      rw [nrd_Lam1_coords, padicValRat.of_int] at hv
      set N : ℤ := a ^ 2 + a * c + b ^ 2 + b * d + (m + 1) * (c ^ 2 + d ^ 2)
      have hdvd : (p : ℤ) ∣ N := by
        have := (padicValInt_dvd_iff (p := p) 1 N).mpr (Or.inr (by exact_mod_cast hv))
        simpa using this
      have h4 : 4 * N = (2 * a + c) ^ 2 + (2 * b + d) ^ 2 + p * (c ^ 2 + d ^ 2) := by
        simp only [N]; rw [hpm]; ring
      have hsq : (p : ℤ) ∣ (2 * a + c) ^ 2 + (2 * b + d) ^ 2 := by
        have : (p : ℤ) ∣ 4 * N - p * (c ^ 2 + d ^ 2) :=
          dvd_sub (dvd_mul_of_dvd_right hdvd 4) (dvd_mul_right _ _)
        rw [h4] at this; simpa using this
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := RH.MaximalLam1.dvd_of_sq_add_sq_vendored p (by omega) _ _ hsq
      have hc : c = (4 * m + 3) * s - 2 * a := by rw [← hpm]; linarith
      have hd : d = (4 * m + 3) * t - 2 * b := by rw [← hpm]; linarith
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨(2 * (m + 1) * s - a) • f0 m + (b - 2 * (m + 1) * t) • f1 m + (-s) • f2 m + t • f3 m,
          mem_Lam1_vendored.mpr ⟨_, _, _, _, rfl⟩, ?_⟩
      show jB m * _ = _
      rw [jB_mul_witness, hc, hd]

/-- **`γ` exists for `Lam1`**: at every prime `p = 4m + 3` a global unit of reduced norm `p` generates the prime of the
maximal order `Lam1 m` above `p`. -/
theorem exists_gamma_Lam1 (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3) :
    ∃ γ : (BB m)ˣ, nrd (γ : BB m) = p ∧
      ∀ h : BB m, h ∈ γ • Lam1 m ↔ h ∈ Lam1 m ∧ (h = 0 ∨ 1 ≤ padicValRat p (nrd h)) := by
  have hpq : (p : ℚ) = 4 * m + 3 := by exact_mod_cast hpm
  have hP : 4 * (m : ℚ) + 3 ≠ 0 := by rw [← hpq]; exact_mod_cast hp.out.ne_zero
  refine ⟨jBUnit m hP, ?_, jB_smul_Lam1 m p hpm hP⟩
  show nrd (jB m) = p
  rw [hpq]; simp [nrd, jB]

end Lam1

section Lam0

/-- The reduced norm of `a e₀ + b e₁ + c e₂ + d e₃` in `Lam0 m`: `a² + ab + b² + bd + p(c² + cd) + (m+1) d²`. -/
theorem nrd_Lam0_coords (m a b c d : ℤ) :
    nrd (a • e0 m + b • e1 m + c • e2 m + d • e3 m) =
      ((a ^ 2 + a * b + b ^ 2 + b * d + (3 * m + 2) * (c ^ 2 + c * d) + (m + 1) * d ^ 2 : ℤ) : ℚ) := by
  simp [nrd, e0, e1, e2, e3]
  ring

/-- The witness for `Lam0` (`p = 3m + 2`): `j` times an integer combination of `e₀ … e₃` is the element with coordinates
`a, ps − 2a, c, pr + 3a − 3ps`. -/
theorem jA_mul_witness (m a c s r : ℤ) :
    jA m * (((c + ((m + 1) * r + a - (3 * m + 2) * s)) • e0 m +
      (-c - 2 * ((m + 1) * r + a - (3 * m + 2) * s)) • e1 m + (-s) • e2 m + r • e3 m)) =
      a • e0 m + ((3 * m + 2) * s - 2 * a) • e1 m + c • e2 m +
        ((3 * m + 2) * r + 3 * a - 3 * (3 * m + 2) * s) • e3 m := by
  ext <;> simp [jA, e0, e1, e2, e3] <;> ring

/-- `(−3, −p)` is definite: `nrd x = 0` only at `x = 0`. -/
theorem eq_zero_of_nrd_eq_zero_BA (m : ℤ) (hm : 0 < 3 * (m : ℚ) + 2) (x : BA m) (h : nrd x = 0) : x = 0 := by
  have e : nrd x = x.re ^ 2 + 3 * x.imI ^ 2 + (3 * (m : ℚ) + 2) * x.imJ ^ 2 +
      3 * (3 * (m : ℚ) + 2) * x.imK ^ 2 := by
    simp [nrd]; ring
  rw [e] at h
  have h0 : x.re ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h1 : x.imI ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h2 : x.imJ ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  have h3 : x.imK ^ 2 = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
  ext <;> simp_all

/-- **`j` generates the prime of `Lam0` above `p`.** For `p = 3m + 2` an odd prime:
`j · Lam0 m = {h ∈ Lam0 m | h = 0 ∨ p ∣ nrd h}`, with no hypothesis on the algebra. -/
theorem jA_smul_Lam0 (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpm : (p : ℤ) = 3 * m + 2)
    (hP : 3 * (m : ℚ) + 2 ≠ 0) (h : BA m) :
    h ∈ (jAUnit m hP) • Lam0 m ↔ h ∈ Lam0 m ∧ (h = 0 ∨ 1 ≤ padicValRat p (nrd h)) := by
  have hpq : (p : ℚ) = 3 * m + 2 := by exact_mod_cast hpm
  have hpos : (0 : ℚ) < 3 * m + 2 := by rw [← hpq]; exact_mod_cast hp.out.pos
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  constructor
  · intro hh
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hh
    have hxm : (jAUnit m hP) • x = jA m * x := rfl
    rw [hxm]
    refine ⟨(isOrder_Lam0_vendored m).mul_mem (jA_mem_Lam0_vendored m) hx, ?_⟩
    by_cases hx0 : x = 0
    · left; rw [hx0, mul_zero]
    · right
      obtain ⟨a, b, c, d, rfl⟩ := mem_Lam0_vendored.mp hx
      have hN : nrd (jA m * (a • e0 m + b • e1 m + c • e2 m + d • e3 m)) =
          (p : ℚ) * ((a ^ 2 + a * b + b ^ 2 + b * d + (3 * m + 2) * (c ^ 2 + c * d) + (m + 1) * d ^ 2 : ℤ) : ℚ) := by
        rw [nrd_mul, nrd_Lam0_coords, hpq]
        simp [nrd, jA]
      set N : ℤ := a ^ 2 + a * b + b ^ 2 + b * d + (3 * m + 2) * (c ^ 2 + c * d) + (m + 1) * d ^ 2
      have hN0 : (N : ℚ) ≠ 0 := by
        rw [← nrd_Lam0_coords]
        intro h0
        exact hx0 (eq_zero_of_nrd_eq_zero_BA m hpos _ h0)
      rw [hN, padicValRat.mul (by exact_mod_cast hp.out.ne_zero) hN0, padicValRat.self hp.out.one_lt,
        padicValRat.of_int]
      have : (0 : ℤ) ≤ padicValInt p N := Int.natCast_nonneg _
      linarith
  · rintro ⟨hh, h0 | hv⟩
    · rw [h0]; exact Submodule.zero_mem _
    · obtain ⟨a, b, c, d, rfl⟩ := mem_Lam0_vendored.mp hh
      rw [nrd_Lam0_coords, padicValRat.of_int] at hv
      set N : ℤ := a ^ 2 + a * b + b ^ 2 + b * d + (3 * m + 2) * (c ^ 2 + c * d) + (m + 1) * d ^ 2
      have hdvd : (p : ℤ) ∣ N := by
        have := (padicValInt_dvd_iff (p := p) 1 N).mpr (Or.inr (by exact_mod_cast hv))
        simpa using this
      have h36 : 36 * N = (6 * a + 3 * b) ^ 2 + 3 * (3 * b + 2 * d) ^ 2 +
          p * (9 * c ^ 2 + 3 * (3 * c + 2 * d) ^ 2) := by
        simp only [N]; rw [hpm]; ring
      have hsq : (p : ℤ) ∣ (6 * a + 3 * b) ^ 2 + 3 * (3 * b + 2 * d) ^ 2 := by
        have : (p : ℤ) ∣ 36 * N - p * (9 * c ^ 2 + 3 * (3 * c + 2 * d) ^ 2) :=
          dvd_sub (dvd_mul_of_dvd_right hdvd 36) (dvd_mul_right _ _)
        rw [h36] at this; simpa using this
      obtain ⟨hu, hw⟩ := RH.MaximalLam0.dvd_of_sq_add_three_sq p (by omega) hp2 _ _ hsq
      have hp3 : ¬ (p : ℤ) ∣ 3 := by
        intro h3
        have : (p : ℤ) ≤ 3 := Int.le_of_dvd (by norm_num) h3
        omega
      have h2ab : (p : ℤ) ∣ 2 * a + b := by
        rcases hpZ.dvd_or_dvd (show (p : ℤ) ∣ 3 * (2 * a + b) by
            rw [show 3 * (2 * a + b) = 6 * a + 3 * b by ring]; exact hw) with h | h
        · exact absurd h hp3
        · exact h
      have hp2' : ¬ (p : ℤ) ∣ 2 := by
        intro h2
        have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by norm_num) h2
        have : 2 ≤ p := hp.out.two_le
        omega
      have h3abd : (p : ℤ) ∣ 3 * a + 3 * b + d := by
        have hsum : (p : ℤ) ∣ 2 * (3 * a + 3 * b + d) := by
          have := dvd_add (dvd_mul_of_dvd_right h2ab 3) hu
          rw [show 3 * (2 * a + b) + (3 * b + 2 * d) = 2 * (3 * a + 3 * b + d) by ring] at this
          exact this
        rcases hpZ.dvd_or_dvd hsum with h | h
        · exact absurd h hp2'
        · exact h
      obtain ⟨s, hs⟩ := h2ab
      obtain ⟨r, hr⟩ := h3abd
      have hb : b = (3 * m + 2) * s - 2 * a := by rw [← hpm]; linarith
      have hd : d = (3 * m + 2) * r + 3 * a - 3 * (3 * m + 2) * s := by rw [← hpm]; linarith
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨(c + ((m + 1) * r + a - (3 * m + 2) * s)) • e0 m + (-c - 2 * ((m + 1) * r + a - (3 * m + 2) * s)) • e1 m
          + (-s) • e2 m + r • e3 m, mem_Lam0_vendored.mpr ⟨_, _, _, _, rfl⟩, ?_⟩
      show jA m * _ = _
      rw [jA_mul_witness, hb, hd]

/-- **`γ` exists for `Lam0`**: at every odd prime `p = 3m + 2` a global unit of reduced norm `p` generates the prime of
the maximal order `Lam0 m` above `p`. -/
theorem exists_gamma_Lam0 (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpm : (p : ℤ) = 3 * m + 2) :
    ∃ γ : (BA m)ˣ, nrd (γ : BA m) = p ∧
      ∀ h : BA m, h ∈ γ • Lam0 m ↔ h ∈ Lam0 m ∧ (h = 0 ∨ 1 ≤ padicValRat p (nrd h)) := by
  have hpq : (p : ℚ) = 3 * m + 2 := by exact_mod_cast hpm
  have hP : 3 * (m : ℚ) + 2 ≠ 0 := by rw [← hpq]; exact_mod_cast hp.out.ne_zero
  refine ⟨jAUnit m hP, ?_, jA_smul_Lam0 m p hp2 hpm hP⟩
  show nrd (jA m) = p
  rw [hpq]; simp [nrd, jA]

end Lam0

section ClassNumberOne

/-- **`q' = 3`**: in `(−1, −3)` the maximal order `Lam1 0 = ℤ⟨1, i, (1+j)/2, (i+k)/2⟩` has a global `γ` of reduced norm
`3` generating its prime above `3`. -/
theorem gamma_three : IsMaximalOrder (Lam1 0) ∧ ∃ γ : (BB 0)ˣ, nrd (γ : BB 0) = 3 ∧
    ∀ h : BB 0, h ∈ γ • Lam1 0 ↔ h ∈ Lam1 0 ∧ (h = 0 ∨ 1 ≤ padicValRat 3 (nrd h)) := by
  have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  refine ⟨RH.MaximalLam1.isMaximalOrder_Lam1_vendored 0 3 (by norm_num), ?_⟩
  obtain ⟨γ, hγ, h⟩ := exists_gamma_Lam1 0 3 (by norm_num)
  exact ⟨γ, by rw [hγ]; norm_num, h⟩

/-- **`q' = 7`**: in `(−1, −7)` the maximal order `Lam1 1` has a global `γ` of reduced norm `7` generating its prime
above `7`. -/
theorem gamma_seven : IsMaximalOrder (Lam1 1) ∧ ∃ γ : (BB 1)ˣ, nrd (γ : BB 1) = 7 ∧
    ∀ h : BB 1, h ∈ γ • Lam1 1 ↔ h ∈ Lam1 1 ∧ (h = 0 ∨ 1 ≤ padicValRat 7 (nrd h)) := by
  have : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨RH.MaximalLam1.isMaximalOrder_Lam1_vendored 1 7 (by norm_num), ?_⟩
  obtain ⟨γ, hγ, h⟩ := exists_gamma_Lam1 1 7 (by norm_num)
  exact ⟨γ, by rw [hγ]; norm_num, h⟩

/-- **`q' = 5`**: in `(−3, −5)` the maximal order `Lam0 1 = ℤ⟨1, (1+i)/2, (j+k)/2, (i+k)/3⟩` has a global `γ` of reduced
norm `5` generating its prime above `5`. -/
theorem gamma_five : IsMaximalOrder (Lam0 1) ∧ ∃ γ : (BA 1)ˣ, nrd (γ : BA 1) = 5 ∧
    ∀ h : BA 1, h ∈ γ • Lam0 1 ↔ h ∈ Lam0 1 ∧ (h = 0 ∨ 1 ≤ padicValRat 5 (nrd h)) := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨RH.MaximalLam0.isMaximalOrder_Lam0 1 5 (by norm_num) (by norm_num), ?_⟩
  obtain ⟨γ, hγ, h⟩ := exists_gamma_Lam0 1 5 (by norm_num) (by norm_num)
  exact ⟨γ, by rw [hγ]; norm_num, h⟩

end ClassNumberOne

section CD

/-- **Čerednik–Drinfeld's adelic `π` is the global `j` on `Lam1`.** With `(−1, −p)` definite and ramified exactly at
`p = 4m + 3`, the diagonal image of `j` lies in the FLT tree's prime Hecke set at `p`, and for the `π` the FLT tree gives
(prime Hecke set `= πU`) the class-set shift by `π` is the shift by `j`. -/
theorem cd_shift_jB (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hpm : (p : ℤ) = 4 * m + 3)
    (hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (m : ℚ) + 3)) p) :
    ∃ γ : (BB m)ˣ, (γ : BB m) = jB m ∧
      Submodule.finiteIdeleDiagonal (BB m) γ ∈ primeHeckeSet (Lam1 m) p ∧
      ∃ π : (BB m ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam1 m) p = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam1 m), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam1 m)) (Submodule.finiteIdeleDiagonal (BB m) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam1 m)) π := by
  classical
  have hE := RH.MaximalLam1.isEichlerOrder_Lam1_vendored m p hpm
  obtain ⟨π, -, -, -, -, hTset, -, hπP⟩ :=
    QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt
      (Fact.out : p.Prime) hdef hE
  have hpq : (p : ℚ) = 4 * m + 3 := by exact_mod_cast hpm
  have hP : 4 * (m : ℚ) + 3 ≠ 0 := by rw [← hpq]; exact_mod_cast hp.out.ne_zero
  have hmem := (diag_mem_primeHeckeSet_iff_nrd hE.isOrder hTset hπP (jBUnit m hP)).mpr
    (jB_smul_Lam1 m p hpm hP)
  exact ⟨jBUnit m hP, rfl, hmem, π, hTset, shift_eq_of_mem_primeHeckeSet hTset hmem⟩

/-- **Čerednik–Drinfeld's adelic `π` is the global `j` on `Lam0`**, for `(−3, −p)` definite and ramified exactly at the
odd prime `p = 3m + 2`. -/
theorem cd_shift_jA (m : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hpm : (p : ℤ) = 3 * m + 2)
    (hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (m : ℚ) + 2)) p) :
    ∃ γ : (BA m)ˣ, (γ : BA m) = jA m ∧
      Submodule.finiteIdeleDiagonal (BA m) γ ∈ primeHeckeSet (Lam0 m) p ∧
      ∃ π : (BA m ⊗[ℚ] FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ,
        primeHeckeSet (Lam0 m) p = {h | ∃ u ∈ Submodule.finiteIdeleStabilizer (Lam0 m), h = π * u} ∧
        classSetShift (Submodule.finiteIdeleStabilizer (Lam0 m)) (Submodule.finiteIdeleDiagonal (BA m) γ) =
          classSetShift (Submodule.finiteIdeleStabilizer (Lam0 m)) π := by
  classical
  have hMax := RH.MaximalLam0.isMaximalOrder_Lam0 m p hp2 hpm
  have hE : IsEichlerOrder (Lam0 m) 1 := ⟨Lam0 m, Lam0 m, hMax, hMax, (inf_idem _).symm, AddSubgroup.relIndex_self _⟩
  obtain ⟨π, -, -, -, -, hTset, -, hπP⟩ :=
    QuaternionAlgebra.IsEichlerOrder.exists_primeHeckeSet_eq_setOf_mul_of_isDefiniteRamifiedExactlyAt
      (Fact.out : p.Prime) hdef hE
  have hpq : (p : ℚ) = 3 * m + 2 := by exact_mod_cast hpm
  have hP : 3 * (m : ℚ) + 2 ≠ 0 := by rw [← hpq]; exact_mod_cast hp.out.ne_zero
  have hmem := (diag_mem_primeHeckeSet_iff_nrd hE.isOrder hTset hπP (jAUnit m hP)).mpr
    (jA_smul_Lam0 m p hp2 hpm hP)
  exact ⟨jAUnit m hP, rfl, hmem, π, hTset, shift_eq_of_mem_primeHeckeSet hTset hmem⟩

end CD

end RH.CdBalance
