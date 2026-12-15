import Mathlib
import Vendor.Whole.Dec14.AbsoluteShtuka.AbsoluteShtuka
import Vendor.Whole.Dec14.CdBalance.CdShtuka
import Vendor.Dec12.E8Holonomy
import Vendor.Dec13.Rank16Reduction

/-!
# The Gaussian rung: `ℤ² = ℤ[i]` as an absolute shtuka with one leg, no hypothesis

The second family after E8 (`RH.AbsoluteShtuka.e8Shtuka`) on which the candidate absolute shtuka of
`Vendor/Whole/Dec14/AbsoluteShtuka/AbsoluteShtuka.lean` holds with no hypothesis, at rank `2`.

* **The bundle** (`gaussL`): `L = ℤ² ⊂ ℚ²`, read as `ℤ[i]` through the tree's `RH.CodeDescent.gauss` (`gaussL_eq_lam`:
  it is `Λ₁`, `mulPi_gauss`: `gmul a b` is multiplication by `a + bi` in `GaussianInt`), with norm `x² + y²`.
* **The modification at a split prime** (`GaussData`, `GaussData.toLegModification`, `gaussMod`): at a prime
  `p ≡ 1 mod 4`, `p = a² + b²` (Fermat, `Nat.Prime.sq_add_sq`), `π = a + bi`. `M = πL` and `L' = (π/π̄)L`, the rotation of
  `L` by `π/π̄ = π²/p`, a number of norm `1` (`rot_normSq`). Then `L ⊓ L' = M` (`inf_eq`) and
  `[L : M] = [L' : M] = p` (`down_eq`, `up_eq`): one leg `p`, balanced. The conjugate `π̄` gives a second neighbour
  `(π̄/π)L ≠ L'` (`L'_ne_conj`).
* **The moduli** (`gaussModuli`): one class (`ℤ²` with `x² + y²` has class number one), rank `2`, one-leg count
  `1 + χ₄(p)` at `p` (`gaussCount`, stated with Mathlib's `ZMod.χ₄`). The count is the number of isotropic lines of
  `x² + y²` over `𝔽_p` (`count_eq_isotropic`): `2` at the split primes, `0` at the inert ones, `1` at `2`.
* **The Frobenius equation** (`gaussModuli_frobeniusEquation`): every Hecke eigensystem is the Frobenius traces of the
  continuous `2`-adic representation `1 ⊕ χ₄` (`gaussRep`), `χ₄` the `2`-adic cyclotomic character read mod `4`
  (`chi4Gal`), built from the rank-8 case's `cycChar` and `cycChar_frob_vendored`. At a Frobenius element at odd `p`,
  `χ₄` is `1` exactly when the element fixes `i` (`frob_fixes_i`, `chi4Gal_frob_eq_one_iff`).
* **The shtuka** (`gaussShtuka`, `gaussShtukaInf`): an `AbsShtuka (Fin 2 → ℚ)` at every `p ≡ 1 mod 4`, and with `∞` as a
  leg an `AbsShtukaInf (Fin 2)` at scale `1` (the rotation keeps the covolume, `gaussInf_covolume`). It exists exactly at
  the split primes: the count is positive iff `p ≡ 1 mod 4` iff `p` is a sum of two squares iff `p` is not prime in
  `ℤ[i]` (`split_iff`), and no absolute shtuka with this moduli has a leg `≡ 3 mod 4` (`no_shtuka_inert`).

The capstone is `gaussian_shtuka`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GaussianShtuka

open RH.AbsoluteShtuka

/-! ## 1. Multiplication by a Gaussian number on `ℚ²` -/

theorem vec_ext {x y : Fin 2 → ℚ} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Multiplication by `u + v i` on `ℚ² = ℚ(i)`: `(x, y) ↦ (u x − v y, v x + u y)`. -/
def gmul (u v : ℚ) : (Fin 2 → ℚ) →+ (Fin 2 → ℚ) where
  toFun x := ![u * x 0 - v * x 1, v * x 0 + u * x 1]
  map_zero' := vec_ext (by simp) (by simp)
  map_add' x y := vec_ext (by simp; ring) (by simp; ring)

@[simp] theorem gmul_apply_zero (u v : ℚ) (x : Fin 2 → ℚ) : gmul u v x 0 = u * x 0 - v * x 1 := rfl

@[simp] theorem gmul_apply_one (u v : ℚ) (x : Fin 2 → ℚ) : gmul u v x 1 = v * x 0 + u * x 1 := rfl

/-- Multiplication is multiplicative: `(u + vi)(u' + v'i)`. -/
theorem gmul_gmul (u v u' v' : ℚ) (x : Fin 2 → ℚ) :
    gmul u v (gmul u' v' x) = gmul (u * u' - v * v') (u * v' + v * u') x :=
  vec_ext (by simp; ring) (by simp; ring)

/-- `(u − vi)(u + vi) = u² + v²`. -/
theorem gmul_conj (u v : ℚ) (x : Fin 2 → ℚ) : gmul u (-v) (gmul u v x) = (u ^ 2 + v ^ 2) • x :=
  vec_ext (by simp; ring) (by simp; ring)

theorem gmul_injective {u v : ℚ} (h : u ^ 2 + v ^ 2 ≠ 0) : Function.Injective (gmul u v) := by
  intro x y hxy
  have := congrArg (gmul u (-v)) hxy
  rw [gmul_conj, gmul_conj] at this
  exact smul_right_injective _ h this

/-- **Multiplication by `u + vi` multiplies `x² + y²` by `u² + v²`**: the norm is multiplicative. -/
theorem gmul_normSq (u v : ℚ) (x : Fin 2 → ℚ) :
    gmul u v x 0 ^ 2 + gmul u v x 1 ^ 2 = (u ^ 2 + v ^ 2) * (x 0 ^ 2 + x 1 ^ 2) := by
  simp only [gmul_apply_zero, gmul_apply_one]
  ring

/-! ## 2. The Gaussian lattice `ℤ² = ℤ[i]` -/

theorem castVec_apply (z : Fin 2 → ℤ) (i : Fin 2) : castVec 2 z i = (z i : ℚ) := rfl

/-- **The bundle**: `L = ℤ² ⊂ ℚ²`, read as `ℤ[i]` (`(m, n) ↦ m + ni`). -/
def gaussL : AddSubgroup (Fin 2 → ℚ) := (castVec 2).range

theorem mem_gaussL {x : Fin 2 → ℚ} : x ∈ gaussL ↔ ∃ m n : ℤ, x 0 = m ∧ x 1 = n := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z 0, z 1, rfl, rfl⟩
  · rintro ⟨m, n, hm, hn⟩
    exact ⟨![m, n], vec_ext (by rw [castVec_apply, hm]; rfl) (by rw [castVec_apply, hn]; rfl)⟩

/-- **`L` is the tree's `Λ₁`** (`RH.CodeDescent.lam 1`, all of `ℤ²` by `lam_one_top`), in `ℚ²`. -/
theorem gaussL_eq_lam : gaussL = (RH.CodeDescent.lam 1).map (castVec 2) := by
  rw [gaussL, AddMonoidHom.range_eq_map]
  congr 1
  ext y
  simp only [AddSubgroup.mem_top, true_iff]
  exact RH.CodeDescent.lam_one_top y

/-- `gmul a b` with integer `a`, `b` is multiplication by `a + bi` in `ℤ[i]`, through the tree's `RH.CodeDescent.gauss`. -/
theorem mulPi_gauss (a b : ℤ) (z : Fin 2 → ℤ) :
    gmul a b (castVec 2 z) = castVec 2 ![a * z 0 - b * z 1, b * z 0 + a * z 1] ∧
      RH.CodeDescent.gauss ![a * z 0 - b * z 1, b * z 0 + a * z 1] =
        RH.CodeDescent.gauss ![a, b] * RH.CodeDescent.gauss z := by
  refine ⟨vec_ext ?_ ?_, ?_⟩
  · simp [castVec_apply]
  · simp [castVec_apply]
  · ext
    · simp [RH.CodeDescent.gauss]
      ring
    · simp [RH.CodeDescent.gauss]
      ring

/-- `gmul a b` sends `ℤ²` into `ℤ²`. -/
theorem gmul_mem {a b : ℤ} {x : Fin 2 → ℚ} (hx : x ∈ gaussL) : gmul a b x ∈ gaussL := by
  obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 hx
  exact mem_gaussL.2 ⟨a * m - b * n, b * m + a * n, by simp [hm, hn], by simp [hm, hn]⟩

theorem map_gmul_le (a b : ℤ) : gaussL.map (gmul a b) ≤ gaussL := by
  rintro _ ⟨y, hy, rfl⟩
  exact gmul_mem hy

/-! ## 3. The sublattice `πℤ[i]` and its index -/

section Index

variable {p : ℕ} {a b : ℤ}

/-- **`πℤ[i]` by a congruence.** For `a² + b² = p` prime with `p ∤ b`, a point `(m, n)` of `ℤ²` lies in `(a + bi)ℤ[i]`
exactly when `p ∣ bm − an`. -/
theorem mem_map_gmul_iff (hab : a ^ 2 + b ^ 2 = p) (hpr : Prime (p : ℤ)) (hb : ¬ (p : ℤ) ∣ b)
    {x : Fin 2 → ℚ} :
    x ∈ gaussL.map (gmul a b) ↔ ∃ m n : ℤ, x 0 = m ∧ x 1 = n ∧ (p : ℤ) ∣ b * m - a * n := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, v, hu, hv⟩ := mem_gaussL.1 hy
    refine ⟨a * u - b * v, b * u + a * v, by simp [hu, hv], by simp [hu, hv], -v, ?_⟩
    linear_combination (-v) * hab
  · rintro ⟨m, n, hm, hn, w, hw⟩
    have hdvd : (p : ℤ) ∣ b * (a * m + b * n) := ⟨a * w + n, by linear_combination a * hw + n * hab⟩
    obtain ⟨u, hu⟩ := (hpr.dvd_or_dvd hdvd).resolve_left hb
    have hp0 : (p : ℤ) ≠ 0 := hpr.ne_zero
    have e0 : m = a * u + b * w :=
      mul_left_cancel₀ hp0 (by linear_combination a * hu + b * hw - m * hab)
    have e1 : n = b * u - a * w :=
      mul_left_cancel₀ hp0 (by linear_combination b * hu - a * hw - n * hab)
    refine ⟨![(u : ℚ), -w], mem_gaussL.2 ⟨u, -w, rfl, by simp⟩, vec_ext ?_ ?_⟩
    · simp [hm, e0]
    · simp [hn, e1]
      ring

/-- `b x₀ − a x₁` on `ℤ²`, as a map to `ℚ`. -/
def psiQ (a b : ℤ) : (Fin 2 → ℚ) →+ ℚ where
  toFun x := (b : ℚ) * x 0 - a * x 1
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply]; ring

theorem psiQ_int (a b : ℤ) (x : gaussL) : ∃ z : ℤ, ((psiQ a b).comp gaussL.subtype) x = z := by
  obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 x.2
  refine ⟨b * m - a * n, ?_⟩
  show (b : ℚ) * (x : Fin 2 → ℚ) 0 - a * (x : Fin 2 → ℚ) 1 = _
  rw [hm, hn]
  push_cast
  ring

/-- `b x₀ − a x₁` on `ℤ²`, as a map to `ℤ`. -/
def psi (a b : ℤ) : gaussL →+ ℤ := liftInt ((psiQ a b).comp gaussL.subtype) (psiQ_int a b)

theorem psi_spec (a b : ℤ) (x : gaussL) :
    ((psi a b x : ℤ) : ℚ) = (b : ℚ) * (x : Fin 2 → ℚ) 0 - a * (x : Fin 2 → ℚ) 1 :=
  liftInt_spec _ _ x

theorem psi_surjective (hcop : IsCoprime a b) : Function.Surjective (psi a b) := by
  obtain ⟨s, t, hst⟩ := hcop
  have hy : ![(t : ℚ), -s] ∈ gaussL := mem_gaussL.2 ⟨t, -s, rfl, by simp⟩
  have h1 : psi a b ⟨_, hy⟩ = 1 := by
    have h := psi_spec a b ⟨_, hy⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    have : ((psi a b ⟨_, hy⟩ : ℤ) : ℚ) = ((s * a + t * b : ℤ) : ℚ) := by rw [h]; push_cast; ring
    rw [hst] at this
    exact_mod_cast this
  intro n
  refine ⟨n • ⟨_, hy⟩, ?_⟩
  rw [map_zsmul, h1, smul_eq_mul, mul_one]

/-- **`[ℤ[i] : πℤ[i]] = p`** for `π = a + bi`, `a² + b² = p` prime, `p ∤ b`, `a`, `b` coprime. -/
theorem relIndex_map_gmul (hab : a ^ 2 + b ^ 2 = p) (hpr : Prime (p : ℤ)) (hb : ¬ (p : ℤ) ∣ b)
    (hcop : IsCoprime a b) : (gaussL.map (gmul a b)).relIndex gaussL = p := by
  refine index_eq_of_comap (psi a b) (psi_surjective hcop) p ?_
  ext x
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_comap, AddSubgroup.mem_zmultiples_iff,
    mem_map_gmul_iff hab hpr hb]
  obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 x.2
  have hpsi : psi a b x = b * m - a * n := by
    have h := psi_spec a b x
    rw [hm, hn] at h
    exact_mod_cast (show ((psi a b x : ℤ) : ℚ) = ((b * m - a * n : ℤ) : ℚ) by rw [h]; push_cast; ring)
  rw [hpsi]
  constructor
  · rintro ⟨m', n', hm', hn', k, hk⟩
    have e0 : m' = m := by exact_mod_cast hm'.symm.trans hm
    have e1 : n' = n := by exact_mod_cast hn'.symm.trans hn
    subst e0 e1
    exact ⟨k, by rw [hk, smul_eq_mul, mul_comm]⟩
  · rintro ⟨k, hk⟩
    exact ⟨m, n, hm, hn, k, by rw [← hk, smul_eq_mul, mul_comm]⟩

end Index

/-! ## 4. A Gaussian prime over `p` and its modification -/

/-- **A Gaussian prime over a split prime.** A prime `p ≡ 1 mod 4` and `π = a + bi` with `a² + b² = p`. -/
structure GaussData where
  p : ℕ
  a : ℤ
  b : ℤ
  hp : p.Prime
  hp1 : p % 4 = 1
  hab : a ^ 2 + b ^ 2 = p

/-- Fermat: a prime `p ≡ 1 mod 4` is a sum of two squares (`Nat.Prime.sq_add_sq`). -/
theorem exists_sq_add_sq {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) : ∃ a b : ℤ, a ^ 2 + b ^ 2 = p := by
  have := Fact.mk hp
  obtain ⟨a, b, h⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  exact ⟨a, b, by exact_mod_cast h⟩

namespace GaussData

/-- The Gaussian prime over `p` chosen by Fermat's theorem. -/
def ofPrime (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) : GaussData where
  p := p
  a := (exists_sq_add_sq hp hp1).choose
  b := (exists_sq_add_sq hp hp1).choose_spec.choose
  hp := hp
  hp1 := hp1
  hab := (exists_sq_add_sq hp hp1).choose_spec.choose_spec

variable (G : GaussData)

/-- The conjugate `π̄ = a − bi`. -/
def conj : GaussData where
  p := G.p
  a := G.a
  b := -G.b
  hp := G.hp
  hp1 := G.hp1
  hab := by rw [neg_sq]; exact G.hab

theorem prime_int : Prime (G.p : ℤ) := Nat.prime_iff_prime_int.mp G.hp

theorem p_ne_zero : (G.p : ℚ) ≠ 0 := by exact_mod_cast G.hp.ne_zero

theorem hab_q : (G.a : ℚ) ^ 2 + (G.b : ℚ) ^ 2 = G.p := by exact_mod_cast G.hab

theorem five_le : 5 ≤ G.p := by
  have h2 := G.hp.two_le
  have h1 := G.hp1
  rcases (show G.p = 2 ∨ G.p = 3 ∨ G.p = 4 ∨ 5 ≤ G.p by omega) with h | h | h | h
  · omega
  · omega
  · exact absurd (h ▸ G.hp) (by decide)
  · exact h

theorem not_dvd_two : ¬ (G.p : ℤ) ∣ 2 := by
  intro h
  have := Int.le_of_dvd (by norm_num) h
  have h5 : (5 : ℤ) ≤ G.p := by exact_mod_cast G.five_le
  omega

/-- A prime is not a square. -/
theorem sq_ne_p (x : ℤ) : x ^ 2 ≠ G.p := by
  intro h
  have h' : x.natAbs ^ 2 = G.p := by
    have : ((x.natAbs ^ 2 : ℕ) : ℤ) = G.p := by push_cast; rw [sq_abs]; exact h
    exact_mod_cast this
  exact Nat.Prime.not_prime_pow le_rfl (h' ▸ G.hp)

theorem not_dvd_of_sq {x y : ℤ} (h : x ^ 2 + y ^ 2 = G.p) : ¬ (G.p : ℤ) ∣ y := by
  rintro ⟨k, rfl⟩
  have hp2 : (2 : ℤ) ≤ G.p := by exact_mod_cast G.hp.two_le
  rcases eq_or_ne k 0 with rfl | hk0
  · exact G.sq_ne_p x (by simpa using h)
  · have hk : 0 < k ^ 2 := by positivity
    have hk1 : 1 ≤ k ^ 2 := by omega
    nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_left hk1 (sq_nonneg (G.p : ℤ)),
      mul_le_mul_of_nonneg_left hp2 (by positivity : (0 : ℤ) ≤ G.p)]

theorem not_dvd_b : ¬ (G.p : ℤ) ∣ G.b := G.not_dvd_of_sq G.hab

theorem not_dvd_a : ¬ (G.p : ℤ) ∣ G.a := G.not_dvd_of_sq (x := G.b) (by rw [add_comm]; exact G.hab)

theorem isCoprime : IsCoprime G.a G.b := by
  have h1 : IsCoprime (G.p : ℤ) G.b := (Prime.coprime_iff_not_dvd G.prime_int).2 G.not_dvd_b
  have h2 : (G.p : ℤ) = G.a ^ 2 + G.b * G.b := by rw [← G.hab]; ring
  rw [h2] at h1
  exact (IsCoprime.pow_left_iff two_pos).1 (IsCoprime.of_add_mul_left_left h1)

/-- `π` in `ℤ[i]` (the tree's `RH.CodeDescent.gauss`) has norm `p`. -/
theorem norm_pi : (RH.CodeDescent.gauss ![G.a, G.b]).norm = G.p := by
  rw [RH.CodeDescent.gauss_norm]
  simp [dotProduct, Fin.sum_univ_two, ← G.hab, sq]

/-- `Re π² = a² − b²`. -/
def c : ℤ := G.a ^ 2 - G.b ^ 2

/-- `Im π² = 2ab`. -/
def d : ℤ := 2 * G.a * G.b

/-- **The rotation by `π/π̄ = π²/p`.** -/
def rot : (Fin 2 → ℚ) →+ (Fin 2 → ℚ) := gmul ((G.c : ℚ) / G.p) ((G.d : ℚ) / G.p)

/-- **`π/π̄` has norm `1`**: `(a² − b²)² + (2ab)² = p²`. -/
theorem rot_normSq : ((G.c : ℚ) / G.p) ^ 2 + ((G.d : ℚ) / G.p) ^ 2 = 1 := by
  have hp := G.p_ne_zero
  rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hp), ← G.hab_q]
  simp only [c, d]
  push_cast
  ring

/-- **The rotation is an isometry of `x² + y²`.** -/
theorem rot_isometry (x : Fin 2 → ℚ) : G.rot x 0 ^ 2 + G.rot x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [rot, gmul_normSq, G.rot_normSq, one_mul]

theorem rot_injective : Function.Injective G.rot :=
  gmul_injective (by rw [G.rot_normSq]; exact one_ne_zero)

/-- `(π/π̄) · π̄ = π`. -/
theorem rot_gmul_conj (x : Fin 2 → ℚ) : G.rot (gmul G.a (-G.b) x) = gmul G.a G.b x := by
  have hp := G.p_ne_zero
  have hab := G.hab_q
  rw [rot, gmul_gmul]
  refine vec_ext ?_ ?_
  · simp only [gmul_apply_zero, c, d]
    push_cast
    field_simp
    linear_combination (G.a * x 0 - G.b * x 1) * hab
  · simp only [gmul_apply_one, c, d]
    push_cast
    field_simp
    linear_combination (G.b * x 0 + G.a * x 1) * hab

/-- `M = πL`. -/
def M : AddSubgroup (Fin 2 → ℚ) := gaussL.map (gmul G.a G.b)

/-- `π̄L`. -/
def Mbar : AddSubgroup (Fin 2 → ℚ) := gaussL.map (gmul G.a (-G.b))

/-- **`L' = (π/π̄)L`**, `L` rotated by twice the argument of `π`. -/
def L' : AddSubgroup (Fin 2 → ℚ) := gaussL.map G.rot

theorem M_eq_map_rot : G.M = G.Mbar.map G.rot := by
  rw [M, Mbar, AddSubgroup.map_map]
  congr 1
  exact AddMonoidHom.ext fun x => (G.rot_gmul_conj x).symm

theorem M_le_L : G.M ≤ gaussL := map_gmul_le _ _

theorem M_le_L' : G.M ≤ G.L' := by
  rw [M_eq_map_rot, L']
  exact AddSubgroup.map_mono (map_gmul_le _ _)

theorem rot_apply_zero (x : Fin 2 → ℚ) : G.rot x 0 = (G.c : ℚ) / G.p * x 0 - (G.d : ℚ) / G.p * x 1 := rfl

theorem rot_apply_one (x : Fin 2 → ℚ) : G.rot x 1 = (G.d : ℚ) / G.p * x 0 + (G.c : ℚ) / G.p * x 1 := rfl

/-- The rotation of an integer point, times `p`, is the integer point `π²(m, n)`. -/
theorem p_mul_rot {m n : ℤ} {y : Fin 2 → ℚ} (hm : y 0 = m) (hn : y 1 = n) :
    (G.p : ℚ) * G.rot y 0 = ((G.c * m - G.d * n : ℤ) : ℚ) ∧
      (G.p : ℚ) * G.rot y 1 = ((G.d * m + G.c * n : ℤ) : ℚ) := by
  have hp := G.p_ne_zero
  rw [rot_apply_zero, rot_apply_one, hm, hn]
  push_cast
  constructor <;> field_simp

/-- **`L ⊓ L' = M`**: a point of `ℤ²` in `(π/π̄)ℤ[i]` is in `πℤ[i]`. -/
theorem inf_eq : gaussL ⊓ G.L' = G.M := by
  refine le_antisymm ?_ (le_inf G.M_le_L G.M_le_L')
  rintro x ⟨hxL, hxL'⟩
  obtain ⟨X0, X1, h0, h1⟩ := mem_gaussL.1 hxL
  obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.1 hxL'
  obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 hy
  obtain ⟨q0, q1⟩ := G.p_mul_rot hm hn
  rw [h0] at q0
  rw [h1] at q1
  have e0 : (G.p : ℤ) * X0 = G.c * m - G.d * n := by exact_mod_cast q0
  have e1 : (G.p : ℤ) * X1 = G.d * m + G.c * n := by exact_mod_cast q1
  have hab := G.hab
  simp only [c, d] at e0 e1
  have hX : G.b * X0 - G.a * X1 = -(G.b * m + G.a * n) :=
    mul_left_cancel₀ (by exact_mod_cast G.hp.ne_zero : (G.p : ℤ) ≠ 0)
      (by linear_combination G.b * e0 - G.a * e1 - (G.b * m + G.a * n) * hab)
  have e2 : (G.p : ℤ) * (m - X0) = 2 * G.b * (G.b * m + G.a * n) := by
    linear_combination (-1 : ℤ) * e0 - m * hab
  have hdvd : (G.p : ℤ) ∣ 2 * G.b * (G.b * m + G.a * n) := ⟨m - X0, e2.symm⟩
  rcases G.prime_int.dvd_or_dvd hdvd with h | h
  · rcases G.prime_int.dvd_or_dvd h with h | h
    · exact absurd h G.not_dvd_two
    · exact absurd h G.not_dvd_b
  · refine (mem_map_gmul_iff G.hab G.prime_int G.not_dvd_b).2 ⟨X0, X1, h0, h1, ?_⟩
    rw [hX]
    exact (dvd_neg).2 h

/-- **`[L : M] = p`.** -/
theorem down_eq : (gaussL ⊓ G.L').relIndex gaussL = G.p := by
  rw [G.inf_eq]
  exact relIndex_map_gmul G.hab G.prime_int G.not_dvd_b G.isCoprime

/-- **`[L' : M] = p`**: the rotation carries `π̄L ⊆ L` to `M ⊆ L'`. -/
theorem up_eq : (gaussL ⊓ G.L').relIndex G.L' = G.p := by
  rw [G.inf_eq, G.M_eq_map_rot, L', Mbar, AddSubgroup.relIndex_map_map_of_injective _ _ G.rot_injective]
  exact relIndex_map_gmul G.conj.hab G.prime_int G.conj.not_dvd_b G.conj.isCoprime

/-- **The modification at `p`**: `L ⊇ πL ⊆ (π/π̄)L`, with the single leg `p`. -/
def toLegModification : LegModification (Fin 2 → ℚ) where
  L := gaussL
  L' := G.L'
  legs := {G.p}
  legs_prime q hq := by rw [Finset.mem_singleton.1 hq]; exact G.hp
  down_ne_zero := by rw [G.down_eq]; exact G.hp.ne_zero
  up_ne_zero := by rw [G.up_eq]; exact G.hp.ne_zero
  down_legs := by rw [G.down_eq, G.hp.primeFactors]
  up_legs := by rw [G.up_eq, G.hp.primeFactors]

/-- **The Gaussian modification is one leg, balanced**: legs `{p}`, `[L : M] = [L' : M] = p`, balanced prime by prime
and in total, and `L ⊓ L' = πL`. -/
theorem gauss_leg :
    G.toLegModification.legs = {G.p} ∧ G.toLegModification.down = G.p ∧ G.toLegModification.up = G.p ∧
      G.toLegModification.Balanced ∧ G.toLegModification.degChange = 0 ∧ gaussL ⊓ G.L' = G.M := by
  have hb : G.toLegModification.Balanced := by
    rw [LegModification.balanced_iff]
    exact G.down_eq.trans G.up_eq.symm
  exact ⟨rfl, G.down_eq, G.up_eq, hb, (LegModification.balanced_iff_degChange _).1 hb, G.inf_eq⟩

end GaussData

/-- **The Gaussian modification at a prime `p ≡ 1 mod 4`**, with `π` chosen by Fermat's theorem. -/
def gaussMod (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) : LegModification (Fin 2 → ℚ) :=
  (GaussData.ofPrime p hp hp1).toLegModification

/-! ## 5. The second neighbour: the conjugate rotation -/

namespace GaussData

variable (G : GaussData)

theorem conj_c : G.conj.c = G.c := by simp [c, conj]

theorem conj_d : G.conj.d = -G.d := by simp [d, conj]

theorem not_dvd_c : ¬ (G.p : ℤ) ∣ G.c := by
  intro h
  have h2 : (G.p : ℤ) ∣ 2 * G.b ^ 2 := by
    have e : 2 * G.b ^ 2 = G.p - G.c := by simp only [c]; linear_combination G.hab
    rw [e]
    exact dvd_sub (dvd_refl _) h
  rcases G.prime_int.dvd_or_dvd h2 with h3 | h3
  · exact G.not_dvd_two h3
  · exact G.not_dvd_b (G.prime_int.dvd_of_dvd_pow h3)

theorem not_dvd_d : ¬ (G.p : ℤ) ∣ G.d := by
  intro h
  simp only [d] at h
  rcases G.prime_int.dvd_or_dvd h with h | h
  · rcases G.prime_int.dvd_or_dvd h with h | h
    · exact G.not_dvd_two h
    · exact G.not_dvd_a h
  · exact G.not_dvd_b h

/-- **Two neighbours at `p`**: the rotations of `L` by `π/π̄` and by `π̄/π` are different lattices. If `(π/π̄)·1` lay in
`(π̄/π)ℤ²`, then `p² n = 2 Re π² Im π²` for an integer `n`, and `p` divides neither `2`, `Re π²` nor `Im π²`. With
`count_eq_isotropic` these are the two one-leg modifications counted by the moduli at a split prime. -/
theorem L'_ne_conj : G.L' ≠ G.conj.L' := by
  intro h
  have hmem : G.rot ![1, 0] ∈ G.conj.L' :=
    h ▸ AddSubgroup.mem_map_of_mem _ (mem_gaussL.2 ⟨1, 0, by simp, by simp⟩)
  obtain ⟨y, hy, hyx⟩ := AddSubgroup.mem_map.1 hmem
  obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 hy
  obtain ⟨q0, q1⟩ := G.conj.p_mul_rot hm hn
  rw [hyx] at q0 q1
  have hp := G.p_ne_zero
  have r0 : (G.p : ℚ) * G.rot ![1, 0] 0 = G.c := by
    rw [rot_apply_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, sub_zero]
    field_simp
  have r1 : (G.p : ℚ) * G.rot ![1, 0] 1 = G.d := by
    rw [rot_apply_one]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_zero, add_zero]
    field_simp
  rw [G.conj_c, G.conj_d] at q0 q1
  have e0 : G.c = G.c * m - -G.d * n := by exact_mod_cast r0.symm.trans q0
  have e1 : G.d = -G.d * m + G.c * n := by exact_mod_cast r1.symm.trans q1
  have hcd : G.c ^ 2 + G.d ^ 2 = (G.p : ℤ) ^ 2 := by simp only [c, d]; rw [← G.hab]; ring
  have key : (G.p : ℤ) ^ 2 * n = 2 * G.c * G.d := by
    linear_combination (-G.c) * e1 - G.d * e0 - n * hcd
  have hdvd : (G.p : ℤ) ∣ 2 * G.c * G.d := ⟨G.p * n, by linear_combination -key⟩
  rcases G.prime_int.dvd_or_dvd hdvd with h2 | h2
  · rcases G.prime_int.dvd_or_dvd h2 with h3 | h3
    · exact G.not_dvd_two h3
    · exact G.not_dvd_c h3
  · exact G.not_dvd_d h2

end GaussData

/-! ## 6. The moduli: one class, `1 + χ₄(p)` one-leg modifications -/

/-- **The one-leg count at `p`**: `1 + χ₄(p)` (Mathlib's `ZMod.χ₄`) as a natural number: `2` at `p ≡ 1 mod 4`, `1` at `2`,
`0` at `p ≡ 3 mod 4`. -/
def gaussCount (p : ℕ) : ℕ := (1 + ZMod.χ₄ (p : ZMod 4)).toNat

theorem chi4_ge (n : ℕ) : -1 ≤ ZMod.χ₄ (n : ZMod 4) := by
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> norm_num

theorem gaussCount_cast (p : ℕ) : (gaussCount p : ℤ) = 1 + ZMod.χ₄ (p : ZMod 4) :=
  Int.toNat_of_nonneg (by linarith [chi4_ge p])

theorem gaussCount_one_mod_four {p : ℕ} (h : p % 4 = 1) : gaussCount p = 2 := by
  rw [gaussCount, ZMod.χ₄_nat_one_mod_four h]
  rfl

theorem gaussCount_three_mod_four {p : ℕ} (h : p % 4 = 3) : gaussCount p = 0 := by
  rw [gaussCount, ZMod.χ₄_nat_three_mod_four h]
  rfl

theorem gaussCount_two : gaussCount 2 = 1 := by
  rw [gaussCount, ZMod.χ₄_nat_eq_if_mod_four]
  rfl

theorem gaussCount_pos {p : ℕ} (h : p % 4 = 1) : 0 < gaussCount p := by
  rw [gaussCount_one_mod_four h]
  norm_num

/-- **The moduli of `ℤ²` with `x² + y²`**: one class (class number one), rank `2`, and `1 + χ₄(p)` one-leg
modifications of the class at `p`. -/
abbrev gaussModuli : LegModuli where
  X := Fin 1
  rank := 2
  hecke p _ _ := gaussCount p

/-- The Hecke count of `gaussModuli` at `p` is `1 + χ₄(p)`. -/
theorem gaussModuli_hecke (p : ℕ) (i j : gaussModuli.X) :
    (gaussModuli.hecke p i j : ℤ) = 1 + ZMod.χ₄ (p : ZMod 4) :=
  gaussCount_cast p

/-- An eigensystem of the one-leg Hecke operators of `gaussModuli` has eigenvalue `1 + χ₄(p)` at every prime. -/
theorem gaussModuli_eigen {f : Fin 1 → ℚ} {a : ℕ → ℚ} (h : gaussModuli.IsEigen f a) {p : ℕ} (hp : p.Prime) :
    a p = gaussCount p := by
  obtain ⟨hf, ha⟩ := h
  have h0 : f 0 ≠ 0 := by
    intro h0
    apply hf
    funext i
    rw [Subsingleton.elim i 0, h0]
    rfl
  have := congrFun (ha p hp) 0
  simp [LegModuli.heckeOp, gaussModuli, Matrix.mulVec, dotProduct] at this
  exact (this.resolve_right h0).symm

/-! ## 7. `χ₄` as a Galois character, and the Frobenius equation -/

open RH.GluedGenus

/-- `ℤ_p → ℤ/pⁿ` is continuous: its fibres are cosets of `pⁿℤ_p`, an open ball. -/
theorem continuous_toZModPow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Continuous (PadicInt.toZModPow n : ℤ_[p] →+* ZMod (p ^ n)) := by
  rw [continuous_discrete_rng]
  intro z
  rw [Metric.isOpen_iff]
  intro x hx
  refine ⟨(p : ℝ) ^ (-(n : ℤ)), zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _, fun y hy => ?_⟩
  have hmem : y - x ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.norm_le_pow_iff_mem_span_pow]
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
  rw [hmem, hx]

/-- **`χ₄` as a character of `Gal(ℚ̄/ℚ)`**: the `2`-adic cyclotomic character (the tree's `cycChar 2`), read mod `4`,
then `χ₄ : (ℤ/4)ˣ → {±1}`, in `ℚ̄₂`. It is the character of `ℚ(i)/ℚ`. -/
def chi4Gal : Field.absoluteGaloisGroup ℚ →* (PadicAlgCl 2)ˣ :=
  (Units.map (Int.castRingHom (PadicAlgCl 2)).toMonoidHom).comp
    (ZMod.χ₄.toUnitHom.comp
      ((Units.map (PadicInt.toZModPow 2 : ℤ_[2] →+* ZMod (2 ^ 2)).toMonoidHom).comp (cycChar 2)))

theorem chi4Gal_apply (σ : Field.absoluteGaloisGroup ℚ) :
    (chi4Gal σ : PadicAlgCl 2) =
      ((ZMod.χ₄ (PadicInt.toZModPow 2 ((cycChar 2 σ : ℤ_[2]ˣ) : ℤ_[2]) : ZMod 4) : ℤ) : PadicAlgCl 2) :=
  rfl

/-- `χ₄` is continuous for the Krull topology: it is locally constant on `ℤ₂ˣ`. -/
theorem continuous_chi4Gal : Continuous (fun σ => (chi4Gal σ : PadicAlgCl 2)) := by
  have h1 : Continuous (fun u : ZMod 4 => ((ZMod.χ₄ u : ℤ) : PadicAlgCl 2)) := continuous_of_discreteTopology
  exact h1.comp ((continuous_toZModPow 2 2).comp (Units.continuous_val.comp (continuous_cycChar_vendored 2)))

/-- **At a Frobenius element at an odd prime `p`, `χ₄` is `χ₄(p)`**: the cyclotomic character there is `p`
(`cycChar_frob_vendored`). -/
theorem chi4Gal_frob {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) : (chi4Gal σ : PadicAlgCl 2) = ((ZMod.χ₄ (p : ZMod 4) : ℤ) : PadicAlgCl 2) := by
  rw [chi4Gal_apply, cycChar_frob_vendored 2 hp hp2 hσ, map_natCast]

/-- **Frobenius at an odd prime fixes `i` exactly at the split primes.** For `t ∈ ℚ̄` with `t² = −1` and `σ` a Frobenius
element at an odd prime `p`, `σ t = tᵖ`; so `σ t = t` iff `p ≡ 1 mod 4`, and `σ t = −t` iff `p ≡ 3 mod 4`. -/
theorem frob_fixes_i {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) {t : AlgebraicClosure ℚ} (ht : t ^ 2 = -1) :
    ((show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) t = t ↔ p % 4 = 1) ∧
      ((show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) t = -t ↔ p % 4 = 3) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h4 : ¬ p ∣ 4 := fun h =>
    hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)))
  have ht4 : t ^ 4 = 1 := by
    rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]
    norm_num
  have ht3 : t ^ 3 = -t := by
    rw [show t ^ 3 = t ^ 2 * t by ring, ht]
    ring
  have ht0 : t ≠ 0 := by
    rintro rfl
    norm_num at ht
  have hne : t ≠ -t := by
    intro h
    have h2 : (2 : AlgebraicClosure ℚ) * t = 0 := by linear_combination h
    rcases mul_eq_zero.1 h2 with h2 | h2
    · exact two_ne_zero h2
    · exact ht0 h2
  rw [frob_rootOfUnity_vendored hp hσ h4 ht4]
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h | h
  · have hpow : t ^ p = t := by
      rw [← Nat.div_add_mod p 4, h, pow_add, pow_mul, ht4, one_pow, one_mul, pow_one]
    rw [hpow]
    exact ⟨⟨fun _ => h, fun _ => rfl⟩, ⟨fun h' => absurd h' hne, fun h' => by omega⟩⟩
  · have hpow : t ^ p = -t := by
      rw [← Nat.div_add_mod p 4, h, pow_add, pow_mul, ht4, one_pow, one_mul, ht3]
    rw [hpow]
    exact ⟨⟨fun h' => absurd h'.symm hne, fun h' => by omega⟩, ⟨fun _ => h, fun _ => rfl⟩⟩

/-- **`χ₄` at Frobenius is whether Frobenius fixes `i`.** -/
theorem chi4Gal_frob_eq_one_iff {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hσ : IsFrobeniusAt σ p) {t : AlgebraicClosure ℚ} (ht : t ^ 2 = -1) :
    (chi4Gal σ : PadicAlgCl 2) = 1 ↔ (show AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ from σ) t = t := by
  rw [chi4Gal_frob hp hp2 hσ, (frob_fixes_i hp hp2 hσ ht).1]
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hp4 with h | h
  · rw [ZMod.χ₄_nat_one_mod_four h]
    simp [h]
  · rw [ZMod.χ₄_nat_three_mod_four h]
    have hne : ((-1 : ℤ) : PadicAlgCl 2) ≠ 1 := by
      push_cast
      intro h1
      have h2 : (2 : PadicAlgCl 2) = 0 := by linear_combination -h1
      exact two_ne_zero h2
    simp only [hne, false_iff]
    omega

/-- **The representation `1 ⊕ χ₄`**: `σ ↦ diag(1, χ₄(σ))`. -/
def gaussRep : Field.absoluteGaloisGroup ℚ →* Matrix (Fin 2) (Fin 2) (PadicAlgCl 2) :=
  RH.Rank16Holonomy.diagRep chi4Gal ![0, 1]

theorem trace_gaussRep (σ : Field.absoluteGaloisGroup ℚ) :
    Matrix.trace (gaussRep σ) = 1 + (chi4Gal σ : PadicAlgCl 2) := by
  rw [gaussRep, RH.Rank16Holonomy.diagRep_apply_vendored, Matrix.trace_diagonal, Fin.sum_univ_two]
  simp

/-- **`1 + χ₄(p)` is the system of Frobenius traces of `1 ⊕ χ₄`**: continuous, at `ℓ = 2`, away from `{2}`. -/
theorem hasGaloisRep_gauss : HasGaloisRep 2 (fun p => (gaussCount p : ℚ)) := by
  refine RH.Rank16Holonomy.hasGaloisRep_of_matrixRep_vendored (ι := Fin 2) 2 (by simp) _ 2 gaussRep {2} ?_ ?_
  · simp only [gaussRep, RH.Rank16Holonomy.diagRep_apply_vendored]
    exact Continuous.matrix_diagonal (continuous_pi fun i => continuous_chi4Gal.pow _)
  · intro p hp hS σ hσ
    have hp2 : p ≠ 2 := by simpa using hS
    rw [trace_gaussRep, chi4Gal_frob hp hp2 hσ, map_natCast (algebraMap ℚ (PadicAlgCl 2)),
      show ((gaussCount p : ℕ) : PadicAlgCl 2) = ((gaussCount p : ℤ) : PadicAlgCl 2) from (Int.cast_natCast _).symm,
      gaussCount_cast]
    push_cast
    ring

/-- **The Frobenius equation of the Gaussian moduli, with no hypothesis**: every eigensystem of its one-leg Hecke
operators is the system of Frobenius traces of the continuous `2`-adic representation `1 ⊕ χ₄` of `Gal(ℚ̄/ℚ)`. -/
theorem gaussModuli_frobeniusEquation : gaussModuli.FrobeniusEquation := fun _ _ h =>
  HasGaloisRep.congr_vendored (fun _ hp => (gaussModuli_eigen h hp).symm) hasGaloisRep_gauss

/-! ## 8. The absolute shtuka -/

namespace GaussData

variable (G : GaussData)

/-- **The Gaussian absolute shtuka at `G.p`**: the modification `L ⊇ πL ⊆ (π/π̄)L`, the one-class moduli, and its
Frobenius equation. -/
def shtuka : AbsShtuka (Fin 2 → ℚ) where
  toLegModification := G.toLegModification
  leg := G.p
  legs_eq := rfl
  balanced := G.down_eq.trans G.up_eq.symm
  moduli := gaussModuli
  cls _ := (0 : Fin 1)
  counted := gaussCount_pos G.hp1
  frobenius := gaussModuli_frobeniusEquation

end GaussData

/-- **`ℤ²` at a prime `p ≡ 1 mod 4` is an absolute shtuka, with no hypothesis**: the rotation of `ℤ[i]` by `π/π̄`
(`π` from Fermat's theorem) as the one-leg modification, the one-class moduli with `1 + χ₄(p)` neighbours, and the
Frobenius equation by `1 ⊕ χ₄`. -/
def gaussShtuka (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) : AbsShtuka (Fin 2 → ℚ) :=
  (GaussData.ofPrime p hp hp1).shtuka

/-! ## 9. With `∞` as a leg -/

open RH.CdBalance

theorem gauss_disc : DiscreteTopology (realLat 2 gaussL) := by
  refine discreteTopology_of_int 2 1 one_pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  obtain ⟨z, rfl⟩ := hy
  exact ⟨z, fun i => by simp [castR_apply, castVec_apply]⟩

theorem gauss_span :
    Submodule.span ℝ ((realLat 2 gaussL : Submodule ℤ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ)) = ⊤ := by
  refine span_top_of_smul_single 2 _ 1 one_ne_zero fun i => mem_realLat.mpr
    ⟨castVec 2 (Pi.single i 1), ⟨_, rfl⟩, ?_⟩
  funext j
  rw [castR_apply, castVec_apply]
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij]

theorem gauss_zlat : @IsZLattice ℝ _ _ _ _ (realLat 2 gaussL) gauss_disc :=
  @IsZLattice.mk ℝ _ _ _ _ _ gauss_disc gauss_span

namespace GaussData

variable (G : GaussData)

theorem disc' : DiscreteTopology (realLat 2 G.L') := by
  refine discreteTopology_of_int 2 G.p G.hp.pos _ fun x hx => ?_
  obtain ⟨y, hy, rfl⟩ := mem_realLat.mp hx
  obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hy
  obtain ⟨m, n, hm, hn⟩ := mem_gaussL.1 hw
  obtain ⟨q0, q1⟩ := G.p_mul_rot hm hn
  have r0 : (G.p : ℝ) * ((G.rot w 0 : ℚ) : ℝ) = ((G.c * m - G.d * n : ℤ) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) q0
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this
  have r1 : (G.p : ℝ) * ((G.rot w 1 : ℚ) : ℝ) = ((G.d * m + G.c * n : ℤ) : ℝ) := by
    have := congrArg (Rat.cast : ℚ → ℝ) q1
    rw [Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this
  refine ⟨![G.c * m - G.d * n, G.d * m + G.c * n], fun i => ?_⟩
  fin_cases i
  · simpa [castR_apply] using r0
  · simpa [castR_apply] using r1

theorem relIndex_real :
    ((realLat 2 gaussL).toAddSubgroup ⊓ (realLat 2 G.L').toAddSubgroup).relIndex
      (realLat 2 gaussL).toAddSubgroup = G.p := by
  rw [realLat, realLat, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.toIntSubmodule_toAddSubgroup,
    relIndex_map_inf_left _ _ _ (castR_injective 2)]
  exact G.down_eq

theorem zlat' : @IsZLattice ℝ _ _ _ _ (realLat 2 G.L') G.disc' := by
  refine @IsZLattice.mk ℝ _ _ _ _ _ G.disc' ?_
  have h := span_inf_eq_top (realLat 2 gaussL) (realLat 2 G.L') gauss_span
    (by rw [G.relIndex_real]; exact G.hp.ne_zero)
  rw [eq_top_iff, ← h]
  exact Submodule.span_mono fun _ hx => (Submodule.mem_inf.mp hx).2

/-- **The Gaussian modification with `∞` as a leg**: `ℤ²` and its rotation `(π/π̄)ℤ²` in `ℝ²`, the leg `p`, scale `1`. -/
def infMod : InfModification (Fin 2) where
  toLegModification := mapLeg G.toLegModification (castR 2) (castR_injective 2)
  Lz := realLat 2 gaussL
  L'z := realLat 2 G.L'
  discL := gauss_disc
  zlatL := gauss_zlat
  discL' := G.disc'
  zlatL' := G.zlat'
  L_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  L'_eq := (AddSubgroup.toIntSubmodule_toAddSubgroup _).symm
  scale := 1
  scale_pos := one_pos

theorem infMod_down_up : G.infMod.down = G.p ∧ G.infMod.up = G.p :=
  ⟨(mapLeg_down G.toLegModification (castR 2) (castR_injective 2)).trans G.down_eq,
    (mapLeg_up G.toLegModification (castR 2) (castR_injective 2)).trans G.up_eq⟩

/-- **Balanced with `∞` as a leg at scale `1`.** -/
theorem infMod_balancedInf : G.infMod.BalancedInf := by
  rw [InfModification.balancedInf_iff, degChangeInf, LegModification.degChange]
  obtain ⟨hd, hu⟩ := G.infMod_down_up
  have hs : G.infMod.scale = 1 := rfl
  rw [hd, hu, hs, Real.log_one]
  ring

/-- **The rotation keeps the covolume**: `covol (π/π̄)ℤ² = covol ℤ²` in `ℝ²`. -/
theorem gaussInf_covolume : ZLattice.covolume G.infMod.L'z = ZLattice.covolume G.infMod.Lz := by
  have h := G.infMod_balancedInf
  rw [InfModification.BalancedInf, covolume_scaleLattice] at h
  have hs : G.infMod.scale = 1 := rfl
  simp only [hs, Real.sqrt_one, abs_one, one_pow, one_mul] at h
  exact h.symm

/-- **The Gaussian absolute shtuka with `∞` as a leg.** -/
def shtukaInf : AbsShtukaInf (Fin 2) where
  toInfModification := G.infMod
  leg := G.p
  legs_eq := rfl
  balancedInf := G.infMod_balancedInf
  moduli := gaussModuli
  cls _ := (0 : Fin 1)
  counted := gaussCount_pos G.hp1
  frobenius := gaussModuli_frobeniusEquation

end GaussData

/-- **`ℤ²` at a prime `p ≡ 1 mod 4` is an absolute shtuka with `∞` as a leg, with no hypothesis**, at scale `1`. -/
def gaussShtukaInf (p : ℕ) (hp : p.Prime) (hp1 : p % 4 = 1) : AbsShtukaInf (Fin 2) :=
  (GaussData.ofPrime p hp hp1).shtukaInf

/-! ## 10. The count: isotropic lines, Fermat, splitting -/

theorem card_sq_add_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p) :
    ((Finset.univ.filter fun x : ZMod p => x ^ 2 + y ^ 2 = 0).card : ℤ) = quadraticChar (ZMod p) (-y ^ 2) + 1 := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  rw [← quadraticChar_card_sqrts hF (-y ^ 2), Set.toFinset_ofPred,
    Finset.filter_congr (fun x _ => (eq_neg_iff_add_eq_zero (a := x ^ 2) (b := y ^ 2)).symm)]

theorem quadraticChar_neg_sq {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (y : ZMod p) :
    quadraticChar (ZMod p) (-y ^ 2) = if y = 0 then 0 else ZMod.χ₄ (p : ZMod 4) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  split_ifs with hy
  · simp [hy]
  · rw [neg_eq_neg_one_mul, map_mul, quadraticChar_neg_one hF, quadraticChar_sq_one' hy, mul_one, ZMod.card]

/-- At `p = 2`: `x² + y² = (x + y)²` vanishes on the two vectors of the line `x = y`. -/
theorem card_isotropic_two : (Finset.univ.filter fun v : Fin 2 → ZMod 2 => v 0 ^ 2 + v 1 ^ 2 = 0).card = 2 := by
  decide

/-- **The one-leg count is the number of isotropic lines of `x² + y²` over `𝔽_p`**: the nonzero isotropic vectors
number `(p − 1)(1 + χ₄(p))`. At odd `p` it is `quadraticChar_card_sqrts` and `quadraticChar_neg_one`; at `p = 2`,
`(x + y)² = 0` has the one line `x = y`. -/
theorem count_eq_isotropic (p : ℕ) [Fact p.Prime] :
    ((Finset.univ.filter fun v : Fin 2 → ZMod p => v 0 ^ 2 + v 1 ^ 2 = 0).card : ℤ) - 1 =
      ((p : ℤ) - 1) * (1 + ZMod.χ₄ (p : ZMod 4)) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hc : (Finset.univ.filter fun v : Fin 2 → ZMod 2 => v 0 ^ 2 + v 1 ^ 2 = 0).card = 2 := by
      convert card_isotropic_two
    rw [hc, ZMod.χ₄_nat_eq_if_mod_four]
    norm_num
  · have hsplit : (Finset.univ.filter fun v : Fin 2 → ZMod p => v 0 ^ 2 + v 1 ^ 2 = 0).card =
        ∑ y : ZMod p, (Finset.univ.filter fun x : ZMod p => x ^ 2 + y ^ 2 = 0).card := by
      rw [Finset.card_filter]
      simp_rw [Finset.card_filter]
      refine (Fintype.sum_equiv (piFinTwoEquiv fun _ => ZMod p) _
        (fun xy : ZMod p × ZMod p => if xy.1 ^ 2 + xy.2 ^ 2 = 0 then 1 else 0) (fun _ => rfl)).trans ?_
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hsplit]
    push_cast
    simp_rw [card_sq_add_sq hp2, quadraticChar_neg_sq hp2]
    have e : ∀ y : ZMod p, ((if y = 0 then 0 else ZMod.χ₄ (p : ZMod 4)) + 1 : ℤ) =
        (ZMod.χ₄ (p : ZMod 4) + 1) - if y = 0 then ZMod.χ₄ (p : ZMod 4) else 0 := by
      intro y
      split_ifs <;> ring
    simp_rw [e]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq']
    simp [ZMod.card]
    ring

/-- **The count, Fermat and splitting in `ℤ[i]`.** For an odd prime `p`: the one-leg count `1 + χ₄(p)` is positive iff
`p ≡ 1 mod 4`, iff `p` is a sum of two squares (Fermat), iff `p` is not prime in `ℤ[i]` (it splits); and the count is
`0` iff `p ≡ 3 mod 4`. -/
theorem split_iff {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (0 < gaussCount p ↔ p % 4 = 1) ∧ (p % 4 = 1 ↔ ∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ∧
      (p % 4 = 1 ↔ ¬ Prime (p : GaussianInt)) ∧ (gaussCount p = 0 ↔ p % 4 = 3) := by
  have := Fact.mk hp
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hsq : (∃ a b : ℕ, a ^ 2 + b ^ 2 = p) → p % 4 ≠ 3 := by
    rintro ⟨a, b, h⟩ h3
    have hz : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 ≠ (p : ZMod 4) := by
      rw [← ZMod.natCast_mod p 4, h3]
      decide
    exact hz a b (by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 4) h)
  refine ⟨?_, ⟨fun h => Nat.Prime.sq_add_sq (by omega), fun h => by have := hsq h; omega⟩, ?_, ?_⟩
  · rcases h4 with h | h
    · simp [gaussCount_one_mod_four h, h]
    · simp [gaussCount_three_mod_four h, h]
  · rw [GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime]
    omega
  · rcases h4 with h | h
    · simp [gaussCount_one_mod_four h, h]
    · simp [gaussCount_three_mod_four h, h]

/-- **No Gaussian shtuka at an inert prime**: an absolute shtuka whose moduli is `gaussModuli` has its leg `≢ 3 mod 4`,
since the one-leg count there is `1 + χ₄(p) = 0`. -/
theorem no_shtuka_inert {V : Type*} [AddCommGroup V] (S : AbsShtuka V) (h : S.moduli = gaussModuli) :
    S.leg % 4 ≠ 3 := by
  have key : ∀ M : LegModuli, M = gaussModuli → ∀ (n : ℕ) (i j : M.X), M.hecke n i j = gaussCount n := by
    rintro M rfl n i j
    rfl
  intro h3
  have hc := S.counted
  rw [key S.moduli h, gaussCount_three_mod_four h3] at hc
  exact lt_irrefl 0 hc

/-! ## 11. The capstone -/

/-- **The Gaussian rung of the absolute shtuka.**
- At every prime `p ≡ 1 mod 4`, the rotation of `ℤ[i]` by `π/π̄` is a modification with the one leg `p`,
  `[L : M] = [L' : M] = p`, balanced prime by prime and in total, with `L ⊓ L' = πℤ[i]`; the conjugate rotation is a second
  neighbour.
- The moduli has rank `2`, Hecke count `1 + χ₄(p)`, and its Frobenius equation (by `1 ⊕ χ₄`).
- At every prime `p ≡ 1 mod 4`, `ℤ²` is an absolute shtuka (`gaussShtuka`) with that moduli, leg `p`, balanced; and an
  absolute shtuka with `∞` as a leg (`gaussShtukaInf`) at scale `1`, of zero change of degree. No hypothesis.
- The count `1 + χ₄(p)` is the number of isotropic lines of `x² + y²` over `𝔽_p`; at an odd prime it is positive iff
  `p ≡ 1 mod 4` iff `p = a² + b²` iff `p` splits in `ℤ[i]`, and zero iff `p ≡ 3 mod 4`, where no shtuka with this moduli
  has its leg. -/
theorem gaussian_shtuka :
    (∀ p (hp : p.Prime) (hp1 : p % 4 = 1),
      (gaussMod p hp hp1).legs = {p} ∧ (gaussMod p hp hp1).down = p ∧ (gaussMod p hp hp1).up = p ∧
      (gaussMod p hp hp1).Balanced ∧ (gaussMod p hp hp1).degChange = 0 ∧
      (gaussMod p hp hp1).L ⊓ (gaussMod p hp hp1).L' = (GaussData.ofPrime p hp hp1).M ∧
      (GaussData.ofPrime p hp hp1).L' ≠ (GaussData.ofPrime p hp hp1).conj.L') ∧
    (gaussModuli.rank = 2 ∧ (∀ p i j, (gaussModuli.hecke p i j : ℤ) = 1 + ZMod.χ₄ (p : ZMod 4)) ∧
      gaussModuli.FrobeniusEquation) ∧
    (∀ p (hp : p.Prime) (hp1 : p % 4 = 1),
      (gaussShtuka p hp hp1).moduli = gaussModuli ∧ (gaussShtuka p hp hp1).leg = p ∧
      (gaussShtuka p hp hp1).toLegModification.Balanced ∧ (gaussShtuka p hp hp1).toLegModification.degChange = 0 ∧
      (gaussShtukaInf p hp hp1).leg = p ∧
      degChangeInf (gaussShtukaInf p hp hp1).toLegModification 2 1 = 0) ∧
    (∀ (p : ℕ) [Fact p.Prime],
      ((Finset.univ.filter fun v : Fin 2 → ZMod p => v 0 ^ 2 + v 1 ^ 2 = 0).card : ℤ) - 1 =
        ((p : ℤ) - 1) * (1 + ZMod.χ₄ (p : ZMod 4))) ∧
    (∀ p, p.Prime → p ≠ 2 →
      (0 < gaussCount p ↔ p % 4 = 1) ∧ (p % 4 = 1 ↔ ∃ a b : ℕ, a ^ 2 + b ^ 2 = p) ∧
      (p % 4 = 1 ↔ ¬ Prime (p : GaussianInt)) ∧ (gaussCount p = 0 ↔ p % 4 = 3)) ∧
    (∀ {V : Type} [AddCommGroup V] (S : AbsShtuka V), S.moduli = gaussModuli → S.leg % 4 ≠ 3) := by
  refine ⟨fun p hp hp1 => ?_, ⟨rfl, gaussModuli_hecke, gaussModuli_frobeniusEquation⟩, fun p hp hp1 => ?_,
    fun p _ => count_eq_isotropic p, fun p hp hp2 => split_iff hp hp2, fun S h => no_shtuka_inert S h⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (GaussData.ofPrime p hp hp1).gauss_leg
    exact ⟨h1, h2, h3, h4, h5, h6, (GaussData.ofPrime p hp hp1).L'_ne_conj⟩
  · exact ⟨rfl, rfl, (gaussShtuka p hp hp1).balanced_legs.1, (gaussShtuka p hp hp1).balanced_legs.2, rfl,
      (gaussShtukaInf p hp hp1).degChangeInf_eq_zero⟩

end RH.GaussianShtuka
