-- VENDORED from intake/raw/plans_2026-11-12/brandt_tower/CertTowerGap.lean@ffe13625 (whole file, sealed as it is; source sha256 7cd43534e2d2eeec8b667d59dba48587500fee19b9ef121de6bfb0cbcb6b853c): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov12.CertTower
import Vendor.Whole.Nov11.FiniteMassGap
import Theorems.Thm_RH_FillM8_good11
import Theorems.Thm_RH_FillM8_ram11
import Theorems.Thm_RH_FillM8_ram167
import Theorems.Thm_RH_FillM8_tower_levels

/-!
# The dictionary's mass gap on inhabitants of `RH.BrandtTower`

`RH.YMDictionary.finite_massGap` holds on every `B : RH.BrandtTower p`; `RH.CertTower.tower` is an inhabitant at every
certified level `q` (`T 2 = B₂(q)`, `T q` the certified involution, weights `1/mᵢ`). Below, `finite_massGap` is applied
to it: at `ℓ = 2` the five Jaffe–Witten statements become statements about the certified matrix `3·1 − B₂(q)` and the
mass inner product alone (`cert_massGap_two`), at each of the 58 sealed levels (`levelPrimes_cert_massGap_two`,
`levelPrimes_towers`), and concretely at levels 11, 13 and 167.
-/

set_option autoImplicit false
noncomputable section

namespace RH.CertTower

open Matrix RH.FillM8 RH.BrandtTower RH.KreinLanger

/-- The five statements of `finite_massGap` for `B` at `ℓ`: `H_ℓ = (ℓ + 1)·1 − T ℓ` is self-adjoint and nonnegative,
its kernel is the photon line, `(√ℓ − 1)² > 0`, and every eigenvalue is `0` or real in `[(√ℓ − 1)², (√ℓ + 1)²]`.
Proof path: names the Jaffe–Witten conclusion of the Yang–Mills reading so it can be stated of the inhabitants. -/
def JaffeWittenGap {p : ℕ} (B : RH.BrandtTower p) (ℓ : ℕ) : Prop :=
  (∀ u v, B.ip (ham B ℓ *ᵥ u) v = B.ip u (ham B ℓ *ᵥ v)) ∧
  (∀ w, 0 ≤ (B.ip w (ham B ℓ *ᵥ w)).re) ∧
  (∀ w, ham B ℓ *ᵥ w = 0 ↔ ∃ z : ℂ, w = z • photon B.H) ∧
  0 < (Real.sqrt ℓ - 1) ^ 2 ∧
  (∀ w, w ≠ 0 → ∀ E : ℂ, ham B ℓ *ᵥ w = E • w →
    E = 0 ∨ (E.im = 0 ∧ (Real.sqrt ℓ - 1) ^ 2 ≤ E.re ∧ E.re ≤ (Real.sqrt ℓ + 1) ^ 2))

variable {n : ℕ} {c : BrandtCert n} {q : ℕ}

theorem two_coprime (hq : q.Prime) (hq2 : q ≠ 2) : Nat.Coprime 2 q :=
  (Nat.coprime_primes Nat.prime_two hq).mpr (Ne.symm hq2)

/-- **`finite_massGap` on the tower of a certified level**, at every prime `ℓ ∤ q`. Proof path: the gap half of the
Yang–Mills reading on an inhabitant of `RH.BrandtTower q`; at `ℓ = 2` the operator is the certified `B₂(q)`
(`tower_T_two`), at odd `ℓ` it is not certificate data (`tower_T_standin`). -/
theorem tower_massGap (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n) (hr : r.Good c) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓq : Nat.Coprime ℓ q) : JaffeWittenGap (tower hq hq2 hg r hr) ℓ :=
  RH.YMDictionary.finite_massGap (tower hq hq2 hg r hr) hℓ hℓq

/-- The tower's Hamiltonian at `ℓ = 2` is `3·1 − B₂(q)`. Proof path: turns the gap at `2` into a statement about the
certified matrix. -/
theorem tower_ham_two (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n) (hr : r.Good c) :
    ham (tower hq hq2 hg r hr) 2 =
      (3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ) := by
  unfold ham
  rw [tower_T_two]
  have h3 : ((2 : ℕ) : ℂ) + 1 = 3 := by norm_num
  rw [h3]
  rfl

/-- **The certified mass gap at `ℓ = 2`.** For a certified level `q` (`c.Good q`, `r.Good c`), with
`H₂ = 3·1 − B₂(q)` and the mass inner product `⟨u, v⟩ = Σ mᵢ ūᵢ vᵢ`: `H₂` is self-adjoint and nonnegative, its kernel
is the photon line, `(√2 − 1)² > 0`, and every eigenvalue is `0` or real in `[(√2 − 1)², (√2 + 1)²]`. The statement
names only the certificate. Proof path: the Jaffe–Witten gap of the Yang–Mills reading as a theorem about the
certified Brandt matrices. -/
theorem cert_massGap_two (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n) (hr : r.Good c) :
    (∀ u v : Fin n → ℂ,
        eip (fun i => ((c.mass i : ℝ))⁻¹)
          (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ u) v =
        eip (fun i => ((c.mass i : ℝ))⁻¹) u
          (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ v)) ∧
    (∀ w : Fin n → ℂ, 0 ≤ (eip (fun i => ((c.mass i : ℝ))⁻¹) w
        (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w)).re) ∧
    (∀ w : Fin n → ℂ,
        ((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w = 0 ↔
          ∃ z : ℂ, w = z • photon n) ∧
    0 < (Real.sqrt 2 - 1) ^ 2 ∧
    (∀ w : Fin n → ℂ, w ≠ 0 → ∀ E : ℂ,
      ((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w = E • w →
      E = 0 ∨ (E.im = 0 ∧ (Real.sqrt 2 - 1) ^ 2 ≤ E.re ∧ E.re ≤ (Real.sqrt 2 + 1) ^ 2)) := by
  have h := tower_massGap hq hq2 hg r hr Nat.prime_two (two_coprime hq hq2)
  unfold JaffeWittenGap at h
  rw [tower_ham_two] at h
  simp only [Nat.cast_ofNat] at h
  exact h

/-! ### The 58 sealed levels -/

theorem levelBundle_prime {q : ℕ} (h : LevelBundle q) : q.Prime ∧ q ≠ 2 := by
  obtain ⟨-, -, -, -, -, -, CL, hlev, hprimes, -, -, -⟩ := h
  refine ⟨hlev ▸ CL.level_prime, ?_⟩
  have h2 := (CL.primes_prime 2 (by rw [hprimes]; rfl)).2
  rw [hlev] at h2
  exact Ne.symm h2

/-- From a sealed `LevelBundle q`: some certificate of dimension `ssCount q` passing `Good q` has the certified mass
gap at `ℓ = 2`. Proof path: carries the gap to every sealed level. -/
theorem levelBundle_cert_massGap_two {q : ℕ} (h : LevelBundle q) :
    ∃ (n : ℕ) (c : BrandtCert n), c.Good q ∧ n = ssCount q ∧
    (∀ u v : Fin n → ℂ,
        eip (fun i => ((c.mass i : ℝ))⁻¹)
          (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ u) v =
        eip (fun i => ((c.mass i : ℝ))⁻¹) u
          (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ v)) ∧
    (∀ w : Fin n → ℂ, 0 ≤ (eip (fun i => ((c.mass i : ℝ))⁻¹) w
        (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w)).re) ∧
    (∀ w : Fin n → ℂ,
        ((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w = 0 ↔
          ∃ z : ℂ, w = z • photon n) ∧
    0 < (Real.sqrt 2 - 1) ^ 2 ∧
    (∀ w : Fin n → ℂ, w ≠ 0 → ∀ E : ℂ,
      ((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w = E • w →
      E = 0 ∨ (E.im = 0 ∧ (Real.sqrt 2 - 1) ^ 2 ≤ E.re ∧ E.re ≤ (Real.sqrt 2 + 1) ^ 2)) := by
  obtain ⟨hq, hq2⟩ := levelBundle_prime h
  obtain ⟨n, c, r, hg, hr, hn, -⟩ := h
  exact ⟨n, c, hg, hn, cert_massGap_two hq hq2 hg r hr⟩

/-- From a sealed `LevelBundle q`: the tower of some certificate of dimension `ssCount q` (`Good q`, with an `LDLᵀ`
certificate) has `T 2` equal to the certificate's `B₂` and satisfies `JaffeWittenGap` at `ℓ = 2`. Proof path: the
dictionary's mass gap on an inhabitant of `RH.BrandtTower q` at every sealed level. -/
theorem levelBundle_tower {q : ℕ} (h : LevelBundle q) :
    ∃ (n : ℕ) (c : BrandtCert n) (r : RamCert n) (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (hr : r.Good c),
      n = ssCount q ∧ (tower hq hq2 hg r hr).T 2 = (Matrix.of c.B).map (Int.cast : ℤ → ℂ) ∧
      JaffeWittenGap (tower hq hq2 hg r hr) 2 := by
  obtain ⟨hq, hq2⟩ := levelBundle_prime h
  obtain ⟨n, c, r, hg, hr, hn, -⟩ := h
  exact ⟨n, c, r, hq, hq2, hg, hr, hn, tower_T_two hq hq2 hg r hr,
    tower_massGap hq hq2 hg r hr Nat.prime_two (two_coprime hq hq2)⟩

/-- **The certified mass gap at each of the 58 sealed levels `11 ≤ q ≤ 293`.** Proof path: the Yang–Mills reading's
gap at the sealed levels, through `RH.FillM8.tower_levels`. -/
theorem levelPrimes_cert_massGap_two : ∀ q ∈ levelPrimes,
    ∃ (n : ℕ) (c : BrandtCert n), c.Good q ∧ n = ssCount q ∧
    (∀ u v : Fin n → ℂ,
        eip (fun i => ((c.mass i : ℝ))⁻¹)
          (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ u) v =
        eip (fun i => ((c.mass i : ℝ))⁻¹) u
          (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ v)) ∧
    (∀ w : Fin n → ℂ, 0 ≤ (eip (fun i => ((c.mass i : ℝ))⁻¹) w
        (((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w)).re) ∧
    (∀ w : Fin n → ℂ,
        ((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w = 0 ↔
          ∃ z : ℂ, w = z • photon n) ∧
    0 < (Real.sqrt 2 - 1) ^ 2 ∧
    (∀ w : Fin n → ℂ, w ≠ 0 → ∀ E : ℂ,
      ((3 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - (Matrix.of c.B).map (Int.cast : ℤ → ℂ)) *ᵥ w = E • w →
      E = 0 ∨ (E.im = 0 ∧ (Real.sqrt 2 - 1) ^ 2 ≤ E.re ∧ E.re ≤ (Real.sqrt 2 + 1) ^ 2)) :=
  fun q hq => levelBundle_cert_massGap_two (tower_levels q hq)

/-- **At each of the 58 sealed levels** the tower of a sealed certificate of dimension `ssCount q` has `T 2 = B₂` and
satisfies `JaffeWittenGap` at `ℓ = 2`. Proof path: the dictionary's mass gap on inhabitants of `RH.BrandtTower q` at
the sealed levels. -/
theorem levelPrimes_towers : ∀ q ∈ levelPrimes,
    ∃ (n : ℕ) (c : BrandtCert n) (r : RamCert n) (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (hr : r.Good c),
      n = ssCount q ∧ (tower hq hq2 hg r hr).T 2 = (Matrix.of c.B).map (Int.cast : ℤ → ℂ) ∧
      JaffeWittenGap (tower hq hq2 hg r hr) 2 :=
  fun q hq => levelBundle_tower (tower_levels q hq)

/-! ### Level 11 -/

/-- **The level-11 tower** of the sealed `c11` (`B₂(11) = [[0, 3], [2, 1]]`, masses `(2, 3)`). Proof path: a concrete
inhabitant of `RH.BrandtTower 11` with a nonzero cusp space. -/
def tower11 : RH.BrandtTower 11 :=
  tower (c := c11) (by norm_num) (by norm_num) good11 r11 ram11

/-- The sealed `B₂(11)` is `[[0, 3], [2, 1]]`. Proof path: the explicit level-11 check below. -/
theorem c11_B : (Matrix.of c11.B).map (Int.cast : ℤ → ℂ) = !![0, 3; 2, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [c11, mkMat]

/-- `tower11.T 2 = [[0, 3], [2, 1]]`. Proof path: the level-11 inhabitant's Hecke operator at `2` is the sealed
matrix. -/
theorem tower11_T_two : tower11.T 2 = !![0, 3; 2, 1] := by
  rw [← c11_B]
  exact tower_T_two (c := c11) (q := 11) (by norm_num) (by norm_num) good11 r11 ram11

/-- `H₂ (3, −2) = 5 (3, −2)` on `tower11`; `(3, −2)` is mass-orthogonal to the photon (masses `(2, 3)`), and `B₂(11)`
has eigenvalue `−2` on it. Proof path: the gap at level 11 is the value `5`, inside the dictionary's band. -/
theorem tower11_cusp_eigen : ham tower11 2 *ᵥ (![3, -2] : Fin 2 → ℂ) = (5 : ℂ) • (![3, -2] : Fin 2 → ℂ) := by
  have h : ham tower11 2 = (3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![0, 3; 2, 1] := by
    rw [← c11_B]
    exact tower_ham_two (c := c11) (q := 11) (by norm_num) (by norm_num) good11 r11 ram11
  have e : ((3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![0, 3; 2, 1]) *ᵥ (![3, -2] : Fin 2 → ℂ)
      = (5 : ℂ) • (![3, -2] : Fin 2 → ℂ) := by
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  rw [h]
  exact e

/-- **The dictionary's mass gap at level 11**: `JaffeWittenGap tower11 2`, and its spectral clause at the cusp
eigenvalue `5`: `(√2 − 1)² ≤ 5 ≤ (√2 + 1)²`. Proof path: the gap as a theorem about the level-11 Brandt matrix. -/
theorem tower11_massGap :
    JaffeWittenGap tower11 2 ∧ (Real.sqrt 2 - 1) ^ 2 ≤ 5 ∧ (5 : ℝ) ≤ (Real.sqrt 2 + 1) ^ 2 := by
  have h : JaffeWittenGap tower11 2 := RH.YMDictionary.finite_massGap tower11 Nat.prime_two (by norm_num)
  refine ⟨h, ?_⟩
  have hne : (![3, -2] : Fin 2 → ℂ) ≠ 0 := fun h0 => by
    have := congrFun h0 0
    norm_num at this
  rcases h.2.2.2.2 _ hne 5 tower11_cusp_eigen with h5 | ⟨-, hlo, hhi⟩
  · norm_num at h5
  · simp only [Nat.cast_ofNat] at hlo hhi
    exact ⟨by simpa using hlo, by simpa using hhi⟩

/-! ### Level 13 -/

/-- `JaffeWittenGap tower13 2`. With one class the cusp space of `tower13` is zero (`tower13_cusp_zero`), so the
spectral clause has no nonzero eigenvalue to bound. Proof path: the gap on the inhabitant whose every `T k` is
determined (`tower13_T`); it is empty there. -/
theorem tower13_massGap : JaffeWittenGap tower13 2 :=
  RH.YMDictionary.finite_massGap tower13 Nat.prime_two (by norm_num)

/-! ### Level 167 -/

/-- **The level-167 tower** of the sealed `c167` (dimension 15). Proof path: a concrete inhabitant of
`RH.BrandtTower 167`. -/
def tower167 : RH.BrandtTower 167 :=
  tower (c := c167) (by norm_num) (by norm_num) good167 r167 ram167

/-- `JaffeWittenGap tower167 2`. Proof path: the gap on the level-167 Brandt matrix. -/
theorem tower167_massGap : JaffeWittenGap tower167 2 :=
  RH.YMDictionary.finite_massGap tower167 Nat.prime_two (by norm_num)

end RH.CertTower

#print axioms RH.CertTower.tower_massGap
#print axioms RH.CertTower.tower_ham_two
#print axioms RH.CertTower.cert_massGap_two
#print axioms RH.CertTower.levelBundle_prime
#print axioms RH.CertTower.levelBundle_cert_massGap_two
#print axioms RH.CertTower.levelBundle_tower
#print axioms RH.CertTower.levelPrimes_cert_massGap_two
#print axioms RH.CertTower.levelPrimes_towers
#print axioms RH.CertTower.tower11
#print axioms RH.CertTower.c11_B
#print axioms RH.CertTower.tower11_T_two
#print axioms RH.CertTower.tower11_cusp_eigen
#print axioms RH.CertTower.tower11_massGap
#print axioms RH.CertTower.tower13_massGap
#print axioms RH.CertTower.tower167
#print axioms RH.CertTower.tower167_massGap
