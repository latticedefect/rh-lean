-- VENDORED from intake/raw/plans_2026-11-12/brandt_tower/CertTower.lean@ffe13625 (whole file, sealed as it is; source sha256 73247d24bd2d8215126006ce8feb5492179da1958353a24d348a7325dd1e17a3): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_FillM8_qform_ldl_nonneg
import Theorems.Thm_RH_FillM8_map_ldl
import Theorems.Thm_RH_FillM8_map_qN
import Theorems.Thm_RH_FillM8_good13
import Theorems.Thm_RH_FillM8_ram13
import Definitions.Def_RH_BrandtTower_Tower
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

set_option autoImplicit false
noncomputable section

namespace RH.CertTower

open Matrix RH.FillM8

variable {n : ℕ} (c : BrandtCert n)

/-! ### The real matrices of a certified level -/

/-- The certificate's masses, as reals. -/
def mR (i : Fin n) : ℝ := (c.mass i : ℝ)

/-- The total mass `Σ mᵢ`. -/
def sR : ℝ := ∑ i, mR c i

/-- The certified Brandt matrix `B₂(q)`, as a real matrix. -/
def Bm : Matrix (Fin n) (Fin n) ℝ := (Matrix.of c.B).map (Int.cast : ℤ → ℝ)

/-- The permutation matrix of the certified involution `c.fr`. -/
def Fm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => if j = c.fr i then 1 else 0

/-- The mass-orthogonal projection onto the photon line: `P v = (Σ mⱼ vⱼ / Σ m) 𝟙`. -/
def Pm : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ j => mR c j / sR c

/-- The complementary projection onto the photon-orthogonal (cusp) space. -/
def Qm : Matrix (Fin n) (Fin n) ℝ := 1 - Pm c

/-- The Hecke polynomials in `B₂`: `U 0 = 1`, `U 1 = B₂`, `U (k + 2) = B₂ U (k + 1) − 2 U k`. -/
def U : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => 1
  | 1 => Bm c
  | k + 2 => Bm c * U (k + 1) - (2 : ℝ) • U k

/-- `σ₁(r)` as a real: the photon eigenvalue. -/
def sig (r : ℕ) : ℝ := (ArithmeticFunction.sigma 1 r : ℝ)

/-- `σ₀(r) √r`, the eigenvalue the tower gives the cusp space on the part of `k` prime to `2q`; at a prime `ℓ` it is
`2√ℓ`. It is not certificate data. -/
def g (r : ℕ) : ℝ := (ArithmeticFunction.sigma 0 r : ℝ) * Real.sqrt r

/-- `σ₁(r)` on the photon line plus `g r` on the photon-orthogonal space. -/
def S (r : ℕ) : Matrix (Fin n) (Fin n) ℝ := sig r • Pm c + g r • Qm c

/-- The tower's real Hecke operator at `k`: `F^{v_q(k)} · U_{v_2(k)}(B₂) · S(r)`, `r` the part of `k` prime to `2q`.
Proof path: the Hecke family `T` of the tower. -/
def Tr (q k : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Fm c ^ k.factorization q * U c (k.factorization 2) * S c (ordCompl[2] (ordCompl[q] k))

/-- Mass self-adjointness `mᵢ Aᵢⱼ = mⱼ Aⱼᵢ`. -/
def SA (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, mR c i * A i j = mR c j * A j i

variable {c} {q : ℕ}

/-! ### Elementary facts of a good certificate -/

theorem mR_pos (hg : c.Good q) (i : Fin n) : 0 < mR c i := by
  unfold mR; exact_mod_cast c.good_pos hg i

theorem sR_pos (hq : q.Prime) (hg : c.Good q) : 0 < sR c := by
  have := c.nonempty hq hg
  exact Finset.sum_pos (fun i _ => mR_pos hg i) Finset.univ_nonempty

theorem fr_eq_iff (hg : c.Good q) (i j : Fin n) : j = c.fr i ↔ i = c.fr j :=
  ⟨fun h => by rw [h, c.good_invol hg], fun h => by rw [h, c.good_invol hg]⟩

theorem Fm_mul_apply (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : (Fm c * A) i j = A (c.fr i) j := by
  simp [Fm, Matrix.mul_apply]

theorem mul_Fm_apply (hg : c.Good q) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (A * Fm c) i j = A i (c.fr j) := by
  simp only [Fm, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (c.fr j)]
  · rw [if_pos (by rw [c.good_invol hg])]
  · intro k _ hk
    rw [if_neg]
    intro h
    exact hk ((fr_eq_iff hg k j).mp h)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem Fm_mulVec_apply (v : Fin n → ℝ) (i : Fin n) : (Fm c *ᵥ v) i = v (c.fr i) := by
  simp [Fm, Matrix.mulVec, dotProduct]

theorem Fm_mul_Fm (hg : c.Good q) : Fm c * Fm c = 1 := by
  ext i j
  rw [Fm_mul_apply]
  simp only [Fm, Matrix.of_apply, Matrix.one_apply, c.good_invol hg]
  by_cases h : i = j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem Fm_comm_Bm (hg : c.Good q) : Commute (Fm c) (Bm c) := by
  ext i j
  rw [Fm_mul_apply, mul_Fm_apply hg]
  simp only [Bm, Matrix.map_apply, Matrix.of_apply]
  have h := c.good_B_fr hg i (c.fr j)
  rw [c.good_invol hg] at h
  rw [h]

theorem Fm_comm_Pm (hg : c.Good q) : Commute (Fm c) (Pm c) := by
  ext i j
  rw [Fm_mul_apply, mul_Fm_apply hg]
  simp only [Pm, Matrix.of_apply, mR, c.good_mass_fr hg j]

theorem Pm_mul_Pm (hq : q.Prime) (hg : c.Good q) : Pm c * Pm c = Pm c := by
  ext i j
  simp only [Pm, Matrix.mul_apply, Matrix.of_apply]
  rw [← Finset.sum_mul, ← Finset.sum_div]
  change sR c / sR c * (mR c j / sR c) = _
  rw [div_self (sR_pos hq hg).ne', one_mul]

theorem Pm_mul_Qm (hq : q.Prime) (hg : c.Good q) : Pm c * Qm c = 0 := by
  rw [Qm, mul_sub, mul_one, Pm_mul_Pm hq hg, sub_self]

theorem Qm_mul_Pm (hq : q.Prime) (hg : c.Good q) : Qm c * Pm c = 0 := by
  rw [Qm, sub_mul, one_mul, Pm_mul_Pm hq hg, sub_self]

theorem Qm_mul_Qm (hq : q.Prime) (hg : c.Good q) : Qm c * Qm c = Qm c := by
  rw [Qm, sub_mul, one_mul, mul_sub, mul_one, Pm_mul_Pm hq hg]; abel

theorem Bm_row (hg : c.Good q) (i : Fin n) : ∑ k, Bm c i k = 3 := by
  have h : ((∑ k, c.B i k : ℤ) : ℝ) = 3 := by exact_mod_cast c.good_row hg i
  push_cast at h
  simpa [Bm] using h

theorem SA_Bm (hg : c.Good q) : SA c (Bm c) := fun i j => by
  simp only [Bm, mR, Matrix.map_apply, Matrix.of_apply]; exact_mod_cast c.good_sa hg i j

theorem Bm_mul_Pm (hg : c.Good q) : Bm c * Pm c = (3 : ℝ) • Pm c := by
  ext i j
  simp only [Pm, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_mul, Bm_row hg]

theorem Pm_mul_Bm (hg : c.Good q) : Pm c * Bm c = (3 : ℝ) • Pm c := by
  ext i j
  simp only [Pm, Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  calc ∑ k, mR c k / sR c * Bm c k j = ∑ k, mR c j * Bm c j k / sR c :=
        Finset.sum_congr rfl fun k _ => by rw [← SA_Bm hg k j]; ring
    _ = mR c j * (∑ k, Bm c j k) / sR c := by rw [Finset.mul_sum, Finset.sum_div]
    _ = 3 * (mR c j / sR c) := by rw [Bm_row hg]; ring

theorem Bm_comm_Pm (hg : c.Good q) : Commute (Bm c) (Pm c) := by
  change Bm c * Pm c = Pm c * Bm c
  rw [Bm_mul_Pm hg, Pm_mul_Bm hg]

/-! ### Commutation -/

theorem U_comm (X : Matrix (Fin n) (Fin n) ℝ) (hX : Commute (Bm c) X) :
    ∀ k, Commute (U c k) X := by
  have h : ∀ k, Commute (U c k) X ∧ Commute (U c (k + 1)) X := by
    intro k
    induction k with
    | zero => exact ⟨Commute.one_left X, hX⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show Commute (Bm c * U c (k + 1) - (2 : ℝ) • U c k) X
      exact (hX.mul_left ih.2).sub_left (ih.1.smul_left 2)
  exact fun k => (h k).1

theorem S_comm (X : Matrix (Fin n) (Fin n) ℝ) (hX : Commute (Pm c) X) (r : ℕ) :
    Commute (S c r) X :=
  (hX.smul_left _).add_left (((Commute.one_left X).sub_left hX).smul_left _)

theorem Fm_pow_comm (X : Matrix (Fin n) (Fin n) ℝ) (hX : Commute (Fm c) X) (a : ℕ) :
    Commute (Fm c ^ a) X := hX.pow_left a

theorem Fm_comm_Tr (hg : c.Good q) (k : ℕ) : Commute (Fm c) (Tr c q k) := by
  unfold Tr
  exact ((Fm_pow_comm _ (Commute.refl _) _).symm.mul_right
    (U_comm _ (Fm_comm_Bm hg).symm _).symm).mul_right (S_comm _ (Fm_comm_Pm hg).symm _).symm

/-! ### The operator `S` -/

theorem S_mul_S (hq : q.Prime) (hg : c.Good q) (a b : ℕ) :
    S c a * S c b = (sig a * sig b) • Pm c + (g a * g b) • Qm c := by
  simp only [S, add_mul, mul_add, smul_mul_smul_comm, Pm_mul_Pm hq hg, Pm_mul_Qm hq hg, Qm_mul_Pm hq hg,
    Qm_mul_Qm hq hg, smul_zero, add_zero, zero_add]

theorem sig_one : sig 1 = 1 := by
  simp [sig, ArithmeticFunction.isMultiplicative_sigma.map_one]

theorem g_one : g 1 = 1 := by
  simp [g, ArithmeticFunction.isMultiplicative_sigma.map_one]

theorem S_one : S c 1 = 1 := by
  rw [S, sig_one, g_one, one_smul, one_smul, Qm, add_sub_cancel]

theorem S_zero : S c 0 = 0 := by
  simp [S, sig, g]

theorem sig_mul {a b : ℕ} (h : Nat.Coprime a b) : sig (a * b) = sig a * sig b := by
  simp only [sig, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul]

theorem g_mul {a b : ℕ} (h : Nat.Coprime a b) : g (a * b) = g a * g b := by
  simp only [g, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.cast_mul,
    Real.sqrt_mul (Nat.cast_nonneg a)]
  ring

theorem S_mul (hq : q.Prime) (hg : c.Good q) {a b : ℕ} (h : Nat.Coprime a b) :
    S c (a * b) = S c a * S c b := by
  rw [S_mul_S hq hg, S, sig_mul h, g_mul h]

/-! ### The Hecke recursion at a prime -/

theorem sqrt_pow' (x : ℝ) (hx : 0 ≤ x) (k : ℕ) : Real.sqrt (x ^ k) = Real.sqrt x ^ k := by
  have h : x ^ k = (Real.sqrt x ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hx]
  rw [h, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) k)]

theorem sig_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    sig (ℓ ^ k) = ∑ i ∈ Finset.range (k + 1), (ℓ : ℝ) ^ i := by
  rw [sig, ArithmeticFunction.sigma_one_apply_prime_pow hℓ]; push_cast; rfl

theorem sig_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : sig ℓ = ℓ + 1 := by
  have h := sig_prime_pow hℓ 1
  rw [pow_one] at h
  rw [h]; simp [Finset.sum_range_succ]; ring

theorem sig_rec {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    sig (ℓ ^ (k + 2)) = sig ℓ * sig (ℓ ^ (k + 1)) - ℓ * sig (ℓ ^ k) := by
  rw [sig_prime hℓ, sig_prime_pow hℓ, sig_prime_pow hℓ, sig_prime_pow hℓ]
  simp only [Finset.sum_range_succ]
  ring

theorem g_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) : g (ℓ ^ k) = (k + 1) * Real.sqrt ℓ ^ k := by
  rw [g, ArithmeticFunction.sigma_zero_apply_prime_pow hℓ, Nat.cast_pow, sqrt_pow' _ (Nat.cast_nonneg ℓ)]
  push_cast; ring

theorem g_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : g ℓ = 2 * Real.sqrt ℓ := by
  have h := g_prime_pow hℓ 1
  rw [pow_one, pow_one] at h
  rw [h]; ring

theorem g_rec {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    g (ℓ ^ (k + 2)) = g ℓ * g (ℓ ^ (k + 1)) - ℓ * g (ℓ ^ k) := by
  rw [g_prime hℓ, g_prime_pow hℓ, g_prime_pow hℓ, g_prime_pow hℓ]
  have ht : Real.sqrt ℓ ^ 2 = (ℓ : ℝ) := Real.sq_sqrt (Nat.cast_nonneg ℓ)
  push_cast
  linear_combination (-((k : ℝ) + 1) * Real.sqrt ℓ ^ k) * ht

theorem S_rec (hq : q.Prime) (hg : c.Good q) {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) :
    S c (ℓ ^ (k + 2)) = S c ℓ * S c (ℓ ^ (k + 1)) - (ℓ : ℝ) • S c (ℓ ^ k) := by
  rw [S_mul_S hq hg, S, S, sig_rec hℓ, g_rec hℓ, sub_smul, sub_smul, smul_add, smul_smul, smul_smul]
  abel

/-! ### The operators `Tr` at special arguments -/

theorem U_zero : U c 0 = 1 := rfl

theorem U_one : U c 1 = Bm c := rfl

theorem U_add {a b : ℕ} (h : a = 0 ∨ b = 0) : U c (a + b) = U c a * U c b := by
  rcases h with rfl | rfl
  · rw [zero_add, U_zero, one_mul]
  · rw [add_zero, U_zero, mul_one]

theorem Tr_zero : Tr c q 0 = 0 := by
  simp [Tr, S_zero]

theorem Tr_one : Tr c q 1 = 1 := by
  simp [Tr, S_one, U_zero]

theorem Tr_two_pow (hq2 : q ≠ 2) (k : ℕ) : Tr c q (2 ^ k) = U c k := by
  have hf : (2 ^ k).factorization = Finsupp.single 2 k := Nat.prime_two.factorization_pow
  have h1 : (2 ^ k).factorization q = 0 := by rw [hf, Finsupp.single_apply, if_neg (Ne.symm hq2)]
  have h2 : (2 ^ k).factorization 2 = k := by rw [hf, Finsupp.single_eq_same]
  unfold Tr
  simp only [h1, h2, pow_zero, Nat.div_one, Nat.div_self (pow_pos two_pos k), S_one, one_mul, mul_one]

theorem Tr_two (hq2 : q ≠ 2) : Tr c q 2 = Bm c := by
  have h := Tr_two_pow (c := c) hq2 1
  rw [pow_one] at h
  rw [h, U_one]

theorem Tr_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓq : ℓ ≠ q) (k : ℕ) :
    Tr c q (ℓ ^ k) = S c (ℓ ^ k) := by
  have hf : (ℓ ^ k).factorization = Finsupp.single ℓ k := hℓ.factorization_pow
  have h1 : (ℓ ^ k).factorization q = 0 := by rw [hf, Finsupp.single_apply, if_neg hℓq]
  have h2 : (ℓ ^ k).factorization 2 = 0 := by rw [hf, Finsupp.single_apply, if_neg hℓ2]
  unfold Tr
  simp only [h1, h2, pow_zero, Nat.div_one, U_zero, one_mul]

theorem Tr_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓq : ℓ ≠ q) : Tr c q ℓ = S c ℓ := by
  have h := Tr_prime_pow (c := c) hℓ hℓ2 hℓq 1
  rwa [pow_one] at h

theorem ordCompl_self (hq : q.Prime) : ordCompl[q] q = 1 := by
  rw [hq.factorization, Finsupp.single_eq_same, pow_one, Nat.div_self hq.pos]

theorem Tr_level (hq : q.Prime) (hq2 : q ≠ 2) : Tr c q q = Fm c := by
  have h1 : q.factorization q = 1 := by rw [hq.factorization, Finsupp.single_eq_same]
  have h2 : q.factorization 2 = 0 := by rw [hq.factorization, Finsupp.single_apply, if_neg hq2]
  unfold Tr
  rw [ordCompl_self hq, h1, h2]
  simp [S_one, U_zero]

theorem Tr_mul (hq : q.Prime) (hg : c.Good q) {a b : ℕ} (hab : Nat.Coprime a b) :
    Tr c q (a * b) = Tr c q a * Tr c q b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.coprime_zero_left] at hab; subst hab; rw [mul_one, Tr_one, mul_one]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [Nat.coprime_zero_right] at hab; subst hab; rw [one_mul, Tr_one, one_mul]
  have hf := Nat.factorization_mul ha.ne' hb.ne'
  have e3 : ordCompl[2] (ordCompl[q] (a * b)) =
      ordCompl[2] (ordCompl[q] a) * ordCompl[2] (ordCompl[q] b) := by
    rw [Nat.ordCompl_mul, Nat.ordCompl_mul]
  have e1 : (a * b).factorization q = a.factorization q + b.factorization q := by
    rw [hf, Finsupp.add_apply]
  have e2 : (a * b).factorization 2 = a.factorization 2 + b.factorization 2 := by
    rw [hf, Finsupp.add_apply]
  have h2 : a.factorization 2 = 0 ∨ b.factorization 2 = 0 := by
    by_contra h
    rw [not_or] at h
    exact Nat.not_coprime_of_dvd_of_dvd one_lt_two (Nat.dvd_of_factorization_pos h.1)
      (Nat.dvd_of_factorization_pos h.2) hab
  have hcop : Nat.Coprime (ordCompl[2] (ordCompl[q] a)) (ordCompl[2] (ordCompl[q] b)) :=
    (hab.coprime_dvd_left ((Nat.ordCompl_dvd _ 2).trans (Nat.ordCompl_dvd a q))).coprime_dvd_right
      ((Nat.ordCompl_dvd _ 2).trans (Nat.ordCompl_dvd b q))
  unfold Tr
  rw [e3, e1, e2, pow_add, U_add h2, S_mul hq hg hcop]
  have hS : Commute (S c (ordCompl[2] (ordCompl[q] a))) (Fm c ^ b.factorization q * U c (b.factorization 2)) :=
    (S_comm _ ((Fm_pow_comm _ (Fm_comm_Pm hg) _).symm) _).mul_right
      (S_comm _ ((U_comm _ (Bm_comm_Pm hg) _).symm) _)
  have hU : Commute (U c (a.factorization 2)) (Fm c ^ b.factorization q) :=
    U_comm _ (Fm_pow_comm _ (Fm_comm_Bm hg) _).symm _
  rw [hS.mul_mul_mul_comm, hU.mul_mul_mul_comm]

theorem Tr_rec (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓq : Nat.Coprime ℓ q) (k : ℕ) :
    Tr c q (ℓ ^ (k + 2)) = Tr c q ℓ * Tr c q (ℓ ^ (k + 1)) - (ℓ : ℝ) • Tr c q (ℓ ^ k) := by
  have hne : ℓ ≠ q := fun h => by
    subst h
    have h1 : ℓ = 1 := by rw [← Nat.gcd_self ℓ]; exact hℓq
    exact hq.one_lt.ne' h1
  by_cases h2 : ℓ = 2
  · subst h2
    rw [Tr_two_pow hq2, Tr_two_pow hq2, Tr_two_pow hq2, Tr_two hq2]
    show Bm c * U c (k + 1) - (2 : ℝ) • U c k = _
    norm_num
  · rw [Tr_prime_pow hℓ h2 hne, Tr_prime_pow hℓ h2 hne, Tr_prime_pow hℓ h2 hne, Tr_prime hℓ h2 hne]
    exact S_rec hq hg hℓ k

theorem Tr_level_mul (hq : q.Prime) (hq2 : q ≠ 2) (k : ℕ) : Tr c q (q * k) = Fm c * Tr c q k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [mul_zero, Tr_zero, mul_zero]
  have hf := Nat.factorization_mul hq.ne_zero hk.ne'
  have h3 : ordCompl[q] (q * k) = ordCompl[q] k := by
    rw [Nat.ordCompl_mul, ordCompl_self hq, one_mul]
  have h1 : (q * k).factorization q = k.factorization q + 1 := by
    rw [hf, Finsupp.add_apply, hq.factorization, Finsupp.single_eq_same, add_comm]
  have h2 : (q * k).factorization 2 = k.factorization 2 := by
    rw [hf, Finsupp.add_apply, hq.factorization, Finsupp.single_apply, if_neg hq2, zero_add]
  unfold Tr
  rw [h3, h1, h2, pow_succ']
  simp only [mul_assoc]

/-! ### Mass self-adjointness -/

theorem SA_mul {A B' : Matrix (Fin n) (Fin n) ℝ} (hA : SA c A) (hB : SA c B') (hAB : Commute A B') :
    SA c (A * B') := by
  intro i j
  calc mR c i * (A * B') i j = ∑ k, (mR c i * A i k) * B' k j := by
        rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k, A k i * (mR c k * B' k j) := Finset.sum_congr rfl fun k _ => by rw [hA i k]; ring
    _ = ∑ k, A k i * (mR c j * B' j k) := Finset.sum_congr rfl fun k _ => by rw [hB k j]
    _ = mR c j * (B' * A) j i := by
        rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    _ = mR c j * (A * B') j i := by rw [hAB.eq]

theorem SA_add {A B' : Matrix (Fin n) (Fin n) ℝ} (hA : SA c A) (hB : SA c B') : SA c (A + B') :=
  fun i j => by simp only [Matrix.add_apply, mul_add, hA i j, hB i j]

theorem SA_sub {A B' : Matrix (Fin n) (Fin n) ℝ} (hA : SA c A) (hB : SA c B') : SA c (A - B') :=
  fun i j => by simp only [Matrix.sub_apply, mul_sub, hA i j, hB i j]

theorem SA_smul (r : ℝ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : SA c A) : SA c (r • A) :=
  fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [mul_left_comm, hA i j, mul_left_comm]

theorem SA_one : SA c (1 : Matrix (Fin n) (Fin n) ℝ) := fun i j => by
  by_cases h : i = j
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem SA_pow {A : Matrix (Fin n) (Fin n) ℝ} (hA : SA c A) : ∀ k, SA c (A ^ k)
  | 0 => by rw [pow_zero]; exact SA_one
  | k + 1 => by rw [pow_succ]; exact SA_mul (SA_pow hA k) hA ((Commute.refl A).pow_left k)

theorem SA_Fm (hg : c.Good q) : SA c (Fm c) := fun i j => by
  simp only [Fm, Matrix.of_apply]
  by_cases h : j = c.fr i
  · rw [if_pos h, if_pos ((fr_eq_iff hg i j).mp h), h]
    simp only [mR, c.good_mass_fr hg]
  · rw [if_neg h, if_neg (fun h' => h ((fr_eq_iff hg i j).mpr h')), mul_zero, mul_zero]

theorem SA_Pm : SA c (Pm c) := fun i j => by
  simp only [Pm, Matrix.of_apply]; ring

theorem SA_Qm : SA c (Qm c) := SA_sub SA_one SA_Pm

theorem SA_U (hg : c.Good q) : ∀ k, SA c (U c k) := by
  have h : ∀ k, SA c (U c k) ∧ SA c (U c (k + 1)) := by
    intro k
    induction k with
    | zero => exact ⟨SA_one, SA_Bm hg⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show SA c (Bm c * U c (k + 1) - (2 : ℝ) • U c k)
      exact SA_sub (SA_mul (SA_Bm hg) ih.2 (U_comm _ (Commute.refl _) _).symm) (SA_smul 2 ih.1)
  exact fun k => (h k).1

theorem SA_S (r : ℕ) : SA c (S c r) := SA_add (SA_smul _ SA_Pm) (SA_smul _ SA_Qm)

theorem SA_Tr (hg : c.Good q) (k : ℕ) : SA c (Tr c q k) := by
  unfold Tr
  refine SA_mul (SA_mul (SA_pow (SA_Fm hg) _) (SA_U hg _) ?_) (SA_S _) ?_
  · exact (U_comm _ (Fm_pow_comm _ (Fm_comm_Bm hg) _).symm _).symm
  · exact ((S_comm _ (Fm_pow_comm _ (Fm_comm_Pm hg) _).symm _).mul_right
      (S_comm _ (U_comm _ (Bm_comm_Pm hg) _).symm _)).symm

/-! ### The photon -/

/-- The all-ones vector, real. -/
def ones : Fin n → ℝ := fun _ => 1

theorem Bm_mulVec_ones (hg : c.Good q) : Bm c *ᵥ ones = (3 : ℝ) • ones := by
  ext i
  simp [ones, Matrix.mulVec, dotProduct, Bm_row hg]

theorem Fm_mulVec_ones : Fm c *ᵥ ones = ones := by
  ext i; rw [Fm_mulVec_apply]; rfl

theorem Fm_pow_mulVec_ones (a : ℕ) : Fm c ^ a *ᵥ ones = ones := by
  induction a with
  | zero => rw [pow_zero, Matrix.one_mulVec]
  | succ a ih => rw [pow_succ, ← Matrix.mulVec_mulVec, Fm_mulVec_ones, ih]

theorem Pm_mulVec (v : Fin n → ℝ) : Pm c *ᵥ v = fun _ => (∑ j, mR c j * v j) / sR c := by
  ext i
  simp only [Pm, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem Pm_mulVec_ones (hq : q.Prime) (hg : c.Good q) : Pm c *ᵥ ones = ones := by
  rw [Pm_mulVec]
  ext i
  simp only [ones, mul_one]
  exact div_self (sR_pos hq hg).ne'

theorem Qm_mulVec_ones (hq : q.Prime) (hg : c.Good q) : Qm c *ᵥ ones = 0 := by
  rw [Qm, Matrix.sub_mulVec, Matrix.one_mulVec, Pm_mulVec_ones hq hg, sub_self]

theorem S_mulVec_ones (hq : q.Prime) (hg : c.Good q) (r : ℕ) : S c r *ᵥ ones = sig r • ones := by
  rw [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pm_mulVec_ones hq hg,
    Qm_mulVec_ones hq hg, smul_zero, add_zero]

theorem U_mulVec_ones (hg : c.Good q) (k : ℕ) : U c k *ᵥ ones = sig (2 ^ k) • ones := by
  have h : ∀ k, U c k *ᵥ ones = sig (2 ^ k) • ones ∧
      U c (k + 1) *ᵥ ones = sig (2 ^ (k + 1)) • ones := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [U_zero, Matrix.one_mulVec, pow_zero, sig_one, one_smul]
      · rw [zero_add, pow_one, U_one, Bm_mulVec_ones hg, sig_prime Nat.prime_two]
        norm_num
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      show (Bm c * U c (k + 1) - (2 : ℝ) • U c k) *ᵥ ones = _
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec, ih.2, ih.1, Matrix.mulVec_smul,
        Bm_mulVec_ones hg, smul_smul, smul_smul, ← sub_smul, show k + 1 + 1 = k + 2 by ring,
        sig_rec Nat.prime_two, sig_prime Nat.prime_two]
      congr 1
      push_cast
      ring
  exact (h k).1

/-- On the photon, the tower's operator at `k ≠ 0` is `σ₁` of the part of `k` prime to the level. -/
theorem Tr_mulVec_ones (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) {k : ℕ} (hk : k ≠ 0) :
    Tr c q k *ᵥ ones = sig (ordCompl[q] k) • ones := by
  unfold Tr
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, S_mulVec_ones hq hg, Matrix.mulVec_smul,
    U_mulVec_ones hg, Matrix.mulVec_smul, Matrix.mulVec_smul, Fm_pow_mulVec_ones, smul_smul]
  congr 1
  have hm : ordCompl[q] k ≠ 0 := (Nat.ordCompl_pos q hk).ne'
  have hfac : (ordCompl[q] k).factorization 2 = k.factorization 2 := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (Ne.symm hq2)]
  have hsplit := Nat.ordProj_mul_ordCompl_eq_self (ordCompl[q] k) 2
  have hcop : Nat.Coprime (2 ^ (ordCompl[q] k).factorization 2) (ordCompl[2] (ordCompl[q] k)) :=
    (Nat.coprime_ordCompl Nat.prime_two hm).pow_left _
  conv_rhs => rw [← hsplit]
  rw [sig_mul hcop, hfac, mul_comm]

theorem Tr_photon (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) {k : ℕ} (hk : Nat.Coprime k q) :
    Tr c q k *ᵥ ones = sig k • ones := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hk
    exact hq.one_lt.ne' hk
  have hnd : ¬ q ∣ k := fun h => hq.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hk.symm h)
  have hk' : ordCompl[q] k = k := by
    rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero, Nat.div_one]
  rw [Tr_mulVec_ones hq hq2 hg hk0, hk']

/-! ### The cusp space -/

theorem Pm_mulVec_cusp (v : Fin n → ℝ) (hv : ∑ j, mR c j * v j = 0) : Pm c *ᵥ v = 0 := by
  rw [Pm_mulVec, hv, zero_div]; rfl

theorem Qm_mulVec_cusp (v : Fin n → ℝ) (hv : ∑ j, mR c j * v j = 0) : Qm c *ᵥ v = v := by
  rw [Qm, Matrix.sub_mulVec, Matrix.one_mulVec, Pm_mulVec_cusp v hv, sub_zero]

theorem S_mulVec_cusp (r : ℕ) (v : Fin n → ℝ) (hv : ∑ j, mR c j * v j = 0) : S c r *ᵥ v = g r • v := by
  rw [S, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pm_mulVec_cusp v hv,
    Qm_mulVec_cusp v hv, smul_zero, zero_add]

/-- The mass quadratic form `Σ mᵢ xᵢ (A x)ᵢ`. -/
def phi (c : BrandtCert n) (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, mR c i * x i * (A *ᵥ x) i

theorem phi_one (x : Fin n → ℝ) : phi c 1 x = ∑ i, mR c i * x i * x i := by
  simp [phi]

theorem phi_one_nonneg (hg : c.Good q) (x : Fin n → ℝ) : 0 ≤ phi c 1 x := by
  rw [phi_one]
  exact Finset.sum_nonneg fun i _ => by
    rw [mul_assoc]; exact mul_nonneg (mR_pos hg i).le (mul_self_nonneg _)

theorem SA_dot {A : Matrix (Fin n) (Fin n) ℝ} (hA : SA c A) (u v : Fin n → ℝ) :
    ∑ i, mR c i * u i * (A *ᵥ v) i = ∑ i, mR c i * (A *ᵥ u) i * v i := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have := hA i j
  linear_combination (u i * v j) * this

/-- **Ramanujan at `ℓ = 2` as a quadratic-form bound**, from the `LDLᵀ` certificate: on real vectors
mass-orthogonal to the photon, `|Σ mᵢ xᵢ (B₂ x)ᵢ| ≤ 2√2 Σ mᵢ xᵢ²`. Proof path: the tower's Ramanujan field at
`ℓ = 2`. -/
theorem ram_two_real (hq : q.Prime) (hg : c.Good q) (r : RamCert n) (hr : r.Good c) (x : Fin n → ℝ)
    (hx : ∑ i, mR c i * x i = 0) : |phi c (Bm c) x| ≤ 2 * Real.sqrt 2 * phi c 1 x := by
  have hcast : c.Ncert.map (Rat.cast : ℚ → ℝ)
      = ((∑ i, (c.mass i : ℚ) : ℚ) : ℝ) • (diagonal (fun i => ((c.mass i : ℚ) : ℝ)) *
          ((8 : ℝ) • 1 - (Matrix.of c.B).map (Int.cast : ℤ → ℝ) * (Matrix.of c.B).map (Int.cast : ℤ → ℝ)))
        + vecMulVec (fun i => ((c.mass i : ℚ) : ℝ)) (fun i => ((c.mass i : ℚ) : ℝ)) :=
    map_qN (∑ i, (c.mass i : ℚ)) (fun i => (c.mass i : ℚ)) (Matrix.of c.B)
  have hnn := qform_ldl_nonneg (r.L.map (Rat.cast : ℚ → ℝ)) (fun i => (r.D i : ℝ))
    (fun i => by exact_mod_cast hr.2 i) x
  rw [← map_ldl, ← hr.1, hcast] at hnn
  have hs : ((∑ i, (c.mass i : ℚ) : ℚ) : ℝ) = sR c := by push_cast; rfl
  have hm : (fun i => ((c.mass i : ℚ) : ℝ)) = mR c := by funext i; simp [mR]
  rw [hs, hm] at hnn
  change 0 ≤ x ⬝ᵥ ((sR c • (diagonal (mR c) * ((8 : ℝ) • 1 - Bm c * Bm c)) + vecMulVec (mR c) (mR c)) *ᵥ x)
    at hnn
  have hx' : mR c ⬝ᵥ x = 0 := hx
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hx', MulOpposite.op_zero, zero_smul, add_zero] at hnn
  set y := Bm c *ᵥ x with hy
  have hBB : (Bm c * Bm c) *ᵥ x = Bm c *ᵥ y := by rw [hy, Matrix.mulVec_mulVec]
  have hψ : ∑ i, mR c i * x i * (Bm c *ᵥ y) i = ∑ i, mR c i * y i * y i := SA_dot (SA_Bm hg) x y
  have hexp : x ⬝ᵥ (sR c • (diagonal (mR c) *ᵥ ((8 : ℝ) • x - (Bm c * Bm c) *ᵥ x)))
      = sR c * (8 * phi c 1 x - ∑ i, mR c i * y i * y i) := by
    rw [hBB, ← hψ, phi_one]
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hexp] at hnn
  have hspos := sR_pos hq hg
  have h8 : ∑ i, mR c i * y i * y i ≤ 8 * phi c 1 x := by
    by_contra h
    push Not at h
    have := mul_neg_of_pos_of_neg hspos (show 8 * phi c 1 x - ∑ i, mR c i * y i * y i < 0 by linarith)
    linarith
  have hsq : ∀ t : ℝ, 0 ≤ ∑ i, mR c i * y i * y i + 2 * t * phi c (Bm c) x + t ^ 2 * phi c 1 x := by
    intro t
    have h0 : 0 ≤ ∑ i, mR c i * (y i + t * x i) ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (mR_pos hg i).le (sq_nonneg _)
    have he : ∑ i, mR c i * (y i + t * x i) ^ 2
        = ∑ i, mR c i * y i * y i + 2 * t * phi c (Bm c) x + t ^ 2 * phi c 1 x := by
      rw [phi_one, phi, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← hy]; ring
    linarith
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 := hsq (2 * Real.sqrt 2)
  have h2 := hsq (-(2 * Real.sqrt 2))
  have hφ := phi_one_nonneg hg x
  have e1 : (2 * Real.sqrt 2) ^ 2 = 8 := by rw [mul_pow, hs2]; norm_num
  have e2 : (-(2 * Real.sqrt 2)) ^ 2 = 8 := by rw [neg_sq, e1]
  rw [e1] at h1
  rw [e2] at h2
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h3 : 0 ≤ 4 * Real.sqrt 2 * (2 * Real.sqrt 2 * phi c 1 x + phi c (Bm c) x) := by
      have : 4 * Real.sqrt 2 * (2 * Real.sqrt 2 * phi c 1 x + phi c (Bm c) x)
          = 8 * Real.sqrt 2 ^ 2 * phi c 1 x + 4 * Real.sqrt 2 * phi c (Bm c) x := by ring
      rw [this, hs2]; linarith
    have h4 := nonneg_of_mul_nonneg_right h3 (by positivity)
    linarith
  · have h3 : 0 ≤ 4 * Real.sqrt 2 * (2 * Real.sqrt 2 * phi c 1 x - phi c (Bm c) x) := by
      have : 4 * Real.sqrt 2 * (2 * Real.sqrt 2 * phi c 1 x - phi c (Bm c) x)
          = 8 * Real.sqrt 2 ^ 2 * phi c 1 x - 4 * Real.sqrt 2 * phi c (Bm c) x := by ring
      rw [this, hs2]; linarith
    have h4 := nonneg_of_mul_nonneg_right h3 (by positivity)
    linarith

/-- Ramanujan at every prime `ℓ ∤ q` for the tower's real operators, on real cusp vectors. At `ℓ = 2` it is the
certificate's bound; at odd `ℓ` the stand-in acts on the cusp space as `2√ℓ`. Proof path: the tower's Ramanujan
field. -/
theorem ram_real (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n) (hr : r.Good c) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓq : Nat.Coprime ℓ q) (x : Fin n → ℝ) (hx : ∑ i, mR c i * x i = 0) :
    |phi c (Tr c q ℓ) x| ≤ 2 * Real.sqrt ℓ * phi c 1 x := by
  by_cases h2 : ℓ = 2
  · subst h2
    rw [Tr_two hq2]
    simpa using ram_two_real hq hg r hr x hx
  · have hne : ℓ ≠ q := fun h => by
      subst h
      have h1 : ℓ = 1 := by rw [← Nat.gcd_self ℓ]; exact hℓq
      exact hq.one_lt.ne' h1
    rw [Tr_prime hℓ h2 hne]
    have he : phi c (S c ℓ) x = g ℓ * phi c 1 x := by
      simp only [phi, S_mulVec_cusp ℓ x hx, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [he, g_prime hℓ, abs_of_nonneg (mul_nonneg (by positivity) (phi_one_nonneg hg x))]

/-! ### Passage to complex matrices -/

/-- Real matrices as complex ones. -/
def toC : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ := Complex.ofRealHom.mapMatrix

theorem toC_apply (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : toC M i j = (M i j : ℂ) := rfl

theorem toC_smul (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : toC (r • M) = (r : ℂ) • toC M := by
  ext i j; simp [toC_apply]

theorem toC_mulVec (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    toC M *ᵥ (fun i => (v i : ℂ)) = fun i => ((M *ᵥ v) i : ℂ) := by
  ext i; simp [Matrix.mulVec, dotProduct, toC_apply]

theorem photon_eq : RH.BrandtTower.photon n = fun i => ((ones i : ℝ) : ℂ) := by
  funext i; simp [RH.BrandtTower.photon, ones]

/-- The Eichler inner product with weights `1/mᵢ` against a real mass-self-adjoint matrix is the real number
`φ(A, Re w) + φ(A, Im w)`. Proof path: reduces the tower's Ramanujan field to real quadratic forms. -/
theorem eip_toC {A : Matrix (Fin n) (Fin n) ℝ} (hA : SA c A) (w : Fin n → ℂ) :
    RH.BrandtTower.eip (fun i => (mR c i)⁻¹) w (toC A *ᵥ w) =
      ((phi c A (fun i => (w i).re) + phi c A (fun i => (w i).im) : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [RH.BrandtTower.eip, inv_inv, toC_apply, Matrix.mulVec, dotProduct, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, phi]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h := SA_dot hA (fun i => (w i).re) (fun i => (w i).im)
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [RH.BrandtTower.eip, inv_inv, toC_apply, Matrix.mulVec, dotProduct, Complex.re_sum,
      Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero, zero_add, Complex.ofReal_im]
    have e : ∀ i, ((w i).re * ∑ j, A i j * (w j).im + -(w i).im * ∑ j, A i j * (w j).re) * mR c i
        = mR c i * (w i).re * (∑ j, A i j * (w j).im) - mR c i * (∑ j, A i j * (w j).re) * (w i).im :=
      fun i => by ring
    simp only [e, Finset.sum_sub_distrib, h, sub_self]

theorem cusp_re_im (w : Fin n → ℂ)
    (hw : RH.BrandtTower.eip (fun i => (mR c i)⁻¹) (RH.BrandtTower.photon n) w = 0) :
    ∑ i, mR c i * (w i).re = 0 ∧ ∑ i, mR c i * (w i).im = 0 := by
  have h1 := congrArg Complex.re hw
  have h2 := congrArg Complex.im hw
  simp only [RH.BrandtTower.eip, RH.BrandtTower.photon, inv_inv, map_one, one_mul, Complex.re_sum,
    Complex.im_sum, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, Complex.zero_re, Complex.zero_im] at h1 h2
  exact ⟨by rw [← h1]; exact Finset.sum_congr rfl fun i _ => by ring,
    by rw [← h2]; exact Finset.sum_congr rfl fun i _ => by ring⟩

/-! ### The Brandt tower of a certified level -/

/-- **The Brandt tower of a certified level `q`.** `H = n`, weights `1/mᵢ`, and `T k = F^{v_q(k)} U_{v_2(k)}(B₂) S(r)`:
the certified `B₂(q)` at `2` (with its Hecke recursion at the powers of `2`), the certified involution `c.fr` at
`q`, `σ₁` on the photon at every `k`, and on the cusp space at primes `ℓ ∤ 2q` the stand-in eigenvalue `2√ℓ`.
Proof path: the Yang–Mills positivity route's dictionary (`finite_massGap`, the door `rh_of_brandt_realisations`)
quantifies over `RH.BrandtTower`; this is an inhabitant built from the sealed level certificates. -/
def tower (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n) (hr : r.Good c) :
    RH.BrandtTower q where
  H := n
  T k := toC (Tr c q k)
  T_one := by rw [Tr_one, map_one]
  T_star k i j := by rw [toC_apply, Complex.conj_ofReal]
  T_mul a b hab := by rw [Tr_mul hq hg hab, map_mul]
  T_rec ℓ k hℓ hℓq := by rw [Tr_rec hq hq2 hg hℓ hℓq k, map_sub, map_mul, toC_smul]
  weight i := (mR c i)⁻¹
  weight_pos i := inv_pos.mpr (mR_pos hg i)
  eichler k i j := by
    rw [toC_apply, toC_apply]
    have h := SA_Tr hg k i j
    have hi := (mR_pos hg i).ne'
    have hj := (mR_pos hg j).ne'
    have e : Tr c q k i j * (mR c j)⁻¹ = Tr c q k j i * (mR c i)⁻¹ := by
      field_simp
      linarith
    exact_mod_cast e
  photon_eigen k hk := by
    rw [photon_eq, toC_mulVec, Tr_photon hq hq2 hg hk]
    funext i
    simp [ones, sig]
  ramanujan ℓ hℓ hℓq w hw := by
    obtain ⟨hx, hy⟩ := cusp_re_im w hw
    have hww : RH.BrandtTower.eip (fun i => (mR c i)⁻¹) w w
        = RH.BrandtTower.eip (fun i => (mR c i)⁻¹) w (toC 1 *ᵥ w) := by
      rw [map_one, Matrix.one_mulVec]
    rw [hww, eip_toC (SA_Tr hg ℓ), eip_toC SA_one, Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs]
    calc |phi c (Tr c q ℓ) (fun i => (w i).re) + phi c (Tr c q ℓ) (fun i => (w i).im)|
        ≤ |phi c (Tr c q ℓ) (fun i => (w i).re)| + |phi c (Tr c q ℓ) (fun i => (w i).im)| := abs_add_le _ _
      _ ≤ 2 * Real.sqrt ℓ * phi c 1 (fun i => (w i).re) + 2 * Real.sqrt ℓ * phi c 1 (fun i => (w i).im) :=
          add_le_add (ram_real hq hq2 hg r hr hℓ hℓq _ hx) (ram_real hq hq2 hg r hr hℓ hℓq _ hy)
      _ = 2 * Real.sqrt ℓ * (phi c 1 (fun i => (w i).re) + phi c 1 (fun i => (w i).im)) := by ring
  level_prime := hq
  T_level_sq := by rw [Tr_level hq hq2, ← map_mul, Fm_mul_Fm hg, map_one]
  T_level_comm k := by rw [Tr_level hq hq2, ← map_mul, ← map_mul, (Fm_comm_Tr hg k).eq]
  T_level_mul k := by rw [Tr_level_mul hq hq2, Tr_level hq hq2, map_mul]
  photon_level := by
    rw [photon_eq, toC_mulVec, Tr_level hq hq2, Fm_mulVec_ones]

/-! ### What the tower is -/

section Spec

variable (hq : q.Prime) (hq2 : q ≠ 2) (hg : c.Good q) (r : RamCert n) (hr : r.Good c)

/-- The tower's dimension is the certificate's. Proof path: identifies the inhabitant of `RH.BrandtTower` with the
certified level. -/
theorem tower_H : (tower hq hq2 hg r hr).H = n := rfl

/-- The tower's weights are the inverse masses `1/mᵢ`. Proof path: the Eichler inner product of the tower is the
certified level's mass inner product. -/
theorem tower_weight : (tower hq hq2 hg r hr).weight = fun i => ((c.mass i : ℝ))⁻¹ := rfl

/-- **`T 2` is the certified Brandt matrix `B₂(q)`.** Proof path: the mass gap at `ℓ = 2` that `finite_massGap`
gives for the tower is a statement about the certified matrix. -/
theorem tower_T_two : (tower hq hq2 hg r hr).T 2 = (Matrix.of c.B).map (Int.cast : ℤ → ℂ) := by
  show toC (Tr c q 2) = _
  rw [Tr_two hq2]
  ext i j
  simp [toC_apply, Bm]

/-- `T (2ᵏ)` is the `k`-th Hecke polynomial in `B₂(q)`. Proof path: the tower is the certified level along the
powers of `2`. -/
theorem tower_T_two_pow (k : ℕ) : (tower hq hq2 hg r hr).T (2 ^ k) = toC (U c k) := by
  show toC (Tr c q (2 ^ k)) = _
  rw [Tr_two_pow hq2]

/-- **`T q` is the certified involution `c.fr`** (as a permutation matrix). Proof path: the level operator of the
tower is the certified level's involution. -/
theorem tower_T_level :
    (tower hq hq2 hg r hr).T q = Matrix.of fun i j => if j = c.fr i then (1 : ℂ) else 0 := by
  show toC (Tr c q q) = _
  rw [Tr_level hq hq2]
  ext i j
  simp only [toC_apply, Fm, Matrix.of_apply]
  split_ifs <;> simp

/-- On the photon, `T k` is `σ₁` of the part of `k` prime to the level, at every `k ≠ 0`. Proof path: the photon is
the tower's vacuum at every Hecke operator. -/
theorem tower_T_photon {k : ℕ} (hk : k ≠ 0) :
    (tower hq hq2 hg r hr).T k *ᵥ RH.BrandtTower.photon n =
      ((sig (ordCompl[q] k) : ℝ) : ℂ) • RH.BrandtTower.photon n := by
  show toC (Tr c q k) *ᵥ _ = _
  rw [photon_eq, toC_mulVec, Tr_mulVec_ones hq hq2 hg hk]
  funext i
  simp [ones]

/-- **The stand-in.** At a prime `ℓ ∤ 2q` the tower's `T ℓ` acts on vectors Eichler-orthogonal to the photon as the
scalar `2√ℓ`. Proof path: marks which operators of the tower are certificate data (`T 2`, `T q`) and which are not
(`T ℓ`, `ℓ ∤ 2q`). -/
theorem tower_T_standin {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓq : ℓ ≠ q) (w : Fin n → ℂ)
    (hw : RH.BrandtTower.eip (tower hq hq2 hg r hr).weight (RH.BrandtTower.photon n) w = 0) :
    (tower hq hq2 hg r hr).T ℓ *ᵥ w = ((2 * Real.sqrt ℓ : ℝ) : ℂ) • w := by
  show toC (Tr c q ℓ) *ᵥ w = _
  have hsum : ∑ j, w j * (mR c j : ℂ) = 0 := by
    have h := hw
    simp only [tower_weight, RH.BrandtTower.eip, RH.BrandtTower.photon, inv_inv, map_one, one_mul] at h
    exact h
  have hP : toC (Pm c) *ᵥ w = 0 := by
    ext i
    simp only [Matrix.mulVec, dotProduct, toC_apply, Pm, Matrix.of_apply, Pi.zero_apply]
    have e : ∑ j, ((mR c j / sR c : ℝ) : ℂ) * w j = ((sR c : ℂ))⁻¹ * ∑ j, w j * (mR c j : ℂ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by push_cast; ring
    rw [e, hsum, mul_zero]
  have hQ : toC (Qm c) *ᵥ w = w := by
    rw [Qm, map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, hP, sub_zero]
  rw [Tr_prime hℓ hℓ2 hℓq, S, map_add, toC_smul, toC_smul, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, hP, hQ, smul_zero, zero_add, g_prime hℓ]

end Spec

/-! ### Level 13: the whole Brandt module -/

/-- **The level-13 tower** of the sealed certificate `c13` (dimension `1`, `B₂(13) = [3]`, mass `6`). Proof path: an
inhabitant of `RH.BrandtTower 13` all of whose Hecke operators are determined (`tower13_T`). -/
def tower13 : RH.BrandtTower 13 :=
  tower (c := c13) (by norm_num) (by norm_num) good13 r13 ram13

/-- **At level 13 every `T k` is `σ₁` of the part of `k` prime to `13`**, times the `1 × 1` identity. Proof path: the
inhabitant at 13 is determined at every `k`; its cusp space is zero, so the stand-in does not enter. -/
theorem tower13_T (k : ℕ) : tower13.T k = ((sig (ordCompl[13] k) : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
  show toC (Tr c13 13 k) = _
  ext i j
  fin_cases i; fin_cases j
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Tr_zero, sig]
  · have h := congrFun (Tr_mulVec_ones (c := c13) (q := 13) (by norm_num) (by norm_num) good13 hk.ne') 0
    simp only [Matrix.mulVec, dotProduct, ones, mul_one, Fin.sum_univ_one, Pi.smul_apply, smul_eq_mul] at h
    simp [toC_apply, h]

/-- At level 13 a vector Eichler-orthogonal to the photon vanishes. Proof path: the mass gap at 13 has no massive
state to act on. -/
theorem tower13_cusp_zero (w : Fin 1 → ℂ)
    (hw : RH.BrandtTower.eip tower13.weight (RH.BrandtTower.photon 1) w = 0) : w = 0 := by
  obtain ⟨hx, hy⟩ := cusp_re_im (c := c13) w hw
  simp only [Fin.sum_univ_one] at hx hy
  have hm := mR_pos good13 (0 : Fin 1)
  funext i
  fin_cases i
  apply Complex.ext
  · exact (mul_eq_zero.mp hx).resolve_left hm.ne'
  · exact (mul_eq_zero.mp hy).resolve_left hm.ne'

end RH.CertTower

#print axioms RH.CertTower.ram_two_real
#print axioms RH.CertTower.eip_toC
#print axioms RH.CertTower.tower
#print axioms RH.CertTower.tower_T_two
#print axioms RH.CertTower.tower_T_two_pow
#print axioms RH.CertTower.tower_T_level
#print axioms RH.CertTower.tower_T_photon
#print axioms RH.CertTower.tower_T_standin
#print axioms RH.CertTower.tower13
#print axioms RH.CertTower.tower13_T
#print axioms RH.CertTower.tower13_cusp_zero
