-- VENDORED from intake/raw/plans_2026-10-31/thermo_47/Tower.lean@029fda21 (whole file; commit 029fda21, lemmas on the sealed BrandtTower): the module laid out at Gate A as Plans.Oct31.ThermoTower, minus the
-- declarations frozen in ['Def_RH_Lattice_ThermoTower'], namespaces {'RH.Plans.GoldenDigamma': 'RH.GoldenDigamma', 'RH.Plans.Hammer.WeilCohnElkies': 'RH.Hammer.WeilCohnElkies'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit40. Do not edit; regenerate.
import Mathlib
import Definitions.Def_RH_BrandtTower_Tower
import Definitions.Def_RH_Lattice_ThermoTower

/-!
# thermo_47 / Tower: the connection test against the sealed Brandt tower

Question: is the Chebyshev-doubling orbit `3 → 7 → 47 → 2207` of the thermal-47 material an eigenvalue sequence of the
repo's operator (`RH.BrandtTower`: `T_rec`, `photon_eigen`, Eichler self-adjointness, Ramanujan on the cusp space)?

Part A (abstract): the Hecke chain `U` (`U_{k+2} = a U_{k+1} − n U_k`) and its power sums `P` (`P_e = αᵉ + βᵉ`);
`P_e P_e = P_{2e} + 2 nᵉ`. Part B: transport to `RH.BrandtTower` through `T_rec`. Part C: photon eigenvalues and the
comparison with the orbit.
-/

namespace Thermo47

open Polynomial Matrix

/-! ## Part A. The Hecke chain and its power sums, in any commutative ring -/

section Abstract
variable {R : Type*} [CommRing R]







theorem Uc_rec_vendored (a n : R) (m : ℕ) : Uc a n (m + 2) = a * Uc a n (m + 1) - n * Uc a n m := rfl
theorem Pc_rec_vendored (a n : R) (m : ℕ) : Pc a n (m + 2) = a * Pc a n (m + 1) - n * Pc a n m := rfl

/-- `P_{k+2} = U_{k+2} − n U_k` : the power sum is the Hecke chain minus `n` times itself two steps back. -/
theorem Pc_eq_Uc_vendored (a n : R) (k : ℕ) : Pc a n (k + 2) = Uc a n (k + 2) - n * Uc a n k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Pc, Uc]; ring
  | one => simp [Pc, Uc]; ring
  | more k h1 h2 =>
    have h2' : Pc a n (k + 3) = Uc a n (k + 3) - n * Uc a n (k + 1) := h2
    rw [show k + 2 + 2 = (k + 2) + 2 from rfl, Pc_rec_vendored a n (k + 2), Uc_rec_vendored a n (k + 2)]
    have e1 : Pc a n (k + 2 + 1) = Pc a n (k + 3) := rfl
    have e2 : Uc a n (k + 2 + 1) = Uc a n (k + 3) := rfl
    rw [e1, e2, h2', h1]
    have e3 : Uc a n (k + 3) = a * Uc a n (k + 2) - n * Uc a n (k + 1) := rfl
    rw [e3]
    have e4 : Uc a n (k + 2) = a * Uc a n (k + 1) - n * Uc a n k := rfl
    rw [e4]
    ring

/-- Product formula `P_j P_{j+k} = P_{2j+k} + nʲ P_k`. -/
theorem Pc_prod_vendored (a n : R) : ∀ j k : ℕ, Pc a n j * Pc a n (j + k) = Pc a n (2 * j + k) + n ^ j * Pc a n k := by
  intro j
  induction j using Nat.twoStepInduction with
  | zero => intro k; simp [Pc]; ring
  | one =>
    intro k
    have h : Pc a n (2 * 1 + k) = a * Pc a n (k + 1) - n * Pc a n k := by
      rw [show 2 * 1 + k = k + 2 by omega]; rfl
    rw [h, show 1 + k = k + 1 by omega]
    simp [Pc]
  | more j h1 h2 =>
    intro k
    have A := h2 (k + 1)
    have B := h1 (k + 2)
    rw [show j + 1 + (k + 1) = j + 2 + k by omega, show 2 * (j + 1) + (k + 1) = 2 * j + k + 3 by omega] at A
    rw [show j + (k + 2) = j + 2 + k by omega, show 2 * j + (k + 2) = 2 * j + k + 2 by omega] at B
    rw [Pc_rec_vendored a n j, show 2 * (j + 2) + k = (2 * j + k + 2) + 2 by omega, Pc_rec_vendored a n (2 * j + k + 2)]
    have C : Pc a n (2 * j + k + 2 + 1) = Pc a n (2 * j + k + 3) := rfl
    rw [C]
    have D : Pc a n (k + 2) = a * Pc a n (k + 1) - n * Pc a n k := rfl
    have E : (a * Pc a n (j + 1) - n * Pc a n j) * Pc a n (j + 2 + k)
        = a * (Pc a n (j + 1) * Pc a n (j + 2 + k)) - n * (Pc a n j * Pc a n (j + 2 + k)) := by ring
    rw [E, A, B, D]
    ring

/-- **The doubling identity** `P_e² = P_{2e} + 2 nᵉ`. -/
theorem Pc_sq_vendored (a n : R) (e : ℕ) : Pc a n e * Pc a n e = Pc a n (2 * e) + 2 * n ^ e := by
  have := Pc_prod_vendored a n e 0
  simp [Pc] at this
  linear_combination this

/-- Ring homomorphisms commute with the power-sum chain. -/
theorem map_Pc_vendored {S : Type*} [CommRing S] (f : R →+* S) (a n : R) (e : ℕ) :
    f (Pc a n e) = Pc (f a) (f n) e := by
  induction e using Nat.twoStepInduction with
  | zero => simp [Pc, map_ofNat]
  | one => simp [Pc]
  | more e h1 h2 => rw [Pc_rec_vendored, Pc_rec_vendored, map_sub, map_mul, map_mul, h1, h2]

/-- In any commutative ring, with `a = n + 1` the power sums are `P_e = nᵉ + 1` (roots `n` and `1`). -/
theorem Pc_photon_vendored (n : R) (e : ℕ) : Pc (n + 1) n e = n ^ e + 1 := by
  induction e using Nat.twoStepInduction with
  | zero => simp [Pc]; ring
  | one => simp [Pc]
  | more e h1 h2 => rw [Pc_rec_vendored, h1, h2]; ring

end Abstract

/-! ## Part B. Transport to the sealed Brandt tower -/

section Tower
variable {p : ℕ} (B : RH.BrandtTower p)

/-- `T(ℓ^k)` is the Hecke chain evaluated at the matrix `T ℓ`. -/
theorem T_pow_eq_aeval_vendored {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p) (k : ℕ) :
    B.T (ℓ ^ k) = aeval (B.T ℓ) (Uc (X : ℂ[X]) (C (ℓ : ℂ)) k) := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Uc, B.T_one]
  | one => simp [Uc]
  | more k h1 h2 =>
    have hr := B.T_rec ℓ k hℓ hp
    rw [hr, Uc_rec_vendored, h1, h2]
    simp [map_sub, map_mul, Algebra.smul_def]




/-- For `e ≥ 2`: `P_e = T(ℓ^e) − ℓ T(ℓ^{e−2})`. -/
theorem Pop_eq_vendored {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p) (k : ℕ) :
    Pop B ℓ (k + 2) = B.T (ℓ ^ (k + 2)) - (ℓ : ℂ) • B.T (ℓ ^ k) := by
  unfold Pop
  rw [Pc_eq_Uc_vendored, T_pow_eq_aeval_vendored B hℓ hp, T_pow_eq_aeval_vendored B hℓ hp]
  simp [map_sub, map_mul, Algebra.smul_def]

/-- **Operator doubling.** `P_e(ℓ)² = P_{2e}(ℓ) + 2 ℓᵉ`, a matrix identity in the tower. For `e ≥ 2`:
`(T(ℓ^e) − ℓ T(ℓ^{e−2}))² = T(ℓ^{2e}) − ℓ T(ℓ^{2e−2}) + 2 ℓᵉ`. -/
theorem Pop_sq_vendored (ℓ e : ℕ) :
    Pop B ℓ e * Pop B ℓ e = Pop B ℓ (2 * e) + (2 * (ℓ : ℂ) ^ e) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) := by
  unfold Pop
  rw [← map_mul, Pc_sq_vendored]
  simp [map_add, map_mul, map_pow, Algebra.smul_def, map_ofNat]

/-- `T(ℓ)² = T(ℓ²) + ℓ`, i.e. `T(ℓ²) − 1 = T(ℓ)² − (ℓ+1)`; normalised by `ℓ`:
`(T(ℓ²) − 1)/ℓ = (T ℓ/√ℓ)² − (1 + 1/ℓ)`. -/
theorem T_sq_vendored {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p) :
    B.T ℓ * B.T ℓ = B.T (ℓ ^ 2) + (ℓ : ℂ) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) := by
  have h := B.T_rec ℓ 0 hℓ hp
  simp only [zero_add, pow_zero, pow_one, B.T_one] at h
  have h' : B.T (ℓ ^ 2) = B.T ℓ * B.T ℓ - ((ℓ : ℝ) : ℂ) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) := h
  rw [h']; simp

/-! ## Part C. Photon eigenvalues -/

theorem aeval_mulVec_eigen_vendored {M : Matrix (Fin B.H) (Fin B.H) ℂ} {v : Fin B.H → ℂ} {c : ℂ}
    (h : M.mulVec v = c • v) (f : ℂ[X]) : (aeval M f).mulVec v = (f.eval c) • v := by
  induction f using Polynomial.induction_on with
  | C a =>
    simp only [aeval_C, eval_C, Algebra.algebraMap_eq_smul_one]
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, mul_comm]
  | add f g hf hg => simp [map_add, Matrix.add_mulVec, hf, hg, add_smul]
  | monomial n a ih =>
    have : aeval M (C a * X ^ (n + 1)) = aeval M (C a * X ^ n) * M := by
      simp [pow_succ, mul_assoc, map_mul]
    rw [this, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih]
    simp [pow_succ, smul_smul]; ring_nf


/-! ### Photon eigenvalues of the power-sum operators -/

theorem sigma_prime_vendored (ℓ : ℕ) (hℓ : ℓ.Prime) : ArithmeticFunction.sigma 1 ℓ = ℓ + 1 := by
  have := ArithmeticFunction.sigma_one_apply_prime_pow (p := ℓ) (i := 1) hℓ
  simpa [Finset.sum_range_succ, add_comm] using this

/-- **The photon is an eigenvector of every power-sum operator, with eigenvalue `ℓᵉ + 1`.** -/
theorem Pop_photon_vendored {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p) (e : ℕ) :
    (Pop B ℓ e).mulVec (RH.BrandtTower.photon B.H) = ((ℓ : ℂ) ^ e + 1) • RH.BrandtTower.photon B.H := by
  have h1 : (B.T ℓ).mulVec (RH.BrandtTower.photon B.H) = ((ℓ : ℂ) + 1) • RH.BrandtTower.photon B.H := by
    have := B.photon_eigen ℓ hp
    rw [sigma_prime_vendored ℓ hℓ] at this
    simpa using this
  unfold Pop
  rw [aeval_mulVec_eigen_vendored B h1]
  congr 1
  have hm := map_Pc_vendored (Polynomial.evalRingHom ((ℓ : ℂ) + 1)) (X : ℂ[X]) (C (ℓ : ℂ)) e
  simp only [Polynomial.coe_evalRingHom, eval_X, eval_C] at hm
  rw [hm, Pc_photon_vendored]

/-- Consistency with `photon_eigen` for `T(ℓ^k)`: `σ₁(ℓ^{k+2}) = (ℓ+1) σ₁(ℓ^{k+1}) − ℓ σ₁(ℓ^k)`. -/
theorem sigma_rec_vendored (ℓ k : ℕ) (hℓ : ℓ.Prime) :
    ArithmeticFunction.sigma 1 (ℓ ^ (k + 2)) + ℓ * ArithmeticFunction.sigma 1 (ℓ ^ k)
      = (ℓ + 1) * ArithmeticFunction.sigma 1 (ℓ ^ (k + 1)) := by
  simp only [ArithmeticFunction.sigma_one_apply_prime_pow hℓ, Finset.sum_range_succ]
  push_cast
  ring_nf

end Tower


/-! ## Part D. The comparison with `3 → 7 → 47 → 2207` -/

section Compare




/-- `σ₁(2^e) = 2^{e+1} − 1`, the photon eigenvalue of `T(2^e)`. -/
theorem sigma_two_pow_vendored (e : ℕ) : ArithmeticFunction.sigma 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih => rw [Finset.sum_range_succ]; rw [pow_succ] at *; omega




theorem sigTwo_values_vendored : sigTwo 0 = 3 ∧ sigTwo 1 = 7 ∧ sigTwo 2 = 31 ∧ sigTwo 3 = 511 ∧ sigTwo 4 = 131071 := by
  have h : ∀ k, sigTwo k + 1 = 2 ^ (2 ^ k + 1) := fun k => sigma_two_pow_vendored _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := h 0; norm_num at this; omega
  · have := h 1; norm_num at this; omega
  · have := h 2; norm_num at this; omega
  · have := h 3; norm_num at this; omega
  · have := h 4; norm_num at this; omega

theorem orb_values_vendored : orb 0 = 3 ∧ orb 1 = 7 ∧ orb 2 = 47 ∧ orb 3 = 2207 := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **Where they agree and where they diverge.** Agree at `k = 0, 1` (`3`, `7`); diverge from `k = 2`
(`σ₁(16) = 31` against `47`; `σ₁(256) = 511` against `2207`). -/
theorem agree_diverge_vendored :
    (sigTwo 0 : ℤ) = orb 0 ∧ (sigTwo 1 : ℤ) = orb 1 ∧ (sigTwo 2 : ℤ) ≠ orb 2 ∧ (sigTwo 3 : ℤ) ≠ orb 3 := by
  obtain ⟨a, b, c, d, -⟩ := sigTwo_values_vendored
  obtain ⟨a', b', c', d'⟩ := orb_values_vendored
  refine ⟨by rw [a, a']; rfl, by rw [b, b']; rfl, by rw [c, c']; decide, by rw [d, d']; decide⟩

/-- The `λ ↦ λ² − 2` map applied to the photon eigenvalues does not reproduce them: `7² − 2 = 47 ≠ 31`. -/
theorem chebyshev_step_fails_vendored : (sigTwo 1 : ℤ) ^ 2 - 2 ≠ sigTwo 2 := by
  obtain ⟨-, b, c, -⟩ := sigTwo_values_vendored
  rw [b, c]; decide

/-- The recursion the photon eigenvalues actually obey: `2 σ₁(2^{2^{k+1}}) + 2 = (σ₁(2^{2^k}) + 1)²`. -/
theorem sigTwo_step_vendored (k : ℕ) : 2 * (sigTwo (k + 1) + 1) = (sigTwo k + 1) ^ 2 := by
  have h1 : sigTwo (k + 1) + 1 = 2 ^ (2 ^ (k + 1) + 1) := sigma_two_pow_vendored _
  have h0 : sigTwo k + 1 = 2 ^ (2 ^ k + 1) := sigma_two_pow_vendored _
  rw [h1, h0, ← pow_mul, ← pow_succ']
  congr 1
  rw [pow_succ]; ring




theorem fermat_values_vendored : fermatTwo 0 = 3 ∧ fermatTwo 1 = 5 ∧ fermatTwo 2 = 17 ∧ fermatTwo 3 = 257 ∧ fermatTwo 4 = 65537 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [fermatTwo]

/-- The operator-level doubling in photon eigenvalues: `F_{k+1} = F_k² − 2·2^{2^k}` (i.e. `P_e² − 2ℓᵉ`). -/
theorem fermat_step_vendored (k : ℕ) : (fermatTwo (k + 1) : ℤ) = (fermatTwo k) ^ 2 - 2 * 2 ^ (2 ^ k) := by
  unfold fermatTwo
  push_cast
  rw [pow_succ 2 k, pow_mul]
  ring

/-- `47` is not a value of `σ₁` at all, hence not a photon eigenvalue of any `T(n)`. -/
theorem forty_seven_not_sigma_vendored (n : ℕ) : ArithmeticFunction.sigma 1 n ≠ 47 := by
  rw [ArithmeticFunction.sigma_one_apply]
  by_cases hn : n ≤ 46
  · revert n; decide
  · intro h
    have hn' : 47 ≤ n := by omega
    have hmem : ({1, n} : Finset ℕ) ⊆ n.divisors := by
      intro d hd
      simp at hd
      rcases hd with rfl | rfl <;> simp <;> omega
    have := Finset.sum_le_sum_of_subset hmem (f := fun d => d)
    rw [Finset.sum_pair (by omega)] at this
    omega

/-- Rayleigh gap in the tower. For a vector orthogonal to the photon, the form of `T ℓ` is below the photon value
`ℓ+1` by at least `(√ℓ − 1)²` times the norm: the Deligne gap, restated from the `ramanujan` field. -/
theorem cusp_gap_vendored {p : ℕ} (B : RH.BrandtTower p) {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : Nat.Coprime ℓ p)
    (w : Fin B.H → ℂ) (hw : RH.BrandtTower.eip B.weight (RH.BrandtTower.photon B.H) w = 0) :
    (RH.BrandtTower.eip B.weight w (B.T ℓ *ᵥ w)).re + (Real.sqrt ℓ - 1) ^ 2 * (RH.BrandtTower.eip B.weight w w).re
      ≤ ((ℓ : ℝ) + 1) * (RH.BrandtTower.eip B.weight w w).re := by
  have h := B.ramanujan ℓ hℓ hp w hw
  have h1 := (Complex.re_le_norm (RH.BrandtTower.eip B.weight w (B.T ℓ *ᵥ w)))
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ℓ)
  have key : (ℓ : ℝ) + 1 = (Real.sqrt ℓ - 1) ^ 2 + 2 * Real.sqrt ℓ := by nlinarith [hs]
  rw [key]
  nlinarith [h, h1]

end Compare

end Thermo47
