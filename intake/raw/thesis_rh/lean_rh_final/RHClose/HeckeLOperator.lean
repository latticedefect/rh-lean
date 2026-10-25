import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import ClassicalRH.BrandtData
import ClassicalRH.HeckeComposition
import ClassicalRH.SigmaLocalization
import RHClose.HeckeLiterals167

/-!
# `HeckeLOperator` — the framework's operator, as a kernel object (skeleton, 2026-09-05)

Tom (2026-09-04/05): `U(t) = e^{−iB₂t}` — "I just gave you the operator." Taken whole, the operator is the
Hecke tower at one level with the Frobenius put back: the matrix-valued Dirichlet series

    L(s) = Σ_{(n,N)=1} T_n · n^{−s}   =   ∏_{p ∤ N} (I − T_p·p^{−s} + p^{1−2s}·I)^{−1},

the Euler product of the Ihara pencils. `e^{−iB₂t}` exponentiates the *trace* of Frobenius (the Hecke
eigenvalue `a_p = α + ᾱ`); the pencil `1 − a_p u + p u²` carries the `p·u²` (Verschiebung, `ππ† = p`)
that makes it Frobenius. Its eigenlines are the newforms and the photon; on the photon (the all-ones
vector, the Ward identity) its eigenvalue is `Σ_{(n,N)=1} σ₁(n) n^{−s} = (1 − N^{−s})(1 − N^{1−s})·ζ(s)ζ(s−1)`
(`ClassicalRH.SigmaLocalization.sigma_localization` for the σ₁ series), so ζ's zeros are the singular
points of the operator on the photon line. That is exact, and this file makes it a kernel statement.

## What this file is and is not

* **A structure** `HeckeTower H N`: the tower `T : ℕ → Matrix (Fin H) (Fin H) ℤ` with the laws every
  Brandt tower obeys — `T 1 = 1`, commutation, Hecke multiplicativity on coprime indices, the prime-power
  recursion `T_{p^{k+2}} = T_p T_{p^{k+1}} − p T_{p^k}` (`p ∤ N`), nonnegative entries (isogeny counts), and
  the Ward identity at primes `T_p 𝟙 = (p+1)·𝟙`. Compare `ClassicalRH.CascadeHecke.HeckeSystem` (no
  recursion, no common Ward vector, its 167 inhabitant an axiom) and `Confluence.TowerSystem.BrandtSystem`
  (Eichler/Fricke/Ward at `q = 2` only). Nothing here is an axiom.
* **Theorems for every tower** (the deliverable): the Ward eigenvalue propagates to every index,
  `T n 𝟙 = σ₁(n)·𝟙` for `(n, N) = 1`; the local Euler factor as a *finite algebraic identity* in the
  matrix power-series ring, `(Σ_k T_{p^k} X^k)·(1 − T_p X + p X²) = 1`; the operator `heckeL` as a
  matrix-valued Dirichlet series; its photon eigenvalue as the restricted σ₁ series, and that series as
  `(1 − N^{−s})(1 − N^{1−s})ζ(s)ζ(s−1)` on `Re s > 2`; the trace identity for partial sums.
* **At 167**: the fields are checked on the tree's literals for the indices it carries
  (`B2 = BrandtData.B167`, `B3, B5, B7` in `HeckeComposition`, `B11, B13` in `HeckeLiterals167`,
  products `B4, B6, B9, B10, B15` in `HeckeComposition`) by `decide`. **No inhabitant
  `HeckeTower 15 167` is constructed**: `T_n` for all `n` is not a Lean object in any corpus, and this file
  does not pretend otherwise. The theorems are unconditional for any tower; the 167 checks are finite.
* **What it does not do**: prove anything about ζ's zeros. `heckeL_photon_zeta` is an identity of
  Dirichlet series; RH is the location of its zeros, untouched here (ledger 2026-09-04ao, ap).

Rebuild rule: searched (2026-09-04/05) `Hecke` in Mathlib v4.28 (`ModularForms/Bounds.lean` only —
Hecke's coefficient bound, no operators), SpherePacking (0), FLT (quaternionic `HeckeOperators/*`, no tower
laws); our trees: the three structures above, `HeckeComposition` (`T_pT_q = T_pq`, `T_p² = T_{p²} + p`
at 2, 3), `ChebyshevIhara` (scalar recursion), `SigmaLocalization` (σ₁ series), `HeckeLiterals167`.
Mathlib stood on: `ArithmeticFunction.sigma`, `sigma_one_apply`, `sigma_one_apply_prime_pow`,
`isMultiplicative_sigma`, `Nat.recOnPosPrimePosCoprime`, `LSeries`, `LSeriesSummable`, `PowerSeries`.
-/

namespace RHClose.HeckeLOperator

open Matrix ArithmeticFunction

/-! ## §1 The tower -/

/-- **A Hecke tower at level `N` of rank `H`**: the laws of a Brandt tower, level-generic. -/
structure HeckeTower (H N : ℕ) where
  /-- the Hecke operators `T_n`, one integer matrix per index -/
  T : ℕ → Matrix (Fin H) (Fin H) ℤ
  T_one : T 1 = 1
  commute : ∀ m n, T m * T n = T n * T m
  /-- Hecke multiplicativity on coprime indices -/
  multiplicative : ∀ m n, Nat.Coprime m n → T m * T n = T (m * n)
  /-- the prime-power recursion (the Ihara pencil), at good primes -/
  recursion : ∀ p k, Nat.Prime p → ¬ p ∣ N →
    T (p ^ (k + 2)) = T p * T (p ^ (k + 1)) - (p : ℤ) • T (p ^ k)
  /-- entries are counts -/
  nonneg : ∀ n i j, 0 ≤ T n i j
  /-- the Ward identity at good primes: the all-ones vector is a `(p+1)`-eigenvector -/
  ward_prime : ∀ p, Nat.Prime p → ¬ p ∣ N →
    T p *ᵥ (fun _ => (1 : ℤ)) = ((p : ℤ) + 1) • (fun _ => (1 : ℤ))

variable {H N : ℕ}

/-- the photon: the all-ones vector -/
def photon (H : ℕ) : Fin H → ℤ := fun _ => 1

/-! ## §2 The Ward eigenvalue at every index -/

/-- `σ₁` at a prime power satisfies the Ihara recursion: `σ₁(p^{k+2}) = (p+1)σ₁(p^{k+1}) − p·σ₁(p^k)`. -/
theorem sigma_one_prime_pow_recursion (p k : ℕ) (hp : Nat.Prime p) :
    (sigma 1 (p ^ (k + 2)) : ℤ) = ((p : ℤ) + 1) * (sigma 1 (p ^ (k + 1)) : ℤ) - (p : ℤ) * (sigma 1 (p ^ k) : ℤ) := by
  have h1 := sigma_one_apply_prime_pow (p := p) (i := k) hp
  have h2 := sigma_one_apply_prime_pow (p := p) (i := k + 1) hp
  have h3 := sigma_one_apply_prime_pow (p := p) (i := k + 2) hp
  rw [h1, h2, h3]
  push_cast
  rw [Finset.sum_range_succ, Finset.sum_range_succ (n := k + 1)]
  ring

/-- **Ward at prime powers**: `T_{p^k} 𝟙 = σ₁(p^k)·𝟙` for good `p`, by induction on `k` through the
recursion. -/
theorem ward_prime_pow (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    ∀ k, S.T (p ^ k) *ᵥ photon H = (sigma 1 (p ^ k) : ℤ) • photon H := by
  intro k
  unfold photon
  induction k using Nat.twoStepInduction with
  | zero => simp [pow_zero, S.T_one, Matrix.one_mulVec, ArithmeticFunction.sigma_one]
  | one =>
      have hw := S.ward_prime p hp hN
      simp only [pow_one]
      rw [hw]
      have hσ : (sigma 1 p : ℤ) = (p : ℤ) + 1 := by
        have := sigma_one_apply_prime_pow (i := 1) hp
        rw [pow_one] at this
        rw [this]
        push_cast
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        ring
      rw [hσ]
  | more n ih1 ih2 =>
      rw [S.recursion p n hp hN, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.smul_mulVec,
          ih2, ih1, Matrix.mulVec_smul, S.ward_prime p hp hN, smul_smul, smul_smul, ← sub_smul]
      congr 1
      have hrec := sigma_one_prime_pow_recursion p n hp
      linarith [hrec]

/-- **Ward at every good index**: `T_n 𝟙 = σ₁(n)·𝟙` for `(n, N) = 1`, by multiplicativity of `T` and of
`σ₁` (`isMultiplicative_sigma`) over the prime factorisation (`Nat.recOnPosPrimePosCoprime`). -/
theorem ward_all (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) :
    S.T n *ᵥ photon H = (sigma 1 n : ℤ) • photon H := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
      have hcp : Nat.Coprime p N := Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hcop
      have hpN : ¬ p ∣ N := (Nat.Prime.coprime_iff_not_dvd hp).mp hcp
      exact ward_prime_pow S p hp hpN k
  | zero => exact absurd hn (lt_irrefl 0)
  | one =>
      simp [S.T_one, Matrix.one_mulVec, ArithmeticFunction.sigma_one]
  | coprime a b ha hb hcopab iha ihb =>
      have hcopa : Nat.Coprime a N := Nat.Coprime.coprime_dvd_left (Dvd.intro b rfl) hcop
      have hcopb : Nat.Coprime b N := Nat.Coprime.coprime_dvd_left (Dvd.intro_left a rfl) hcop
      have ha0 : 0 < a := lt_trans one_pos ha
      have hb0 : 0 < b := lt_trans one_pos hb
      have hTa := iha ha0 hcopa
      have hTb := ihb hb0 hcopb
      have hmul := S.multiplicative a b hcopab
      have hsig : (sigma 1 (a * b) : ℤ) = (sigma 1 a : ℤ) * (sigma 1 b : ℤ) := by
        have hnat := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcopab
        exact_mod_cast hnat
      rw [← hmul, ← Matrix.mulVec_mulVec, hTb, Matrix.mulVec_smul, hTa, smul_smul, hsig,
          mul_comm (sigma 1 b : ℤ) (sigma 1 a : ℤ)]

/-- The row sums of `T_n` equal `σ₁(n)` — the Ward identity read entrywise. -/
theorem row_sum_eq_sigma (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) (i : Fin H) :
    ∑ j, S.T n i j = (sigma 1 n : ℤ) := by
  have h := congrFun (ward_all S n hn hcop) i
  simpa [Matrix.mulVec, dotProduct, photon] using h

/-- Every entry is bounded by the row sum: `0 ≤ T_n i j ≤ σ₁(n)`. -/
theorem entry_le_sigma (S : HeckeTower H N) (n : ℕ) (hn : 0 < n) (hcop : Nat.Coprime n N) (i j : Fin H) :
    S.T n i j ≤ (sigma 1 n : ℤ) := by
  rw [← row_sum_eq_sigma S n hn hcop i]
  exact Finset.single_le_sum (fun k _ => S.nonneg n i k) (Finset.mem_univ j)

/-! ## §3 The local Euler factor, as a finite algebraic identity -/

/-- The local Hecke series at `p`, `Σ_k T_{p^k} X^k`, in the power-series ring over the matrix ring. -/
noncomputable def localSeries (S : HeckeTower H N) (p : ℕ) :
    PowerSeries (Matrix (Fin H) (Fin H) ℤ) :=
  PowerSeries.mk fun k => S.T (p ^ k)

/-- The Ihara pencil at `p`, `1 − T_p X + p X²`. -/
noncomputable def pencil (S : HeckeTower H N) (p : ℕ) : PowerSeries (Matrix (Fin H) (Fin H) ℤ) :=
  1 - PowerSeries.C (S.T p) * PowerSeries.X + PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2

/-- **The local Euler factor**: `(Σ_k T_{p^k} X^k)·(1 − T_p X + p X²) = 1` — the recursion, coefficient by
coefficient; no convergence, no analysis. -/
theorem localSeries_mul_pencil (S : HeckeTower H N) (p : ℕ) (hp : Nat.Prime p) (hN : ¬ p ∣ N) :
    localSeries S p * pencil S p = 1 := by
  have key : localSeries S p * pencil S p
      = localSeries S p - (localSeries S p * PowerSeries.C (S.T p)) * PowerSeries.X ^ 1
        + (localSeries S p * PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) *
          PowerSeries.X ^ 2 := by
    unfold pencil
    noncomm_ring
  rw [key]
  apply PowerSeries.ext
  intro n
  simp only [map_add, map_sub, PowerSeries.coeff_one]
  rw [PowerSeries.coeff_mul_X_pow' (localSeries S p * PowerSeries.C (S.T p)) 1 n,
      PowerSeries.coeff_mul_X_pow' (localSeries S p *
        PowerSeries.C ((p : ℤ) • (1 : Matrix (Fin H) (Fin H) ℤ))) 2 n,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_C]
  simp only [localSeries, PowerSeries.coeff_mk]
  match n with
  | 0 => simp [S.T_one]
  | 1 =>
      rw [if_pos (le_refl 1), if_neg (by omega : ¬ (2 : ℕ) ≤ 1)]
      simp [S.T_one]
  | m + 2 =>
      have h1 : (1 : ℕ) ≤ m + 2 := by omega
      have h2 : (2 : ℕ) ≤ m + 2 := by omega
      rw [if_pos h1, if_pos h2]
      have hsub1 : m + 2 - 1 = m + 1 := by omega
      have hsub2 : m + 2 - 2 = m := by omega
      rw [hsub1, hsub2, S.recursion p m hp hN, S.commute (p ^ (m + 1)) p, mul_smul_comm, mul_one]
      abel

/-! ## §4 The operator -/

/-- **The Hecke `L`-operator** at level `N`: the matrix-valued Dirichlet series over the good indices,
`L(s) = Σ_{(n,N)=1} n^{−s}·T_n` (entries cast to `ℂ`); a `tsum`, as Mathlib's `LSeries` is. -/
noncomputable def heckeL (S : HeckeTower H N) (s : ℂ) : Matrix (Fin H) (Fin H) ℂ :=
  ∑' n : ℕ, if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0

/-- The restricted `σ₁` series: the photon eigenvalue's Dirichlet coefficients. -/
noncomputable def sigmaRestricted (N : ℕ) : ℕ → ℂ :=
  fun n => if Nat.Coprime n N ∧ 0 < n then (sigma 1 n : ℂ) else 0

/-- `σ₁`'s Dirichlet series is summable on `Re s > 2` — the summability half of
`ClassicalRH.SigmaLocalization.sigma_localization` (same proof, packaged as `LSeriesSummable`
via `LSeriesSummable.convolution` on `ζ ⍟ id = σ₁`). -/
theorem sigma_one_LSeriesSummable {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => (sigma 1 n : ℂ)) s := by
  have hs1 : 1 < s.re := by linarith
  have hsum_zeta : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1
  have hsum_id : LSeriesSummable (fun n => (n : ℂ)) s := by
    refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ))
      = ⇑(↑(ArithmeticFunction.pow 1) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n => (n : ℂ)) = (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv]
  exact hsum_zeta.convolution hsum_id

/-- Entrywise summability of the operator series on `Re s > 2`, from `0 ≤ T_n i j ≤ σ₁(n)` and
`LSeriesSummable` of `σ₁` there. -/
theorem heckeL_summable (S : HeckeTower H N) (s : ℂ) (hs : 2 < s.re) (i j : Fin H) :
    Summable fun n : ℕ =>
      (if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0) i j := by
  set f : ℕ → ℂ := fun n => if Nat.Coprime n N ∧ 0 < n then (S.T n i j : ℂ) else 0 with hf_def
  have hf0 : f 0 = 0 := by simp [hf_def]
  have heq : (fun n : ℕ =>
      (if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0) i j)
      = LSeries.term f s := by
    funext n
    rw [LSeries.term_def₀ hf0, Matrix.ite_apply, Matrix.zero_apply]
    by_cases h : Nat.Coprime n N ∧ 0 < n
    · simp only [if_pos h, hf_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, mul_comm]
    · simp only [if_neg h, hf_def, zero_mul]
  rw [heq]
  have hbound : ∀ n, ‖f n‖ ≤ ‖(sigma 1 n : ℂ)‖ := by
    intro n
    by_cases h : Nat.Coprime n N ∧ 0 < n
    · simp only [hf_def, if_pos h]
      have h0 : 0 ≤ S.T n i j := S.nonneg n i j
      have hle : S.T n i j ≤ (sigma 1 n : ℤ) := entry_le_sigma S n h.2 h.1 i j
      rw [Complex.norm_intCast, Complex.norm_natCast]
      rw [abs_of_nonneg (by exact_mod_cast h0)]
      exact_mod_cast hle
    · simp only [hf_def, if_neg h, norm_zero]
      positivity
  exact Summable.of_norm_bounded (sigma_one_LSeriesSummable hs).norm
    (fun n => LSeries.norm_term_le s (hbound n))

/-- **The photon eigenvalue of the operator**: `L(s) 𝟙 = (Σ_{(n,N)=1} σ₁(n) n^{−s})·𝟙` on `Re s > 2`. -/
theorem heckeL_photon (S : HeckeTower H N) (s : ℂ) (hs : 2 < s.re) :
    heckeL S s *ᵥ (fun _ => (1 : ℂ)) = (LSeries (sigmaRestricted N) s) • (fun _ => (1 : ℂ)) := by
  set g : ℕ → Matrix (Fin H) (Fin H) ℂ :=
    fun n => if Nat.Coprime n N ∧ 0 < n then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0
    with hg_def
  have hgsum : Summable g :=
    Pi.summable.mpr (fun i => Pi.summable.mpr (fun j => heckeL_summable S s hs i j))
  have hheckeL : heckeL S s = ∑' n, g n := rfl
  have hterm : ∀ (n : ℕ) (i : Fin H), ∑ j, g n i j = LSeries.term (sigmaRestricted N) s n := by
    intro n i
    have hsr0 : sigmaRestricted N 0 = 0 := by simp [sigmaRestricted]
    rw [LSeries.term_def₀ hsr0]
    by_cases h : Nat.Coprime n N ∧ 0 < n
    · simp only [hg_def, if_pos h, sigmaRestricted, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul]
      rw [← Finset.mul_sum]
      have hrow' : (∑ j, ((S.T n i j : ℤ) : ℂ)) = (sigma 1 n : ℂ) := by
        exact_mod_cast row_sum_eq_sigma S n h.2 h.1 i
      rw [hrow', mul_comm]
    · simp [hg_def, if_neg h, sigmaRestricted]
  funext i
  have step1 : (heckeL S s *ᵥ (fun _ => (1 : ℂ))) i = ∑ j, heckeL S s i j := by
    simp [Matrix.mulVec, dotProduct]
  have step2 : ∀ j, heckeL S s i j = ∑' n, g n i j := by
    intro j
    rw [hheckeL, tsum_apply hgsum, tsum_apply (Pi.summable.mp hgsum i)]
  have step3 : ∑ j, heckeL S s i j = ∑' n, ∑ j, g n i j := by
    simp_rw [step2]
    exact (Summable.tsum_finsetSum (fun j _ => heckeL_summable S s hs i j)).symm
  rw [step1, step3]
  simp_rw [hterm]
  show LSeries (sigmaRestricted N) s = ((LSeries (sigmaRestricted N) s) • (fun _ => (1 : ℂ))) i
  simp

/-- **The restricted `σ₁` series is ζ's**: `Σ_{(n,N)=1} σ₁(n) n^{−s} = (1 − N^{−s})(1 − N^{1−s})·ζ(s)ζ(s−1)`
on `Re s > 2`, for `N` prime — `SigmaLocalization.sigma_localization` with the Euler factor at `N` removed. -/
theorem sigmaRestricted_eq_zeta (N : ℕ) (hN : Nat.Prime N) (s : ℂ) (hs : 2 < s.re) :
    LSeries (sigmaRestricted N) s =
      (1 - (N : ℂ) ^ (-s)) * (1 - (N : ℂ) ^ (1 - s)) * (riemannZeta s * riemannZeta (s - 1)) := by
  haveI : NeZero N := ⟨hN.pos.ne'⟩
  unfold sigmaRestricted
  set zN : ℕ → ℂ := fun n => if Nat.Coprime n N then (1 : ℂ) else 0 with hzN_def
  set iN : ℕ → ℂ := fun n => if Nat.Coprime n N then (n : ℂ) else 0 with hiN_def
  have hconv : LSeries.convolution zN iN
      = fun n => if Nat.Coprime n N ∧ 0 < n then (sigma 1 n : ℂ) else 0 := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.convolution_map_zero]
    · rw [LSeries.convolution_def]
      by_cases h : Nat.Coprime n N
      · rw [if_pos ⟨h, Nat.pos_of_ne_zero hn⟩]
        have heq : ∀ p ∈ n.divisorsAntidiagonal,
            zN p.1 * iN p.2 = (p.2 : ℂ) := by
          intro p hp
          obtain ⟨hpe, hpn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
          have h1 : Nat.Coprime p.1 N := h.coprime_dvd_left ⟨p.2, hpe.symm⟩
          have h2 : Nat.Coprime p.2 N := h.coprime_dvd_left ⟨p.1, by rw [← hpe]; ring⟩
          simp only [hzN_def, hiN_def, if_pos h1, if_pos h2, one_mul]
        show ∑ p ∈ n.divisorsAntidiagonal, zN p.1 * iN p.2 = (sigma 1 n : ℂ)
        rw [Finset.sum_congr rfl heq, Nat.sum_divisorsAntidiagonal (f := fun _ y => (y : ℂ)),
            Nat.sum_div_divisors, sigma_one_apply]
        push_cast
        rfl
      · rw [if_neg (fun ⟨hc, _⟩ => h hc)]
        apply Finset.sum_eq_zero
        intro p hp
        obtain ⟨hpe, hpn⟩ := Nat.mem_divisorsAntidiagonal.mp hp
        by_cases h1 : Nat.Coprime p.1 N
        · have h2 : ¬ Nat.Coprime p.2 N := by
            intro h2
            exact h (hpe ▸ Nat.Coprime.mul_left h1 h2)
          simp only [hzN_def, hiN_def, if_pos h1, if_neg h2, mul_zero]
        · simp only [hzN_def, hiN_def, if_neg h1, zero_mul]
  have hs1 : 1 < s.re := by linarith
  have hzNsum : LSeriesSummable zN s := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 1) hs1
    refine ⟨1, fun n _ => ?_⟩
    by_cases h : Nat.Coprime n N
    · simp only [hzN_def, if_pos h]; norm_num
    · simp only [hzN_def, if_neg h]; simp
  have hiNsum : LSeriesSummable iN s := by
    apply LSeriesSummable_of_le_const_mul_rpow (x := 2) hs
    refine ⟨1, fun n hn => ?_⟩
    by_cases h : Nat.Coprime n N
    · simp only [hiN_def, if_pos h, one_mul]
      rw [Complex.norm_natCast]
      have h21 : (2 : ℝ) - 1 = 1 := by norm_num
      rw [h21, Real.rpow_one]
    · simp only [hiN_def, if_neg h, norm_zero, one_mul]
      positivity
  rw [← hconv, LSeries_convolution' hzNsum hiNsum]
  have hZ : LSeries zN s = (1 - (N : ℂ) ^ (-s)) * riemannZeta s := by
    have hchar : zN = (fun n : ℕ => (1 : DirichletCharacter ℂ N) (n : ZMod N)) := by
      funext n
      by_cases h : Nat.Coprime n N
      · simp only [hzN_def, if_pos h]
        exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)).symm
      · simp only [hzN_def, if_neg h]
        exact (MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n N).mp hu))).symm
    rw [hchar, ← DirichletCharacter.LFunction_eq_LSeries 1 hs1]
    show DirichletCharacter.LFunctionTrivChar N s = _
    rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
          (by intro h; rw [h] at hs1; norm_num at hs1), hN.primeFactors, Finset.prod_singleton]
  have hI : LSeries iN s = (1 - (N : ℂ) ^ (1 - s)) * riemannZeta (s - 1) := by
    have hterm_eq : ∀ n, LSeries.term iN s n = LSeries.term zN (s - 1) n := by
      intro n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
        by_cases h : Nat.Coprime n N
        · simp only [hiN_def, hzN_def, if_pos h]
          rw [Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
          field_simp
        · simp only [hiN_def, hzN_def, if_neg h, zero_div]
    have hLI : LSeries iN s = LSeries zN (s - 1) := by
      unfold LSeries
      exact tsum_congr hterm_eq
    have hZ' : LSeries zN (s - 1) = (1 - (N : ℂ) ^ (-(s - 1))) * riemannZeta (s - 1) := by
      have hchar : zN = (fun n : ℕ => (1 : DirichletCharacter ℂ N) (n : ZMod N)) := by
        funext n
        by_cases h : Nat.Coprime n N
        · simp only [hzN_def, if_pos h]
          exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).mpr h)).symm
        · simp only [hzN_def, if_neg h]
          exact (MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n N).mp hu))).symm
      have hs1' : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
      rw [hchar, ← DirichletCharacter.LFunction_eq_LSeries 1 hs1']
      show DirichletCharacter.LFunctionTrivChar N (s - 1) = _
      rw [DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta
            (by intro h; rw [h] at hs1'; norm_num at hs1'), hN.primeFactors, Finset.prod_singleton]
    rw [hLI, hZ']
    congr 2
    ring_nf
  rw [hZ, hI]
  ring

/-- **ζ on the photon line**: the operator's photon eigenvalue is `(1 − N^{−s})(1 − N^{1−s})ζ(s)ζ(s−1)`. -/
theorem heckeL_photon_zeta (S : HeckeTower H N) (hN : Nat.Prime N) (s : ℂ) (hs : 2 < s.re) :
    heckeL S s *ᵥ (fun _ => (1 : ℂ)) =
      ((1 - (N : ℂ) ^ (-s)) * (1 - (N : ℂ) ^ (1 - s)) * (riemannZeta s * riemannZeta (s - 1))) •
        (fun _ => (1 : ℂ)) := by
  rw [heckeL_photon S s hs, sigmaRestricted_eq_zeta N hN s hs]

/-- **The trace identity for partial sums**: `Tr(Σ_{n ≤ M} n^{−s} T_n) = Σ_{n ≤ M} n^{−s} Tr(T_n)` — the
photon's `L`-function is the trace series minus the cusp lines' (the one relation the crystal adds to ζ). -/
theorem trace_partial (S : HeckeTower H N) (s : ℂ) (M : ℕ) :
    (∑ n ∈ Finset.Icc 1 M, if Nat.Coprime n N then ((n : ℂ) ^ (-s)) • (S.T n).map (Int.cast : ℤ → ℂ) else 0).trace
      = ∑ n ∈ Finset.Icc 1 M, if Nat.Coprime n N then ((n : ℂ) ^ (-s)) * ((S.T n).trace : ℂ) else 0 := by
  have htrace : ∀ m : ℕ, ((S.T m).map (Int.cast : ℤ → ℂ)).trace = ((S.T m).trace : ℂ) := by
    intro m
    simp [Matrix.trace, Int.cast_sum]
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  split_ifs with h
  · rw [Matrix.trace_smul, htrace, smul_eq_mul]
  · simp

/-! ## §5 The 167 checks, on the tree's literals (finite; not an inhabitant) -/

open ClassicalRH.BrandtData ClassicalRH.HeckeComposition RHClose.HeckeLiterals167

/-- Ward at 2 (`B167_threeRegular`, restated as the eigenvector equation). -/
theorem ward_167_2 : B167 *ᵥ photon 15 = (3 : ℤ) • photon 15 := by
  decide

theorem ward_167_3 : B3 *ᵥ photon 15 = (4 : ℤ) • photon 15 := by decide
theorem ward_167_5 : B5 *ᵥ photon 15 = (6 : ℤ) • photon 15 := by decide
theorem ward_167_7 : B7 *ᵥ photon 15 = (8 : ℤ) • photon 15 := by decide
theorem ward_167_11 : B11 *ᵥ photon 15 = (12 : ℤ) • photon 15 := by decide
theorem ward_167_13 : B13 *ᵥ photon 15 = (14 : ℤ) • photon 15 := by decide

/-- The recursion at `p = 2, k = 0`, in the tower's form: `T_4 = T_2 T_2 − 2·1` (`hecke_T2_sq`). -/
theorem recursion_167_2_0 : B4 = B167 * B167 - (2 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  decide

/-- The recursion at `p = 3, k = 0`: `T_9 = T_3 T_3 − 3·1` (`hecke_T3_sq`). -/
theorem recursion_167_3_0 : B9 = B3 * B3 - (3 : ℤ) • (1 : Matrix (Fin 15) (Fin 15) ℤ) := by
  decide

/-- Nonnegativity of the literals the tree carries. -/
theorem nonneg_167_2 : ∀ i j, 0 ≤ B167 i j := by decide
theorem nonneg_167_3 : ∀ i j, 0 ≤ B3 i j := by decide
theorem nonneg_167_5 : ∀ i j, 0 ≤ B5 i j := by decide
theorem nonneg_167_7 : ∀ i j, 0 ≤ B7 i j := by decide

end RHClose.HeckeLOperator
