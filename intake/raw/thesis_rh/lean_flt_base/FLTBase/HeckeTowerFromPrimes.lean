import FLTBase.Tower
import FLTBase.HeckeRecursionNonneg

/-!
# `InvolutedHeckeTower` from a commuting prime-indexed family

The tip consumes `InvolutedHeckeTower (height k) (level k)` and a `HeckeEichlerMetric`. This file builds
both from prime data alone: a family `V ℓ` of commuting nonnegative integer matrices with row sums
`ℓ + 1` and symmetric support at `ℓ ≠ p`, and an involution fixing the photon at `ℓ = p`. This is the
shape the FLT supersingular datum supplies (`SSLevelDatum.exists_heckeRowSums_and_adjointPair_laws`:
commuting `vertexHecke`, row sums `ℓ + 1` off the level, width Eichler relation, a permutation at `q'`).

* `T (ℓ^k)` := Hecke recursion `heckePow` at `ℓ ≠ p`, power `V p ^ k` at the level;
  `T n` := `noncommProd` over `n.primeFactors`.
* Nonnegativity from `HeckeRecursionNonneg.heckePow_nonneg` (non-backtracking dart counts).
* Eichler metric: the Eichler-symmetric part of the bicommutant of the family is closed under
  `1`, `*`, `-`, `ℤ`-scaling, so every `T n` inherits the weights of the prime operators.

Corpus search (2026-09-23, shown): `noncommProd_induction` (Mathlib `Data/Finset/NoncommProd` — used);
`primeFactors.noncommProd`, a constructor `… : HeckeTower`/`InvolutedHeckeTower`/`HeckeEichlerMetric`
— none in Mathlib, SpherePacking, ClassicalRH, RiemannHypothesis, PrimeNumberTheoremAnd, FLTPort,
RHClose (every RHClose hit consumes a tower: `HeckeEnergyGram`, `HopfPhasePrimeWave`,
`LatticeWindowHorizonExcess`, `ConjugateEndpointWave`, …); `IsMultiplicative` is for arithmetic
functions, not matrix families; `reversib`/`detailed balance` hits are probability kernels and
RHClose entropy files, none closing under products.

Tier: theorem-grade (kernel-checked). This is the carrier, not the RH content: the tip's two
same-map limits carry that.
-/

namespace RHClose.HeckeTowerFromPrimes

open Matrix RHClose.HeckeLOperator RHClose.InvoluteQToP RHClose.HeckeRecursionNonneg

noncomputable section

/-- Prime-indexed Brandt data at a prime level `p` (the shape the FLT supersingular datum supplies). -/
structure PrimeHeckeFamily (H p : ℕ) where
  V : ℕ → Matrix (Fin H) (Fin H) ℤ
  commute : ∀ ℓ ℓ', Nat.Prime ℓ → Nat.Prime ℓ' → Commute (V ℓ) (V ℓ')
  nonneg : ∀ ℓ, Nat.Prime ℓ → ∀ i j, 0 ≤ V ℓ i j
  ward : ∀ ℓ, Nat.Prime ℓ → ℓ ≠ p → ∀ i, ∑ j, V ℓ i j = (ℓ : ℤ) + 1
  supp : ∀ ℓ, Nat.Prime ℓ → ℓ ≠ p → ∀ i j, 0 < V ℓ i j → 0 < V ℓ j i
  level_prime : Nat.Prime p
  level_involution : V p * V p = 1
  level_photon : V p *ᵥ photon H = photon H

variable {H p : ℕ} (F : PrimeHeckeFamily H p)

/-- `T_{ℓ^k}`: the Hecke recursion at a good prime, the power of the level operator at `p`. -/
def primePowT (ℓ k : ℕ) : Matrix (Fin H) (Fin H) ℤ :=
  if ℓ = p then F.V ℓ ^ k else heckePow (F.V ℓ) (ℓ : ℤ) k

theorem commute_heckePow {X A : Matrix (Fin H) (Fin H) ℤ} (h : Commute X A) (l : ℤ) :
    ∀ k, Commute X (heckePow A l k)
  | 0 => by simp [heckePow]
  | 1 => by simpa [heckePow] using h
  | (k + 2) => by
    simp only [heckePow]
    exact (h.mul_right (commute_heckePow h l (k + 1))).sub_right
      ((commute_heckePow h l k).smul_right l)

theorem commute_primePowT_of {X : Matrix (Fin H) (Fin H) ℤ} {ℓ : ℕ} (h : Commute X (F.V ℓ)) (k : ℕ) :
    Commute X (primePowT F ℓ k) := by
  unfold primePowT
  split_ifs
  · exact h.pow_right k
  · exact commute_heckePow h _ k

theorem primePowT_commute {ℓ ℓ' : ℕ} (hℓ : ℓ.Prime) (hℓ' : ℓ'.Prime) (k k' : ℕ) :
    Commute (primePowT F ℓ k) (primePowT F ℓ' k') := by
  apply commute_primePowT_of
  apply Commute.symm
  apply commute_primePowT_of
  exact F.commute ℓ' ℓ hℓ' hℓ

/-- `T_n = ∏_{ℓ ∣ n} T_{ℓ^{v_ℓ(n)}}`. -/
def T (n : ℕ) : Matrix (Fin H) (Fin H) ℤ :=
  n.primeFactors.noncommProd (fun ℓ => primePowT F ℓ (n.factorization ℓ))
    (fun _ hℓ _ hℓ' _ => primePowT_commute F (Nat.prime_of_mem_primeFactors hℓ)
      (Nat.prime_of_mem_primeFactors hℓ') _ _)

theorem T_zero : T F 0 = 1 := by simp [T]

theorem T_one : T F 1 = 1 := by simp [T]

theorem primePowT_zero (ℓ : ℕ) : primePowT F ℓ 0 = 1 := by
  unfold primePowT; split_ifs <;> simp [heckePow]

theorem primePowT_one (ℓ : ℕ) : primePowT F ℓ 1 = F.V ℓ := by
  unfold primePowT; split_ifs <;> simp [heckePow]

theorem T_prime_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) : T F (ℓ ^ k) = primePowT F ℓ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [T_one, primePowT_zero]
  · unfold T
    refine (Finset.noncommProd_congr (Nat.primeFactors_prime_pow hk.ne' hℓ) (fun _ _ => rfl) _).trans ?_
    refine (Finset.noncommProd_singleton _ _).trans ?_
    rw [hℓ.factorization_pow, Finsupp.single_eq_same]

theorem T_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : T F ℓ = F.V ℓ := by
  simpa [primePowT_one] using T_prime_pow F hℓ 1

theorem commute_T (m n : ℕ) : Commute (T F m) (T F n) := by
  unfold T
  apply Finset.noncommProd_commute
  intro ℓ' hℓ'
  apply Commute.symm
  apply Finset.noncommProd_commute
  intro ℓ hℓ
  exact primePowT_commute F (Nat.prime_of_mem_primeFactors hℓ') (Nat.prime_of_mem_primeFactors hℓ) _ _

theorem T_mul_coprime {m n : ℕ} (h : Nat.Coprime m n) : T F m * T F n = T F (m * n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [T_zero, T_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [T_zero, T_one]
  symm
  unfold T
  refine (Finset.noncommProd_congr (Nat.primeFactors_mul hm.ne' hn.ne') (fun _ _ => rfl) _).trans ?_
  refine (Finset.noncommProd_union_of_disjoint (Nat.Coprime.disjoint_primeFactors h) _ _).trans ?_
  congr 1
  · refine Finset.noncommProd_congr rfl (fun ℓ hℓ => ?_) _
    have hℓn : ¬ ℓ ∣ n := fun hd => by
      have := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hℓ) h
      exact (Nat.prime_of_mem_primeFactors hℓ).one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hd)
    rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hℓn, add_zero]
  · refine Finset.noncommProd_congr rfl (fun ℓ hℓ => ?_) _
    have hℓm : ¬ ℓ ∣ m := fun hd => by
      have := Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hℓ) h
      exact (Nat.prime_of_mem_primeFactors hℓ).one_lt.ne' (Nat.Coprime.eq_one_of_dvd this.symm hd)
    rw [Nat.factorization_mul hm.ne' hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hℓm, zero_add]

def Nonneg (M : Matrix (Fin H) (Fin H) ℤ) : Prop := ∀ i j, 0 ≤ M i j

theorem nonneg_mul {M N : Matrix (Fin H) (Fin H) ℤ} (hM : Nonneg M) (hN : Nonneg N) : Nonneg (M * N) :=
  fun i j => by
    rw [Matrix.mul_apply]; exact Finset.sum_nonneg (fun k _ => mul_nonneg (hM i k) (hN k j))

theorem nonneg_one : Nonneg (1 : Matrix (Fin H) (Fin H) ℤ) := by
  intro i j; rw [Matrix.one_apply]; split_ifs <;> norm_num

theorem nonneg_pow {M : Matrix (Fin H) (Fin H) ℤ} (hM : Nonneg M) : ∀ k, Nonneg (M ^ k)
  | 0 => by simpa using nonneg_one
  | (k + 1) => by rw [pow_succ]; exact nonneg_mul (nonneg_pow hM k) hM

theorem primePowT_nonneg {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) : Nonneg (primePowT F ℓ k) := by
  unfold primePowT
  split_ifs with hp
  · exact nonneg_pow (F.nonneg ℓ hℓ) k
  · intro i j
    exact heckePow_nonneg (F.nonneg ℓ hℓ) (F.ward ℓ hℓ hp) (F.supp ℓ hℓ hp) k i j

theorem T_nonneg (n : ℕ) : Nonneg (T F n) := by
  unfold T
  exact Finset.noncommProd_induction _ _ _ Nonneg (fun _ _ => nonneg_mul) nonneg_one
    (fun ℓ hℓ => primePowT_nonneg F (Nat.prime_of_mem_primeFactors hℓ) _)

/-- **The all-index Hecke tower** built from the prime family. -/
def toHeckeTower : HeckeTower H p where
  T := T F
  T_one := T_one F
  commute := fun m n => commute_T F m n
  multiplicative := fun m n h => T_mul_coprime F h
  recursion := fun q k hq hqp => by
    have hne : q ≠ p := fun h => hqp (h ▸ dvd_refl q)
    rw [T_prime_pow F hq, T_prime_pow F hq, T_prime_pow F hq, T_prime F hq]
    unfold primePowT
    rw [if_neg hne, if_neg hne, if_neg hne]
    rfl
  nonneg := fun n i j => T_nonneg F n i j
  ward_prime := fun q hq hqp => by
    have hne : q ≠ p := fun h => hqp (h ▸ dvd_refl q)
    rw [T_prime F hq]
    funext i
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [F.ward q hq hne i]

/-- **The level-involuted tower.** -/
def toInvolutedHeckeTower : InvolutedHeckeTower H p where
  toHeckeTower := toHeckeTower F
  level_prime := F.level_prime
  level_involution := by
    show T F p * T F p = 1
    rw [T_prime F F.level_prime]; exact F.level_involution
  level_photon := by
    show T F p *ᵥ photon H = photon H
    rw [T_prime F F.level_prime]; exact F.level_photon

/-! ## The Eichler metric -/

/-- Positive weights making every prime operator reversible. -/
structure PrimeEichlerWeights (F : PrimeHeckeFamily H p) where
  weight : Fin H → ℝ
  weight_pos : ∀ i, 0 < weight i
  eichler_prime : ∀ ℓ, Nat.Prime ℓ → ∀ i j,
    ((F.V ℓ i j : ℤ) : ℝ) * weight j = ((F.V ℓ j i : ℤ) : ℝ) * weight i

variable {F} (W : PrimeEichlerWeights F)

/-- Eichler-symmetric and in the bicommutant of the family. -/
def Good (M : Matrix (Fin H) (Fin H) ℤ) : Prop :=
  (∀ i j, ((M i j : ℤ) : ℝ) * W.weight j = ((M j i : ℤ) : ℝ) * W.weight i) ∧
    ∀ X : Matrix (Fin H) (Fin H) ℤ, (∀ ℓ, Nat.Prime ℓ → Commute X (F.V ℓ)) → Commute X M

theorem good_commute {M N : Matrix (Fin H) (Fin H) ℤ} (hM : Good W M) (hN : Good W N) :
    Commute M N := by
  apply (hN.2 M (fun ℓ hℓ => ?_))
  exact (hM.2 (F.V ℓ) (fun ℓ' hℓ' => F.commute ℓ ℓ' hℓ hℓ')).symm

theorem good_one : Good W 1 := by
  refine ⟨fun i j => ?_, fun X _ => Commute.one_right X⟩
  rw [Matrix.one_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem good_mul {M N : Matrix (Fin H) (Fin H) ℤ} (hM : Good W M) (hN : Good W N) :
    Good W (M * N) := by
  refine ⟨fun i j => ?_, fun X hX => (hM.2 X hX).mul_right (hN.2 X hX)⟩
  have hc := good_commute W hM hN
  calc (((M * N) i j : ℤ) : ℝ) * W.weight j
      = ∑ k, ((N j k : ℤ) : ℝ) * (((M i k : ℤ) : ℝ) * W.weight k) := by
        rw [Matrix.mul_apply]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        have := hN.1 k j
        linear_combination ((M i k : ℤ) : ℝ) * this
    _ = ∑ k, ((N j k : ℤ) : ℝ) * (((M k i : ℤ) : ℝ) * W.weight i) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [hM.1 i k]
    _ = (((N * M) j i : ℤ) : ℝ) * W.weight i := by
        rw [Matrix.mul_apply]; push_cast; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_); ring
    _ = (((M * N) j i : ℤ) : ℝ) * W.weight i := by rw [hc.eq]

theorem good_sub {M N : Matrix (Fin H) (Fin H) ℤ} (hM : Good W M) (hN : Good W N) :
    Good W (M - N) := by
  refine ⟨fun i j => ?_, fun X hX => (hM.2 X hX).sub_right (hN.2 X hX)⟩
  simp only [Matrix.sub_apply]; push_cast
  linear_combination hM.1 i j - hN.1 i j

theorem good_smul {M : Matrix (Fin H) (Fin H) ℤ} (c : ℤ) (hM : Good W M) : Good W (c • M) := by
  refine ⟨fun i j => ?_, fun X hX => (hM.2 X hX).smul_right c⟩
  simp only [Matrix.smul_apply, smul_eq_mul]; push_cast
  linear_combination (c : ℝ) * hM.1 i j

theorem good_V {ℓ : ℕ} (hℓ : ℓ.Prime) : Good W (F.V ℓ) :=
  ⟨W.eichler_prime ℓ hℓ, fun X hX => hX ℓ hℓ⟩

theorem good_heckePow {A : Matrix (Fin H) (Fin H) ℤ} (hA : Good W A) (l : ℤ) :
    ∀ k, Good W (heckePow A l k)
  | 0 => by simpa [heckePow] using good_one W
  | 1 => by simpa [heckePow] using hA
  | (k + 2) => by
    simp only [heckePow]
    exact good_sub W (good_mul W hA (good_heckePow hA l (k + 1)))
      (good_smul W l (good_heckePow hA l k))

theorem good_pow {A : Matrix (Fin H) (Fin H) ℤ} (hA : Good W A) : ∀ k, Good W (A ^ k)
  | 0 => by simpa using good_one W
  | (k + 1) => by rw [pow_succ]; exact good_mul W (good_pow hA k) hA

theorem good_primePowT {ℓ : ℕ} (hℓ : ℓ.Prime) (k : ℕ) : Good W (primePowT F ℓ k) := by
  unfold primePowT
  split_ifs
  · exact good_pow W (good_V W hℓ) k
  · exact good_heckePow W (good_V W hℓ) _ k

theorem good_T (n : ℕ) : Good W (T F n) := by
  unfold T
  exact Finset.noncommProd_induction _ _ _ (Good W) (fun _ _ => good_mul W) (good_one W)
    (fun ℓ hℓ => good_primePowT W (Nat.prime_of_mem_primeFactors hℓ) _)

/-- **The Eichler metric of the constructed tower.** -/
def toHeckeEichlerMetric : HeckeEichlerMetric (toInvolutedHeckeTower F) where
  weight := W.weight
  weight_pos := W.weight_pos
  eichler := fun n i j => (good_T W n).1 i j

end

end RHClose.HeckeTowerFromPrimes
