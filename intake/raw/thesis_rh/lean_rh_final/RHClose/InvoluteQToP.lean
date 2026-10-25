import RHClose.HeckeLOperator
import RHClose.FrobeniusTrace
import RHClose.DeBruijnBudget
import RHClose.WardPositivity
import RHClose.RuellePencil
import RHClose.GoldenEighth
import RHClose.PolyaPrimeEnergyLimit
import ClassicalRH.Confluence.TowerSystem

/-!
# InvoluteQToP — the moving Hecke wave and its `q = p` endpoint

This module types receipt 335's two distinct constructions.

1. **Involute `q` to the level `p`.** A good-prime Hecke wave
   `T_2, T_3, ...` terminates at the ramified level operator `T_p` (usually
   written `U_p`). It is an involution. With the conventions used by Sage's
   Brandt module its eigenvalue is `a_p = eps`; the conventionally normalized
   Fricke eigenvalue is `w_p = -a_p` in weight two at prime level. The
   good-prime quadratic recursion does not apply at `p`; the level Euler
   denominator is degree one, `1 - eps*u`.
2. **The doubled pencil.** Keep an eigenvalue of `T_2`, but replace the pencil
   norm `2` by the level prime `p`. A `T_2` bound `lambda^2 <= 8` then implies
   every root of `1-lambda*u+p*u^2` lies on `|u|=1/sqrt p` for `p>=2`.
   For the photon `lambda=3`, `p>=3` suffices, so the photon joins the local
   critical circle.

These are finite/local statements. They do not identify local pencil roots
with zeros of the global zeta function and do not assert the tower limit.
-/

namespace RHClose.InvoluteQToP

open Matrix
open RHClose.HeckeLOperator RHClose.RuellePencil
open RHClose.GoldenEighth RHClose.PolyaProbability
open RHClose.PolyaWeightedIdentity RHClose.PolyaSpectralGap

noncomputable section

/-- A Hecke tower whose already-indexed level operator `T p` is an involution
and fixes the photon. The inherited `HeckeTower` laws apply at good primes;
these two fields supply the separate bad-prime endpoint law at `q=p`.

There is deliberately no second matrix field `W`: the endpoint is `T p`
itself. Likewise commutation is not an extra assumption, because
`HeckeTower.commute` already quantifies over every pair of indices, including
the ramified index `p`. -/
structure InvolutedHeckeTower (H p : ℕ) where
  toHeckeTower : HeckeTower H p
  level_prime : Nat.Prime p
  level_involution : toHeckeTower.T p * toHeckeTower.T p = 1
  level_photon : toHeckeTower.T p *ᵥ photon H = photon H

variable {H p : ℕ}

/-- At the moving wave's endpoint `q=p`, the ramified Hecke operator is an
involution. -/
theorem level_operator_involution (S : InvolutedHeckeTower H p) :
    S.toHeckeTower.T p * S.toHeckeTower.T p = 1 :=
  S.level_involution

/-- The endpoint commutes with every operator along the Hecke wave. This is
already forced by the existing all-index commutation field. -/
theorem level_operator_commutes (S : InvolutedHeckeTower H p) (q : ℕ) :
    S.toHeckeTower.T p * S.toHeckeTower.T q =
      S.toHeckeTower.T q * S.toHeckeTower.T p :=
  S.toHeckeTower.commute p q

/-- Unlike a good-prime Ward eigenvalue `q+1`, the level-prime operator
fixes the photon with eigenvalue `1`. -/
theorem level_operator_fixes_photon (S : InvolutedHeckeTower H p) :
    S.toHeckeTower.T p *ᵥ photon H = photon H :=
  S.level_photon

/-! ## The adapter to the pre-existing Brandt-system tower -/

/-- The exact compatibility data joining the all-index `HeckeTower` to the
older `TowerSystem.BrandtSystem` at one level. `hecke_two` identifies the
fixed `q=2` Brandt operator, while `hecke_level` identifies the ramified
endpoint. The only endpoint fact not already present in the two structures is
that the concrete ramified operator fixes the photon.

This structure does not manufacture a `HeckeTower`: a concrete all-index
inhabitant remains the arithmetic supplier required by the global chase. -/
structure BrandtHeckeCompatibility (T : HeckeTower H p)
    (B : ClassicalRH.Confluence.TowerSystem.BrandtSystem H) : Prop where
  level_prime : Nat.Prime p
  hecke_two : T.T 2 = B.B
  hecke_level : T.T p = B.W
  level_photon : B.W *ᵥ photon H = photon H

/-- Compatible pre-existing Hecke and Brandt systems assemble into the small
level-involutive extension; no duplicate commutation hypothesis is needed. -/
def BrandtHeckeCompatibility.toInvolutedHeckeTower
    {T : HeckeTower H p}
    {B : ClassicalRH.Confluence.TowerSystem.BrandtSystem H}
    (C : BrandtHeckeCompatibility T B) : InvolutedHeckeTower H p where
  toHeckeTower := T
  level_prime := C.level_prime
  level_involution := by rw [C.hecke_level]; exact B.involution
  level_photon := by rw [C.hecke_level]; exact C.level_photon

/-! ## The existing height-Gram square, extended through `q=p` -/

/-- The photon eigenvalue along the moving wave: `sigma₁(n)` at good
indices and `1` at the ramified endpoint `n=p`. -/
def wavePhotonEigenvalue (p n : ℕ) : ℝ :=
  if n = p then 1 else (ArithmeticFunction.sigma 1 n : ℝ)

@[simp] theorem wavePhotonEigenvalue_level (p : ℕ) :
    wavePhotonEigenvalue p p = 1 := by
  simp [wavePhotonEigenvalue]

theorem wavePhotonEigenvalue_good {p n : ℕ} (h : n ≠ p) :
    wavePhotonEigenvalue p n = (ArithmeticFunction.sigma 1 n : ℝ) := by
  simp [wavePhotonEigenvalue, h]

/-- The existing Ward theorem supplies every good index; the two-field
level extension supplies the endpoint. This is the uniform `q -> p` photon
law, with no specialization of the level prime. -/
theorem wave_photon_eigen (S : InvolutedHeckeTower H p) (n : ℕ)
    (hn : 0 < n) (hindex : n = p ∨ Nat.Coprime n p) :
    (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ)) =
      wavePhotonEigenvalue p n • (fun _ => (1 : ℝ)) := by
  by_cases hnp : n = p
  · subst n
    funext i
    have hi := congrFun S.level_photon i
    simp [wavePhotonEigenvalue, Matrix.mulVec, dotProduct, photon] at hi ⊢
    exact_mod_cast hi
  · have hcop : Nat.Coprime n p := hindex.resolve_left hnp
    have hw := RHClose.HeckeLOperator.ward_all S.toHeckeTower n hn hcop
    funext i
    have hi := congrFun hw i
    simp [wavePhotonEigenvalue, hnp, Matrix.mulVec, dotProduct, photon] at hi ⊢
    exact_mod_cast hi

/-- Every positive arithmetic index through a prime level is either the
ramified endpoint itself or is coprime to the level.  This extends the
prime-only support observation below to every prime power in the von Mangoldt
comb. -/
theorem eq_level_or_coprime_of_pos_le (S : InvolutedHeckeTower H p) {n : ℕ}
    (hn : 0 < n) (hnp : n ≤ p) : n = p ∨ Nat.Coprime n p := by
  by_cases hlevel : n = p
  · exact Or.inl hlevel
  · right
    have hlt : n < p := lt_of_le_of_ne hnp hlevel
    rw [Nat.coprime_comm, S.level_prime.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt hn hlt

/-- The photon law on every integer index `1 ≤ n ≤ p`, not only on the base
primes.  Thus all prime-power teeth use the ordinary `sigma₁(n)` degree below
the level and the degree-one value `1` at the ramified endpoint. -/
theorem wave_photon_eigen_through_level (S : InvolutedHeckeTower H p) {n : ℕ}
    (hn : 0 < n) (hnp : n ≤ p) :
    (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ)) =
      wavePhotonEigenvalue p n • (fun _ => (1 : ℝ)) :=
  wave_photon_eigen S n hn (eq_level_or_coprime_of_pos_le S hn hnp)

/-- Row-sum form of the complete through-level photon law. -/
theorem wave_row_sum_through_level (S : InvolutedHeckeTower H p) {n : ℕ}
    (hn : 0 < n) (hnp : n ≤ p) (i : Fin H) :
    ∑ j, (((S.toHeckeTower.T n i j : ℤ) : ℝ)) = wavePhotonEigenvalue p n := by
  have hi := congrFun (wave_photon_eigen_through_level S hn hnp) i
  simpa [Matrix.mulVec, dotProduct] using hi

/-! ## The receipt-343 linear Hecke--Dirichlet carrier -/

/-- Eichler weights making every Hecke operator reversible in the reciprocal
weighted metric.  Receipt 343 uses the reciprocal monodromy masses
`mu i = 1 / weight i`; this structure records exactly the all-index relation
needed by its linear Laplacians. -/
structure HeckeEichlerMetric (S : InvolutedHeckeTower H p) where
  weight : Fin H → ℝ
  weight_pos : ∀ i, 0 < weight i
  eichler : ∀ n i j,
    (((S.toHeckeTower.T n i j : ℤ) : ℝ)) * weight j =
      (((S.toHeckeTower.T n j i : ℤ) : ℝ)) * weight i

/-- The reciprocal Eichler metric is already a positive Hecke-self-adjoint
inner product of the exact type consumed by the complete height Gram.  Thus a
`HeckeEichlerMetric` supplies the `HeckeInnerProduct` witness in the global
residual interface; no second metric assumption is required. -/
def HeckeEichlerMetric.toHeckeInnerProduct
    {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S) :
    RHClose.DeBruijnBudget.HeckeInnerProduct S.toHeckeTower where
  ip u v := ∑ i, u i * v i / M.weight i
  symm := by
    intro u v
    apply Finset.sum_congr rfl
    intro i _
    ring
  add_left := by
    intro u v w
    simp only [Pi.add_apply, add_mul, add_div, Finset.sum_add_distrib]
  smul_left := by
    intro c v w
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  pos := by
    intro v hv
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    apply Finset.sum_pos'
    · intro j _
      exact div_nonneg (mul_self_nonneg (v j)) (M.weight_pos j).le
    · exact ⟨i, Finset.mem_univ i,
        div_pos (mul_self_pos.mpr hi) (M.weight_pos i)⟩
  selfAdjoint := by
    intro n v w
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    simp_rw [Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    have hij := M.eichler n i j
    field_simp [(M.weight_pos i).ne', (M.weight_pos j).ne'] at hij ⊢
    rw [← hij]

/-- The quadratic form of the receipt-343 operator
`wavePhotonEigenvalue(p,n) I - T_n` in the reciprocal Eichler metric. -/
def waveLaplacianQuadratic (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) (n : ℕ) : ℝ :=
  wavePhotonEigenvalue p n * ∑ i, v i ^ 2 / M.weight i -
    ∑ i, ∑ j, (((S.toHeckeTower.T n i j : ℤ) : ℝ)) * (v i * v j) / M.weight i

/-- Ward row sums, nonnegative Hecke counts, and the Eichler relation prove
each through-level linear Hecke Laplacian nonnegative.  This is the abstract
Lean form of receipt 343's `sigma₁(n) I - B_n = d_n^* d_n`; no
Ramanujan/Deligne eigenvalue bound is used. -/
theorem waveLaplacianQuadratic_nonneg_through_level
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (v : Fin H → ℝ) {n : ℕ} (hn : 0 < n) (hnp : n ≤ p) :
    0 ≤ waveLaplacianQuadratic S M v n := by
  have hbound := RHClose.WardPositivity.eichler_quadratic_form_le
    (B := (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ))
    (C := wavePhotonEigenvalue p n) (d := M.weight)
    M.weight_pos
    (fun i j => by
      change (0 : ℝ) ≤ (S.toHeckeTower.T n i j : ℝ)
      exact_mod_cast S.toHeckeTower.nonneg n i j)
    (fun i j => by
      simpa [Matrix.map_apply] using M.eichler n i j)
    (fun i => (wave_row_sum_through_level S hn hnp i).le) v
  unfold waveLaplacianQuadratic
  exact sub_nonneg.mpr hbound

/-- A finite nonnegative linear combination of the receipt-343 Hecke
Laplacians. -/
def waveLaplacianEnergy (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ)
    (s : Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ n ∈ s, a n * waveLaplacianQuadratic S M v n

theorem waveLaplacianEnergy_nonneg_through_level
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (v : Fin H → ℝ) (s : Finset ℕ) (a : ℕ → ℝ)
    (hs : ∀ n ∈ s, 0 < n ∧ n ≤ p) (ha : ∀ n ∈ s, 0 ≤ a n) :
    0 ≤ waveLaplacianEnergy S M v s a := by
  unfold waveLaplacianEnergy
  exact Finset.sum_nonneg fun n hnmem => mul_nonneg (ha n hnmem)
    (waveLaplacianQuadratic_nonneg_through_level S M v
      (hs n hnmem).1 (hs n hnmem).2)

/-- The exact nonnegative arithmetic coefficient of the full Pólya prime
jump energy. -/
def vonMangoldtSqrtCoefficient (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n / Real.sqrt (n : ℝ)

theorem vonMangoldtSqrtCoefficient_nonneg (n : ℕ) :
    0 ≤ vonMangoldtSqrtCoefficient n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- The linear Hecke--Brandt prime-power energy through the literal arithmetic
level `p`.  This is the correct finite carrier for the all-`Q ≤ P`, all-`Q^d`
ledger; it is distinct from the squared height Gram retained below. -/
def primePowerWaveEnergy (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) : ℝ :=
  waveLaplacianEnergy S M v (Finset.Icc 1 p) vonMangoldtSqrtCoefficient

/-- Every finite prime-power Hecke--Brandt energy is nonnegative, including
the degree-one ramified endpoint. -/
theorem primePowerWaveEnergy_nonneg (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) :
    0 ≤ primePowerWaveEnergy S M v := by
  apply waveLaplacianEnergy_nonneg_through_level S M v
  · intro n hnmem
    exact ⟨(Finset.mem_Icc.mp hnmem).1, (Finset.mem_Icc.mp hnmem).2⟩
  · intro n _
    exact vonMangoldtSqrtCoefficient_nonneg n

/-- A tooth-by-tooth realization of the Pólya prime jump by the corresponding
Hecke--Brandt Dirichlet form at every `n ≤ p`.  This is the exact isometric
content needed to identify the two prime sectors; it is stated separately from
the already-proved positivity of either sector. -/
def PrimeJumpRealization (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (v : Fin H → ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 1 p,
    waveLaplacianQuadratic S M v n =
      RHClose.WeightedJumpIdentity.weightedJump
        RiemannHypothesis.PolyaKernel.Phi f (Real.log (n : ℝ))

/-- A tooth-by-tooth realization identifies the finite linear Brandt energy
with the literal `n ≤ p` partial sum of the full Pólya prime energy. -/
theorem primePowerWaveEnergy_eq_fullWeightedPrimeEnergyTo
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (v : Fin H → ℝ) (f : ℝ → ℝ) (hreal : PrimeJumpRealization S M v f) :
    primePowerWaveEnergy S M v =
      RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo p f := by
  rw [RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo_eq_Icc]
  unfold primePowerWaveEnergy waveLaplacianEnergy vonMangoldtSqrtCoefficient
  apply Finset.sum_congr rfl
  intro n hnmem
  rw [hreal n hnmem]
  rfl

/-! ## The actual receipt-336 index: every prime `Q <= P` -/

/-- The finite support of the moving wave at level `P`: all and only the
prime indices `Q` with `Q <= P`. -/
def primeWaveSupport (P : ℕ) : Finset ℕ :=
  (Finset.range (P + 1)).filter Nat.Prime

@[simp] theorem mem_primeWaveSupport {P Q : ℕ} :
    Q ∈ primeWaveSupport P ↔ Nat.Prime Q ∧ Q ≤ P := by
  simp [primeWaveSupport, and_comm]

/-- Two prime indices can fail to be coprime here only at the terminal point
`Q=P`. This is the exact reason the good-prime wave plus one involutive
endpoint covers every prime in receipt 336. -/
theorem eq_level_or_coprime_of_mem_primeWaveSupport
    (S : InvolutedHeckeTower H p) {Q : ℕ} (hQ : Q ∈ primeWaveSupport p) :
    Q = p ∨ Nat.Coprime Q p := by
  rcases (mem_primeWaveSupport.mp hQ) with ⟨hQprime, _⟩
  by_cases h : Q = p
  · exact Or.inl h
  · exact Or.inr ((Nat.coprime_primes hQprime S.level_prime).2 h)

/-- **Photon law at every prime `Q` from `2` through `P`.** Below the level it
is the ordinary Hecke eigenvalue `Q+1 = sigma₁(Q)`; at `Q=P` it is `1` because
the wave has reached the ramified involution. -/
theorem wave_photon_eigen_at_prime_up_to_level
    (S : InvolutedHeckeTower H p) {Q : ℕ} (hQ : Q ∈ primeWaveSupport p) :
    (S.toHeckeTower.T Q).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ)) =
      wavePhotonEigenvalue p Q • (fun _ => (1 : ℝ)) := by
  exact wave_photon_eigen S Q (mem_primeWaveSupport.mp hQ).1.pos
    (eq_level_or_coprime_of_mem_primeWaveSupport S hQ)

/-- Every prime-power tooth below the level has its base prime in the complete
wave `Q <= P`. Thus the prime-indexed wave loses none of the prime powers in a
finite Weil comb: the exponent is supplied by the local Hecke/Frobenius
recursion. -/
theorem exists_prime_base_in_wave_of_isPrimePow_le
    {P n : ℕ} (hn : IsPrimePow n) (hnP : n ≤ P) :
    ∃ Q d : ℕ, Q ∈ primeWaveSupport P ∧ 0 < d ∧ Q ^ d = n := by
  rcases (isPrimePow_nat_iff n).mp hn with ⟨Q, d, hQprime, hd, hpow⟩
  refine ⟨Q, d, mem_primeWaveSupport.mpr ⟨hQprime, ?_⟩, hd, hpow⟩
  have hQn : Q ≤ n := by
    rw [← hpow]
    exact Nat.le_pow hd
  exact hQn.trans hnP

/-- Equivalently, every nonzero von Mangoldt coefficient below `P` is generated
by one of the base primes `Q` in the moving wave. -/
theorem exists_prime_base_in_wave_of_vonMangoldt_ne_zero
    {P n : ℕ} (hΛ : ArithmeticFunction.vonMangoldt n ≠ 0) (hnP : n ≤ P) :
    ∃ Q d : ℕ, Q ∈ primeWaveSupport P ∧ 0 < d ∧ Q ^ d = n :=
  exists_prime_base_in_wave_of_isPrimePow_le
    (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hΛ) hnP

/-- Every nonterminal prime point `Q<P` of the moving wave is a good prime for
the level `P`. -/
theorem primeWave_not_dvd_level_of_ne
    (S : InvolutedHeckeTower H p) {Q : ℕ} (hQ : Q ∈ primeWaveSupport p)
    (hne : Q ≠ p) : ¬ Q ∣ p := by
  intro hdvd
  have hpq : p = Q :=
    (S.level_prime.dvd_iff_eq (mem_primeWaveSupport.mp hQ).1.ne_one).mp hdvd
  exact hne hpq.symm

/-- The prime-power terms attached to every nonterminal prime `Q<P` are
already generated by the existing first-kind Dickson/Frobenius recursion. On
the photon they are exactly `1+Q^d`, the local coefficients of
`zeta(s) zeta(s-1)`. -/
theorem frobTrace_photon_at_prime_below_level
    (S : InvolutedHeckeTower H p) {Q : ℕ} (hQ : Q ∈ primeWaveSupport p)
    (hne : Q ≠ p) (d : ℕ) :
    RHClose.FrobeniusTrace.frobTrace S.toHeckeTower Q d *ᵥ photon H =
      ((1 : ℤ) + (Q : ℤ) ^ d) • photon H := by
  exact RHClose.FrobeniusTrace.frobTrace_photon S.toHeckeTower Q
    (mem_primeWaveSupport.mp hQ).1 (primeWave_not_dvd_level_of_ne S hQ hne) d

/-- At every nonterminal prime `Q<P`, the existing Newton identity identifies
the full prime-power trace series with the logarithmic derivative of the local
Hecke Euler factor. Thus the outer index is the prime wave; its powers are not
missing data. -/
theorem frobSeries_eq_at_prime_below_level
    (S : InvolutedHeckeTower H p) {Q : ℕ} (hQ : Q ∈ primeWaveSupport p)
    (hne : Q ≠ p) :
    RHClose.FrobeniusTrace.frobSeries S.toHeckeTower Q =
      (PowerSeries.C (S.toHeckeTower.T Q) * PowerSeries.X -
          PowerSeries.C (((2 : ℤ) * Q) •
            (1 : Matrix (Fin H) (Fin H) ℤ)) * PowerSeries.X ^ 2) *
        RHClose.HeckeLOperator.localSeries S.toHeckeTower Q := by
  exact RHClose.FrobeniusTrace.frobSeries_eq S.toHeckeTower Q
    (mem_primeWaveSupport.mp hQ).1 (primeWave_not_dvd_level_of_ne S hQ hne)

/-- **The photon Gram through the ramified endpoint is still one perfect
square.** This is `DeBruijnBudget.heightGram_photon_sq` with the support
enlarged from good indices to good indices plus `p`; the coefficient at `p`
is `1`, not `sigma₁(p)`. -/
theorem heightGram_photon_sq_through_level
    (S : InvolutedHeckeTower H p)
    (P : RHClose.DeBruijnBudget.HeckeInnerProduct S.toHeckeTower)
    (s : Finset ℕ) (g : ℕ → ℝ)
    (hs : ∀ n ∈ s, 0 < n ∧ (n = p ∨ Nat.Coprime n p)) :
    ∑ m ∈ s, ∑ n ∈ s, g m * g n *
        RHClose.DeBruijnBudget.heightGram P (fun _ => (1 : ℝ)) m n =
      (∑ n ∈ s, g n * wavePhotonEigenvalue p n) ^ 2 *
        P.ip (fun _ => 1) (fun _ => 1) := by
  have hmap : ∀ n ∈ s,
      (S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ) *ᵥ (fun _ => (1 : ℝ)) =
        wavePhotonEigenvalue p n • (fun _ => (1 : ℝ)) := by
    intro n hn
    exact wave_photon_eigen S n (hs n hn).1 (hs n hn).2
  have hsmul_right : ∀ (c : ℝ) (u v : Fin H → ℝ),
      P.ip u (c • v) = c * P.ip u v := by
    intro c u v
    rw [P.symm u (c • v), P.smul_left c v u, P.symm v u]
  have hgram : ∀ m ∈ s, ∀ n ∈ s,
      RHClose.DeBruijnBudget.heightGram P (fun _ => (1 : ℝ)) m n =
        wavePhotonEigenvalue p m * wavePhotonEigenvalue p n *
          P.ip (fun _ => 1) (fun _ => 1) := by
    intro m hm n hn
    unfold RHClose.DeBruijnBudget.heightGram
    rw [hmap m hm, hmap n hn, P.smul_left, hsmul_right]
    ring
  calc
    ∑ m ∈ s, ∑ n ∈ s, g m * g n *
          RHClose.DeBruijnBudget.heightGram P (fun _ => (1 : ℝ)) m n
        = ∑ m ∈ s, ∑ n ∈ s,
            (g m * wavePhotonEigenvalue p m) *
              (g n * wavePhotonEigenvalue p n) * P.ip (fun _ => 1) (fun _ => 1) := by
            apply Finset.sum_congr rfl
            intro m hm
            apply Finset.sum_congr rfl
            intro n hn
            rw [hgram m hm n hn]
            ring
    _ = ∑ m ∈ s, (∑ n ∈ s,
          (g m * wavePhotonEigenvalue p m) *
            (g n * wavePhotonEigenvalue p n)) * P.ip (fun _ => 1) (fun _ => 1) := by
          apply Finset.sum_congr rfl
          intro m _
          rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, ∑ n ∈ s,
          (g m * wavePhotonEigenvalue p m) *
            (g n * wavePhotonEigenvalue p n)) * P.ip (fun _ => 1) (fun _ => 1) := by
          rw [← Finset.sum_mul]
    _ = (∑ m ∈ s, g m * wavePhotonEigenvalue p m) *
          (∑ n ∈ s, g n * wavePhotonEigenvalue p n) *
            P.ip (fun _ => 1) (fun _ => 1) := by
          rw [← Finset.sum_mul_sum]
    _ = (∑ n ∈ s, g n * wavePhotonEigenvalue p n) ^ 2 *
          P.ip (fun _ => 1) (fun _ => 1) := by
          ring

/-- The same moving-wave Gram is nonnegative on every vector, including when
the support reaches `q=p`; this is exactly the existing Gram-square theorem. -/
theorem heightGram_nonneg_through_level
    (S : InvolutedHeckeTower H p)
    (P : RHClose.DeBruijnBudget.HeckeInnerProduct S.toHeckeTower)
    (v : Fin H → ℝ) (s : Finset ℕ) (g : ℕ → ℝ) :
    0 ≤ ∑ m ∈ s, ∑ n ∈ s, g m * g n *
      RHClose.DeBruijnBudget.heightGram P v m n :=
  RHClose.DeBruijnBudget.heightGram_posSemidef P v s g

/-! ## The receipt-336 trace wave, uniformly at every rung -/

/-- The real trace of the Hecke operator at one point of the wave. -/
def waveTrace (S : InvolutedHeckeTower H p) (n : ℕ) : ℝ :=
  (S.toHeckeTower.T n).trace

/-- What remains after removing the one-dimensional photon channel from the
trace. At the endpoint the photon contribution is `1`; at good indices it is
`sigma₁(n)`. -/
def cuspWaveTrace (S : InvolutedHeckeTower H p) (n : ℕ) : ℝ :=
  waveTrace S n - wavePhotonEigenvalue p n

/-- Receipt 336's trace identity, at one index, by definition of the cuspidal
remainder. -/
theorem waveTrace_eq_photon_add_cusp (S : InvolutedHeckeTower H p) (n : ℕ) :
    waveTrace S n = wavePhotonEigenvalue p n + cuspWaveTrace S n := by
  simp [cuspWaveTrace]

/-- **The finite trace-wave decomposition at every level.** Any finite weighted
Hecke wave, including its ramified endpoint, splits exactly into its photon
comb and its cuspidal remainder. This is the abstract Lean form of receipt
336's zero-residual check at all nine recorded golden rungs. -/
theorem finite_trace_wave_decomposition
    (S : InvolutedHeckeTower H p) (s : Finset ℕ) (c : ℕ → ℝ) :
    ∑ n ∈ s, c n * waveTrace S n =
      (∑ n ∈ s, c n * wavePhotonEigenvalue p n) +
        ∑ n ∈ s, c n * cuspWaveTrace S n := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [waveTrace_eq_photon_add_cusp]
  ring

/-- The endpoint case of the trace split: `tr T_p = 1 + cusp(p)`. -/
theorem waveTrace_level_eq_one_add_cusp (S : InvolutedHeckeTower H p) :
    waveTrace S p = 1 + cuspWaveTrace S p := by
  rw [waveTrace_eq_photon_add_cusp, wavePhotonEigenvalue_level]

/-! ## All golden levels, every prime `Q <= P`, every golden copy -/

/-- The missing arithmetic compatibility object exposed by receipt 336.

`Level` indexes the global family of golden level primes. At every level `P`,
`waveA` and `waveB` are the two conjugate Hecke waves for every golden orbit
copy. They begin at the roots already stored by `GoldenOrbitFamily` when
`Q=2`, terminate in the same sign at `Q=levelPrime P`, and split the actual
cuspidal trace at every prime `Q <= levelPrime P`. The remaining summand is the
complementary cuspidal sector.

This is an interface, not an existence theorem: constructing it from Brandt
modules/newforms is the all-level arithmetic supplier represented
computationally by receipt 336. -/
structure GoldenPrimeWaveFamily {Level : Type*}
    (F : RHClose.GoldenEighth.GoldenOrbitFamily Level) where
  height : Level → ℕ
  levelPrime : Level → ℕ
  tower : (P : Level) → InvolutedHeckeTower (height P) (levelPrime P)
  orbitFintype : (P : Level) → Fintype (F.Orbit P)
  waveA : (P : Level) → F.Orbit P → ℕ → ℝ
  waveB : (P : Level) → F.Orbit P → ℕ → ℝ
  waveA_two : ∀ P i, waveA P i 2 = F.rootA P i
  waveB_two : ∀ P i, waveB P i 2 = F.rootB P i
  endpointSign : (P : Level) → F.Orbit P → ℤ
  endpointSign_spec : ∀ P i, endpointSign P i = 1 ∨ endpointSign P i = -1
  waveA_level : ∀ P i, waveA P i (levelPrime P) = endpointSign P i
  waveB_level : ∀ P i, waveB P i (levelPrime P) = endpointSign P i
  complementTrace : Level → ℕ → ℝ
  cusp_trace_split : ∀ P Q, Q ∈ primeWaveSupport (levelPrime P) →
    cuspWaveTrace (tower P) Q =
      (letI := orbitFintype P
       ∑ i : F.Orbit P, (waveA P i Q + waveB P i Q)) + complementTrace P Q

/-- The total trace of all golden conjugate pairs at one point `Q` of one
level's prime wave. Multiplicity is retained by summing over every orbit copy. -/
def goldenWaveTrace {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level) (Q : ℕ) : ℝ :=
  letI := G.orbitFintype P
  ∑ i : F.Orbit P, (G.waveA P i Q + G.waveB P i Q)

/-- At `Q=2`, every indexed copy contributes its actual two-root golden trace.
This is the precise connection back to `GoldenOrbitFamily`, not a
specialization to any one level. -/
theorem goldenWaveTrace_two {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level) :
    goldenWaveTrace G P 2 =
      (letI := G.orbitFintype P
       ∑ i : F.Orbit P, (F.rootA P i + F.rootB P i)) := by
  letI := G.orbitFintype P
  simp only [goldenWaveTrace, G.waveA_two, G.waveB_two]

/-- At the terminal prime `Q=P`, each two-dimensional golden copy contributes
twice its common involution sign. -/
theorem goldenWaveTrace_level {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level) :
    goldenWaveTrace G P (G.levelPrime P) =
      (letI := G.orbitFintype P
       ∑ i : F.Orbit P, (2 : ℝ) * G.endpointSign P i) := by
  letI := G.orbitFintype P
  simp only [goldenWaveTrace, G.waveA_level, G.waveB_level]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- **Three-sector trace identity at every golden level and every prime
`Q <= P`.** The full Brandt-Hecke trace is photon plus every golden orbit copy
plus the complementary cuspidal sector. -/
theorem waveTrace_eq_photon_add_golden_add_complement
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level) {Q : ℕ}
    (hQ : Q ∈ primeWaveSupport (G.levelPrime P)) :
    waveTrace (G.tower P) Q =
      wavePhotonEigenvalue (G.levelPrime P) Q + goldenWaveTrace G P Q +
        G.complementTrace P Q := by
  letI := G.orbitFintype P
  rw [waveTrace_eq_photon_add_cusp, G.cusp_trace_split P Q hQ]
  simp only [goldenWaveTrace]
  ring

/-- **The finite transport identity on the complete prime wave `Q <= P`.**
No prime below the golden level is omitted, and the endpoint `Q=P` is included.
The identity holds uniformly for every level in the global golden family. -/
theorem finite_golden_prime_wave_decomposition
    {Level : Type*} {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level) (c : ℕ → ℝ) :
    ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q * waveTrace (G.tower P) Q =
      (∑ Q ∈ primeWaveSupport (G.levelPrime P),
        c Q * wavePhotonEigenvalue (G.levelPrime P) Q) +
      (∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q * goldenWaveTrace G P Q) +
      ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q * G.complementTrace P Q := by
  calc
    ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q * waveTrace (G.tower P) Q =
        ∑ Q ∈ primeWaveSupport (G.levelPrime P),
          c Q * (wavePhotonEigenvalue (G.levelPrime P) Q +
            goldenWaveTrace G P Q + G.complementTrace P Q) := by
          apply Finset.sum_congr rfl
          intro Q hQ
          rw [waveTrace_eq_photon_add_golden_add_complement G P hQ]
    _ = (∑ Q ∈ primeWaveSupport (G.levelPrime P),
          c Q * wavePhotonEigenvalue (G.levelPrime P) Q) +
        (∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q * goldenWaveTrace G P Q) +
        ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q * G.complementTrace P Q := by
          simp_rw [mul_add]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

/-! ## The cross-level closure: what “across the golden `P` gives RH” means -/

/-- The height Gram evaluated on the **complete prime wave** at one golden
level. Both matrix indices range over every prime `Q <= P`; prime powers enter
the associated Euler/log expansion through the Hecke recursion, rather than by
being mislabeled as prime points of the moving wave. -/
def primeWaveGram {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level)
    (inner : RHClose.DeBruijnBudget.HeckeInnerProduct (G.tower P).toHeckeTower)
    (v : Fin (G.height P) → ℝ) (c : ℕ → ℝ) : ℝ :=
  ∑ m ∈ primeWaveSupport (G.levelPrime P),
    ∑ n ∈ primeWaveSupport (G.levelPrime P), c m * c n *
      RHClose.DeBruijnBudget.heightGram inner v m n

/-- Every finite complete-prime-wave Gram is nonnegative, before taking any
limit across golden levels. -/
theorem primeWaveGram_nonneg {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (P : Level)
    (inner : RHClose.DeBruijnBudget.HeckeInnerProduct (G.tower P).toHeckeTower)
    (v : Fin (G.height P) → ℝ) (c : ℕ → ℝ) :
    0 ≤ primeWaveGram G P inner v c :=
  heightGram_nonneg_through_level (G.tower P) inner v
    (primeWaveSupport (G.levelPrime P)) c

/-! ## The level-aligned analytic residual -/

/-- The analytic residual whose arithmetic cutoff is the literal golden level
prime `P`.  Its prime part is the sum over `n ≤ P`, exactly the same ledger as
`primePowerWaveEnergy`; the archimedean Pólya energy is already in its full
proved form. -/
def goldenPolyaLevelResidual {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  RHClose.PolyaLevyEnergyLimit.fullWeightedLevyEnergy f +
      RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo
        (G.levelPrime (rung k)) f -
    (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure

/-- Along any cofinal golden-level enumeration, the correctly aligned
`n ≤ P` analytic residual converges to the exact Pólya residual. -/
theorem goldenPolyaLevelResidual_tendsto {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hlevels : Filter.Tendsto (fun k => G.levelPrime (rung k))
      Filter.atTop Filter.atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : RiemannHypothesis.IsWindow x f) :
    Filter.Tendsto (goldenPolyaLevelResidual G rung f) Filter.atTop
      (nhds (polyaWeightedEnergy f -
        (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure)) := by
  have hprime :=
    (RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeEnergyTo_tendsto hx hf).comp hlevels
  have hlevy : Filter.Tendsto
      (fun _ : ℕ => RHClose.PolyaLevyEnergyLimit.fullWeightedLevyEnergy f)
      Filter.atTop
      (nhds (RHClose.PolyaLevyEnergyLimit.fullWeightedLevyEnergy f)) :=
    tendsto_const_nhds
  have hvariance : Filter.Tendsto
      (fun _ : ℕ => (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure)
      Filter.atTop
      (nhds ((1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure)) :=
    tendsto_const_nhds
  have hsum := (hlevy.add hprime).sub hvariance
  simpa only [goldenPolyaLevelResidual, polyaWeightedEnergy] using hsum

/-- The corrected receipt-343 comparison: the nonnegative *linear*
Hecke--Dirichlet energy over every `n ≤ P` has vanishing discrepancy from the
analytic Pólya residual with that same arithmetic cutoff.  The golden `1/8` is
already built into `goldenPolyaLevelResidual`; no Deligne-circle hypothesis or
prime-power omission occurs in this statement. -/
def GoldenPrimeWaveDirichletMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) : Prop :=
  Function.Surjective rung ∧
  Filter.Tendsto (fun k => G.levelPrime (rung k)) Filter.atTop Filter.atTop ∧
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, RiemannHypothesis.IsWindow x f →
    ∃ metric : (k : ℕ) → HeckeEichlerMetric (G.tower (rung k)),
    ∃ v : (k : ℕ) → Fin (G.height (rung k)) → ℝ,
      Filter.Tendsto
        (fun k => primePowerWaveEnergy (G.tower (rung k)) (metric k) (v k) -
          goldenPolyaLevelResidual G rung f k)
        Filter.atTop (nhds 0)

/-- **The level-aligned linear-carrier close.**  The exact golden orbit identity
rewrites its phase to `1/8`; finite Ward/Eichler positivity and the proved
`n ≤ P` Pólya limit then turn a `GoldenPrimeWaveDirichletMatch` into RH. -/
theorem rh_of_golden_prime_wave_dirichletMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hmatch : GoldenPrimeWaveDirichletMatch G rung) :
    RiemannHypothesis.RiemannHypothesis := by
  rcases hmatch with ⟨_, hlevels, hmatch⟩
  apply (goldenFamilyGap_iff_rh F p₀ i₀).mp
  intro P i x hx f hf
  rw [F.orbitTraceCosSq_eq_eighth P i]
  obtain ⟨metric, v, hdiff⟩ := hmatch x hx f hf
  have hresidual := goldenPolyaLevelResidual_tendsto G rung hlevels hx hf
  have hconv := hdiff.add hresidual
  have hconv' : Filter.Tendsto
      (fun k => primePowerWaveEnergy (G.tower (rung k)) (metric k) (v k))
      Filter.atTop
      (nhds (polyaWeightedEnergy f -
        (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure)) := by
    simpa only [sub_add_cancel, zero_add] using hconv
  have hnonneg : ∀ k,
      0 ≤ primePowerWaveEnergy (G.tower (rung k)) (metric k) (v k) := by
    intro k
    exact primePowerWaveEnergy_nonneg (G.tower (rung k)) (metric k) (v k)
  have hlimit : 0 ≤ polyaWeightedEnergy f -
      (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure :=
    ge_of_tendsto hconv' (Filter.Eventually.of_forall hnonneg)
  linarith

/-! ## The already-proved analytic limit, restricted across golden `P` -/

/-- The exact analytic Pólya residual at the cutoff indexed by one golden level
prime. This is the existing cancelled cutoff energy, not a new approximation to
the Pólya form. -/
def goldenPolyaCutoffResidual {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (x : ℝ) (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  RHClose.PolyaWeightedEnergyLimit.cutoffWeightedEnergy x f
      (G.levelPrime (rung k)) -
    (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure

/-- The accepted Pólya cutoff theorem remains true on every cofinal sequence of
golden level primes. Hence the analytic side of the cross-`P` limit is already
proved; no new prime-number or cutoff convergence assumption is needed. -/
theorem goldenPolyaCutoffResidual_tendsto {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hlevels : Filter.Tendsto (fun k => G.levelPrime (rung k))
      Filter.atTop Filter.atTop)
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : RiemannHypothesis.IsWindow x f) :
    Filter.Tendsto (goldenPolyaCutoffResidual G rung x f) Filter.atTop
      (nhds (polyaWeightedEnergy f -
        (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure)) := by
  have henergy :=
    (RHClose.PolyaWeightedIdentity.cutoffWeightedEnergy_tendsto_full hx hf).comp hlevels
  exact henergy.sub tendsto_const_nhds

/-- The one remaining comparison after reusing the established analytic limit:
the complete-`Q <= P` Brandt Gram and the existing Pólya cutoff residual have
vanishing discrepancy across all golden levels. Unlike
`GoldenPrimeWaveClosure`, this proposition does not assume the target limit;
it asks only for the graph-to-analytic identification error to vanish. -/
def GoldenPrimeWaveResidualMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) : Prop :=
  Function.Surjective rung ∧
  Filter.Tendsto (fun k => G.levelPrime (rung k)) Filter.atTop Filter.atTop ∧
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, RiemannHypothesis.IsWindow x f →
    ∃ inner : (k : ℕ) →
        RHClose.DeBruijnBudget.HeckeInnerProduct (G.tower (rung k)).toHeckeTower,
    ∃ v : (k : ℕ) → Fin (G.height (rung k)) → ℝ,
    ∃ c : ℕ → ℕ → ℝ,
      Filter.Tendsto
        (fun k => primeWaveGram G (rung k) (inner k) (v k) (c k) -
          goldenPolyaCutoffResidual G rung x f k)
        Filter.atTop (nhds 0)

/-- The exact global closure obligation.

`rung k` enumerates every golden level and its level primes tend to infinity.
For every Pólya window, the obligation is to construct vectors and coefficients
whose complete-`Q <= P` nonnegative Grams converge to the sharp Pólya residual
`energy - (1/8) * variance`. Receipt 336 supplies the finite all-`Q` wave data;
the convergence/identification in the final field is the remaining global
RH-strength bridge. -/
def GoldenPrimeWaveClosure {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level) : Prop :=
  Function.Surjective rung ∧
  Filter.Tendsto (fun k => G.levelPrime (rung k)) Filter.atTop Filter.atTop ∧
  ∀ x : ℝ, 1 < x → ∀ f : ℝ → ℝ, RiemannHypothesis.IsWindow x f →
    ∃ inner : (k : ℕ) →
        RHClose.DeBruijnBudget.HeckeInnerProduct (G.tower (rung k)).toHeckeTower,
    ∃ v : (k : ℕ) → Fin (G.height (rung k)) → ℝ,
    ∃ c : ℕ → ℕ → ℝ,
      Filter.Tendsto
        (fun k => primeWaveGram G (rung k) (inner k) (v k) (c k))
        Filter.atTop
        (nhds (polyaWeightedEnergy f -
          (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure))

/-- Vanishing graph-to-Pólya discrepancy supplies `GoldenPrimeWaveClosure`
because the analytic cutoff residual already has the required cofinal limit. -/
theorem goldenPrimeWaveClosure_of_residualMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (hmatch : GoldenPrimeWaveResidualMatch G rung) :
    GoldenPrimeWaveClosure G rung := by
  rcases hmatch with ⟨hsurj, hlevels, hmatch⟩
  refine ⟨hsurj, hlevels, ?_⟩
  intro x hx f hf
  obtain ⟨inner, v, c, hdiff⟩ := hmatch x hx f hf
  refine ⟨inner, v, c, ?_⟩
  have hcutoff := goldenPolyaCutoffResidual_tendsto G rung hlevels hx hf
  have hsum := hdiff.add hcutoff
  simpa only [sub_add_cancel, zero_add] using hsum

/-- **Across the golden `P` family, the complete prime waves give RH** once
their nonnegative Grams are identified with the sharp `1/8` Pólya residual in
the limit. The proof lands first in `GoldenFamilyGap`, so every level and every
golden orbit copy is retained; the already-proved equivalence then gives RH. -/
theorem rh_of_golden_prime_wave_closure {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hclose : GoldenPrimeWaveClosure G rung) :
    RiemannHypothesis.RiemannHypothesis := by
  rcases hclose with ⟨_, _, hlimit⟩
  apply (goldenFamilyGap_iff_rh F p₀ i₀).mp
  intro P i x hx f hf
  rw [F.orbitTraceCosSq_eq_eighth P i]
  obtain ⟨inner, v, c, hconv⟩ := hlimit x hx f hf
  have hnonneg : ∀ k,
      0 ≤ primeWaveGram G (rung k) (inner k) (v k) (c k) := by
    intro k
    exact primeWaveGram_nonneg G (rung k) (inner k) (v k) (c k)
  have hresidual :
      0 ≤ polyaWeightedEnergy f -
        (1 / 8 : ℝ) * ProbabilityTheory.variance f polyaMeasure :=
    ge_of_tendsto hconv (Filter.Eventually.of_forall hnonneg)
  linarith

/-- **The narrowed cross-golden-`P` close.** The existing Pólya cutoff limit,
finite complete-prime-wave positivity, the golden `1/8` normalization, and a
vanishing graph-to-analytic discrepancy imply RH. The discrepancy statement is
the only RH-strength input in this formulation. -/
theorem rh_of_golden_prime_wave_residualMatch {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : GoldenPrimeWaveFamily F) (rung : ℕ → Level)
    (p₀ : Level) (i₀ : F.Orbit p₀)
    (hmatch : GoldenPrimeWaveResidualMatch G rung) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_golden_prime_wave_closure G rung p₀ i₀
    (goldenPrimeWaveClosure_of_residualMatch G rung hmatch)

/-- The degree-one Euler denominator at the level prime. -/
def levelEulerDenominator (eps : ℤ) (u : ℂ) : ℂ :=
  1 - (eps : ℂ) * u

/-- A root of the level-prime degree-one factor has norm one when the Fricke
sign is `eps = 1` or `eps = -1`. -/
theorem norm_eq_one_of_levelEulerDenominator_eq_zero {eps : ℤ} {u : ℂ}
    (heps : eps = 1 ∨ eps = -1) (hroot : levelEulerDenominator eps u = 0) :
    ‖u‖ = 1 := by
  rcases heps with rfl | rfl
  · have hu : u = 1 := by
      simp [levelEulerDenominator] at hroot ⊢
      linear_combination -hroot
    rw [hu]
    norm_num
  · have hu : u = -1 := by
      simp [levelEulerDenominator] at hroot ⊢
      linear_combination hroot
    rw [hu]
    norm_num

/-! ## The separate doubled-pencil construction -/

/-- Receipt 335's doubled pencil: retain the `T_2` eigenvalue `lambda` and
replace the local norm term `2` by the level prime `p`. -/
def doubledPencil (p : ℕ) (lam : ℝ) (u : ℂ) : ℂ :=
  1 - (lam : ℂ) * u + (p : ℂ) * u ^ 2

/-- The `q=2` Ramanujan bound lifts to the doubled pencil's level norm:
`lambda^2 <= 8 <= 4p` for every `p>=2`. -/
theorem q2_bound_le_level_bound {p : ℕ} {lam : ℝ}
    (hp : 2 ≤ p) (hlam : lam ^ 2 ≤ 8) :
    lam ^ 2 ≤ 4 * (p : ℝ) := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  linarith

/-- Every doubled-pencil root satisfying its level bound is on the level
circle. This is the exact local RH statement in receipt 335(II). -/
theorem doubledPencil_root_on_circle {p : ℕ} {lam : ℝ} {u : ℂ}
    (hp : 0 < p) (hlam : lam ^ 2 ≤ 4 * (p : ℝ))
    (hroot : doubledPencil p lam u = 0) :
    (p : ℝ) * Complex.normSq u = 1 := by
  apply pencil_root_on_circle (q := (p : ℝ)) (lam := lam)
  · exact_mod_cast hp
  · exact hlam
  · exact hroot

/-- A nontrivial `T_2` eigenvalue satisfying `lambda^2 <= 8` lies on every
doubled level circle with `p>=2`. -/
theorem q2_doubledPencil_root_on_circle {p : ℕ} {lam : ℝ} {u : ℂ}
    (hp : 2 ≤ p) (hlam : lam ^ 2 ≤ 8)
    (hroot : doubledPencil p lam u = 0) :
    (p : ℝ) * Complex.normSq u = 1 := by
  apply doubledPencil_root_on_circle
  · omega
  · exact q2_bound_le_level_bound hp hlam
  · exact hroot

/-- The photon eigenvalue `3` joins the doubled local circle at every prime
level `p>=3`. -/
theorem photon_doubledPencil_root_on_circle {p : ℕ} {u : ℂ}
    (hp : 3 ≤ p) (hroot : doubledPencil p 3 u = 0) :
    (p : ℝ) * Complex.normSq u = 1 := by
  apply doubledPencil_root_on_circle (p := p) (lam := 3) (u := u)
  · omega
  · have hpR : (3 : ℝ) ≤ p := by exact_mod_cast hp
    norm_num
    linarith
  · exact hroot

/-- In the substitution `u=p^{-s}`, the doubled photon pencil therefore has
all of its roots on `Re s = 1/2`. -/
theorem photon_doubledPencil_root_re_eq_half {p : ℕ} {s : ℂ}
    (hp : 3 ≤ p)
    (hroot : doubledPencil p 3 ((p : ℂ) ^ (-s)) = 0) :
    s.re = 1 / 2 := by
  have hcircle := photon_doubledPencil_root_on_circle hp hroot
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hp)
  have hsqrt : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp0
  have hsqrt_sq : (Real.sqrt (p : ℝ)) ^ 2 = (p : ℝ) := Real.sq_sqrt hp0.le
  have hnorm_sq : ‖((p : ℂ) ^ (-s))‖ ^ 2 = 1 / (p : ℝ) := by
    rw [← Complex.normSq_eq_norm_sq]
    apply (eq_div_iff (ne_of_gt hp0)).2
    nlinarith
  have hinv_sq : (1 / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := by
    rw [div_pow, one_pow, hsqrt_sq]
  have hnorm : ‖((p : ℂ) ^ (-s))‖ = 1 / Real.sqrt (p : ℝ) := by
    have hleft : 0 ≤ ‖((p : ℂ) ^ (-s))‖ := norm_nonneg _
    have hright : 0 ≤ 1 / Real.sqrt (p : ℝ) := by positivity
    nlinarith [hnorm_sq, hinv_sq]
  have hp1 : (1 : ℝ) < p := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 3) hp)
  exact (circle_iff_re_eq_half (q := (p : ℝ)) hp1 s).mp hnorm

#print axioms level_operator_involution
#print axioms level_operator_commutes
#print axioms level_operator_fixes_photon
#print axioms BrandtHeckeCompatibility.toInvolutedHeckeTower
#print axioms wave_photon_eigen
#print axioms eq_level_or_coprime_of_pos_le
#print axioms wave_photon_eigen_through_level
#print axioms wave_row_sum_through_level
#print axioms HeckeEichlerMetric.toHeckeInnerProduct
#print axioms waveLaplacianQuadratic_nonneg_through_level
#print axioms waveLaplacianEnergy_nonneg_through_level
#print axioms vonMangoldtSqrtCoefficient_nonneg
#print axioms primePowerWaveEnergy_nonneg
#print axioms primePowerWaveEnergy_eq_fullWeightedPrimeEnergyTo
#print axioms wave_photon_eigen_at_prime_up_to_level
#print axioms exists_prime_base_in_wave_of_isPrimePow_le
#print axioms exists_prime_base_in_wave_of_vonMangoldt_ne_zero
#print axioms frobTrace_photon_at_prime_below_level
#print axioms frobSeries_eq_at_prime_below_level
#print axioms heightGram_photon_sq_through_level
#print axioms heightGram_nonneg_through_level
#print axioms finite_trace_wave_decomposition
#print axioms waveTrace_level_eq_one_add_cusp
#print axioms goldenWaveTrace_two
#print axioms goldenWaveTrace_level
#print axioms waveTrace_eq_photon_add_golden_add_complement
#print axioms finite_golden_prime_wave_decomposition
#print axioms primeWaveGram_nonneg
#print axioms goldenPolyaLevelResidual_tendsto
#print axioms rh_of_golden_prime_wave_dirichletMatch
#print axioms goldenPolyaCutoffResidual_tendsto
#print axioms goldenPrimeWaveClosure_of_residualMatch
#print axioms rh_of_golden_prime_wave_closure
#print axioms rh_of_golden_prime_wave_residualMatch
#print axioms norm_eq_one_of_levelEulerDenominator_eq_zero
#print axioms q2_bound_le_level_bound
#print axioms doubledPencil_root_on_circle
#print axioms q2_doubledPencil_root_on_circle
#print axioms photon_doubledPencil_root_on_circle
#print axioms photon_doubledPencil_root_re_eq_half

end

end RHClose.InvoluteQToP
