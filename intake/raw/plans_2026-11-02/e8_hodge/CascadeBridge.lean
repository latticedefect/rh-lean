import Mathlib
import Theorems.Thm_RH_Hub_leaf_iff_photonFree
import Theorems.Thm_RH_Hub_leaf_iff_mathlibRH
import Definitions.Def_RH_WeilParity_Sectors
import Theorems.Thm_RH_Thesis_Ramanujan167_frob167_comm
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
import Theorems.Thm_RH_Thesis_RicciBrandt167_M167R_quad_lower
import Theorems.Thm_RH_BrandtTower_T_level_pow_mul

/-!
# The cascade bridge: Tom's theory as one theorem (2026-11-02)
Tom: "this is my theory if you can make it happen". Intake file, not built with `lake`; checked with the lean-lsp
tools only. Mathlib plus the sealed hub, the level-167 Brandt nodes and `RH.BrandtTower`; nothing admitted, no native
evaluation (`decide +kernel` certificates only).

## Tom's theory (stated as his; the thesis files are `ExtremalityHalf.lean`, `SpinCountsByDecide.lean`,
`DimensionalTower.lean` in `new-physics/thesis_final`, read-only)
The Myers-Perry cascade `d = 8k` (`d = 8, 16, 24, 32`) matches the lattices `E8, D16+, Leech, BW32`, with spin counts
`4k - 1 = 3, 7, 11, 15`. At `d = 32` the count `15 = H(167) = dim B_2(167)`: the level-167 Brandt module. The photon
(Eisenstein / Eichler mass vector) of that finite positive model carries `zeta`. The bridge from the Weil windows into
these levels is what would give RH.

## What is proved here
**1. The photon carries zeta** (`sigmaAway`, `hecke_photon_eigen`, `LSeries_sigmaAway`, `photon_carries_zeta`).
`sigmaAway q n = sum_{d | n, q !| d} d` (`= zeta * (d -> d [q !| d])`, multiplicative; prime-power values and the Hecke
recursion proved). Abstract Hecke lemma: operators `T n` with `T 1 = 1`, coprime multiplicativity, the recursion
`T(p^{k+2}) = T p T(p^{k+1}) - p T(p^k)` for `p != q`, `T(q^k) = (T q)^k`, acting on `v` with `T p v = (p+1) v` (`p != q`)
and `T q v = v`, give `T n v = sigmaAway q n * v` for all `n >= 1`. L-series: for `Re s > 2`,
`sum sigmaAway(n) n^{-s} = zeta(s) zeta(s-1) (1 - q^{1-s})`. `photon_carries_zeta` combines them for any nonzero joint
eigenvector. `brandtTower_photon_all`: the sealed structure `RH.BrandtTower p` (Hecke family `T`, `T_rec`, `T_mul`,
photon law only for `n` prime to `p`) has `T n *v photon = sigmaAway p n . photon` for ALL `n >= 1`, by the abstract lemma
and the sealed `T_level_pow_mul`.
*Which Hecke operators the DAG actually has at level 167* (Theorems/ grep): the 2-Hecke matrix `brandt167 = B_2`
(`RH.Thesis.Ramanujan167.brandt167`, row sum 3, Eichler-self-adjoint, `brandt167_eq_card_isoNbr`) and the level
involution `frob167` (`Bridge167.level_eq_frob167`, conditional on a `Bridge167` datum; `frob167_comm`). No `T_3, T_5, ...`
at level 167 exists in the DAG, and no `RH.BrandtTower 167` instance; so the lemma is instantiated at level 167 only
at those two operators: `level167_photon_carries_sigma` (`T_2 photon = 3 photon`, `3 = sigmaAway 167 2`; `F photon = photon`,
`1 = sigmaAway 167 167`). The full-family statement at level 167 is a conditional on the missing `T_p`.

**2. The D16 rung** (`D16Rung`). The E8 chain is copied from `DLadder.lean` (`Theta_E8 = E_4`, `rE8 = 240 sigma_3`). New:
`hasSum_theta_q_pair` (`Theta^2 = sum r(m) q^m`, `r(m) = #{(v,w) in Z^8 x Z^8 : Q v + Q w = 2m}`), `thetaPairMF_eq`
(`Theta_{E8}^2 = E_8` as weight-8 level-one forms, via `E_4^2 = E_8` of `Doubling.lean` and `finrank_weight_eight`),
**`rPair_eq : r_{E8+E8}(n) = 480 sigma_7(n)`**, the weight-8 Mellin machinery (`DLadder`'s `Generic` with `4 -> 8`,
`u^{-8} -> u^{-16}`; `ThetaData8`, `thetaFE`, `Lambda_functional`, `hasMellin_periodizedReg`), `pair_thetaData`,
**`ZPair_eq_zeta : Z_{E8+E8}(s) = 480 2^{-s} zeta(s) zeta(s-7)` for `Re s > 8`**, the continuation
`ZPaircont_eq_Zfun7` (`w` not in `{0,1,8}`) and **`mellin_P16reg_eq_zero_iff_zeta`**: for `0 < Re s < 16`, `s != 2`,
`Mellin(P16 - u^{-16})(s) = 0 <-> zeta(s/2) = 0 or zeta(s/2 - 7) = 0`. `D16+` has the same theta series as `E8+E8`; it is
not constructed. As in `DLadder`, these are classical identities: they put the zeros of `zeta` (shifted by 7) in the
lattice spectrum and do not constrain where the zeros are.

**3. The theory as one theorem** (`CascadeLevel`, `level167`, `CascadeBridge`, `rh_of_cascadeBridge`).
`CascadeLevel` = finite natural Hodge model (photon, `HodgeHyp`, Fricke `F`, Hecke `T p` on the available primes).
`level167` is the level-167 model of `NaturalHodge` (`R^15`, `B = J - (3D - BD)`, `H` = Eichler mass, `F = frob167`,
`T 2 = B_2^T`) with its Hodge hypothesis from the sealed `M167R_quad_lower`. `CascadeBridge`: a directed tower of levels
with isometric transition maps compatible with `H, F, T`, whose first level is the level-167 model; for each support
`x > 1` an exhausting family `vis i x` of photon-free windows and LINEAR maps `U i x : vis i x -> V_i` with
`weilForm x g = -B_i(U g, U g)`, `U g` orthogonal to `H_i`, `F`-fixed, intertwining `heckeW` with `T p`, compatible with
the transition maps. **`rh_of_cascadeBridge : CascadeBridge -> RiemannHypothesis`** (through the sealed hub, as
`rh_of_natural_even`: the Hodge hypothesis at the level where the window is visible gives positivity). Only `hodge`,
`vis_exhaust`, `U_orth`, `U_weil` are used; Fricke/Hecke/transition fields are the naturality constraints.
**The rank caveat as theorems**: `rank_bound`, `window_rank_bound` (a finite level of dimension `n` carries at most
`n - 1` Weil-positive photon-free windows), `level167_window_rank_le_14`, `CascadeBridge.level_rank_bound`,
`CascadeBridge.dimension_unbounded` (if the Weil form has infinite rank on windows at a support, the levels' dimensions
are unbounded), `level167_not_whole_bridge`. Hence `vis` and the directed limit: no finite level sees all windows.

## Straight
* **The bridge is the open input.** No node constructs `U_N` with `weilForm = -B_N`. `rh_of_cascadeBridge` takes a
  `CascadeBridge` as hypothesis; its existence is RH-strength (a bridge gives RH). The converse (RH gives a bridge with
  finite-dimensional levels and first level 167) is NOT proved and not claimed. The Hodge hypothesis of the higher levels
  of the tower is part of the hypothesis (only level 167 is built).
* `Sigma = 1/2` in `ExtremalityHalf` is the algebraic identity `S/(d-2) = 1/2`; identification-grade in Tom's own tier,
  not used here and not a theorem about zeta.
* Level 167 alone cannot be the bridge (`level167_not_whole_bridge`): at most 14 Weil-positive directions.
* The Hecke lemma needs the full family `T_n` at the level; the DAG supplies `T_2` and the level involution only.
* The D16 rung identifies a zero set; it does not locate zeros. The cascade correspondence `d = 16 <-> D16+`, spin 7, is
  Tom's reading; the Lean content is `Theta_{E8}^2 = E_8` and the absorption iff.
-/

set_option linter.dupNamespace false

namespace RH.Plans.CascadeBridge

open ArithmeticFunction

/-! ## 1. The level-away divisor sum `σ₁^{(q)}` -/

section Arith

/-- `d ↦ d` if `q ∤ d`, else `0` (an arithmetic function: `0 ↦ 0` because `q ∣ 0`). -/
def awayId (q : ℕ) : ArithmeticFunction ℕ := ⟨fun d => if q ∣ d then 0 else d, by simp⟩

theorem awayId_apply (q d : ℕ) : awayId q d = if q ∣ d then 0 else d := rfl

/-- **`σ₁^{(q)} = ζ ∗ (d ↦ d·[q ∤ d])`**, i.e. `σ₁^{(q)}(n) = ∑_{d ∣ n, q ∤ d} d`. -/
def sigmaAway (q : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta * awayId q

/-- The divisor-sum form: `σ₁^{(q)}(n) = ∑_{d ∣ n, q ∤ d} d`. -/
theorem sigmaAway_eq_sum (q n : ℕ) :
    sigmaAway q n = ∑ d ∈ n.divisors.filter (fun d => ¬ q ∣ d), d := by
  rw [sigmaAway, zeta_mul_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun d _ => by simp [awayId_apply]

theorem awayId_isMultiplicative {q : ℕ} (hq : q.Prime) : (awayId q).IsMultiplicative := by
  refine ⟨by simp [awayId_apply, hq.one_lt.ne', Nat.dvd_one], ?_⟩
  intro m n hmn
  simp only [awayId_apply]
  have : q ∣ m * n ↔ q ∣ m ∨ q ∣ n := hq.dvd_mul
  by_cases hm : q ∣ m <;> by_cases hn : q ∣ n <;> simp [hm, hn, this]

theorem sigmaAway_isMultiplicative {q : ℕ} (hq : q.Prime) : (sigmaAway q).IsMultiplicative :=
  isMultiplicative_zeta.mul (awayId_isMultiplicative hq)

/-- Values on prime powers: `σ₁^{(q)}(p^k) = 1 + p + ⋯ + p^k` for `p ≠ q`, and `= 1` for `p = q`. -/
theorem sigmaAway_prime_pow {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (k : ℕ) :
    sigmaAway q (p ^ k) = if p = q then 1 else ∑ i ∈ Finset.range (k + 1), p ^ i := by
  rw [sigmaAway, zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  by_cases h : p = q
  · subst h
    rw [if_pos rfl, Finset.sum_eq_single 0]
    · simp [awayId_apply, hq.ne_one]
    · intro i _ hi
      have : p ∣ p ^ i := dvd_pow_self p hi
      simp [awayId_apply, this]
    · simp
  · rw [if_neg h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ¬ q ∣ p ^ i := fun hd => h ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)).symm
    simp [awayId_apply, this]

/-- `σ₁^{(q)}(1) = 1`. -/
theorem sigmaAway_one {q : ℕ} (hq : q.Prime) : sigmaAway q 1 = 1 := by
  rw [sigmaAway, zeta_mul_apply]
  simp [awayId_apply, hq.ne_one]

/-- The Hecke three-term recursion for `σ₁^{(q)}` at a prime `p ≠ q`:
`σ(p^{k+2}) = (p+1) σ(p^{k+1}) − p σ(p^k)` (as an identity in `ℤ`, hence in every ring). -/
theorem sigmaAway_rec {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q) (k : ℕ) :
    (sigmaAway q (p ^ (k + 2)) : ℤ) = ((p : ℤ) + 1) * sigmaAway q (p ^ (k + 1)) - (p : ℤ) * sigmaAway q (p ^ k) := by
  simp only [sigmaAway_prime_pow hq hp, if_neg hpq]
  push_cast
  have h2 : ∑ i ∈ Finset.range (k + 2 + 1), (p : ℤ) ^ i
      = ∑ i ∈ Finset.range (k + 1 + 1), (p : ℤ) ^ i + (p : ℤ) ^ (k + 2) := Finset.sum_range_succ _ (k + 2)
  have h1 : ∑ i ∈ Finset.range (k + 1 + 1), (p : ℤ) ^ i
      = ∑ i ∈ Finset.range (k + 1), (p : ℤ) ^ i + (p : ℤ) ^ (k + 1) := Finset.sum_range_succ _ (k + 1)
  rw [h2]
  rw [h1]
  ring

end Arith

/-! ## 2. The photon carries `σ₁^{(q)}`: the abstract Hecke lemma -/

section Hecke

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- `σ₁^{(q)}` satisfies the Hecke recursion in any ring. -/
theorem sigmaAway_rec_ring {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hpq : p ≠ q) (k : ℕ) :
    ((sigmaAway q (p ^ (k + 2)) : ℕ) : R) =
      ((p : R) + 1) * (sigmaAway q (p ^ (k + 1)) : ℕ) - (p : R) * (sigmaAway q (p ^ k) : ℕ) := by
  have := congrArg (Int.cast : ℤ → R) (sigmaAway_rec hq hp hpq k)
  push_cast at this
  exact this

/-- **A joint photon eigenvector of a Hecke family has eigenvalues `σ₁^{(q)}(n)`.** Let `T n` (`n ≥ 1`) be linear
operators on a module with `T 1 = id`, multiplicative on coprime arguments, with the three-term prime-power recursion
`T(p^{k+2}) = T p ∘ T(p^{k+1}) − p · T(p^k)` at every prime `p ≠ q`, and `T(q^k) = (T q)^k` at the level `q`. If
`v` is an eigenvector with `T p v = (p+1) v` for the primes `p ≠ q` and `T q v = v`, then `T n v = σ₁^{(q)}(n) v` for
every `n ≥ 1`, where `σ₁^{(q)}(n) = ∑_{d ∣ n, q ∤ d} d`. -/
theorem hecke_photon_eigen (T : ℕ → Module.End R M) {q : ℕ} (hq : q.Prime) (v : M)
    (hT1 : T 1 = 1)
    (hmul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n)
    (hrec : ∀ p k, p.Prime → p ≠ q → T (p ^ (k + 2)) = T p * T (p ^ (k + 1)) - (p : R) • T (p ^ k))
    (hpow : ∀ k, T (q ^ k) = T q ^ k)
    (hp : ∀ p, p.Prime → p ≠ q → T p v = ((p : R) + 1) • v)
    (hqv : T q v = v) :
    ∀ n, 0 < n → T n v = ((sigmaAway q n : ℕ) : R) • v := by
  -- prime powers
  have hpp : ∀ p k : ℕ, p.Prime → T (p ^ k) v = ((sigmaAway q (p ^ k) : ℕ) : R) • v := by
    intro p k hpr
    by_cases hpq : p = q
    · subst hpq
      rw [sigmaAway_prime_pow hq hpr, if_pos rfl, hpow]
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Module.End.mul_apply, hqv, ih]
    · -- the two-step induction
      have key : ∀ k, T (p ^ k) v = ((sigmaAway q (p ^ k) : ℕ) : R) • v ∧
          T (p ^ (k + 1)) v = ((sigmaAway q (p ^ (k + 1)) : ℕ) : R) • v := by
        intro k
        induction k with
        | zero =>
          refine ⟨by simp [hT1, sigmaAway_one hq], ?_⟩
          have h1 := sigmaAway_prime_pow hq hpr 1
          rw [pow_one] at h1
          rw [zero_add, pow_one]
          rw [hp p hpr hpq, h1, if_neg hpq]
          simp [Finset.sum_range_succ, add_comm]
        | succ k ih =>
          refine ⟨ih.2, ?_⟩
          rw [hrec p k hpr hpq, LinearMap.sub_apply, Module.End.mul_apply, ih.2, map_smul, hp p hpr hpq,
            LinearMap.smul_apply, ih.1, sigmaAway_rec_ring hq hpr hpq k, smul_smul, smul_smul, sub_smul]
          congr 2
          ring
      exact (key k).1
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hpr hk => intro _; exact hpp p k hpr
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; simp [hT1, sigmaAway_one hq]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [hmul a b hab, Module.End.mul_apply, ihb (by omega), map_smul, iha (by omega), smul_smul,
      (sigmaAway_isMultiplicative hq).map_mul_of_coprime hab, Nat.cast_mul, mul_comm]

end Hecke

/-! ## 3. The L-series of the photon eigenvalues: `ζ(s) ζ(s−1) (1 − q^{1−s})` -/

section LSer

open Complex

/-- The multiples-of-`q` part of the identity function: `n ↦ n·[q ∣ n]`. -/
def multId (q n : ℕ) : ℂ := if q ∣ n then (n : ℂ) else 0

theorem id_split (q n : ℕ) : (n : ℂ) = ((awayId q n : ℕ) : ℂ) + multId q n := by
  by_cases h : q ∣ n <;> simp [awayId_apply, multId, h]

theorem awayId_summable {q : ℕ} {s : ℂ} (hs : 2 < s.re) :
    LSeriesSummable (fun n => ((awayId q n : ℕ) : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
  by_cases h : q ∣ n <;> simp [awayId_apply, h, show (2 : ℝ) - 1 = 1 by norm_num]

theorem multId_summable {q : ℕ} {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (multId q) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
  by_cases h : q ∣ n <;> simp [multId, h, show (2 : ℝ) - 1 = 1 by norm_num]

theorem id_summable {s : ℂ} (hs : 2 < s.re) : LSeriesSummable (fun n => (n : ℂ)) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 2) hs ⟨1, fun n _ => ?_⟩
  simp [show (2 : ℝ) - 1 = 1 by norm_num]

/-- `L(n ↦ n, s) = ζ(s−1)` for `Re s > 2` (the `LSeries_id_eq_riemannZeta_sub_one` of `SigmaLocalization`). -/
theorem LSeries_id_eq {s : ℂ} (hs : 2 < s.re) : LSeries (fun n : ℕ => (n : ℂ)) s = riemannZeta (s - 1) := by
  have hs1 : 1 < (s - 1).re := by rw [Complex.sub_re, Complex.one_re]; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn), Complex.cpow_one]
    field_simp

/-- The multiples of the level contribute `q^{1−s} ζ(s−1)`. -/
theorem LSeries_multId {q : ℕ} (hq : q.Prime) {s : ℂ} (hs : 2 < s.re) :
    LSeries (multId q) s = (q : ℂ) ^ (1 - s) * riemannZeta (s - 1) := by
  have hq0 : q ≠ 0 := hq.ne_zero
  have hqc : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hinj : Function.Injective (fun m : ℕ => q * m) := fun a b h => Nat.eq_of_mul_eq_mul_left hq.pos h
  have hsupp : Function.support (LSeries.term (multId q) s) ⊆ Set.range (fun m : ℕ => q * m) := by
    intro n hn
    by_cases h : q ∣ n
    · obtain ⟨m, rfl⟩ := h; exact ⟨m, rfl⟩
    · exfalso; apply hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact LSeries.term_zero _ _
      · rw [LSeries.term_of_ne_zero hn0]; simp [multId, h]
  have key : ∀ m : ℕ, LSeries.term (multId q) s (q * m) =
      ((q : ℂ) ^ (1 - s)) * LSeries.term (fun n : ℕ => (n : ℂ)) s m := by
    intro m
    rcases eq_or_ne m 0 with rfl | hm
    · simp [LSeries.term_zero]
    · have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [LSeries.term_of_ne_zero (Nat.mul_ne_zero hq0 hm), LSeries.term_of_ne_zero hm]
      simp only [multId, dvd_mul_right, if_true, Nat.cast_mul]
      rw [Complex.natCast_mul_natCast_cpow, Complex.cpow_sub _ _ hqc, Complex.cpow_one]
      have h1 : (q : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; simp [hqc]
      have h2 : (m : ℂ) ^ s ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]; simp [hm']
      field_simp
  unfold LSeries
  rw [← hinj.tsum_eq hsupp]
  simp_rw [key]
  rw [tsum_mul_left]
  congr 1
  exact LSeries_id_eq hs

/-- **`L(d ↦ d·[q ∤ d], s) = ζ(s−1)(1 − q^{1−s})`** for `Re s > 2`. -/
theorem LSeries_awayId {q : ℕ} (hq : q.Prime) {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((awayId q n : ℕ) : ℂ)) s = riemannZeta (s - 1) * (1 - (q : ℂ) ^ (1 - s)) := by
  have h := LSeries_add (awayId_summable (q := q) hs) (multId_summable (q := q) hs)
  have e : ((fun n => ((awayId q n : ℕ) : ℂ)) + multId q) = fun n : ℕ => (n : ℂ) := by
    funext n; exact (id_split q n).symm
  rw [e, LSeries_id_eq hs, LSeries_multId hq hs] at h
  linear_combination -h

/-- **The L-series of the level-away divisor sum**: for `Re s > 2`,
`∑ σ₁^{(q)}(n) n^{−s} = ζ(s) ζ(s−1) (1 − q^{1−s})`. -/
theorem LSeries_sigmaAway {q : ℕ} (hq : q.Prime) {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => ((sigmaAway q n : ℕ) : ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) * (1 - (q : ℂ) ^ (1 - s)) := by
  have hs1 : 1 < s.re := by linarith
  have hsum_zeta : LSeriesSummable (fun n => (ArithmeticFunction.zeta n : ℂ)) s :=
    ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hs1
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hac : (fun n => ((awayId q n : ℕ) : ℂ)) = ⇑(↑(awayId q) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n => ((awayId q n : ℕ) : ℂ)) = (fun n => ((sigmaAway q n : ℕ) : ℂ)) := by
    rw [hzc, hac, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul, ← sigmaAway]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv, LSeries_convolution' hsum_zeta (awayId_summable hs),
    ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs1, LSeries_awayId hq hs]
  ring

end LSer

/-! ## 4. The photon carries `ζ` -/

section PhotonZeta

variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- **THE PHOTON CARRIES `ζ`.** Under the Hecke hypotheses of `hecke_photon_eigen`, a nonzero vector `v` with
`T p v = (p+1) v` (`p ≠ q`) and `T q v = v` has `T n v = c n · v` with `c n = σ₁^{(q)}(n)`, and the Dirichlet series of
the eigenvalues is `∑ c(n) n^{−s} = ζ(s) ζ(s−1) (1 − q^{1−s})` for `Re s > 2`. -/
theorem photon_carries_zeta (T : ℕ → Module.End ℝ M) {q : ℕ} (hq : q.Prime) (v : M) (hv : v ≠ 0)
    (hT1 : T 1 = 1)
    (hmul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n)
    (hrec : ∀ p k, p.Prime → p ≠ q → T (p ^ (k + 2)) = T p * T (p ^ (k + 1)) - (p : ℝ) • T (p ^ k))
    (hpow : ∀ k, T (q ^ k) = T q ^ k)
    (hp : ∀ p, p.Prime → p ≠ q → T p v = ((p : ℝ) + 1) • v)
    (hqv : T q v = v) (c : ℕ → ℝ) (hc : ∀ n, 0 < n → T n v = c n • v) {s : ℂ} (hs : 2 < s.re) :
    (∀ n, 0 < n → c n = (sigmaAway q n : ℝ)) ∧
      LSeries (fun n => (c n : ℂ)) s = riemannZeta s * riemannZeta (s - 1) * (1 - (q : ℂ) ^ (1 - s)) := by
  have hcs : ∀ n, 0 < n → c n = (sigmaAway q n : ℝ) := by
    intro n hn
    have h1 := hecke_photon_eigen T hq v hT1 hmul hrec hpow hp hqv n hn
    rw [hc n hn] at h1
    have : (c n - (sigmaAway q n : ℝ)) • v = 0 := by rw [sub_smul, h1, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hv
  refine ⟨hcs, ?_⟩
  rw [← LSeries_sigmaAway hq hs]
  refine LSeries_congr (fun {n} hn => ?_) s
  rw [hcs n (Nat.pos_of_ne_zero hn)]
  push_cast
  rfl

end PhotonZeta

/-! ## 5. The sealed `BrandtTower`: the photon eigenvalue at EVERY `n` (not only `n` prime to the level) -/

section BrandtTowerPhoton

open Matrix

/-- `σ₁(ℓ) = ℓ + 1` at a prime. -/
theorem sigma_one_prime {ℓ : ℕ} (hℓ : ℓ.Prime) : ArithmeticFunction.sigma 1 ℓ = ℓ + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hℓ]

/-- **The sealed Brandt tower carries `σ₁^{(p)}` on the photon at every `n ≥ 1`.** The DAG's `RH.BrandtTower p` has
the photon law `T n · photon = σ₁(n) · photon` only for `n` prime to the level `p` (`photon_eigen`); with `T_one`,
`T_mul`, `T_rec`, the sealed `T_level_pow_mul` and `photon_level` (`T p · photon = photon`), the abstract Hecke lemma
gives `T n · photon = σ₁^{(p)}(n) · photon` for ALL `n ≥ 1`. -/
theorem brandtTower_photon_all {p : ℕ} (B : RH.BrandtTower p) (n : ℕ) (hn : 0 < n) :
    B.T n *ᵥ RH.BrandtTower.photon B.H = ((sigmaAway p n : ℕ) : ℂ) • RH.BrandtTower.photon B.H := by
  let T : ℕ → Module.End ℂ (Fin B.H → ℂ) := fun n => Matrix.toLinAlgEquiv' (B.T n)
  have hT1 : T 1 = 1 := by simp only [T, B.T_one, map_one]
  have hmul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n := by
    intro m n h; simp only [T, B.T_mul m n h, map_mul]
  have hrec : ∀ ℓ k, ℓ.Prime → ℓ ≠ p → T (ℓ ^ (k + 2)) = T ℓ * T (ℓ ^ (k + 1)) - (ℓ : ℂ) • T (ℓ ^ k) := by
    intro ℓ k hℓ hne
    have h := B.T_rec ℓ k hℓ ((Nat.coprime_primes hℓ B.level_prime).mpr hne)
    simp only [T, h, map_sub, map_mul, map_smul, Complex.ofReal_natCast]
  have hpow : ∀ k, T (p ^ k) = T p ^ k := by
    intro k
    have h := RH.BrandtTower.T_level_pow_mul B k 1
    rw [mul_one, B.T_one, mul_one] at h
    simp only [T, h, map_pow]
  have hp : ∀ ℓ, ℓ.Prime → ℓ ≠ p → T ℓ (RH.BrandtTower.photon B.H) = ((ℓ : ℂ) + 1) • RH.BrandtTower.photon B.H := by
    intro ℓ hℓ hne
    have h := B.photon_eigen ℓ ((Nat.coprime_primes hℓ B.level_prime).mpr hne)
    simp only [T, Matrix.toLinAlgEquiv'_apply, h, sigma_one_prime hℓ]
    push_cast
    rfl
  have hqv : T p (RH.BrandtTower.photon B.H) = RH.BrandtTower.photon B.H := by
    simpa [T] using B.photon_level
  have := hecke_photon_eigen T B.level_prime (RH.BrandtTower.photon B.H) hT1 hmul hrec hpow hp hqv n hn
  simpa [T] using this

end BrandtTowerPhoton

/-! ## 6. The level-167 finite place (copied from `NaturalHodge.lean` §6; Mathlib plus the sealed Brandt nodes) -/

/-- The Hodge hypothesis for `(B, H)`: no class orthogonal to `H` has positive square. -/
def HodgeHyp {V : Type*} [AddCommGroup V] [Module ℝ V] (B : LinearMap.BilinForm ℝ V) (H : V) : Prop :=
  ∀ D : V, B D H = 0 → B D D ≤ 0

namespace L167

open Matrix RH.Thesis.Ramanujan167 RH.Thesis.DelignePSD167 RH.Thesis.BrandtData

/-- Integer form of the Eichler-symmetrised Brandt object `M = 3 D - B D` (`M167R` is its image in `ℝ`). -/
def Mz : Matrix (Fin 15) (Fin 15) ℤ :=
  (3 : ℤ) • RH.Thesis.BrandtData.D167 - RH.Thesis.BrandtData.B167 * RH.Thesis.BrandtData.D167

/-- The all-ones matrix. -/
def Jz : Matrix (Fin 15) (Fin 15) ℤ := Matrix.of fun _ _ => 1

/-- The Hodge kernel at level 167, integer form: `K = J - M`. -/
def Kz : Matrix (Fin 15) (Fin 15) ℤ := Jz - Mz

/-- Eichler `mass` vector (the photon of the dual picture), `Σ = 83`. -/
def massZ : Fin 15 → ℤ := mass167

-- Kernel-checked integer certificates (`decide`, no native evaluation).
theorem Mz_symm : Mzᵀ = Mz := by decide +kernel
theorem Kz_symm : Kzᵀ = Kz := by decide +kernel
theorem B_row_sum : RH.Thesis.BrandtData.B167 *ᵥ (fun _ => (1 : ℤ)) = fun _ => 3 := by decide +kernel
theorem B_K_comm : RH.Thesis.BrandtData.B167 * Kz = Kz * RH.Thesis.BrandtData.B167ᵀ := by decide +kernel
theorem Mz_mass : Mz *ᵥ massZ = 0 := by decide +kernel
theorem Bt_mass : RH.Thesis.BrandtData.B167ᵀ *ᵥ massZ = (3 : ℤ) • massZ := by decide +kernel
theorem D_frob : ∀ i, eichlerWeights (frob167 i) = eichlerWeights i := by decide
theorem frob_invol : ∀ i, frob167 (frob167 i) = i := by decide
theorem mass_frob : ∀ i, mass167 (frob167 i) = mass167 i := by decide
theorem mass_sum : ∑ i, mass167 i = 83 := by decide

/-! ### Certificates for the Fricke/Hecke fields (integer, kernel-checked) -/

theorem Kz_frob : Kz.submatrix frob167 frob167 = Kz := by decide +kernel
theorem Bt_frob : (RH.Thesis.BrandtData.B167ᵀ).submatrix frob167 frob167 = RH.Thesis.BrandtData.B167ᵀ := by
  decide +kernel
theorem Kz_mass : Kz *ᵥ massZ = fun _ => 83 := by decide +kernel
theorem Kz_eq : Kz = Jz - Mz := rfl

/-! ### The real model -/

/-- The cast `ℤ`-matrices `→ ℝ`-matrices, as a ring homomorphism. -/
abbrev φ : Matrix (Fin 15) (Fin 15) ℤ →+* Matrix (Fin 15) (Fin 15) ℝ := (Int.castRingHom ℝ).mapMatrix

/-- The real Hodge kernel at level 167. -/
def Kr : Matrix (Fin 15) (Fin 15) ℝ := φ Kz
/-- The Brandt matrix `B₂(167)` over `ℝ`. -/
def Br : Matrix (Fin 15) (Fin 15) ℝ := φ RH.Thesis.BrandtData.B167
/-- The Eichler mass vector over `ℝ`: the photon `H`. -/
def massR : Fin 15 → ℝ := fun i => (mass167 i : ℝ)

/-- Transfer of an integer `mulVec` identity to `ℝ`. -/
theorem cast_mulVec (A : Matrix (Fin 15) (Fin 15) ℤ) (v w : Fin 15 → ℤ) (v' w' : Fin 15 → ℝ)
    (hv : ∀ i, (v i : ℝ) = v' i) (hw : ∀ i, (w i : ℝ) = w' i) (h : A *ᵥ v = w) : φ A *ᵥ v' = w' := by
  have hv' : v' = fun i => (v i : ℝ) := funext fun i => (hv i).symm
  subst hv'
  funext i
  have := RingHom.map_mulVec (Int.castRingHom ℝ) A v i
  rw [h] at this
  rw [← hw i]
  exact this.symm

theorem M167R_eq : M167R = φ Mz := by
  have h1 : φ RH.Thesis.BrandtData.D167 = D167R := rfl
  have h2 : φ RH.Thesis.BrandtData.B167 = B167R := rfl
  unfold Mz M167R
  rw [map_sub, map_zsmul, map_mul, h1, h2]
  congr 1
  simpa using (Int.cast_smul_eq_zsmul ℝ 3 D167R)

theorem Kr_eq : Kr = Matrix.of (fun _ _ => (1 : ℝ)) - M167R := by
  rw [M167R_eq, Kr, Kz_eq, map_sub]
  congr 1
  ext i j; simp [Jz]

theorem Kr_symm : Krᵀ = Kr := by
  have := congrArg φ Kz_symm
  have h2 : (φ Kz)ᵀ = φ Kzᵀ := Matrix.transpose_map
  unfold Kr; rw [h2]; exact this

theorem M167R_symm : M167Rᵀ = M167R := by
  rw [M167R_eq]
  have := congrArg φ Mz_symm
  have h2 : (φ Mz)ᵀ = φ Mzᵀ := Matrix.transpose_map
  rw [h2]; exact this

theorem M167R_mass : M167R *ᵥ massR = 0 := by
  rw [M167R_eq]
  exact cast_mulVec Mz massZ 0 massR 0 (fun i => rfl) (fun i => by simp) Mz_mass

theorem Kr_mass : Kr *ᵥ massR = fun _ => 83 :=
  cast_mulVec Kz massZ (fun _ => 83) massR _ (fun i => rfl) (fun i => by simp) Kz_mass

theorem Brt_eq : Brᵀ = φ (RH.Thesis.BrandtData.B167ᵀ) := by
  unfold Br; exact Matrix.transpose_map

theorem Br_Kr_comm : Br * Kr = Kr * Brᵀ := by
  have := congrArg φ B_K_comm
  rw [map_mul, map_mul] at this
  rw [Brt_eq]; exact this

theorem Brt_mass : Brᵀ *ᵥ massR = (3 : ℝ) • massR := by
  rw [Brt_eq]
  exact cast_mulVec _ massZ ((3 : ℤ) • massZ) massR _ (fun i => rfl)
    (fun i => by simp [massZ, massR]) Bt_mass

theorem Kr_frob : Kr.submatrix frob167 frob167 = Kr := by
  have := congrArg φ Kz_frob
  have h2 : (φ Kz).submatrix frob167 frob167 = φ (Kz.submatrix frob167 frob167) := Matrix.submatrix_map _ _ _ _
  unfold Kr; rw [h2]; exact this

theorem Brt_frob : (Brᵀ).submatrix frob167 frob167 = Brᵀ := by
  rw [Brt_eq]
  have := congrArg φ Bt_frob
  have h2 : (φ (RH.Thesis.BrandtData.B167ᵀ)).submatrix frob167 frob167
      = φ ((RH.Thesis.BrandtData.B167ᵀ).submatrix frob167 frob167) := Matrix.submatrix_map _ _ _ _
  rw [h2]; exact this

/-- `A *ᵥ (y ∘ σ) = (A *ᵥ y) ∘ σ` for a `σ`-invariant matrix. -/
theorem mulVec_frob (A : Matrix (Fin 15) (Fin 15) ℝ) (h : A.submatrix frob167 frob167 = A) (y : Fin 15 → ℝ) :
    A *ᵥ (fun j => y (frob167 j)) = fun i => (A *ᵥ y) (frob167 i) := by
  funext i
  simp only [mulVec, dotProduct]
  rw [← Equiv.sum_comp frob167 (fun j => A (frob167 i) j * y j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := congrFun (congrFun h i) j
  simp only [submatrix_apply] at this
  rw [this]

/-- **The level-167 Hodge form** `B(x, y) = x ⬝ K y` with `K = J - M` (`M = 3D - BD`, `J` = all ones):
`B(x, y) = (Σ x)(Σ y) - x ⬝ M y`. One positive direction (the photon `mass`), `-M` negative semidefinite. -/
noncomputable def BH : LinearMap.BilinForm ℝ (Fin 15 → ℝ) := Matrix.toBilin' Kr

theorem BH_apply (x y : Fin 15 → ℝ) : BH x y = x ⬝ᵥ (Kr *ᵥ y) := by
  simp [BH, Matrix.toBilin'_apply']

theorem BH_apply' (x y : Fin 15 → ℝ) : BH x y = (∑ i, x i) * (∑ i, y i) - x ⬝ᵥ (M167R *ᵥ y) := by
  have hJ : (Matrix.of (fun (_ : Fin 15) (_ : Fin 15) => (1 : ℝ))) *ᵥ y = fun _ => ∑ j, y j := by
    funext i; simp [mulVec, dotProduct]
  rw [BH_apply, Kr_eq, Matrix.sub_mulVec, dotProduct_sub, hJ]
  simp [dotProduct, Finset.sum_mul]

/-- The Fricke / Atkin-Lehner involution at level 167: `x ↦ x ∘ frob167`. -/
noncomputable def F167 : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) := LinearMap.funLeft ℝ ℝ frob167

/-- The Hecke operator `T_2` at level 167: `x ↦ B₂ᵀ x`. -/
noncomputable def T167 : (Fin 15 → ℝ) →ₗ[ℝ] (Fin 15 → ℝ) := Matrix.toLin' Brᵀ

theorem F167_apply (x : Fin 15 → ℝ) : F167 x = fun i => x (frob167 i) := rfl

theorem T167_apply (x : Fin 15 → ℝ) : T167 x = Brᵀ *ᵥ x := by simp [T167]

theorem BH_symm (x y : Fin 15 → ℝ) : BH x y = BH y x := by
  rw [BH_apply, BH_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Kr_symm, dotProduct_comm]

theorem sum_massR : ∑ i, massR i = 83 := by
  have := mass_sum
  unfold massR
  exact_mod_cast this

theorem BH_pos : 0 < BH massR massR := by
  rw [BH_apply, Kr_mass]
  simp only [dotProduct]
  rw [← Finset.sum_mul, sum_massR]
  norm_num

theorem BH_mass_right (D : Fin 15 → ℝ) : BH D massR = 83 * ∑ i, D i := by
  rw [BH_apply, Kr_mass]
  simp [dotProduct, ← Finset.sum_mul, mul_comm]

/-- `M = 3D - BD` is positive semidefinite, from the sealed quadratic lower bound on `mass^perp` plus `M · mass = 0`. -/
theorem M_psd (x : Fin 15 → ℝ) : 0 ≤ x ⬝ᵥ (M167R *ᵥ x) := by
  have hm0 : massR ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [massR, mass167] at this
  have hs : 0 < massR ⬝ᵥ massR := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) ?_
    intro h
    exact hm0 (dotProduct_self_eq_zero.mp h.symm)
  set a := (massR ⬝ᵥ x) / (massR ⬝ᵥ massR) with ha
  set y := x - a • massR with hy
  have hmy : massR ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, smul_eq_mul, ha]
    field_simp
    ring
  have hx : x = y + a • massR := by rw [hy]; abel
  have h2 : massR ⬝ᵥ (M167R *ᵥ y) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, M167R_symm, M167R_mass]; simp
  have hq := RH.Thesis.RicciBrandt167.M167R_quad_lower y hmy
  have hyy : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hc : 0 ≤ 3 - 2 * Real.sqrt 2 := by
    have : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hyM : 0 ≤ y ⬝ᵥ (M167R *ᵥ y) := le_trans (mul_nonneg hc hyy) hq
  have hmassM : massR ⬝ᵥ (M167R *ᵥ massR) = 0 := by rw [M167R_mass]; simp
  have hyMm : y ⬝ᵥ (M167R *ᵥ massR) = 0 := by rw [M167R_mass]; simp
  rw [hx, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
    smul_dotProduct, dotProduct_smul, dotProduct_smul, hyMm, h2, hmassM]
  simpa using hyM

/-- **The finite-place Hodge hypothesis at level 167.** `HodgeHyp (BH, mass)`: any class `B`-orthogonal to the photon has
non-positive square. (From the sealed `M167R_quad_lower`.) -/
theorem BH_hodge (D : Fin 15 → ℝ) (hD : BH D massR = 0) : BH D D ≤ 0 := by
  rw [BH_mass_right] at hD
  have hsum : ∑ i, D i = 0 := by linarith
  rw [BH_apply', hsum]
  have := M_psd D
  linarith

theorem F167_invol (x : Fin 15 → ℝ) : F167 (F167 x) = x := by
  funext i; simp [F167_apply, frob_invol]

theorem F167_isom (x y : Fin 15 → ℝ) : BH (F167 x) (F167 y) = BH x y := by
  rw [BH_apply, BH_apply, F167_apply, F167_apply, mulVec_frob Kr Kr_frob]
  simp only [dotProduct]
  exact Equiv.sum_comp frob167 (fun i => x i * (Kr *ᵥ y) i)

theorem F167_H : F167 massR = massR := by
  funext i; simp [F167_apply, massR, mass_frob]

theorem T167_selfAdj (x y : Fin 15 → ℝ) : BH (T167 x) y = BH x (T167 y) := by
  rw [BH_apply, BH_apply, T167_apply, T167_apply, Matrix.mulVec_transpose (A := Br) (x := x),
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Br_Kr_comm]

theorem T167_F (x : Fin 15 → ℝ) : T167 (F167 x) = F167 (T167 x) := by
  rw [T167_apply, T167_apply, F167_apply, F167_apply, mulVec_frob Brᵀ Brt_frob]

theorem T167_H : T167 massR = (3 : ℝ) • massR := by
  rw [T167_apply, Brt_mass]

end L167

/-! ## 7. A level of the cascade, and the level-167 instance -/

section Cascade

open RH.Thesis

/-- **A level of the cascade**: a finite natural Hodge model with the Hecke data that is actually available. The photon
`H` has positive square and the Hodge hypothesis holds (`hodge`); `F` is the Fricke / Atkin-Lehner involution (a
`B`-isometry fixing `H`: at the level `q = level` the Hecke operator `T_q` is `F` and the photon eigenvalue is
`1 = σ₁^{(q)}(q)`); `T p` for `p ∈ primes` (primes other than the level) is `B`-self-adjoint, commutes with `F`, and has
photon eigenvalue `p + 1 = σ₁^{(q)}(p)`. `primes` is the set of primes for which a Hecke operator is supplied (at level 167,
`primes = {2}`: the DAG has only `T₂`). -/
structure CascadeLevel where
  V : Type
  [acg : AddCommGroup V]
  [mod : Module ℝ V]
  B : LinearMap.BilinForm ℝ V
  H : V
  F : V →ₗ[ℝ] V
  T : ℕ → V →ₗ[ℝ] V
  level : ℕ
  level_prime : level.Prime
  primes : Set ℕ
  primes_prime : ∀ p ∈ primes, p.Prime ∧ p ≠ level
  symm : ∀ a b, B a b = B b a
  pos : 0 < B H H
  hodge : HodgeHyp B H
  F_invol : ∀ v, F (F v) = v
  F_isom : ∀ a b, B (F a) (F b) = B a b
  F_H : F H = H
  T_selfAdj : ∀ p ∈ primes, ∀ a b, B (T p a) b = B a (T p b)
  T_F : ∀ p ∈ primes, ∀ a, T p (F a) = F (T p a)
  T_H : ∀ p ∈ primes, T p H = ((p : ℝ) + 1) • H

attribute [instance] CascadeLevel.acg CascadeLevel.mod

/-- **The level-167 finite place as a cascade level**: `V = ℝ¹⁵` (the 15 supersingular classes), `B = J − (3D − BD)`,
photon `H` = the Eichler mass vector (sum 83), `F` = `frob167`, `T 2 = B₂ᵀ` (the only Hecke operator in the DAG),
`primes = {2}`. The Hodge hypothesis is the sealed `M167R_quad_lower` (via `L167.BH_hodge`). -/
noncomputable def level167 : CascadeLevel where
  V := Fin 15 → ℝ
  B := L167.BH
  H := L167.massR
  F := L167.F167
  T := fun _ => L167.T167
  level := 167
  level_prime := by norm_num
  primes := {2}
  primes_prime := fun p hp => by
    rw [Set.mem_singleton_iff.mp hp]; exact ⟨Nat.prime_two, by norm_num⟩
  symm := L167.BH_symm
  pos := L167.BH_pos
  hodge := fun D hD => L167.BH_hodge D hD
  F_invol := L167.F167_invol
  F_isom := L167.F167_isom
  F_H := L167.F167_H
  T_selfAdj := fun _ _ => L167.T167_selfAdj
  T_F := fun _ _ => L167.T167_F
  T_H := fun p hp => by
    rw [Set.mem_singleton_iff.mp hp, L167.T167_H]; norm_num

/-- `σ₁^{(167)}(2) = 3`. -/
theorem sigmaAway_167_two : sigmaAway 167 2 = 3 := by
  rw [sigmaAway_eq_sum]; decide

/-- `σ₁^{(167)}(167) = 1` (the level contributes only the divisor `1`). -/
theorem sigmaAway_167_167 : sigmaAway 167 167 = 1 := by
  have := sigmaAway_prime_pow (q := 167) (p := 167) (by norm_num) (by norm_num) 1
  simpa using this

/-- **The photon of the level-167 model carries `σ₁^{(167)}` at the two Hecke operators the DAG has.**
`T₂ · photon = 3 · photon` with `3 = σ₁^{(167)}(2)`, and the level involution (`F = frob167`, the Hecke operator `T₁₆₇`)
fixes the photon, with `1 = σ₁^{(167)}(167)`. -/
theorem level167_photon_carries_sigma :
    level167.T 2 level167.H = ((sigmaAway 167 2 : ℕ) : ℝ) • level167.H ∧
      level167.F level167.H = ((sigmaAway 167 167 : ℕ) : ℝ) • level167.H := by
  refine ⟨?_, ?_⟩
  · rw [sigmaAway_167_two]
    have := level167.T_H 2 (Set.mem_singleton 2)
    rw [this]; norm_num
  · rw [sigmaAway_167_167, level167.F_H]; simp

/-- Level 167 has dimension 15. -/
theorem level167_finrank : Module.finrank ℝ level167.V = 15 := by
  show Module.finrank ℝ (Fin 15 → ℝ) = 15
  simp

instance : FiniteDimensional ℝ level167.V := by
  show FiniteDimensional ℝ (Fin 15 → ℝ)
  infer_instance

end Cascade

/-! ## 8. The rank caveat: one finite level carries at most `n − 1` Weil-positive directions -/

section Rank

open RH.Thesis

/-- **Linear-algebra core of the rank caveat.** If `T : ℝᵐ → V` is a linear map into a finite-dimensional space with a
form `B` such that `B(Tv, Tv) < 0` for all `v ≠ 0`, and `B(H, H) > 0`, then `m + 1 ≤ dim V`: `T` is injective, and `H`
(of positive square) lies outside its range, so range `⊕` `ℝH` has dimension `m + 1`. -/
theorem rank_bound {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (H : V) (hpos : 0 < B H H) {m : ℕ}
    (T : (Fin m → ℝ) →ₗ[ℝ] V) (hneg : ∀ v : Fin m → ℝ, v ≠ 0 → B (T v) (T v) < 0) :
    m + 1 ≤ Module.finrank ℝ V := by
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    by_contra hne
    have := hneg v hne
    rw [hv] at this
    simp at this
  have hH : H ∉ LinearMap.range T := by
    rintro ⟨v, hv⟩
    by_cases h0 : v = 0
    · subst h0
      rw [_root_.map_zero] at hv
      rw [← hv] at hpos
      simp at hpos
    · have := hneg v h0
      rw [hv] at this
      linarith
  have hH0 : H ≠ 0 := by
    intro h
    exact hH (h ▸ Submodule.zero_mem _)
  have hdisj : Disjoint (LinearMap.range T) (Submodule.span ℝ {H}) := by
    rw [Submodule.disjoint_def]
    intro y hy hy'
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy'
    by_cases ha : a = 0
    · simp [ha]
    · exfalso
      apply hH
      have := Submodule.smul_mem _ a⁻¹ hy
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (Submodule.span ℝ {H})
  rw [disjoint_iff.mp hdisj, finrank_bot, finrank_span_singleton hH0,
    LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun] at h1
  have h2 := Submodule.finrank_le (LinearMap.range T ⊔ Submodule.span ℝ {H})
  omega

/-- **The rank caveat for windows.** Let `U : S → V` be linear on a space `S` of test functions, with
`weilForm x g = −B(Ug, Ug)` on `S`, `V` finite-dimensional and `B(H,H) > 0`. If `g₁, …, g_m ∈ S` have positive Weil
form on every nonzero combination (the Weil Gram of the family is positive definite), then `m + 1 ≤ dim V`. -/
theorem window_rank_bound {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (H : V) (hpos : 0 < B H H) {x : ℝ} (S : Submodule ℝ (ℝ → ℝ))
    (U : S →ₗ[ℝ] V) (hweil : ∀ g : S, weilForm x g = -(B (U g) (U g)))
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, g i ∈ S)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ i, v i • g i)) :
    m + 1 ≤ Module.finrank ℝ V := by
  let f : Fin m → S := fun i => ⟨g i, hg i⟩
  let T : (Fin m → ℝ) →ₗ[ℝ] V := U ∘ₗ Fintype.linearCombination ℝ f
  refine rank_bound B H hpos T ?_
  intro v hv
  have hc : ((Fintype.linearCombination ℝ f v : S) : ℝ → ℝ) = ∑ i, v i • g i := by
    simp [Fintype.linearCombination_apply, f]
  have h1 := hweil (Fintype.linearCombination ℝ f v)
  rw [hc] at h1
  have h2 := hpd v hv
  show B (U (Fintype.linearCombination ℝ f v)) (U (Fintype.linearCombination ℝ f v)) < 0
  linarith

/-- **Level 167 carries at most 14 Weil-positive photon-free windows.** For any linear `U` from a space of test
functions into the level-167 model (`ℝ¹⁵`, Hodge form `L167.BH`, photon `L167.massR`) with `weilForm x g = −B(Ug, Ug)`, a
family of `m` windows with positive-definite Weil Gram has `m ≤ 14`. -/
theorem level167_window_rank_le_14 {x : ℝ} (S : Submodule ℝ (ℝ → ℝ)) (U : S →ₗ[ℝ] level167.V)
    (hweil : ∀ g : S, weilForm x g = -(level167.B (U g) (U g)))
    {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ i, g i ∈ S)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ i, v i • g i)) : m ≤ 14 := by
  have h := window_rank_bound level167.B level167.H level167.pos S U hweil g hg hpd
  rw [level167_finrank] at h
  omega

end Rank

/-! ## 9. The theory as one theorem -/

section Bridge

open RH.Thesis

/-- The Hecke operator on windows in the centred log chart (`NaturalHodge.heckeW`): `T_p g = √p (g(w + log p) + g(w − log p))`. -/
noncomputable def heckeW (p : ℕ) (g : ℝ → ℝ) : ℝ → ℝ :=
  fun w => Real.sqrt p * (g (w + Real.log p) + g (w - Real.log p))

/-- **The cascade bridge.** A directed tower of cascade levels (finite natural Hodge models: photon, Hodge hypothesis,
Fricke, Hecke) with isometric transition maps compatible with `H`, `F`, `T`; whose first level is the level-167 Brandt
model; and, for each support `x > 1`, an exhausting family of spaces `vis i x` of photon-free windows ("what level `i`
can see at support `x`") with LINEAR maps `U i x : vis i x → V_i` such that
`weilForm x g = −B_i(U g, U g)` and `B_i(U g, H_i) = 0` (the bridge: the Weil form IS minus the Hodge form),
`U g` is Fricke-fixed and intertwines `heckeW` with `T p`, and the `U`'s are compatible with the transition maps.
Why `vis` and not "all windows at level `i` large": by `window_rank_bound` a finite level of dimension `n` carries at
most `n − 1` Weil-positive directions, so a finite level cannot see all windows at support `x`; the exhaustion
`vis_exhaust` is the directed limit. -/
structure CascadeBridge where
  ι : Type
  [pre : Preorder ι]
  [dir : IsDirected ι (· ≤ ·)]
  L : ι → CascadeLevel
  e : ∀ {i j : ι}, i ≤ j → (L i).V →ₗ[ℝ] (L j).V
  e_id : ∀ {i : ι} (h : i ≤ i) (v : (L i).V), e h v = v
  e_comp : ∀ {i j k : ι} (h₁ : i ≤ j) (h₂ : j ≤ k) (v : (L i).V), e h₂ (e h₁ v) = e (h₁.trans h₂) v
  e_B : ∀ {i j : ι} (h : i ≤ j) (a b : (L i).V), (L j).B (e h a) (e h b) = (L i).B a b
  e_H : ∀ {i j : ι} (h : i ≤ j), e h (L i).H = (L j).H
  e_F : ∀ {i j : ι} (h : i ≤ j) (v : (L i).V), e h ((L i).F v) = (L j).F (e h v)
  e_T : ∀ {i j : ι} (h : i ≤ j) (p : ℕ), p ∈ (L i).primes → p ∈ (L j).primes →
    ∀ v : (L i).V, e h ((L i).T p v) = (L j).T p (e h v)
  first : ι
  first_le : ∀ i, first ≤ i
  first_eq : ∃ φ : (L first).V ≃ₗ[ℝ] (Fin 15 → ℝ),
    (∀ a b, (L first).B a b = L167.BH (φ a) (φ b)) ∧ φ (L first).H = L167.massR
  vis : ι → ℝ → Submodule ℝ (ℝ → ℝ)
  vis_window : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g ∈ vis i x, IsWindow x g ∧ poleMoment g = 0
  vis_mono : ∀ {i j : ι}, i ≤ j → ∀ x, vis i x ≤ vis j x
  vis_exhaust : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → ∃ i, g ∈ vis i x
  U : ∀ (i : ι) (x : ℝ), vis i x →ₗ[ℝ] (L i).V
  U_orth : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g : vis i x, (L i).B (U i x g) (L i).H = 0
  U_weil : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g : vis i x, weilForm x g = -((L i).B (U i x g) (U i x g))
  U_F : ∀ (i : ι) (x : ℝ), 1 < x → ∀ g : vis i x, (L i).F (U i x g) = U i x g
  U_T : ∀ (i : ι) (x : ℝ), 1 < x → ∀ p ∈ (L i).primes, ∀ g h : vis i x,
    (h : ℝ → ℝ) = heckeW p g → U i x h = (L i).T p (U i x g)
  U_compat : ∀ {i j : ι} (h : i ≤ j) (x : ℝ) (g : vis i x),
    e h (U i x g) = U j x (Submodule.inclusion (vis_mono h x) g)

attribute [instance] CascadeBridge.pre CascadeBridge.dir

/-- **THE THEORY AS ONE THEOREM: a cascade bridge proves Mathlib's Riemann Hypothesis.** Every photon-free window `g`
at support `x` is visible at some level `i` (`vis_exhaust`); there `weilForm x g = −B_i(U g, U g)` with `U g ⟂ H_i`, and
the Hodge hypothesis of the finite level `i` gives `B_i(U g, U g) ≤ 0`; so `weilForm x g ≥ 0`, which is the sealed
photon-free positivity, equivalent through the hub to `RiemannHypothesis`. Only the Hodge hypothesis of the levels
(proved at level 167 from `M167R_quad_lower`; the higher levels are part of the hypothesis) and the exhausting linear
maps `U` enter; Fricke, Hecke and the transition maps are the naturality constraints (not used by this proof, they make
`U` a genuine linear object rather than the vacuous diagonal `g ↦ √weilForm g`). -/
theorem rh_of_cascadeBridge (C : CascadeBridge) : _root_.RiemannHypothesis := by
  rw [← RH.Hub.leaf_iff_mathlibRH, RH.Hub.leaf_iff_photonFree]
  intro x hx g hg hM
  obtain ⟨i, hi⟩ := C.vis_exhaust x hx g hg hM
  have h := C.U_weil i x hx ⟨g, hi⟩
  have h2 := (C.L i).hodge (C.U i x ⟨g, hi⟩) (C.U_orth i x hx ⟨g, hi⟩)
  have h3 : weilForm x g = -((C.L i).B (C.U i x ⟨g, hi⟩) (C.U i x ⟨g, hi⟩)) := h
  linarith

/-- **Any single finite level of dimension `n` sees at most `n − 1` independent Weil-positive photon-free windows
at one support.** (The tower form of `window_rank_bound`.) -/
theorem CascadeBridge.level_rank_bound (C : CascadeBridge) (i : C.ι) [FiniteDimensional ℝ (C.L i).V] {x : ℝ}
    (hx : 1 < x) {m : ℕ} (g : Fin m → ℝ → ℝ) (hg : ∀ k, g k ∈ C.vis i x)
    (hpd : ∀ v : Fin m → ℝ, v ≠ 0 → 0 < weilForm x (∑ k, v k • g k)) :
    m + 1 ≤ Module.finrank ℝ (C.L i).V :=
  window_rank_bound (C.L i).B (C.L i).H (C.L i).pos (C.vis i x) (C.U i x) (C.U_weil i x hx) g hg hpd

/-- **The bridge must use the infinite tower.** Suppose the levels are finite-dimensional and the Weil form has
infinite rank on photon-free windows at a support `x > 1`: there are windows `g₀, g₁, …` with positive Weil form on
every nonzero finite combination. Then the dimensions of the levels of any bridge are unbounded: for every `m` some level
has `m + 1 ≤ dim V_i`. In particular no single finite level (e.g. level 167, `dim = 15`) can be the whole bridge. -/
theorem CascadeBridge.dimension_unbounded (C : CascadeBridge) [hfin : ∀ i, FiniteDimensional ℝ (C.L i).V]
    {x : ℝ} (hx : 1 < x) (g : ℕ → ℝ → ℝ) (hg : ∀ k, IsWindow x (g k)) (hM : ∀ k, poleMoment (g k) = 0)
    (hpd : ∀ (m : ℕ) (v : Fin m → ℝ), v ≠ 0 → 0 < weilForm x (∑ k, v k • g k.val))
    (m : ℕ) : ∃ i, m + 1 ≤ Module.finrank ℝ (C.L i).V := by
  have hex : ∀ k, ∃ i, g k ∈ C.vis i x := fun k => C.vis_exhaust x hx (g k) (hg k) (hM k)
  choose idx hidx using hex
  classical
  have : Nonempty C.ι := ⟨C.first⟩
  obtain ⟨M, hM'⟩ := Finset.exists_le (Finset.univ.image (fun k : Fin m => idx k.val))
  refine ⟨M, ?_⟩
  refine C.level_rank_bound M hx (fun k : Fin m => g k.val) (fun k => ?_) (hpd m)
  exact C.vis_mono (hM' _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) x (hidx k.val)

/-- **Level 167 alone is not the bridge.** If the Weil form has infinite rank on photon-free windows at some support, no
linear map into the level-167 model realises `weilForm = −B` on a space containing the whole family: the family cannot
have more than 14 members. -/
theorem level167_not_whole_bridge {x : ℝ} (S : Submodule ℝ (ℝ → ℝ)) (U : S →ₗ[ℝ] level167.V)
    (hweil : ∀ g : S, weilForm x g = -(level167.B (U g) (U g))) (g : ℕ → ℝ → ℝ) (hg : ∀ k, g k ∈ S)
    (hpd : ∀ (m : ℕ) (v : Fin m → ℝ), v ≠ 0 → 0 < weilForm x (∑ k, v k • g k.val)) : False := by
  have := level167_window_rank_le_14 S U hweil (m := 15) (fun k : Fin 15 => g k.val) (fun k => hg k.val) (hpd 15)
  omega

end Bridge

/-! ## 10. The D16 rung: `Θ_{E8⊕E8} = Θ_{E8}² = E₈`

The E8 chain below (§10.1) is copied verbatim from `DLadder.lean` (Products, Theta1, Lattice, Gram, the E8 data,
the `Main` identities it needs, and `ThetaOnH`); only the weight-4 Mellin machinery of `DLadder` is dropped (the
weight-8 version for `E8 ⊕ E8` is rebuilt in §10.2). -/

namespace D16Rung

open Real MeasureTheory Filter Topology Asymptotics

set_option linter.unusedSectionVars false

/-! ### 10.1 The E8 chain (copied from `DLadder.lean`) -/

section Products

/-- `∑_{y ∈ ℤⁿ} ∏ᵢ g(yᵢ) = (∑_k g k)ⁿ` for absolutely summable `g`. -/
lemma hasSum_pi_prod (n : ℕ) : ∀ (g : ℤ → ℝ), (Summable fun k => ‖g k‖) →
    HasSum (fun y : Fin n → ℤ => ∏ i, g (y i)) ((∑' k, g k) ^ n) := by
  induction n with
  | zero =>
    intro g hg
    simp
  | succ n ih =>
    intro g hg
    have ih1 := ih g hg
    have ihn := ih (fun k => ‖g k‖) (by simp only [norm_norm]; exact hg)
    have hn : Summable fun y : Fin n → ℤ => ‖∏ i, g (y i)‖ := by
      refine ihn.summable.congr fun y => ?_
      exact (norm_prod Finset.univ fun i => g (y i)).symm
    have hsumm : Summable (fun p : ℤ × (Fin n → ℤ) => g p.1 * ∏ i, g (p.2 i)) :=
      summable_mul_of_summable_norm (f := g) (g := fun y : Fin n → ℤ => ∏ i, g (y i)) hg hn
    have hG := HasSum.mul hg.of_norm.hasSum ih1 hsumm
    have h2 : HasSum (fun y : Fin (n + 1) → ℤ => ∏ i, g (y i)) ((∑' k, g k) * (∑' k, g k) ^ n) := by
      rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)).hasSum_iff]
      refine hG.congr_fun ?_
      intro p
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rwa [← pow_succ'] at h2

end Products

section Theta1

open HurwitzZeta

/-- The shift `1/2` in `UnitAddCircle = ℝ/ℤ`. -/
noncomputable abbrev half : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)

/-- `θ₃(t) = ∑_{n ∈ ℤ} e^{-π n² t}` is Mathlib's `evenKernel 0`. -/
lemma hasSum_th3 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * (n : ℝ) ^ 2 * t)) (evenKernel 0 t) := by
  have h := hasSum_int_evenKernel 0 ht
  have h0 : ((0 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h0] at h
  simpa using h

/-- `θ₂(t) = ∑_{n ∈ ℤ} e^{-π (n+1/2)² t}` is `evenKernel (1/2)`. -/
lemma hasSum_th2 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) (evenKernel half t) :=
  hasSum_int_evenKernel (1 / 2) ht

/-- `θ₄(t) = ∑_{n ∈ ℤ} (-1)ⁿ e^{-π n² t}` is `cosKernel (1/2)`. -/
lemma hasSum_th4 {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n * rexp (-π * (n : ℝ) ^ 2 * t)) (cosKernel half t) := by
  have h := hasSum_int_cosKernel (1 / 2) ht
  rw [← Complex.hasSum_ofReal]
  refine h.congr_fun fun n => ?_
  have : Complex.exp (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ) * n) = (-1 : ℂ) ^ n := by
    rw [show 2 * (π : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) * n = n * (π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [this]
  push_cast
  rfl

/-- The alternating half-shifted sum vanishes: `∑ₙ (-1)ⁿ e^{-π (n+1/2)² t} = 0` (the involution `n ↦ -1-n`
swaps the sign and fixes the Gaussian). -/
lemma hasSum_th2_alt {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℤ => (-1 : ℝ) ^ n * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t)) 0 := by
  set f : ℤ → ℝ := fun n => (-1 : ℝ) ^ n * rexp (-π * ((n : ℝ) + 1 / 2) ^ 2 * t) with hf
  have hs : Summable f := by
    refine Summable.of_norm ((hasSum_th2 ht).summable.congr fun n => ?_)
    simp only [hf, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_eq_abs,
      Real.abs_exp]
  let e : ℤ ≃ ℤ := ⟨fun n => -1 - n, fun n => -1 - n, fun n => by ring, fun n => by ring⟩
  have h1 : ∀ n, f (e n) = - f n := by
    intro n
    have hsq : (((-1 - n : ℤ) : ℝ) + 1 / 2) ^ 2 = ((n : ℝ) + 1 / 2) ^ 2 := by push_cast; ring
    have hsg : (-1 : ℝ) ^ (-1 - n) = - (-1 : ℝ) ^ n := by
      obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
      · rw [Odd.neg_one_zpow ⟨-k - 1, by ring⟩, Even.neg_one_zpow ⟨k, by ring⟩]
      · rw [Even.neg_one_zpow ⟨-k - 1, by ring⟩, Odd.neg_one_zpow ⟨k, rfl⟩]
        ring
    simp only [hf, e, Equiv.coe_fn_mk, hsq, hsg]
    ring
  have h0 : ∑' n, f n = 0 := by
    have h := e.tsum_eq f
    simp only [h1, tsum_neg] at h
    linarith
  rw [← h0]
  exact hs.hasSum

/-- Jacobi inversion for the even kernel: `ϑ_a(1/t) = √t · ϑ^{cos}_a(t)`. -/
lemma even_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    evenKernel a (1 / t) = t ^ (1 / 2 : ℝ) * cosKernel a t := by
  rw [evenKernel_functional_equation, one_div_one_div, Real.div_rpow zero_le_one ht.le, Real.one_rpow,
    one_div_one_div]

/-- Jacobi inversion for the cosine kernel: `ϑ^{cos}_a(1/t) = √t · ϑ_a(t)`. -/
lemma cos_fe (a : UnitAddCircle) {t : ℝ} (ht : 0 < t) :
    cosKernel a (1 / t) = t ^ (1 / 2 : ℝ) * evenKernel a t := by
  have h := evenKernel_functional_equation a t
  have hp : 0 < t ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos ht _
  rw [h]
  field_simp

/-- The E8 theta function in Jacobi form: `Θ_{E8}(t) = ½ (θ₃(t)⁸ + θ₄(t)⁸ + θ₂(t)⁸)`. -/
noncomputable def thetaE8 (t : ℝ) : ℝ :=
  (1 / 2) * (evenKernel 0 t ^ 8 + cosKernel half t ^ 8 + evenKernel half t ^ 8)

/-- **The weight-4 inversion `Θ_{E8}(1/t) = t⁴ Θ_{E8}(t)`**, from the three one-variable Jacobi inversions
`θ₃(1/t) = √t θ₃(t)`, `θ₂(1/t) = √t θ₄(t)`, `θ₄(1/t) = √t θ₂(t)`. -/
theorem thetaE8_inversion {t : ℝ} (ht : 0 < t) : thetaE8 (1 / t) = t ^ 4 * thetaE8 t := by
  have h3 := even_fe 0 ht
  have h2 := even_fe half ht
  have h4 := cos_fe half ht
  rw [← evenKernel_eq_cosKernel_of_zero] at h3
  have h8 : (t ^ (1 / 2 : ℝ)) ^ 8 = t ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_natCast]; norm_num
  unfold thetaE8
  rw [h3, h2, h4]
  simp only [mul_pow, h8]
  ring

end Theta1

section Lattice

open HurwitzZeta

/-- **The E8 lattice in doubled coordinates `y = 2x`.** The standard coordinate model of `E₈` is
`{x ∈ ℤ⁸ ∪ (ℤ+½)⁸ : ∑ xᵢ ∈ 2ℤ}` with norm `|x|²`; in `y = 2x` this is: all `yᵢ` of the same parity and
`∑ yᵢ ≡ 0 (mod 4)`. -/
def IsE8 (y : Fin 8 → ℤ) : Prop := (∀ i, y i % 2 = y 0 % 2) ∧ (∑ i, y i) % 4 = 0

instance : DecidablePred IsE8 := fun y => by unfold IsE8; infer_instance

/-- `4|x|² = |y|²` in doubled coordinates (an integer). -/
def nrm (y : Fin 8 → ℤ) : ℤ := ∑ i, y i ^ 2

/-- The E8 norm `|x|² = |y|²/4` of the lattice vector with doubled coordinates `y`. -/
noncomputable def Qe (y : Fin 8 → ℤ) : ℝ := (nrm y : ℝ) / 4

/-- The Gaussian `e^{-π t |x|²}`. -/
noncomputable def gau (t : ℝ) (y : Fin 8 → ℤ) : ℝ := rexp (-π * Qe y * t)

lemma prod_negOne_zpow {α : Type*} (s : Finset α) (n : α → ℤ) :
    ∏ i ∈ s, (-1 : ℝ) ^ (n i) = (-1 : ℝ) ^ (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ (by norm_num)]

lemma negOne_zpow_eq (m : ℤ) : (-1 : ℝ) ^ m = if m % 2 = 0 then 1 else -1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' m
  · rw [Even.neg_one_zpow ⟨k, by ring⟩]
    have : (2 * k) % 2 = 0 := by omega
    simp [this]
  · rw [Odd.neg_one_zpow ⟨k, rfl⟩]
    have : (2 * k + 1) % 2 = 1 := by omega
    simp [this]

lemma exp_sum_form {n : ℕ} (a : Fin n → ℝ) (t : ℝ) :
    rexp (-π * (∑ i, a i) * t) = ∏ i, rexp (-π * a i * t) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]

lemma gau_even (t : ℝ) (n : Fin 8 → ℤ) :
    gau t (fun i => 2 * n i) = ∏ i, rexp (-π * ((n i : ℤ) : ℝ) ^ 2 * t) := by
  have h : Qe (fun i => 2 * n i) = ∑ i, ((n i : ℤ) : ℝ) ^ 2 := by
    simp only [Qe, nrm]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [gau, h, exp_sum_form]

lemma gau_odd (t : ℝ) (n : Fin 8 → ℤ) :
    gau t (fun i => 2 * n i + 1) = ∏ i, rexp (-π * (((n i : ℤ) : ℝ) + 1 / 2) ^ 2 * t) := by
  have h : Qe (fun i => 2 * n i + 1) = ∑ i, (((n i : ℤ) : ℝ) + 1 / 2) ^ 2 := by
    simp only [Qe, nrm]
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [gau, h, exp_sum_form]

lemma sum_even (n : Fin 8 → ℤ) : ∑ i, 2 * n i = 2 * ∑ i, n i := by
  rw [Finset.mul_sum]

lemma sum_odd (n : Fin 8 → ℤ) : ∑ i, (2 * n i + 1) = 2 * ∑ i, n i + 8 := by
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp

/-- Absolute summability of the four one-variable theta series. -/
lemma summ3 {t : ℝ} (ht : 0 < t) : Summable fun k : ℤ => ‖rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_th3 ht).summable.abs

lemma summ4 {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖(-1 : ℝ) ^ k * rexp (-π * (k : ℝ) ^ 2 * t)‖ := by
  refine (summ3 ht).congr fun k => ?_
  simp [norm_mul, norm_zpow]

lemma summ2 {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖rexp (-π * ((k : ℝ) + 1 / 2) ^ 2 * t)‖ := by
  simpa only [Real.norm_eq_abs] using (hasSum_th2 ht).summable.abs

lemma summ2' {t : ℝ} (ht : 0 < t) :
    Summable fun k : ℤ => ‖(-1 : ℝ) ^ k * rexp (-π * ((k : ℝ) + 1 / 2) ^ 2 * t)‖ := by
  refine (summ2 ht).congr fun k => ?_
  simp [norm_mul, norm_zpow]

/-- The E8 summand: `e^{-π t |x|²}` on lattice vectors, `0` off the lattice. -/
noncomputable def E8ind (t : ℝ) (y : Fin 8 → ℤ) : ℝ := if IsE8 y then gau t y else 0

/-- The all-even half (`y = 2n`, `∑ n` even). -/
noncomputable def Ev (t : ℝ) (y : Fin 8 → ℤ) : ℝ :=
  if (∀ i, y i % 2 = 0) ∧ (∑ i, y i) % 4 = 0 then gau t y else 0

/-- The all-odd half (`y = 2n+1`, `∑ n` even). -/
noncomputable def Od (t : ℝ) (y : Fin 8 → ℤ) : ℝ :=
  if (∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0 then gau t y else 0

lemma E8ind_eq (t : ℝ) (y : Fin 8 → ℤ) : E8ind t y = Ev t y + Od t y := by
  unfold E8ind Ev Od
  by_cases hE : (∀ i, y i % 2 = 0) ∧ (∑ i, y i) % 4 = 0
  · have h8 : IsE8 y := ⟨fun i => by rw [hE.1 i, hE.1 0], hE.2⟩
    have hO : ¬ ((∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0) := fun h => by
      have := hE.1 0; have := h.1 0; omega
    rw [if_pos h8, if_pos hE, if_neg hO, add_zero]
  · by_cases hO : (∀ i, y i % 2 = 1) ∧ (∑ i, y i) % 4 = 0
    · have h8 : IsE8 y := ⟨fun i => by rw [hO.1 i, hO.1 0], hO.2⟩
      rw [if_pos h8, if_neg hE, if_pos hO, zero_add]
    · have h8 : ¬ IsE8 y := by
        rintro ⟨h1, h2⟩
        rcases Int.emod_two_eq_zero_or_one (y 0) with h | h
        · exact hE ⟨fun i => by rw [h1 i, h], h2⟩
        · exact hO ⟨fun i => by rw [h1 i, h], h2⟩
      rw [if_neg h8, if_neg hE, if_neg hO, add_zero]

lemma hasSum_Ev {t : ℝ} (ht : 0 < t) :
    HasSum (Ev t) ((1 / 2) * (evenKernel 0 t ^ 8 + cosKernel half t ^ 8)) := by
  have hinj : Function.Injective (fun (n : Fin 8 → ℤ) i => 2 * n i) := by
    intro a b h; funext i; have := congrFun h i; simp only at this; omega
  rw [← hinj.hasSum_iff (fun y hy => ?_)]
  · have hA := hasSum_pi_prod 8 _ (summ3 ht)
    have hA' := hasSum_pi_prod 8 _ (summ4 ht)
    rw [(hasSum_th3 ht).tsum_eq] at hA
    rw [(hasSum_th4 ht).tsum_eq] at hA'
    refine ((hA.add hA').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [Function.comp, Ev, gau_even, Finset.prod_mul_distrib, prod_negOne_zpow, sum_even]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · have : (2 * ∑ i, n i) % 4 = 0 := by omega
      simp [h, this]
      ring
    · have : ¬ (2 * ∑ i, n i) % 4 = 0 := by omega
      simp [h, this]
  · unfold Ev
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hy ⟨fun i => y i / 2, by funext i; have := h1 i; simp only; omega⟩

lemma hasSum_Od {t : ℝ} (ht : 0 < t) :
    HasSum (Od t) ((1 / 2) * (evenKernel half t ^ 8 + 0 ^ 8)) := by
  have hinj : Function.Injective (fun (n : Fin 8 → ℤ) i => 2 * n i + 1) := by
    intro a b h; funext i; have := congrFun h i; simp only at this; omega
  rw [← hinj.hasSum_iff (fun y hy => ?_)]
  · have hB := hasSum_pi_prod 8 _ (summ2 ht)
    have hB' := hasSum_pi_prod 8 _ (summ2' ht)
    rw [(hasSum_th2 ht).tsum_eq] at hB
    rw [(hasSum_th2_alt ht).tsum_eq] at hB'
    refine ((hB.add hB').mul_left (1 / 2)).congr_fun fun n => ?_
    simp only [Function.comp, Od, gau_odd, Finset.prod_mul_distrib, prod_negOne_zpow, sum_odd]
    rw [negOne_zpow_eq]
    by_cases h : (∑ i, n i) % 2 = 0
    · have : (2 * ∑ i, n i + 8) % 4 = 0 := by omega
      have h1 : ∀ i, (2 * n i + 1) % 2 = 1 := fun i => by omega
      simp [h, this, h1]
      ring
    · have : ¬ (2 * ∑ i, n i + 8) % 4 = 0 := by omega
      simp [h, this]
  · unfold Od
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hy ⟨fun i => y i / 2, by funext i; have := h1 i; simp only; omega⟩

/-- **The E8 lattice sum is the Jacobi expression.** For `t > 0`,
`∑_{x ∈ E8} e^{-π t |x|²} = Θ_{E8}(t) = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)`. -/
theorem hasSum_E8ind {t : ℝ} (ht : 0 < t) : HasSum (E8ind t) (thetaE8 t) := by
  have h := (hasSum_Ev ht).add (hasSum_Od ht)
  have e : E8ind t = fun y => Ev t y + Od t y := funext (E8ind_eq t)
  rw [e]
  convert h using 1
  unfold thetaE8
  ring

end Lattice

section Gram

open Matrix CartanMatrix

/-- **The Bourbaki basis of E8 in doubled coordinates.** `Φ v = ∑ⱼ vⱼ · (2αⱼ)` where `αⱼ` are the simple roots,
labelled so that the Dynkin diagram is Mathlib's `CartanMatrix.E₈` (edges `0–2, 1–3, 2–3, 3–4, 4–5, 5–6, 6–7`):
`α₀ = ½(e₁−e₂−⋯−e₇+e₈)`, `α₁ = e₁+e₂`, `α₂ = e₂−e₁`, `α₃ = e₃−e₂`, `α₄ = e₄−e₃`, `α₅ = e₅−e₄`, `α₆ = e₆−e₅`,
`α₇ = e₇−e₆`. -/
def Φ (v : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![v 0 + 2 * v 1 - 2 * v 2, -v 0 + 2 * v 1 + 2 * v 2 - 2 * v 3, -v 0 + 2 * v 3 - 2 * v 4,
    -v 0 + 2 * v 4 - 2 * v 5, -v 0 + 2 * v 5 - 2 * v 6, -v 0 + 2 * v 6 - 2 * v 7, -v 0 + 2 * v 7, v 0]

/-- The integral inverse of `Φ` on the lattice (the divisions are exact on `IsE8` vectors). -/
def Ψ (y : Fin 8 → ℤ) : Fin 8 → ℤ :=
  ![y 7, (y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + 5 * y 7) / 4,
    (-y 0 + y 1 + y 2 + y 3 + y 4 + y 5 + y 6 + 7 * y 7) / 4,
    (y 2 + y 3 + y 4 + y 5 + y 6 + 5 * y 7) / 2, (y 3 + y 4 + y 5 + y 6 + 4 * y 7) / 2,
    (y 4 + y 5 + y 6 + 3 * y 7) / 2, (y 5 + y 6 + 2 * y 7) / 2, (y 6 + y 7) / 2]

lemma Φ_isE8 (v : Fin 8 → ℤ) : IsE8 (Φ v) := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> simp [Φ]
  · simp [Φ, Fin.sum_univ_eight]; omega

lemma Ψ_Φ (v : Fin 8 → ℤ) : Ψ (Φ v) = v := by
  funext i
  fin_cases i <;> simp [Φ, Ψ] <;> omega

lemma Φ_Ψ {y : Fin 8 → ℤ} (h : IsE8 y) : Φ (Ψ y) = y := by
  have h1 := h.1 1; have h2 := h.1 2; have h3 := h.1 3; have h4 := h.1 4; have h5 := h.1 5
  have h6 := h.1 6; have h7 := h.1 7; have hs := h.2
  simp only [Fin.sum_univ_eight] at hs
  funext i
  fin_cases i <;> simp [Φ, Ψ] <;> omega

/-- The doubled-coordinate norm `|Φ v|²` is `4 vᵀ E₈ v`: the lattice `Φ(ℤ⁸)` has Gram matrix the E₈ Cartan matrix. -/
lemma nrm_Φ (v : Fin 8 → ℤ) : nrm (Φ v) = 4 * (v ⬝ᵥ (E₈ *ᵥ v)) := by
  simp [nrm, Φ, dotProduct, mulVec, E₈, Fin.sum_univ_succ]
  ring

end Gram

section ThetaPDef

/-- The nonzero part of the theta series of a family of norms `q`: `∑ₓ e^{-π q(x) t}` (as in `DLadder.thetaP`). -/
noncomputable def thetaP {ι : Type*} (q : ι → ℝ) (t : ℝ) : ℝ := ∑' x, rexp (-π * q x * t)

end ThetaPDef

section E8Data

/-- The nonzero vectors of the E8 lattice (doubled coordinates). -/
abbrev E8Nz : Type := {y : Fin 8 → ℤ // IsE8 y ∧ y ≠ 0}

/-- Every nonzero E8 vector has norm `|x|² ≥ 1` (in fact `≥ 2`): `|y|² ≥ 4` in doubled coordinates. -/
lemma four_le_nrm {y : Fin 8 → ℤ} (h : IsE8 y) (hy : y ≠ 0) : 4 ≤ nrm y := by
  have hsq : ∀ i, 0 ≤ y i ^ 2 := fun i => sq_nonneg _
  rcases Int.emod_two_eq_zero_or_one (y 0) with h0 | h0
  · obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hy (funext hcon)
    have hev : y i % 2 = 0 := by rw [h.1 i, h0]
    have h4 : 4 ≤ y i ^ 2 := by
      obtain ⟨k, hk⟩ : ∃ k, y i = 2 * k := ⟨y i / 2, by omega⟩
      have hk0 : k ≠ 0 := by rintro rfl; simp at hk; exact hi hk
      have : 0 < k ^ 2 := by positivity
      rw [hk]; nlinarith
    exact h4.trans (Finset.single_le_sum (fun j _ => hsq j) (Finset.mem_univ i))
  · have h1 : ∀ i, 1 ≤ y i ^ 2 := fun i => by
      have hi : y i ≠ 0 := fun h' => by have := h.1 i; omega
      have : 0 < y i ^ 2 := by positivity
      omega
    have : ∑ _i : Fin 8, (1 : ℤ) ≤ nrm y := Finset.sum_le_sum fun i _ => h1 i
    simp at this
    omega

lemma one_le_Qe {y : Fin 8 → ℤ} (h : IsE8 y) (hy : y ≠ 0) : 1 ≤ Qe y := by
  have := four_le_nrm h hy
  unfold Qe
  have : (4 : ℝ) ≤ (nrm y : ℝ) := by exact_mod_cast this
  linarith

lemma E8ind_zero (t : ℝ) : E8ind t 0 = 1 := by
  have : IsE8 (0 : Fin 8 → ℤ) := ⟨fun i => by simp, by simp⟩
  simp [E8ind, this, gau, Qe, nrm]

/-- The sum over the nonzero E8 vectors is `Θ_{E8}(t) − 1`. -/
lemma hasSum_E8Nz {t : ℝ} (ht : 0 < t) :
    HasSum (fun x : E8Nz => rexp (-π * Qe x.1 * t)) (thetaE8 t - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_E8ind ht) 0
  rw [E8ind_zero] at h
  have hS : (fun y : Fin 8 → ℤ => if y = 0 then 0 else E8ind t y) =
      {y : Fin 8 → ℤ | IsE8 y ∧ y ≠ 0}.indicator (gau t) := by
    funext y
    by_cases h0 : y = 0
    · simp [h0]
    · by_cases h8 : IsE8 y <;> simp [h0, h8, E8ind, Set.indicator]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := gau t)
    (s := {y : Fin 8 → ℤ | IsE8 y ∧ y ≠ 0})).mpr h


end E8Data

section Main

open Matrix CartanMatrix

/-- The nonzero vectors of `ℤ⁸`, the index set of the E8 Epstein series in Cartan coordinates. -/
abbrev ZNz : Type := {v : Fin 8 → ℤ // v ≠ 0}

/-- **The E8 quadratic form** `Q(v) = vᵀ E₈ v`, `E₈ = CartanMatrix.E₈` (even, unimodular, positive definite). -/
noncomputable def Qz (v : ZNz) : ℝ := ((v.1 ⬝ᵥ (E₈ *ᵥ v.1) : ℤ) : ℝ)

lemma Φ_zero : Φ (0 : Fin 8 → ℤ) = 0 := by funext i; fin_cases i <;> simp [Φ]

lemma Ψ_zero : Ψ (0 : Fin 8 → ℤ) = 0 := by funext i; fin_cases i <;> simp [Ψ]

/-- **The Gram equivalence.** `v ↦ Φ v` identifies the nonzero vectors of `ℤ⁸` with the nonzero vectors of the
coordinate model of E8, and `Qe (Φ v) = vᵀ E₈ v`. -/
def eZ : ZNz ≃ E8Nz where
  toFun v := ⟨Φ v.1, Φ_isE8 _, fun h => v.2 (by
    have := Ψ_Φ v.1; rw [h, Ψ_zero] at this; exact this.symm)⟩
  invFun y := ⟨Ψ y.1, fun h => y.2.2 (by
    have := Φ_Ψ y.2.1; rw [h, Φ_zero] at this; exact this.symm)⟩
  left_inv v := Subtype.ext (Ψ_Φ v.1)
  right_inv y := Subtype.ext (Φ_Ψ y.2.1)

lemma Qe_eZ (v : ZNz) : Qe (eZ v).1 = Qz v := by
  simp only [eZ, Equiv.coe_fn_mk, Qe, nrm_Φ, Qz]
  push_cast
  ring


/-- **Even norms.** `vᵀ E₈ v` is an even integer for every `v ∈ ℤ⁸` (explicitly `2(∑ vᵢ² − ∑_{edges} vᵢvⱼ)`). -/
theorem Qz_even (v : Fin 8 → ℤ) : ∃ m : ℤ, v ⬝ᵥ (E₈ *ᵥ v) = 2 * m :=
  ⟨v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 + v 4 ^ 2 + v 5 ^ 2 + v 6 ^ 2 + v 7 ^ 2
    - (v 0 * v 2 + v 1 * v 3 + v 2 * v 3 + v 3 * v 4 + v 4 * v 5 + v 5 * v 6 + v 6 * v 7), by
    simp [dotProduct, mulVec, E₈, Fin.sum_univ_succ]
    ring⟩

/-- **Minimal norm.** Every nonzero `v ∈ ℤ⁸` has `vᵀ E₈ v ≥ 2` (from the coordinate model and evenness). -/
theorem two_le_Qz (v : ZNz) : 2 ≤ v.1 ⬝ᵥ (E₈ *ᵥ v.1) := by
  have h := four_le_nrm (Φ_isE8 v.1) ((eZ v).2.2)
  rw [nrm_Φ] at h
  obtain ⟨m, hm⟩ := Qz_even v.1
  omega


/-- **The theta function of E8 is the Jacobi expression**: `1 + ∑_{v ≠ 0} e^{-π t Q(v)} = ½(θ₃⁸ + θ₄⁸ + θ₂⁸)(t)`. -/
theorem theta_E8_eq_jacobi {t : ℝ} (ht : 0 < t) : 1 + thetaP Qz t = thetaE8 t := by
  have h := (hasSum_E8Nz ht).tsum_eq
  have := eZ.tsum_eq (fun y : E8Nz => rexp (-π * Qe y.1 * t))
  have e : (fun v : ZNz => rexp (-π * Qe (eZ v).1 * t)) = fun v => rexp (-π * Qz v * t) := by
    funext v; rw [Qe_eZ]
  simp only [e] at this
  unfold thetaP
  rw [this, h]; ring

/-- **Step 2: the weight-4 theta functional equation of E8**, `Θ(1/t) = t⁴ Θ(t)`, with `Θ = 1 + ∑_{v≠0}`. -/
theorem theta_E8_inversion {t : ℝ} (ht : 0 < t) :
    1 + thetaP Qz (1 / t) = t ^ 4 * (1 + thetaP Qz t) := by
  rw [theta_E8_eq_jacobi ht, theta_E8_eq_jacobi (one_div_pos.mpr ht), thetaE8_inversion ht]


end Main

section ThetaOnH

open Matrix CartanMatrix Complex
open scoped ModularForm MatrixGroups

/-- The E8 quadratic form `Q(v) = vᵀ E₈ v` on all of `ℤ⁸` (an even nonnegative integer). -/
def Qi (v : Fin 8 → ℤ) : ℤ := v ⬝ᵥ (E₈ *ᵥ v)

lemma Qi_even (v : Fin 8 → ℤ) : Qi v = 2 * (Qi v / 2) := by
  obtain ⟨m, hm⟩ := Qz_even v
  have : Qi v = 2 * m := hm
  omega

lemma Qi_nonneg (v : Fin 8 → ℤ) : 0 ≤ Qi v := by
  by_cases h : v = 0
  · simp [Qi, h]
  · have : 2 ≤ v ⬝ᵥ (E₈ *ᵥ v) := two_le_Qz ⟨v, h⟩
    unfold Qi
    omega

lemma Qz_eq_Qi (v : ZNz) : Qz v = ((Qi v.1 : ℤ) : ℝ) := rfl

/-- Summability of the real theta series over all of `ℤ⁸` (the zero vector added back). -/
lemma summable_Qi {t : ℝ} (ht : 0 < t) :
    Summable fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t) := by
  have h : Summable fun v : ZNz => rexp (-π * Qz v * t) := by
    have h1 := (eZ.summable_iff (f := fun y : E8Nz => rexp (-π * Qe y.1 * t))).mpr (hasSum_E8Nz ht).summable
    exact h1.congr (fun v => by simp only [Function.comp_apply, Qe_eZ])
  simp only [Qz_eq_Qi] at h
  refine summable_subtype_and_compl (s := {v : Fin 8 → ℤ | v ≠ 0}) |>.mp ⟨h, ?_⟩
  have hfin : ({v : Fin 8 → ℤ | v ≠ 0}ᶜ : Set (Fin 8 → ℤ)).Finite :=
    (Set.finite_singleton (0 : Fin 8 → ℤ)).subset (fun x hx => by simpa using hx)
  have := hfin.to_subtype
  exact Summable.of_finite

/-- **The E8 theta function on `ℍ`**: `Θ(τ) = ∑_{v ∈ ℤ⁸} exp(π i τ Q(v))`, `Q(v) = vᵀ E₈ v` (as a function on `ℂ`,
meaningful for `Im τ > 0`; in `q = e^{2πiτ}` it is `∑ r(n) qⁿ`, `r(n) = #{Q = 2n}`). -/
noncomputable def ThetaE8c (τ : ℂ) : ℂ := ∑' v : Fin 8 → ℤ, cexp (π * I * (Qi v : ℂ) * τ)

lemma norm_theta_term (v : Fin 8 → ℤ) (τ : ℂ) :
    ‖cexp (π * I * (Qi v : ℂ) * τ)‖ = rexp (-π * (Qi v : ℝ) * τ.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

lemma summable_theta_term {τ : ℂ} (hτ : 0 < τ.im) :
    Summable fun v : Fin 8 → ℤ => cexp (π * I * (Qi v : ℂ) * τ) :=
  Summable.of_norm (by simpa only [norm_theta_term] using summable_Qi hτ)

/-- `Θ` is holomorphic on the upper half plane. -/
theorem differentiableOn_ThetaE8c : DifferentiableOn ℂ ThetaE8c {τ : ℂ | 0 < τ.im} := by
  intro τ hτ
  have hτ' : 0 < τ.im := hτ
  have hε : 0 < τ.im / 2 := by linarith
  have hU : IsOpen {w : ℂ | τ.im / 2 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have h := differentiableOn_tsum_of_summable_norm
    (u := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * (τ.im / 2)))
    (F := fun v w => cexp (π * I * (Qi v : ℂ) * w)) (U := {w : ℂ | τ.im / 2 < w.im})
    (summable_Qi hε) (fun v => by fun_prop) hU (fun v w hw => by
      rw [norm_theta_term]
      apply Real.exp_le_exp.mpr
      have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
      have : (τ.im / 2 : ℝ) < w.im := hw
      nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0])
  exact (h.differentiableAt (hU.mem_nhds (by show τ.im / 2 < τ.im; linarith))).differentiableWithinAt

/-- The real theta series `Θ(t) = ∑_{v ∈ ℤ⁸} e^{-π t Q(v)}`. -/
noncomputable def thetaR (t : ℝ) : ℝ := ∑' v : Fin 8 → ℤ, rexp (-π * (Qi v : ℝ) * t)

lemma thetaR_eq {t : ℝ} (ht : 0 < t) : thetaR t = 1 + thetaP Qz t := by
  have h := (summable_Qi ht).tsum_eq_add_tsum_ite (0 : Fin 8 → ℤ)
  have h0 : rexp (-π * (Qi 0 : ℝ) * t) = 1 := by simp [Qi]
  unfold thetaR
  rw [h, h0]
  congr 1
  have e : (fun v : Fin 8 → ℤ => if v = 0 then 0 else rexp (-π * (Qi v : ℝ) * t)) =
      {v : Fin 8 → ℤ | v ≠ 0}.indicator (fun v => rexp (-π * (Qi v : ℝ) * t)) := by
    funext v; by_cases hv : v = 0 <;> simp [Set.indicator, hv]
  rw [e, ← tsum_subtype]
  rfl

lemma ThetaE8c_imag {t : ℝ} (ht : 0 < t) : ThetaE8c (I * t) = (thetaR t : ℂ) := by
  unfold ThetaE8c thetaR
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun v => ?_
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma thetaR_inv {t : ℝ} (ht : 0 < t) : thetaR (1 / t) = t ^ 4 * thetaR t := by
  rw [thetaR_eq ht, thetaR_eq (one_div_pos.mpr ht)]
  exact theta_E8_inversion ht

lemma neg_inv_im_pos {τ : ℂ} (hτ : 0 < τ.im) : 0 < (-1 / τ).im := by
  have hn : 0 < Complex.normSq τ := Complex.normSq_pos.mpr (fun h => by simp [h] at hτ)
  have : (-1 / τ).im = τ.im / Complex.normSq τ := by
    rw [neg_div, one_div, Complex.neg_im, Complex.inv_im]; ring
  rw [this]; positivity

lemma ThetaE8c_S_imag {t : ℝ} (ht : 0 < t) :
    ThetaE8c (-1 / (I * t)) = (I * t) ^ 4 * ThetaE8c (I * t) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have e : -1 / (I * (t : ℂ)) = I * ((1 / t : ℝ) : ℂ) := by
    push_cast
    field_simp
    rw [Complex.I_sq]
  rw [e, ThetaE8c_imag (one_div_pos.mpr ht), ThetaE8c_imag ht, thetaR_inv ht]
  have : (I * (t : ℂ)) ^ 4 = (t : ℂ) ^ 4 := by
    rw [mul_pow]
    have : I ^ 4 = (1 : ℂ) := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
    rw [this, one_mul]
  rw [this]
  push_cast
  ring

/-- **The S-law**: `Θ(−1/τ) = τ⁴ Θ(τ)` for all `τ` in the upper half plane, from the inversion on the
imaginary axis by the identity theorem. -/
theorem ThetaE8c_S {τ : ℂ} (hτ : 0 < τ.im) : ThetaE8c (-1 / τ) = τ ^ 4 * ThetaE8c τ := by
  set U : Set ℂ := {τ : ℂ | 0 < τ.im} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : ∀ z ∈ U, z ≠ 0 := fun z hz h => by
    have : 0 < z.im := hz
    simp [h] at this
  have h1 : DifferentiableOn ℂ (fun z : ℂ => -1 / z) U :=
    (differentiableOn_const _).div differentiableOn_id hne
  have h2 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z)) U :=
    differentiableOn_ThetaE8c.comp h1 (fun z hz => neg_inv_im_pos hz)
  have h3 : DifferentiableOn ℂ (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) U :=
    h2.sub ((differentiableOn_id.pow 4).mul differentiableOn_ThetaE8c)
  have hA := h3.analyticOnNhd hUo
  have hI : (I : ℂ) ∈ U := by show 0 < (I : ℂ).im; simp
  have hfreq : ∃ᶠ z in 𝓝[≠] (I : ℂ), (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) z = 0 := by
    have hT : Filter.Tendsto (fun t : ℝ => I * (t : ℂ)) (𝓝[≠] (1 : ℝ)) (𝓝[≠] (I : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous fun t : ℝ => I * (t : ℂ) := by fun_prop
        have := hc.tendsto 1
        simp only [Complex.ofReal_one, mul_one] at this
        exact tendsto_nhdsWithin_of_tendsto_nhds this
      · refine eventually_nhdsWithin_of_forall fun t ht => ?_
        intro h
        simp only [Set.mem_singleton_iff] at h ⊢
        have : (t : ℂ) = 1 := by
          have := mul_left_cancel₀ Complex.I_ne_zero (h.trans (mul_one I).symm)
          exact this
        exact ht (by exact_mod_cast this)
    have hev : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ),
        (fun z : ℂ => ThetaE8c (-1 / z) - z ^ 4 * ThetaE8c z) (I * (t : ℂ)) = 0 := by
      have hpos : ∀ᶠ t : ℝ in 𝓝[≠] (1 : ℝ), 0 < t :=
        Filter.Eventually.filter_mono nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
      filter_upwards [hpos] with t ht
      simp only [ThetaE8c_S_imag ht, sub_self]
    exact hT.frequently hev.frequently
  have hP : IsPreconnected U := (convex_halfSpace_im_gt 0).isPreconnected
  have := hA.eqOn_zero_of_preconnected_of_frequently_eq_zero hP hI hfreq
  have h := this (show τ ∈ U from hτ)
  simp only [Pi.zero_apply] at h
  exact sub_eq_zero.mp h

/-- **The T-law**: `Θ(τ + 1) = Θ(τ)` (termwise, because `Q(v)` is even). -/
theorem ThetaE8c_add_one (τ : ℂ) : ThetaE8c (τ + 1) = ThetaE8c τ := by
  unfold ThetaE8c
  refine tsum_congr fun v => ?_
  have h : (π : ℂ) * I * (Qi v : ℂ) * (τ + 1) =
      π * I * (Qi v : ℂ) * τ + ((Qi v / 2 : ℤ) : ℂ) * (2 * π * I) := by
    have h2 : (Qi v : ℂ) = 2 * ((Qi v / 2 : ℤ) : ℂ) := by exact_mod_cast Qi_even v
    rw [h2]; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `Θ` as a function on `ℍ`. -/
noncomputable def ThetaH : UpperHalfPlane → ℂ := fun τ => ThetaE8c τ

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm UpperHalfPlane in
lemma ThetaH_T : ThetaH ∣[(4 : ℤ)] ModularGroup.T = ThetaH := by
  ext z
  rw [SL_slash_apply, denom, modular_T_smul, ModularGroup.T]
  simp [ThetaH]
  rw [add_comm, ThetaE8c_add_one]

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm UpperHalfPlane in
lemma ThetaH_S : ThetaH ∣[(4 : ℤ)] ModularGroup.S = ThetaH := by
  ext z
  rw [SL_slash_apply, modular_S_smul]
  simp [ThetaH, denom, ModularGroup.S]
  have h := ThetaE8c_S z.im_pos
  rw [neg_div, one_div] at h
  rw [h]
  have : (z : ℂ) ≠ 0 := z.ne_zero
  field_simp

lemma norm_ThetaE8c_le {τ : ℂ} (h1 : 1 ≤ τ.im) : ‖ThetaE8c τ‖ ≤ thetaR 1 := by
  have hpos : 0 < τ.im := lt_of_lt_of_le one_pos h1
  have hs : Summable fun v : Fin 8 → ℤ => ‖cexp (π * I * (Qi v : ℂ) * τ)‖ := by
    simpa only [norm_theta_term] using summable_Qi hpos
  unfold ThetaE8c thetaR
  refine (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum (fun v => ?_) hs (by
    simpa using summable_Qi (one_pos : (0 : ℝ) < 1)))
  rw [norm_theta_term]
  apply Real.exp_le_exp.mpr
  have h0 : (0 : ℝ) ≤ Qi v := by exact_mod_cast Qi_nonneg v
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le h0]

lemma ThetaH_bdd : UpperHalfPlane.IsBoundedAtImInfty ThetaH := by
  rw [UpperHalfPlane.IsBoundedAtImInfty, Filter.BoundedAtFilter]
  refine Asymptotics.IsBigO.of_bound (thetaR 1) ?_
  rw [Filter.Eventually, UpperHalfPlane.atImInfty_mem]
  refine ⟨1, fun z hz => ?_⟩
  simpa [ThetaH] using norm_ThetaE8c_le (τ := z) hz

open ModularForm UpperHalfPlane in
/-- **`Θ_{E8}` is a modular form of weight 4 for `SL₂(ℤ)`**, with `Θ(τ) = ∑_{v ∈ ℤ⁸} exp(π i τ vᵀE₈v)`:
holomorphic on `ℍ` (locally uniform convergence), bounded at `i∞`, invariant under `T` (the form is even) and under
`S` with factor `τ⁴` (the inversion `Θ(1/t) = t⁴Θ(t)` of `theta_E8_inversion`, extended off the imaginary axis
by the identity theorem). -/
noncomputable def thetaE8MF : ModularForm 𝒮ℒ 4 where
  toFun := ThetaH
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T A
  holo' := by
    rw [UpperHalfPlane.mdifferentiable_iff]
    refine differentiableOn_ThetaE8c.congr (fun z hz => ?_)
    simp [ThetaH, ofComplex_apply_of_im_pos hz]
  bdd_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [SlashInvariantForm.slash_action_generators_SL2Z ThetaH_S ThetaH_T]
    exact ThetaH_bdd

/-- `r(m) = #{v ∈ ℤ⁸ : vᵀ E₈ v = 2m}`, the number of lattice vectors of norm `2m`. -/
noncomputable def rE8 (m : ℕ) : ℕ := Nat.card {v : Fin 8 → ℤ // Qi v = 2 * (m : ℤ)}

/-- The half-norm `m = Q(v)/2` as a natural number. -/
def Qh (v : Fin 8 → ℤ) : ℕ := (Qi v / 2).toNat

lemma Qh_eq_iff (v : Fin 8 → ℤ) (m : ℕ) : Qh v = m ↔ Qi v = 2 * (m : ℤ) := by
  have h1 := Qi_even v
  have h2 := Qi_nonneg v
  unfold Qh
  omega

lemma Qi_eq_zero {v : Fin 8 → ℤ} (h : Qi v = 0) : v = 0 := by
  by_contra hv
  have : 2 ≤ v ⬝ᵥ (E₈ *ᵥ v) := two_le_Qz ⟨v, hv⟩
  unfold Qi at h
  omega

lemma rE8_zero : rE8 0 = 1 := by
  unfold rE8
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨0, by simp [Qi]⟩⟩⟩
  have ha := Qi_eq_zero (by simpa using a.2)
  have hb := Qi_eq_zero (by simpa using b.2)
  rw [ha, hb]

/-- Grouping a summable family on `ℤ⁸` by the half-norm: `∑_v φ(Q(v)/2) = ∑_m r(m) φ(m)`. -/
lemma hasSum_fibre {a : ℂ} (φ : ℕ → ℂ) (h : HasSum (fun v : Fin 8 → ℤ => φ (Qh v)) a) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) * φ m) a := by
  have h2 := h.tsum_fiberwise Qh
  have key : ∀ m : ℕ, ∑' b : (Qh ⁻¹' {m}), φ (Qh b) = (rE8 m : ℂ) * φ m := fun m => by
    have e : ∑' b : (Qh ⁻¹' {m}), φ (Qh b) = ∑' _ : (Qh ⁻¹' {m}), φ m :=
      tsum_congr fun b => by rw [show Qh b = m from b.2]
    rw [e, tsum_const, nsmul_eq_mul]
    congr 2
    exact Nat.card_congr (Equiv.subtypeEquivRight fun v => Qh_eq_iff v m)
  simpa only [key] using h2

/-- **The q-expansion of `Θ_{E8}`**: for `τ ∈ ℍ`, `Θ(τ) = ∑_m r(m) qᵐ` with `q = e^{2πiτ}`. -/
theorem hasSum_theta_q (τ : UpperHalfPlane) :
    HasSum (fun m : ℕ => (rE8 m : ℂ) • Function.Periodic.qParam (1 : ℝ) τ ^ m) (ThetaH τ) := by
  have hs := (summable_theta_term τ.im_pos).hasSum
  have e : (fun v : Fin 8 → ℤ => cexp (π * I * (Qi v : ℂ) * τ)) =
      fun v => (cexp (2 * π * I * τ)) ^ (Qh v) := by
    funext v
    rw [← Complex.exp_nat_mul]
    congr 1
    have h2 : (Qi v : ℂ) = 2 * (Qh v : ℂ) := by
      have := (Qh_eq_iff v (Qh v)).mp rfl
      exact_mod_cast this
    rw [h2]; ring
  have hs' : HasSum (fun v : Fin 8 → ℤ => (cexp (2 * π * I * τ)) ^ (Qh v)) (ThetaE8c τ) := by
    rw [← e]; exact hs
  have := hasSum_fibre (fun m => (cexp (2 * π * I * τ)) ^ m) hs'
  simpa [Function.Periodic.qParam, ThetaH, smul_eq_mul, nsmul_eq_mul] using this

open ModularForm EisensteinSeries UpperHalfPlane in
/-- **`Θ_{E8} = E₄`.** The lattice theta function of `E₈`, a weight-4 modular form for `SL₂(ℤ)`, equals the
normalised Eisenstein series `E₄` of Mathlib: the space `M₄(SL₂(ℤ))` is one-dimensional
(`levelOne_weight_four_rank_one`) and both have constant `q`-coefficient `1`. -/
theorem thetaE8MF_eq_E4 : thetaE8MF = E₄ := by
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c • (E₄ : ModularForm 𝒮ℒ 4) = thetaE8MF :=
    (finrank_eq_one_iff_of_nonzero' E₄ (E_ne_zero _ ⟨2, rfl⟩)).mp
      (Module.rank_eq_one_iff_finrank_eq_one.mp levelOne_weight_four_rank_one) _
  have h0 : (rE8 0 : ℂ) = (qExpansion 1 (thetaE8MF : ℍ → ℂ)).coeff 0 :=
    ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL (f := thetaE8MF)
      (fun τ => hasSum_theta_q τ) 0
  have e : ((c • E₄ : ModularForm 𝒮ℒ 4) : ℍ → ℂ) = c • (E₄ : ℍ → ℂ) := rfl
  rw [← hc, e, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c E₄,
    rE8_zero] at h0
  have h1 := E_qExpansion_coeff_zero (by norm_num : 3 ≤ 4) ⟨2, rfl⟩
  simp only [PowerSeries.coeff_smul, h1, smul_eq_mul, mul_one, Nat.cast_one] at h0
  rw [← hc, ← h0, one_smul]

open ModularForm EisensteinSeries UpperHalfPlane ArithmeticFunction in
/-- **`r(n) = 240 σ₃(n)`**: the number of vectors of `E₈` with `vᵀE₈v = 2n` is `240 · ∑_{d | n} d³` for `n ≥ 1`
(`240` roots at `n = 1`, `2160` vectors at `n = 2`). From `Θ_{E8} = E₄` and Mathlib's `q`-expansion of `E₄`. -/
theorem rE8_eq (n : ℕ) (hn : 1 ≤ n) : rE8 n = 240 * ArithmeticFunction.sigma 3 n := by
  have h : (rE8 n : ℂ) = (qExpansion 1 (E₄ : ℍ → ℂ)).coeff n := by
    have := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := thetaE8MF) (fun τ => hasSum_theta_q τ) n
    rw [thetaE8MF_eq_E4] at this
    exact this
  rw [E_qExpansion_coeff (by norm_num : 3 ≤ 4) ⟨2, rfl⟩ n, if_neg (by omega),
    show bernoulli 4 = -1 / 30 by decide +kernel] at h
  have h' : (rE8 n : ℂ) = 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
    rw [h]; norm_num
  exact_mod_cast h'

end ThetaOnH

/-! ### 10.2 The pair lattice `E8 ⊕ E8`: `Θ² = E₈` and `r(n) = 480 σ₇(n)` -/

section PairCoeff

open ModularForm ModularFormClass EisensteinSeries UpperHalfPlane Complex
open scoped ModularForm MatrixGroups

/-- Level-one dimension of weight 8 (copied from `Doubling.lean`). -/
theorem finrank_weight_eight : Module.finrank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
  have h := ModularForm.dimension_level_one 8 ⟨4, rfl⟩
  have h' : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
    simpa [Nat.ModEq] using h
  exact Module.rank_eq_one_iff_finrank_eq_one.mp h'

/-- In a one-dimensional space of level-one forms, two forms with the same nonzero constant term coincide
(copied from `Doubling.lean`). -/
theorem eq_of_finrank_one {k : ℤ} (hk : Module.finrank ℂ (ModularForm 𝒮ℒ k) = 1)
    (f g : ModularForm 𝒮ℒ k) (hf0 : (qExpansion 1 f).coeff 0 ≠ 0)
    (h0 : (qExpansion 1 f).coeff 0 = (qExpansion 1 g).coeff 0) : f = g := by
  have hf : f ≠ 0 := fun h => hf0 (by simp [h, qExpansion_zero])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp hk g
  have this : (qExpansion 1 (c • (f : ℍ → ℂ))).coeff 0 = (qExpansion 1 g).coeff 0 := by
    rw [show (c • (f : ℍ → ℂ)) = g from by rw [← hc]; rfl]
  rw [ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_smul,
    smul_eq_mul] at this
  rw [← h0] at this
  have hc1 : c = 1 := by
    have : c * (qExpansion 1 f).coeff 0 = 1 * (qExpansion 1 f).coeff 0 := by simpa using this
    exact mul_right_cancel₀ hf0 this
  subst hc1; simpa using hc

/-- The normalised Eisenstein series of weight 8: `E₈ = 1 + 480 q + ⋯`. -/
noncomputable def E8mf : ModularForm 𝒮ℒ 8 := E (by norm_num : 3 ≤ 8)

/-- **`E₄² = E₈`** (copied from `Doubling.E4_mul_E4`). -/
theorem E4_mul_E4 : ModularForm.mcast (by norm_num) (E₄.mul E₄) = E8mf := by
  refine eq_of_finrank_one finrank_weight_eight _ _ ?_ ?_
  all_goals
    simp [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul,
      E_qExpansion_coeff_zero _ ⟨2, rfl⟩, E8mf, E_qExpansion_coeff_zero _ ⟨4, rfl⟩]

/-- Pairs of vectors of `ℤ⁸`: the lattice `E₈ ⊕ E₈` in Cartan coordinates. -/
abbrev Pair : Type := (Fin 8 → ℤ) × (Fin 8 → ℤ)

/-- The half-norm of a pair, `(Q(v) + Q(w))/2`. -/
def Qhp (p : Pair) : ℕ := Qh p.1 + Qh p.2

/-- `r_{E8⊕E8}(m) = #{(v, w) ∈ ℤ⁸ × ℤ⁸ : Q(v) + Q(w) = 2m}`. -/
noncomputable def rPair (m : ℕ) : ℕ := Nat.card (Qhp ⁻¹' {m})

/-- Grouping a summable family by a `ℕ`-valued function with arbitrary fibres: `∑_v φ(f v) = ∑_m #f⁻¹(m) · φ(m)`. -/
lemma hasSum_fibre_gen {α : Type*} (f : α → ℕ) {a : ℂ} (φ : ℕ → ℂ)
    (h : HasSum (fun v : α => φ (f v)) a) :
    HasSum (fun m : ℕ => (Nat.card (f ⁻¹' {m}) : ℂ) * φ m) a := by
  have h2 := h.tsum_fiberwise f
  have key : ∀ m : ℕ, ∑' b : (f ⁻¹' {m}), φ (f b) = (Nat.card (f ⁻¹' {m}) : ℂ) * φ m := fun m => by
    have e : ∑' b : (f ⁻¹' {m}), φ (f b) = ∑' _ : (f ⁻¹' {m}), φ m :=
      tsum_congr fun b => by rw [show f b = m from b.2]
    rw [e, tsum_const, nsmul_eq_mul]
  simpa only [key] using h2

/-- **The q-expansion of `Θ_{E8⊕E8} = Θ_{E8}²`**: `Θ(τ)² = ∑_m r_{E8⊕E8}(m) qᵐ`. -/
theorem hasSum_theta_q_pair (τ : UpperHalfPlane) :
    HasSum (fun m : ℕ => (rPair m : ℂ) * Function.Periodic.qParam (1 : ℝ) τ ^ m) (ThetaH τ ^ 2) := by
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = cexp (2 * π * Complex.I * τ) := ⟨_, rfl⟩
  have hterm : ∀ v : Fin 8 → ℤ, cexp (π * Complex.I * (Qi v : ℂ) * τ) = z ^ (Qh v) := by
    intro v
    rw [hz, ← Complex.exp_nat_mul]
    congr 1
    have h2 : (Qi v : ℂ) = 2 * (Qh v : ℂ) := by
      have := (Qh_eq_iff v (Qh v)).mp rfl
      exact_mod_cast this
    rw [h2]; ring
  have hfun : (fun v : Fin 8 → ℤ => cexp (π * Complex.I * (Qi v : ℂ) * τ)) = fun v => z ^ (Qh v) := funext hterm
  have hs : Summable (fun v : Fin 8 → ℤ => z ^ (Qh v)) := by
    rw [← hfun]; exact summable_theta_term τ.im_pos
  have hsn : Summable (fun v : Fin 8 → ℤ => ‖z ^ (Qh v)‖) := summable_norm_iff.mpr hs
  have hH : HasSum (fun v : Fin 8 → ℤ => z ^ (Qh v)) (ThetaH τ) := by
    have := hs.hasSum
    have e : ThetaH τ = ∑' v : Fin 8 → ℤ, z ^ (Qh v) := by
      show ThetaE8c τ = _
      rw [ThetaE8c]; exact tsum_congr hterm
    rwa [e]
  have hsumm : Summable (fun p : Pair => z ^ (Qh p.1) * z ^ (Qh p.2)) :=
    summable_mul_of_summable_norm (f := fun v : Fin 8 → ℤ => z ^ (Qh v)) (g := fun v : Fin 8 → ℤ => z ^ (Qh v)) hsn hsn
  have hprod := HasSum.mul (f := fun v : Fin 8 → ℤ => z ^ (Qh v)) (g := fun v : Fin 8 → ℤ => z ^ (Qh v))
    hH hH hsumm
  have hp' : HasSum (fun p : Pair => (fun m : ℕ => z ^ m) (Qhp p)) (ThetaH τ ^ 2) := by
    rw [sq]
    refine hprod.congr_fun ?_
    intro p
    simp [Qhp, pow_add]
  have := hasSum_fibre_gen Qhp (fun m => z ^ m) hp'
  have hq : Function.Periodic.qParam (1 : ℝ) τ = z := by
    rw [hz, Function.Periodic.qParam]; simp
  rw [hq]
  exact this

/-- **`Θ_{E8}²` as a weight-8 level-one modular form** (the theta function of `E₈ ⊕ E₈`, equally of `D₁₆⁺`). -/
noncomputable def thetaPairMF : ModularForm 𝒮ℒ 8 :=
  ModularForm.mcast (by norm_num) (thetaE8MF.mul thetaE8MF)

/-- **`Θ_{E8⊕E8} = Θ_{E8}² = E₈`**: the weight-8 level-one space is one-dimensional (`finrank_weight_eight`), and
`Θ_{E8} = E₄` (`thetaE8MF_eq_E4`) with `E₄² = E₈` (`E4_mul_E4`). -/
theorem thetaPairMF_eq : thetaPairMF = E8mf := by
  rw [thetaPairMF, thetaE8MF_eq_E4]; exact E4_mul_E4

theorem thetaPairMF_apply (τ : UpperHalfPlane) : thetaPairMF τ = ThetaH τ ^ 2 := by
  rw [sq]
  simp only [thetaPairMF, ModularForm.coe_mcast]
  rfl

/-- **`r_{E8⊕E8}(n) = 480 σ₇(n)`** for `n ≥ 1`: the number of pairs `(v, w) ∈ ℤ⁸ × ℤ⁸` with `Q(v) + Q(w) = 2n`
(equivalently, of vectors of `E₈ ⊕ E₈`, or of `D₁₆⁺`, of norm `2n`). -/
theorem rPair_eq (n : ℕ) (hn : 1 ≤ n) : rPair n = 480 * ArithmeticFunction.sigma 7 n := by
  have hF : ∀ τ : UpperHalfPlane, HasSum (fun m : ℕ => (rPair m : ℂ) • Function.Periodic.qParam (1 : ℝ) τ ^ m)
      (thetaPairMF τ) := by
    intro τ
    rw [thetaPairMF_apply]
    simpa [smul_eq_mul] using hasSum_theta_q_pair τ
  have h : (rPair n : ℂ) = (qExpansion 1 (E8mf : UpperHalfPlane → ℂ)).coeff n := by
    have := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := thetaPairMF) hF n
    rw [thetaPairMF_eq] at this
    exact this
  rw [E8mf, E_qExpansion_coeff (by norm_num : 3 ≤ 8) ⟨4, rfl⟩ n, if_neg (by omega),
    show bernoulli 8 = -1 / 30 by decide +kernel] at h
  have h' : (rPair n : ℂ) = 480 * (ArithmeticFunction.sigma 7 n : ℂ) := by
    rw [h]; norm_num
  exact_mod_cast h'

end PairCoeff

/-! ### 10.3 The weight-8 Mellin machinery (adapted from `DLadder.lean` §Strip, §Generic: weight `4 → 8`, pole `u^{-8} → u^{-16}`) -/

section Strip8

/-! ### Strip form of the weak FE-pair Mellin transform (copied verbatim from `BKTheta.lean`; pure Mathlib) -/

/-- Mellin transform of `x ↦ x^{-k}` on `[1, ∞)`: `1/(k − s)` for `Re s < k`. -/
theorem hasMellin_rpow_neg_Ici {k : ℝ} {s : ℂ} (hs : s.re < k) :
    HasMellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s
      (1 / ((k : ℂ) - s)) := by
  have hs' : 0 < (-s).re + (k : ℂ).re := by simp; linarith
  have hG := hasMellin_cpow_Ioc (k : ℂ) hs'
  have hF : (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ)) =
      fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) (t ^ (-1 : ℝ)) := by
    funext t
    rw [Real.rpow_neg_one]
    by_cases ht : 1 ≤ t
    · have ht0 : 0 < t := by linarith
      have h1 : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht0, inv_le_one_of_one_le₀ ht⟩
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht), Set.indicator_of_mem h1,
        ← Complex.ofReal_cpow (inv_nonneg.mpr ht0.le), Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
    · have h1 : t⁻¹ ∉ Set.Ioc (0 : ℝ) 1 := by
        rintro ⟨h2, h3⟩
        have : 0 < t := inv_pos.mp h2
        have := (inv_le_one₀ this).mp h3
        exact ht this
      rw [Set.indicator_of_notMem (by simpa using ht), Set.indicator_of_notMem h1]
  refine ⟨?_, ?_⟩
  · rw [hF, MellinConvergent.comp_rpow (by norm_num : (-1 : ℝ) ≠ 0)]
    have e : s / ((-1 : ℝ) : ℂ) = -s := by push_cast; ring
    rw [e]; exact hG.1
  · have : mellin ((Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-k) : ℝ) : ℂ))) s =
        mellin (fun t => (Set.Ioc (0 : ℝ) 1).indicator (fun t : ℝ => (t : ℂ) ^ (k : ℂ)) t⁻¹) s := by
      rw [hF]; simp_rw [Real.rpow_neg_one]
    rw [this, mellin_comp_inv, hG.2]
    congr 1; ring

/-- The correction term separating `f_modif` from `f − f₀ − ε x^{-k} g₀`:
`ε g₀ x^{-k}` on `[1, ∞)` and `f₀` on `(0, 1]`. -/
noncomputable def corr (P : WeakFEPair ℂ) (x : ℝ) : ℂ :=
  (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => (P.ε * P.g₀) * ((x ^ (-P.k) : ℝ) : ℂ)) x +
    (Set.Ioc (0 : ℝ) 1).indicator (fun _ => P.f₀) x

/-- Mellin transform of the correction term: `ε g₀/(k − s) + f₀/s` for `0 < Re s < k`. -/
theorem hasMellin_corr (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (corr P) s ((P.ε * P.g₀) * (1 / ((P.k : ℂ) - s)) + P.f₀ * (1 / s)) := by
  have hF := hasMellin_rpow_neg_Ici hk
  have hI := hasMellin_one_Ioc h0
  have e : corr P = fun x => (P.ε * P.g₀) * (Set.Ici (1 : ℝ)).indicator (fun x : ℝ => ((x ^ (-P.k) : ℝ) : ℂ)) x +
      P.f₀ * (Set.Ioc (0 : ℝ) 1).indicator (fun _ => (1 : ℂ)) x := by
    funext x
    simp only [corr, Set.indicator_apply]
    split_ifs <;> simp
  rw [e]
  have h1 := hasMellin_const_smul hF.1 (P.ε * P.g₀)
  have h2 := hasMellin_const_smul hI.1 P.f₀
  have h3 := hasMellin_add h1.1 h2.1
  simp only [smul_eq_mul] at h1 h2 h3
  refine ⟨h3.1, ?_⟩
  rw [h3.2, h1.2, h2.2, hF.2, hI.2]

/-- `f_modif` is `f − f₀ − ε x^{-k} g₀` plus the correction, off the single point `x = 1`. -/
theorem f_modif_eq (P : WeakFEPair ℂ) {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    P.f_modif x = (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) + corr P x := by
  rcases lt_or_gt_of_ne hx1 with h | h
  · have h1 : x ∉ Set.Ici (1 : ℝ) := by simpa using h
    have h2 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨hx, h.le⟩
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_notMem (by simpa using h.le), Set.indicator_of_mem (Set.mem_Ioo.mpr ⟨hx, h⟩),
      Set.indicator_of_notMem h1, Set.indicator_of_mem h2, smul_eq_mul]
    ring
  · have h1 : x ∈ Set.Ici (1 : ℝ) := h.le
    have h2 : x ∉ Set.Ioc (0 : ℝ) 1 := by simpa using fun _ => h
    simp only [WeakFEPair.f_modif, corr, Pi.add_apply]
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr h), Set.indicator_of_notMem (Set.notMem_Ioo_of_ge h.le),
      Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    ring

/-- **Strip form of the weak FE-pair Mellin transform.** For `0 < Re s < k` the transform of
`f − f₀ − ε x^{-k} g₀` (subtract BOTH constant terms) converges and equals `Λ(s)`. -/
theorem hasMellin_strip (P : WeakFEPair ℂ) {s : ℂ} (h0 : 0 < s.re) (hk : s.re < P.k) :
    HasMellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s (P.Λ s) := by
  have hm : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have hc := hasMellin_corr P h0 hk
  have hsub := hasMellin_sub hm hc.1
  have hae : (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x => P.f_modif x - corr P x := by
    have hne : ∀ᵐ x ∂(volume.restrict (Set.Ioi (0 : ℝ))), x ≠ 1 := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have : ∀ᵐ x ∂(volume : Measure ℝ), x ∉ ({1} : Set ℝ) :=
        compl_mem_ae_iff.mpr (Set.subsingleton_singleton.measure_zero _)
      exact this.mono fun x hx _ => hx
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with x hx1 hx0
    rw [f_modif_eq P hx0 hx1]; ring
  have hae2 : (fun x : ℝ => (x : ℂ) ^ (s - 1) •
        (P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun x : ℝ => (x : ℂ) ^ (s - 1) • (P.f_modif x - corr P x) :=
    hae.mono fun x hx => congrArg _ hx
  refine ⟨?_, ?_⟩
  · exact (hsub.1.congr hae2.symm)
  · have e1 : mellin (fun x => P.f x - P.f₀ - (P.ε * ((x ^ (-P.k) : ℝ) : ℂ)) * P.g₀) s =
        mellin (fun x => P.f_modif x - corr P x) s := integral_congr_ae hae2
    rw [e1, hsub.2, hc.2]
    show P.Λ₀ s - _ = P.Λ s
    simp only [WeakFEPair.Λ, smul_eq_mul]
    ring

end Strip8

section Generic8

variable {ι : Type*} [Countable ι]

/-- Hypotheses on a family of norms `q` of the nonzero vectors of a lattice: every norm is `≥ 1`, the theta series
converges for every `t > 0`, and `Θ(1/t) = t^8 Θ(t)` where `Θ = 1 + thetaP`. -/
structure ThetaData8 (q : ι → ℝ) : Prop where
  one_le : ∀ x, 1 ≤ q x
  summable : ∀ t : ℝ, 0 < t → Summable fun x => rexp (-π * q x * t)
  feq : ∀ t : ℝ, 0 < t →
    1 + ∑' x, rexp (-π * q x * (1 / t)) = t ^ 8 * (1 + ∑' x, rexp (-π * q x * t))

variable {q : ι → ℝ}

lemma thetaP_nonneg (t : ℝ) : 0 ≤ thetaP q t := tsum_nonneg fun _ => (Real.exp_pos _).le

lemma thetaP_le (hd : ThetaData8 q) {t : ℝ} (ht : 1 ≤ t) :
    thetaP q t ≤ rexp (-π * (t - 1)) * thetaP q 1 := by
  unfold thetaP
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun x => ?_) (hd.summable t (by linarith))
    ((hd.summable 1 one_pos).mul_left _)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 := hd.one_le x
  nlinarith [Real.pi_pos, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht),
    mul_nonneg Real.pi_pos.le (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr ht))]

lemma thetaP_isBigO (hd : ThetaData8 q) (r : ℝ) :
    (fun t => thetaP q t) =O[atTop] (fun t : ℝ => t ^ r) := by
  have h1 : (fun t => thetaP q t) =O[atTop] (fun t : ℝ => rexp (-π * t)) := by
    refine Asymptotics.IsBigO.of_bound (rexp π * thetaP q 1) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rw [Real.norm_of_nonneg (thetaP_nonneg t), Real.norm_of_nonneg (Real.exp_pos _).le]
    refine (thetaP_le hd ht).trans (le_of_eq ?_)
    rw [show -π * (t - 1) = π + -π * t by ring, Real.exp_add]
    ring
  exact h1.trans (isLittleO_exp_neg_mul_rpow_atTop Real.pi_pos r).isBigO

lemma continuousOn_thetaP (hd : ThetaData8 q) : ContinuousOn (thetaP q) (Set.Ioi 0) := by
  refine continuousOn_of_forall_continuousAt fun t₀ ht₀ => ?_
  have ha : (0 : ℝ) < t₀ / 2 := by have := Set.mem_Ioi.mp ht₀; linarith
  have hc : ContinuousOn (thetaP q) (Set.Ici (t₀ / 2)) := by
    refine continuousOn_tsum (u := fun x => rexp (-π * q x * (t₀ / 2))) (fun x => ?_)
      (hd.summable _ ha) (fun x t ht => ?_)
    · exact (by fun_prop : Continuous fun t : ℝ => rexp (-π * q x * t)).continuousOn
    · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ π * q x := mul_nonneg Real.pi_pos.le (by linarith [hd.one_le x])
      nlinarith [Set.mem_Ici.mp ht]
  exact hc.continuousAt (Ici_mem_nhds (by have := Set.mem_Ioi.mp ht₀; linarith))

/-- **The weak FE-pair of a lattice theta series**: `f = g = Θ = 1 + thetaP`, weight `k = 8`, root number `ε = 1`,
constant terms `f₀ = g₀ = 1`. -/
noncomputable def thetaFE (hd : ThetaData8 q) : WeakFEPair ℂ where
  f := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  g := fun t => ((1 + thetaP q t : ℝ) : ℂ)
  k := 8
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_thetaP hd |>.const_add 1)).locallyIntegrableOn
    measurableSet_Ioi
  hg_int := (Complex.continuous_ofReal.comp_continuousOn (continuousOn_thetaP hd |>.const_add 1)).locallyIntegrableOn
    measurableSet_Ioi
  hk := by norm_num
  hε := one_ne_zero
  h_feq := by
    intro x hx
    have hx' : 0 < x := hx
    have h := hd.feq x hx'
    have : (1 + thetaP q (1 / x) : ℝ) = x ^ (8 : ℝ) * (1 + thetaP q x) := by
      simpa [thetaP, Real.rpow_natCast] using h
    simp only [one_mul, smul_eq_mul]
    rw [← Complex.ofReal_mul, this]
  hf_top := fun r => by
    have h : (fun t : ℝ => ((1 + thetaP q t : ℝ) : ℂ) - 1) = fun t => ((thetaP q t : ℝ) : ℂ) := by
      funext t; push_cast; ring
    simp only [h]
    exact Complex.isBigO_ofReal_left.mpr (thetaP_isBigO hd r)
  hg_top := fun r => by
    have h : (fun t : ℝ => ((1 + thetaP q t : ℝ) : ℂ) - 1) = fun t => ((thetaP q t : ℝ) : ℂ) := by
      funext t; push_cast; ring
    simp only [h]
    exact Complex.isBigO_ofReal_left.mpr (thetaP_isBigO hd r)

lemma integrableOn_term {r : ℝ} (hr : 0 < r) {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * rexp (-(r * t))) (Set.Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := σ - 1) (b := r) (by linarith)
    one_pos hr
  refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp [neg_mul]

/-- The Mellin integrand of the nonzero theta series is integrable for real `σ > 8` (from the weak FE-pair). -/
lemma integrableOn_G (hd : ThetaData8 q) {σ : ℝ} (hσ : 8 < σ) :
    IntegrableOn (fun t : ℝ => t ^ (σ - 1) * thetaP q t) (Set.Ioi 0) := by
  have hmc : MellinConvergent (fun t : ℝ => (thetaFE hd).f t - (thetaFE hd).f₀) (σ : ℂ) :=
    ((thetaFE hd).hasMellin (s := (σ : ℂ)) (by simpa [thetaFE] using hσ)).1
  have h2 : IntegrableOn (fun t : ℝ => ‖(t : ℂ) ^ ((σ : ℂ) - 1) • ((thetaFE hd).f t - (thetaFE hd).f₀)‖)
      (Set.Ioi 0) := hmc.norm
  refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht' : 0 < t := ht
  have h1 : ((thetaFE hd).f t - (thetaFE hd).f₀) = ((thetaP q t : ℝ) : ℂ) := by
    simp [thetaFE]
  simp only [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (thetaP_nonneg t)]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht']
  simp

/-- **Summability of the Epstein series**, for real `σ > 8`: `∑ₓ q(x)^{-σ} < ∞`. No lattice-point counting: it
follows from the Mellin convergence given by the functional equation. -/
lemma summable_rpow (hd : ThetaData8 q) {σ : ℝ} (hσ : 8 < σ) : Summable fun x => 1 / q x ^ σ := by
  have hσ0 : 0 < σ := by linarith
  have hq : ∀ x, 0 < q x := fun x => by linarith [hd.one_le x]
  have hf : Summable fun x => (1 / (π * q x)) ^ σ * Real.Gamma σ := by
    refine summable_of_sum_le (c := ∫ t in Set.Ioi 0, t ^ (σ - 1) * thetaP q t)
      (fun x => by have := hq x; positivity) (fun u => ?_)
    have hpq : ∀ x, 0 < π * q x := fun x => mul_pos Real.pi_pos (hq x)
    have e1 : ∀ x ∈ u, (1 / (π * q x)) ^ σ * Real.Gamma σ =
        ∫ t in Set.Ioi 0, t ^ (σ - 1) * rexp (-(π * q x * t)) := by
      intro x _
      rw [integral_rpow_mul_exp_neg_mul_Ioi hσ0 (hpq x)]
    rw [Finset.sum_congr rfl e1, ← integral_finsetSum _ (fun x _ => integrableOn_term (hpq x) hσ0)]
    refine setIntegral_mono_on (integrable_finsetSum _ (fun x _ => integrableOn_term (hpq x) hσ0))
      (integrableOn_G hd hσ) measurableSet_Ioi (fun t ht => ?_)
    have ht' : 0 < t := ht
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht'.le _)
    unfold thetaP
    refine ((hd.summable t ht').sum_le_tsum u (fun x _ => (Real.exp_pos _).le)).trans' ?_
    refine le_of_eq (Finset.sum_congr rfl fun x _ => ?_)
    congr 1; ring
  have hc : 0 < Real.Gamma σ := Real.Gamma_pos_of_pos hσ0
  have := hf.mul_left (π ^ σ / Real.Gamma σ)
  refine this.congr (fun x => ?_)
  have hx := hq x
  rw [one_div, Real.inv_rpow (mul_pos Real.pi_pos hx).le, Real.mul_rpow Real.pi_pos.le hx.le]
  have : 0 < π ^ σ := Real.rpow_pos_of_pos Real.pi_pos σ
  have : 0 < q x ^ σ := Real.rpow_pos_of_pos hx σ
  field_simp

/-- The Epstein zeta function of the family `q`: `Z(w) = ∑ₓ q(x)^{-w}` (absolutely convergent for `Re w > 8`
under `ThetaData8`, `summable_rpow`). -/
noncomputable def epstein (q : ι → ℝ) (w : ℂ) : ℂ := ∑' x, ((q x : ℝ) : ℂ) ^ (-w)

/-- **Step 1, termwise Mellin identity.** For `Re s > 8`, the Mellin transform of the nonzero theta series, which is
`Λ(s)` of the weak FE-pair, is the termwise sum `∑ₓ π^{-s} Γ(s) q(x)^{-s}`. -/
theorem hasSum_mellin_thetaFE (hd : ThetaData8 q) {s : ℂ} (hs : 8 < s.re) :
    HasSum (fun x => (π : ℂ) ^ (-s) * Complex.Gamma s * 1 / ((q x : ℝ) : ℂ) ^ s) ((thetaFE hd).Λ s) := by
  have hs0 : 0 < s.re := by linarith
  have hk : (thetaFE hd).k < s.re := by simpa [thetaFE] using hs
  have hM := (thetaFE hd).hasMellin hk
  have hF : (fun t : ℝ => (thetaFE hd).f t - (thetaFE hd).f₀) = fun t => ((thetaP q t : ℝ) : ℂ) := by
    funext t; simp [thetaFE]
  rw [hF] at hM
  have hq : ∀ x, (1 : ℂ) = 0 ∨ 0 < q x := fun x => Or.inr (by linarith [hd.one_le x])
  have := hasSum_mellin_pi_mul (a := fun _ => (1 : ℂ)) (q := q) (F := fun t => ((thetaP q t : ℝ) : ℂ))
    (s := s) hq hs0 (fun t ht => ?_) ?_
  · rw [← hM.2]; exact this
  · have h := ((hd.summable t ht).hasSum)
    have h2 := Complex.hasSum_ofReal.mpr h
    simpa [thetaP] using h2
  · simpa using (summable_rpow hd hs)

/-- **Step 1.** For `Re s > 8`: `Λ(s) = π^{-s} Γ(s) Z(s)`, with `Z` the Epstein zeta function. -/
theorem Λ_eq_epstein (hd : ThetaData8 q) {s : ℂ} (hs : 8 < s.re) :
    (thetaFE hd).Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * epstein q s := by
  rw [← (hasSum_mellin_thetaFE hd hs).tsum_eq, epstein, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [Complex.cpow_neg, Complex.cpow_neg (((q x : ℝ) : ℂ)), mul_one, div_eq_mul_inv]

/-- Mellin transforms only see the values on `(0, ∞)`. -/
lemma mellin_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) (s : ℂ) :
    mellin f s = mellin g s :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht => by simp only [h t ht]

/-- Convergence of a Mellin transform only depends on the values on `(0, ∞)`. -/
lemma mellinConvergent_congr_pos {f g : ℝ → ℂ} (h : ∀ t, 0 < t → f t = g t) {s : ℂ}
    (hf : MellinConvergent f s) : MellinConvergent g s :=
  hf.congr_fun (fun t ht => by simp only [h t ht]) measurableSet_Ioi

/-- Substituting `t = u²` halves the Mellin variable: `𝓜(F ∘ (·²))(s) = ½ 𝓜F(s/2)`. -/
lemma hasMellin_comp_sq {F G : ℝ → ℂ} {s L : ℂ} (h : HasMellin F (s / 2) L)
    (hG : ∀ u : ℝ, 0 < u → G u = F (u ^ (2 : ℝ))) : HasMellin G s ((1 / 2 : ℂ) * L) := by
  have e : s / ((2 : ℝ) : ℂ) = s / 2 := by push_cast; rfl
  have hC : MellinConvergent (fun u : ℝ => F (u ^ (2 : ℝ))) s := by
    rw [MellinConvergent.comp_rpow (by norm_num : (2 : ℝ) ≠ 0), e]; exact h.1
  refine ⟨mellinConvergent_congr_pos (fun u hu => (hG u hu).symm) hC, ?_⟩
  rw [mellin_congr_pos hG, mellin_comp_rpow, e, h.2]
  simp

/-- The periodized ground state `P(u) = ∑ₓ e^{-π u² q(x)}` (the sum over the nonzero vectors). -/
noncomputable def periodized (q : ι → ℝ) (u : ℝ) : ℝ := thetaP q (u ^ 2)

/-- The regularised periodized ground state: subtract the pole `u^{-16}` at `0`. -/
noncomputable def periodizedReg (q : ι → ℝ) (u : ℝ) : ℝ := periodized q u - (u ^ 16)⁻¹

/-- **Mellin transform of `P`, region of convergence.** For `Re s > 16`, `𝓜P(s) = ½ Λ(s/2)`. -/
theorem hasMellin_periodized (hd : ThetaData8 q) {s : ℂ} (hs : 16 < s.re) :
    HasMellin (fun u => ((periodized q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hk : (thetaFE hd).k < (s / 2).re := by simp [thetaFE]; linarith
  have hM := (thetaFE hd).hasMellin hk
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  simp [thetaFE, periodized]

/-- **Step 1 in the `u`-variable.** For `Re s > 16`: `𝓜P(s) = ½ π^{-s/2} Γ(s/2) Z(s/2)`, `Z` the Epstein zeta. -/
theorem mellin_periodized_eq_epstein (hd : ThetaData8 q) {s : ℂ} (hs : 16 < s.re) :
    mellin (fun u => ((periodized q u : ℝ) : ℂ)) s =
      (1 / 2 : ℂ) * ((π : ℂ) ^ (-(s / 2)) * Complex.Gamma (s / 2) * epstein q (s / 2)) := by
  rw [(hasMellin_periodized hd hs).2, Λ_eq_epstein hd (by simp; linarith)]

/-- **Strip form.** For `0 < Re s < 16`, the regularised ground state `P(u) − u^{-16}` has a convergent Mellin
transform, equal to `½ Λ(s/2)`, the analytic continuation of the Epstein–Mellin expression. -/
theorem hasMellin_periodizedReg (hd : ThetaData8 q) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 16) :
    HasMellin (fun u => ((periodizedReg q u : ℝ) : ℂ)) s ((1 / 2 : ℂ) * (thetaFE hd).Λ (s / 2)) := by
  have hs0 : 0 < (s / 2).re := by simpa using h0
  have hs1 : (s / 2).re < (thetaFE hd).k := by simp [thetaFE]; linarith
  have hM := hasMellin_strip (thetaFE hd) hs0 hs1
  refine hasMellin_comp_sq hM (fun u hu => ?_)
  have h8 : (u ^ (2 : ℝ)) ^ (-(8 : ℝ)) = (u ^ 16)⁻¹ := by
    rw [← Real.rpow_mul hu.le, show (2 : ℝ) * -8 = -((16 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu.le,
      Real.rpow_natCast]
  simp [thetaFE, periodizedReg, periodized]
  ring

/-- **Functional equation of the weak FE-pair**: `Λ(8 − w) = Λ(w)`. -/
theorem Λ_functional (hd : ThetaData8 q) (w : ℂ) : (thetaFE hd).Λ (8 - w) = (thetaFE hd).Λ w := by
  have h := (thetaFE hd).functional_equation w
  have hs : (thetaFE hd).symm.Λ w = (thetaFE hd).Λ w := by
    simp [WeakFEPair.Λ, WeakFEPair.Λ₀, WeakFEPair.f_modif, thetaFE]
  rw [hs] at h
  have hk : ((thetaFE hd).k : ℂ) = 8 := by simp [thetaFE]
  have he : (thetaFE hd).ε = 1 := rfl
  rw [hk, he, one_smul] at h
  exact h

/-- `Λ` is holomorphic away from its two simple poles `w = 0` and `w = 8`. -/
theorem Λ_differentiableAt (hd : ThetaData8 q) {w : ℂ} (h0 : w ≠ 0) (h8 : w ≠ 8) :
    DifferentiableAt ℂ (thetaFE hd).Λ w :=
  (thetaFE hd).differentiableAt_Λ (Or.inl h0) (Or.inl (by simpa [thetaFE] using h8))

end Generic8

/-! ### 10.4 `E8 ⊕ E8` satisfies the weight-8 theta data -/

section PairTheta

open Matrix CartanMatrix

/-- The nonzero vectors of `E₈ ⊕ E₈` in Cartan coordinates. -/
abbrev PairNz : Type := {p : Pair // p ≠ 0}

/-- The norm `Q(v) + Q(w)` of a nonzero pair (even, `≥ 2`). -/
noncomputable def Qpr (p : PairNz) : ℝ := (Qi p.1.1 : ℝ) + (Qi p.1.2 : ℝ)

lemma hasSum_thetaR_pair {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : Pair => rexp (-π * ((Qi p.1 : ℝ) + (Qi p.2 : ℝ)) * t)) (thetaR t ^ 2) := by
  have hs := summable_Qi ht
  have hf : HasSum (fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t)) (thetaR t) := hs.hasSum
  have hsumm : Summable (fun p : Pair => rexp (-π * (Qi p.1 : ℝ) * t) * rexp (-π * (Qi p.2 : ℝ) * t)) :=
    Summable.mul_of_nonneg (f := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t))
      (g := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t)) hs hs
      (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have h := HasSum.mul (f := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t))
    (g := fun v : Fin 8 → ℤ => rexp (-π * (Qi v : ℝ) * t)) hf hf hsumm
  rw [← sq] at h
  refine h.congr_fun ?_
  intro p
  rw [← Real.exp_add]
  congr 1
  ring

/-- The nonzero pairs: `∑_{p ≠ 0} e^{-π Q(p) t} = Θ(t)² − 1`. -/
lemma hasSum_PairNz {t : ℝ} (ht : 0 < t) :
    HasSum (fun p : PairNz => rexp (-π * Qpr p * t)) (thetaR t ^ 2 - 1) := by
  have h := hasSum_ite_sub_hasSum (hasSum_thetaR_pair ht) 0
  have h0 : rexp (-π * ((Qi (0 : Pair).1 : ℝ) + (Qi (0 : Pair).2 : ℝ)) * t) = 1 := by simp [Qi]
  rw [h0] at h
  have hS : (fun p : Pair => if p = 0 then 0 else rexp (-π * ((Qi p.1 : ℝ) + (Qi p.2 : ℝ)) * t)) =
      {p : Pair | p ≠ 0}.indicator (fun p : Pair => rexp (-π * ((Qi p.1 : ℝ) + (Qi p.2 : ℝ)) * t)) := by
    funext p
    by_cases hp : p = 0 <;> simp [hp, Set.indicator]
  rw [hS] at h
  exact (hasSum_subtype_iff_indicator (f := fun p : Pair => rexp (-π * ((Qi p.1 : ℝ) + (Qi p.2 : ℝ)) * t))
    (s := {p : Pair | p ≠ 0})).mpr h

/-- **Theta data of `E₈ ⊕ E₈`**: norms `≥ 1` (indeed `≥ 2`), convergent theta series, and the weight-8 inversion
`Θ(1/t) = t⁸ Θ(t)` with `Θ = 1 + ∑_{p ≠ 0} e^{-π Q(p) t} = Θ_{E8}²`. -/
theorem pair_thetaData : ThetaData8 Qpr where
  one_le := fun x => by
    have hx := x.2
    have h1 : 0 ≤ Qi x.1.1 := Qi_nonneg _
    have h2 : 0 ≤ Qi x.1.2 := Qi_nonneg _
    have h3 : 2 ≤ Qi x.1.1 + Qi x.1.2 := by
      by_cases ha : x.1.1 = 0
      · have hb : x.1.2 ≠ 0 := fun hb => hx (Prod.ext ha hb)
        have : 2 ≤ Qi x.1.2 := two_le_Qz ⟨x.1.2, hb⟩
        omega
      · have : 2 ≤ Qi x.1.1 := two_le_Qz ⟨x.1.1, ha⟩
        omega
    have h4 : (2 : ℝ) ≤ (Qi x.1.1 : ℝ) + (Qi x.1.2 : ℝ) := by exact_mod_cast h3
    unfold Qpr
    linarith
  summable := fun t ht => (hasSum_PairNz ht).summable
  feq := fun t ht => by
    have h1 := (hasSum_PairNz (one_div_pos.mpr ht)).tsum_eq
    have h2 := (hasSum_PairNz ht).tsum_eq
    rw [h1, h2, thetaR_inv ht]
    ring

/-- The weak FE-pair of `Θ_{E8⊕E8}`. -/
noncomputable abbrev PairFE : WeakFEPair ℂ := thetaFE pair_thetaData

/-- **The `E₈ ⊕ E₈` Epstein zeta function** `Z(w) = ∑_{p ≠ 0} (Q(v) + Q(w'))^{-w}` (convergent for `Re w > 8`). -/
noncomputable def ZPair (w : ℂ) : ℂ := epstein Qpr w

/-- The `E₈ ⊕ E₈` absorption state `P₁₆(u) = ∑_{p ≠ 0} e^{-π u² Q(p)}`. -/
noncomputable def P16 (u : ℝ) : ℝ := periodized Qpr u

/-- The regularised absorption state `P₁₆(u) − u^{-16}`. -/
noncomputable def P16reg (u : ℝ) : ℝ := periodizedReg Qpr u

end PairTheta

/-! ### 10.5 `Z_{E8⊕E8}(s) = 480 · 2^{-s} ζ(s) ζ(s − 7)` -/

section PairEpstein

open Matrix CartanMatrix Complex

/-- `L(n ↦ n⁷, s) = ζ(s − 7)` for `Re s > 8`. -/
theorem LSeries_pow7_eq_riemannZeta {s : ℂ} (hs : 8 < s.re) :
    LSeries (fun n : ℕ => (n : ℂ) ^ 7) s = riemannZeta (s - 7) := by
  have hs1 : 1 < (s - 7).re := by rw [Complex.sub_re]; norm_num; linarith
  rw [← LSeries_one_eq_riemannZeta hs1]
  unfold LSeries
  refine tsum_congr (fun n => ?_)
  rcases eq_or_ne n 0 with hn | hn
  · subst hn; simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply,
        Complex.cpow_sub _ _ (Nat.cast_ne_zero.mpr hn)]
    have : (n : ℂ) ^ (7 : ℂ) = (n : ℂ) ^ 7 := by exact_mod_cast Complex.cpow_natCast (n : ℂ) 7
    rw [this]
    have h3 : (n : ℂ) ^ 7 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hn)
    have h4 : (n : ℂ) ^ s ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (Nat.cast_ne_zero.mpr hn)
    field_simp

theorem LSeriesSummable_pow7 {s : ℂ} (hs : 8 < s.re) :
    LSeriesSummable (fun n : ℕ => (n : ℂ) ^ 7) s := by
  refine LSeriesSummable_of_le_const_mul_rpow (x := 8) hs ⟨1, fun n _ => ?_⟩
  simp [show (8 : ℝ) - 1 = ((7 : ℕ) : ℝ) by norm_num]

/-- **`L(σ₇, s) = ζ(s) ζ(s − 7)` for `Re s > 8`**, as a `HasSum` over the terms `σ₇(n)/nˢ`. -/
theorem LSeriesHasSum_sigma7 {s : ℂ} (hs : 8 < s.re) :
    LSeriesHasSum (fun n => (ArithmeticFunction.sigma 7 n : ℂ)) s
      (riemannZeta s * riemannZeta (s - 7)) := by
  have hs1 : 1 < s.re := by linarith
  have hz : LSeriesHasSum (fun n => (ArithmeticFunction.zeta n : ℂ)) s (riemannZeta s) :=
    LSeriesHasSum_zeta hs1
  have hc : LSeriesHasSum (fun n : ℕ => (n : ℂ) ^ 7) s (riemannZeta (s - 7)) := by
    have := (LSeriesSummable_pow7 hs).LSeriesHasSum
    rwa [LSeries_pow7_eq_riemannZeta hs] at this
  have hzc : (fun n => (ArithmeticFunction.zeta n : ℂ))
      = ⇑(↑ArithmeticFunction.zeta : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply]
  have hpc : (fun n : ℕ => (n : ℂ) ^ 7)
      = ⇑(↑(ArithmeticFunction.pow 7) : ArithmeticFunction ℂ) := by
    funext n; simp [ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply]
  have hconv : LSeries.convolution (fun n => (ArithmeticFunction.zeta n : ℂ))
        (fun n : ℕ => (n : ℂ) ^ 7) = (fun n => (ArithmeticFunction.sigma 7 n : ℂ)) := by
    rw [hzc, hpc, ArithmeticFunction.coe_mul, ← ArithmeticFunction.natCoe_mul,
        zeta_mul_pow_eq_sigma]
    funext n; simp [ArithmeticFunction.natCoe_apply]
  rw [← hconv]
  exact hz.convolution hc

lemma norm_epstein_pair_term {s : ℂ} (x : PairNz) :
    ‖((Qpr x : ℝ) : ℂ) ^ (-s)‖ = 1 / Qpr x ^ s.re := by
  have hq : 0 < Qpr x := lt_of_lt_of_le one_pos (pair_thetaData.one_le x)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.neg_re, Real.rpow_neg hq.le, one_div]

lemma hasSum_epstein_pair_all {s : ℂ} (hs : 8 < s.re) :
    HasSum (fun p : Pair => ((((Qi p.1 : ℝ) + (Qi p.2 : ℝ) : ℝ)) : ℂ) ^ (-s)) (ZPair s) := by
  have hZ : Summable fun x : PairNz => ((Qpr x : ℝ) : ℂ) ^ (-s) :=
    Summable.of_norm (by simpa only [norm_epstein_pair_term] using summable_rpow pair_thetaData hs)
  have h1 : HasSum (fun x : PairNz => ((Qpr x : ℝ) : ℂ) ^ (-s)) (ZPair s) := hZ.hasSum
  have h2 := (hasSum_subtype_iff_indicator
    (f := fun p : Pair => ((((Qi p.1 : ℝ) + (Qi p.2 : ℝ) : ℝ)) : ℂ) ^ (-s))
    (s := {p : Pair | p ≠ 0})).mp h1
  have e : {p : Pair | p ≠ 0}.indicator
      (fun p : Pair => ((((Qi p.1 : ℝ) + (Qi p.2 : ℝ) : ℝ)) : ℂ) ^ (-s)) =
      fun p : Pair => ((((Qi p.1 : ℝ) + (Qi p.2 : ℝ) : ℝ)) : ℂ) ^ (-s) := by
    funext p
    by_cases hp : p = 0
    · have hs0 : -s ≠ 0 := by
        intro h; have : s = 0 := neg_eq_zero.mp h
        rw [this] at hs; simp at hs; linarith
      simp [hp, Qi, Complex.zero_cpow hs0]
    · simp [Set.indicator, hp]
  rwa [e] at h2

/-- Grouping the Epstein series by the half-norm: `Z(s) = ∑_m r(m) (2m)^{-s}`. -/
theorem hasSum_ZPair_fibre {s : ℂ} (hs : 8 < s.re) :
    HasSum (fun m : ℕ => (rPair m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) (ZPair s) := by
  have h := hasSum_epstein_pair_all hs
  have e : (fun p : Pair => ((((Qi p.1 : ℝ) + (Qi p.2 : ℝ) : ℝ)) : ℂ) ^ (-s)) =
      fun p => (fun m : ℕ => (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) (Qhp p) := by
    funext p
    have h1 := (Qh_eq_iff p.1 (Qh p.1)).mp rfl
    have h2 := (Qh_eq_iff p.2 (Qh p.2)).mp rfl
    have h1' : (Qi p.1 : ℝ) = 2 * (Qh p.1 : ℝ) := by exact_mod_cast h1
    have h2' : (Qi p.2 : ℝ) = 2 * (Qh p.2 : ℝ) := by exact_mod_cast h2
    simp only [Qhp]
    congr 2
    push_cast
    rw [h1', h2']
    ring
  rw [e] at h
  exact hasSum_fibre_gen Qhp _ h

/-- **`Z_{E8⊕E8}(s) = 480 · 2^{-s} · ζ(s) · ζ(s − 7)` for `Re s > 8`**, via `r(n) = 480 σ₇(n)` (`rPair_eq`) and
`L(σ₇, s) = ζ(s) ζ(s − 7)`. -/
theorem ZPair_eq_zeta {s : ℂ} (hs : 8 < s.re) :
    ZPair s = 480 * (2 : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 7)) := by
  have h1 := hasSum_ZPair_fibre hs
  have h2 := (LSeriesHasSum_sigma7 hs).mul_left (480 * (2 : ℂ) ^ (-s))
  have hs0 : -s ≠ 0 := by
    intro h; have : s = 0 := neg_eq_zero.mp h
    rw [this] at hs; simp at hs; linarith
  have key : ∀ m : ℕ, (rPair m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s) =
      480 * (2 : ℂ) ^ (-s) * LSeries.term (fun n => (ArithmeticFunction.sigma 7 n : ℂ)) s m := by
    intro m
    rcases eq_or_ne m 0 with hm | hm
    · subst hm; simp [Complex.zero_cpow hs0, LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hm, rPair_eq m (Nat.one_le_iff_ne_zero.mpr hm)]
      have e1 : (((2 * m : ℕ) : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * ((m : ℝ) : ℂ) := by push_cast; ring
      rw [e1, Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg m), Complex.cpow_neg ((m : ℝ) : ℂ)]
      push_cast
      field_simp
  have h3 : HasSum (fun m : ℕ => (rPair m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s))
      (480 * (2 : ℂ) ^ (-s) * (riemannZeta s * riemannZeta (s - 7))) := by
    have : (fun m : ℕ => (rPair m : ℂ) * (((2 * m : ℕ) : ℝ) : ℂ) ^ (-s)) =
        fun i => 480 * (2 : ℂ) ^ (-s) *
          LSeries.term (fun n => (ArithmeticFunction.sigma 7 n : ℂ)) s i := funext key
    rw [this]; exact h2
  exact h1.unique h3

end PairEpstein

/-! ### 10.6 Analytic continuation and the D16 absorption statement -/

section PairContinuation

open Complex

/-- For `Re w > 8`: `Λ(w) = π^{-w} Γ(w) Z(w)` (the Epstein identity for the pair lattice). -/
theorem Λ_pair_eq_epstein {s : ℂ} (hs : 8 < s.re) :
    PairFE.Λ s = (π : ℂ) ^ (-s) * Complex.Gamma s * ZPair s :=
  Λ_eq_epstein pair_thetaData hs

/-- The continued `E₈ ⊕ E₈` Epstein zeta function `π^w Λ(w) / Γ(w)`. -/
noncomputable def ZPaircont (w : ℂ) : ℂ := (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ * PairFE.Λ w

/-- The closed form `480 · 2^{-w} · ζ(w) · ζ(w − 7)`. -/
noncomputable def Zfun7 (w : ℂ) : ℂ := 480 * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 7))

lemma ZPaircont_differentiableAt {w : ℂ} (h0 : w ≠ 0) (h8 : w ≠ 8) : DifferentiableAt ℂ ZPaircont w := by
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (π : ℂ) ^ w) w :=
    (differentiableAt_id.const_cpow (Or.inl (by exact_mod_cast Real.pi_ne_zero)))
  have h2 : DifferentiableAt ℂ (fun w : ℂ => (Complex.Gamma w)⁻¹) w := by
    have := (Complex.differentiable_one_div_Gamma w)
    simpa [one_div] using this
  exact (h1.mul h2).mul (Λ_differentiableAt pair_thetaData h0 h8)

lemma Zfun7_differentiableAt {w : ℂ} (h1 : w ≠ 1) (h8 : w ≠ 8) : DifferentiableAt ℂ Zfun7 w := by
  have a : DifferentiableAt ℂ (fun w : ℂ => (2 : ℂ) ^ (-w)) w :=
    (differentiableAt_id.neg).const_cpow (Or.inl two_ne_zero)
  have b : DifferentiableAt ℂ riemannZeta w := differentiableAt_riemannZeta h1
  have c : DifferentiableAt ℂ (fun w : ℂ => riemannZeta (w - 7)) w := by
    have h : w - 7 ≠ 1 := fun h => h8 (by linear_combination h)
    exact (differentiableAt_riemannZeta h).comp w (differentiableAt_id.sub_const 7)
  exact ((differentiableAt_const _).mul a).mul (b.mul c)

lemma ZPaircont_eq_Zfun7_of_re {w : ℂ} (hw : 8 < w.re) : ZPaircont w = Zfun7 w := by
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  unfold ZPaircont Zfun7
  rw [Λ_pair_eq_epstein hw, ZPair_eq_zeta hw, Complex.cpow_neg]
  field_simp

/-- **Analytic continuation of the `E₈ ⊕ E₈` Epstein zeta.** For `w ∉ {0, 1, 8}`,
`π^w Λ(w) / Γ(w) = 480 · 2^{-w} · ζ(w) · ζ(w − 7)`: both sides are holomorphic on the connected open set
`ℂ ∖ {0, 1, 8}` and agree for `Re w > 8`. -/
theorem ZPaircont_eq_Zfun7 {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hw8 : w ≠ 8) : ZPaircont w = Zfun7 w := by
  set S : Set ℂ := {0, 1, 8} with hS
  have hSf : S.Finite := Set.toFinite _
  have hUo : IsOpen Sᶜ := hSf.isClosed.isOpen_compl
  have hUc : IsPreconnected Sᶜ :=
    (hSf.countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)).isPreconnected
  have hf : AnalyticOnNhd ℂ ZPaircont Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 8 := by simpa [hS] using hz
    exact (ZPaircont_differentiableAt hz'.1 hz'.2.2).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ Zfun7 Sᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) hUo
    have hz' : z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 8 := by simpa [hS] using hz
    exact (Zfun7_differentiableAt hz'.2.1 hz'.2.2).differentiableWithinAt
  have h9 : (9 : ℂ) ∈ Sᶜ := by simp [hS]
  have hfreq : ∃ᶠ z in 𝓝[≠] (9 : ℂ), ZPaircont z = Zfun7 z := by
    refine Filter.Eventually.frequently ?_
    have : ∀ᶠ z in 𝓝 (9 : ℂ), 8 < z.re :=
      (continuous_re.tendsto 9).eventually (lt_mem_nhds (by norm_num : (8 : ℝ) < (9 : ℂ).re))
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds (this.mono fun z hz => ZPaircont_eq_Zfun7_of_re hz)
  have := hf.eqOn_of_preconnected_of_frequently_eq hg hUc h9 hfreq
  exact this (show w ∈ Sᶜ by simp [hS, hw0, hw1, hw8])

/-- **The `Λ_{E8⊕E8}` zero set in the strip is the zero set of `ζ(w) ζ(w − 7)`.** For `0 < Re w < 8`, `w ≠ 1`:
`Λ(w) = 0 ↔ ζ(w) = 0 ∨ ζ(w − 7) = 0`. (At `w = 1` the pole of `ζ(w)` cancels the trivial zero `ζ(−6) = 0`.) -/
theorem Λ_pair_eq_zero_iff {w : ℂ} (h0 : 0 < w.re) (h8 : w.re < 8) (h1 : w ≠ 1) :
    PairFE.Λ w = 0 ↔ riemannZeta w = 0 ∨ riemannZeta (w - 7) = 0 := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at h0
  have hw8 : w ≠ 8 := fun h => by rw [h] at h8; norm_num at h8
  have hE := ZPaircont_eq_Zfun7 hw0 h1 hw8
  have hG : Complex.Gamma w ≠ 0 := Complex.Gamma_ne_zero_of_re_pos h0
  have hp : (π : ℂ) ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h (by exact_mod_cast Real.pi_ne_zero)
  have h2 : (2 : ℂ) ^ (-w) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h; exact absurd h two_ne_zero
  unfold ZPaircont Zfun7 at hE
  constructor
  · intro h
    rw [h, mul_zero] at hE
    have : (480 : ℂ) * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 7)) = 0 := hE.symm
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' (mul_ne_zero (by norm_num) h2)
    · exact mul_eq_zero.mp h'
  · intro h
    have : (480 : ℂ) * (2 : ℂ) ^ (-w) * (riemannZeta w * riemannZeta (w - 7)) = 0 := by
      rcases h with h | h <;> simp [h]
    rw [this] at hE
    have h3 : (π : ℂ) ^ w * (Complex.Gamma w)⁻¹ ≠ 0 := mul_ne_zero hp (inv_ne_zero hG)
    exact (mul_eq_zero.mp hE).resolve_left h3

/-- **D16 absorption statement.** In the strip `0 < Re s < 16`, `s ≠ 2`, the regularised Mellin spectrum of the
`E₈ ⊕ E₈` (equivalently `D₁₆⁺`) absorption state `P₁₆(u) − u^{-16}` vanishes exactly when `ζ(s/2) = 0` or
`ζ(s/2 − 7) = 0`; with `w = s/2` these are the lines `Re w = 1/2` and `Re w = 15/2` under RH. The exclusion `s = 2`
(`w = 1`) is genuine: there the pole of `ζ(w)` cancels the trivial zero `ζ(−6) = 0`, so the Mathlib-literal
disjunction would hold while `Λ(1) ∝ ζ'(−6) ≠ 0`. -/
theorem mellin_P16reg_eq_zero_iff_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 16) (h2 : s ≠ 2) :
    mellin (fun u => ((P16reg u : ℝ) : ℂ)) s = 0 ↔
      riemannZeta (s / 2) = 0 ∨ riemannZeta (s / 2 - 7) = 0 := by
  have hM := hasMellin_periodizedReg pair_thetaData h0 h1
  have hm : mellin (fun u => ((P16reg u : ℝ) : ℂ)) s = (1 / 2 : ℂ) * PairFE.Λ (s / 2) := hM.2
  rw [hm]
  have hiff : (1 / 2 : ℂ) * PairFE.Λ (s / 2) = 0 ↔ PairFE.Λ (s / 2) = 0 := by simp
  rw [hiff]
  refine Λ_pair_eq_zero_iff (by simpa using h0) (by simp; linarith) (fun h => h2 ?_)
  linear_combination 2 * h

end PairContinuation

end D16Rung

end RH.Plans.CascadeBridge
