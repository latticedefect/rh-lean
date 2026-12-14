import Mathlib
import Vendor.Whole.Nov17.LeechLock
import Vendor.Whole.Dec13.ExchangeCoupling.ExchangeCoupling
import Vendor.Whole.Dec13.ShtukaRungs.ShtukaFamily

/-!
# The shtuka's rung at rank 24: the Niemeier genus, and the 691 pattern extended

Tom, 2026-12-14: "put it all in the tree". `RH.ShtukaFamily` is the genus of even unimodular lattices of rank `8k`,
with the photon `photonCount (8k) p` at every rung; `RH.ExchangeCoupling` is the rung `k = 2` (two classes, Siegel
mass `691/277667181515243520000`, Ramanujan's 691 in every gap). This module is the rung `k = 3`: the 24 classes of
the Niemeier genus (23 Niemeier lattices and the Leech lattice `Λ`). `τ` is Mathlib's `Δ` (`RH.LeechLock.tau`),
`r_Λ(n)` the `q`-coefficients of `Θ_Λ = E₁₂ − (65520/691)Δ` (`RH.LeechLock.ThetaLeech`), `r_BW(n)` those of
`Θ_BW = E₁₆ − (16320/3617)E₄Δ`; `[k]_x = 1 + x + ⋯ + x^{k−1}` (`bracket`).

* **Matter is the photon with `E₁₂` swapped for `Δ`** (`photonPoly_24`, `photonCount_24_prime`,
  `photonPoly_24_eq_deltaMode`, `deltaMode_eq_blocks`, `deltaMode_eq_boosts`): `N₂₄(p) = [12]_p σ₁₁(p)`; the mode
  `Δ₁₁[12]` is `τ(p)[12]_p` (`−98280` at `p = 2`), and as characters it is the rank-16 matter block
  `matterBlock τ x 0` and its two `ε⁴` boosts.
* **The Leech lattice counts the gaps of both rungs** (`gap16_leech`, `gap24_sigma`, `gap24_leech`, `gaps_two`,
  `gaps_three`, `gap24_ge_touch`): at every prime `N₁₆ − λ₁₆ = [4]_p (691/65520) r_Λ(p)`; given Hecke's relation
  `τ(p²) = τ(p)² − p¹¹` (checked at 2 and 3), `N₂₄ − λ(Sym² Δ₁₁ ⊕ [21]) = (1 + p¹¹ − τ(p))(1 + p¹¹ + τ(p)) =
  σ₁₁(p²) − τ(p²) = (691/65520) r_Λ(p²)`. At `p = 2`: `31095 = 3²·5·691` and `4197825 = 3⁵·5²·691`. Under the
  touch `|τ(p)| ≤ 2p^{11/2}` the rank-24 gap is at least `(p¹¹ − 1)²`. If `r_Λ(p)` and `τ(p)` are integers then
  `691 ∣ 1 + p¹¹ − τ(p)` (`ramanujan_of_leech_int`); the same with `BW₃₂` gives `3617 ∣ 1 + p¹⁵ − a₁₆(p)`
  (`eisenstein3617_of_bw_int`), and `BW₃₂` counts the weight-16 gap (`gap_w16_bw`).
* **Every prime of the rank-24 mass divides a gap** (`gap_dvd_of_eisenstein`, `modes_two`, `gaps_modes_two`,
  `gaps_two_factor`, `massNum_primeFactors`, `massPrimes_dvd_gaps`): the mode `Δ_{w−1}[24 − w] ⊕ [1] ⊕ [2w − 25]` has
  gap `[24 − w]_p (1 + p^{w−1} − a_w(p))` at every `p`, so an Eisenstein congruence `ℓ ∣ 1 + p^{w−1} − a_w(p)` puts
  `ℓ` in the gap. With `a_w(2)` the `q²` coefficient of the cusp form `Δ, E₄Δ, E₆Δ, E₄²Δ, E₄E₆Δ` (`f16_coeff_two`, …;
  each is the only normalised cusp form of its weight, `cuspForm_eq_of_coeff_one`) the five gaps at 2 are
  `8488935, 8301015, 8290863, 7857495, 6292323`, divisible by `691, 3617, 43867, 283·617, 131·593`: every prime of
  the mass numerator `131·283·593·617·691²·3617·43867`.
* **The mass** (`bernoulli_values`, `siegelMass_24`, `siegelMass_16_eq_rank16`): Siegel's formula
  `|B_{n/2}|/n · ∏_{j=1}^{n/2−1} |B_{2j}|/(4j)` with Mathlib's `bernoulli` gives
  `1027637932586061520960267/129477933340026851560636148613120000000` at `n = 24`, and `RH.ExchangeCoupling`'s
  `691/277667181515243520000` at `n = 16`.
* **The 24 classes** (`niemeier`, `mass_eq_sum_inv_aut`, `root_average`, `coxeter_average`): with the glue orders
  of Conway–Sloane Table 16.1, `Σ 1/|Aut L|` is the mass; the mass-weighted root count is `65520/691` and the
  Coxeter number `2730/691 = −1/B₁₂`.
* **The Leech row** (`leech_row_two`, `leech_a1_reciprocity`, `leech_row_eigen`): `r_Λ(2)/2 + r_Λ(4)/48 =
  98280 + 8292375 = N₂₄(2)`; `8292375 |Aut N(A₁²⁴)| = 4096 |Co₀|`.
* **The 240 bridge** (`e4e12_sub_e16`, `thetaBW_eq`): `E₄E₁₂ − E₁₆ = (2⁷·3⁴·5³·7²·13/(691·3617)) E₄Δ` and
  `Θ_BW = E₄ Θ_Λ − 240 E₄Δ`, from the two coefficients `q⁰`, `q¹` (`RH.LeechLock.eq_zero_of_coeff_zero_one`).

Cited, not proved: that the traces `λ` of the modes above are eigenvalues of the 2-neighbour operator on the genus
(Nebe–Venkov; the Arthur parameters are Chenevier–Lannes'); the glue orders and `|Co₀|`, `|M₂₄|`; that `Θ_Λ` and
`Θ_BW` are the theta series of the Leech and Barnes–Wall lattices, so that `r_Λ`, `r_BW` count vectors; the
2-neighbour counts of `Λ`. Hecke's relation at a general `p`, the touch, and the Eisenstein congruences of weights
18, 20, 22 at a general `p` are hypotheses where used.
-/

set_option autoImplicit false

namespace RH.Rank24Ladder

open Finset Complex UpperHalfPlane ModularForm
open scoped MatrixGroups ArithmeticFunction.sigma Real
open RH.ShtukaFamily (photonPoly photonCount matterBlock matterBlock_boost)
open RH.LeechLock (tau ThetaLeech ThetaBW f16)

noncomputable section

/-! ## 1. The photon and the matter at rank 24 -/

section Ladder

variable {R : Type*}

/-- `[k]_x = 1 + x + ⋯ + x^{k−1}`. -/
def bracket [CommSemiring R] (k : ℕ) (x : R) : R := ∑ i ∈ range k, x ^ i

theorem bracket_natCast [CommSemiring R] (k p : ℕ) : bracket k (p : R) = ((bracket k p : ℕ) : R) := by
  simp [bracket]

/-- **The rank-24 photon** is `[12]_x (1 + x¹¹)`. -/
theorem photonPoly_24 [CommSemiring R] (x : R) : photonPoly 24 x = bracket 12 x * (1 + x ^ 11) := by
  simp only [photonPoly, bracket]
  norm_num [sum_range_succ]
  ring

/-- The `Δ₁₁[12]` mode at rank 24: trace `t · [12]_x`. -/
def deltaMode [CommSemiring R] (t x : R) : R := t * bracket 12 x

/-- **`Δ₁₁[12]` is the rank-16 matter block and its two `ε⁴` boosts.** On the shtuka route: the rank-24 matter is the
rank-16 block carried up by `RH.ShtukaFamily.matterBlock_boost`. -/
theorem deltaMode_eq_blocks [CommSemiring R] (t x : R) :
    deltaMode t x = matterBlock t x 0 + matterBlock t x 4 + matterBlock t x 8 := by
  simp only [deltaMode, bracket, matterBlock, sum_range_succ, sum_range_zero]
  ring

theorem deltaMode_eq_boosts [CommSemiring R] (t x : R) :
    deltaMode t x = matterBlock t x 0 + x ^ 4 * matterBlock t x 0 + x ^ 8 * matterBlock t x 0 := by
  have h4 : x ^ 4 * matterBlock t x 0 = matterBlock t x 4 := matterBlock_boost t x 0
  have h8 : x ^ 8 * matterBlock t x 0 = matterBlock t x 8 := by
    rw [show x ^ 8 = x ^ 4 * x ^ 4 by ring, mul_assoc, h4, matterBlock_boost]
  rw [deltaMode_eq_blocks, h4, h8]

/-- **Matter is the photon with `E₁₂` swapped for `Δ`**: the photon is the `Δ₁₁[12]` shape with trace `1 + x¹¹`.
On the shtuka route: the rank-24 photon and matter are one shape, read at `E₁₂` and at `Δ`. -/
theorem photonPoly_24_eq_deltaMode [CommSemiring R] (x : R) : photonPoly 24 x = deltaMode (1 + x ^ 11) x := by
  rw [photonPoly_24, deltaMode, mul_comm]

theorem photonPoly_24_sub_deltaMode [CommRing R] (t x : R) :
    photonPoly 24 x - deltaMode t x = bracket 12 x * (1 + x ^ 11 - t) := by
  rw [photonPoly_24, deltaMode]
  ring

/-- The rank-16 matter `Δ ⊗ (ε⁰ ⊕ ⋯ ⊕ ε³) ⊕ ε⁴ ⊕ ⋯ ⊕ ε¹⁰ ⊕ ε⁷` (the shape of `RH.Rank16Holonomy.mu16`). -/
def rank16Matter [CommSemiring R] (t x : R) : R := matterBlock t x 0 + ∑ j ∈ range 7, x ^ (j + 4) + x ^ 7

theorem mu16_eq_rank16Matter (p : ℕ) :
    RH.Rank16Holonomy.mu16 p = rank16Matter (RH.Rank16Holonomy.tau p : ℚ) (p : ℚ) :=
  RH.ShtukaFamily.mu16_eq_block p

theorem photonPoly_16_sub_rank16Matter [CommRing R] (t x : R) :
    photonPoly 16 x - rank16Matter t x = bracket 4 x * (1 + x ^ 11 - t) := by
  simp only [photonPoly, rank16Matter, matterBlock, bracket]
  norm_num [sum_range_succ]
  ring

/-- The degree-one mode `Sym² Δ₁₁ ⊕ [21]` at rank 24: trace `t² − x¹¹ + x + ⋯ + x²¹`. -/
def sym2Mode [CommRing R] (t x : R) : R := t ^ 2 - x ^ 11 + ∑ i ∈ range 21, x ^ (i + 1)

theorem photonPoly_24_sub_sym2Mode [CommRing R] (t x : R) :
    photonPoly 24 x - sym2Mode t x = (1 + x ^ 11 - t) * (1 + x ^ 11 + t) := by
  simp only [photonPoly, sym2Mode]
  norm_num [sum_range_succ]
  ring

/-- The mode `Δ_{23−k}[k] ⊕ [1] ⊕ [23 − 2k]` at rank 24 (`k ≤ 11`, the cusp form of weight `w = 24 − k` with
eigenvalue `a`): trace `a [k]_x + x¹¹ + x^k + ⋯ + x^{22−k}`. -/
def ikedaMode [CommSemiring R] (k : ℕ) (a x : R) : R :=
  a * bracket k x + x ^ 11 + ∑ i ∈ range (23 - 2 * k), x ^ (k + i)

theorem sum_range_split [CommSemiring R] (k m : ℕ) (x : R) :
    ∑ i ∈ range (k + m + k), x ^ i = bracket k x + ∑ i ∈ range m, x ^ (k + i) + x ^ (k + m) * bracket k x := by
  rw [sum_range_add, sum_range_add, bracket, mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by rw [pow_add]

/-- **The gap shape**: `N₂₄ − λ = [k]_x (1 + x^{w−1} − a)`, `w = 24 − k`. -/
theorem photonPoly_24_sub_ikedaMode [CommRing R] {k : ℕ} (hk : k ≤ 11) (a x : R) :
    photonPoly 24 x - ikedaMode k a x = bracket k x * (1 + x ^ (23 - k) - a) := by
  have h23 : k + (23 - 2 * k) + k = 23 := by omega
  have he : k + (23 - 2 * k) = 23 - k := by omega
  have hP : photonPoly 24 x = ∑ i ∈ range (k + (23 - 2 * k) + k), x ^ i + x ^ 11 := by
    rw [h23]
    rfl
  rw [hP, sum_range_split, he, ikedaMode]
  ring

end Ladder

/-! ## 2. The Leech lattice counts the gaps of both rungs -/

/-- `σ_k(p) = 1 + p^k` at a prime. -/
theorem sigma_prime {k p : ℕ} (hp : p.Prime) : σ k p = 1 + p ^ k := by
  have h := ArithmeticFunction.sigma_apply_prime_pow (k := k) (i := 1) hp
  rw [pow_one] at h
  rw [h]
  simp [sum_range_succ]

/-- `σ_k(p²) = 1 + p^k + p^{2k}` at a prime. -/
theorem sigma_prime_sq {k p : ℕ} (hp : p.Prime) : σ k (p ^ 2) = 1 + p ^ k + p ^ (2 * k) := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp [sum_range_succ]

/-- At a prime the rank-24 photon count is `E₁₂`'s eigenvalue `σ₁₁(p)` on `[12]_p`. -/
theorem photonCount_24_prime {p : ℕ} (hp : p.Prime) :
    (photonCount 24 p : ℂ) = deltaMode (σ 11 p : ℂ) (p : ℂ) := by
  rw [← RH.ShtukaFamily.photonPoly_natCast, photonPoly_24_eq_deltaMode, sigma_prime hp]
  push_cast
  ring

/-- `(691/65520) r_Λ(p) = 1 + p¹¹ − τ(p)` at every prime `p`, `r_Λ` the coefficients of `Θ_Λ`. -/
theorem leech_coeff_prime {p : ℕ} (hp : p.Prime) :
    691 / 65520 * (qExpansion 1 ThetaLeech).coeff p = 1 + (p : ℂ) ^ 11 - tau p := by
  rw [RH.LeechLock.leech_coeff hp.ne_zero, sigma_prime hp]
  push_cast
  ring

/-- **Rank 16: the Leech lattice counts the gap.** At every prime,
`N₁₆(p) − λ₁₆(p) = (1 + p + p² + p³) · (691/65520) r_Λ(p)`. On the shtuka route: the rank-16 mass gap
(`RH.ShtukaFamily.gap16_ge_touch`) is a count of Leech vectors. -/
theorem gap16_leech {p : ℕ} (hp : p.Prime) :
    photonPoly 16 (p : ℂ) - rank16Matter (tau p) (p : ℂ) =
      bracket 4 (p : ℂ) * (691 / 65520 * (qExpansion 1 ThetaLeech).coeff p) := by
  rw [photonPoly_16_sub_rank16Matter, leech_coeff_prime hp]

/-- The rank-24 degree-one gap is `σ₁₁(p²) − τ(p²)`, given Hecke's relation `τ(p²) = τ(p)² − p¹¹`. -/
theorem gap24_sigma {p : ℕ} (hp : p.Prime) (hH : tau (p ^ 2) = tau p ^ 2 - (p : ℂ) ^ 11) :
    photonPoly 24 (p : ℂ) - sym2Mode (tau p) (p : ℂ) = (σ 11 (p ^ 2) : ℂ) - tau (p ^ 2) := by
  rw [photonPoly_24_sub_sym2Mode, sigma_prime_sq hp, hH]
  push_cast
  ring

/-- **Rank 24: the Leech lattice counts the gap.** Given Hecke's relation at `p`,
`N₂₄(p) − λ₂₄(p) = (1 + p¹¹ − τ(p))(1 + p¹¹ + τ(p)) = (691/65520) r_Λ(p²)`. On the shtuka route: the gap of the
rank-24 member's degree-one mode is a count of Leech vectors. -/
theorem gap24_leech {p : ℕ} (hp : p.Prime) (hH : tau (p ^ 2) = tau p ^ 2 - (p : ℂ) ^ 11) :
    photonPoly 24 (p : ℂ) - sym2Mode (tau p) (p : ℂ) = 691 / 65520 * (qExpansion 1 ThetaLeech).coeff (p ^ 2) := by
  rw [gap24_sigma hp hH, RH.LeechLock.leech_coeff (pow_ne_zero 2 hp.ne_zero)]
  ring

theorem tau_zero : tau 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

theorem tau_nine : tau 9 = -113643 := by
  rw [RH.LeechLock.tau_eq_tauc (by norm_num), RH.LeechLock.tauc_value 9 (by norm_num)]
  norm_num

/-- Hecke's relation at `p = 2`: `τ(4) = τ(2)² − 2¹¹`. -/
theorem hecke_two : tau (2 ^ 2) = tau 2 ^ 2 - ((2 : ℕ) : ℂ) ^ 11 := by
  rw [show (2 : ℕ) ^ 2 = 4 by norm_num, RH.LeechLock.tau_four, RH.LeechLock.tau_two]
  norm_num

/-- Hecke's relation at `p = 3`: `τ(9) = τ(3)² − 3¹¹`. -/
theorem hecke_three : tau (3 ^ 2) = tau 3 ^ 2 - ((3 : ℕ) : ℂ) ^ 11 := by
  rw [show (3 : ℕ) ^ 2 = 9 by norm_num, tau_nine, RH.LeechLock.tau_three]
  norm_num

theorem leech_coeff_nine : (qExpansion 1 ThetaLeech).coeff 9 = 2975551488000 := by
  have hs : σ 11 9 = 1 + 3 ^ 11 + 3 ^ 22 := by
    simpa using sigma_prime_sq (k := 11) Nat.prime_three
  rw [RH.LeechLock.leech_coeff (by norm_num), hs, tau_nine]
  push_cast
  norm_num

/-- **The gaps at `p = 2`**: rank 16 `31095 = 3²·5·691`, rank 24 `4197825 = 3⁵·5²·691`, each the Leech count
`(691/65520) r_Λ` times the rung's bracket. The rank-16 gap is `RH.ExchangeCoupling`'s exchange `18225 + 12870`. -/
theorem gaps_two :
    photonPoly 16 ((2 : ℕ) : ℂ) - rank16Matter (tau 2) ((2 : ℕ) : ℂ) = 31095 ∧
      bracket 4 ((2 : ℕ) : ℂ) * (691 / 65520 * (qExpansion 1 ThetaLeech).coeff 2) = 31095 ∧
      photonPoly 24 ((2 : ℕ) : ℂ) - sym2Mode (tau 2) ((2 : ℕ) : ℂ) = 4197825 ∧
      691 / 65520 * (qExpansion 1 ThetaLeech).coeff (2 ^ 2) = 4197825 ∧
      (31095 : ℕ) = 3 ^ 2 * 5 * 691 ∧ (4197825 : ℕ) = 3 ^ 5 * 5 ^ 2 * 691 ∧ (18225 : ℕ) + 12870 = 31095 := by
  have h16 := gap16_leech Nat.prime_two
  have h24 := gap24_leech Nat.prime_two hecke_two
  have v16 : photonPoly 16 ((2 : ℕ) : ℂ) - rank16Matter (tau 2) ((2 : ℕ) : ℂ) = 31095 := by
    rw [photonPoly_16_sub_rank16Matter, RH.LeechLock.tau_two]
    norm_num [bracket, sum_range_succ]
  have v24 : photonPoly 24 ((2 : ℕ) : ℂ) - sym2Mode (tau 2) ((2 : ℕ) : ℂ) = 4197825 := by
    rw [photonPoly_24_sub_sym2Mode, RH.LeechLock.tau_two]
    norm_num
  exact ⟨v16, h16 ▸ v16, v24, h24 ▸ v24, by norm_num, by norm_num, by norm_num⟩

/-- **The gaps at `p = 3`**: rank 16 `7075840 = 2¹¹·5·691`, rank 24 `31381350400 = 2¹¹·5²·691·887`. -/
theorem gaps_three :
    photonPoly 16 ((3 : ℕ) : ℂ) - rank16Matter (tau 3) ((3 : ℕ) : ℂ) = 7075840 ∧
      bracket 4 ((3 : ℕ) : ℂ) * (691 / 65520 * (qExpansion 1 ThetaLeech).coeff 3) = 7075840 ∧
      photonPoly 24 ((3 : ℕ) : ℂ) - sym2Mode (tau 3) ((3 : ℕ) : ℂ) = 31381350400 ∧
      691 / 65520 * (qExpansion 1 ThetaLeech).coeff (3 ^ 2) = 31381350400 ∧
      (7075840 : ℕ) = 2 ^ 11 * 5 * 691 ∧ (31381350400 : ℕ) = 2 ^ 11 * 5 ^ 2 * 691 * 887 := by
  have h16 := gap16_leech Nat.prime_three
  have h24 := gap24_leech Nat.prime_three hecke_three
  have v16 : photonPoly 16 ((3 : ℕ) : ℂ) - rank16Matter (tau 3) ((3 : ℕ) : ℂ) = 7075840 := by
    rw [photonPoly_16_sub_rank16Matter, RH.LeechLock.tau_three]
    norm_num [bracket, sum_range_succ]
  have v24 : photonPoly 24 ((3 : ℕ) : ℂ) - sym2Mode (tau 3) ((3 : ℕ) : ℂ) = 31381350400 := by
    rw [photonPoly_24_sub_sym2Mode, RH.LeechLock.tau_three]
    norm_num
  exact ⟨v16, h16 ▸ v16, v24, h24 ▸ v24, by norm_num, by norm_num⟩

/-- **The touch bounds the rank-24 gap from below**: if `|t| ≤ 2√P`, then `(1 + P − t)(1 + P + t) ≥ (P − 1)²`. -/
theorem gap_ge_of_touch {P t : ℝ} (hP : 0 ≤ P) (hD : |t| ≤ 2 * √P) : (P - 1) ^ 2 ≤ (1 + P - t) * (1 + P + t) := by
  have hs : √P ^ 2 = P := Real.sq_sqrt hP
  have h0 : 0 ≤ √P := Real.sqrt_nonneg P
  have ht : t ^ 2 ≤ 4 * P := by
    have h1 : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
    have h2 : |t| ^ 2 ≤ (2 * √P) ^ 2 := pow_le_pow_left₀ (abs_nonneg t) hD 2
    nlinarith
  nlinarith

/-- **Under the touch the rank-24 degree-one gap is at least `(p¹¹ − 1)²`**: for every `t` with `|t| ≤ 2p^{11/2}`
(Deligne's bound, for `t = τ(p)`). -/
theorem gap24_ge_touch (p : ℕ) (t : ℝ) (hD : |t| ≤ 2 * √((p : ℝ) ^ 11)) :
    ((p : ℝ) ^ 11 - 1) ^ 2 ≤ photonPoly 24 (p : ℝ) - sym2Mode t (p : ℝ) := by
  rw [photonPoly_24_sub_sym2Mode]
  exact gap_ge_of_touch (by positivity) hD

/-- **Ramanujan's congruence from the Leech lattice.** If `r_Λ(p)` and `τ(p)` are integers (for `r_Λ` that is what it
means for `Θ_Λ` to count lattice vectors), then `691 ∣ 1 + p¹¹ − τ(p)`, because `65520` is prime to `691`. -/
theorem ramanujan_of_leech_int {p : ℕ} (hp : p.Prime) {r t : ℤ}
    (hr : (qExpansion 1 ThetaLeech).coeff p = r) (ht : tau p = t) : (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - t := by
  have h := leech_coeff_prime hp
  rw [hr, ht] at h
  have hC : ((691 * r : ℤ) : ℂ) = ((65520 * (1 + (p : ℤ) ^ 11 - t) : ℤ) : ℂ) := by
    push_cast
    rw [← h]
    ring
  have hZ : (691 : ℤ) * r = 65520 * (1 + (p : ℤ) ^ 11 - t) := Int.cast_injective hC
  have hcop : IsCoprime (691 : ℤ) 65520 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact hcop.dvd_of_dvd_mul_left ⟨r, hZ.symm⟩

/-- `(3617/16320) r_BW(p) = 1 + p¹⁵ − a₁₆(p)` at every prime, `r_BW` the coefficients of `Θ_BW`. -/
theorem bw_coeff_prime {p : ℕ} (hp : p.Prime) :
    3617 / 16320 * (qExpansion 1 ThetaBW).coeff p = 1 + (p : ℂ) ^ 15 - (qExpansion 1 f16).coeff p := by
  rw [RH.LeechLock.bw_coeff hp.ne_zero, sigma_prime hp]
  push_cast
  ring

/-- **The 3617 congruence from `BW₃₂`**: if `r_BW(p)` and `a₁₆(p)` are integers, `3617 ∣ 1 + p¹⁵ − a₁₆(p)`. -/
theorem eisenstein3617_of_bw_int {p : ℕ} (hp : p.Prime) {r a : ℤ}
    (hr : (qExpansion 1 ThetaBW).coeff p = r) (ha : (qExpansion 1 f16).coeff p = a) :
    (3617 : ℤ) ∣ 1 + (p : ℤ) ^ 15 - a := by
  have h := bw_coeff_prime hp
  rw [hr, ha] at h
  have hC : ((3617 * r : ℤ) : ℂ) = ((16320 * (1 + (p : ℤ) ^ 15 - a) : ℤ) : ℂ) := by
    push_cast
    rw [← h]
    ring
  have hZ : (3617 : ℤ) * r = 16320 * (1 + (p : ℤ) ^ 15 - a) := Int.cast_injective hC
  have hcop : IsCoprime (3617 : ℤ) 16320 := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    norm_num
  exact hcop.dvd_of_dvd_mul_left ⟨r, hZ.symm⟩

/-- **`BW₃₂` counts the weight-16 gap at rank 24**: `N₂₄(p) − λ(Δ₁₅[8] ⊕ [1] ⊕ [7]) = [8]_p (3617/16320) r_BW(p)`. -/
theorem gap_w16_bw {p : ℕ} (hp : p.Prime) :
    photonPoly 24 (p : ℂ) - ikedaMode 8 ((qExpansion 1 f16).coeff p) (p : ℂ) =
      bracket 8 (p : ℂ) * (3617 / 16320 * (qExpansion 1 ThetaBW).coeff p) := by
  rw [photonPoly_24_sub_ikedaMode (by norm_num), bw_coeff_prime hp]

/-- **The Leech lattice counts the `Δ₁₁[12]` gap**: `N₂₄(p) − τ(p)[12]_p = [12]_p (691/65520) r_Λ(p)`. -/
theorem gap_w12_leech {p : ℕ} (hp : p.Prime) :
    photonPoly 24 (p : ℂ) - deltaMode (tau p) (p : ℂ) =
      bracket 12 (p : ℂ) * (691 / 65520 * (qExpansion 1 ThetaLeech).coeff p) := by
  rw [photonPoly_24_sub_deltaMode, leech_coeff_prime hp]

/-! ## 3. Mathlib's Bernoulli numbers `B₂, …, B₂₂`, from the recursion -/

theorem bernoulli'_five : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by norm_num)
theorem bernoulli'_seven : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd ⟨3, rfl⟩ (by norm_num)
theorem bernoulli'_nine : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd ⟨4, rfl⟩ (by norm_num)
theorem bernoulli'_eleven : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd ⟨5, rfl⟩ (by norm_num)
theorem bernoulli'_thirteen : bernoulli' 13 = 0 := bernoulli'_eq_zero_of_odd ⟨6, rfl⟩ (by norm_num)
theorem bernoulli'_fifteen : bernoulli' 15 = 0 := bernoulli'_eq_zero_of_odd ⟨7, rfl⟩ (by norm_num)
theorem bernoulli'_seventeen : bernoulli' 17 = 0 := bernoulli'_eq_zero_of_odd ⟨8, rfl⟩ (by norm_num)
theorem bernoulli'_nineteen : bernoulli' 19 = 0 := bernoulli'_eq_zero_of_odd ⟨9, rfl⟩ (by norm_num)
theorem bernoulli'_twentyone : bernoulli' 21 = 0 := bernoulli'_eq_zero_of_odd ⟨10, rfl⟩ (by norm_num)

theorem bernoulli'_six : bernoulli' 6 = 1 / 42 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_eight : bernoulli' 8 = -1 / 30 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_ten : bernoulli' 10 = 5 / 66 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven, bernoulli'_eight, bernoulli'_nine]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_twelve : bernoulli' 12 = -691 / 2730 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven, bernoulli'_eight, bernoulli'_nine,
    bernoulli'_ten, bernoulli'_eleven]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_fourteen : bernoulli' 14 = 7 / 6 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven, bernoulli'_eight, bernoulli'_nine,
    bernoulli'_ten, bernoulli'_eleven, bernoulli'_twelve, bernoulli'_thirteen]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_sixteen : bernoulli' 16 = -3617 / 510 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven, bernoulli'_eight, bernoulli'_nine,
    bernoulli'_ten, bernoulli'_eleven, bernoulli'_twelve, bernoulli'_thirteen, bernoulli'_fourteen,
    bernoulli'_fifteen]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_eighteen : bernoulli' 18 = 43867 / 798 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven, bernoulli'_eight, bernoulli'_nine,
    bernoulli'_ten, bernoulli'_eleven, bernoulli'_twelve, bernoulli'_thirteen, bernoulli'_fourteen,
    bernoulli'_fifteen, bernoulli'_sixteen, bernoulli'_seventeen]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_twenty : bernoulli' 20 = -174611 / 330 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven, bernoulli'_eight, bernoulli'_nine,
    bernoulli'_ten, bernoulli'_eleven, bernoulli'_twelve, bernoulli'_thirteen, bernoulli'_fourteen,
    bernoulli'_fifteen, bernoulli'_sixteen, bernoulli'_seventeen, bernoulli'_eighteen, bernoulli'_nineteen]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

theorem bernoulli'_twentytwo : bernoulli' 22 = 854513 / 138 := by
  rw [bernoulli'_def]
  simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two, bernoulli'_three,
    bernoulli'_four, bernoulli'_five, bernoulli'_six, bernoulli'_seven, bernoulli'_eight, bernoulli'_nine,
    bernoulli'_ten, bernoulli'_eleven, bernoulli'_twelve, bernoulli'_thirteen, bernoulli'_fourteen,
    bernoulli'_fifteen, bernoulli'_sixteen, bernoulli'_seventeen, bernoulli'_eighteen, bernoulli'_nineteen,
    bernoulli'_twenty, bernoulli'_twentyone]
  norm_num [Nat.choose_eq_factorial_div_factorial, Nat.factorial]

/-- `B₂, B₄, …, B₂₂` (Mathlib's `bernoulli`), from the recursion. -/
theorem bernoulli_values :
    bernoulli 2 = 1 / 6 ∧ bernoulli 4 = -1 / 30 ∧ bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 ∧
      bernoulli 10 = 5 / 66 ∧ bernoulli 12 = -691 / 2730 ∧ bernoulli 14 = 7 / 6 ∧ bernoulli 16 = -3617 / 510 ∧
      bernoulli 18 = 43867 / 798 ∧ bernoulli 20 = -174611 / 330 ∧ bernoulli 22 = 854513 / 138 := by
  simp only [bernoulli_eq_bernoulli'_of_ne_one (show (2 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (4 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (6 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (8 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (10 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (12 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (14 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (16 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (18 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (20 : ℕ) ≠ 1 by norm_num),
    bernoulli_eq_bernoulli'_of_ne_one (show (22 : ℕ) ≠ 1 by norm_num), bernoulli'_two, bernoulli'_four,
    bernoulli'_six, bernoulli'_eight, bernoulli'_ten, bernoulli'_twelve, bernoulli'_fourteen, bernoulli'_sixteen,
    bernoulli'_eighteen, bernoulli'_twenty, bernoulli'_twentytwo]
  norm_num

/-! ## 4. The cusp forms of weight 16, 18, 20, 22 and their eigenvalues at 2 -/

/-- `E₆ Δ`, the cusp form of weight 18. -/
abbrev f18 : CuspForm 𝒮ℒ 18 := CuspForm.ofMulDiscriminant (k := 18) E₆
/-- `E₄² Δ`, the cusp form of weight 20. -/
abbrev f20 : CuspForm 𝒮ℒ 20 := CuspForm.ofMulDiscriminant (k := 20) (E₄.mul E₄)
/-- `E₄ E₆ Δ`, the cusp form of weight 22. -/
abbrev f22 : CuspForm 𝒮ℒ 22 := CuspForm.ofMulDiscriminant (k := 22) (E₄.mul E₆)

/-- The `q`-coefficients of `Δ g` are the convolution of `τ` with those of `g`. -/
theorem ofMulDiscriminant_coeff {k : ℤ} (g : ModularForm 𝒮ℒ (k - 12)) (n : ℕ) :
    (qExpansion 1 (CuspForm.ofMulDiscriminant g)).coeff n =
      ∑ x ∈ antidiagonal n, tau x.1 * (qExpansion 1 g).coeff x.2 := by
  have hfun : (⇑(CuspForm.ofMulDiscriminant g) : ℍ → ℂ) = ⇑CuspForm.discriminant * ⇑g := by
    funext z
    rfl
  rw [hfun, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL, PowerSeries.coeff_mul]
  rfl

theorem ofMulDiscriminant_coeff_one {k : ℤ} (g : ModularForm 𝒮ℒ (k - 12)) :
    (qExpansion 1 (CuspForm.ofMulDiscriminant g)).coeff 1 = (qExpansion 1 g).coeff 0 := by
  rw [ofMulDiscriminant_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, tau_zero, RH.LeechLock.tau_one]

theorem ofMulDiscriminant_coeff_two {k : ℤ} (g : ModularForm 𝒮ℒ (k - 12)) :
    (qExpansion 1 (CuspForm.ofMulDiscriminant g)).coeff 2 =
      (qExpansion 1 g).coeff 1 - 24 * (qExpansion 1 g).coeff 0 := by
  rw [ofMulDiscriminant_coeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [sum_range_succ, tau_zero, RH.LeechLock.tau_one, RH.LeechLock.tau_two]
  ring

theorem E_coeff_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) : (qExpansion 1 (ModularForm.E hk)).coeff 0 = 1 :=
  EisensteinSeries.E_qExpansion_coeff_zero hk hk2

theorem E_coeff_one {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    (qExpansion 1 (ModularForm.E hk)).coeff 1 = -(2 * k / bernoulli k : ℂ) := by
  rw [EisensteinSeries.E_qExpansion_coeff hk hk2, if_neg one_ne_zero]
  simp [ArithmeticFunction.sigma_apply]

theorem E4_coeff_zero : (qExpansion 1 E₄).coeff 0 = 1 := E_coeff_zero _ ⟨2, rfl⟩

theorem E6_coeff_zero : (qExpansion 1 E₆).coeff 0 = 1 := E_coeff_zero _ ⟨3, rfl⟩

theorem E4_coeff_one : (qExpansion 1 E₄).coeff 1 = 240 := by
  rw [E_coeff_one _ ⟨2, rfl⟩, bernoulli_values.2.1]
  push_cast
  norm_num

theorem E6_coeff_one : (qExpansion 1 E₆).coeff 1 = -504 := by
  rw [E_coeff_one _ ⟨3, rfl⟩, bernoulli_values.2.2.1]
  push_cast
  norm_num

theorem mul_coeff_zero_one {a b : ℤ} (F : ModularForm 𝒮ℒ a) (G : ModularForm 𝒮ℒ b) :
    (qExpansion 1 (F.mul G)).coeff 0 = (qExpansion 1 F).coeff 0 * (qExpansion 1 G).coeff 0 ∧
      (qExpansion 1 (F.mul G)).coeff 1 =
        (qExpansion 1 F).coeff 0 * (qExpansion 1 G).coeff 1 + (qExpansion 1 F).coeff 1 * (qExpansion 1 G).coeff 0 := by
  rw [ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL]
  constructor
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp
  · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [sum_range_succ]

theorem f16_coeff_two : (qExpansion 1 f16).coeff 2 = 216 := by
  rw [ofMulDiscriminant_coeff_two, E4_coeff_one, E4_coeff_zero]
  norm_num

theorem f18_coeff_one : (qExpansion 1 f18).coeff 1 = 1 := by
  rw [ofMulDiscriminant_coeff_one, E6_coeff_zero]

theorem f18_coeff_two : (qExpansion 1 f18).coeff 2 = -528 := by
  rw [ofMulDiscriminant_coeff_two, E6_coeff_one, E6_coeff_zero]
  norm_num

theorem f20_coeff_one : (qExpansion 1 f20).coeff 1 = 1 := by
  rw [ofMulDiscriminant_coeff_one, (mul_coeff_zero_one E₄ E₄).1, E4_coeff_zero]
  norm_num

theorem f20_coeff_two : (qExpansion 1 f20).coeff 2 = 456 := by
  rw [ofMulDiscriminant_coeff_two, (mul_coeff_zero_one E₄ E₄).1, (mul_coeff_zero_one E₄ E₄).2, E4_coeff_one,
    E4_coeff_zero]
  norm_num

theorem f22_coeff_one : (qExpansion 1 f22).coeff 1 = 1 := by
  rw [ofMulDiscriminant_coeff_one, (mul_coeff_zero_one E₄ E₆).1, E4_coeff_zero, E6_coeff_zero]
  norm_num

theorem f22_coeff_two : (qExpansion 1 f22).coeff 2 = -288 := by
  rw [ofMulDiscriminant_coeff_two, (mul_coeff_zero_one E₄ E₆).1, (mul_coeff_zero_one E₄ E₆).2, E4_coeff_one,
    E6_coeff_one, E4_coeff_zero, E6_coeff_zero]
  norm_num

/-- **A cusp form of weight below 24 is fixed by its `q¹` coefficient** (`dim S_k ≤ 1`). So `Δ`, `E₄Δ`, `E₆Δ`,
`E₄²Δ`, `E₄E₆Δ` are the normalised cusp forms of weights 12, 16, 18, 20, 22. -/
theorem cuspForm_eq_of_coeff_one {k : ℤ} (hk : k < 24) (f g : CuspForm 𝒮ℒ k)
    (h : (qExpansion 1 f).coeff 1 = (qExpansion 1 g).coeff 1) : f = g := by
  have hq : qExpansion 1 ⇑(ModularFormClass.modularForm (f - g)) = qExpansion 1 f - qExpansion 1 g := by
    rw [show (⇑(ModularFormClass.modularForm (f - g)) : ℍ → ℂ) = ⇑f - ⇑g from rfl]
    exact ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g
  have hz := RH.LeechLock.eq_zero_of_coeff_zero_one hk (ModularFormClass.modularForm (f - g))
    (by
      rw [hq, map_sub, CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL,
        CuspFormClass.qExpansion_coeff_zero g one_pos one_mem_strictPeriods_SL, sub_self])
    (by rw [hq, map_sub, h, sub_self])
  ext z
  have := congrArg (fun F : ModularForm 𝒮ℒ k => F z) hz
  simpa [sub_eq_zero] using this

/-! ## 5. Every prime of the rank-24 mass divides a gap at `p = 2` -/

/-- **The Eisenstein congruence divides the gap**, at every `p`: if `ℓ ∣ 1 + p^{w−1} − a`, then `ℓ` divides the
gap `N₂₄(p) − λ` of the mode `Δ_{w−1}[24 − w] ⊕ [1] ⊕ [2w − 25]`, `w = 24 − k`. On the shtuka route: the rank-24
form of `RH.ExchangeCoupling.gap_dvd_691`. -/
theorem gap_dvd_of_eisenstein {ℓ p a : ℤ} {k : ℕ} (hk : k ≤ 11) (h : ℓ ∣ 1 + p ^ (23 - k) - a) :
    ℓ ∣ photonPoly 24 p - ikedaMode k a p := by
  rw [photonPoly_24_sub_ikedaMode hk]
  exact Dvd.dvd.mul_left h _

/-- The same for `Δ₁₁[12]`: Ramanujan's `ℓ ∣ 1 + p¹¹ − τ(p)` divides `N₂₄(p) − τ(p)[12]_p`. -/
theorem gap_dvd_of_ramanujan {ℓ p t : ℤ} (h : ℓ ∣ 1 + p ^ 11 - t) : ℓ ∣ photonPoly 24 p - deltaMode t p := by
  rw [photonPoly_24_sub_deltaMode]
  exact Dvd.dvd.mul_left h _

/-- The traces at `p = 2` of the five modes, from the cusp forms' `a_w(2)`: `Δ₁₁[12]`: `−98280`;
`Δ₁₅[8] ⊕ [1] ⊕ [7]`: `89640`; `Δ₁₇[6] ⊕ [1] ⊕ [11]`: `99792`; `Δ₁₉[4] ⊕ [1] ⊕ [15]`: `533160`;
`Δ₂₁[2] ⊕ [1] ⊕ [19]`: `2098332`; and the photon `N₂₄(2) = 8390655`. -/
theorem modes_two :
    photonPoly 24 (2 : ℂ) = 8390655 ∧ deltaMode (tau 2) (2 : ℂ) = -98280 ∧
      ikedaMode 8 ((qExpansion 1 f16).coeff 2) (2 : ℂ) = 89640 ∧
      ikedaMode 6 ((qExpansion 1 f18).coeff 2) (2 : ℂ) = 99792 ∧
      ikedaMode 4 ((qExpansion 1 f20).coeff 2) (2 : ℂ) = 533160 ∧
      ikedaMode 2 ((qExpansion 1 f22).coeff 2) (2 : ℂ) = 2098332 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [photonPoly_24]
    norm_num [bracket, sum_range_succ]
  · rw [deltaMode, RH.LeechLock.tau_two]
    norm_num [bracket, sum_range_succ]
  · rw [f16_coeff_two]
    norm_num [ikedaMode, bracket, sum_range_succ]
  · rw [f18_coeff_two]
    norm_num [ikedaMode, bracket, sum_range_succ]
  · rw [f20_coeff_two]
    norm_num [ikedaMode, bracket, sum_range_succ]
  · rw [f22_coeff_two]
    norm_num [ikedaMode, bracket, sum_range_succ]

/-- **The five gaps at `p = 2`**, `N₂₄(2) − λ`: `8488935`, `8301015`, `8290863`, `7857495`, `6292323`. -/
theorem gaps_modes_two :
    photonPoly 24 (2 : ℂ) - deltaMode (tau 2) 2 = (8488935 : ℕ) ∧
      photonPoly 24 (2 : ℂ) - ikedaMode 8 ((qExpansion 1 f16).coeff 2) 2 = (8301015 : ℕ) ∧
      photonPoly 24 (2 : ℂ) - ikedaMode 6 ((qExpansion 1 f18).coeff 2) 2 = (8290863 : ℕ) ∧
      photonPoly 24 (2 : ℂ) - ikedaMode 4 ((qExpansion 1 f20).coeff 2) 2 = (7857495 : ℕ) ∧
      photonPoly 24 (2 : ℂ) - ikedaMode 2 ((qExpansion 1 f22).coeff 2) 2 = (6292323 : ℕ) := by
  obtain ⟨h0, h12, h16, h18, h20, h22⟩ := modes_two
  rw [h0, h12, h16, h18, h20, h22]
  norm_num

/-- The factorisations: `8488935 = 3³·5·7·13·691`, `8301015 = 3³·5·17·3617`, `8290863 = 3³·7·43867`,
`7857495 = 3²·5·283·617`, `6292323 = 3⁴·131·593`; and the Eisenstein factors `1 + 2^{w−1} − a_w(2)`:
`2073 = 3·691`, `32553 = 3²·3617`, `131601 = 3·43867`, `523833 = 3·283·617`, `2097441 = 3³·131·593`. -/
theorem gaps_two_factor :
    (8488935 : ℕ) = 3 ^ 3 * 5 * 7 * 13 * 691 ∧ (8301015 : ℕ) = 3 ^ 3 * 5 * 17 * 3617 ∧
      (8290863 : ℕ) = 3 ^ 3 * 7 * 43867 ∧ (7857495 : ℕ) = 3 ^ 2 * 5 * 283 * 617 ∧
      (6292323 : ℕ) = 3 ^ 4 * 131 * 593 ∧
      1 + (2 : ℂ) ^ 11 - tau 2 = (3 * 691 : ℕ) ∧
      1 + (2 : ℂ) ^ 15 - (qExpansion 1 f16).coeff 2 = (3 ^ 2 * 3617 : ℕ) ∧
      1 + (2 : ℂ) ^ 17 - (qExpansion 1 f18).coeff 2 = (3 * 43867 : ℕ) ∧
      1 + (2 : ℂ) ^ 19 - (qExpansion 1 f20).coeff 2 = (3 * 283 * 617 : ℕ) ∧
      1 + (2 : ℂ) ^ 21 - (qExpansion 1 f22).coeff 2 = (3 ^ 3 * 131 * 593 : ℕ) := by
  rw [RH.LeechLock.tau_two, f16_coeff_two, f18_coeff_two, f20_coeff_two, f22_coeff_two]
  norm_num

/-- The numerator of the rank-24 Siegel mass: `131·283·593·617·691²·3617·43867`. -/
theorem massNum_eq : (1027637932586061520960267 : ℕ) = 131 * 283 * 593 * 617 * 691 ^ 2 * 3617 * 43867 := by
  norm_num

/-- Its prime factors are exactly `131, 283, 593, 617, 691, 3617, 43867`. -/
theorem massNum_primeFactors :
    Nat.primeFactors 1027637932586061520960267 = {131, 283, 593, 617, 691, 3617, 43867} := by
  rw [massNum_eq]
  have p1 : Nat.Prime 131 := by norm_num
  have p2 : Nat.Prime 283 := by norm_num
  have p3 : Nat.Prime 593 := by norm_num
  have p4 : Nat.Prime 617 := by norm_num
  have p5 : Nat.Prime 691 := by norm_num
  have p6 : Nat.Prime 3617 := by norm_num
  have p7 : Nat.Prime 43867 := by norm_num
  rw [Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_mul (by norm_num) (by norm_num), Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow _ (by norm_num), p1.primeFactors, p2.primeFactors, p3.primeFactors, p4.primeFactors,
    p5.primeFactors, p6.primeFactors, p7.primeFactors]
  decide

/-- **Every prime of the rank-24 mass numerator divides one of the five gaps at `p = 2`.** On the shtuka route: the
691 of rank 16 (`RH.ExchangeCoupling.exchange_two_691`) for every prime of the rank-24 mass. -/
theorem massPrimes_dvd_gaps :
    ∀ q ∈ Nat.primeFactors 1027637932586061520960267,
      ∃ g ∈ ({8488935, 8301015, 8290863, 7857495, 6292323} : Finset ℕ), q ∣ g := by
  rw [massNum_primeFactors]
  decide

/-- **And mode by mode**: `691 ∣ 8488935` (weight 12), `3617 ∣ 8301015` (16), `43867 ∣ 8290863` (18),
`283·617 ∣ 7857495` (20), `131·593 ∣ 6292323` (22). -/
theorem massPrimes_by_weight :
    691 ∣ 8488935 ∧ 3617 ∣ 8301015 ∧ 43867 ∣ 8290863 ∧ 283 * 617 ∣ 7857495 ∧ 131 * 593 ∣ 6292323 := by
  decide

/-! ## 6. The Siegel mass of the even unimodular lattices of rank `n` -/

/-- Siegel's mass of the genus of even unimodular lattices of rank `n ≡ 0 (mod 8)`:
`|B_{n/2}|/n · ∏_{j=1}^{n/2−1} |B_{2j}|/(4j)`. -/
def siegelMass (n : ℕ) : ℚ :=
  |bernoulli (n / 2)| / n * ∏ j ∈ range (n / 2 - 1), |bernoulli (2 * (j + 1))| / (4 * (j + 1))

/-- **The rank-24 Siegel mass**: `1027637932586061520960267 / 129477933340026851560636148613120000000`. On the
shtuka route: the total weight of the rank-24 member's classes. -/
theorem siegelMass_24 :
    siegelMass 24 = 1027637932586061520960267 / 129477933340026851560636148613120000000 := by
  obtain ⟨b2, b4, b6, b8, b10, b12, b14, b16, b18, b20, b22⟩ := bernoulli_values
  simp only [siegelMass]
  norm_num [prod_range_succ, b2, b4, b6, b8, b10, b12, b14, b16, b18, b20, b22]

/-- The rank-16 mass, `691/277667181515243520000`. -/
theorem siegelMass_16 : siegelMass 16 = 691 / 277667181515243520000 := by
  obtain ⟨b2, b4, b6, b8, b10, b12, b14, -⟩ := bernoulli_values
  simp only [siegelMass]
  norm_num [prod_range_succ, b2, b4, b6, b8, b10, b12, b14]

/-- The rank-8 mass, `1/|W(E₈)| = 1/696729600`. -/
theorem siegelMass_8 : siegelMass 8 = 1 / 696729600 := by
  obtain ⟨b2, b4, b6, b8, -⟩ := bernoulli_values
  simp only [siegelMass]
  norm_num [prod_range_succ, b2, b4, b6, b8]

/-- The rank-16 formula is `RH.ExchangeCoupling`'s two masses: `1/|Aut(E₈ ⊕ E₈)| + 1/|Aut D₁₆⁺|`. -/
theorem siegelMass_16_eq_rank16 :
    ((siegelMass 16 : ℚ) : ℝ) = 1 / RH.ExchangeCoupling.autE + 1 / RH.ExchangeCoupling.autD := by
  rw [siegelMass_16, RH.ExchangeCoupling.mass_rank16]
  push_cast
  ring

/-- The numerator and denominator of the rank-24 mass. -/
theorem siegelMass_24_num_den :
    (siegelMass 24).num = 1027637932586061520960267 ∧
      (siegelMass 24).den = 129477933340026851560636148613120000000 := by
  have hc : Nat.Coprime (1027637932586061520960267 : ℤ).natAbs
      (129477933340026851560636148613120000000 : ℤ).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]
    norm_num
  have hq : (1027637932586061520960267 / 129477933340026851560636148613120000000 : ℚ) =
      ((1027637932586061520960267 : ℤ) : ℚ) / ((129477933340026851560636148613120000000 : ℤ) : ℚ) := by
    push_cast
    rfl
  rw [siegelMass_24, hq]
  refine ⟨Rat.num_div_eq_of_coprime (by norm_num) hc, ?_⟩
  exact_mod_cast Rat.den_div_eq_of_coprime (by norm_num) hc

/-- **Every prime factor of the numerator of `siegelMass 24` divides one of the five gaps at `p = 2`**
(`massPrimes_dvd_gaps`, with the numerator read off Siegel's formula). -/
theorem siegelMass_24_primes_dvd_gaps :
    ∀ q ∈ Nat.primeFactors (siegelMass 24).num.natAbs,
      ∃ g ∈ ({8488935, 8301015, 8290863, 7857495, 6292323} : Finset ℕ), q ∣ g := by
  rw [siegelMass_24_num_den.1]
  exact massPrimes_dvd_gaps

/-! ## 7. The 24 classes of the genus: the cited automorphism orders and the mass-weighted averages -/

/-- An irreducible root system of type `A`, `D` or `E`. -/
inductive RootComp
  | A (n : ℕ)
  | D (n : ℕ)
  | E6
  | E7
  | E8
deriving DecidableEq

namespace RootComp

/-- The rank. -/
def rank : RootComp → ℕ
  | A n => n
  | D n => n
  | E6 => 6
  | E7 => 7
  | E8 => 8

/-- The order of the Weyl group: `(n + 1)!`, `2^{n−1} n!`, `51840`, `2903040`, `696729600`. -/
def weyl : RootComp → ℕ
  | A n => (n + 1).factorial
  | D n => 2 ^ (n - 1) * n.factorial
  | E6 => 51840
  | E7 => 2903040
  | E8 => 696729600

/-- The Coxeter number: `n + 1`, `2n − 2`, `12`, `18`, `30`. -/
def coxeter : RootComp → ℕ
  | A n => n + 1
  | D n => 2 * n - 2
  | E6 => 12
  | E7 => 18
  | E8 => 30

/-- The number of roots: `n(n + 1)`, `2n(n − 1)`, `72`, `126`, `240`. -/
def roots : RootComp → ℕ
  | A n => n * (n + 1)
  | D n => 2 * n * (n - 1)
  | E6 => 72
  | E7 => 126
  | E8 => 240

end RootComp

/-- A class of the genus of even unimodular lattices of rank 24: its root system and the order `|G| = |G₁||G₂|` of the
automorphisms of the glue (Conway–Sloane, Table 16.1); for the Leech lattice (no roots) `|G| = |Co₀|`. -/
structure NiemeierClass where
  comps : List RootComp
  glue : ℕ

namespace NiemeierClass

/-- `|Aut L| = |W(R)| · |G|`. -/
def aut (L : NiemeierClass) : ℕ := (L.comps.map RootComp.weyl).prod * L.glue

/-- The number of roots. -/
def rootCount (L : NiemeierClass) : ℕ := (L.comps.map RootComp.roots).sum

/-- The Coxeter number of the first component (`0` for the Leech lattice). -/
def coxeter (L : NiemeierClass) : ℕ :=
  match L.comps with
  | [] => 0
  | c :: _ => c.coxeter

end NiemeierClass

/-- `|Co₀| = 2²²·3⁹·5⁴·7²·11·13·23`. -/
def coZero : ℕ := 8315553613086720000

theorem coZero_eq : coZero = 2 ^ 22 * 3 ^ 9 * 5 ^ 4 * 7 ^ 2 * 11 * 13 * 23 := by
  norm_num [coZero]

/-- The Leech lattice: no roots, `Aut = Co₀`. -/
def leechClass : NiemeierClass := ⟨[], coZero⟩

/-- `N(A₁²⁴)`: glue `M₂₄`, `|M₂₄| = 244823040`. -/
def a1Class : NiemeierClass := ⟨List.replicate 24 (.A 1), 244823040⟩

open RootComp in
/-- The 24 classes (23 Niemeier lattices and the Leech lattice) with the glue orders of Conway–Sloane Table 16.1. -/
def niemeier : List NiemeierClass :=
  [⟨[D 24], 1⟩, ⟨[D 16, E8], 1⟩, ⟨[E8, E8, E8], 6⟩, ⟨[A 24], 2⟩, ⟨[D 12, D 12], 2⟩, ⟨[A 17, E7], 2⟩,
    ⟨[D 10, E7, E7], 2⟩, ⟨[A 15, D 9], 2⟩, ⟨[D 8, D 8, D 8], 6⟩, ⟨[A 12, A 12], 4⟩, ⟨[A 11, D 7, E6], 2⟩,
    ⟨[E6, E6, E6, E6], 48⟩, ⟨[A 9, A 9, D 6], 4⟩, ⟨[D 6, D 6, D 6, D 6], 24⟩, ⟨[A 8, A 8, A 8], 12⟩,
    ⟨[A 7, A 7, D 5, D 5], 8⟩, ⟨[A 6, A 6, A 6, A 6], 24⟩, ⟨[A 5, A 5, A 5, A 5, D 4], 48⟩,
    ⟨List.replicate 6 (D 4), 2160⟩, ⟨List.replicate 6 (A 4), 240⟩, ⟨List.replicate 8 (A 3), 2688⟩,
    ⟨List.replicate 12 (A 2), 190080⟩, a1Class, leechClass]

theorem niemeier_length : niemeier.length = 24 := by decide

/-- Every root system in the table has rank 24 (or is empty). -/
theorem niemeier_rank : ∀ L ∈ niemeier, L.comps ≠ [] → (L.comps.map RootComp.rank).sum = 24 := by decide

/-- In every class all components have the same Coxeter number `h`. -/
theorem niemeier_coxeter : ∀ L ∈ niemeier, ∀ c ∈ L.comps, c.coxeter = L.coxeter := by decide

/-- In every class the number of roots is `24 h`. -/
theorem niemeier_roots : ∀ L ∈ niemeier, L.rootCount = 24 * L.coxeter := by decide

/-- `Σ_L 1/|Aut L|` over the table. -/
theorem sum_inv_aut : (niemeier.map fun L => (1 : ℚ) / L.aut).sum =
    1027637932586061520960267 / 129477933340026851560636148613120000000 := by
  decide +kernel

/-- **The cited automorphism orders add up to Siegel's mass**: `Σ_L 1/|Aut L| = siegelMass 24`. On the shtuka route:
the mass weights `π_L = (1/|Aut L|)/mass` of the rank-24 classes add up to 1. -/
theorem mass_eq_sum_inv_aut : (niemeier.map fun L => (1 : ℚ) / L.aut).sum = siegelMass 24 := by
  rw [sum_inv_aut, siegelMass_24]

theorem sum_roots_aut : (niemeier.map fun L => (L.rootCount : ℚ) / L.aut).sum =
    65520 / 691 * (1027637932586061520960267 / 129477933340026851560636148613120000000) := by
  decide +kernel

theorem sum_coxeter_aut : (niemeier.map fun L => (L.coxeter : ℚ) / L.aut).sum =
    2730 / 691 * (1027637932586061520960267 / 129477933340026851560636148613120000000) := by
  decide +kernel

/-- **The mass-weighted root count is `65520/691`** (Siegel–Weil at `q¹`: the weighted average of the theta series is
`E₁₂`, whose `q¹` coefficient is `−24/B₁₂`). -/
theorem root_average :
    (niemeier.map fun L => (L.rootCount : ℚ) / L.aut).sum / (niemeier.map fun L => (1 : ℚ) / L.aut).sum =
      65520 / 691 := by
  rw [sum_roots_aut, sum_inv_aut]
  norm_num

/-- **The mass-weighted Coxeter number is `2730/691 = −1/B₁₂`.** -/
theorem coxeter_average :
    (niemeier.map fun L => (L.coxeter : ℚ) / L.aut).sum / (niemeier.map fun L => (1 : ℚ) / L.aut).sum =
      2730 / 691 ∧ (2730 / 691 : ℚ) = -1 / bernoulli 12 := by
  rw [sum_coxeter_aut, sum_inv_aut, bernoulli_values.2.2.2.2.2.1]
  norm_num

/-! ## 8. The Leech row at `p = 2` -/

/-- **The Leech lattice's 2-neighbours are counted by its shells**: `r_Λ(2)/2 + r_Λ(4)/48 = 98280 + 8292375 = N₂₄(2)`,
and the classes of `Λ/2Λ` are `1 + r_Λ(2)/2 + r_Λ(3)/2 + r_Λ(4)/48 = 2²⁴`. -/
theorem leech_row_two :
    (qExpansion 1 ThetaLeech).coeff 2 / 2 = 98280 ∧ (qExpansion 1 ThetaLeech).coeff 4 / 48 = 8292375 ∧
      (98280 + 8292375 : ℕ) = photonCount 24 2 ∧
      1 + (qExpansion 1 ThetaLeech).coeff 2 / 2 + (qExpansion 1 ThetaLeech).coeff 3 / 2 +
        (qExpansion 1 ThetaLeech).coeff 4 / 48 = 2 ^ 24 := by
  obtain ⟨_, h2, h3, h4⟩ := RH.LeechLock.leech_coeff_thermo47
  refine ⟨by rw [h2]; norm_num, by rw [h4]; norm_num, by norm_num [photonCount, sum_range_succ], ?_⟩
  rw [h2, h3, h4]
  norm_num

/-- **The Leech–`A₁²⁴` reciprocity**: `8292375 · |Aut N(A₁²⁴)| = 4096 · |Co₀|`, so the reverse count is
`b(A₁²⁴ → Λ) = 4096`. -/
theorem leech_a1_reciprocity : 8292375 * a1Class.aut = 4096 * leechClass.aut := by
  decide +kernel

/-- **The Leech row is the degree-one eigenvector**: with `v_L = |R(L)| − 65520/691`,
`98280 v_Λ + 8292375 v_{A₁²⁴} = λ₂₄(2) v_Λ`, `λ₂₄(2) = τ(2)² − 2¹¹ + 2 + ⋯ + 2²¹ = 4192830`. -/
theorem leech_row_eigen :
    (98280 : ℚ) * (leechClass.rootCount - 65520 / 691) + 8292375 * (a1Class.rootCount - 65520 / 691) =
        4192830 * (leechClass.rootCount - 65520 / 691) ∧
      sym2Mode (tau 2) (2 : ℂ) = 4192830 := by
  refine ⟨by norm_num [leechClass, a1Class, NiemeierClass.rootCount, RootComp.roots], ?_⟩
  rw [RH.LeechLock.tau_two]
  norm_num [sym2Mode, sum_range_succ]

/-! ## 9. The 240 bridge: `E₄E₁₂ − E₁₆ = c·E₄Δ`, and `Θ_BW = E₄ Θ_Λ − 240 E₄Δ` -/

/-- `E₁₂`. -/
abbrev E12 : ModularForm 𝒮ℒ 12 := ModularForm.E (k := 12) (by norm_num)
/-- `E₁₆`. -/
abbrev E16 : ModularForm 𝒮ℒ 16 := ModularForm.E (k := 16) (by norm_num)

theorem E12_coeff_one : (qExpansion 1 E12).coeff 1 = 65520 / 691 := by
  rw [E_coeff_one _ ⟨6, rfl⟩, bernoulli_values.2.2.2.2.2.1]
  push_cast
  norm_num

theorem E16_coeff_one : (qExpansion 1 E16).coeff 1 = 16320 / 3617 := by
  rw [E_coeff_one _ ⟨8, rfl⟩, bernoulli_values.2.2.2.2.2.2.2.1]
  push_cast
  norm_num

/-- `c = 240 + 65520/691 − 16320/3617 = 2⁷·3⁴·5³·7²·13/(691·3617)`. -/
theorem bridgeConst : (240 : ℂ) + 65520 / 691 - 16320 / 3617 = 2 ^ 7 * 3 ^ 4 * 5 ^ 3 * 7 ^ 2 * 13 / (691 * 3617) := by
  norm_num

/-- **The 240 bridge**: `E₄E₁₂ − E₁₆ = (2⁷·3⁴·5³·7²·13/(691·3617)) E₄Δ`. On the shtuka route: it joins the 691-lock
and the 3617-lock of `RH.LeechLock`. -/
theorem e4e12_sub_e16 :
    (⇑E₄ * ⇑E12 - ⇑E16 : ℍ → ℂ) = (2 ^ 7 * 3 ^ 4 * 5 ^ 3 * 7 ^ 2 * 13 / (691 * 3617) : ℂ) • ⇑f16 := by
  set c : ℂ := 2 ^ 7 * 3 ^ 4 * 5 ^ 3 * 7 ^ 2 * 13 / (691 * 3617) with hc
  set A : ModularForm 𝒮ℒ 16 := ModularForm.mcast (by norm_num) (E₄.mul E12) rfl
  set C : ModularForm 𝒮ℒ 16 := ModularFormClass.modularForm f16
  set g : ModularForm 𝒮ℒ 16 := A - E16 - c • C
  have hA : (⇑A : ℍ → ℂ) = ⇑E₄ * ⇑E12 := rfl
  have hgf : (⇑g : ℍ → ℂ) = ⇑E₄ * ⇑E12 - ⇑E16 - c • ⇑f16 := rfl
  have hq : qExpansion 1 ⇑g = qExpansion 1 E₄ * qExpansion 1 E12 - qExpansion 1 E16 - c • qExpansion 1 f16 := by
    rw [show (⇑g : ℍ → ℂ) = ⇑(A - E16) - ⇑(c • C) from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL (A - E16) (c • C),
      show (⇑(A - E16) : ℍ → ℂ) = ⇑A - ⇑E16 from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL A E16,
      show (⇑(c • C) : ℍ → ℂ) = c • ⇑f16 from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c f16, hA,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL E₄ E12]
  have h0 : (qExpansion 1 g).coeff 0 = 0 := by
    rw [hq, map_sub, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      CuspFormClass.qExpansion_coeff_zero f16 one_pos one_mem_strictPeriods_SL]
    simp [E4_coeff_zero, E_coeff_zero _ ⟨6, rfl⟩, E_coeff_zero _ ⟨8, rfl⟩]
  have h1 : (qExpansion 1 g).coeff 1 = 0 := by
    rw [hq, map_sub, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, RH.LeechLock.f16_coeff_one]
    simp only [sum_range_succ, sum_range_zero]
    norm_num [E4_coeff_zero, E4_coeff_one, E_coeff_zero _ ⟨6, rfl⟩, E12_coeff_one, E16_coeff_one, hc]
  have hz := RH.LeechLock.eq_zero_of_coeff_zero_one (j := 16) (by norm_num) g h0 h1
  funext z
  have h0z : g z = 0 := by
    rw [hz]
    rfl
  have h := congrFun hgf z
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  rw [h0z] at h
  linear_combination -h

/-- **`Θ_BW = E₄ Θ_Λ − 240 E₄Δ`**: the rank-32 extremal theta series is the Leech theta series times `E₄`
(`= Θ_{E₈}`, `q¹` coefficient 240) with the 240 roots removed by the cusp form. -/
theorem thetaBW_eq : (⇑ThetaBW : ℍ → ℂ) = ⇑E₄ * ⇑ThetaLeech - (240 : ℂ) • ⇑f16 := by
  set A : ModularForm 𝒮ℒ 16 := ModularForm.mcast (by norm_num) (E₄.mul ThetaLeech) rfl
  set C : ModularForm 𝒮ℒ 16 := ModularFormClass.modularForm f16
  set Θ : ModularForm 𝒮ℒ 16 := A - (240 : ℂ) • C
  have hA : (⇑A : ℍ → ℂ) = ⇑E₄ * ⇑ThetaLeech := rfl
  have hq : qExpansion 1 ⇑Θ = qExpansion 1 E₄ * qExpansion 1 ThetaLeech - (240 : ℂ) • qExpansion 1 f16 := by
    rw [show (⇑Θ : ℍ → ℂ) = ⇑A - ⇑((240 : ℂ) • C) from rfl,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL A ((240 : ℂ) • C),
      show (⇑((240 : ℂ) • C) : ℍ → ℂ) = (240 : ℂ) • ⇑f16 from rfl,
      ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL (240 : ℂ) f16, hA,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL E₄ ThetaLeech]
  have h0 : (qExpansion 1 Θ).coeff 0 = 1 := by
    rw [hq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      CuspFormClass.qExpansion_coeff_zero f16 one_pos one_mem_strictPeriods_SL]
    simp [E4_coeff_zero, RH.LeechLock.leech_coeff_zero]
  have h1 : (qExpansion 1 Θ).coeff 1 = 0 := by
    rw [hq, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, RH.LeechLock.f16_coeff_one]
    simp only [sum_range_succ, sum_range_zero]
    norm_num [E4_coeff_zero, E4_coeff_one, RH.LeechLock.leech_coeff_zero, RH.LeechLock.leech_coeff_one]
  rw [← RH.LeechLock.bw_theta_unique Θ h0 h1]
  rfl

end

end RH.Rank24Ladder
