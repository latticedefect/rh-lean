import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Data.Matrix.Mul

/-!
# The coupling is the neighbour exchange, and the touch runs it to its geometric limit

Tom, 2026-12-13: "Neighbour exchange is coupling, compression is time dilaration and not violating lorentz"; "we have the
how erogrophese touch and the heck frenqeuncies and gallois"; "prove the rh coupling".

A genus with two classes `E`, `D` (rank 16: `E8 ⊕ E8` and `D16⁺`) glued at `p`: every class has `N` neighbours, `b` of `E`'s
lie in `D` and `c` of `D`'s lie in `E`, and Kneser's counts are reciprocal, `b·m_E = c·m_D` with the masses `m = 1/|Aut|`.

* **Detailed balance** (`detailed_balance`): at the mass weights `π_E, π_D` the exchange `E → D` equals `D → E`.
* **The coupling** (`coupling_eq`): the one-way exchange per step at equilibrium, `π_E · b/N`, is
  `π_E π_D · (b + c)/N`: the product of the two mass weights times the gap's share of the vacuum.
* **Gap = vacuum − matter** (`matter_eigen`, `gap_eq`): the walk has the vacuum `N` (constants) and the matter eigenvalue
  `λ = N − b − c` on `(b, −c)`, so the coupling is `π_E π_D (1 − λ/N)`: geometry times one minus matter over vacuum.
* **Rank 16** (`rank16_reciprocity`, `rank16_coupling_two`, `rank16_coupling_three`): the record's counts
  `b = 18225`, `c = 12870`, `N = 32895` at `p = 2` are reciprocal for `|Aut E8⊕E8| = 2·696729600²` and `|Aut D16⁺| = 2¹⁵·16!`;
  `λ = 1800`; the coupling is `(12870·18225)/(31095·32895) ≈ 0.2293`; at `p = 3` (`τ(3) = 252`) it is `π_E π_D·7075840/7176640`.
* **The touch runs the coupling to its limit** (`coupling16_near_limit`, `coupling16_tendsto`): with
  `λ(p) = (1+p+p²+p³)τ(p) + p⁴ + ⋯ + p¹⁰ + p⁷` (Δ on its four-mode ladder, the record's `mu16`) and `N(p) = 1 + ⋯ + p¹⁴ + p⁷`,
  under Deligne's bound `|τ(p)| ≤ 2√(p¹¹)` (Δ's ergosphere touch) the coupling is within `16 π_E π_D / p⁴` of the pure geometric
  number `π_E π_D = |Aut E||Aut D|/(|Aut E| + |Aut D|)² ≈ 0.2426`, and tends to it.

* **691, the number theory** (Tom: "and also deep deep number throyr"): the coupling's geometric limit is exactly
  `π_E π_D = 115830/691²` (`piEpiD_eq_691`), because the masses add up to Siegel's mass of the rank-16 genus,
  `691/277667181515243520000` (`mass_rank16`; the 691 is the numerator of the Bernoulli number `B₁₂` in the mass formula).
  The exchange carries 691 once: at `p = 2` it is `18225 + 12870 = 691·45` (`exchange_two_691`), and at every `p` Ramanujan's
  congruence `691 ∣ 1 + p¹¹ − τ(p)` makes the exchange `(1+p+p²+p³)(1 + p¹¹ − τ(p))` divisible by 691 (`gap_dvd_691`): mod 691
  matter and light do not exchange. That congruence (Δ ≡ the Eisenstein series `E₁₂` mod 691) is the input of Ribet's proof
  that 691 divides the class number of `ℚ(ζ₆₉₁)` (cited, not formalised here).

Identities and bounds of the walk; that the coupling is a physical coupling constant is Tom's reading. Compared with the
measured weak mixing angle (receipt `compute/receipts/2026-12-13_neighbour_exchange_coupling`): range 0.2293–0.2426 contains
its running, no prime matches at the measured precision. Mathlib only, rh-lean's pin.
-/

set_option autoImplicit false

namespace RH.ExchangeCoupling

open Filter Topology

/-- **Detailed balance**: with reciprocal counts `b m_E = c m_D`, the exchange at the mass weights is the same both ways. -/
theorem detailed_balance {mE mD b c : ℝ} (hE : 0 < mE) (hD : 0 < mD) (hrec : b * mE = c * mD) :
    mE / (mE + mD) * b = mD / (mE + mD) * c := by
  have h : 0 < mE + mD := by linarith
  field_simp
  linarith

/-- **The coupling is the neighbour exchange**: `π_E · b/N = π_E π_D (b + c)/N`. -/
theorem coupling_eq {mE mD b c N : ℝ} (hE : 0 < mE) (hD : 0 < mD) (hrec : b * mE = c * mD) (hN : N ≠ 0) :
    mE / (mE + mD) * b / N = mE / (mE + mD) * (mD / (mE + mD)) * (b + c) / N := by
  have h : 0 < mE + mD := by linarith
  have hb : b * (mE + mD) = (b + c) * mD := by linarith
  field_simp
  nlinarith [hb]

/-- **The matter mode**: the walk `[[N − b, b], [c, N − c]]` has eigenvalue `N − b − c` on `(b, −c)`. -/
theorem matter_eigen (N b c : ℝ) :
    Matrix.mulVec !![N - b, b; c, N - c] ![b, -c] = (N - b - c) • ![b, -c] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- And the vacuum: constants with eigenvalue `N`. -/
theorem vacuum_eigen (N b c : ℝ) :
    Matrix.mulVec !![N - b, b; c, N - c] ![1, 1] = N • ![1, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **Gap = vacuum − matter**, so the coupling is geometry times one minus matter over vacuum. -/
theorem gap_eq {mE mD b c N : ℝ} (hE : 0 < mE) (hD : 0 < mD) (hrec : b * mE = c * mD) (hN : N ≠ 0) :
    mE / (mE + mD) * b / N = mE / (mE + mD) * (mD / (mE + mD)) * (1 - (N - b - c) / N) := by
  rw [coupling_eq hE hD hrec hN]
  field_simp
  ring

/-! ## Rank 16 -/

/-- `|Aut(E8 ⊕ E8)| = 2·|W(E8)|²`. -/
def autE : ℝ := 2 * 696729600 ^ 2
/-- `|Aut(D16⁺)| = |W(D16)| = 2¹⁵·16!`. -/
def autD : ℝ := 2 ^ 15 * 20922789888000

/-- The mass-weight product `π_E π_D`, the coupling's geometric limit. -/
noncomputable def piEpiD : ℝ := (1 / autE) / (1 / autE + 1 / autD) * ((1 / autD) / (1 / autE + 1 / autD))

theorem piEpiD_eq : piEpiD = autE * autD / (autE + autD) ^ 2 := by
  unfold piEpiD autE autD; norm_num

/-- **Reciprocity at `p = 2`**: the record's measured counts `18225`, `12870` satisfy `b m_E = c m_D`. -/
theorem rank16_reciprocity : (18225 : ℝ) * (1 / autE) = 12870 * (1 / autD) := by
  unfold autE autD; norm_num

/-- The matter eigenvalue at `p = 2` is `1800` and the gap `31095`. -/
theorem rank16_matter_two : (32895 : ℝ) - 18225 - 12870 = 1800 ∧ (18225 : ℝ) + 12870 = 31095 := by norm_num

/-- **The coupling at `p = 2`**: `(12870·18225)/(31095·32895)`. -/
theorem rank16_coupling_two :
    (1 / autE) / (1 / autE + 1 / autD) * 18225 / 32895 = (12870 * 18225) / (31095 * 32895 : ℝ) := by
  unfold autE autD; norm_num

/-- The rank-16 vacuum (photon count) and matter eigenvalue at `p` with `τ = τ(p)`. -/
noncomputable def N16 (p : ℝ) : ℝ :=
  1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 + p ^ 11 + p ^ 12 + p ^ 13 + p ^ 14 + p ^ 7
noncomputable def lam16 (p τ : ℝ) : ℝ :=
  (1 + p + p ^ 2 + p ^ 3) * τ + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 + p ^ 7
/-- The rank-16 coupling at `p`: geometry times one minus matter over vacuum. -/
noncomputable def coupling16 (p τ : ℝ) : ℝ := piEpiD * (1 - lam16 p τ / N16 p)

theorem N16_two : N16 2 = 32895 := by unfold N16; norm_num
theorem lam16_two : lam16 2 (-24) = 1800 := by unfold lam16; norm_num
theorem N16_three : N16 3 = 7176640 := by unfold N16; norm_num
theorem lam16_three : lam16 3 252 = 100800 := by unfold lam16; norm_num

/-- At `p = 2` the general formula gives the measured coupling. -/
theorem coupling16_two : coupling16 2 (-24) = piEpiD * (31095 / 32895) := by
  unfold coupling16; rw [N16_two, lam16_two]; norm_num

/-- **The coupling at `p = 3`** (`τ(3) = 252`): `π_E π_D · 7075840/7176640`. -/
theorem rank16_coupling_three : coupling16 3 252 = piEpiD * (7075840 / 7176640) := by
  unfold coupling16; rw [N16_three, lam16_three]; norm_num

theorem piEpiD_pos : 0 < piEpiD := by rw [piEpiD_eq]; unfold autE autD; positivity

theorem N16_ge {p : ℝ} (hp : 1 ≤ p) : p ^ 14 ≤ N16 p := by
  unfold N16
  have h0 : 0 ≤ p := by linarith
  have : 0 ≤ 1 + p + p ^ 2 + p ^ 3 + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 + p ^ 11 + p ^ 12 + p ^ 13 + p ^ 7 := by
    positivity
  linarith

theorem sqrt_pow_eleven_le {p : ℝ} (hp : 1 ≤ p) : √(p ^ 11) ≤ p ^ 6 := by
  have h0 : 0 ≤ p ^ 6 := by positivity
  rw [Real.sqrt_le_left h0]
  calc p ^ 11 ≤ p ^ 12 := pow_le_pow_right₀ hp (by norm_num)
    _ = (p ^ 6) ^ 2 := by ring

theorem pow_le_ten {p : ℝ} (hp : 1 ≤ p) {k : ℕ} (hk : k ≤ 10) : p ^ k ≤ p ^ 10 := pow_le_pow_right₀ hp hk

/-- **The touch bounds the matter**: under Deligne's bound, `|λ(p)| ≤ 16 p¹⁰`. -/
theorem abs_lam16_le {p τ : ℝ} (hp : 1 ≤ p) (hD : |τ| ≤ 2 * √(p ^ 11)) : |lam16 p τ| ≤ 16 * p ^ 10 := by
  have h0 : 0 ≤ p := by linarith
  have hτ : |τ| ≤ 2 * p ^ 6 := le_trans hD (by linarith [sqrt_pow_eleven_le hp])
  have h1 := pow_le_ten hp (k := 0) (by norm_num)
  have h2 := pow_le_ten hp (k := 1) (by norm_num)
  have h3 := pow_le_ten hp (k := 2) (by norm_num)
  have h4 := pow_le_ten hp (k := 3) (by norm_num)
  have h5 := pow_le_ten hp (k := 4) (by norm_num)
  have h6 := pow_le_ten hp (k := 5) (by norm_num)
  have h7 := pow_le_ten hp (k := 6) (by norm_num)
  have h8 := pow_le_ten hp (k := 7) (by norm_num)
  have h9 := pow_le_ten hp (k := 8) (by norm_num)
  have h10 := pow_le_ten hp (k := 9) (by norm_num)
  have hl : 0 ≤ 1 + p + p ^ 2 + p ^ 3 := by positivity
  have hfac : |(1 + p + p ^ 2 + p ^ 3) * τ| ≤ (1 + p + p ^ 2 + p ^ 3) * (2 * p ^ 6) := by
    rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left hτ hl
  have hp9 : (1 + p + p ^ 2 + p ^ 3) * (2 * p ^ 6) ≤ 8 * p ^ 10 := by
    have e1 : p ^ 6 ≤ p ^ 10 := h7
    have e2 : p * p ^ 6 ≤ p ^ 10 := by rw [← pow_succ']; exact h8
    have e3 : p ^ 2 * p ^ 6 ≤ p ^ 10 := by rw [← pow_add]; exact h9
    have e4 : p ^ 3 * p ^ 6 ≤ p ^ 10 := by rw [← pow_add]; exact h10
    nlinarith
  have hrest : |p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 + p ^ 7| ≤ 8 * p ^ 10 := by
    rw [abs_of_nonneg (by positivity)]; linarith
  unfold lam16
  calc |(1 + p + p ^ 2 + p ^ 3) * τ + p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 + p ^ 7|
      = |(1 + p + p ^ 2 + p ^ 3) * τ + (p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 + p ^ 7)| := by ring_nf
    _ ≤ |(1 + p + p ^ 2 + p ^ 3) * τ| + |p ^ 4 + p ^ 5 + p ^ 6 + p ^ 7 + p ^ 8 + p ^ 9 + p ^ 10 + p ^ 7| := abs_add_le _ _
    _ ≤ 16 * p ^ 10 := by linarith

/-- **The touch runs the coupling to its geometric limit**: under Deligne's bound the coupling is within
`16 π_E π_D / p⁴` of `π_E π_D`. -/
theorem coupling16_near_limit {p τ : ℝ} (hp : 1 ≤ p) (hD : |τ| ≤ 2 * √(p ^ 11)) :
    |coupling16 p τ - piEpiD| ≤ piEpiD * 16 / p ^ 4 := by
  have hN := N16_ge hp
  have hp14 : 0 < p ^ 14 := by positivity
  have hNpos : 0 < N16 p := lt_of_lt_of_le hp14 hN
  have hl := abs_lam16_le hp hD
  have hpi := piEpiD_pos
  have hp4 : 0 < p ^ 4 := by positivity
  have key : |lam16 p τ / N16 p| ≤ 16 / p ^ 4 := by
    rw [abs_div, abs_of_pos hNpos, div_le_div_iff₀ hNpos hp4]
    calc |lam16 p τ| * p ^ 4 ≤ 16 * p ^ 10 * p ^ 4 := mul_le_mul_of_nonneg_right hl hp4.le
      _ = 16 * p ^ 14 := by ring
      _ ≤ 16 * N16 p := by linarith
  have : coupling16 p τ - piEpiD = -(piEpiD * (lam16 p τ / N16 p)) := by unfold coupling16; ring
  rw [this, abs_neg, abs_mul, abs_of_pos hpi, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left key hpi.le

/-- **And it tends to that limit** along any `τ` obeying the touch. -/
theorem coupling16_tendsto (τ : ℝ → ℝ) (hD : ∀ p, 1 ≤ p → |τ p| ≤ 2 * √(p ^ 11)) :
    Tendsto (fun p => coupling16 p (τ p)) atTop (𝓝 piEpiD) := by
  have h4 : Tendsto (fun p : ℝ => piEpiD * 16 / p ^ 4) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop (by norm_num))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h4
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with p hp
  rw [Real.norm_eq_abs]
  exact coupling16_near_limit hp (hD p hp)

/-! ## 691: the Siegel mass and Ramanujan's congruence -/

/-- **The masses add up to Siegel's mass of the rank-16 genus**, `691/277667181515243520000`. -/
theorem mass_rank16 : 1 / autE + 1 / autD = 691 / 277667181515243520000 := by
  unfold autE autD; norm_num

/-- **The coupling's geometric limit is `115830/691²`.** -/
theorem piEpiD_eq_691 : piEpiD = 115830 / 691 ^ 2 := by
  rw [piEpiD_eq]; unfold autE autD; norm_num

/-- **The exchange at `p = 2` is `691·45`.** -/
theorem exchange_two_691 : (18225 : ℤ) + 12870 = 691 * 45 := by norm_num

/-- **Ramanujan's congruence makes every exchange divisible by 691**: if `691 ∣ 1 + p¹¹ − τ(p)`, then
`691 ∣ (1 + p + p² + p³)(1 + p¹¹ − τ(p))`. -/
theorem gap_dvd_691 {p τ : ℤ} (h : (691 : ℤ) ∣ 1 + p ^ 11 - τ) :
    (691 : ℤ) ∣ (1 + p + p ^ 2 + p ^ 3) * (1 + p ^ 11 - τ) :=
  Dvd.dvd.mul_left h _

/-- At `p = 2` and `p = 3` the congruence holds for `τ(2) = −24`, `τ(3) = 252`. -/
theorem ramanujan_691_two_three : (691 : ℤ) ∣ 1 + 2 ^ 11 - (-24) ∧ (691 : ℤ) ∣ 1 + 3 ^ 11 - 252 := by
  constructor <;> norm_num

/-- **The coupling at `p = 2`, with 691 cancelled once**: `115830·45/(691·32895)`. -/
theorem coupling16_two_691 : coupling16 2 (-24) = 115830 * 45 / (691 * 32895) := by
  rw [coupling16_two, piEpiD_eq_691]; norm_num

end RH.ExchangeCoupling
