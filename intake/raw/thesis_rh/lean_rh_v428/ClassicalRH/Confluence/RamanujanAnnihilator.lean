import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# `RamanujanAnnihilator` — the annihilator's exact anatomy (receipt 118)

Formalizes the exact pieces of `proof.md`'s "THE RAMANUJAN LINK" (2026-07-02):
the annihilator of the interpolation data — Ramanujan 1915 (Mess. Math. 44,
eq. 34), RV 2019's `d₀⁺` — is `sin(πx²)/sinh(πx)`: simple zeros AT the nodes
`±√n`, numerator = the RV cocycle's free Gaussian phase, denominator = the
Matsubara/thermal kernel. Receipt 118: Fourier eigenproperty verified 1e-25;
nodes 1e-32; the partial-fraction engine 1e-33; the Kronecker–Hurwitz hinge
`Σ_{t²≤4n} H(4n−t²) = 2σ₁(n) − λ(n)` exact 60/60. The 2026 measurement (116):
the certified x = 5 minimizer IS this object's multiplicative twin — simple
zeros pinned on γ₁ (3.5e-9), γ₂.

Kernel targets in this file:

* `d0` — the annihilator, and `d0_zero_at_sqrt` — **its zeros at every node
  `√n`** (`sin(π·(√n)²) = sin(πn) = 0`).
* `d0_eq_gaussian_im_div_thermal` — the anatomy: numerator is the imaginary
  part of the free Gaussian phase `e^{iπx²}` (the mirror's free term, RV
  cocycle (29)); denominator the thermal `sinh`.
* `thermal_kernel_sinh` — `1 − e^{−2u} = 2e^{−u}·sinh u`: the Matsubara
  denominators of `BalanceLimit`/receipt 91 ARE the annihilator's `sinh` —
  one thermal kernel on both sides.
* `min_add_max_divisor_sum` — **the arithmetic half of the Kronecker–Hurwitz
  hinge**: `Σ_{d|n} (min(d, n/d) + max(d, n/d)) = 2σ₁(n)`, so the receipted
  identity `Σ H(4n−t²) = Σ_{d|n} max(d, n/d) = 2σ₁(n) − λ(n)` (Eichler/
  Kronecker–Hurwitz, exact 60/60 in receipt 118) splits the photon row-sum
  `σ₁` into the divisor kernel `λ(n) = Σ min(d, n/d)` (recovered blind by
  receipt 93) plus the class-number side. Hurwitz class numbers are not in
  Mathlib; the `H`-side stays cite-grade.
* `csch_partial_fractions` — the engine (RV's identity behind the closed
  form): `Σ'_{k∈ℤ} (−1)^k/(π(x²+k²)) = 1/(x·sinh(πx))` for `x ≠ 0`.

Statements are fixed by the ledger; fillers may not alter them
(keep-the-sorry rule).
-/

namespace ClassicalRH.Confluence.RamanujanAnnihilator

open Real

/-- **Ramanujan's annihilator** (1915; RV 2019's `d₀⁺`):
`d0 x = sin(πx²)/sinh(πx)`. -/
noncomputable def d0 (x : ℝ) : ℝ := Real.sin (π * x ^ 2) / Real.sinh (π * x)

/-- **The annihilator vanishes at every node `√n`**: `d0(√n) = 0` for all
`n : ℕ` — `sin(π·(√n)²) = sin(πn) = 0`. (Simple zeros at the interpolation
nodes: the additive original of receipt 116's measured structure — the
minimizer's transform with simple zeros pinned at the γ's.) -/
theorem d0_zero_at_sqrt (n : ℕ) : d0 (Real.sqrt n) = 0 := by
  unfold d0
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  rw [show π * (n : ℝ) = (n : ℝ) * π from mul_comm _ _, Real.sin_nat_mul_pi]
  simp

/-- **The anatomy**: the numerator is the imaginary part of the free Gaussian
phase `e^{iπx²}` — the RV cocycle's free term, the mirror's payment — over the
thermal `sinh`:
`d0 x = Im(e^{i·πx²}) / sinh(πx)`. -/
theorem d0_eq_gaussian_im_div_thermal (x : ℝ) :
    d0 x = (Complex.exp (Complex.I * (π * x ^ 2))).im / Real.sinh (π * x) := by
  unfold d0
  rw [show Complex.I * ((π : ℂ) * (x : ℂ) ^ 2) = ((π * x ^ 2 : ℝ) : ℂ) * Complex.I from by
    push_cast; ring, Complex.exp_ofReal_mul_I_im]

/-- **One thermal kernel**: the Matsubara denominator of the archimedean tower
(`BalanceLimit`, receipt 91) is the annihilator's `sinh`:
`1 − e^{−2u} = 2e^{−u}·sinh u`. -/
theorem thermal_kernel_sinh (u : ℝ) :
    1 - Real.exp (-2 * u) = 2 * Real.exp (-u) * Real.sinh u := by
  have h1 : Real.exp (-2 * u) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-u) * Real.exp u = 1 := by
    rw [← Real.exp_add]; simp
  rw [h1, Real.sinh_eq]
  field_simp
  linear_combination -h2

/-- **The arithmetic half of the Kronecker–Hurwitz hinge**: over the divisors
of `n > 0`, `Σ (min(d, n/d) + max(d, n/d)) = 2σ₁(n)` — since
`min + max = d + n/d` and `d ↦ n/d` permutes the divisors. With the receipted
`Σ_{t²≤4n} H(4n−t²) = Σ_{d|n} max(d, n/d)` (Kronecker–Hurwitz/Eichler; exact
60/60, receipt 118), this splits the photon row-sum into the mock/class-number
side and the divisor kernel `λ(n) = Σ min(d, n/d)` (receipt 93's blind
recovery). -/
theorem min_add_max_divisor_sum (n : ℕ) (_hn : 0 < n) :
    ∑ d ∈ n.divisors, (min d (n / d) + max d (n / d)) =
      2 * ∑ d ∈ n.divisors, d := by
  simp_rw [min_add_max]
  rw [Finset.sum_add_distrib, two_mul]
  congr 1
  simpa using Nat.sum_div_divisors n id

/-- Real coth Mittag-Leffler series (ℕ-shifted form), pulled out of Mathlib's
complex cotangent series `cot_series_rep'` by evaluating at `z = i·x`:
`sin(iπx) = i·sinh(πx)`, `cos(iπx) = cosh(πx)` (`Complex.sin_mul_I` /
`Complex.cos_mul_I`), so `cot(iπx) = -i·coth(πx)`; cancel the common `-i`
factor and take `Complex.ofReal_inj`. -/
private lemma RamanujanAnnihilator.coth_series (x : ℝ) (hx : x ≠ 0) :
    π * (Real.cosh (π * x) / Real.sinh (π * x)) =
      1 / x + ∑' n : ℕ, 2 * x / (x ^ 2 + ((n : ℝ) + 1) ^ 2) := by
  have hpix : π * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have hs : Real.sinh (π * x) ≠ 0 := Real.sinh_ne_zero.mpr hpix
  have hsC : (↑(Real.sinh (π * x)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  set w : ℂ := Complex.I * (x : ℂ) with hw_def
  have hw : w ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have him : w.im = x := by simp [hw_def]
    rw [← hn] at him
    simp at him
    exact hx him.symm
  have main := cot_series_rep' hw
  have hpw : (π : ℂ) * w = Complex.I * ((π * x : ℝ) : ℂ) := by rw [hw_def]; push_cast; ring
  have hcot : Complex.cot ((π : ℂ) * w)
      = -Complex.I * (↑(Real.cosh (π * x)) / ↑(Real.sinh (π * x)) : ℂ) := by
    rw [hpw, Complex.cot_eq_cos_div_sin]
    rw [show Complex.I * ((π * x : ℝ) : ℂ) = ((π * x : ℝ) : ℂ) * Complex.I from
      mul_comm _ _]
    rw [Complex.cos_mul_I, Complex.sin_mul_I]
    rw [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    rw [div_eq_iff (mul_ne_zero hsC Complex.I_ne_zero)]
    field_simp
    linear_combination (↑(Real.cosh (π * x)) : ℂ) * Complex.I_mul_I
  have h1w : (1 : ℂ) / w = -Complex.I * (↑(1 / x : ℝ) : ℂ) := by
    rw [hw_def]; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
  have hterm : ∀ n : ℕ, (1 : ℂ) / (w - ((n : ℂ) + 1)) + 1 / (w + ((n : ℂ) + 1)) =
      -Complex.I * (↑(2 * x / (x ^ 2 + ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) := by
    intro n
    have hm : w - ((n : ℂ) + 1) ≠ 0 := by
      rw [hw_def]; intro h
      have := congrArg Complex.re h
      simp at this
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [this]
    have hp : w + ((n : ℂ) + 1) ≠ 0 := by
      rw [hw_def]; intro h
      have := congrArg Complex.re h
      simp at this
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith [this]
    have hxn : (x : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hxnC : ((x : ℂ)) ^ 2 + ((n : ℂ) + 1) ^ 2 ≠ 0 := by exact_mod_cast hxn
    have hprod : (w - ((n : ℂ) + 1)) * (w + ((n : ℂ) + 1)) =
        -(((x : ℂ)) ^ 2 + ((n : ℂ) + 1) ^ 2) := by
      rw [hw_def]
      have hI2 : (Complex.I * (x : ℂ)) ^ 2 = -(x : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
      linear_combination hI2
    rw [hw_def] at hm hp hprod ⊢
    push_cast
    rw [div_add_div _ _ hm hp, hprod]
    field_simp
    ring
  have main' : (↑π * (↑π * w).cot : ℂ) =
      1 / w + ∑' n : ℕ, (1 / (w - ((n : ℂ) + 1)) + 1 / (w + ((n : ℂ) + 1))) :=
    sub_eq_iff_eq_add'.mp main
  rw [hcot, h1w, tsum_congr hterm, tsum_mul_left, ← Complex.ofReal_tsum] at main'
  have hL : (↑π : ℂ) * (-Complex.I * (↑(Real.cosh (π * x)) / ↑(Real.sinh (π * x)) : ℂ))
      = -Complex.I * (↑(π * (Real.cosh (π * x) / Real.sinh (π * x))) : ℂ) := by
    push_cast; ring
  have hR : (-Complex.I : ℂ) * ((1 / x : ℝ) : ℂ)
        + -Complex.I * ((∑' n : ℕ, (2 * x / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ)
      = -Complex.I * (((1 / x + ∑' n : ℕ, (2 * x / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) : ℝ))
        : ℂ) := by
    push_cast; ring
  rw [hL, hR] at main'
  exact_mod_cast mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) main'

/-- `coth(a/2) − coth(a) = 1/sinh(a)`, from `sinh(a − a/2) = sinh(a/2)`
(`Real.sinh_sub`). -/
private lemma RamanujanAnnihilator.coth_half_sub_coth (a : ℝ) (ha : a ≠ 0) :
    Real.cosh (a / 2) / Real.sinh (a / 2) - Real.cosh a / Real.sinh a = 1 / Real.sinh a := by
  have ha2 : a / 2 ≠ 0 := by positivity
  have hs : Real.sinh a ≠ 0 := Real.sinh_ne_zero.mpr ha
  have hs2 : Real.sinh (a / 2) ≠ 0 := Real.sinh_ne_zero.mpr ha2
  have key : Real.sinh (a - a / 2) =
      Real.sinh a * Real.cosh (a / 2) - Real.cosh a * Real.sinh (a / 2) :=
    Real.sinh_sub a (a / 2)
  have heq : a - a / 2 = a / 2 := by ring
  rw [heq] at key
  field_simp
  linarith [key]

/-- The shifted `Σ 1/((n+1)²+a²)` series is summable, by comparison with the
`p = 2` p-series. -/
private lemma RamanujanAnnihilator.F0_summable (a : ℝ) :
    Summable (fun n : ℕ => 1 / (a ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
  have hb : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    have := (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    rw [← summable_nat_add_iff 1] at this
    convert this using 2 with n
    push_cast; ring
  apply Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hb
  gcongr
  nlinarith [sq_nonneg a]

set_option maxHeartbeats 0 in
/-- The parity split of the alternating `ℕ`-shifted series, closed via
`coth_series` at `x` and `x/2` plus `coth_half_sub_coth`: this is the
half-argument doubling trick behind the sine/cosecant Mittag-Leffler
expansion. -/
private lemma RamanujanAnnihilator.alternating_sum_closed_form (x : ℝ) (hx : x ≠ 0) :
    ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1)) / (x ^ 2 + ((n : ℝ) + 1) ^ 2) =
      π / (2 * x * Real.sinh (π * x)) - 1 / (2 * x ^ 2) := by
  set g : ℕ → ℝ := fun n => 1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2) with hg_def
  set h : ℕ → ℝ := fun n => ((-1 : ℝ) ^ (n + 1)) / (x ^ 2 + ((n : ℝ) + 1) ^ 2) with hh_def
  have hg_ev : Summable (fun j : ℕ => g (2 * j)) :=
    (RamanujanAnnihilator.F0_summable x).comp_injective (fun a b hh => by omega)
  have hg_od : Summable (fun j : ℕ => g (2 * j + 1)) :=
    (RamanujanAnnihilator.F0_summable x).comp_injective (fun a b hh => by omega)
  have hh_ev_eq : ∀ j : ℕ, h (2 * j) = -g (2 * j) := by
    intro j; rw [hh_def, hg_def]; simp only
    rw [show ((-1 : ℝ)) ^ (2 * j + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    ring
  have hh_od_eq : ∀ j : ℕ, h (2 * j + 1) = g (2 * j + 1) := by
    intro j; rw [hh_def, hg_def]; simp only
    rw [show ((-1 : ℝ)) ^ (2 * j + 1 + 1) = 1 by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring, pow_mul]; norm_num]
  have hh_ev : Summable (fun j : ℕ => h (2 * j)) := by simp_rw [hh_ev_eq]; exact hg_ev.neg
  have hh_od : Summable (fun j : ℕ => h (2 * j + 1)) := by simp_rw [hh_od_eq]; exact hg_od
  have hg_even_term : ∀ j : ℕ,
      g (2 * j + 1) = (1 / 4) * (1 / ((x / 2) ^ 2 + ((j : ℝ) + 1) ^ 2)) := by
    intro j; rw [hg_def]; simp only; push_cast; field_simp; ring
  have hg_even_sum :
      ∑' j : ℕ, g (2 * j + 1) =
        (1 / 4) * ∑' j : ℕ, 1 / ((x / 2) ^ 2 + ((j : ℝ) + 1) ^ 2) := by
    rw [tsum_congr hg_even_term, tsum_mul_left]
  have hg_split : ∑' j : ℕ, g (2 * j) + ∑' j : ℕ, g (2 * j + 1) = ∑' n : ℕ, g n :=
    tsum_even_add_odd hg_ev hg_od
  have hg_odd_val : ∑' j : ℕ, g (2 * j)
      = (∑' n : ℕ, g n) - (1 / 4) * ∑' j : ℕ, 1 / ((x / 2) ^ 2 + ((j : ℝ) + 1) ^ 2) := by
    rw [hg_even_sum] at hg_split; linarith [hg_split]
  have hh_split : ∑' j : ℕ, h (2 * j) + ∑' j : ℕ, h (2 * j + 1) = ∑' n : ℕ, h n :=
    tsum_even_add_odd hh_ev hh_od
  have hU : ∑' n : ℕ, h n =
      2 * ((1 / 4) * ∑' j : ℕ, 1 / ((x / 2) ^ 2 + ((j : ℝ) + 1) ^ 2)) -
        ∑' n : ℕ, g n := by
    have e1 : ∑' j : ℕ, h (2 * j) = -∑' j : ℕ, g (2 * j) := by
      simp_rw [hh_ev_eq]; exact tsum_neg
    have e2 :
        ∑' j : ℕ, h (2 * j + 1) =
          (1 / 4) * ∑' j : ℕ, 1 / ((x / 2) ^ 2 + ((j : ℝ) + 1) ^ 2) := by
      simp_rw [hh_od_eq]; exact hg_even_sum
    rw [← hh_split, e1, e2, hg_odd_val]
    ring
  have hx2 : x / 2 ≠ 0 := by positivity
  have hF0x :
      ∑' n : ℕ, g n = (π * (Real.cosh (π * x) / Real.sinh (π * x)) - 1 / x) / (2 * x) := by
    have hc := RamanujanAnnihilator.coth_series x hx
    have hrw : ∀ n : ℕ,
        2 * x / (x ^ 2 + ((n : ℝ) + 1) ^ 2) = (2 * x) * (1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) :=
      fun n => by ring
    rw [tsum_congr hrw, tsum_mul_left] at hc
    rw [hg_def, eq_div_iff (by positivity : (2 : ℝ) * x ≠ 0)]
    linarith [hc]
  have hF0x2 : ∑' j : ℕ, (1 / ((x / 2) ^ 2 + ((j : ℝ) + 1) ^ 2)) =
      (π * (Real.cosh (π * (x / 2)) / Real.sinh (π * (x / 2))) - 1 / (x / 2)) /
        (2 * (x / 2)) := by
    have hc := RamanujanAnnihilator.coth_series (x / 2) hx2
    have hrw : ∀ n : ℕ, 2 * (x / 2) / ((x / 2) ^ 2 + ((n : ℝ) + 1) ^ 2) =
        (2 * (x / 2)) * (1 / ((x / 2) ^ 2 + ((n : ℝ) + 1) ^ 2)) := fun n => by ring
    rw [tsum_congr hrw, tsum_mul_left] at hc
    rw [eq_div_iff (by positivity : (2 : ℝ) * (x / 2) ≠ 0)]
    linarith [hc]
  have hsub2 :
      Real.cosh (π * (x / 2)) / Real.sinh (π * (x / 2)) - Real.cosh (π * x) / Real.sinh (π * x)
      = 1 / Real.sinh (π * x) := by
    have hh := RamanujanAnnihilator.coth_half_sub_coth (π * x) (mul_ne_zero Real.pi_ne_zero hx)
    rwa [show π * x / 2 = π * (x / 2) by ring] at hh
  rw [hU, hF0x, hF0x2]
  rw [show (1 : ℝ) / (x / 2) = 2 / x by field_simp, show (2 : ℝ) * (x / 2) = x by ring]
  have goal_eq :
      2 * ((1 / 4) * ((π * (Real.cosh (π * (x / 2)) / Real.sinh (π * (x / 2))) - 2 / x) / x)) -
      (π * (Real.cosh (π * x) / Real.sinh (π * x)) - 1 / x) / (2 * x) =
      (π * (Real.cosh (π * (x / 2)) / Real.sinh (π * (x / 2)) -
          Real.cosh (π * x) / Real.sinh (π * x)) - 1 / x)
        / (2 * x) := by ring
  rw [goal_eq, hsub2]
  ring

set_option maxHeartbeats 0 in
/-- **The partial-fraction engine** (classical; receipt 118-B at 1e-33; RV
2019 §8 use it for the sine–sinh closed form): for `x ≠ 0`,
`Σ'_{k∈ℤ} (−1)^k / (π(x² + k²)) = 1/(x·sinh(πx))`. -/
theorem csch_partial_fractions (x : ℝ) (hx : x ≠ 0) :
    ∑' k : ℤ, ((-1 : ℝ) ^ k / (π * (x ^ 2 + (k : ℝ) ^ 2))) =
      1 / (x * Real.sinh (π * x)) := by
  have hFpos : ∀ n : ℕ, ((-1 : ℝ) ^ (n : ℤ) / (π * (x ^ 2 + ((n : ℤ) : ℝ) ^ 2))) =
      (-1 : ℝ) ^ n / (π * (x ^ 2 + (n : ℝ) ^ 2)) := by
    intro n; rw [zpow_natCast]; norm_cast
  have hb0 : Summable (fun n : ℕ => 1 / (x ^ 2 + (n : ℝ) ^ 2)) := by
    have hF0 := RamanujanAnnihilator.F0_summable x
    rw [← summable_nat_add_iff 1]
    convert hF0 using 2 with n
    push_cast; ring
  have hb1 : Summable (fun n : ℕ => 1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2)) :=
    RamanujanAnnihilator.F0_summable x
  have hsum_pos : Summable (fun n : ℕ => (-1 : ℝ) ^ n / (π * (x ^ 2 + (n : ℝ) ^ 2))) := by
    apply Summable.of_norm
    have heq : (fun n : ℕ => ‖(-1 : ℝ) ^ n / (π * (x ^ 2 + (n : ℝ) ^ 2))‖) =
        (fun n : ℕ => (1 / π) * (1 / (x ^ 2 + (n : ℝ) ^ 2))) := by
      funext n
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ π * (x ^ 2 + (n : ℝ) ^ 2))]
      field_simp
    rw [heq]
    exact hb0.mul_left _
  have hsum_neg :
      Summable (fun n : ℕ => (-1 : ℝ) ^ (n + 1) / (π * (x ^ 2 + ((n : ℝ) + 1) ^ 2))) := by
    apply Summable.of_norm
    have heq : (fun n : ℕ => ‖(-1 : ℝ) ^ (n + 1) / (π * (x ^ 2 + ((n : ℝ) + 1) ^ 2))‖) =
        (fun n : ℕ => (1 / π) * (1 / (x ^ 2 + ((n : ℝ) + 1) ^ 2))) := by
      funext n
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow]
      rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ π * (x ^ 2 + ((n : ℝ) + 1) ^ 2))]
      field_simp
    rw [heq]
    exact hb1.mul_left _
  set f : ℤ → ℝ := fun k => (-1 : ℝ) ^ k / (π * (x ^ 2 + (k : ℝ) ^ 2)) with hf_def
  have hFpos' : ∀ n : ℕ, f (n : ℤ) = (-1 : ℝ) ^ n / (π * (x ^ 2 + (n : ℝ) ^ 2)) := by
    intro n; rw [hf_def]; exact hFpos n
  have hFneg' : ∀ n : ℕ,
      f (-((n : ℤ) + 1)) = (-1 : ℝ) ^ (n + 1) / (π * (x ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
    intro n
    simp only [hf_def]
    congr 1
    · rw [show (((n : ℤ)) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      rw [zpow_neg, zpow_natCast]
      rcases Nat.even_or_odd (n + 1) with he | ho
      · simp [he.neg_one_pow]
      · simp [ho.neg_one_pow]
    · congr 1; push_cast; ring
  have hSp : Summable (fun n : ℕ => f (n : ℤ)) := hsum_pos.congr (fun n => (hFpos' n).symm)
  have hSn : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) :=
    hsum_neg.congr (fun n => (hFneg' n).symm)
  have hsplit := tsum_of_nat_of_neg_add_one hSp hSn
  rw [tsum_congr hFpos', tsum_congr hFneg'] at hsplit
  rw [show (∑' k : ℤ, f k) =
      ∑' k : ℤ, ((-1 : ℝ) ^ k / (π * (x ^ 2 + (k : ℝ) ^ 2))) from rfl] at hsplit
  rw [hsplit]
  have hpeel : ∑' n : ℕ, (-1 : ℝ) ^ n / (π * (x ^ 2 + (n : ℝ) ^ 2)) =
      1 / (π * (x ^ 2 + (0 : ℝ) ^ 2)) +
        ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (π * (x ^ 2 + ((n : ℝ) + 1) ^ 2)) := by
    have heq := hsum_pos.tsum_eq_zero_add
    simp only [pow_zero] at heq
    push_cast at heq
    exact heq
  rw [hpeel]
  have hUpi : ∑' n : ℕ, (-1 : ℝ) ^ (n + 1) / (π * (x ^ 2 + ((n : ℝ) + 1) ^ 2)) =
      (1 / π) * ∑' n : ℕ, ((-1 : ℝ) ^ (n + 1)) / (x ^ 2 + ((n : ℝ) + 1) ^ 2) := by
    rw [← tsum_mul_left]
    congr 1
    funext n
    have hb : (x : ℝ) ^ 2 + ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hUpi, RamanujanAnnihilator.alternating_sum_closed_form x hx]
  have hs : Real.sinh (π * x) ≠ 0 := Real.sinh_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hx)
  have hpx : π > 0 := Real.pi_pos
  field_simp
  ring

end ClassicalRH.Confluence.RamanujanAnnihilator
