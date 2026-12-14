import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec12.OpenaiErh.DoublingChain
import OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Measure.Hyperbolic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Tag.Data
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.FieldTheory.Finite.Basic

/-!
# Tom's physics against OpenAI's ERH machinery

Joins between the record's physics objects and the definitions OpenAI's comparison runs on (the port `OAIPort`):
the boost of `RH.BoostRotation` and the Kerr rungs of `RH.OpenAIERH.Tensor` (`DoublingChain`) against OpenAI's
prime bands (`Primes.Band`), regular scales (`Primes.Scale`), Bose density (`BoseMeasure.axis`, `tail`, `potential`)
and Dwork datum (`LocalData`). The reading these serve is `intake/raw/plans_2026-12-14/tensor_physics/NOTES.md`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TensorPhysics

open RH.BoostRotation (rapidity sinh_rapidity cosh_rapidity vacuum_eq kappa_eq_sech_sq)
open RH.OpenAIERH.Tensor (kerrRp kerrRm rungMass rungSpin rung_horizons)
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
open OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure (axis tail potential)

/-! ## The band is one boost -/

/-- A fundamental band for the dilation by `q` (OpenAI's `Band.Fundamental`, the prime band of their excess) has
logarithmic length `2η`, `η = rapidity q` the rapidity of the boost `q + 1 = 2√q cosh η`. Joins their band to the
boost of `RH.BoostRotation`. -/
theorem band_logLength {B : Band} {q : ℝ} (hB : B.Fundamental q) : B.logLength = 2 * rapidity q := by
  rw [hB.length]
  unfold rapidity
  ring

/-- At the rung `D = q + 1` the horizon ratio `r₊/r₋` is `q`, so its logarithm is `2η`. Joins the Kerr rung of
`DoublingChain` to the boost. -/
theorem horizon_ratio {q : ℝ} (hq : 1 ≤ q) :
    Real.log (kerrRp (rungMass (q + 1)) (rungSpin (q + 1)) / kerrRm (rungMass (q + 1)) (rungSpin (q + 1))) =
      2 * rapidity q := by
  obtain ⟨h1, h2⟩ := rung_horizons (D := q + 1) (by linarith)
  rw [h1, h2, show (q + 1 - 1) / 2 / (1 / 2 : ℝ) = q by ring]
  unfold rapidity
  ring

/-- A fundamental band for `q` has the logarithmic length of the horizon ratio of the rung `q + 1`. Joins OpenAI's
band to the Kerr rung. -/
theorem band_eq_horizon_ratio {B : Band} {q : ℝ} (hB : B.Fundamental q) (hq : 1 ≤ q) :
    B.logLength =
      Real.log (kerrRp (rungMass (q + 1)) (rungSpin (q + 1)) / kerrRm (rungMass (q + 1)) (rungSpin (q + 1))) := by
  rw [band_logLength hB, horizon_ratio hq]

/-! ## Multiplicity: up the ladder, inside the light cone -/

/-- At a regular scale (OpenAI's `Scale`, `m = q^u`) the multiplicity `m` is `u` rungs up the `q`-ladder: its
rapidity is `u` times that of `q`. Joins their multiplicity to the boost. -/
theorem scale_rapidity {q : ℕ} {P : ScaleParams} (s : Scale q P) :
    rapidity (s.m : ℝ) = s.u * rapidity q := by
  rw [s.m_pow]
  push_cast
  exact RH.BoostRotation.rapidity_pow (q : ℝ) s.u

/-- At a regular scale the multiplicity lies inside the light cone of the prime scale: `m ≤ √X`, which is twice the
spin of the rung `X + 1`. Joins their multiplicity `m` (`X = m² b^100`) to the rung spin `√(D − 1)/2` of
`DoublingChain`. -/
theorem m_le_rungSpin {q : ℕ} {P : ScaleParams} (s : Scale q P) :
    (s.m : ℝ) ≤ Real.sqrt s.X ∧ Real.sqrt s.X = 2 * rungSpin (s.X + 1) := by
  refine ⟨?_, ?_⟩
  · have hb1 : 1 ≤ s.b := by have := s.b_ge; omega
    have hb : (1 : ℝ) ≤ (s.b : ℝ) ^ 100 := one_le_pow₀ (by exact_mod_cast hb1)
    have hm : (s.m : ℝ) ^ 2 ≤ s.X := by
      rw [s.X_eq]
      nlinarith [sq_nonneg (s.m : ℝ)]
    calc (s.m : ℝ) = Real.sqrt ((s.m : ℝ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt s.X := Real.sqrt_le_sqrt hm
  · unfold rungSpin
    rw [show s.X + 1 - 1 = s.X by ring]
    ring

/-! ## The Bose density at the rapidity -/

/-- The Bose–Einstein occupation of OpenAI's pressure (`BoseMeasure.tail`) at temperature `1` and energy `2η = log q`
is `1/(q − 1)`. -/
theorem tail_rapidity {q : ℝ} (hq : 1 < q) : tail 1 (2 * rapidity q) = 1 / (q - 1) := by
  unfold tail rapidity
  rw [show 2 * (Real.log q / 2) / 1 = Real.log q by ring, Real.exp_log (by linarith), div_one]

/-- OpenAI's Bose density (`BoseMeasure.axis`, the projected density `1/(4 sinh²(x/2))` at temperature `1`) at
`2η` is `q/(q − 1)²`. -/
theorem axis_rapidity {q : ℝ} (hq : 1 < q) : axis 1 (2 * rapidity q) = q / (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  unfold axis
  rw [show 2 * rapidity q / (2 * 1) = rapidity q by ring, sinh_rapidity hq0]
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hs0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have h1 : q - 1 ≠ 0 := by linarith
  field_simp
  rw [hs]
  ring

/-- The two densities of one rapidity: the coupling `κ = 4q/(q + 1)²` of `RH.BoostRotation` (ym_gap's `κ`) is
`sech² η`, and four times OpenAI's Bose density at `2η` is `csch² η`. So `1/κ − 1/(4·axis) = cosh² η − sinh² η = 1`. -/
theorem kappa_and_bose {q : ℝ} (hq : 1 < q) :
    4 * q / (q + 1) ^ 2 = 1 / Real.cosh (rapidity q) ^ 2 ∧
      4 * axis 1 (2 * rapidity q) = 1 / Real.sinh (rapidity q) ^ 2 ∧
      1 / (4 * q / (q + 1) ^ 2) - 1 / (4 * axis 1 (2 * rapidity q)) = 1 := by
  have hq0 : 0 < q := by linarith
  refine ⟨kappa_eq_sech_sq hq0, ?_, ?_⟩
  · unfold axis
    rw [show 2 * rapidity q / (2 * 1) = rapidity q by ring]
    ring
  · rw [axis_rapidity hq]
    have h1 : q - 1 ≠ 0 := by linarith
    have h2 : q + 1 ≠ 0 := by linarith
    field_simp
    ring

/-- OpenAI's Bose density is the Bose–Einstein series: `axis 1 x = Σ_{n ≥ 1} n e^{−n x}` for `x > 0` (paper,
"The Bose measure": `1/(4 sinh²(y/2)) = Σ n e^{−n|y|}`). -/
theorem axis_eq_tsum {x : ℝ} (hx : 0 < x) :
    axis 1 x = ∑' n : ℕ, (n : ℝ) * Real.exp (-x) ^ n := by
  have hr : ‖Real.exp (-x)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  rw [tsum_coe_mul_geometric_of_norm_lt_one hr]
  unfold axis
  have hy : 0 < Real.exp (x / 2) := Real.exp_pos _
  have hsh : Real.sinh (x / (2 * 1)) = (Real.exp (x / 2) - (Real.exp (x / 2))⁻¹) / 2 := by
    rw [mul_one, Real.sinh_eq, Real.exp_neg]
  have hex : Real.exp (-x) = ((Real.exp (x / 2)) ^ 2)⁻¹ := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]
    congr 1
    push_cast
    ring
  have hy1 : 1 < Real.exp (x / 2) := Real.one_lt_exp_iff.mpr (by linarith)
  have hd : Real.exp (x / 2) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [hsh, hex]
  field_simp
  ring

/-- The bosonic primon mode: OpenAI's Bose potential (`BoseMeasure.potential`) at energy `log q` and temperature
`1/s` is `−log(1 − q^{−s})`, the logarithm of the Euler factor at `q`; at `s = 1` the energy is `2η`. -/
theorem potential_primon {q : ℝ} (hq : 1 < q) (s : ℝ) :
    potential (1 / s) (Real.log q) = -Real.log (1 - q ^ (-s)) := by
  unfold potential
  rw [Real.rpow_def_of_pos (by linarith)]
  congr 3
  field_simp

/-- The fermionic primon factor `1 + q^{−s}` (the finite fermionic gas of `RH.Thesis.PrimonGasLeeYang`) is the
difference of two of OpenAI's Bose potentials, at temperatures `1/s` and `1/(2s)`. -/
theorem fermion_eq_bose_sub {q s : ℝ} (hq : 1 < q) (hs : 0 < s) :
    Real.log (1 + q ^ (-s)) = potential (1 / s) (Real.log q) - potential (1 / (2 * s)) (Real.log q) := by
  rw [potential_primon hq s, potential_primon hq (2 * s)]
  have hq0 : 0 < q := by linarith
  have ha : 0 < q ^ (-s) := Real.rpow_pos_of_pos hq0 _
  have ha1 : q ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith)
  have h2 : q ^ (-(2 * s)) = (q ^ (-s)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 1
    push_cast
    ring
  rw [h2, show 1 - (q ^ (-s)) ^ 2 = (1 - q ^ (-s)) * (1 + q ^ (-s)) by ring,
    Real.log_mul (by linarith) (by linarith)]
  ring

/-! ## Dwork's root and the Frobenius pair -/

/-- The Frobenius pair `{1, p}` of the rung `p + 1`: its sum is `2√p cosh η_p`, its difference `2√p sinh η_p`
(`η_p = rapidity p`). -/
theorem frobenius_pair_boost {p : ℝ} (hp : 0 < p) :
    p + 1 = 2 * Real.sqrt p * Real.cosh (rapidity p) ∧ p - 1 = 2 * Real.sqrt p * Real.sinh (rapidity p) := by
  refine ⟨vacuum_eq hp, ?_⟩
  rw [sinh_rapidity hp]
  have hs0 : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
  field_simp

/-- Dwork's root in OpenAI's tag datum (`LocalData.pi`, `π^{p−1} = −p`) at the rung `p + 1`: the exponent `p − 1` is
twice the horizon gap `r₊ − r₋`, and the rung `p + 1` is twice the horizon sum. The tag sits on the difference of
the Frobenius pair, the rung on its sum. -/
theorem dwork_rung {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p) (hp : 1 ≤ p) :
    D.pi ^ (p - 1) = -(p : K) ∧
      ((p - 1 : ℕ) : ℝ) =
        2 * (kerrRp (rungMass ((p : ℝ) + 1)) (rungSpin ((p : ℝ) + 1)) -
          kerrRm (rungMass ((p : ℝ) + 1)) (rungSpin ((p : ℝ) + 1))) ∧
      (p : ℝ) + 1 =
        2 * (kerrRp (rungMass ((p : ℝ) + 1)) (rungSpin ((p : ℝ) + 1)) +
          kerrRm (rungMass ((p : ℝ) + 1)) (rungSpin ((p : ℝ) + 1))) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨h1, h2⟩ := rung_horizons (D := (p : ℝ) + 1) (by linarith)
  refine ⟨D.pi_spec, ?_, ?_⟩
  · rw [h1, h2, Nat.cast_sub hp]
    push_cast
    ring
  · rw [h1, h2]
    ring

/-- OpenAI's unit of lowering per tag (`LocalData.beta = c · (p − 1)/p² · log p`) in boost coordinates:
`c · (2√p sinh η_p)/p² · 2η_p`. -/
theorem beta_boost {R K : Type} [CommRing R] [Field K] {p : ℕ} (D : LocalData R K p) (hp : 0 < p) :
    D.beta = D.c * (2 * Real.sqrt p * Real.sinh (rapidity p) / (p : ℝ) ^ 2) * (2 * rapidity p) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← (frobenius_pair_boost hp0).2]
  unfold LocalData.beta rapidity
  ring

/-! ## Frobenius at the digit prime -/

/-- At a regular scale (`m = q^u`) Frobenius fixes every digit: `b^m = b` in `ZMod q`. This is the multiplicity of
OpenAI's construction (`b^m ≡ b mod q`); its function-field model is Bombieri's `r`-th power. -/
theorem scale_digit_frobenius {q : ℕ} [Fact q.Prime] {P : ScaleParams} (s : Scale q P) (b : ZMod q) :
    b ^ s.m = b := by
  rw [s.m_pow]
  exact ZMod.pow_card_pow (p := q) b

/-! ## The pressure with tags: chemical potentials -/

/-- OpenAI's Bose occupation `tail t x = 1/(t(e^{x/t} − 1))` decreases in the energy `x > 0`. -/
theorem tail_antitone {t : ℝ} (ht : 0 < t) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : tail t y ≤ tail t x := by
  unfold tail
  have h1 : 0 < Real.exp (x / t) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hx ht))
  have h2 : Real.exp (x / t) ≤ Real.exp (y / t) := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hxy ht.le)
  have h3 : Real.exp (x / t) - 1 ≤ Real.exp (y / t) - 1 := by linarith
  have h4 : 1 / (Real.exp (y / t) - 1) ≤ 1 / (Real.exp (x / t) - 1) := one_div_le_one_div_of_le h1 h3
  exact div_le_div_of_nonneg_right h4 ht.le

/-- The saving from a chemical potential (the gain law in Bose form): raising the energy per quantum of one Bose mode
from `a` to `a + μ` lowers OpenAI's potential by between `μ·tail(a + μ)` and `μ·tail(a)`, the chemical potential times
the Bose occupation. A tag-`n` mask's lowering `nβ_p` is such a `μ` (paper, Theorem r:tagpressure). -/
theorem saving_bounds {t a μ : ℝ} (ht : 0 < t) (ha : 0 < a) (hμ : 0 ≤ μ) :
    μ * tail t (a + μ) ≤ potential t a - potential t (a + μ) ∧
      potential t a - potential t (a + μ) ≤ μ * tail t a := by
  rcases hμ.eq_or_lt with h0 | hpos
  · subst h0; simp
  have hab : a < a + μ := by linarith
  have hd : ∀ x ∈ Set.Icc a (a + μ), HasDerivAt (fun x => -potential t x) (tail t x) x :=
    fun x hx => BoseMeasure.hasDerivAt_neg_potential ht (lt_of_lt_of_le ha hx.1)
  have hcont : ContinuousOn (fun x => -potential t x) (Set.Icc a (a + μ)) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => -potential t x) (tail t) hab hcont
    (fun x hx => hd x (Set.Ioo_subset_Icc_self hx))
  have hc0 : 0 < c := lt_trans ha hc.1
  have hμ0 : μ ≠ 0 := hpos.ne'
  have heq : potential t a - potential t (a + μ) = μ * tail t c := by
    rw [hslope, show a + μ - a = μ by ring]
    field_simp
    ring
  rw [heq]
  exact ⟨mul_le_mul_of_nonneg_left (tail_antitone ht hc0 hc.2.le) hμ,
    mul_le_mul_of_nonneg_left (tail_antitone ht ha hc.1.le) hμ⟩

/-- The tag inequality on one Bose mode: if the local price of `d` quanta carries a valuation `v d ≥ κ d` (Dwork's
`κ = (p − 1)/p² · log p` in log units), the local partition function `Σ_d exp(−(a d + λ v d)/t)` is at most the geometric
one at the shifted energy `a + λκ`, so the local pressure is at most `potential t (a + λκ)`: the geometric pressure with
the tag's chemical potential. -/
theorem local_le_shifted {t a lam κ : ℝ} (ht : 0 < t) (ha : 0 < a) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ) (v : ℕ → ℝ)
    (hv : ∀ d : ℕ, κ * d ≤ v d) :
    Summable (fun d : ℕ => Real.exp (-(a * d + lam * v d) / t)) ∧
      Real.log (∑' d : ℕ, Real.exp (-(a * d + lam * v d) / t)) ≤ potential t (a + lam * κ) := by
  set r := Real.exp (-((a + lam * κ) / t)) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by
    have : 0 < (a + lam * κ) / t := div_pos (by nlinarith) ht
    linarith)
  have hle : ∀ d : ℕ, Real.exp (-(a * d + lam * v d) / t) ≤ r ^ d := by
    intro d
    rw [hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have h1 : lam * (κ * d) ≤ lam * v d := mul_le_mul_of_nonneg_left (hv d) hlam
    rw [neg_div, mul_neg, neg_le_neg_iff]
    have : (d : ℝ) * ((a + lam * κ) / t) = (a * d + lam * (κ * d)) / t := by ring
    rw [this]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have hsum : Summable (fun d : ℕ => r ^ d) := summable_geometric_of_lt_one hr0 hr1
  have hS : Summable (fun d : ℕ => Real.exp (-(a * d + lam * v d) / t)) :=
    Summable.of_nonneg_of_le (fun d => (Real.exp_pos _).le) hle hsum
  refine ⟨hS, ?_⟩
  have hpos : 0 < ∑' d : ℕ, Real.exp (-(a * d + lam * v d) / t) :=
    hS.tsum_pos (fun d => (Real.exp_pos _).le) 0 (Real.exp_pos _)
  have htot : ∑' d : ℕ, Real.exp (-(a * d + lam * v d) / t) ≤ (1 - r)⁻¹ := by
    rw [← tsum_geometric_of_lt_one hr0 hr1]
    exact hS.tsum_le_tsum hle hsum
  unfold potential
  rw [← Real.log_inv]
  exact Real.log_le_log hpos (by simpa [hr] using htot)

/-- Tags add in the pressure (the product rule after separation, paper (r:separatephases)): `n` separated factors locked
to the same power, each with local valuations `v i d ≥ κ d`, give the quantum the valuation `Σ_i v i d ≥ n κ d`, so the
local pressure is at most OpenAI's `potential t (a + λ n κ)`: `n` tags are `n` times the chemical potential. -/
theorem local_le_shifted_tags {t a lam κ : ℝ} (ht : 0 < t) (ha : 0 < a) (hlam : 0 ≤ lam) (hκ : 0 ≤ κ) {n : ℕ}
    (v : Fin n → ℕ → ℝ) (hv : ∀ i d, κ * d ≤ v i d) :
    Summable (fun d : ℕ => Real.exp (-(a * d + lam * ∑ i, v i d) / t)) ∧
      Real.log (∑' d : ℕ, Real.exp (-(a * d + lam * ∑ i, v i d) / t)) ≤ potential t (a + lam * (n * κ)) := by
  refine local_le_shifted ht ha hlam (by positivity) (fun d => ∑ i, v i d) (fun d => ?_)
  calc (n : ℝ) * κ * d = ∑ _i : Fin n, κ * d := by simp [Finset.sum_const]; ring
    _ ≤ ∑ i, v i d := Finset.sum_le_sum fun i _ => hv i d

/-- The Boltzmann bound behind the arithmetic side (paper, "Summing over the primes"): if `k` of `ℓ` degrees go to the
output and the net chemical potential `R` per quantum (tags at the band primes minus the archimedean size) must be paid by
the binomial entropy, `k R ≤ log C(ℓ, k)`, then `k/ℓ ≤ e^{1 − R}`. -/
theorem boltzmann_fraction {k l : ℕ} (hk : 0 < k) (hkl : k ≤ l) {R : ℝ}
    (h : (k : ℝ) * R ≤ Real.log (l.choose k)) : (k : ℝ) / l ≤ Real.exp (1 - R) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hk.trans_le hkl
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hcpos : (0 : ℝ) < l.choose k := by exact_mod_cast Nat.choose_pos hkl
  have hch : ((l.choose k : ℕ) : ℝ) ≤ (l : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k l
  have h1 : Real.log (l.choose k) ≤ k * Real.log l - Real.log k.factorial := by
    have := Real.log_le_log hcpos hch
    rwa [Real.log_div (pow_pos hl0 k).ne' hf.ne', Real.log_pow] at this
  have h2 : k * Real.log k - Real.log k.factorial ≤ k := by
    have hfac : (k : ℝ) ^ k / k.factorial ≤ Real.exp k := Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    have := Real.log_le_log (div_pos (pow_pos hk0 k) hf) hfac
    rwa [Real.log_div (pow_pos hk0 k).ne' hf.ne', Real.log_pow, Real.log_exp] at this
  have hR : R ≤ 1 + Real.log l - Real.log k := by
    have h3 : (k : ℝ) * R ≤ k * (1 + Real.log l - Real.log k) := by nlinarith
    exact le_of_mul_le_mul_left h3 hk0
  rw [div_le_iff₀ hl0]
  calc (k : ℝ) = Real.exp (Real.log k) := (Real.exp_log hk0).symm
    _ ≤ Real.exp (1 - R + Real.log l) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp (1 - R) * l := by rw [Real.exp_add, Real.exp_log hl0]

/-! ## The paired rows (OpenAI's separation of a product's phase) -/

/-- The separation identity (paper (r:separatephases)): `−(u − S^a x)(v − S^b yη) + S^{a+b}xyη = −uv + S^a xv + S^b yηu`.
Translating two paired rows `u, v` turns a product's single phase into one phase per factor, which is how OpenAI's tags
add on products. -/
theorem separate_phases {R : Type*} [CommRing R] (u v x y η S : R) (a b : ℕ) :
    -(u - S ^ a * x) * (v - S ^ b * (y * η)) + S ^ (a + b) * (x * (y * η)) =
      -(u * v) + S ^ a * x * v + S ^ b * (y * η) * u := by
  ring

/-- The phases factor accordingly: `e(−(u − S^a x)(v − S^b yη))·e(S^{a+b}xyη) = e(−uv)·e(S^a xv)·e(S^b yηu)` with
`e(z) = exp(πz)`, for any scalar `π` (stated over `ℂ`; the identity is the separation identity under `exp`). -/
theorem separate_exp (π u v x y η S : ℂ) (a b : ℕ) :
    Complex.exp (π * (-(u - S ^ a * x) * (v - S ^ b * (y * η)))) * Complex.exp (π * (S ^ (a + b) * (x * (y * η)))) =
      Complex.exp (π * -(u * v)) * Complex.exp (π * (S ^ a * x * v)) * Complex.exp (π * (S ^ b * (y * η) * u)) := by
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  linear_combination π * separate_phases u v x y η S a b

/-- The paired rows' coefficient `π^r/r!` (`π^{p−1} = −p`, `v_p(p) = 1`) has valuation `r/(p−1) − v_p(r!)`, which is the
base-`p` digit sum over `p − 1` (Legendre, Mathlib's `sub_one_mul_padicValNat_factorial`). This is why the paired rows'
local and geometric pressures differ only by a digit-sum count (Lemma r:pairrows, receipt `2026-12-14_paired_rows`). -/
theorem pair_coeff_valuation (p : ℕ) [hp : Fact p.Prime] (r : ℕ) :
    (r : ℝ) / (p - 1) - padicValNat p r.factorial = ((p.digits r).sum : ℝ) / (p - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hne : (p : ℝ) - 1 ≠ 0 := by linarith
  have h := sub_one_mul_padicValNat_factorial (p := p) r
  have hle : (p.digits r).sum ≤ r := Nat.digit_sum_le p r
  have hc : ((p - 1 : ℕ) : ℝ) * (padicValNat p r.factorial : ℝ) = (r : ℝ) - ((p.digits r).sum : ℝ) := by
    rw [← Nat.cast_sub hle, ← h]
    push_cast
    ring
  rw [Nat.cast_sub hp.out.one_lt.le, Nat.cast_one] at hc
  field_simp
  linarith

end RH.TensorPhysics
