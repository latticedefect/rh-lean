import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Definitions.Def_RH_Thesis_WeilForm
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Is the Lax-Phillips decay margin the Weil form in disguise? (2026-11-02)
Tom: "there has to be something that unlocks here", "go for it".

Question. `rh_iff_LP_decay` (`intake/raw/plans_2026-11-01/scattering/Scattering.lean`, conditional on the open
`laxPhillips_modular_exists`): RH iff every eigenmode of the Lax-Phillips semigroup `Z(t)` of `SL2(Z)\H` decays
at rate `e^{-t/4}`.  A decay rate is a margin of the generator, `Re <Bf,f> <= -1/4 ||f||^2`.  Is the quadratic
form `Q(f) = -Re <Bf,f> - 1/4 ||f||^2` the Weil form, or a different positivity statement?

## Setup (paper; the identification of `K` is Lax-Phillips 1976 plus Beurling-Lax)
* `u_tt = -(Delta - 1/4) u` on `Gamma\H`.  In the cusp, `u = y^{1/2} v(log y, t)` turns the constant term into
  `v_tt = v_rr`: the wave group `U(t)` is TRANSLATION in `r = log y` (the BK throat coordinate `v` of
  `BKModular.lean`; `y -> e^x y` is the geodesic flow `D_x` on the imaginary axis).  `D+-` = data supported in
  `r > a` / `r < -a` and outgoing / incoming; `K = (D+ + D-)^perp`, `Z(t) = P_K U(t)|_K`.
  The throat flow is the FREE part: with a Dirichlet wall at `r = 0` (the Fricke-fixed point `i`, scattering phase
  `-1`) `Z(t)` is nilpotent.  The arithmetic is entirely in the wall phase `phi(1/2 + ik)`, with
  `phi(1/2) = -1` (`tendsto_phi_half`): the modular surface looks like the Dirichlet wall at low energy.
* In the spectral variable, `K` is the model space `H^2(Re w > 0) (-) Theta H^2` for the inner function
  `Theta(w) = phi(1/2 + w)(w - 1/2)/(w + 1/2)` (the factor removes the pole of `phi` at `s = 1`, the constant
  function).  Zeros of `Theta` are `rho/2`; the resonances of `Z` are `mu = -conj(w_j)`, `w_j = rho_j/2`.
  Reproducing kernels `k_j(w) = 1/(w + conj w_j)`, `<k_i,k_j> = 1/(w_j + conj w_i)`, `Z k_j = e^{-conj(w_j) t} k_j`.
  Numerically (`lpmargin_numerics.py` section 3) `|Theta| = |Blaschke product of the first 150 zero pairs|`
  to 2% and the biorthogonal formulas below agree with the finite Blaschke ones to 2%.

## Proved here (`RH.Plans.LPMargin`; every theorem depends on propext, Classical.choice, Quot.sound only)
* `flux_identity`: `2 Re <Bf,f> = -|sum c_i|^2` for `f = sum c_i k_i`: the cusp outflow is RANK ONE (a point
  evaluation).  `margin_eq`.
* `margin_single`: `Q_a(k_j) = (Re w_j - a)/(2 Re w_j)`.  The diagonal of the margin form IS the statement
  `Re w_j >= a` zero by zero (`margin_single_nonneg_iff`); with `a = 1/4` it vanishes exactly on the line.
* `margin_pair_neg`: for every `a > 0` and any two distinct resonances, `k_0 - k_1` has zero flux and `Q_a < 0`
  (`energy_pair_pos`).  The literal margin form is INDEFINITE, whether or not RH holds.
* `margin_line`: for `w_j = 1/4 + i delta_j`, real `c`: `Q_{1/4} = 1/2 sum_{i,j} c_i c_j u_ij^2/(1 + u_ij^2)` with
  `u_ij = 2(delta_i - delta_j)` the difference of ordinates.  The kernel vanishes at `u = 0`: `Q` has NO DIAGONAL,
  while the Weil form of the state `c_j = ghat(gamma_j)` is exactly the diagonal `sum c_j^2`.
* `energy_eq_integral` (observability): `||sum c_i k_i||^2 = int_0^inf |sum c_i e^{-conj(w_i) u}|^2 du`.
* `logDeriv_phi`, `logDeriv_phi_hasSum` (explicit formula, `Re s > 1`):
  `phi'/phi(s) = psi(s - 1/2) - psi(s) - 2 sum Lambda(n)(n - 1) n^{-2s}`; `log pi` cancels.
* `digamma_duplication` and `arch_split`: on the unitary line
  `2 Re psi(1/2 + ir) - 2 log pi = archKernel(r) + archOdd(r) + 2 log 2`: the scattering phase sees the even
  Weil kernel PLUS the odd one; it lives on `Re s' = 1` (`s' = 2s`) where Weil's lives on `Re s' = 1/2`.

## Not proved (straight)
* `laxPhillips_modular_exists` and the identification `K = model space` (classical, not in Mathlib).
* `kappa_j = 1/(2 Re w_j |Theta'(w_j)|) = |Lambda(rho + 1)| / (|b(w_j)| |Lambda'(rho)|)` and its growth
  `>> gamma^{1/3 - eps}` (Weyl bound for `zeta'(rho)`, `|zeta(3/2 + i gamma)| >= zeta(3)/zeta(3/2)`): paper only,
  numerics in `numerics_output.txt`; hence `sup_t e^{t/4}||Z(t)|| = infinity`.
* The explicit formula for `phi'/phi` ON the line (needs `zeta'/zeta` on `Re s = 1`, i.e. the prime number theorem
  level; Mathlib has the series only for `Re > 1`).
* Mean-value (Bohr) identification `W = lim (1/S) int_0^S |W_g|^2`: numerics only.
See `VERDICT.md`.
-/

set_option linter.unusedSectionVars false

namespace RH.Plans.LPMargin

open Complex

section Model

variable {ι : Type*} [Fintype ι]

/-- `⟨k_i, k_j⟩ = 1/(w_j + conj w_i)` for the reproducing kernels `k_i(w) = 1/(w + conj w_i)` of the
Hardy space of the right half-plane. -/
noncomputable def kpair (w : ι → ℂ) (i j : ι) : ℂ := (w j + (starRingEnd ℂ) (w i))⁻¹

/-- `‖Σ c_i k_i‖²`. -/
noncomputable def energy (w c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * kpair w i j

/-- `⟨B f, f⟩` for `f = Σ c_i k_i`, `B k_i = −conj(w_i) k_i`. -/
noncomputable def bpair (w c : ι → ℂ) : ℂ :=
  ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * (-(starRingEnd ℂ) (w i)) * kpair w i j

theorem conj_kpair (w : ι → ℂ) (i j : ι) : (starRingEnd ℂ) (kpair w i j) = kpair w j i := by
  simp [kpair, add_comm]

theorem kpair_mul_self (w : ι → ℂ) (hw : ∀ i, 0 < (w i).re) (i j : ι) :
    (w j + (starRingEnd ℂ) (w i)) * kpair w i j = 1 := by
  have : w j + (starRingEnd ℂ) (w i) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [hw i, hw j]
  simp only [kpair]
  exact mul_inv_cancel₀ this

/-- **The cusp flux is rank one.**  `2 Re⟨Bf,f⟩ = −|Σ c_i|²`. -/
theorem flux_identity (w c : ι → ℂ) (hw : ∀ i, 0 < (w i).re) :
    2 * (bpair w c).re = - Complex.normSq (∑ i, c i) := by
  have h1 : (starRingEnd ℂ) (bpair w c) =
      ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * (-(w j)) * kpair w i j := by
    unfold bpair
    rw [map_sum]
    simp_rw [map_sum, map_mul, map_neg, conj_kpair, Complex.conj_conj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have key : bpair w c + (starRingEnd ℂ) (bpair w c) = -((∑ i, c i) * (starRingEnd ℂ) (∑ i, c i)) := by
    rw [h1]
    unfold bpair
    rw [← Finset.sum_add_distrib]
    have e : ∀ i, (∑ j, c i * (starRingEnd ℂ) (c j) * (-(starRingEnd ℂ) (w i)) * kpair w i j) +
        (∑ j, c i * (starRingEnd ℂ) (c j) * (-(w j)) * kpair w i j) =
        ∑ j, -(c i * (starRingEnd ℂ) (c j)) := by
      intro i
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have := kpair_mul_self w hw i j
      linear_combination (-(c i * (starRingEnd ℂ) (c j))) * this
    rw [Finset.sum_congr rfl (fun i _ => e i)]
    rw [map_sum, Finset.sum_mul_sum]
    simp [Finset.sum_neg_distrib]
  have h2 := congrArg Complex.re key
  have h3 : (bpair w c + (starRingEnd ℂ) (bpair w c)).re = 2 * (bpair w c).re := by
    simp [two_mul]
  rw [h3] at h2
  rw [h2, Complex.neg_re, Complex.mul_conj, Complex.ofReal_re]

/-- The literal margin form `Q_a(f) = −Re⟨Bf,f⟩ − a‖f‖²` on resonance states. -/
noncomputable def margin (a : ℝ) (w c : ι → ℂ) : ℝ := -(bpair w c).re - a * (energy w c).re

theorem margin_eq (a : ℝ) (w c : ι → ℂ) (hw : ∀ i, 0 < (w i).re) :
    margin a w c = (1 / 2) * Complex.normSq (∑ i, c i) - a * (energy w c).re := by
  have := flux_identity w c hw
  unfold margin
  linarith

/-- Zero flux (`Σ c_i = 0`) forces `Q_a = −a‖f‖²`. -/
theorem margin_zero_flux (a : ℝ) (w c : ι → ℂ) (hw : ∀ i, 0 < (w i).re) (hs : ∑ i, c i = 0) :
    margin a w c = -a * (energy w c).re := by
  rw [margin_eq a w c hw, hs]
  simp

theorem kpair_self_re (w : ι → ℂ) (j : ι) (hj : 0 < (w j).re) :
    (kpair w j j).re = 1 / (2 * (w j).re) := by
  have h : w j + (starRingEnd ℂ) (w j) = ((2 * (w j).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  simp only [kpair]
  rw [h, ← Complex.ofReal_inv, Complex.ofReal_re]
  field_simp

/-- **The diagonal of the margin form is RH, zero by zero**: on the single resonance state `k_j`,
`Q_a(k_j) = (Re w_j − a)/(2 Re w_j)`.  With `a = ¼` and `w_j = ρ/2` this vanishes exactly on the line. -/
theorem margin_single [DecidableEq ι] (a : ℝ) (w : ι → ℂ) (hw : ∀ i, 0 < (w i).re) (j : ι) :
    margin a w (Pi.single j 1) = ((w j).re - a) / (2 * (w j).re) := by
  rw [margin_eq a w _ hw]
  have hs : ∑ i, (Pi.single j (1 : ℂ) : ι → ℂ) i = 1 := by simp
  have he : energy w (Pi.single j 1) = kpair w j j := by
    unfold energy
    simp [Pi.single_apply]
  rw [hs, he, kpair_self_re w j (hw j)]
  have := hw j
  field_simp
  simp


theorem kpair_re (w : ι → ℂ) (i j : ι) :
    (kpair w i j).re = ((w j).re + (w i).re) / (((w j).re + (w i).re) ^ 2 + ((w j).im - (w i).im) ^ 2) := by
  simp only [kpair, Complex.inv_re, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  congr 1 <;> ring

theorem pair_ineq (a b d : ℝ) (ha : 0 < a) (hb : 0 < b) (hd : 0 < (a - b) ^ 2 + d ^ 2) :
    2 * ((a + b) / ((a + b) ^ 2 + d ^ 2)) < 1 / (2 * a) + 1 / (2 * b) := by
  have h1 : 0 < (a + b) ^ 2 + d ^ 2 := by positivity
  rw [← mul_div_assoc, div_add_div _ _ (by positivity) (by positivity), div_lt_div_iff₀ h1 (by positivity)]
  nlinarith [mul_pos ha hb, mul_pos (add_pos ha hb) hd]

/-- Two distinct resonance states with `c = (1, −1)` have positive norm. -/
theorem energy_pair_pos (w : Fin 2 → ℂ) (hw : ∀ i, 0 < (w i).re) (hne : w 0 ≠ w 1) :
    0 < (energy w ![1, -1]).re := by
  have e : (energy w ![1, -1]).re =
      (kpair w 0 0).re + (kpair w 1 1).re - (kpair w 0 1).re - (kpair w 1 0).re := by
    simp [energy, Fin.sum_univ_two]
    ring
  have ha := hw 0
  have hb := hw 1
  have k01 := kpair_re w 0 1
  have k10 := kpair_re w 1 0
  have hd : 0 < ((w 0).re - (w 1).re) ^ 2 + ((w 1).im - (w 0).im) ^ 2 := by
    by_contra h
    push Not at h
    have h1 : (w 0).re = (w 1).re := by nlinarith [sq_nonneg ((w 0).re - (w 1).re), sq_nonneg ((w 1).im - (w 0).im)]
    have h2 : (w 1).im = (w 0).im := by nlinarith [sq_nonneg ((w 0).re - (w 1).re), sq_nonneg ((w 1).im - (w 0).im)]
    exact hne (Complex.ext h1 h2.symm)
  have key := pair_ineq (w 0).re (w 1).re ((w 1).im - (w 0).im) ha hb hd
  have e10 : (kpair w 1 0).re = (kpair w 0 1).re := by
    rw [k01, k10]
    have : ((w 0).im - (w 1).im) ^ 2 = ((w 1).im - (w 0).im) ^ 2 := by ring
    rw [this, add_comm (w 0).re (w 1).re]
  rw [e, kpair_self_re w 0 ha, kpair_self_re w 1 hb, e10]
  rw [k01, add_comm (w 1).re (w 0).re] at *
  linarith


theorem margin_single_nonneg_iff [DecidableEq ι] (a : ℝ) (w : ι → ℂ) (hw : ∀ i, 0 < (w i).re) (j : ι) :
    0 ≤ margin a w (Pi.single j 1) ↔ a ≤ (w j).re := by
  rw [margin_single a w hw j]
  have hj := hw j
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    have : (w j).re - a < 0 := by linarith
    have h2 := div_neg_of_neg_of_pos this (show 0 < 2 * (w j).re by positivity)
    linarith
  · intro h
    exact div_nonneg (by linarith) (by positivity)

/-- **The literal margin form is indefinite.**  For every `a > 0`, any two distinct resonance states
`k_0, k_1` give a zero-flux state `k_0 − k_1` with `Q_a < 0`.  No hypothesis on where the `w_i` lie
(beyond `Re > 0`): this is not RH-dependent. -/
theorem margin_pair_neg (a : ℝ) (ha : 0 < a) (w : Fin 2 → ℂ) (hw : ∀ i, 0 < (w i).re)
    (hne : w 0 ≠ w 1) : margin a w ![1, -1] < 0 := by
  have hs : ∑ i, (![1, -1] : Fin 2 → ℂ) i = 0 := by simp [Fin.sum_univ_two]
  rw [margin_zero_flux a w _ hw hs]
  have := energy_pair_pos w hw hne
  nlinarith

/-- **On the unitary-zero line the margin form has no diagonal.**  For resonances `w_j = ¼ + i δ_j`
and real coefficients `c`, with `u_{ij} = 2(δ_i − δ_j)` (the difference of the ordinates `γ`),
`Q_{1/4}(Σ c_j k_j) = ½ Σ_{i,j} c_i c_j u_{ij}²/(1 + u_{ij}²)`.
The kernel vanishes at `u = 0`, so the diagonal `Σ c_j²` (the Weil form) does not occur. -/
theorem margin_line (δ c : ι → ℝ) :
    margin (1 / 4) (fun j => (1 / 4 : ℂ) + (δ j : ℂ) * Complex.I) (fun j => (c j : ℂ)) =
      (1 / 2) * ∑ i, ∑ j, c i * c j * (4 * (δ i - δ j) ^ 2 / (1 + 4 * (δ i - δ j) ^ 2)) := by
  have hw : ∀ i, 0 < ((fun j => (1 / 4 : ℂ) + (δ j : ℂ) * Complex.I) i).re := by
    intro i; simp
  rw [margin_eq _ _ _ hw]
  have hS : Complex.normSq (∑ i, ((c i : ℝ) : ℂ)) = (∑ i, c i) * (∑ i, c i) := by
    rw [← Complex.ofReal_sum, Complex.normSq_ofReal]
  have hE : (energy (fun j => (1 / 4 : ℂ) + (δ j : ℂ) * Complex.I) (fun j => (c j : ℂ))).re =
      ∑ i, ∑ j, c i * c j * ((1 / 2) / ((1 / 2) ^ 2 + (δ j - δ i) ^ 2)) := by
    unfold energy
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul]
    rw [Complex.re_ofReal_mul, kpair_re]
    simp
    left
    ring_nf
  rw [hS, hE, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have h : (1 : ℝ) + 4 * (δ i - δ j) ^ 2 ≠ 0 := by positivity
  have h' : (1 / 2 : ℝ) ^ 2 + (δ j - δ i) ^ 2 ≠ 0 := by positivity
  have e : (δ j - δ i) ^ 2 = (δ i - δ j) ^ 2 := by ring
  rw [e]
  field_simp
  ring


/-- **Observability: the LP energy of a resonance state is the energy of its cusp output signal.**
For `f = Σ c_i k_i` the outgoing signal is `y(u) = Σ_i c_i e^{−conj(w_i) u}` and
`‖f‖² = ∫₀^∞ |y(u)|² du`.  (For `w_j = ¼ + iγ_j/2` the signal is `e^{−u/4} Σ c_j e^{−iγ_j u/2}`: the
Weil explicit-formula trace at the translate `u/2`, times `e^{−u/4}`.) -/
theorem energy_eq_integral (w c : ι → ℂ) (hw : ∀ i, 0 < (w i).re) :
    energy w c = ∫ u in Set.Ioi (0 : ℝ),
      (((‖∑ i, c i * Complex.exp (-(starRingEnd ℂ (w i)) * (u : ℂ))‖ ^ 2 : ℝ)) : ℂ) := by
  have hre : ∀ i j, (-(w j + (starRingEnd ℂ) (w i))).re < 0 := by
    intro i j
    simp
    linarith [hw i, hw j]
  have hint : ∀ i j, MeasureTheory.IntegrableOn
      (fun u : ℝ => c i * (starRingEnd ℂ) (c j) * Complex.exp (-(w j + (starRingEnd ℂ) (w i)) * (u : ℂ)))
      (Set.Ioi 0) := by
    intro i j
    exact (integrableOn_exp_mul_complex_Ioi (hre i j) 0).const_mul _
  have expand : ∀ u : ℝ, (((‖∑ i, c i * Complex.exp (-(starRingEnd ℂ (w i)) * (u : ℂ))‖ ^ 2 : ℝ)) : ℂ) =
      ∑ i, ∑ j, c i * (starRingEnd ℂ) (c j) * Complex.exp (-(w j + (starRingEnd ℂ) (w i)) * (u : ℂ)) := by
    intro u
    rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [map_mul, ← Complex.exp_conj]
    have : (starRingEnd ℂ) (-(starRingEnd ℂ) (w j) * (u : ℂ)) = -w j * (u : ℂ) := by
      simp
    rw [this, mul_mul_mul_comm, ← Complex.exp_add]
    congr 2
    ring
  simp_rw [expand]
  rw [MeasureTheory.integral_finsetSum _ (fun i _ => MeasureTheory.integrable_finsetSum _ (fun j _ => hint i j))]
  unfold energy kpair
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [MeasureTheory.integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [MeasureTheory.integral_const_mul, integral_exp_mul_complex_Ioi (hre i j)]
  simp
  left
  have : (-(starRingEnd ℂ) (w i) + -w j) = -(w j + (starRingEnd ℂ) (w i)) := by ring
  rw [this, neg_div_neg_eq, one_div]

end Model


/-! ## The scattering coefficient and its logarithmic derivative -/

section PhiLogDeriv

open ArithmeticFunction Real

/-- The scattering coefficient `φ(s) = Λ(2s−1)/Λ(2s)` (same definition as `Scattering.lean`). -/
noncomputable def phi (s : ℂ) : ℂ := completedRiemannZeta (2 * s - 1) / completedRiemannZeta (2 * s)

/-- Derivative of `Γℝ` on `Re s > 0` (copied from `BKHeisenberg.lean`). -/
theorem hasDerivAt_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    HasDerivAt Complex.Gammaℝ
      (Complex.Gammaℝ s * (-(Real.log π : ℂ) / 2 + Complex.digamma (s / 2) / 2)) s := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have h1 : HasDerivAt (fun s : ℂ => (π : ℂ) ^ (-s / 2))
      ((π : ℂ) ^ (-s / 2) * Complex.log π * (-1 / 2)) s := by
    have : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    exact this.const_cpow (Or.inl hpi)
  have hne : ∀ m : ℕ, s / 2 ≠ -m := by
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have h2 : HasDerivAt (fun s : ℂ => Complex.Gamma (s / 2))
      (Complex.digamma (s / 2) * Complex.Gamma (s / 2) * (1 / 2)) s := by
    have hd : HasDerivAt Complex.Gamma (deriv Complex.Gamma (s / 2)) (s / 2) :=
      (Complex.differentiableAt_Gamma _ hne).hasDerivAt
    have hc : HasDerivAt (fun s : ℂ => s / 2) (1 / 2) s := by
      simpa using (hasDerivAt_id s).div_const 2
    have := hd.comp s hc
    have e : deriv Complex.Gamma (s / 2) = Complex.digamma (s / 2) * Complex.Gamma (s / 2) := by
      rw [Complex.digamma_def, logDeriv_apply]
      have := Complex.Gamma_ne_zero hne
      field_simp
    rw [e] at this
    exact this
  have := h1.mul h2
  refine this.congr_deriv ?_
  rw [Complex.Gammaℝ_def, Complex.ofReal_log pi_pos.le]
  ring

theorem Lambda_eq {z : ℂ} (hz : 0 < z.re) :
    completedRiemannZeta z = Complex.Gammaℝ z * riemannZeta z := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  rw [riemannZeta_def_of_ne_zero hz0]
  have := Complex.Gammaℝ_ne_zero_of_re_pos hz
  field_simp

/-- `Λ'/Λ (z) = −(log π)/2 + ψ(z/2)/2 − Σ Λ(n) n^{−z}` for `Re z > 1`. -/
theorem logDeriv_Lambda {z : ℂ} (hz : 1 < z.re) :
    logDeriv completedRiemannZeta z =
      -(Real.log π : ℂ) / 2 + Complex.digamma (z / 2) / 2 - LSeries (fun n => (Λ n : ℂ)) z := by
  have hz0 : 0 < z.re := by linarith
  have hev : completedRiemannZeta =ᶠ[nhds z] fun u => Complex.Gammaℝ u * riemannZeta u := by
    have : ∀ᶠ u in nhds z, 0 < u.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz0
    filter_upwards [this] with u hu using Lambda_eq hu
  rw [(logDeriv_congr_nhds hev).eq_of_nhds]
  have hG := (hasDerivAt_Gammaℝ hz0)
  have hGne := Complex.Gammaℝ_ne_zero_of_re_pos hz0
  have hz1 : z ≠ 1 := by
    intro h; rw [h] at hz; simp at hz
  have hZne : riemannZeta z ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hz
  rw [logDeriv_mul z hGne hZne hG.differentiableAt (differentiableAt_riemannZeta hz1)]
  have h1 : logDeriv Complex.Gammaℝ z =
      -(Real.log π : ℂ) / 2 + Complex.digamma (z / 2) / 2 := by
    rw [logDeriv_apply, hG.deriv]
    field_simp
  have h2 : logDeriv riemannZeta z = - LSeries (fun n => (Λ n : ℂ)) z := by
    rw [logDeriv_apply, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz]
    field_simp
  rw [h1, h2]
  ring

theorem Lambda_ne_zero_of_one_lt {z : ℂ} (hz : 1 < z.re) : completedRiemannZeta z ≠ 0 := by
  rw [Lambda_eq (by linarith)]
  exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
    (riemannZeta_ne_zero_of_one_lt_re hz)

theorem differentiableAt_Lambda_of_one_lt {z : ℂ} (hz : 1 < z.re) :
    DifferentiableAt ℂ completedRiemannZeta z := by
  refine differentiableAt_completedZeta ?_ ?_
  · intro h; rw [h] at hz; norm_num at hz
  · intro h; rw [h] at hz; norm_num at hz

/-- **The explicit formula for `φ′/φ` (convergent region).**  For `Re s > 1`,
`φ′/φ (s) = ψ(s − ½) − ψ(s) − 2 (Σ Λ(n) n^{1−2s} − Σ Λ(n) n^{−2s})`.
The archimedean part is `ψ(s−½) − ψ(s)` (from `Γℝ(2s−1)/Γℝ(2s) = √π Γ(s−½)/Γ(s)`); the prime part is
`−2 Σ Λ(n)(n − 1) n^{−2s}`; the `log π` terms cancel. -/
theorem logDeriv_phi {s : ℂ} (hs : 1 < s.re) :
    logDeriv phi s = Complex.digamma (s - 1 / 2) - Complex.digamma s
      - 2 * (LSeries (fun n => (Λ n : ℂ)) (2 * s - 1) - LSeries (fun n => (Λ n : ℂ)) (2 * s)) := by
  have h1 : 1 < (2 * s - 1).re := by simp; linarith
  have h2 : 1 < (2 * s).re := by simp; linarith
  have hg1 : DifferentiableAt ℂ (fun s : ℂ => 2 * s - 1) s := by fun_prop
  have hg2 : DifferentiableAt ℂ (fun s : ℂ => 2 * s) s := by fun_prop
  have hd1 : deriv (fun s : ℂ => 2 * s - 1) s = 2 := by
    have : HasDerivAt (fun s : ℂ => 2 * s - 1) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).sub_const 1
    exact this.deriv
  have hd2 : deriv (fun s : ℂ => 2 * s) s = 2 := by
    have : HasDerivAt (fun s : ℂ => 2 * s) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2)
    exact this.deriv
  have c1 := logDeriv_comp (f := completedRiemannZeta) (g := fun s : ℂ => 2 * s - 1) (x := s)
    (differentiableAt_Lambda_of_one_lt h1) hg1
  have c2 := logDeriv_comp (f := completedRiemannZeta) (g := fun s : ℂ => 2 * s) (x := s)
    (differentiableAt_Lambda_of_one_lt h2) hg2
  rw [hd1] at c1
  rw [hd2] at c2
  have hdiv : logDeriv phi s = logDeriv (fun s : ℂ => completedRiemannZeta (2 * s - 1)) s -
      logDeriv (fun s : ℂ => completedRiemannZeta (2 * s)) s :=
    logDeriv_div s (Lambda_ne_zero_of_one_lt h1) (Lambda_ne_zero_of_one_lt h2)
      ((differentiableAt_Lambda_of_one_lt h1).comp s hg1)
      ((differentiableAt_Lambda_of_one_lt h2).comp s hg2)
  rw [hdiv]
  have e1 : logDeriv (fun s : ℂ => completedRiemannZeta (2 * s - 1)) s =
      logDeriv completedRiemannZeta (2 * s - 1) * 2 := c1
  have e2 : logDeriv (fun s : ℂ => completedRiemannZeta (2 * s)) s =
      logDeriv completedRiemannZeta (2 * s) * 2 := c2
  rw [e1, e2, logDeriv_Lambda h1, logDeriv_Lambda h2]
  have q1 : (2 * s - 1) / 2 = s - 1 / 2 := by ring
  have q2 : (2 * s) / 2 = s := by ring
  rw [q1, q2]
  ring

/-- The same, as a convergent series: for `Re s > 1`,
`Σ_n Λ(n)(n − 1) n^{−2s}` has sum `(ψ(s−½) − ψ(s) − φ′/φ(s))/2`. -/
theorem logDeriv_phi_hasSum {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ => (Λ n : ℂ) * ((n : ℂ) - 1) / (n : ℂ) ^ (2 * s))
      ((Complex.digamma (s - 1 / 2) - Complex.digamma s - logDeriv phi s) / 2) := by
  have h1 : 1 < (2 * s - 1).re := by simp; linarith
  have h2 : 1 < (2 * s).re := by simp; linarith
  have a1 := (LSeriesSummable_vonMangoldt h1).LSeriesHasSum
  have a2 := (LSeriesSummable_vonMangoldt h2).LSeriesHasSum
  have a := a1.sub a2
  have e : (Complex.digamma (s - 1 / 2) - Complex.digamma s - logDeriv phi s) / 2 =
      LSeries (fun n => (Λ n : ℂ)) (2 * s - 1) - LSeries (fun n => (Λ n : ℂ)) (2 * s) := by
    rw [logDeriv_phi hs]; ring
  rw [e]
  refine a.congr_fun (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [LSeries.term, Nat.pos_iff_ne_zero.mp hn, if_false]
    have hp : (n : ℂ) ^ (2 * s) = (n : ℂ) ^ (2 * s - 1) * n := by
      conv_lhs => rw [show (2 * s : ℂ) = (2 * s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hn0, Complex.cpow_one]
    have hq : (n : ℂ) ^ (2 * s - 1) ≠ 0 := fun h => hn0 ((Complex.cpow_eq_zero_iff _ _).mp h).1
    rw [hp]
    field_simp

end PhiLogDeriv


/-! ## The archimedean part of `φ′/φ` on the unitary line: even + odd Heisenberg kernels -/

section Arch

open Real

theorem hasDerivAt_two_cpow (z : ℂ) :
    HasDerivAt (fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s))
      ((2 : ℂ) ^ (1 - 2 * z) * Complex.log 2 * (-2)) z := by
  have h : HasDerivAt (fun s : ℂ => 1 - 2 * s) (-2) z := by
    simpa using ((hasDerivAt_id z).const_mul 2).const_sub 1
  exact h.const_cpow (Or.inl (by norm_num))

theorem Gamma_ne_zero_of_re_pos' {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos hz

/-- **Legendre duplication for `ψ`**: `ψ(2z) = ½ψ(z) + ½ψ(z + ½) + log 2` for `Re z > 0`. -/
theorem digamma_duplication {z : ℂ} (hz : 0 < z.re) :
    Complex.digamma (2 * z) =
      Complex.digamma z / 2 + Complex.digamma (z + 1 / 2) / 2 + (Real.log 2 : ℂ) := by
  have hz2 : 0 < (z + 1 / 2).re := by simp; linarith
  have hz3 : 0 < (2 * z).re := by simp; linarith
  have hne : ∀ w : ℂ, 0 < w.re → ∀ m : ℕ, w ≠ -m := by
    intro w hw m h
    have := congrArg Complex.re h
    simp at this
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hfun : (fun s : ℂ => Complex.Gamma s * Complex.Gamma (s + 1 / 2)) =
      fun s => ((2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt π : ℝ) : ℂ)) * Complex.Gamma (2 * s) := by
    funext s
    rw [Complex.Gamma_mul_Gamma_add_half s]
    ring
  have key : logDeriv (fun s : ℂ => Complex.Gamma s * Complex.Gamma (s + 1 / 2)) z =
      logDeriv (fun s : ℂ => ((2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt π : ℝ) : ℂ)) * Complex.Gamma (2 * s)) z :=
    congrArg (fun f => logDeriv f z) hfun
  have dG := Complex.differentiableAt_Gamma z (hne z hz)
  have dG2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s + 1 / 2)) z := by
    have := Complex.differentiableAt_Gamma (z + 1 / 2) (hne _ hz2)
    exact this.comp z (by fun_prop)
  have dG3 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (2 * s)) z := by
    have := Complex.differentiableAt_Gamma (2 * z) (hne _ hz3)
    exact this.comp z (by fun_prop)
  have dP : DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt π : ℝ) : ℂ)) z :=
    ((hasDerivAt_two_cpow z).differentiableAt).mul_const _
  have g1 := Gamma_ne_zero_of_re_pos' hz
  have g2 := Gamma_ne_zero_of_re_pos' hz2
  have g3 := Gamma_ne_zero_of_re_pos' hz3
  have g4 : ((Real.sqrt π : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr pi_pos).ne'
  have p2 : (2 : ℂ) ^ (1 - 2 * z) ≠ 0 := by
    intro h
    have := (Complex.cpow_eq_zero_iff _ _).mp h
    norm_num at this
  have m1 := logDeriv_mul (f := fun s : ℂ => Complex.Gamma s)
    (g := fun s : ℂ => Complex.Gamma (s + 1 / 2)) z g1 g2 dG dG2
  have m2 := logDeriv_mul (f := fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s) * ((Real.sqrt π : ℝ) : ℂ))
    (g := fun s : ℂ => Complex.Gamma (2 * s)) z (mul_ne_zero p2 g4) g3 dP dG3
  have m3 := logDeriv_mul_const (f := fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s)) z _ g4
  rw [m1, m2, m3] at key
  have l1 : logDeriv (fun s : ℂ => Complex.Gamma (s + 1 / 2)) z = Complex.digamma (z + 1 / 2) := by
    have := logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => s + 1 / 2) (x := z)
      (Complex.differentiableAt_Gamma _ (hne _ hz2)) (by fun_prop)
    have h' : (Complex.Gamma ∘ fun s : ℂ => s + 1 / 2) = fun s : ℂ => Complex.Gamma (s + 1 / 2) := rfl
    rw [h'] at this
    rw [this, Complex.digamma_def]
    simp
  have l2 : logDeriv (fun s : ℂ => Complex.Gamma (2 * s)) z = Complex.digamma (2 * z) * 2 := by
    have := logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => 2 * s) (x := z)
      (Complex.differentiableAt_Gamma _ (hne _ hz3)) (by fun_prop)
    have hd : deriv (fun s : ℂ => 2 * s) z = 2 := by
      simpa using ((hasDerivAt_id z).const_mul 2).deriv
    have h' : (Complex.Gamma ∘ fun s : ℂ => 2 * s) = fun s : ℂ => Complex.Gamma (2 * s) := rfl
    rw [h', hd] at this
    rw [this, Complex.digamma_def]
  have l3 : logDeriv (fun s : ℂ => (2 : ℂ) ^ (1 - 2 * s)) z = Complex.log 2 * (-2) := by
    rw [logDeriv_apply, (hasDerivAt_two_cpow z).deriv]
    field_simp
  have hl : Complex.log 2 = (Real.log 2 : ℂ) := by
    rw [Complex.ofReal_log (by norm_num)]; simp
  have kd : logDeriv (fun s : ℂ => Complex.Gamma s) z = Complex.digamma z := rfl
  rw [kd, l1, l2, l3, hl] at key
  linear_combination (-1 / 2 : ℂ) * key


/-- The archimedean kernel of the odd sector (`Γℝ(s+1)`): `Re ψ(¾ + iτ/2) − log π`. -/
noncomputable def archOdd (τ : ℝ) : ℝ :=
  (Complex.digamma (3 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log π

/-- **The archimedean part of `−φ′/φ` on the unitary line is even + odd Heisenberg kernel + `2 log 2`.**
`2 Re ψ(½ + ir) − 2 log π = k_even(r) + k_odd(r) + 2 log 2`, where `k_even = RH.Thesis.archKernel`
(Weil's kernel for `Γℝ(½+it)`) and `k_odd` is the same for `Γℝ(3/2+it)`.  So the scattering
phase sees BOTH parities (the full `ℤ²` lattice, `Λ(2s)` rather than `Λ(s)`). -/
theorem arch_split (r : ℝ) :
    2 * (Complex.digamma (1 / 2 + (r : ℂ) * Complex.I)).re - 2 * Real.log π =
      RH.Thesis.archKernel r + archOdd r + 2 * Real.log 2 := by
  have hz : 0 < (1 / 4 + (r : ℂ) / 2 * Complex.I).re := by simp
  have h := digamma_duplication hz
  have e1 : 2 * (1 / 4 + (r : ℂ) / 2 * Complex.I) = 1 / 2 + (r : ℂ) * Complex.I := by ring
  have e2 : (1 / 4 + (r : ℂ) / 2 * Complex.I) + 1 / 2 = 3 / 4 + (r : ℂ) / 2 * Complex.I := by ring
  rw [e1, e2] at h
  have h' := congrArg Complex.re h
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re] at h'
  unfold RH.Thesis.archKernel archOdd
  linarith

end Arch

end RH.Plans.LPMargin
