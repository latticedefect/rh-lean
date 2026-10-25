import RHClose.GoldenPackingLogShift
import RHClose.PolyaKernelComparisonObstruction
import RHClose.PolyaMovingPrime
import RHClose.PolyaLevyEnergyLimit
import RHClose.PolyaPrimeEnergyLimit

/-!
# GoldenHorizonRelativeKernel -- all lower shells measured from the endpoint

For a terminal level `P`, the lower arithmetic shell `n < P` is placed at the
horizon-relative logarithmic distance

`u(P,n) = log(P/n)`.

Weighting its Pólya jump by

`(vonMangoldt n / n) * exp(-u/2) / (1 - exp(-2u))`

is exactly the pullback of the archimedean Pólya kernel along `n/P = exp(-u)`.
In particular, the denominator becomes `1 - (n/P)^2`; it is strictly positive
for every nonterminal shell.  This is a finite, nonnegative quadratic form.

This file proves the exact finite algebra and positivity, reuses the existing
prime-number-theorem bridge for compact tapered profiles, passes that limit to
every cofinal natural endpoint family, and identifies the untapered positive
kernel integral with the existing full weighted Lévy energy.  It does not
derive the radial weight from microscopic Kerr geometry, prove the endpoint
one-eighth variance decomposition, or prove RH.
-/

namespace RHClose.GoldenHorizonRelativeKernel

open MeasureTheory Filter
open scoped ArithmeticFunction BigOperators
open RHClose.WeightedJumpIdentity RHClose.WeightedWeilIdentity
open RiemannHypothesis.PolyaKernel
open RHClose.PolyaKernelComparisonObstruction
open RHClose.PolyaMovingWeight RHClose.PolyaMovingPrime
open RHClose.PolyaLevyEnergyLimit
open RHClose.PolyaPrimeEnergyLimit

noncomputable section

/-- Logarithmic distance of the lower shell `n` from the terminal horizon
`P`. -/
def horizonDistance (P n : ℕ) : ℝ :=
  Real.log ((P : ℝ) / (n : ℝ))

/-- The exact horizon-relative radial weight. -/
def horizonRelativeWeight (P n : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt n / (n : ℝ)) *
    candidateKernel (horizonDistance P n)

/-- One horizon-relative radial contribution to the Pólya jump form. -/
def horizonRelativeRadialTerm (P n : ℕ) (f : ℝ → ℝ) : ℝ :=
  horizonRelativeWeight P n * weightedJump Phi f (horizonDistance P n)

/-- The complete nonterminal radial form below the terminal horizon `P`. -/
def horizonRelativeRadialEnergyTo (P : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 P, horizonRelativeRadialTerm P n f

/-- A compact taper applied to the quotient that remains after the
archimedean numerator `exp(-u/2)` is supplied by the moving shell measure. -/
def taperedHorizonJumpProfile (chi f : ℝ → ℝ) (u : ℝ) : ℝ :=
  chi u * weightedJump Phi f u / (1 - Real.exp (-2 * u))

/-- The literal finite moving-shell energy before passing to the PNT limit.
The two square-root factors are respectively the terminal-horizon scale and
the lower-shell scale. -/
def compactHorizonRadialEnergy (R : ℝ) (F : ℝ → ℝ) (w : ℝ) : ℝ :=
  Real.exp (-w / 2) *
    ∑ n ∈ Finset.Ioc ⌊Real.exp (w - R)⌋₊ ⌊Real.exp (w + R)⌋₊,
      (Real.exp (-Real.log (n : ℝ) / 2) * F (w - Real.log (n : ℝ))) *
        ArithmeticFunction.vonMangoldt n

/-- The same compact energy written directly on the finite `Q -> P` packing:
each lower shell is read at its distance from the terminal horizon. -/
def compactHorizonPackingEnergy (R : ℝ) (P : ℕ)
    (chi f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc ⌊Real.exp (Real.log (P : ℝ) - R)⌋₊
      ⌊Real.exp (Real.log (P : ℝ) + R)⌋₊,
    chi (horizonDistance P n) * horizonRelativeRadialTerm P n f

/-- The literal lower-shell part of the compact packing.  The filter enforces
`n < P`, so this is exactly the finite `Q -> P` walk with the singular endpoint
removed. -/
def compactLowerHorizonPackingEnergy (R : ℝ) (P : ℕ)
    (chi f : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ioc ⌊Real.exp (Real.log (P : ℝ) - R)⌋₊
      ⌊Real.exp (Real.log (P : ℝ) + R)⌋₊).filter (fun n => n < P),
    chi (horizonDistance P n) * horizonRelativeRadialTerm P n f

/-- The finite candidate complete energy: the already verified arithmetic
diagonal through `P`, plus the genuinely horizon-relative lower-shell form. -/
def compactGoldenPackingTotalEnergy (R : ℝ) (P : ℕ)
    (chi f : ℝ → ℝ) : ℝ :=
  fullWeightedPrimeEnergyTo P f +
    compactLowerHorizonPackingEnergy R P chi f

theorem horizonDistance_pos {P n : ℕ} (hn : 0 < n) (hnP : n < P) :
    0 < horizonDistance P n := by
  unfold horizonDistance
  apply Real.log_pos
  exact one_lt_div (by exact_mod_cast hn) |>.2 (by exact_mod_cast hnP)

/-- The exponential radial coordinate is exactly the shell ratio. -/
theorem exp_neg_horizonDistance {P n : ℕ} (hn : 0 < n) (hnP : n < P) :
    Real.exp (-horizonDistance P n) = (n : ℝ) / (P : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hPR : (0 : ℝ) < P := by exact_mod_cast (lt_trans hn hnP)
  unfold horizonDistance
  rw [Real.exp_neg, Real.exp_log (div_pos hPR hnR)]
  field_simp

/-- Consequently the denominator of the Pólya kernel is the finite radial
factor `1 - (n/P)^2`. -/
theorem exp_neg_two_horizonDistance {P n : ℕ} (hn : 0 < n) (hnP : n < P) :
    Real.exp (-2 * horizonDistance P n) = ((n : ℝ) / (P : ℝ)) ^ 2 := by
  rw [show -2 * horizonDistance P n =
      -horizonDistance P n + -horizonDistance P n by ring,
    Real.exp_add, exp_neg_horizonDistance hn hnP]
  ring

/-- The numerator of the Pólya kernel is the inverse square root of the
horizon ratio `P/n`. -/
theorem exp_neg_half_horizonDistance {P n : ℕ} (hn : 0 < n) (hnP : n < P) :
    Real.exp (-horizonDistance P n / 2) =
      1 / Real.sqrt ((P : ℝ) / (n : ℝ)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hPR : (0 : ℝ) < P := by exact_mod_cast (lt_trans hn hnP)
  unfold horizonDistance
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hPR hnR),
    eq_div_iff (Real.exp_ne_zero _), ← Real.exp_add]
  ring_nf
  simp

/-- Exact finite pullback of the archimedean Pólya kernel. -/
theorem candidateKernel_horizonDistance {P n : ℕ} (hn : 0 < n)
    (hnP : n < P) :
    candidateKernel (horizonDistance P n) =
      (1 / Real.sqrt ((P : ℝ) / (n : ℝ))) /
        (1 - ((n : ℝ) / (P : ℝ)) ^ 2) := by
  rw [candidateKernel, exp_neg_half_horizonDistance hn hnP,
    exp_neg_two_horizonDistance hn hnP]

/-- The radial denominator is strictly positive off the terminal shell. -/
theorem horizonDenominator_pos {P n : ℕ} (hn : 0 < n) (hnP : n < P) :
    0 < 1 - ((n : ℝ) / (P : ℝ)) ^ 2 := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast (lt_trans hn hnP)
  have hratio_nonneg : 0 ≤ (n : ℝ) / (P : ℝ) :=
    div_nonneg (by positivity) hPR.le
  have hratio_lt : (n : ℝ) / (P : ℝ) < 1 :=
    (div_lt_one hPR).2 (by exact_mod_cast hnP)
  nlinarith

theorem candidateKernel_horizonDistance_pos {P n : ℕ} (hn : 0 < n)
    (hnP : n < P) :
    0 < candidateKernel (horizonDistance P n) := by
  rw [candidateKernel_horizonDistance hn hnP]
  exact div_pos (div_pos zero_lt_one (Real.sqrt_pos.2
    (div_pos (by exact_mod_cast (lt_trans hn hnP)) (by exact_mod_cast hn))))
    (horizonDenominator_pos hn hnP)

/-- On the positive radial half-line, the closed horizon kernel is exactly
the geometric series used by the existing full weighted Lévy energy. -/
theorem candidateKernel_eq_tsum (u : ℝ) (hu : 0 < u) :
    candidateKernel u =
      ∑' k : ℕ, Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) := by
  have hr0 : 0 ≤ Real.exp (-2 * u) := (Real.exp_pos _).le
  have hr1 : Real.exp (-2 * u) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  calc
    candidateKernel u =
        Real.exp (-u / 2) * (1 - Real.exp (-2 * u))⁻¹ := by
          unfold candidateKernel
          rw [div_eq_mul_inv]
    _ = Real.exp (-u / 2) * ∑' k : ℕ, Real.exp (-2 * u) ^ k := by
          rw [tsum_geometric_of_lt_one hr0 hr1]
    _ = ∑' k : ℕ, Real.exp (-u / 2) * Real.exp (-2 * u) ^ k := by
          rw [tsum_mul_left]
    _ = ∑' k : ℕ, Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) := by
          congr 1
          funext k
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring

theorem horizonRelativeWeight_nonneg {P n : ℕ} (hn : 0 < n)
    (hnP : n < P) :
    0 ≤ horizonRelativeWeight P n := by
  unfold horizonRelativeWeight
  exact mul_nonneg
    (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity))
    (candidateKernel_horizonDistance_pos hn hnP).le

theorem horizonRelativeRadialTerm_nonneg {P n : ℕ} (f : ℝ → ℝ)
    (hn : 0 < n) (hnP : n < P) :
    0 ≤ horizonRelativeRadialTerm P n f := by
  unfold horizonRelativeRadialTerm
  exact mul_nonneg (horizonRelativeWeight_nonneg hn hnP)
    (weightedJump_nonneg Phi f RHClose.PhiPositivity.phiNonneg_holds _)

theorem horizonRelativeRadialEnergyTo_nonneg (P : ℕ) (f : ℝ → ℝ) :
    0 ≤ horizonRelativeRadialEnergyTo P f := by
  unfold horizonRelativeRadialEnergyTo
  apply Finset.sum_nonneg
  intro n hnmem
  have hnIco := Finset.mem_Ico.mp hnmem
  exact horizonRelativeRadialTerm_nonneg f (by omega) hnIco.2

theorem compactLowerHorizonPackingEnergy_nonneg
    (R : ℝ) (P : ℕ) (chi f : ℝ → ℝ)
    (hchi : ∀ u, 0 ≤ chi u) :
    0 ≤ compactLowerHorizonPackingEnergy R P chi f := by
  unfold compactLowerHorizonPackingEnergy
  apply Finset.sum_nonneg
  intro n hnmem
  have hnfilter := Finset.mem_filter.mp hnmem
  have hnpos : 0 < n := by
    have hnlo := (Finset.mem_Ioc.mp hnfilter.1).1
    omega
  exact mul_nonneg (hchi _) (horizonRelativeRadialTerm_nonneg f hnpos hnfilter.2)

theorem compactGoldenPackingTotalEnergy_nonneg
    (R : ℝ) (P : ℕ) (chi f : ℝ → ℝ)
    (hchi : ∀ u, 0 ≤ chi u) :
    0 ≤ compactGoldenPackingTotalEnergy R P chi f := by
  unfold compactGoldenPackingTotalEnergy fullWeightedPrimeEnergyTo
  exact add_nonneg
    (Finset.sum_nonneg fun k _ => fullWeightedPrimeTerm_nonneg f k)
    (compactLowerHorizonPackingEnergy_nonneg R P chi f hchi)

/-- The moving-shell summand at `w = log P` is exactly the tapered radial
term on the `n -> P` packing. -/
theorem movingShellSummand_eq_taperedHorizonTerm
    {P n : ℕ} (hP : 0 < P) (hn : 0 < n) (chi f : ℝ → ℝ) :
    Real.exp (-Real.log (P : ℝ) / 2) *
        ((Real.exp (-Real.log (n : ℝ) / 2) *
            taperedHorizonJumpProfile chi f
              (Real.log (P : ℝ) - Real.log (n : ℝ))) *
          ArithmeticFunction.vonMangoldt n) =
      chi (horizonDistance P n) * horizonRelativeRadialTerm P n f := by
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hdist : Real.log (P : ℝ) - Real.log (n : ℝ) =
      horizonDistance P n := by
    rw [horizonDistance, Real.log_div hPR.ne' hnR.ne']
  have hscale :
      Real.exp (-Real.log (P : ℝ) / 2) *
          Real.exp (-Real.log (n : ℝ) / 2) =
        (1 / (n : ℝ)) * Real.exp (-horizonDistance P n / 2) := by
    rw [horizonDistance, Real.log_div hPR.ne' hnR.ne']
    have hinv : 1 / (n : ℝ) = Real.exp (-Real.log (n : ℝ)) := by
      rw [Real.exp_neg, Real.exp_log hnR]
      simp [div_eq_mul_inv]
    rw [hinv, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hdist]
  unfold taperedHorizonJumpProfile horizonRelativeRadialTerm
    horizonRelativeWeight candidateKernel
  calc
    Real.exp (-Real.log (P : ℝ) / 2) *
          ((Real.exp (-Real.log (n : ℝ) / 2) *
            (chi (horizonDistance P n) * weightedJump Phi f (horizonDistance P n) /
              (1 - Real.exp (-2 * horizonDistance P n)))) *
        ArithmeticFunction.vonMangoldt n) =
        (Real.exp (-Real.log (P : ℝ) / 2) *
          Real.exp (-Real.log (n : ℝ) / 2)) *
          (chi (horizonDistance P n) * weightedJump Phi f (horizonDistance P n) /
            (1 - Real.exp (-2 * horizonDistance P n))) *
          ArithmeticFunction.vonMangoldt n := by ring
    _ = ((1 / (n : ℝ)) * Real.exp (-horizonDistance P n / 2)) *
          (chi (horizonDistance P n) * weightedJump Phi f (horizonDistance P n) /
            (1 - Real.exp (-2 * horizonDistance P n))) *
          ArithmeticFunction.vonMangoldt n := by rw [hscale]
    _ = chi (horizonDistance P n) *
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) *
            (Real.exp (-horizonDistance P n / 2) /
              (1 - Real.exp (-2 * horizonDistance P n))) *
            weightedJump Phi f (horizonDistance P n)) := by ring

/-- Exact identification of the explicit compact `Q -> P` radial packing
with the moving-prime form at the logarithmic height of its endpoint. -/
theorem compactHorizonRadialEnergy_log_eq_packing
    {P : ℕ} (hP : 0 < P) (R : ℝ) (chi f : ℝ → ℝ) :
    compactHorizonRadialEnergy R (taperedHorizonJumpProfile chi f)
        (Real.log (P : ℝ)) =
      compactHorizonPackingEnergy R P chi f := by
  unfold compactHorizonRadialEnergy compactHorizonPackingEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hnmem
  have hnpos : 0 < n := by
    have := (Finset.mem_Ioc.mp hnmem).1
    omega
  exact movingShellSummand_eq_taperedHorizonTerm hP hnpos chi f

/-- A taper vanishing on the nonpositive radial half-line deletes every shell
at or beyond the terminal horizon.  Thus the moving sum becomes literally the
lower-shell `Q < P` packing. -/
theorem compactHorizonPackingEnergy_eq_lower_of_nonpos_zero
    {P : ℕ} (hP : 0 < P) (R : ℝ) (chi f : ℝ → ℝ)
    (hchi : ∀ u, u ≤ 0 → chi u = 0) :
    compactHorizonPackingEnergy R P chi f =
      compactLowerHorizonPackingEnergy R P chi f := by
  classical
  unfold compactHorizonPackingEnergy compactLowerHorizonPackingEnergy
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro n hnmem hnfilter
  have hnpos : 0 < n := by
    have hnlo := (Finset.mem_Ioc.mp hnmem).1
    omega
  have hPn : P ≤ n := by
    simpa only [Finset.mem_filter, hnmem, true_and, not_lt] using hnfilter
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hnR : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hdist : horizonDistance P n ≤ 0 := by
    unfold horizonDistance
    apply Real.log_nonpos (div_nonneg hPR.le hnR.le)
    exact (div_le_one hnR).2 (by exact_mod_cast hPn)
  rw [hchi _ hdist, zero_mul]

/-- The literal compact horizon-shell sum is exactly the already verified
moving-prime sum. -/
theorem compactHorizonRadialEnergy_eq_movingPrimeSum
    (R : ℝ) (F : ℝ → ℝ) (w : ℝ) :
    compactHorizonRadialEnergy R F w = movingPrimeSum R F w := by
  unfold compactHorizonRadialEnergy movingPrimeSum
  congr 1
  apply Finset.sum_congr rfl
  intro n hnmem
  have hnpos : 0 < n := by
    have := (Finset.mem_Ioc.mp hnmem).1
    omega
  rw [movingWeight_of_pos w F (by exact_mod_cast hnpos)]

/-- Multiplying the tapered quotient by the moving shell numerator gives the
Pólya kernel pointwise, with no fitted constant. -/
theorem exp_mul_taperedHorizonJumpProfile
    (chi f : ℝ → ℝ) (u : ℝ) :
    Real.exp (-u / 2) * taperedHorizonJumpProfile chi f u =
      chi u * (candidateKernel u * weightedJump Phi f u) := by
  unfold taperedHorizonJumpProfile candidateKernel
  ring

/-- Hence the moving-shell pole moment is exactly the compact tapered
archimedean Pólya energy. -/
theorem compactPoleMoment_taperedHorizonJumpProfile
    (R : ℝ) (chi f : ℝ → ℝ) :
    compactPoleMoment R (taperedHorizonJumpProfile chi f) =
      ∫ u in Set.Ioc (-R) R,
        chi u * (candidateKernel u * weightedJump Phi f u) := by
  unfold compactPoleMoment
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
  intro u _
  exact exp_mul_taperedHorizonJumpProfile chi f u

/-- **Compact horizon PNT bridge.**  Once a tapered jump profile is `C¹`,
supported in the fixed radial interval, and vanishes at its endpoints, the
literal finite all-shell energy tends to its exact tapered archimedean Pólya
energy.  The hypotheses isolate the remaining window-regularity payment. -/
theorem compactHorizonRadialEnergy_tendsto_taperedArch
    {R : ℝ} (hR : 0 ≤ R) (chi f : ℝ → ℝ)
    (hF : ContDiff ℝ 1 (taperedHorizonJumpProfile chi f))
    (hFsupp : Function.support (taperedHorizonJumpProfile chi f) ⊆ Set.Icc (-R) R)
    (hFlo : taperedHorizonJumpProfile chi f (-R) = 0)
    (hFhi : taperedHorizonJumpProfile chi f R = 0) :
    Filter.Tendsto (compactHorizonRadialEnergy R
        (taperedHorizonJumpProfile chi f)) Filter.atTop
      (nhds (∫ u in Set.Ioc (-R) R,
        chi u * (candidateKernel u * weightedJump Phi f u))) := by
  rw [show (∫ u in Set.Ioc (-R) R,
      chi u * (candidateKernel u * weightedJump Phi f u)) =
      compactPoleMoment R (taperedHorizonJumpProfile chi f) by
        symm
        exact compactPoleMoment_taperedHorizonJumpProfile R chi f]
  have hfun : compactHorizonRadialEnergy R (taperedHorizonJumpProfile chi f) =
      movingPrimeSum R (taperedHorizonJumpProfile chi f) := by
    funext w
    exact compactHorizonRadialEnergy_eq_movingPrimeSum R
      (taperedHorizonJumpProfile chi f) w
  rw [hfun]
  exact movingPrimeSum_tendsto hR hF hFsupp hFlo hFhi

/-- **Cofinal endpoint form.**  The compact radial limit survives restriction
to any positive cofinal family of terminal levels.  In particular, no density
or spacing theorem for a chosen golden-prime subsequence is needed beyond its
cofinality. -/
theorem compactHorizonPackingEnergy_tendsto_along
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hP : ∀ i, 0 < P i)
    (hlevels : Tendsto (fun i => (P i : ℝ)) l atTop)
    {R : ℝ} (hR : 0 ≤ R) (chi f : ℝ → ℝ)
    (hF : ContDiff ℝ 1 (taperedHorizonJumpProfile chi f))
    (hFsupp : Function.support (taperedHorizonJumpProfile chi f) ⊆ Set.Icc (-R) R)
    (hFlo : taperedHorizonJumpProfile chi f (-R) = 0)
    (hFhi : taperedHorizonJumpProfile chi f R = 0) :
    Tendsto (fun i => compactHorizonPackingEnergy R (P i) chi f) l
      (nhds (∫ u in Set.Ioc (-R) R,
        chi u * (candidateKernel u * weightedJump Phi f u))) := by
  have hlog : Tendsto (fun i => Real.log (P i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp hlevels
  have hradial :=
    (compactHorizonRadialEnergy_tendsto_taperedArch hR chi f
      hF hFsupp hFlo hFhi).comp hlog
  have heq :
      (fun i => compactHorizonRadialEnergy R
        (taperedHorizonJumpProfile chi f) (Real.log (P i : ℝ))) =
      (fun i => compactHorizonPackingEnergy R (P i) chi f) := by
    funext i
    exact compactHorizonRadialEnergy_log_eq_packing (hP i) R chi f
  rw [← heq]
  exact hradial

/-- The form used by the existing golden-family interfaces: a natural-valued
cofinal endpoint sequence is automatically positive eventually, so no global
positivity assumption on its irrelevant finite prefix is required. -/
theorem compactHorizonPackingEnergy_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (chi f : ℝ → ℝ)
    (hF : ContDiff ℝ 1 (taperedHorizonJumpProfile chi f))
    (hFsupp : Function.support (taperedHorizonJumpProfile chi f) ⊆ Set.Icc (-R) R)
    (hFlo : taperedHorizonJumpProfile chi f (-R) = 0)
    (hFhi : taperedHorizonJumpProfile chi f R = 0) :
    Tendsto (fun i => compactHorizonPackingEnergy R (P i) chi f) l
      (nhds (∫ u in Set.Ioc (-R) R,
        chi u * (candidateKernel u * weightedJump Phi f u))) := by
  have hreal : Tendsto (fun i => (P i : ℝ)) l atTop :=
    tendsto_natCast_atTop_atTop.comp hlevels
  have hlog : Tendsto (fun i => Real.log (P i : ℝ)) l atTop :=
    Real.tendsto_log_atTop.comp hreal
  have hradial :=
    (compactHorizonRadialEnergy_tendsto_taperedArch hR chi f
      hF hFsupp hFlo hFhi).comp hlog
  refine hradial.congr' ?_
  filter_upwards [hlevels.eventually (eventually_ge_atTop (1 : ℕ))] with i hi
  have hPi : 0 < P i := Nat.zero_lt_of_lt hi
  simpa only [Function.comp_apply] using
    compactHorizonRadialEnergy_log_eq_packing hPi R chi f

/-- **Literal all-lower-shell limit.**  With a one-sided taper, the cofinal
moving-PNT theorem is exactly a limit over `Q < P`; no above-horizon terms
remain. -/
theorem compactLowerHorizonPackingEnergy_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {R : ℝ} (hR : 0 ≤ R) (chi f : ℝ → ℝ)
    (hchi : ∀ u, u ≤ 0 → chi u = 0)
    (hF : ContDiff ℝ 1 (taperedHorizonJumpProfile chi f))
    (hFsupp : Function.support (taperedHorizonJumpProfile chi f) ⊆ Set.Icc (-R) R)
    (hFlo : taperedHorizonJumpProfile chi f (-R) = 0)
    (hFhi : taperedHorizonJumpProfile chi f R = 0) :
    Tendsto (fun i => compactLowerHorizonPackingEnergy R (P i) chi f) l
      (nhds (∫ u in Set.Ioc (-R) R,
        chi u * (candidateKernel u * weightedJump Phi f u))) := by
  have hfull := compactHorizonPackingEnergy_tendsto_of_natCofinal
    hlevels hR chi f hF hFsupp hFlo hFhi
  refine hfull.congr' ?_
  filter_upwards [hlevels.eventually (eventually_ge_atTop (1 : ℕ))] with i hi
  have hPi : 0 < P i := Nat.zero_lt_of_lt hi
  exact compactHorizonPackingEnergy_eq_lower_of_nonpos_zero hPi R chi f hchi

/-- Along the same cofinal endpoints, the finite prime diagonal plus the
lower-shell radial form converges to the full prime energy plus the compact
archimedean energy.  This is the exact limit object on which the golden
endpoint involution still has to produce the `1/8` photon split. -/
theorem compactGoldenPackingTotalEnergy_tendsto_of_natCofinal
    {ι : Type*} {l : Filter ι} {P : ι → ℕ}
    (hlevels : Tendsto P l atTop)
    {x R : ℝ} (hx : 1 < x) (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hf : RiemannHypothesis.IsWindow x f)
    (chi : ℝ → ℝ)
    (hchi : ∀ u, u ≤ 0 → chi u = 0)
    (hF : ContDiff ℝ 1 (taperedHorizonJumpProfile chi f))
    (hFsupp : Function.support (taperedHorizonJumpProfile chi f) ⊆ Set.Icc (-R) R)
    (hFlo : taperedHorizonJumpProfile chi f (-R) = 0)
    (hFhi : taperedHorizonJumpProfile chi f R = 0) :
    Tendsto (fun i => compactGoldenPackingTotalEnergy R (P i) chi f) l
      (nhds (fullWeightedPrimeEnergy f +
        ∫ u in Set.Ioc (-R) R,
          chi u * (candidateKernel u * weightedJump Phi f u))) := by
  have hprime := (fullWeightedPrimeEnergyTo_tendsto hx hf).comp hlevels
  have hradial := compactLowerHorizonPackingEnergy_tendsto_of_natCofinal
    hlevels hR chi f hchi hF hFsupp hFlo hFhi
  simpa only [compactGoldenPackingTotalEnergy] using hprime.add hradial

/-- The same theorem directly on the endpoint sequence already carried by
`GoldenPrimeWaveFamily`.  It adds no new family assumption beyond the
cofinality field used by the existing RH consumer. -/
theorem compactGoldenPackingTotalEnergy_tendsto_on_goldenFamily
    {Level : Type*}
    {F : RHClose.GoldenEighth.GoldenOrbitFamily Level}
    (G : RHClose.InvoluteQToP.GoldenPrimeWaveFamily F)
    (rung : ℕ → Level)
    (hlevels : Tendsto (fun k => G.levelPrime (rung k)) atTop atTop)
    {x R : ℝ} (hx : 1 < x) (hR : 0 ≤ R)
    {f : ℝ → ℝ} (hf : RiemannHypothesis.IsWindow x f)
    (chi : ℝ → ℝ)
    (hchi : ∀ u, u ≤ 0 → chi u = 0)
    (hF : ContDiff ℝ 1 (taperedHorizonJumpProfile chi f))
    (hFsupp : Function.support (taperedHorizonJumpProfile chi f) ⊆ Set.Icc (-R) R)
    (hFlo : taperedHorizonJumpProfile chi f (-R) = 0)
    (hFhi : taperedHorizonJumpProfile chi f R = 0) :
    Tendsto (fun k => compactGoldenPackingTotalEnergy R
        (G.levelPrime (rung k)) chi f) atTop
      (nhds (fullWeightedPrimeEnergy f +
        ∫ u in Set.Ioc (-R) R,
          chi u * (candidateKernel u * weightedJump Phi f u))) :=
  compactGoldenPackingTotalEnergy_tendsto_of_natCofinal
    hlevels hx hR hf chi hchi hF hFsupp hFlo hFhi

/-- The closed horizon-kernel integral is the already verified full
archimedean Pólya energy.  This is Tonelli for its nonnegative geometric
components, with summability supplied by `PolyaLevyEnergyLimit`. -/
theorem integral_candidateKernel_weightedJump_eq_fullWeightedLevyEnergy
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ} (hf : RiemannHypothesis.IsWindow x f) :
    (∫ u in Set.Ioi (0 : ℝ), candidateKernel u * weightedJump Phi f u) =
      fullWeightedLevyEnergy f := by
  let G : ℕ → ℝ → ℝ := fun k u =>
    Real.exp (-(2 * (k : ℝ) + 1 / 2) * u) * weightedJump Phi f u
  have hGint : ∀ k : ℕ, MeasureTheory.IntegrableOn (G k) (Set.Ioi (0 : ℝ)) := by
    intro k
    exact fullWeightedLevyIntegrand_integrableOn hx hf k
  have hGnonneg : ∀ k : ℕ, ∀ u : ℝ, 0 ≤ G k u := by
    intro k u
    exact mul_nonneg (Real.exp_pos _).le
      (weightedJump_nonneg Phi f RHClose.PhiPositivity.phiNonneg_holds u)
  have hsumInt : Summable (fun k : ℕ => ∫ u in Set.Ioi (0 : ℝ), G k u) := by
    simpa only [G, fullWeightedLevyTerm] using summable_fullWeightedLevyTerm hx hf
  have hinter :
      (∫ u in Set.Ioi (0 : ℝ), ∑' k : ℕ, G k u) =
        ∑' k : ℕ, ∫ u in Set.Ioi (0 : ℝ), G k u := by
    refine MeasureTheory.integral_tsum
      (fun k => (hGint k).aestronglyMeasurable) ?_
    have heq : ∀ k : ℕ,
        (∫⁻ u in Set.Ioi (0 : ℝ), ‖G k u‖ₑ) =
          ENNReal.ofReal (∫ u in Set.Ioi (0 : ℝ), G k u) := by
      intro k
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hGint k)
        (Filter.Eventually.of_forall (hGnonneg k))]
      refine lintegral_congr fun u => ?_
      rw [Real.enorm_eq_ofReal (hGnonneg k u)]
    simp_rw [heq]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => setIntegral_nonneg measurableSet_Ioi fun u _ => hGnonneg k u) hsumInt]
    exact ENNReal.ofReal_ne_top
  calc
    (∫ u in Set.Ioi (0 : ℝ), candidateKernel u * weightedJump Phi f u) =
        ∫ u in Set.Ioi (0 : ℝ), ∑' k : ℕ, G k u := by
          apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
          intro u hu
          dsimp only [G]
          rw [candidateKernel_eq_tsum u hu]
          rw [← tsum_mul_right]
    _ = ∑' k : ℕ, ∫ u in Set.Ioi (0 : ℝ), G k u := hinter
    _ = fullWeightedLevyEnergy f := by
          unfold fullWeightedLevyEnergy fullWeightedLevyTerm G
          rfl

#print axioms horizonDistance_pos
#print axioms exp_neg_horizonDistance
#print axioms exp_neg_two_horizonDistance
#print axioms exp_neg_half_horizonDistance
#print axioms candidateKernel_horizonDistance
#print axioms horizonDenominator_pos
#print axioms candidateKernel_horizonDistance_pos
#print axioms candidateKernel_eq_tsum
#print axioms horizonRelativeWeight_nonneg
#print axioms horizonRelativeRadialTerm_nonneg
#print axioms horizonRelativeRadialEnergyTo_nonneg
#print axioms compactLowerHorizonPackingEnergy_nonneg
#print axioms compactGoldenPackingTotalEnergy_nonneg
#print axioms movingShellSummand_eq_taperedHorizonTerm
#print axioms compactHorizonRadialEnergy_log_eq_packing
#print axioms compactHorizonPackingEnergy_eq_lower_of_nonpos_zero
#print axioms compactHorizonRadialEnergy_eq_movingPrimeSum
#print axioms exp_mul_taperedHorizonJumpProfile
#print axioms compactPoleMoment_taperedHorizonJumpProfile
#print axioms compactHorizonRadialEnergy_tendsto_taperedArch
#print axioms compactHorizonPackingEnergy_tendsto_along
#print axioms compactHorizonPackingEnergy_tendsto_of_natCofinal
#print axioms compactLowerHorizonPackingEnergy_tendsto_of_natCofinal
#print axioms compactGoldenPackingTotalEnergy_tendsto_of_natCofinal
#print axioms compactGoldenPackingTotalEnergy_tendsto_on_goldenFamily
#print axioms integral_candidateKernel_weightedJump_eq_fullWeightedLevyEnergy

end

end RHClose.GoldenHorizonRelativeKernel
