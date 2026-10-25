import RHClose.PhotonWardCentering
import RHClose.LatticeWindow

/-!
# WardOrientationResidual — coherent centering leaves an orientation photon

`PhotonWardCentering` changes the identity-tooth coefficient so that the sum of
the forward and reflected photon moments vanishes.  The orientation energy,
however, squares those two moments separately.  The finite two-tooth calculation
below identifies the residual exactly.  This is a structural test of the
proposed lattice window, not an RH implication or an asymptotic claim.
-/

namespace RHClose.WardOrientationResidual

open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonRelativeKernel
open RHClose.PhotonWardCentering
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch
open RHClose.LatticeWindow
open scoped BigOperators

noncomputable section

/-- The two horizon amplitudes have a strictly ordered orientation ratio.
For `v < u`, the cross determinant is positive. -/
theorem amplitude_cross_pos {u v : ℝ} (hvu : v < u) :
    0 < forwardHorizonAmplitude u * reflectedHorizonAmplitude v -
      reflectedHorizonAmplitude u * forwardHorizonAmplitude v := by
  let du : ℝ := Real.sqrt (2 * Real.cosh (u / 2))
  let dv : ℝ := Real.sqrt (2 * Real.cosh (v / 2))
  have hdu : 0 < du := Real.sqrt_pos.2 (by positivity)
  have hdv : 0 < dv := Real.sqrt_pos.2 (by positivity)
  have hn : Real.exp (-u / 4) * Real.exp (v / 4) <
      Real.exp (u / 4) * Real.exp (-v / 4) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    linarith
  have heq :
      forwardHorizonAmplitude u * reflectedHorizonAmplitude v -
        reflectedHorizonAmplitude u * forwardHorizonAmplitude v =
      (Real.exp (u / 4) * Real.exp (-v / 4) -
        Real.exp (-u / 4) * Real.exp (v / 4)) / (du * dv) := by
    dsimp [forwardHorizonAmplitude, reflectedHorizonAmplitude, du, dv]
    ring
  rw [heq]
  exact div_pos (sub_pos.mpr hn) (mul_pos hdu hdv)

/-- Centering the coherent sum of two orientations does not center them
individually.  If the second tooth has a larger reflected/forward ratio than
the identity tooth, its reflected photon moment stays strictly positive. -/
theorem two_tooth_centered_reflected_pos
    {A B a b t : ℝ} (hAB : 0 < A + B) (hdet : 0 < A * b - B * a)
    (ht : 0 < t) :
    let delta := -((a + b) * t) / (A + B)
    (A * delta + a * t) + (B * delta + b * t) = 0 ∧
      0 < B * delta + b * t := by
  dsimp
  constructor
  · field_simp [hAB.ne']
    ring
  · have hid :
        (B * (-((a + b) * t) / (A + B)) + b * t) * (A + B) =
          t * (A * b - B * a) := by
      field_simp [hAB.ne']
      ring
    have hprod : 0 < t * (A * b - B * a) := mul_pos ht hdet
    nlinarith

/-- A horizon tooth with smaller distance than the identity tooth supplies
a positive residual after one-coefficient coherent Ward centering. -/
theorem horizon_two_tooth_residual_pos {u v t : ℝ}
    (hvu : v < u) (ht : 0 < t) :
    let A := forwardHorizonAmplitude u
    let B := reflectedHorizonAmplitude u
    let a := forwardHorizonAmplitude v
    let b := reflectedHorizonAmplitude v
    let delta := -((a + b) * t) / (A + B)
    (A * delta + a * t) + (B * delta + b * t) = 0 ∧
      0 < B * delta + b * t := by
  have hA : 0 < forwardHorizonAmplitude u := by
    unfold forwardHorizonAmplitude
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  have hB : 0 < reflectedHorizonAmplitude u := by
    unfold reflectedHorizonAmplitude
    exact div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  exact two_tooth_centered_reflected_pos (add_pos hA hB)
    (amplitude_cross_pos hvu) ht

/-- Every non-identity tooth below the level is closer to the horizon than
the identity tooth. -/
theorem tooth_distance_lt_identity {p n : ℕ} (hn : 1 < n) (hnp : n < p) :
    horizonDistance p n < horizonDistance p 1 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (lt_trans (by omega : 0 < n) hnp)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  unfold horizonDistance
  simp only [Nat.cast_one, div_one]
  rw [Real.log_div hp.ne' hn0.ne']
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  linarith

/-- The positive residual applies to every genuine lower horizon tooth.
`t` can be its nonnegative lattice coefficient times its photon eigenvalue. -/
theorem horizon_tooth_residual_pos {p n : ℕ} (hn : 1 < n) (hnp : n < p)
    {t : ℝ} (ht : 0 < t) :
    let A := forwardHorizonAmplitude (horizonDistance p 1)
    let B := reflectedHorizonAmplitude (horizonDistance p 1)
    let a := forwardHorizonAmplitude (horizonDistance p n)
    let b := reflectedHorizonAmplitude (horizonDistance p n)
    let delta := -((a + b) * t) / (A + B)
    (A * delta + a * t) + (B * delta + b * t) = 0 ∧
      0 < B * delta + b * t :=
  horizon_two_tooth_residual_pos (tooth_distance_lt_identity hn hnp) ht

/-- The same residual identity for any finite collection of teeth.  The
strict hypothesis is exactly the summed amplitude cross determinant; it can
be supplied toothwise when the coefficients are nonnegative and at least one
non-identity tooth has positive weight. -/
theorem finite_centered_reflected_pos {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (A B : ℝ) (a b t : ι → ℝ)
    (hAB : 0 < A + B)
    (hdet : 0 < ∑ i ∈ s, t i * (A * b i - B * a i)) :
    let F := ∑ i ∈ s, t i * a i
    let R := ∑ i ∈ s, t i * b i
    let delta := -(F + R) / (A + B)
    (A * delta + F) + (B * delta + R) = 0 ∧
      0 < B * delta + R := by
  dsimp
  let F : ℝ := ∑ i ∈ s, t i * a i
  let R : ℝ := ∑ i ∈ s, t i * b i
  have hkey : A * R - B * F = ∑ i ∈ s, t i * (A * b i - B * a i) := by
    dsimp [F, R]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  constructor
  · field_simp [hAB.ne']
    ring
  · have hid :
        (B * (-(F + R) / (A + B)) + R) * (A + B) = A * R - B * F := by
      field_simp [hAB.ne']
      ring
    have hpos : 0 < (B * (-(F + R) / (A + B)) + R) * (A + B) := by
      rw [hid, hkey]
      exact hdet
    nlinarith

/-! ## The actual all-tooth Ward scalar -/

/-- The photon eigenvalue of the assembled forward horizon operator. -/
def forwardHorizonWardMoment (p : ℕ) (c : ℕ → ℝ) : ℝ :=
  waveWardMoment p (Finset.Ico 1 p) (forwardHorizonCoefficient p c)

/-- The photon eigenvalue of the assembled reflected horizon operator. -/
def reflectedHorizonWardMoment (p : ℕ) (c : ℕ → ℝ) : ℝ :=
  waveWardMoment p (Finset.Ico 1 p) (reflectedHorizonCoefficient p c)

theorem coherentWardMoment_eq_add (p : ℕ) (c : ℕ → ℝ) :
    coherentHorizonWardMoment p c =
      forwardHorizonWardMoment p c + reflectedHorizonWardMoment p c := by
  unfold coherentHorizonWardMoment forwardHorizonWardMoment reflectedHorizonWardMoment
    waveWardMoment
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  unfold coherentHorizonCoefficient
  ring

/-- The reflected photon after the actual `T₁` coherent Ward centering.
This is an exact finite identity, with no sign hypothesis. -/
theorem reflectedWardMoment_centered_eq
    {H p : ℕ} (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) :
    reflectedHorizonWardMoment p (wardCenteredHorizonCoefficient S c) =
      (∑ n ∈ Finset.Ico 1 p,
        c n * wavePhotonEigenvalue p n *
          (forwardHorizonAmplitude (horizonDistance p 1) *
              reflectedHorizonAmplitude (horizonDistance p n) -
            reflectedHorizonAmplitude (horizonDistance p 1) *
              forwardHorizonAmplitude (horizonDistance p n))) /
        identityCoherentAmplitude p := by
  let A := forwardHorizonAmplitude (horizonDistance p 1)
  let B := reflectedHorizonAmplitude (horizonDistance p 1)
  let F := forwardHorizonWardMoment p c
  let R := reflectedHorizonWardMoment p c
  let M := coherentHorizonWardMoment p c
  have hAB : 0 < A + B := by
    simpa [A, B, identityCoherentAmplitude] using identityCoherentAmplitude_pos p
  have h1mem : 1 ∈ Finset.Ico 1 p :=
    Finset.mem_Ico.mpr ⟨le_rfl, S.level_prime.one_lt⟩
  have hpoint : ∀ n ∈ Finset.Ico 1 p,
      reflectedHorizonCoefficient p (wardCenteredHorizonCoefficient S c) n *
          wavePhotonEigenvalue p n =
        reflectedHorizonCoefficient p c n * wavePhotonEigenvalue p n -
          if n = 1 then B * M / (A + B) else 0 := by
    intro n hn
    by_cases hn1 : n = 1
    · subst n
      simp only [wavePhotonEigenvalue_one S, mul_one]
      simp [reflectedHorizonCoefficient, wardCenteredHorizonCoefficient,
        identityCoherentAmplitude, A, B, M]
      ring
    · simp [reflectedHorizonCoefficient, wardCenteredHorizonCoefficient, hn1]
  have hcenter :
      reflectedHorizonWardMoment p (wardCenteredHorizonCoefficient S c) =
        R - B * M / (A + B) := by
    unfold reflectedHorizonWardMoment waveWardMoment
    calc
      (∑ n ∈ Finset.Ico 1 p,
          reflectedHorizonCoefficient p (wardCenteredHorizonCoefficient S c) n *
            wavePhotonEigenvalue p n) =
          ∑ n ∈ Finset.Ico 1 p,
            (reflectedHorizonCoefficient p c n * wavePhotonEigenvalue p n -
              if n = 1 then B * M / (A + B) else 0) := by
              apply Finset.sum_congr rfl
              intro n hn
              exact hpoint n hn
      _ = R - ∑ n ∈ Finset.Ico 1 p,
            (if n = 1 then B * M / (A + B) else 0) := by
              rw [Finset.sum_sub_distrib]
              rfl
      _ = R - B * M / (A + B) := by
              congr 1
              rw [Finset.sum_eq_single 1]
              · simp
              · intro n _ hn1
                simp [hn1]
              · exact fun h => (h h1mem).elim
  have hM : M = F + R := coherentWardMoment_eq_add p c
  have hdet : A * R - B * F =
      ∑ n ∈ Finset.Ico 1 p,
        c n * wavePhotonEigenvalue p n *
          (A * reflectedHorizonAmplitude (horizonDistance p n) -
            B * forwardHorizonAmplitude (horizonDistance p n)) := by
    dsimp [F, R, forwardHorizonWardMoment, reflectedHorizonWardMoment,
      waveWardMoment]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n _
    dsimp [forwardHorizonCoefficient, reflectedHorizonCoefficient]
    ring
  rw [hcenter, hM]
  have hcalc : R - B * (F + R) / (A + B) = (A * R - B * F) / (A + B) := by
    field_simp [hAB.ne']
    ring
  rw [hcalc, hdet]
  rfl

/-- On the actual Hecke carrier, nonnegative tooth coefficients with one
positive non-identity tooth leave a strictly positive reflected photon after
coherent Ward centering.  The coherent photon itself is zero by
`PhotonWardCentering.coherentHorizonWardMoment_centered`. -/
theorem reflectedWardMoment_centered_pos
    {H p : ℕ} (S : InvolutedHeckeTower H p) (c : ℕ → ℝ)
    (hc : ∀ n ∈ Finset.Ico 1 p, 0 ≤ c n)
    (hne : ∃ n ∈ Finset.Ico 2 p, 0 < c n) :
    0 < reflectedHorizonWardMoment p (wardCenteredHorizonCoefficient S c) := by
  rw [reflectedWardMoment_centered_eq S c]
  apply div_pos ?_ (identityCoherentAmplitude_pos p)
  let det : ℕ → ℝ := fun n =>
    forwardHorizonAmplitude (horizonDistance p 1) *
        reflectedHorizonAmplitude (horizonDistance p n) -
      reflectedHorizonAmplitude (horizonDistance p 1) *
        forwardHorizonAmplitude (horizonDistance p n)
  change 0 < ∑ n ∈ Finset.Ico 1 p,
    c n * wavePhotonEigenvalue p n * det n
  have hterm_nonneg : ∀ n ∈ Finset.Ico 1 p,
      0 ≤ c n * wavePhotonEigenvalue p n * det n := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
    have hnp : n < p := (Finset.mem_Ico.mp hn).2
    by_cases h1 : n = 1
    · subst n
      simp [det, mul_comm]
    · have hgt : 1 < n := by omega
      have hEig : 0 < wavePhotonEigenvalue p n := by
        rw [wavePhotonEigenvalue_good (by omega : n ≠ p)]
        exact_mod_cast ArithmeticFunction.sigma_pos 1 n (by omega : n ≠ 0)
      have hd : 0 < det n := amplitude_cross_pos (tooth_distance_lt_identity hgt hnp)
      exact mul_nonneg (mul_nonneg (hc n hn) hEig.le) hd.le
  obtain ⟨n, hn, hcn⟩ := hne
  have hn1 : n ∈ Finset.Ico 1 p := by
    have h := Finset.mem_Ico.mp hn
    exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
  have hgt : 1 < n := by exact (Finset.mem_Ico.mp hn).1
  have hnp : n < p := (Finset.mem_Ico.mp hn).2
  have hEig : 0 < wavePhotonEigenvalue p n := by
    rw [wavePhotonEigenvalue_good (by omega : n ≠ p)]
    exact_mod_cast ArithmeticFunction.sigma_pos 1 n (by omega : n ≠ 0)
  have hd : 0 < det n := amplitude_cross_pos (tooth_distance_lt_identity hgt hnp)
  exact Finset.sum_pos' hterm_nonneg ⟨n, hn1, mul_pos (mul_pos hcn hEig) hd⟩

/-- Specialization to the fixed Brandt lattice window.  A positive Pólya
tooth beyond the identity forces a positive reflected photon even after the
existing coherent Ward centering. -/
theorem latticeWindow_centered_reflected_pos
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (f : ℝ → ℝ)
    (hne : ∃ n ∈ Finset.Ico 2 p, 0 < toothPolyaWeight p f n) :
    0 < reflectedHorizonWardMoment p
      (wardCenteredHorizonCoefficient S (latticeWindow S f)) := by
  apply reflectedWardMoment_centered_pos S (latticeWindow S f)
  · intro n hn
    simp [latticeWindow, hn, Real.sqrt_nonneg]
  · obtain ⟨n, hn, hw⟩ := hne
    have hn1 : n ∈ Finset.Ico 1 p := by
      have h := Finset.mem_Ico.mp hn
      exact Finset.mem_Ico.mpr ⟨by omega, h.2⟩
    have htrace : 0 < waveTraceProduct S n n :=
      waveTraceProduct_self_pos S M hH hn1
    refine ⟨n, hn, ?_⟩
    have hratio : 0 < toothPolyaWeight p f n / waveTraceProduct S n n :=
      div_pos hw htrace
    simp [latticeWindow, hn1, Real.sqrt_pos.2 hratio]

/-- In particular, the two scalar orientation photons cannot both vanish
after the existing one-coefficient Ward centering.  This is the Born-square
quantity at the photon line, not yet a lower bound for the complete trace. -/
theorem latticeWindow_centered_orientation_photon_sq_pos
    {H p : ℕ} (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (hH : 0 < H) (f : ℝ → ℝ)
    (hne : ∃ n ∈ Finset.Ico 2 p, 0 < toothPolyaWeight p f n) :
    0 < forwardHorizonWardMoment p
          (wardCenteredHorizonCoefficient S (latticeWindow S f)) ^ 2 +
        reflectedHorizonWardMoment p
          (wardCenteredHorizonCoefficient S (latticeWindow S f)) ^ 2 := by
  have hR := latticeWindow_centered_reflected_pos S M hH f hne
  nlinarith [sq_pos_of_pos hR]

end

#print axioms RHClose.WardOrientationResidual.amplitude_cross_pos
#print axioms RHClose.WardOrientationResidual.two_tooth_centered_reflected_pos
#print axioms RHClose.WardOrientationResidual.horizon_two_tooth_residual_pos
#print axioms RHClose.WardOrientationResidual.tooth_distance_lt_identity
#print axioms RHClose.WardOrientationResidual.horizon_tooth_residual_pos
#print axioms RHClose.WardOrientationResidual.finite_centered_reflected_pos
#print axioms RHClose.WardOrientationResidual.coherentWardMoment_eq_add
#print axioms RHClose.WardOrientationResidual.reflectedWardMoment_centered_eq
#print axioms RHClose.WardOrientationResidual.reflectedWardMoment_centered_pos
#print axioms RHClose.WardOrientationResidual.latticeWindow_centered_reflected_pos
#print axioms RHClose.WardOrientationResidual.latticeWindow_centered_orientation_photon_sq_pos
