import RHClose.GoldenPackingLogShift

/-!
# The common Hopf phase of the complete prime-power wave

This is the complex phase lift of the already-defined Pólya log-shift
Hecke wave. The phase at tooth `n` is `exp(-i γ log n)`; the complete
sum is formed before any norm square or projective identification.
The endpoint acts on the Brandt-cell factor. This module does not identify
the auxiliary Hopf space with an eight-dimensional Kerr horizon or prove
the all-level Pólya limit. The reciprocal-Eichler photon amplitude of the
complete phase wave is computed exactly; matching that scalar Ward comb and
its horizontal complement to the same-window Weil form remains open.
-/

namespace RHClose.HopfPhasePrimeWave

open Complex Matrix
open scoped ComplexConjugate
open RHClose.InvoluteQToP RHClose.InvolutedBornWave
open RHClose.GoldenPackingLogShift

noncomputable section

variable {H p : ℕ}

/-- The unit complex phase of one arithmetic tooth. -/
def toothPhase (n : ℕ) (γ : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * ((γ * Real.log (n : ℝ) : ℝ) : ℂ)))

theorem toothPhase_norm (n : ℕ) (γ : ℝ) : ‖toothPhase n γ‖ = 1 := by
  have hre :
      (-(Complex.I * ((γ * Real.log (n : ℝ) : ℝ) : ℂ))).re = 0 := by
    simp only [Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, zero_mul, one_mul, sub_zero,
      neg_zero]
  rw [toothPhase, Complex.norm_exp, hre, Real.exp_zero]

/-- The relative twist survives between two different prime-power hops.
The diagonal has phase one, but the full wave has this cosine Gram factor. -/
theorem toothPhase_pair_re_cos (m n : ℕ) (γ : ℝ) :
    (toothPhase m γ * conj (toothPhase n γ)).re =
      Real.cos (γ * (Real.log (m : ℝ) - Real.log (n : ℝ))) := by
  unfold toothPhase
  rw [← Complex.exp_conj, ← Complex.exp_add]
  have hz : -(Complex.I * ((γ * Real.log (m : ℝ) : ℝ) : ℂ)) +
      conj (-(Complex.I * ((γ * Real.log (n : ℝ) : ℝ) : ℂ))) =
      -Complex.I * ((γ * (Real.log (m : ℝ) - Real.log (n : ℝ)) : ℝ) : ℂ) := by
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_mul, Complex.ofReal_sub]
    ring
  rw [hz, Complex.exp_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero, zero_mul, mul_zero, sub_zero,
    zero_add, neg_one_mul, Real.exp_zero, one_mul, Real.cos_neg]

/-- The exact cross term for real hopping amplitudes with their individual
Hopf phases retained. -/
theorem phased_real_pair_re (m n : ℕ) (γ a b : ℝ) :
    (toothPhase m γ * (a : ℂ) *
      conj (toothPhase n γ * (b : ℂ))).re =
      a * b * Real.cos (γ * (Real.log (m : ℝ) - Real.log (n : ℝ))) := by
  have hprod : toothPhase m γ * (a : ℂ) *
      conj (toothPhase n γ * (b : ℂ)) =
      ((a * b : ℝ) : ℂ) * (toothPhase m γ * conj (toothPhase n γ)) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hprod, Complex.re_ofReal_mul, toothPhase_pair_re_cos]

/-- On a positive tooth, the chosen Hopf phase is exactly the imaginary
complex-power factor `n^{-iγ}`. -/
theorem toothPhase_eq_cpow {n : ℕ} (hn : 0 < n) (γ : ℝ) :
    toothPhase n γ = (n : ℂ) ^ (-(γ : ℂ) * Complex.I) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  unfold toothPhase
  congr 1
  push_cast
  ring

/-- The proposed critical-line fugacity separates into its magic radius
and a unit Hopf-fiber phase. -/
theorem critical_fugacity_factor {n : ℕ} (hn : 0 < n) (γ : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + (γ : ℂ) * Complex.I)) =
      (n : ℂ) ^ (-(1 / 2 : ℂ)) * toothPhase n γ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC,
    Complex.cpow_def_of_ne_zero hnC, toothPhase_eq_cpow hn γ,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.exp_add]
  congr 1
  ring

/-- At a genuine prime tooth the critical fugacity has exactly the magic
radius `1/√n`; its remaining factor is the unit phase above. -/
theorem critical_fugacity_magic_radius {n : ℕ} (hn : 1 < n) (γ : ℝ) :
    ‖(n : ℂ) ^ (-(1 / 2 + (γ : ℂ) * Complex.I))‖ =
      1 / Real.sqrt n := by
  have hs : (1 / 2 + (γ : ℂ) * Complex.I).re = 1 / 2 := by
    simp [Complex.add_re, Complex.mul_re]
  exact (RHClose.RuellePencil.circle_iff_re_eq_half
    (by exact_mod_cast hn : (1 : ℝ) < n)
    (1 / 2 + (γ : ℂ) * Complex.I)).mpr hs

/-- Squaring a coherent complex sum keeps every ordered cross-tooth term.
The real part makes the result an ordinary real norm square. -/
theorem normSq_sum_eq_pairSum (support : Finset ℕ) (a : ℕ → ℂ) :
    Complex.normSq (∑ n ∈ support, a n) =
      ∑ m ∈ support, ∑ n ∈ support, (a m * conj (a n)).re := by
  have hnorm (z : ℂ) : Complex.normSq z = (z * conj z).re := by
    simpa using (congrArg Complex.re (Complex.mul_conj z)).symm
  have hconj :
      conj (∑ n ∈ support, a n) =
        ∑ n ∈ support, conj (a n) := by
    exact map_sum (starRingEnd ℂ) a support
  rw [hnorm, hconj, Finset.sum_mul_sum]
  simp only [Complex.re_sum]

/-- The conjugated Born square for a complex cell wave. On matrix-entry
coordinates with unit weights this is the Hilbert--Schmidt square. -/
def complexWeightedNormSquare {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (wave : ι → ℂ) : ℝ :=
  ∑ i, weight i * Complex.normSq (wave i)

/-- The finite orientation decomposition survives arbitrary complex twists
when the norm uses conjugation. It is applied after each complete wave has
been assembled, so the relative-phase cross terms remain present. -/
theorem complexWeightedNormSquare_add_sub {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (F R : ι → ℂ) :
    complexWeightedNormSquare weight F + complexWeightedNormSquare weight R =
      (1 / 2 : ℝ) * complexWeightedNormSquare weight (F + R) +
      (1 / 2 : ℝ) * complexWeightedNormSquare weight (F - R) := by
  unfold complexWeightedNormSquare
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.sub_apply, Complex.normSq_add, Complex.normSq_sub]
  ring

theorem half_complexWeightedNormSquare_add_le {ι : Type*} [Fintype ι]
    (weight : ι → ℝ) (F R : ι → ℂ) (hw : ∀ i, 0 ≤ weight i) :
    (1 / 2 : ℝ) * complexWeightedNormSquare weight (F + R) ≤
      complexWeightedNormSquare weight F + complexWeightedNormSquare weight R := by
  rw [complexWeightedNormSquare_add_sub]
  have hdiff : 0 ≤ complexWeightedNormSquare weight (F - R) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (Complex.normSq_nonneg _))
  linarith

/-- One complete `Q^e ≤ P` phase-lifted wave on the complexified Brandt
cell carrier. Non-prime powers have zero Pólya tooth coefficient. -/
def completePhaseWave (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ) : Fin H → ℂ :=
  ∑ n ∈ Finset.Icc 1 p,
    (toothPhase n γ *
      (polyaLogShiftTooth f n t : ℂ)) •
        ((algebraMap ℝ ℂ) ∘ (realHeckeMatrix S n *ᵥ psi))

/-- One tooth's complex amplitude at a Brandt cell, before summing. -/
def phasedCellTooth (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ)
    (i : Fin H) (n : ℕ) : ℂ :=
  toothPhase n γ * (polyaLogShiftTooth f n t : ℂ) *
    ((realHeckeMatrix S n *ᵥ psi) i : ℂ)

theorem completePhaseWave_apply (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ) (i : Fin H) :
    completePhaseWave S f psi γ t i =
      ∑ n ∈ Finset.Icc 1 p, phasedCellTooth S f psi γ t i n := by
  simp only [completePhaseWave, phasedCellTooth, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro n _
  simp only [Complex.coe_algebraMap]

/-- The complete phase-lifted wave retains every pair of prime-power
amplitudes in its norm square. The terms `m ≠ n` contain their relative
Hopf phases; taking a ray quotient tooth by tooth would lose them. -/
theorem completePhaseWave_normSq_pairSum
    (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ) (i : Fin H) :
    Complex.normSq (completePhaseWave S f psi γ t i) =
      ∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        (phasedCellTooth S f psi γ t i m *
          conj (phasedCellTooth S f psi γ t i n)).re := by
  rw [completePhaseWave_apply]
  exact normSq_sum_eq_pairSum _ _

/-- Twisting and hopping in one formula: each cross-prime term contains
both the actual Brandt-cell hopping amplitudes and the relative logarithmic
phase. Squaring teeth separately would replace this whole Gram by its
diagonal. No cofinal or Pólya-variance identification is claimed here. -/
theorem completePhaseWave_normSq_cosGram
    (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ) (i : Fin H) :
    Complex.normSq (completePhaseWave S f psi γ t i) =
      ∑ m ∈ Finset.Icc 1 p, ∑ n ∈ Finset.Icc 1 p,
        (polyaLogShiftTooth f m t * (realHeckeMatrix S m *ᵥ psi) i) *
        (polyaLogShiftTooth f n t * (realHeckeMatrix S n *ᵥ psi) i) *
        Real.cos (γ * (Real.log (m : ℝ) - Real.log (n : ℝ))) := by
  rw [completePhaseWave_normSq_pairSum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro n _
  simpa only [phasedCellTooth, Complex.ofReal_mul, mul_assoc] using
    phased_real_pair_re m n γ
      (polyaLogShiftTooth f m t * (realHeckeMatrix S m *ᵥ psi) i)
      (polyaLogShiftTooth f n t * (realHeckeMatrix S n *ᵥ psi) i)

/-- Complexification of the endpoint action on the Brandt cells. -/
def complexEndpoint (S : InvolutedHeckeTower H p) :
    Matrix (Fin H) (Fin H) ℂ :=
  (realHeckeMatrix S p).map (algebraMap ℝ ℂ)

/-- A terminal-odd real seed makes the entire phase-lifted complex wave odd.
The proof retains the full sum; it does not quotient each tooth's phase. -/
theorem completePhaseWave_endpoint_odd
    (S : InvolutedHeckeTower H p)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    complexEndpoint S *ᵥ completePhaseWave S f psi γ t =
      -completePhaseWave S f psi γ t := by
  unfold completePhaseWave
  rw [Matrix.mulVec_sum]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro n hn
  have hvec :
      complexEndpoint S *ᵥ
          ((algebraMap ℝ ℂ) ∘ (realHeckeMatrix S n *ᵥ psi)) =
        -((algebraMap ℝ ℂ) ∘ (realHeckeMatrix S n *ᵥ psi)) := by
    funext i
    have hmap := RingHom.map_mulVec (algebraMap ℝ ℂ)
      (realHeckeMatrix S p) (realHeckeMatrix S n *ᵥ psi) i
    have hreal := congrFun (heckeTooth_odd S psi hodd n) i
    simpa [complexEndpoint, Function.comp_def] using hmap.symm.trans
      (congrArg (algebraMap ℝ ℂ) hreal)
  rw [Matrix.mulVec_smul, hvec]
  simp

/-- An endpoint-odd Hecke tooth is orthogonal to the endpoint-even photon
in the reciprocal Eichler metric. This holds at every level for which the
all-index tower and metric are supplied. -/
theorem odd_tooth_photon_orthogonal
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (psi : Fin H → ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) (n : ℕ) :
    ∑ i, (realHeckeMatrix S n *ᵥ psi) i / M.weight i = 0 := by
  let v := realHeckeMatrix S n *ᵥ psi
  have hward : realHeckeMatrix S p *ᵥ (fun _ => (1 : ℝ)) =
      (fun _ => (1 : ℝ)) := by
    simpa [realHeckeMatrix, wavePhotonEigenvalue] using
      wave_photon_eigen_through_level S S.level_prime.pos le_rfl
  have hsa := M.toHeckeInnerProduct.selfAdjoint p v (fun _ => (1 : ℝ))
  change M.toHeckeInnerProduct.ip (realHeckeMatrix S p *ᵥ v)
      (fun _ => (1 : ℝ)) =
    M.toHeckeInnerProduct.ip v
      (realHeckeMatrix S p *ᵥ (fun _ => (1 : ℝ))) at hsa
  rw [heckeTooth_odd S psi hodd n, hward] at hsa
  have hneg : -(∑ i, v i / M.weight i) =
      ∑ i, v i / M.weight i := by
    simpa [HeckeEichlerMetric.toHeckeInnerProduct, v, neg_div,
      ← Finset.sum_neg_distrib] using hsa
  have hv : (∑ i, v i / M.weight i) = 0 := by linarith
  exact hv

/-- The photon amplitude of a complex Brandt-cell wave in the same
reciprocal Eichler metric used by the real Hecke packet. -/
def complexPhotonMoment {S : InvolutedHeckeTower H p} (M : HeckeEichlerMetric S)
    (wave : Fin H → ℂ) : ℂ :=
  ∑ i, wave i / (M.weight i : ℂ)

/-- The full photon amplitude of one Hecke tooth is its Ward degree times
the source photon's amplitude, including the ramified endpoint degree `1`. -/
theorem real_tooth_photonMoment_eq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (psi : Fin H → ℝ) {n : ℕ} (hn : n ∈ Finset.Icc 1 p) :
    (∑ i, (realHeckeMatrix S n *ᵥ psi) i / M.weight i) =
      wavePhotonEigenvalue p n * (∑ i, psi i / M.weight i) := by
  have hward : realHeckeMatrix S n *ᵥ (fun _ => (1 : ℝ)) =
      wavePhotonEigenvalue p n • (fun _ => (1 : ℝ)) := by
    simpa [realHeckeMatrix] using
      wave_photon_eigen_through_level S
        (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2
  have hsa := M.toHeckeInnerProduct.selfAdjoint n psi (fun _ => (1 : ℝ))
  change M.toHeckeInnerProduct.ip (realHeckeMatrix S n *ᵥ psi)
      (fun _ => (1 : ℝ)) =
    M.toHeckeInnerProduct.ip psi
      (realHeckeMatrix S n *ᵥ (fun _ => (1 : ℝ))) at hsa
  rw [hward] at hsa
  have hsum : (∑ i, (realHeckeMatrix S n *ᵥ psi) i / M.weight i) =
      ∑ i, psi i * wavePhotonEigenvalue p n / M.weight i := by
    simpa [HeckeEichlerMetric.toHeckeInnerProduct] using hsa
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The common complex phase factors out of the photon line of one tooth. -/
theorem phasedCellTooth_photonMoment_eq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ)
    {n : ℕ} (hn : n ∈ Finset.Icc 1 p) :
    complexPhotonMoment M (fun i => phasedCellTooth S f psi γ t i n) =
      toothPhase n γ * (polyaLogShiftTooth f n t : ℂ) *
        (wavePhotonEigenvalue p n : ℂ) *
          ((∑ i, psi i / M.weight i : ℝ) : ℂ) := by
  have hreal := real_tooth_photonMoment_eq S M psi hn
  have hcast :
      (∑ i, (((realHeckeMatrix S n *ᵥ psi) i / M.weight i : ℝ) : ℂ)) =
        (wavePhotonEigenvalue p n : ℂ) *
          ((∑ i, psi i / M.weight i : ℝ) : ℂ) := by
    exact_mod_cast hreal
  calc
    complexPhotonMoment M (fun i => phasedCellTooth S f psi γ t i n) =
        toothPhase n γ * (polyaLogShiftTooth f n t : ℂ) *
          ∑ i, (((realHeckeMatrix S n *ᵥ psi) i / M.weight i : ℝ) : ℂ) := by
      unfold complexPhotonMoment phasedCellTooth
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    _ = _ := by rw [hcast]; ring

/-- Exact all-level photon channel of the *complete* phase-lifted wave.
No projective quotient or Born square has been taken, so the scalar Ward
comb is still available to match the pole/Eisenstein side of the Weil form. -/
theorem completePhaseWave_photonMoment_eq
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ) :
    complexPhotonMoment M (completePhaseWave S f psi γ t) =
      (∑ n ∈ Finset.Icc 1 p,
        toothPhase n γ * (polyaLogShiftTooth f n t : ℂ) *
          (wavePhotonEigenvalue p n : ℂ)) *
        ((∑ i, psi i / M.weight i : ℝ) : ℂ) := by
  unfold complexPhotonMoment
  simp_rw [completePhaseWave_apply]
  calc
    (∑ i, (∑ n ∈ Finset.Icc 1 p, phasedCellTooth S f psi γ t i n) /
        (M.weight i : ℂ)) =
        ∑ i, ∑ n ∈ Finset.Icc 1 p,
          phasedCellTooth S f psi γ t i n / (M.weight i : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_div]
    _ = ∑ n ∈ Finset.Icc 1 p, ∑ i,
          phasedCellTooth S f psi γ t i n / (M.weight i : ℂ) := by
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      exact phasedCellTooth_photonMoment_eq S M f psi γ t hn

/-- The prime-dependent Hopf phase cannot reintroduce a photon component
into an endpoint-odd tooth. -/
theorem phasedCellTooth_photonMoment_zero
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) (n : ℕ) :
    complexPhotonMoment M (fun i => phasedCellTooth S f psi γ t i n) = 0 := by
  have hreal := odd_tooth_photon_orthogonal S M psi hodd n
  have hcast :
      (∑ i, (((realHeckeMatrix S n *ᵥ psi) i / M.weight i : ℝ) : ℂ)) = 0 := by
    exact_mod_cast hreal
  calc
    complexPhotonMoment M (fun i => phasedCellTooth S f psi γ t i n) =
        toothPhase n γ * (polyaLogShiftTooth f n t : ℂ) *
          ∑ i, (((realHeckeMatrix S n *ᵥ psi) i / M.weight i : ℝ) : ℂ) := by
      unfold complexPhotonMoment phasedCellTooth
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    _ = 0 := by rw [hcast]; ring

/-- At every level, an endpoint-odd *complete* phase-lifted prime-power wave
is horizontal to the photon. This uses the full coherent sum, not a
toothwise phase quotient, and requires no cofinal-limit hypothesis. -/
theorem completePhaseWave_photonMoment_zero
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S)
    (f : ℝ → ℝ) (psi : Fin H → ℝ) (γ t : ℝ)
    (hodd : realHeckeMatrix S p *ᵥ psi = -psi) :
    complexPhotonMoment M (completePhaseWave S f psi γ t) = 0 := by
  unfold complexPhotonMoment
  simp_rw [completePhaseWave_apply]
  calc
    (∑ i, (∑ n ∈ Finset.Icc 1 p, phasedCellTooth S f psi γ t i n) /
        (M.weight i : ℂ)) =
        ∑ i, ∑ n ∈ Finset.Icc 1 p,
          phasedCellTooth S f psi γ t i n / (M.weight i : ℂ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_div]
    _ = ∑ n ∈ Finset.Icc 1 p, ∑ i,
          phasedCellTooth S f psi γ t i n / (M.weight i : ℂ) := by
      rw [Finset.sum_comm]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro n _
      exact phasedCellTooth_photonMoment_zero S M f psi γ t hodd n

/-- Equal up to a unit common phase. On unit two-channel spinors this is
the Hopf-fiber relation, before taking a projective quotient. -/
def SameHopfRay (v w : Fin 2 → ℂ) : Prop :=
  ∃ phase : ℂ, Complex.normSq phase = 1 ∧ w = phase • v

/-- The negative endpoint is the fiber half-turn and fixes the ray. -/
theorem negative_endpoint_same_hopf_ray (v : Fin 2 → ℂ) :
    SameHopfRay v (-v) := by
  refine ⟨-1, by norm_num, ?_⟩
  ext i
  simp

/-- Exchanging the two channels is not generally a common Hopf phase.
The two standard basis spinors give an explicit witness. -/
theorem channel_swap_not_fiber_phase :
    ¬ SameHopfRay ![(1 : ℂ), 0] ![0, 1] := by
  rintro ⟨phase, _, h⟩
  have h1 := congrFun h (1 : Fin 2)
  norm_num at h1

/-- Two nonzero representatives of the same individual ray can interfere
destructively. A projective quotient of each term therefore cannot be used
before the coherent sum is formed. -/
theorem individual_hopf_rays_do_not_determine_sum :
    SameHopfRay ![(1 : ℂ), 0] ![-1, 0] ∧
      (![(1 : ℂ), 0] + ![-1, 0] : Fin 2 → ℂ) = 0 ∧
      (![(1 : ℂ), 0] + ![1, 0] : Fin 2 → ℂ) ≠ 0 := by
  constructor
  · simpa using
      (negative_endpoint_same_hopf_ray (![(1 : ℂ), 0] : Fin 2 → ℂ))
  constructor
  · funext i
    fin_cases i <;> norm_num
  · intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num at h0

#print axioms normSq_sum_eq_pairSum
#print axioms complexWeightedNormSquare
#print axioms complexWeightedNormSquare_add_sub
#print axioms half_complexWeightedNormSquare_add_le
#print axioms channel_swap_not_fiber_phase
#print axioms individual_hopf_rays_do_not_determine_sum

#print axioms toothPhase_norm
#print axioms toothPhase_pair_re_cos
#print axioms phased_real_pair_re
#print axioms toothPhase_eq_cpow
#print axioms critical_fugacity_factor
#print axioms critical_fugacity_magic_radius
#print axioms completePhaseWave_apply
#print axioms completePhaseWave_normSq_pairSum
#print axioms completePhaseWave_normSq_cosGram
#print axioms completePhaseWave_endpoint_odd
#print axioms real_tooth_photonMoment_eq
#print axioms phasedCellTooth_photonMoment_eq
#print axioms completePhaseWave_photonMoment_eq
#print axioms odd_tooth_photon_orthogonal
#print axioms phasedCellTooth_photonMoment_zero
#print axioms completePhaseWave_photonMoment_zero
#print axioms negative_endpoint_same_hopf_ray

end

end RHClose.HopfPhasePrimeWave
