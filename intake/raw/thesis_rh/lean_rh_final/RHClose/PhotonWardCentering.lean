import RHClose.CompleteWaveTraceStitch

/-!
# PhotonWardCentering -- remove the Ward line at the existing identity tooth

The coherent complete Hecke operator has one distinguished eigenline: the
all-ones Ward vector.  Its eigenvalue is the finite scalar

`sum_{1 <= n < p} coherentCoefficient(n) * wavePhotonEigenvalue(p,n)`.

Because the support already contains `n = 1` and `T_1 = I`, that scalar can
be killed exactly by changing only the coefficient of the identity tooth.
No prime or prime-power coefficient is altered, and the complete operator is
still assembled before squaring, so all cross-prime interference is retained.

This is the finite centering required before comparing the full Brandt trace
with a cuspidal FLT cut trace or a covariance.  It does not construct the
Jacquet--Langlands lift or prove either continuum limit.
-/

namespace RHClose.PhotonWardCentering

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonMirrorBoost
open RHClose.CompleteWaveTraceStitch

noncomputable section

variable {H p : ℕ}

/-- The scalar by which a complete finite Hecke operator acts on the Ward
vector, provided its support lies through the level. -/
def waveWardMoment (p : ℕ) (support : Finset ℕ)
    (coefficient : ℕ → ℝ) : ℝ :=
  ∑ n ∈ support, coefficient n * wavePhotonEigenvalue p n

/-- The Ward moment of the coherent two-orientation horizon coefficient. -/
def coherentHorizonWardMoment (p : ℕ) (coefficient : ℕ → ℝ) : ℝ :=
  waveWardMoment p (Finset.Ico 1 p)
    (coherentHorizonCoefficient p coefficient)

/-- `n = 1` has Ward eigenvalue one at every prime level. -/
@[simp]
theorem wavePhotonEigenvalue_one (S : InvolutedHeckeTower H p) :
    wavePhotonEigenvalue p 1 = 1 := by
  have hp1 : (1 : ℕ) ≠ p := by
    exact Ne.symm S.level_prime.ne_one
  simp [wavePhotonEigenvalue, hp1]

/-- The complete operator acts on the all-ones vector by its Ward moment. -/
theorem completeHeckeOperator_photon_eigen
    (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient : ℕ → ℝ)
    (hsupport : ∀ n ∈ support, 0 < n ∧ n ≤ p) :
    completeHeckeOperator S support coefficient *ᵥ (fun _ => (1 : ℝ)) =
      waveWardMoment p support coefficient • (fun _ => (1 : ℝ)) := by
  rw [completeHeckeOperator_mulVec]
  unfold completeHeckeWave waveWardMoment
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro n hn
  change coefficient n •
      ((S.toHeckeTower.T n).map (Int.cast : ℤ → ℝ) *ᵥ
        (fun _ => (1 : ℝ))) = _
  rw [wave_photon_eigen_through_level S (hsupport n hn).1
    (hsupport n hn).2]
  rw [smul_smul]

/-- Specialization to the coherent lower-shell horizon operator. -/
theorem coherentHorizonOperator_photon_eigen
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ) :
    completeHeckeOperator S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p coefficient) *ᵥ
        (fun _ => (1 : ℝ)) =
      coherentHorizonWardMoment p coefficient • (fun _ => (1 : ℝ)) := by
  apply completeHeckeOperator_photon_eigen
  intro n hn
  have hmem := Finset.mem_Ico.mp hn
  exact ⟨lt_of_lt_of_le Nat.zero_lt_one hmem.1, Nat.le_of_lt hmem.2⟩

/-- The positive scalar multiplying the base coefficient at the identity
tooth when the two endpoint orientations are coherently added. -/
def identityCoherentAmplitude (p : ℕ) : ℝ :=
  forwardHorizonAmplitude (horizonDistance p 1) +
    reflectedHorizonAmplitude (horizonDistance p 1)

/-- The coherent amplitude at `n = 1` is strictly positive. -/
theorem identityCoherentAmplitude_pos (p : ℕ) :
    0 < identityCoherentAmplitude p := by
  unfold identityCoherentAmplitude forwardHorizonAmplitude
    reflectedHorizonAmplitude
  have hden : 0 < Real.sqrt (2 * Real.cosh (horizonDistance p 1 / 2)) := by
    exact Real.sqrt_pos.2 (mul_pos (by norm_num) (Real.cosh_pos _))
  exact add_pos (div_pos (Real.exp_pos _) hden)
    (div_pos (Real.exp_pos _) hden)

/-- Center a base horizon coefficient by changing only its `T_1 = I`
coefficient.  All indices `n != 1`, in particular every prime and nontrivial
prime power, are unchanged. -/
def wardCenteredHorizonCoefficient (S : InvolutedHeckeTower H p)
    (coefficient : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 1 then
    coefficient n -
      coherentHorizonWardMoment p coefficient / identityCoherentAmplitude p
  else coefficient n

@[simp]
theorem wardCenteredHorizonCoefficient_of_ne_one
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ)
    {n : ℕ} (hn : n ≠ 1) :
    wardCenteredHorizonCoefficient S coefficient n = coefficient n := by
  simp [wardCenteredHorizonCoefficient, hn]

/-- At the identity tooth the coherent coefficient changes by exactly the
original Ward moment. -/
theorem coherentCoefficient_centered_one
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ) :
    coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S coefficient) 1 =
      coherentHorizonCoefficient p coefficient 1 -
        coherentHorizonWardMoment p coefficient := by
  have hamp : identityCoherentAmplitude p ≠ 0 :=
    (identityCoherentAmplitude_pos p).ne'
  have hfactor : ∀ c : ℕ → ℝ,
      coherentHorizonCoefficient p c 1 = identityCoherentAmplitude p * c 1 := by
    intro c
    unfold coherentHorizonCoefficient forwardHorizonCoefficient
      reflectedHorizonCoefficient identityCoherentAmplitude
    ring
  rw [hfactor, hfactor]
  simp only [wardCenteredHorizonCoefficient, if_pos]
  field_simp

/-- The centered base coefficient has exactly zero coherent Ward moment.
This is an identity, not a convergence statement. -/
theorem coherentHorizonWardMoment_centered
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ) :
    coherentHorizonWardMoment p
        (wardCenteredHorizonCoefficient S coefficient) = 0 := by
  have h1mem : 1 ∈ Finset.Ico 1 p := by
    exact Finset.mem_Ico.mpr ⟨le_rfl, S.level_prime.one_lt⟩
  let moment := coherentHorizonWardMoment p coefficient
  let old : ℕ → ℝ := fun n =>
    coherentHorizonCoefficient p coefficient n * wavePhotonEigenvalue p n
  have hpoint : ∀ n ∈ Finset.Ico 1 p,
      coherentHorizonCoefficient p
          (wardCenteredHorizonCoefficient S coefficient) n *
          wavePhotonEigenvalue p n =
        old n - if n = 1 then moment else 0 := by
    intro n hn
    by_cases hn1 : n = 1
    · subst n
      rw [coherentCoefficient_centered_one S coefficient]
      simp [old, moment, wavePhotonEigenvalue_one S]
    · simp [coherentHorizonCoefficient, forwardHorizonCoefficient,
        reflectedHorizonCoefficient, wardCenteredHorizonCoefficient,
        old, hn1]
  unfold coherentHorizonWardMoment waveWardMoment
  calc
    (∑ n ∈ Finset.Ico 1 p,
        coherentHorizonCoefficient p
            (wardCenteredHorizonCoefficient S coefficient) n *
          wavePhotonEigenvalue p n) =
        ∑ n ∈ Finset.Ico 1 p, (old n - if n = 1 then moment else 0) := by
          apply Finset.sum_congr rfl
          intro n hn
          exact hpoint n hn
    _ = (∑ n ∈ Finset.Ico 1 p, old n) -
        ∑ n ∈ Finset.Ico 1 p, (if n = 1 then moment else 0) := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ n ∈ Finset.Ico 1 p, old n) - moment := by
          congr 1
          rw [Finset.sum_eq_single 1]
          · simp
          · intro b hb hb1
            simp [hb1]
          · exact fun h => (h h1mem).elim
    _ = 0 := by
          change coherentHorizonWardMoment p coefficient -
            coherentHorizonWardMoment p coefficient = 0
          ring

/-- Consequently the assembled centered coherent operator kills the Ward
vector exactly. -/
theorem centeredCoherentHorizonOperator_kills_photon
    (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ) :
    completeHeckeOperator S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p
          (wardCenteredHorizonCoefficient S coefficient)) *ᵥ
        (fun _ => (1 : ℝ)) = 0 := by
  rw [coherentHorizonOperator_photon_eigen,
    coherentHorizonWardMoment_centered S coefficient]
  simp

#print axioms completeHeckeOperator_photon_eigen
#print axioms coherentHorizonOperator_photon_eigen
#print axioms coherentCoefficient_centered_one
#print axioms coherentHorizonWardMoment_centered
#print axioms centeredCoherentHorizonOperator_kills_photon

end

end RHClose.PhotonWardCentering
