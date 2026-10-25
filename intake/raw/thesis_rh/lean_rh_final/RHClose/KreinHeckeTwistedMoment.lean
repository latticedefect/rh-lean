import RHClose.CompleteWaveTraceStitch

/-!
# KreinHeckeTwistedMoment -- Krein cancellation of the twisted complete Hecke moment

For a character `chi` on the inner Hecke index, the twisted complete trace
moment is

`M(chi) = sum_m sum_n chi(m) c(m) c(n) trace(T_m T_n)`.

With `chi = 1` it is the Born trace square of the complete Hecke operator.
A double-copy swap `sigma` of the index support that reverses `chi` and
preserves the coefficients and the trace Gram forces `M(chi) = 0`.  Three
swaps, each reversing one of `chi_2, chi_3, chi_5` and preserving the other
two, kill all seven nontrivial products, so the one-sided octant moment is
exactly one eighth of the complete trace square.

The swaps are hypotheses here; their construction on the `E8` double copy is
not supplied.

Stands on: `Finset.sum_nbij'` (Mathlib); the involution-pairing pattern of
`SpherePacking/Dim24/Uniqueness/BS81/Thm14/Design/Design11/OddDegree.lean`;
`RHClose.CompleteWaveTraceStitch.trace_completeHeckeOperator_sq`.
-/

namespace RHClose.KreinHeckeTwistedMoment

open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.CompleteWaveTraceStitch

noncomputable section

variable {H p : ℕ}

/-- The character-twisted complete Hecke trace moment. -/
def twistedTraceMoment (S : InvolutedHeckeTower H p) (support : Finset ℕ)
    (coefficient chi : ℕ → ℝ) : ℝ :=
  ∑ m ∈ support, ∑ n ∈ support,
    chi m * (coefficient m * coefficient n * waveTraceProduct S m n)

/-- The untwisted moment is the Born trace square of the complete operator. -/
theorem twistedTraceMoment_one (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ) :
    twistedTraceMoment S support coefficient (fun _ ↦ 1) =
      Matrix.trace (completeHeckeOperator S support coefficient *
        completeHeckeOperator S support coefficient) := by
  rw [trace_completeHeckeOperator_sq]
  simp only [twistedTraceMoment, one_mul]

theorem twistedTraceMoment_add (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient chi psi : ℕ → ℝ) :
    twistedTraceMoment S support coefficient (fun m ↦ chi m + psi m) =
      twistedTraceMoment S support coefficient chi +
        twistedTraceMoment S support coefficient psi := by
  simp only [twistedTraceMoment, add_mul, Finset.sum_add_distrib]

theorem twistedTraceMoment_smul (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient chi : ℕ → ℝ) (a : ℝ) :
    twistedTraceMoment S support coefficient (fun m ↦ a * chi m) =
      a * twistedTraceMoment S support coefficient chi := by
  simp only [twistedTraceMoment, Finset.mul_sum, mul_assoc]

/-- Reindexing a finite sum by an involution of its support. -/
theorem sum_comp_involution {s : Finset ℕ} {σ : ℕ → ℕ}
    (hmem : ∀ n ∈ s, σ n ∈ s) (hinv : ∀ n ∈ s, σ (σ n) = n)
    (g : ℕ → ℝ) :
    ∑ n ∈ s, g (σ n) = ∑ n ∈ s, g n :=
  Finset.sum_nbij' σ σ hmem hmem hinv hinv (fun _ _ ↦ rfl)

/-- **Krein cancellation of the twisted complete Hecke moment.** -/
theorem twistedTraceMoment_eq_zero_of_swap (S : InvolutedHeckeTower H p)
    {support : Finset ℕ} {coefficient chi : ℕ → ℝ} {σ : ℕ → ℕ}
    (hmem : ∀ n ∈ support, σ n ∈ support)
    (hinv : ∀ n ∈ support, σ (σ n) = n)
    (hchi : ∀ n ∈ support, chi (σ n) = -chi n)
    (hcoef : ∀ n ∈ support, coefficient (σ n) = coefficient n)
    (hgram : ∀ m ∈ support, ∀ n ∈ support,
      waveTraceProduct S (σ m) (σ n) = waveTraceProduct S m n) :
    twistedTraceMoment S support coefficient chi = 0 := by
  let F : ℕ → ℕ → ℝ := fun m n ↦
    chi m * (coefficient m * coefficient n * waveTraceProduct S m n)
  have hreindex :
      ∑ m ∈ support, ∑ n ∈ support, F (σ m) (σ n) =
        ∑ m ∈ support, ∑ n ∈ support, F m n := by
    calc
      ∑ m ∈ support, ∑ n ∈ support, F (σ m) (σ n) =
          ∑ m ∈ support, ∑ n ∈ support, F (σ m) n :=
        Finset.sum_congr rfl fun m _ ↦ sum_comp_involution hmem hinv (F (σ m))
      _ = ∑ m ∈ support, ∑ n ∈ support, F m n :=
        sum_comp_involution hmem hinv (fun m ↦ ∑ n ∈ support, F m n)
  have hflip :
      ∑ m ∈ support, ∑ n ∈ support, F (σ m) (σ n) =
        -∑ m ∈ support, ∑ n ∈ support, F m n := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    show chi (σ m) * (coefficient (σ m) * coefficient (σ n) *
        waveTraceProduct S (σ m) (σ n)) =
      -(chi m * (coefficient m * coefficient n * waveTraceProduct S m n))
    rw [hchi m hm, hcoef m hm, hcoef n hn, hgram m hm n hn]
    ring
  have hzero : ∑ m ∈ support, ∑ n ∈ support, F m n = 0 := by linarith
  exact hzero

/-- A swap reversing `chi` and preserving `psi` reverses `chi * psi`. -/
theorem reverses_mul_of_preserves {support : Finset ℕ} {chi psi : ℕ → ℝ}
    {σ : ℕ → ℕ}
    (hchi : ∀ n ∈ support, chi (σ n) = -chi n)
    (hpsi : ∀ n ∈ support, psi (σ n) = psi n) :
    ∀ n ∈ support, (fun m ↦ chi m * psi m) (σ n) =
      -(fun m ↦ chi m * psi m) n := by
  intro n hn
  show chi (σ n) * psi (σ n) = -(chi n * psi n)
  rw [hchi n hn, hpsi n hn]
  ring

/-- One-sided product of the three binary color projectors. -/
def octantWeight (e2 e3 e5 : ℝ) (chi2 chi3 chi5 : ℕ → ℝ) (m : ℕ) : ℝ :=
  (1 + e2 * chi2 m) / 2 * ((1 + e3 * chi3 m) / 2) * ((1 + e5 * chi5 m) / 2)

/-- The octant moment is the untwisted moment plus the seven twisted moments,
all multiplied by `1/8`. -/
theorem octantTraceMoment_eq (S : InvolutedHeckeTower H p)
    (support : Finset ℕ) (coefficient : ℕ → ℝ)
    (e2 e3 e5 : ℝ) (chi2 chi3 chi5 : ℕ → ℝ) :
    twistedTraceMoment S support coefficient
        (octantWeight e2 e3 e5 chi2 chi3 chi5) =
      (1 / 8 : ℝ) *
        (twistedTraceMoment S support coefficient (fun _ ↦ 1) +
          e2 * twistedTraceMoment S support coefficient chi2 +
          e3 * twistedTraceMoment S support coefficient chi3 +
          e5 * twistedTraceMoment S support coefficient chi5 +
          (e2 * e3) * twistedTraceMoment S support coefficient
            (fun m ↦ chi2 m * chi3 m) +
          (e2 * e5) * twistedTraceMoment S support coefficient
            (fun m ↦ chi2 m * chi5 m) +
          (e3 * e5) * twistedTraceMoment S support coefficient
            (fun m ↦ chi3 m * chi5 m) +
          (e2 * e3 * e5) * twistedTraceMoment S support coefficient
            (fun m ↦ chi2 m * chi3 m * chi5 m)) := by
  simp only [twistedTraceMoment, octantWeight, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- **The exact eighth.**  Three Krein swaps, each reversing one character and
preserving the other two, make the octant moment exactly one eighth of the
Born trace square of the complete Hecke operator. -/
theorem octantTraceMoment_eq_eighth_of_swaps (S : InvolutedHeckeTower H p)
    {support : Finset ℕ} {coefficient : ℕ → ℝ} (e2 e3 e5 : ℝ)
    {chi2 chi3 chi5 : ℕ → ℝ} {σ2 σ3 σ5 : ℕ → ℕ}
    (hmem2 : ∀ n ∈ support, σ2 n ∈ support)
    (hmem3 : ∀ n ∈ support, σ3 n ∈ support)
    (hmem5 : ∀ n ∈ support, σ5 n ∈ support)
    (hinv2 : ∀ n ∈ support, σ2 (σ2 n) = n)
    (hinv3 : ∀ n ∈ support, σ3 (σ3 n) = n)
    (hinv5 : ∀ n ∈ support, σ5 (σ5 n) = n)
    (hcoef2 : ∀ n ∈ support, coefficient (σ2 n) = coefficient n)
    (hcoef3 : ∀ n ∈ support, coefficient (σ3 n) = coefficient n)
    (hcoef5 : ∀ n ∈ support, coefficient (σ5 n) = coefficient n)
    (hgram2 : ∀ m ∈ support, ∀ n ∈ support,
      waveTraceProduct S (σ2 m) (σ2 n) = waveTraceProduct S m n)
    (hgram3 : ∀ m ∈ support, ∀ n ∈ support,
      waveTraceProduct S (σ3 m) (σ3 n) = waveTraceProduct S m n)
    (hgram5 : ∀ m ∈ support, ∀ n ∈ support,
      waveTraceProduct S (σ5 m) (σ5 n) = waveTraceProduct S m n)
    (h22 : ∀ n ∈ support, chi2 (σ2 n) = -chi2 n)
    (h23 : ∀ n ∈ support, chi3 (σ2 n) = chi3 n)
    (h25 : ∀ n ∈ support, chi5 (σ2 n) = chi5 n)
    (h33 : ∀ n ∈ support, chi3 (σ3 n) = -chi3 n)
    (h35 : ∀ n ∈ support, chi5 (σ3 n) = chi5 n)
    (h55 : ∀ n ∈ support, chi5 (σ5 n) = -chi5 n) :
    twistedTraceMoment S support coefficient
        (octantWeight e2 e3 e5 chi2 chi3 chi5) =
      (1 / 8 : ℝ) *
        Matrix.trace (completeHeckeOperator S support coefficient *
          completeHeckeOperator S support coefficient) := by
  have z2 := twistedTraceMoment_eq_zero_of_swap S hmem2 hinv2 h22 hcoef2 hgram2
  have z3 := twistedTraceMoment_eq_zero_of_swap S hmem3 hinv3 h33 hcoef3 hgram3
  have z5 := twistedTraceMoment_eq_zero_of_swap S hmem5 hinv5 h55 hcoef5 hgram5
  have z23 : twistedTraceMoment S support coefficient
      (fun m ↦ chi2 m * chi3 m) = 0 :=
    twistedTraceMoment_eq_zero_of_swap S (chi := fun m ↦ chi2 m * chi3 m)
      hmem2 hinv2 (by
        intro n hn
        show chi2 (σ2 n) * chi3 (σ2 n) = -(chi2 n * chi3 n)
        rw [h22 n hn, h23 n hn]; ring) hcoef2 hgram2
  have z25 : twistedTraceMoment S support coefficient
      (fun m ↦ chi2 m * chi5 m) = 0 :=
    twistedTraceMoment_eq_zero_of_swap S (chi := fun m ↦ chi2 m * chi5 m)
      hmem2 hinv2 (by
        intro n hn
        show chi2 (σ2 n) * chi5 (σ2 n) = -(chi2 n * chi5 n)
        rw [h22 n hn, h25 n hn]; ring) hcoef2 hgram2
  have z35 : twistedTraceMoment S support coefficient
      (fun m ↦ chi3 m * chi5 m) = 0 :=
    twistedTraceMoment_eq_zero_of_swap S (chi := fun m ↦ chi3 m * chi5 m)
      hmem3 hinv3 (by
        intro n hn
        show chi3 (σ3 n) * chi5 (σ3 n) = -(chi3 n * chi5 n)
        rw [h33 n hn, h35 n hn]; ring) hcoef3 hgram3
  have z235 : twistedTraceMoment S support coefficient
      (fun m ↦ chi2 m * chi3 m * chi5 m) = 0 :=
    twistedTraceMoment_eq_zero_of_swap S
      (chi := fun m ↦ chi2 m * chi3 m * chi5 m) hmem2 hinv2 (by
        intro n hn
        show chi2 (σ2 n) * chi3 (σ2 n) * chi5 (σ2 n) =
          -(chi2 n * chi3 n * chi5 n)
        rw [h22 n hn, h23 n hn, h25 n hn]; ring) hcoef2 hgram2
  rw [octantTraceMoment_eq, twistedTraceMoment_one,
    z2, z3, z5, z23, z25, z35, z235]
  ring

/-! ## Swaps on the literal wave, and character-reversing pairings -/

/-- On indices whose nonzero coefficient occurs nowhere else in the support, a
coefficient-preserving swap fixes the index, so it cannot reverse a nonzero
character there. -/
theorem character_eq_zero_of_swap_of_injOn {support : Finset ℕ}
    {coefficient chi : ℕ → ℝ} {σ : ℕ → ℕ}
    (hinj : Set.InjOn coefficient {n | n ∈ support ∧ coefficient n ≠ 0})
    (hmem : ∀ n ∈ support, σ n ∈ support)
    (hchi : ∀ n ∈ support, chi (σ n) = -chi n)
    (hcoef : ∀ n ∈ support, coefficient (σ n) = coefficient n) :
    ∀ n ∈ support, coefficient n ≠ 0 → chi n = 0 := by
  intro n hn hc
  have hσmem : σ n ∈ {n | n ∈ support ∧ coefficient n ≠ 0} := by
    simp only [Set.mem_setOf_eq]
    exact ⟨hmem n hn, by rw [hcoef n hn]; exact hc⟩
  have hnmem : n ∈ {n | n ∈ support ∧ coefficient n ≠ 0} := by
    simp only [Set.mem_setOf_eq]
    exact ⟨hn, hc⟩
  have hfix : σ n = n := hinj hσmem hnmem (hcoef n hn)
  have h := hchi n hn
  rw [hfix] at h
  linarith

/-- Reindexing a double sum by an involution of the support in both slots. -/
theorem sum_sum_comp_involution {s : Finset ℕ} {σ : ℕ → ℕ}
    (hmem : ∀ n ∈ s, σ n ∈ s) (hinv : ∀ n ∈ s, σ (σ n) = n)
    (F : ℕ → ℕ → ℝ) :
    ∑ m ∈ s, ∑ n ∈ s, F (σ m) (σ n) = ∑ m ∈ s, ∑ n ∈ s, F m n := by
  calc
    ∑ m ∈ s, ∑ n ∈ s, F (σ m) (σ n) = ∑ m ∈ s, ∑ n ∈ s, F (σ m) n :=
      Finset.sum_congr rfl fun m _ ↦ sum_comp_involution hmem hinv (F (σ m))
    _ = ∑ m ∈ s, ∑ n ∈ s, F m n :=
      sum_comp_involution hmem hinv (fun m ↦ ∑ n ∈ s, F m n)

/-- The change of one complete trace term under a pairing of indices. -/
def pairDefect (S : InvolutedHeckeTower H p) (coefficient : ℕ → ℝ)
    (σ : ℕ → ℕ) (m n : ℕ) : ℝ :=
  coefficient m * coefficient n * waveTraceProduct S m n -
    coefficient (σ m) * coefficient (σ n) * waveTraceProduct S (σ m) (σ n)

/-- **Pairing identity.** For a character-reversing involution of the
support, the twisted complete moment is half the character-weighted pairing
defect.  No coefficient or Gram invariance is assumed. -/
theorem twistedTraceMoment_eq_half_pairDefect (S : InvolutedHeckeTower H p)
    {support : Finset ℕ} {coefficient chi : ℕ → ℝ} {σ : ℕ → ℕ}
    (hmem : ∀ n ∈ support, σ n ∈ support)
    (hinv : ∀ n ∈ support, σ (σ n) = n)
    (hchi : ∀ n ∈ support, chi (σ n) = -chi n) :
    twistedTraceMoment S support coefficient chi =
      (1 / 2 : ℝ) * ∑ m ∈ support, ∑ n ∈ support,
        chi m * pairDefect S coefficient σ m n := by
  let F : ℕ → ℕ → ℝ := fun m n ↦
    chi m * (coefficient m * coefficient n * waveTraceProduct S m n)
  have hre := sum_sum_comp_involution hmem hinv F
  have hflip : ∑ m ∈ support, ∑ n ∈ support, F (σ m) (σ n) =
      ∑ m ∈ support, ∑ n ∈ support,
        (chi m * pairDefect S coefficient σ m n - F m n) := by
    refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    show chi (σ m) * (coefficient (σ m) * coefficient (σ n) *
        waveTraceProduct S (σ m) (σ n)) =
      chi m * pairDefect S coefficient σ m n -
        chi m * (coefficient m * coefficient n * waveTraceProduct S m n)
    rw [hchi m hm]
    unfold pairDefect
    ring
  have hsub : ∑ m ∈ support, ∑ n ∈ support,
        (chi m * pairDefect S coefficient σ m n - F m n) =
      ∑ m ∈ support, ∑ n ∈ support, chi m * pairDefect S coefficient σ m n -
        ∑ m ∈ support, ∑ n ∈ support, F m n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_sub_distrib _ _
  rw [hflip, hsub] at hre
  show ∑ m ∈ support, ∑ n ∈ support, F m n = _
  linarith

/-- The twisted complete moment is bounded by half the total pairing defect. -/
theorem abs_twistedTraceMoment_le_half_pairDefect
    (S : InvolutedHeckeTower H p)
    {support : Finset ℕ} {coefficient chi : ℕ → ℝ} {σ : ℕ → ℕ}
    (hmem : ∀ n ∈ support, σ n ∈ support)
    (hinv : ∀ n ∈ support, σ (σ n) = n)
    (hchi : ∀ n ∈ support, chi (σ n) = -chi n)
    (hbound : ∀ n ∈ support, |chi n| ≤ 1) :
    |twistedTraceMoment S support coefficient chi| ≤
      (1 / 2 : ℝ) * ∑ m ∈ support, ∑ n ∈ support,
        |pairDefect S coefficient σ m n| := by
  rw [twistedTraceMoment_eq_half_pairDefect S hmem hinv hchi, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  gcongr
  calc
    |∑ m ∈ support, ∑ n ∈ support, chi m * pairDefect S coefficient σ m n| ≤
        ∑ m ∈ support, |∑ n ∈ support, chi m * pairDefect S coefficient σ m n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ support, ∑ n ∈ support, |chi m * pairDefect S coefficient σ m n| :=
      Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ support, ∑ n ∈ support, |pairDefect S coefficient σ m n| :=
      Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n _ ↦ by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hbound m hm)

#print axioms twistedTraceMoment_one
#print axioms twistedTraceMoment_add
#print axioms twistedTraceMoment_smul
#print axioms sum_comp_involution
#print axioms twistedTraceMoment_eq_zero_of_swap
#print axioms reverses_mul_of_preserves
#print axioms octantTraceMoment_eq
#print axioms octantTraceMoment_eq_eighth_of_swaps
#print axioms character_eq_zero_of_swap_of_injOn
#print axioms sum_sum_comp_involution
#print axioms twistedTraceMoment_eq_half_pairDefect
#print axioms abs_twistedTraceMoment_le_half_pairDefect

end

end RHClose.KreinHeckeTwistedMoment
