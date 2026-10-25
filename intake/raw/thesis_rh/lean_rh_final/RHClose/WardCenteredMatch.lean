import RHClose.CoherentShellMatch
import RHClose.PhotonWardCentering

/-!
# WardCenteredMatch -- Ward centering defeats NEITHER invariant of the `CoherentShellMatch` negative

`CoherentShellMatch` reports a documented negative: the coherent Hecke trace square
(`GoldenHorizonTraceClose.coherentHorizonTraceSquare`, a **Gram** form) is not the double-shell
covariance (`GoldenHorizonCovarianceQuadrature.compactHorizonPairCovariance`, a **graph-Laplacian**
form in Mathlib's nomenclature, `SimpleGraph.lapMatrix_toLinearMap₂'`).  Two of the three separating
invariants are:

1. the covariance has **no diagonal** (`compactHorizonPairCovariance_eq_sum_erase`), while the
   coherent tooth diagonal is `packing + horizonExcess` (`coherentDiagonal_latticeWindow`);
2. the covariance **annihilates constants** (`compactHorizonPairCovariance_const`), while the Gram
   form vanishes only when the assembled operator does
   (`constantProfile_match_forces_operator_zero`).

`PhotonWardCentering` makes the assembled coherent operator kill the all-ones photon exactly
(`centeredCoherentHorizonOperator_kills_photon`), changing only the `T₁ = I` coefficient.  This
module tests, in the kernel, whether that centering supplies invariant 2, or 1, or both.

## The answer: neither.  The two "constants" live in different index sets

Ward centering annihilates the all-ones vector of the **Brandt class index** `Fin H`:
`A_c *ᵥ 𝟙_{Fin H} = 0`.  The Laplacian invariant of the covariance is about constants in the
**shell/tooth index** `n ∈ Ico 1 p`, the index the profile `g (horizonDistance P n)` runs over.
These are different vectors in different spaces, and centering relates them not at all.

* **Question 1 -- constants.**  No.  `centeredCoherentTraceSquare_eq_zero_iff` : the centered Gram
  vanishes *iff* the centered operator vanishes -- centering changes nothing about that equivalence,
  because a trace square is a squared norm in the reciprocal-Eichler coordinates
  (`OctantTowerNull.completeHeckeOperator_eq_zero_of_trace_sq_eq_zero`).  Sharper, and
  unconditional: `centeredCoherentTraceSquare_pos_of_toothConstant` shows the centered Gram is
  **strictly positive** on every nonzero constant tooth profile.  The mechanism is arithmetic and
  needs no nondegeneracy hypothesis: `HeckeTower.T_one` puts `1` and `HeckeTower.nonneg` puts `≥ 0`
  on the diagonal, so `∑_{n ∈ Ico 1 p} T_n` has a diagonal entry `≥ 1` and cannot cancel.
  Consequently `centered_constantProfile_match_forces_operator_zero` is the verbatim analogue of
  `CoherentShellMatch.constantProfile_match_forces_operator_zero`: invariant 2 survives centering
  untouched, and `no_centered_constantProfile_match_of_toothConstant` turns it into an outright
  contradiction on tooth-constant profiles.
  `lapTwo_mulVec_ones` / `lapTwo_traceSquare` exhibit the whole mechanism in two numbers: the `K₂`
  graph Laplacian `!![1,-1;-1,1]` annihilates constants **as an operator** and still has trace
  square `4 ≠ 0`.  "Kills the all-ones vector" and "vanishes as a quadratic form" are simply not the
  same condition.

* **Question 2 -- the diagonal.**  Untouched except at the single identity tooth.  Exactly:
  `coherentDiagonal_wardCentered` gives, for every base coefficient `c`,

  `coherentDiagonal S (wardCentered c) = coherentDiagonal S c − μ·(2·α·c₁ − μ)·tr(T₁T₁)`,

  with `α = identityCoherentAmplitude p` and `μ = coherentHorizonWardMoment p c`; and on the lattice
  window `coherentDiagonal_wardCentered_latticeWindow` gives

  `= (packing + horizonExcess) − (1 + 1/cosh(u₁/2))·toothPolyaWeight p f 1 + (α·w₁ − μ)²·tr(T₁T₁)`.

  So centering deletes exactly one tooth's worth of diagonal -- the `n = 1` term -- and replaces it
  by another nonnegative square.  `packing + horizonExcess` over every tooth `n ≥ 2` is carried over
  verbatim (`coherentDiagonal_wardCentered_latticeWindow_ge`), while the covariance still has no
  diagonal at all.  Invariant 1 survives, short by one tooth.

* **Question 3 -- the verdict.**  Centering defeats neither invariant, so the identification still
  fails.  The surviving obstruction is stated exactly, in `CoherentShellMatch`'s own shape, by
  `centered_match_forces_diagonal` and `centered_match_forces_packing_sub_identityTooth_le`: a match
  would still make the entire packing plus excess, less the single identity tooth, be supplied by
  off-diagonal Brandt interference alone.

NOT proved here, and not claimed: any match; any continuum limit; anything about the class
remainder.  Nothing in `PhotonWardCentering` or `JacquetLanglandsAdelicLift` is weakened -- centering
remains exactly what those files say it is (the finite scalar equation removing the photon line), it
is merely shown not to be what this route needed.  No `sorry`, no new axiom.
-/

namespace RHClose.WardCenteredMatch

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.CompleteWaveTraceStitch
open RHClose.GoldenHorizonMirrorBoost
open RHClose.GoldenHorizonRelativeKernel
open RHClose.GoldenHorizonTraceClose
open RHClose.GoldenHorizonCovarianceQuadrature
open RHClose.OctantTowerNear
open RHClose.OctantTowerNull
open RHClose.LatticeWindow
open RHClose.LatticeWindowHorizonExcess
open RHClose.PhotonWardCentering
open RHClose.CoherentShellMatch

noncomputable section

variable {H p : ℕ}

/-- The trace square of the **Ward-centered** coherent all-tooth operator: the object the idea
under test proposes in place of `coherentHorizonTraceSquare`. -/
def centeredCoherentTraceSquare (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) : ℝ :=
  coherentHorizonTraceSquare S (wardCenteredHorizonCoefficient S c)

/-! ## Question 1 -- does centering supply the Laplacian "annihilates constants" invariant? -/

/-- The centered trace square is still a squared norm, hence nonnegative. -/
theorem centeredCoherentTraceSquare_nonneg (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (c : ℕ → ℝ) :
    0 ≤ centeredCoherentTraceSquare S c :=
  coherentHorizonTraceSquare_nonneg S M (wardCenteredHorizonCoefficient S c)

/-- **Centering does not change the vanishing criterion.**  The centered Gram form is zero exactly
when the centered assembled operator is zero.  A Laplacian form, by contrast, is zero on constants
while its matrix is very much nonzero. -/
theorem centeredCoherentTraceSquare_eq_zero_iff (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (c : ℕ → ℝ) :
    centeredCoherentTraceSquare S c = 0 ↔
      completeHeckeOperator S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c)) = 0 := by
  constructor
  · intro h
    exact completeHeckeOperator_eq_zero_of_trace_sq_eq_zero S M (Finset.Ico 1 p)
      (coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c)) h
  · intro h
    unfold centeredCoherentTraceSquare coherentHorizonTraceSquare
    rw [h]
    simp

/-- **A centered constant-profile match is still degenerate.**  Verbatim analogue of
`CoherentShellMatch.constantProfile_match_forces_operator_zero`: centering buys nothing here. -/
theorem centered_constantProfile_match_forces_operator_zero
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (c : ℕ → ℝ)
    (R : ℝ) (P : ℕ) (rho : ℝ → ℝ) (k : ℝ)
    (hmatch : centeredCoherentTraceSquare S c =
      compactHorizonPairCovariance R P rho (fun _ => k)) :
    completeHeckeOperator S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c)) = 0 := by
  refine (centeredCoherentTraceSquare_eq_zero_iff S M c).mp ?_
  rw [hmatch, compactHorizonPairCovariance_const]

/-- The identity tooth puts a `1` on the diagonal and every other tooth is a nonnegative count, so
the all-tooth sum of Hecke matrices cannot cancel on the diagonal.  `HeckeTower.T_one` and
`HeckeTower.nonneg` are the only inputs. -/
theorem one_le_sum_realHeckeMatrix_diag (S : InvolutedHeckeTower H p) (i : Fin H) :
    1 ≤ ∑ n ∈ Finset.Ico 1 p, realHeckeMatrix S n i i := by
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 p :=
    Finset.mem_Ico.mpr ⟨le_rfl, S.level_prime.one_lt⟩
  have hone : realHeckeMatrix S 1 i i = 1 := by
    simp [realHeckeMatrix, S.toHeckeTower.T_one, Matrix.one_apply_eq]
  have hnn : ∀ n ∈ Finset.Ico 1 p, 0 ≤ realHeckeMatrix S n i i := by
    intro n _
    have hz : (0 : ℤ) ≤ S.toHeckeTower.T n i i := S.toHeckeTower.nonneg n i i
    have : (0 : ℝ) ≤ ((S.toHeckeTower.T n i i : ℤ) : ℝ) := by exact_mod_cast hz
    simpa [realHeckeMatrix] using this
  calc (1 : ℝ) = realHeckeMatrix S 1 i i := hone.symm
    _ ≤ ∑ n ∈ Finset.Ico 1 p, realHeckeMatrix S n i i := Finset.single_le_sum hnn h1mem

/-- **The answer to question 1, sharply: no.**  On every nonzero *constant tooth profile* -- a
constant in the same index the covariance's profile runs over -- the Ward-centered trace square is
strictly positive.  A Laplacian form is zero there.  No nondegeneracy hypothesis is used: the
identity tooth's `1` cannot be cancelled by the nonnegative counts of the other teeth. -/
theorem centeredCoherentTraceSquare_pos_of_toothConstant
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H)
    (c : ℕ → ℝ) (k : ℝ) (hk : k ≠ 0)
    (hconst : ∀ n ∈ Finset.Ico 1 p,
      coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c) n = k) :
    0 < centeredCoherentTraceSquare S c := by
  have hne : completeHeckeOperator S (Finset.Ico 1 p)
      (coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c)) ≠ 0 := by
    intro hzero
    have hentry : completeHeckeOperator S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c))
          ⟨0, hH⟩ ⟨0, hH⟩ =
        k * ∑ n ∈ Finset.Ico 1 p, realHeckeMatrix S n ⟨0, hH⟩ ⟨0, hH⟩ := by
      unfold completeHeckeOperator
      rw [Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp [hconst n hn]
    have hX := one_le_sum_realHeckeMatrix_diag S (⟨0, hH⟩ : Fin H)
    have hXne : (∑ n ∈ Finset.Ico 1 p, realHeckeMatrix S n ⟨0, hH⟩ ⟨0, hH⟩) ≠ 0 := by
      intro h
      rw [h] at hX
      linarith
    have hprod : k * ∑ n ∈ Finset.Ico 1 p, realHeckeMatrix S n ⟨0, hH⟩ ⟨0, hH⟩ ≠ 0 :=
      mul_ne_zero hk hXne
    apply hprod
    rw [← hentry, hzero]
    simp
  rcases (centeredCoherentTraceSquare_nonneg S M c).lt_or_eq with h | h
  · exact h
  · exact absurd ((centeredCoherentTraceSquare_eq_zero_iff S M c).mp h.symm) hne

/-- **The two "constants", side by side.**  The centered operator annihilates the all-ones vector of
the Brandt class index `Fin H` *and* its Gram form is strictly positive on the constant tooth
profile.  This is the exact statement that Ward centering does not touch invariant 2. -/
theorem centering_kills_photon_but_not_toothConstants
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H)
    (c : ℕ → ℝ) (k : ℝ) (hk : k ≠ 0)
    (hconst : ∀ n ∈ Finset.Ico 1 p,
      coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c) n = k) :
    completeHeckeOperator S (Finset.Ico 1 p)
        (coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c)) *ᵥ
        (fun _ => (1 : ℝ)) = 0 ∧
      0 < centeredCoherentTraceSquare S c :=
  ⟨centeredCoherentHorizonOperator_kills_photon S c,
    centeredCoherentTraceSquare_pos_of_toothConstant S M hH c k hk hconst⟩

/-- **No centered constant-profile match exists at all** on a tooth-constant profile: the match would
force the Gram form to vanish, and it is strictly positive. -/
theorem no_centered_constantProfile_match_of_toothConstant
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H)
    (c : ℕ → ℝ) (k : ℝ) (hk : k ≠ 0)
    (hconst : ∀ n ∈ Finset.Ico 1 p,
      coherentHorizonCoefficient p (wardCenteredHorizonCoefficient S c) n = k)
    (R : ℝ) (P : ℕ) (rho : ℝ → ℝ) (kappa : ℝ)
    (hmatch : centeredCoherentTraceSquare S c =
      compactHorizonPairCovariance R P rho (fun _ => kappa)) :
    False := by
  have hpos := centeredCoherentTraceSquare_pos_of_toothConstant S M hH c k hk hconst
  have hzero : centeredCoherentTraceSquare S c = 0 := by
    rw [hmatch, compactHorizonPairCovariance_const]
  linarith

/-! ### The mechanism in two numbers: an operator can kill constants and have a nonzero Gram -/

/-- The `K₂` graph Laplacian annihilates the all-ones vector, as every graph Laplacian does
(`Mathlib/Combinatorics/SimpleGraph/LapMatrix.lean`). -/
theorem lapTwo_mulVec_ones :
    !![(1 : ℝ), -1; -1, 1] *ᵥ (fun _ => (1 : ℝ)) = 0 := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- ... and its trace square is `4`, not `0`.  Killing the all-ones vector as an **operator** is not
vanishing as a **quadratic form**; this is the whole of why Ward centering cannot supply invariant
2. -/
theorem lapTwo_traceSquare :
    Matrix.trace (!![(1 : ℝ), -1; -1, 1] * !![(1 : ℝ), -1; -1, 1]) = 4 := by
  simp [Matrix.trace_fin_two]
  norm_num

/-! ## Question 2 -- what centering does to the tooth diagonal -/

/-- **The exact diagonal identity.**  Centering alters the coefficient only at `n = 1`
(`wardCenteredHorizonCoefficient_of_ne_one`), so the tooth diagonal moves by exactly one scalar,
carried by the identity tooth's own trace `tr(T₁T₁)`. -/
theorem coherentDiagonal_wardCentered (S : InvolutedHeckeTower H p) (c : ℕ → ℝ) :
    coherentDiagonal S (wardCenteredHorizonCoefficient S c) =
      coherentDiagonal S c -
        coherentHorizonWardMoment p c *
          (2 * identityCoherentAmplitude p * c 1 - coherentHorizonWardMoment p c) *
          waveTraceProduct S 1 1 := by
  classical
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 p :=
    Finset.mem_Ico.mpr ⟨le_rfl, S.level_prime.one_lt⟩
  have hαne : forwardHorizonAmplitude (horizonDistance p 1) +
      reflectedHorizonAmplitude (horizonDistance p 1) ≠ 0 := by
    have hpos := identityCoherentAmplitude_pos p
    unfold identityCoherentAmplitude at hpos
    exact hpos.ne'
  have hpoint : ∀ n ∈ Finset.Ico 1 p,
      (forwardHorizonAmplitude (horizonDistance p n) +
            reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 *
          wardCenteredHorizonCoefficient S c n ^ 2 * waveTraceProduct S n n =
        (forwardHorizonAmplitude (horizonDistance p n) +
              reflectedHorizonAmplitude (horizonDistance p n)) ^ 2 *
            c n ^ 2 * waveTraceProduct S n n -
          (if n = 1 then
            coherentHorizonWardMoment p c *
              (2 * identityCoherentAmplitude p * c 1 - coherentHorizonWardMoment p c) *
              waveTraceProduct S 1 1
          else 0) := by
    intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      have hval : wardCenteredHorizonCoefficient S c 1 =
          c 1 - coherentHorizonWardMoment p c / identityCoherentAmplitude p := by
        simp [wardCenteredHorizonCoefficient]
      have hif : (if (1 : ℕ) = 1 then
            coherentHorizonWardMoment p c *
              (2 * identityCoherentAmplitude p * c 1 - coherentHorizonWardMoment p c) *
              waveTraceProduct S 1 1
          else 0) =
          coherentHorizonWardMoment p c *
            (2 * identityCoherentAmplitude p * c 1 - coherentHorizonWardMoment p c) *
            waveTraceProduct S 1 1 := by
        simp
      rw [hval, hif]
      unfold identityCoherentAmplitude
      field_simp
      ring
    · simp [wardCenteredHorizonCoefficient, hn1]
  unfold coherentDiagonal
  rw [Finset.sum_congr rfl hpoint, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp
  · intro b _ hb1
    simp [hb1]
  · exact fun h => (h h1mem).elim

/-- **The centered diagonal of the lattice window, exactly.**  `packing + horizonExcess` with the
single identity tooth removed, plus one nonnegative square.  Every tooth `n ≥ 2` of the packing and
of the excess is carried over verbatim; compare `coherentDiagonal_latticeWindow`. -/
theorem coherentDiagonal_wardCentered_latticeWindow (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) :
    coherentDiagonal S (wardCenteredHorizonCoefficient S (latticeWindow S f)) =
      ((∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) + horizonExcess p f) -
          (1 + 1 / Real.cosh (horizonDistance p 1 / 2)) * toothPolyaWeight p f 1 +
        (identityCoherentAmplitude p * latticeWindow S f 1 -
            coherentHorizonWardMoment p (latticeWindow S f)) ^ 2 * waveTraceProduct S 1 1 := by
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 p :=
    Finset.mem_Ico.mpr ⟨le_rfl, S.level_prime.one_lt⟩
  have hgen := coherentDiagonal_wardCentered S (latticeWindow S f)
  have hbase := coherentDiagonal_latticeWindow S M hH f
  have hw := latticeWindow_sq_mul_trace S M hH f h1mem
  have hamp := horizonAmplitude_add_sq (horizonDistance p 1)
  have hsq : identityCoherentAmplitude p ^ 2 =
      1 + 1 / Real.cosh (horizonDistance p 1 / 2) := by
    unfold identityCoherentAmplitude
    exact hamp
  have hone : (1 + 1 / Real.cosh (horizonDistance p 1 / 2)) * toothPolyaWeight p f 1 =
      identityCoherentAmplitude p ^ 2 * latticeWindow S f 1 ^ 2 * waveTraceProduct S 1 1 := by
    rw [hsq, mul_assoc, hw]
  rw [hgen, hbase, hone]
  ring

/-- **The excess and packing over every tooth `n ≥ 2` survive centering.**  The centered diagonal is
bounded below by the whole of `packing + horizonExcess` less the single identity tooth, because the
replacement term is a square against a positive trace. -/
theorem coherentDiagonal_wardCentered_latticeWindow_ge (S : InvolutedHeckeTower H p)
    (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ) :
    ((∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) + horizonExcess p f) -
        (1 + 1 / Real.cosh (horizonDistance p 1 / 2)) * toothPolyaWeight p f 1 ≤
      coherentDiagonal S (wardCenteredHorizonCoefficient S (latticeWindow S f)) := by
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 p :=
    Finset.mem_Ico.mpr ⟨le_rfl, S.level_prime.one_lt⟩
  have hid := coherentDiagonal_wardCentered_latticeWindow S M hH f
  have htr : 0 < waveTraceProduct S 1 1 := waveTraceProduct_self_pos S M hH h1mem
  have hnn : 0 ≤ (identityCoherentAmplitude p * latticeWindow S f 1 -
      coherentHorizonWardMoment p (latticeWindow S f)) ^ 2 * waveTraceProduct S 1 1 :=
    mul_nonneg (sq_nonneg _) htr.le
  linarith

/-! ## Question 3 -- the surviving obstruction, in `CoherentShellMatch`'s own shape -/

/-- **The forced diagonal, after centering.**  A match would still make the entire tooth diagonal --
`packing + horizonExcess`, less the one identity tooth, plus the centered identity square -- be
supplied by off-diagonal Brandt interference alone, since the covariance contributes nothing on the
diagonal (`compactHorizonPairCovariance_eq_sum_erase`). -/
theorem centered_match_forces_diagonal
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ)
    (R : ℝ) (P : ℕ) (rho g : ℝ → ℝ)
    (hmatch : centeredCoherentTraceSquare S (latticeWindow S f) =
      compactHorizonPairCovariance R P rho g) :
    ((∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) + horizonExcess p f) -
          (1 + 1 / Real.cosh (horizonDistance p 1 / 2)) * toothPolyaWeight p f 1 +
        (identityCoherentAmplitude p * latticeWindow S f 1 -
            coherentHorizonWardMoment p (latticeWindow S f)) ^ 2 * waveTraceProduct S 1 1 =
      compactHorizonPairCovariance R P rho g -
        coherentOffDiagonal S (wardCenteredHorizonCoefficient S (latticeWindow S f)) := by
  have hsplit := coherentHorizonTraceSquare_eq_diagonal_add_off S
    (wardCenteredHorizonCoefficient S (latticeWindow S f))
  have hdiag := coherentDiagonal_wardCentered_latticeWindow S M hH f
  unfold centeredCoherentTraceSquare at hmatch
  rw [hmatch] at hsplit
  linarith

/-- The same conclusion with the excess and the centered identity square discharged by their own
nonnegativity: a match still requires the off-diagonal to undercut the covariance by at least the
whole packing less one tooth.  This is `CoherentShellMatch.match_forces_packing_le`, short by the
identity tooth -- the entire content Ward centering removes. -/
theorem centered_match_forces_packing_sub_identityTooth_le
    (S : InvolutedHeckeTower H p) (M : HeckeEichlerMetric S) (hH : 0 < H) (f : ℝ → ℝ)
    (R : ℝ) (P : ℕ) (rho g : ℝ → ℝ)
    (hmatch : centeredCoherentTraceSquare S (latticeWindow S f) =
      compactHorizonPairCovariance R P rho g) :
    (∑ n ∈ Finset.Ico 1 p, toothPolyaWeight p f n) -
        (1 + 1 / Real.cosh (horizonDistance p 1 / 2)) * toothPolyaWeight p f 1 ≤
      compactHorizonPairCovariance R P rho g -
        coherentOffDiagonal S (wardCenteredHorizonCoefficient S (latticeWindow S f)) := by
  have h1mem : (1 : ℕ) ∈ Finset.Ico 1 p :=
    Finset.mem_Ico.mpr ⟨le_rfl, S.level_prime.one_lt⟩
  have hid := centered_match_forces_diagonal S M hH f R P rho g hmatch
  have hex := horizonExcess_nonneg p f
  have htr : 0 < waveTraceProduct S 1 1 := waveTraceProduct_self_pos S M hH h1mem
  have hnn : 0 ≤ (identityCoherentAmplitude p * latticeWindow S f 1 -
      coherentHorizonWardMoment p (latticeWindow S f)) ^ 2 * waveTraceProduct S 1 1 :=
    mul_nonneg (sq_nonneg _) htr.le
  linarith

#print axioms centeredCoherentTraceSquare
#print axioms centeredCoherentTraceSquare_nonneg
#print axioms centeredCoherentTraceSquare_eq_zero_iff
#print axioms centered_constantProfile_match_forces_operator_zero
#print axioms one_le_sum_realHeckeMatrix_diag
#print axioms centeredCoherentTraceSquare_pos_of_toothConstant
#print axioms centering_kills_photon_but_not_toothConstants
#print axioms no_centered_constantProfile_match_of_toothConstant
#print axioms lapTwo_mulVec_ones
#print axioms lapTwo_traceSquare
#print axioms coherentDiagonal_wardCentered
#print axioms coherentDiagonal_wardCentered_latticeWindow
#print axioms coherentDiagonal_wardCentered_latticeWindow_ge
#print axioms centered_match_forces_diagonal
#print axioms centered_match_forces_packing_sub_identityTooth_le

end

end RHClose.WardCenteredMatch
