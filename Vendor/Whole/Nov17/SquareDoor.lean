-- VENDORED from intake/raw/plans_2026-11-17/additive_overdraft/SquareDoor.lean@2ef63084d (whole file, sealed as it is; source sha256 6c383a107895a35d33a7c646cf32824e51791e15142cd08f44c888f018f0339f): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own (hint H105). The thesis's per-prime-power squares as doors on this record's Weil form, and the photon
-- weight of a completion of the sealed Euler-completed kernel `Ex` (each prime `≤ x` as its whole local factor; by the
-- intake `RH.Sections.Ex_eq_archKernel_sub_logDeriv` it is the archimedean kernel minus `2 Re` of the Grassmann
-- determinant's logarithmic derivative). Imports sealed modules only.
import Mathlib
import Definitions.Def_RH_Thesis_WeilForm
import Definitions.Def_RH_Thesis_Transfer
import Definitions.Def_RH_Thesis_PhotonFree
import Definitions.Def_RH_Lattice_WeilCohnElkies
import Theorems.Thm_RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integral_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cossum_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Ex
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Kx
import Theorems.Thm_RH_Stitch_B2_photonFree_le_two
import Theorems.Thm_RH_Thesis_PhotonFree_zeta_ne_zero_of_photonFree
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

set_option autoImplicit false
noncomputable section

namespace RH.Sections.SquareDoor

open RH.Thesis RH.Hammer.WeilCohnElkies MeasureTheory
open scoped ArithmeticFunction

/-- The archimedean part of the Weil form, `(1/π) ∫₀^∞ ĝ(τ)² k(τ) dτ`. -/
def archPart (g : ℝ → ℝ) : ℝ := (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ

/-- The window of the square of the lag `log n` at level `x`: the points `w` with `w` and `w + log n` in `[−a, a]`,
`a = log x / 2`. -/
def lagSet (x : ℝ) (n : ℕ) : Set ℝ := Set.Icc (-(Real.log x / 2)) (Real.log x / 2 - Real.log n)

/-- The thesis's square of the lag `log n` at split `½`, `∫_{lagSet} (g(w) − g(w + log n))²`. -/
def sq (x : ℝ) (g : ℝ → ℝ) (n : ℕ) : ℝ := ∫ w in lagSet x n, (g w - g (w + Real.log n)) ^ 2

/-- Its occupancy (its diagonal part), `∫_{lagSet} (g(w)² + g(w + log n)²)`. -/
def occ (x : ℝ) (g : ℝ → ℝ) (n : ℕ) : ℝ := ∫ w in lagSet x n, (g w ^ 2 + g (w + Real.log n) ^ 2)

/-- The thesis's residual `R = B − A_∞ − D`: pole term plus archimedean part minus the squares' occupancy. -/
def squareResidual (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + archPart g - ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * occ x g n

lemma weight_nonneg (n : ℕ) : 0 ≤ Λ n / Real.sqrt (n : ℝ) :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

lemma sq_nonneg' (x : ℝ) (g : ℝ → ℝ) (n : ℕ) : 0 ≤ sq x g n :=
  setIntegral_nonneg measurableSet_Icc fun _ _ => sq_nonneg _

/-- On a level-`x` window the autocorrelation at a lag `u ≥ 0` lives on the lag's window. -/
lemma autocorr_eq_setIntegral {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    autocorr g (Real.log n) = ∫ w in lagSet x n, g w * g (w + Real.log n) := by
  unfold autocorr
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro w hw
  simp only [lagSet, Set.mem_Icc, not_and_or, not_le] at hw
  rcases hw with hw | hw
  · have : Real.log x / 2 < |w| := lt_of_lt_of_le (by linarith) (neg_le_abs w)
    rw [hg.support w this, zero_mul]
  · have : Real.log x / 2 < |w + Real.log n| := lt_of_lt_of_le (by linarith) (le_abs_self _)
    rw [hg.support _ this, mul_zero]

/-- **The square is its occupancy minus twice the cross term.** On a level-`x` window,
`sq x g n = occ x g n − 2 · autocorr g (log n)`.
Proof path: the identity `A = R + Σ_n d_n†d_n` of the thesis's receipt 033 on this record's form, lag by lag. -/
theorem sq_eq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (n : ℕ) :
    sq x g n = occ x g n - 2 * autocorr g (Real.log n) := by
  have hc : Continuous g := hg.smooth.continuous
  have hcs : Continuous fun w => g (w + Real.log n) := hc.comp (continuous_id.add continuous_const)
  have h1 : IntegrableOn (fun w => g w ^ 2 + g (w + Real.log n) ^ 2) (lagSet x n) :=
    ((hc.pow 2).add (hcs.pow 2)).integrableOn_Icc
  have h2 : IntegrableOn (fun w => 2 * (g w * g (w + Real.log n))) (lagSet x n) :=
    (continuous_const.mul (hc.mul hcs)).integrableOn_Icc
  rw [autocorr_eq_setIntegral hg n, sq, occ, ← integral_const_mul, ← integral_sub h1 h2]
  congr 1; ext w; ring

/-- **The thesis's assembly, exactly.** On a level-`x` window,
`weilForm x g = squareResidual x g + Σ_{n ≤ x} Λ(n) n^{−1/2} · sq x g n`.
Proof path: the Weil form is the residual `R` plus the per-prime-power squares, each nonnegative. -/
theorem weilForm_eq_squareResidual_add {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) :
    weilForm x g = squareResidual x g + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * sq x g n := by
  have e : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * sq x g n
      = Λ n / Real.sqrt (n : ℝ) * occ x g n - 2 * (Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log n)) := by
    intro n _; rw [sq_eq hg n]; ring
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, ← Finset.mul_sum]
  unfold squareResidual weilForm primeComb archPart
  ring

/-- **The additive door at one level.** If the thesis's residual `R` (pole term plus archimedean part minus the
occupancy of the per-prime-power squares) is nonnegative on every photon-free level-`x` window, `PFLevel x` holds.
Proof path: receipt 033's form of the level statement; its input is measured false from `x = 2.6` on (the occupancy at
the window edge, `Σ_{n<x} Λ(n) n^{−1/2}`, exceeds what the archimedean part pays). -/
theorem pfLevel_of_squareResidual {x : ℝ}
    (h : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ squareResidual x g) :
    RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  rw [weilForm_eq_squareResidual_add hg]
  have : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * sq x g n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (weight_nonneg n) (sq_nonneg' x g n)
  linarith [h g hg hM]

/-- **The shared-diagonal door at one level.** If one constant `δ` dominates the prime side,
`2 Σ_{n ≤ x} Λ(n) n^{−1/2} A_g(log n) ≤ δ ∫ g²`, and the archimedean part pays it, `δ ∫ g² ≤ archPart g`, on every
photon-free level-`x` window, `PFLevel x` holds.
Proof path: the prime side entering with one diagonal for all primes (by the Carathéodory–Toeplitz / Krein reading,
the least constant of a far completion of the prime kernel alone); its two inputs are measured incompatible from
`x = 3` on. -/
theorem pfLevel_of_shared_diagonal {x δ : ℝ}
    (hP : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 2 * primeComb x g ≤ δ * ∫ w, g w ^ 2)
    (hA : ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → δ * ∫ w, g w ^ 2 ≤ archPart g) :
    RH.Thesis.Transfer.PFLevel x := by
  intro g hg hM
  have e : weilForm x g = 2 * poleMoment g ^ 2 + archPart g - 2 * primeComb x g := by
    unfold weilForm archPart; ring
  rw [e, hM]
  linarith [hP g hg hM, hA g hg hM]

/-- **A completion of `Ex` against the whole form.** For `x > 1`: frequencies `s_j > log x` with weights `d_j` and a
photon weight `c` making `Ex x τ + Σ_j d_j cos(τ s_j) + c · photonK (log x) τ ≥ 0` for every `τ > 0` give
`(2 − c) · poleMoment g² ≤ weilForm x g` on every level-`x` window.
Proof path: the input of the sealed `pfLevel_of_magicP` (the sections door `pfLevel_of_grass_completion` through the
Grassmann determinant) seen off the photon-free windows: the far frequencies read nothing, the photon kernel reads the
pole, so the photon weight cannot leave `2` by more than the level's margin. -/
theorem weilForm_ge_of_Ex_completion {x : ℝ} (hx : 1 < x) {M : ℕ} (d s : Fin M → ℝ)
    (hs : ∀ j, Real.log x < s j) (c : ℝ)
    (h : ∀ τ : ℝ, 0 < τ → 0 ≤ Ex x τ + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ)
    {g : ℝ → ℝ} (hg : IsWindow x g) :
    (2 - c) * poleMoment g ^ 2 ≤ weilForm x g := by
  set D : ℝ → ℝ := fun τ => ∑ j, d j * Real.cos (τ * s j) with hDdef
  have hK := integrableOn_sq_Ex hg
  have hD := integrableOn_sq_cossum hg d s
  have hD0 := spectral_cossum_far hg d s hs
  obtain ⟨hP, hP0⟩ := photon_reads_pole hg (le_refl (Real.log x))
  have hsum : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + c * photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Ex x τ)
        + (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * D τ)
        + c * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK (Real.log x) τ := by
    have h3 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ) (Set.Ioi 0) :=
      hK.add hD
    have h4 : IntegrableOn (fun τ => c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) (Set.Ioi 0) :=
      hP.const_mul c
    calc ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + c * photonK (Real.log x) τ)
        = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ)
            + c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ)) := by congr 1; ext τ; ring
      _ = (∫ τ in Set.Ioi (0:ℝ), (cosTransform g τ ^ 2 * Ex x τ + cosTransform g τ ^ 2 * D τ))
            + ∫ τ in Set.Ioi (0:ℝ), c * (cosTransform g τ ^ 2 * photonK (Real.log x) τ) := integral_add h3 h4
      _ = _ := by rw [integral_add hK hD, integral_const_mul]
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Ex x τ + D τ + c * photonK (Real.log x) τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (h τ hτ)
  rw [hsum, hD0, hP0, integral_sq_Ex hx hg] at hnn
  have hKx := integrableOn_sq_Kx hg
  have hsplit : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx x τ + 2 * photonK (Real.log x) τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ)
        + 2 * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK (Real.log x) τ := by
    rw [← integral_const_mul, ← integral_add hKx (hP.const_mul 2)]
    congr 1; ext τ; ring
  rw [weilForm_eq_kernel_photon hg, hsplit, hP0]
  set I := ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx x τ
  set P := poleMoment g ^ 2
  have hpi := Real.pi_pos
  have key : 1 / Real.pi * (I + 2 * (Real.pi * P)) - (2 - c) * P = (I + c * (Real.pi * P)) / Real.pi := by
    field_simp; ring
  have hq : 0 ≤ (I + c * (Real.pi * P)) / Real.pi := div_nonneg (by linarith) hpi.le
  linarith

/-- **The pole block's door.** If at every level `x > 2` the Euler-completed kernel `Ex x` has a completion by
frequencies beyond `log x` with photon weight at most `2`, the whole Weil form is nonnegative at every level and the
Riemann hypothesis holds.
Proof path: the sections route (`riemannHypothesis_of_grass_completions`, the sealed `riemannHypothesis_of_magicP`)
with the photon at its natural weight, which the measured margins force: each level then holds with its pole term
(`weilForm_ge_of_Ex_completion`), not only on photon-free windows. -/
theorem riemannHypothesis_of_pinned_completions
    (H : ∀ x : ℝ, 2 < x → ∃ (M : ℕ) (d s : Fin M → ℝ) (c : ℝ), (∀ j, Real.log x < s j) ∧ c ≤ 2 ∧
      ∀ τ : ℝ, 0 < τ → 0 ≤ Ex x τ + ∑ j, d j * Real.cos (τ * s j) + c * photonK (Real.log x) τ) :
    _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  apply RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
  intro x hx g hg hM
  rcases le_or_gt x 2 with h2 | h2
  · exact RH.Stitch.B2.photonFree_le_two x hx h2 g hg hM
  · obtain ⟨M, d, s, c, hs, hc, hk⟩ := H x h2
    have hb := weilForm_ge_of_Ex_completion hx d s hs c hk hg
    have : 0 ≤ (2 - c) * poleMoment g ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **The additive door.** If at every level `x > 2` the thesis's residual is nonnegative on photon-free windows, the
Riemann hypothesis holds.
Proof path: receipt 033's Conjecture-Q shape (the Weil form as a residual plus per-prime-power squares) as a door onto
the sealed photon-free route; its input fails from `x = 2.6` on (`2026-11-17_additive_overdraft`). -/
theorem riemannHypothesis_of_squareResiduals
    (H : ∀ x : ℝ, 2 < x → ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 0 ≤ squareResidual x g) :
    _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  apply RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
  intro x hx g hg hM
  rcases le_or_gt x 2 with h2 | h2
  · exact RH.Stitch.B2.photonFree_le_two x hx h2 g hg hM
  · exact pfLevel_of_squareResidual (H x h2) g hg hM

/-- **The shared-diagonal door.** If at every level `x > 2` one constant dominates the prime side and the archimedean
part pays it on photon-free windows, the Riemann hypothesis holds.
Proof path: the prime side entering with one diagonal for all primes, as a door onto the sealed photon-free route; its
two inputs are measured incompatible from `x = 3` on (`2026-11-17_additive_overdraft`). -/
theorem riemannHypothesis_of_shared_diagonals
    (H : ∀ x : ℝ, 2 < x → ∃ δ : ℝ,
      (∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → 2 * primeComb x g ≤ δ * ∫ w, g w ^ 2) ∧
      (∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 → δ * ∫ w, g w ^ 2 ≤ archPart g)) :
    _root_.RiemannHypothesis := by
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  apply RH.Thesis.PhotonFree.zeta_ne_zero_of_photonFree
  intro x hx g hg hM
  rcases le_or_gt x 2 with h2 | h2
  · exact RH.Stitch.B2.photonFree_le_two x hx h2 g hg hM
  · obtain ⟨δ, hP, hA⟩ := H x h2
    exact pfLevel_of_shared_diagonal hP hA g hg hM

end RH.Sections.SquareDoor

#print axioms RH.Sections.SquareDoor.weilForm_eq_squareResidual_add
#print axioms RH.Sections.SquareDoor.riemannHypothesis_of_pinned_completions
#print axioms RH.Sections.SquareDoor.riemannHypothesis_of_squareResiduals
#print axioms RH.Sections.SquareDoor.riemannHypothesis_of_shared_diagonals
