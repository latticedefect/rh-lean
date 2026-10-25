import ClassicalRH.KestenMcKay

/-!
# Kesten--McKay normalization obstruction

`ClassicalRH.KestenMcKay.SerreWeakConvergence` compares a normalized empirical
average with an integral against the project's unnormalized `kmDensity`.  This
file gives a bounded internal test of that normalization, without evaluating
the total Kesten--McKay mass and without changing the existing definition.

The constant test function forces the proposed limiting mass to be at most
one: at every finite level its normalized empirical mass is either zero
(`n p = 0`) or one.  At `q = 2`, however, the scaled density is pointwise at
least one on `[-1,1]`, so its mass on `[-2,2]` is at least two.  Consequently
no eigenvalue family satisfies the current `SerreWeakConvergence 2`.

The lower bound uses only the displayed definition of `kmDensity`, elementary
square-root algebra, `KestenMcKay.kmWeight_continuousOn` for integrability, and
monotonicity of the set integral.  It does not rely on the source comment that
the full density has mass `2*pi`, and it makes no assertion about a corrected
normalization or RH.

Corpus search before drafting: `setIntegral_mono_on`,
`setIntegral_mono_set`, `Real.volume_Icc`, `le_of_tendsto`, constant finite
sums, and Kesten--McKay mass/normalization lemmas were searched across
`RHClose/`, `RiemannHypothesis/`, `ClassicalRH/`, the vendored
`SpherePacking/` tree, and Mathlib.  The reusable ingredients are the two set
integral monotonicity lemmas, `Real.volume_Icc`, and
`ClassicalRH.KestenMcKay.kmWeight_continuousOn`; no existing theorem states
this normalization obstruction.

Verification: the direct selected-file check passed with two Lean threads and
the 4096 MiB cap, writing explicit `.olean` and `.ilean` artifacts.  All seven
public declarations report only `propext`, `Classical.choice`, and
`Quot.sound`; there is no `sorry`, added axiom, or `native_decide`.  No MCP,
full build, dependency regeneration, or Sage process was run; independent MCP
review remains with the root task.
-/

namespace RHClose.KestenMcKayNormalizationObstruction

open MeasureTheory Filter Topology Set
open ClassicalRH.KestenMcKay

noncomputable section

/-- The mass on the scaled Kesten--McKay coordinate used on the right side of
`SerreWeakConvergence`. -/
noncomputable def scaledKMMass (q : ℝ) : ℝ :=
  ∫ x in Set.Icc (-2 : ℝ) 2, kmWeight q (Real.sqrt q) x

/-- The left side of the constant-function weak-convergence test at a finite
empirical dimension.  It is zero in dimension zero and one otherwise. -/
noncomputable def empiricalConstantMass (n : ℕ) : ℝ :=
  (1 / (n : ℝ)) * ∑ _j : Fin n, (1 : ℝ)

/-- A normalized finite constant mass is always at most one, including the
zero-dimensional case. -/
theorem empiricalConstantMass_le_one (n : ℕ) : empiricalConstantMass n ≤ 1 := by
  unfold empiricalConstantMass
  by_cases hn : n = 0
  · simp [hn]
  · simp [Finset.sum_const, Fintype.card_fin, hn]

/-- The constant test function makes mass at most one a necessary condition
for the current `SerreWeakConvergence` definition.  No eventual positivity of
the empirical dimensions is needed. -/
theorem scaledKMMass_le_one_of_serre
    (q : ℝ) (n : ℕ → ℕ) (eigenvalues : (p : ℕ) → Fin (n p) → ℝ)
    (hconv : SerreWeakConvergence q n eigenvalues) :
    scaledKMMass q ≤ 1 := by
  have hlim := hconv (fun _ : ℝ => (1 : ℝ)) continuous_const
    ⟨1, fun x => by simp⟩
  have hlim' : Tendsto (fun p => empiricalConstantMass (n p)) atTop
      (nhds (scaledKMMass q)) := by
    simpa [empiricalConstantMass, scaledKMMass, kmWeight] using hlim
  exact le_of_tendsto hlim'
    (Filter.Eventually.of_forall fun p => empiricalConstantMass_le_one (n p))

/-- At `q = 2`, the scaled Kesten--McKay weight is at least one throughout
`[-1,1]`.  This is a deliberately coarse bound; it avoids computing the exact
total mass. -/
theorem one_le_kmWeight_two {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    1 ≤ kmWeight 2 (Real.sqrt 2) x := by
  have hx_sq : x ^ 2 ≤ 1 := by
    have hxlo := hx.1
    have hxhi := hx.2
    nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  have hsqrt_sq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set y : ℝ := (x * Real.sqrt 2) ^ 2 with hy
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hy2 : y ≤ 2 := by
    rw [hy, mul_pow, hsqrt_sq]
    nlinarith
  have hrad : 0 ≤ 8 - y := by linarith
  have hden : 0 < 9 - y := by linarith
  have hsqrt_rad_sq : Real.sqrt (8 - y) ^ 2 = 8 - y := Real.sq_sqrt hrad
  have hright0 : 0 ≤ 3 * Real.sqrt (8 - y) * Real.sqrt 2 := by positivity
  have hleft0 : 0 ≤ 9 - y := hden.le
  have hy_sq : y ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg hy0 (sub_nonneg.mpr hy2)]
  have hsq : (9 - y) ^ 2 ≤ (3 * Real.sqrt (8 - y) * Real.sqrt 2) ^ 2 := by
    nlinarith [hsqrt_rad_sq, hsqrt_sq]
  have hnum : 9 - y ≤ 3 * Real.sqrt (8 - y) * Real.sqrt 2 :=
    (sq_le_sq₀ hleft0 hright0).mp hsq
  unfold kmWeight kmDensity
  rw [← hy, if_pos ⟨by nlinarith, by nlinarith⟩]
  norm_num
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  simpa only [one_mul] using hnum

/-- The scaled `q = 2` mass in the current convergence target is at least two.
Only its restriction to `[-1,1]` is used. -/
theorem scaledKMMass_two_ge_two : 2 ≤ scaledKMMass 2 := by
  have hsqrt_sq : Real.sqrt (2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcont : ContinuousOn (kmWeight 2 (Real.sqrt 2)) (Set.Icc (-2 : ℝ) 2) :=
    kmWeight_continuousOn 2 (by norm_num) (Real.sqrt 2) hsqrt_sq
  have hbig : IntegrableOn (kmWeight 2 (Real.sqrt 2)) (Set.Icc (-2 : ℝ) 2) :=
    hcont.integrableOn_compact isCompact_Icc
  have hsubset : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-2 : ℝ) 2 := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsmall : IntegrableOn (kmWeight 2 (Real.sqrt 2)) (Set.Icc (-1 : ℝ) 1) :=
    hbig.mono_set hsubset
  have hone : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc (-1 : ℝ) 1) :=
    continuous_const.integrableOn_Icc
  have hone_le : (∫ x in Set.Icc (-1 : ℝ) 1, (1 : ℝ)) ≤
      ∫ x in Set.Icc (-1 : ℝ) 1, kmWeight 2 (Real.sqrt 2) x := by
    exact setIntegral_mono_on hone hsmall measurableSet_Icc
      (fun x hx => one_le_kmWeight_two hx)
  have hvol : volume.real (Set.Icc (-1 : ℝ) 1) = 2 := by
    rw [MeasureTheory.measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - (-1))]
    norm_num
  have hone_eq : (∫ x in Set.Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
    rw [setIntegral_const, hvol, smul_eq_mul]
    norm_num
  have hnonneg : 0 ≤ᵐ[volume.restrict (Set.Icc (-2 : ℝ) 2)]
      kmWeight 2 (Real.sqrt 2) := by
    exact Filter.Eventually.of_forall fun x =>
      kmWeight_nonneg 2 (by norm_num) (Real.sqrt 2) x (Real.sqrt_nonneg 2)
  have hmono : (∫ x in Set.Icc (-1 : ℝ) 1, kmWeight 2 (Real.sqrt 2) x) ≤
      ∫ x in Set.Icc (-2 : ℝ) 2, kmWeight 2 (Real.sqrt 2) x :=
    setIntegral_mono_set hbig hnonneg hsubset.eventuallyLE
  unfold scaledKMMass
  linarith [hone_le, hone_eq, hmono]

/-- The current normalization of `SerreWeakConvergence` is impossible at
`q = 2`, for every dimension sequence and every eigenvalue family. -/
theorem not_serreWeakConvergence_two
    (n : ℕ → ℕ) (eigenvalues : (p : ℕ) → Fin (n p) → ℝ) :
    ¬ SerreWeakConvergence 2 n eigenvalues := by
  intro hconv
  have hle : scaledKMMass 2 ≤ 1 :=
    scaledKMMass_le_one_of_serre 2 n eigenvalues hconv
  have hge : 2 ≤ scaledKMMass 2 := scaledKMMass_two_ge_two
  linarith

end

end RHClose.KestenMcKayNormalizationObstruction

#print axioms RHClose.KestenMcKayNormalizationObstruction.scaledKMMass
#print axioms RHClose.KestenMcKayNormalizationObstruction.empiricalConstantMass
#print axioms RHClose.KestenMcKayNormalizationObstruction.empiricalConstantMass_le_one
#print axioms RHClose.KestenMcKayNormalizationObstruction.scaledKMMass_le_one_of_serre
#print axioms RHClose.KestenMcKayNormalizationObstruction.one_le_kmWeight_two
#print axioms RHClose.KestenMcKayNormalizationObstruction.scaledKMMass_two_ge_two
#print axioms RHClose.KestenMcKayNormalizationObstruction.not_serreWeakConvergence_two
