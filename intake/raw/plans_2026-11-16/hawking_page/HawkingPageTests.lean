import Mathlib
import Vendor.Whole.Nov16.HawkingPage

/-!
# Tests beside the gauge-theory reading of the fold rungs

Statements that were computed while the route in `RH.HawkingPage` was built and that no door applies:

* the single-letter function of one conformal three-form field on `S⁷` and its rung values (a single field on `S⁷`, not
  the `E₈` lattice the route uses);
* the gluing rule for two copies of the scalar letters;
* letter functions for the near-BPS sectors, written from the sector names;
* the first six shell counts of the `E₈` gluing and the parity split of `ℤ⁴`, each by `decide`; the route proves the
  gluing at every shell from the theta identity.
-/

namespace RH.HawkingPage

open Real

/-- The single-letter partition function of the conformal three-form gauge field (four-form field strength) on `S⁷`,
from the character `x⁴(70 − 112x + 56x² − 16x³ + 2x⁴)/(1 − x)⁸`; the counterpart of the gluon function
`2x²(3 − x)/(1 − x)³` on `S³`. -/
noncomputable def z8 (x : ℝ) : ℝ := 2 * x ^ 4 * (35 - 21 * x + 7 * x ^ 2 - x ^ 3) / (1 - x) ^ 7

/-- In `t = (1 + x)/(1 − x)` the constant cancels and an odd polynomial is left, as on `S³`. -/
theorem z8_t (t : ℝ) (ht : 0 < t) :
    1 - z8 ((t - 1) / (t + 1)) = -t * (5 * t ^ 6 - 21 * t ^ 4 + 35 * t ^ 2 - 35) / 16 := by
  have a2 : t + 1 ≠ 0 := by linarith
  have e : 1 - (t - 1) / (t + 1) = 2 / (t + 1) := by field_simp; ring
  unfold z8; rw [e]; field_simp; ring

lemma integral_one_sub_sq_cube (t : ℝ) :
    ∫ s in (0 : ℝ)..t, (1 - s ^ 2) ^ 3 = t - t ^ 3 + 3 / 5 * t ^ 5 - 1 / 7 * t ^ 7 := by
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => s - s ^ 3 + 3 / 5 * s ^ 5 - 1 / 7 * s ^ 7) ((1 - s ^ 2) ^ 3) s := by
    intro s _
    have k : HasDerivAt (fun s : ℝ => s - s ^ 3 + 3 / 5 * s ^ 5 - 1 / 7 * s ^ 7) _ s :=
      (((hasDerivAt_id' s).sub (hasDerivAt_pow 3 s)).add ((hasDerivAt_pow 5 s).const_mul (3 / 5))).sub
        ((hasDerivAt_pow 7 s).const_mul (1 / 7))
    exact k.congr_deriv (by norm_num; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ => (1 - s ^ 2) ^ 3).intervalIntegrable _ _)]
  ring

/-- **The same cap integral with the exponent `3`**: `1 − z₈ = ∫₀ᵗ (1 − s²)³ ds / ∫₀¹ (1 − s²)³ ds`. The exponent is
`D/2 − 1` (`1` on `S³`, `3` on `S⁷`), the shift of the rung function `ζ(w)ζ(w − D/2 + 1)`. -/
theorem z8_cap (t : ℝ) (ht : 0 < t) :
    1 - z8 ((t - 1) / (t + 1)) = (∫ s in (0 : ℝ)..t, (1 - s ^ 2) ^ 3) / ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ 3 := by
  rw [z8_t t ht, integral_one_sub_sq_cube, integral_one_sub_sq_cube]; norm_num; ring

/-- The three-form's mass on rung `D`. -/
theorem z8_rung {D : ℝ} (hD : 2 < D) :
    1 - z8 (yRung D) =
      -Real.sqrt (D - 1) * (5 * (D - 1) ^ 3 - 21 * (D - 1) ^ 2 + 35 * (D - 1) - 35) / 16 := by
  have ht : 0 < Real.sqrt (D - 1) := lt_trans one_pos (one_lt_sqrt hD)
  have hs : Real.sqrt (D - 1) ^ 2 = D - 1 := Real.sq_sqrt (by linarith)
  unfold yRung
  rw [z8_t _ ht, show Real.sqrt (D - 1) ^ 6 = (Real.sqrt (D - 1) ^ 2) ^ 3 by ring,
    show Real.sqrt (D - 1) ^ 4 = (Real.sqrt (D - 1) ^ 2) ^ 2 by ring, hs]

/-- **The three-form on `S⁷` does not have its Hagedorn point at rung 8**: there `1 − z₈ = −56√7`; it is deconfined at
rung 4 too (`−√3`), still confined at rung `7/2` and deconfined at rung `71/20`: its Hagedorn rung lies in
`(3.5, 3.55)`. -/
theorem z8_rung_values :
    1 - z8 (yRung 8) = -56 * Real.sqrt 7 ∧ 1 - z8 (yRung 4) = -Real.sqrt 3 ∧
      0 < 1 - z8 (yRung (7 / 2)) ∧ 1 - z8 (yRung (71 / 20)) < 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [z8_rung (by norm_num)]; norm_num; ring
  · rw [z8_rung (by norm_num)]; norm_num; ring
  · rw [z8_rung (by norm_num)]
    have h : 0 < Real.sqrt (7 / 2 - 1) := Real.sqrt_pos.mpr (by norm_num)
    have c : (5 * ((7 : ℝ) / 2 - 1) ^ 3 - 21 * ((7 : ℝ) / 2 - 1) ^ 2 + 35 * ((7 : ℝ) / 2 - 1) - 35) = -(5 / 8) := by
      norm_num
    rw [c]; nlinarith
  · rw [z8_rung (by norm_num)]
    have h : 0 < Real.sqrt (71 / 20 - 1) := Real.sqrt_pos.mpr (by norm_num)
    have c : (5 * ((71 : ℝ) / 20 - 1) ^ 3 - 21 * ((71 : ℝ) / 20 - 1) ^ 2 + 35 * ((71 : ℝ) / 20 - 1) - 35) = 967 / 1600 := by
      norm_num
    rw [c]; nlinarith

/-- The cap integrand of `S⁷` is two copies of the cap integrand of `S³` and one glue factor. -/
theorem cap_join (s : ℝ) : (1 - s ^ 2) ^ 3 = (1 - s ^ 2) * (1 - s ^ 2) * (1 - s ^ 2) := by ring

/-- The single middle-degree field on `S⁷` in the count `u = (D − 2)/4`: `1 − z₈ = −√(D − 1)(20u³ − 6u² + 2u − 1)`, against
`1 − z = −√(D − 1)(2u − 1)` on `S³`: the coefficients `1, 2, 6, 20` are the central binomials, the Taylor coefficients of
`(1 + 4u)^{−1/2} = 1/√(D − 1)`. -/
theorem middle_form_count {D : ℝ} (hD : 2 < D) :
    1 - z (yRung D) = -Real.sqrt (D - 1) * (2 * ((D - 2) / 4) - 1) ∧
      1 - z8 (yRung D) =
        -Real.sqrt (D - 1) * (20 * ((D - 2) / 4) ^ 3 - 6 * ((D - 2) / 4) ^ 2 + 2 * ((D - 2) / 4) - 1) := by
  refine ⟨?_, ?_⟩
  · rw [polyakovMass_rung hD]; ring
  · rw [z8_rung hD]; ring

/-- Two copies of the `S³` letters glued by the scalar's rule (`scalar_join`): a pair of letters of energies `E₁, E₂`
gives letters of energies `E₁ + E₂ + 1 + 2j`, `j ≥ 0`; in `y = e^{−β/2}` the glue is `y²/(1 − y⁴)`. -/
noncomputable def glued (y : ℝ) : ℝ := z y ^ 2 * (y ^ 2 / (1 - y ^ 4))

/-- The glued function on rung `D`: the glue is `u²/(√(D − 1)·2M)`, `u = (D − 2)/4`, `M = D/4`. -/
theorem glued_rung {D : ℝ} (hD : 2 < D) :
    glued (yRung D) =
      (1 + Real.sqrt (D - 1) * (D - 4) / 2) ^ 2 * (((D - 2) / 4) ^ 2 / (Real.sqrt (D - 1) * (D / 2))) := by
  have hz : z (yRung D) = 1 + Real.sqrt (D - 1) * (D - 4) / 2 := by
    have := polyakovMass_rung hD; linarith
  unfold glued; rw [hz]; congr 1
  obtain ⟨t, ht, hs, hdef⟩ : ∃ t : ℝ, 1 < t ∧ t ^ 2 = D - 1 ∧ Real.sqrt (D - 1) = t :=
    ⟨_, one_lt_sqrt hD, Real.sq_sqrt (by linarith), rfl⟩
  have a2 : t + 1 ≠ 0 := by linarith
  have a3 : t ≠ 0 := by linarith
  have a4 : t ^ 2 + 1 ≠ 0 := by positivity
  unfold yRung; rw [hdef, show D = t ^ 2 + 1 by linarith]
  have e : 1 - ((t - 1) / (t + 1)) ^ 4 = 8 * t * (t ^ 2 + 1) / (t + 1) ^ 4 := by field_simp; ring
  rw [e]; field_simp; ring

/-- **The scalar's gluing rule does not put the Hagedorn point of two glued `S³` theories at rung 8**: the glued
function is below `1` at rung 4 and above `1` at rung 8. -/
theorem glued_rung_values : glued (yRung 4) < 1 ∧ 1 < glued (yRung 8) := by
  refine ⟨?_, ?_⟩
  · rw [glued_rung (by norm_num)]
    have h3 : (1 : ℝ) < Real.sqrt (4 - 1) := one_lt_sqrt (by norm_num)
    generalize Real.sqrt (4 - 1) = r at h3 ⊢
    have e : (1 + r * ((4 : ℝ) - 4) / 2) ^ 2 * ((((4 : ℝ) - 2) / 4) ^ 2 / (r * (4 / 2))) = 1 / (8 * r) := by
      field_simp; ring
    rw [e, div_lt_one (by positivity)]; linarith
  · rw [glued_rung (by norm_num)]
    have h7 : (1 : ℝ) < Real.sqrt (8 - 1) := one_lt_sqrt (by norm_num)
    generalize Real.sqrt (8 - 1) = r at h7 ⊢
    have e : (1 + r * ((8 : ℝ) - 4) / 2) ^ 2 * ((((8 : ℝ) - 2) / 4) ^ 2 / (r * (8 / 2))) =
        9 * (1 + 2 * r) ^ 2 / (16 * r) := by
      field_simp; ring
    rw [e, lt_div_iff₀ (by positivity)]; nlinarith

/-- The shell count of `D₄` with the zero vector: `r₀(0) = 1`, `r₀(j) = 24·Fo(j)` (Hurwitz quaternions of norm `j`). -/
def r0 (j : ℕ) : ℕ := if j = 0 then 1 else 24 * RH.DLadder.Four.Fo j

/-- The right-hand side of the gluing: pairs from `D₄ × D₄` plus the three glue classes (`8σ(a)` vectors of odd norm `a` in
each coset of `D₄` in its dual). -/
def glueCount (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (n + 1), r0 j * r0 (n - j) +
    192 * ∑ a ∈ (Finset.range (2 * n + 1)).filter Odd, ArithmeticFunction.sigma 1 a * ArithmeticFunction.sigma 1 (2 * n - a)

/-- **`E₈` is two copies of `D₄` glued, shell by shell** (first shells): `240 σ₃(n)` vectors of `E₈` on the `n`-th shell of
`S⁷` are the pairs of `D₄` vectors with norms adding to `n`, plus `3 · 8 · 8` times the pairs of odd norms adding to `2n` from
the three glue classes. `n = 1`: `240 = 24 + 24 + 192`. -/
theorem e8_glue_counts_one : 240 * ArithmeticFunction.sigma 3 1 = glueCount 1 := by decide

theorem e8_glue_counts_two : 240 * ArithmeticFunction.sigma 3 2 = glueCount 2 := by decide

theorem e8_glue_counts_three : 240 * ArithmeticFunction.sigma 3 3 = glueCount 3 := by decide

theorem e8_glue_counts_four : 240 * ArithmeticFunction.sigma 3 4 = glueCount 4 := by decide

theorem e8_glue_counts_five : 240 * ArithmeticFunction.sigma 3 5 = glueCount 5 := by decide

theorem e8_glue_counts_six : 240 * ArithmeticFunction.sigma 3 6 = glueCount 6 := by decide

/-- Jacobi's count of the vectors of `ℤ⁴` of norm `n` (the sealed `jacobi_four_squares`). -/
def jac (n : ℕ) : ℕ := 8 * ∑ d ∈ n.divisors.filter (fun d => ¬ 4 ∣ d), d

/-- **The twist on the lattice: `ℤ⁴` splits by the parity of the norm into `D₄` and its vector coset** (first shells): the
vectors of even norm `2m` are the `24·Fo(m)` vectors of `D₄` (the Hurwitz quaternions of norm `m`), and the vectors of odd
norm `a` are the `8σ(a)` vectors of the coset, the count that enters the glue. The sign `(−1)^{norm}` is the lattice's
fermion sign: `D₄ = ½(untwisted + twisted)`, coset `= ½(untwisted − twisted)`. -/
theorem z4_parity_split :
    ∀ m ∈ Finset.Icc 1 6, jac (2 * m) = 24 * RH.DLadder.Four.Fo m ∧
      jac (2 * m - 1) = 8 * ArithmeticFunction.sigma 1 (2 * m - 1) := by decide

/-- Letter functions of eight of the decoupled sectors, in `y = √x̃` (letters inferred from the sector names: scalars at `y²`,
fermions at `y³`, a derivative tower `1/(1 − y²)`); each reproduces the table's `x̃_H` and `A₂`. -/
noncomputable def zSU2 (y : ℝ) : ℝ := 2 * y ^ 2
noncomputable def zSU11 (y : ℝ) : ℝ := y ^ 2 + y ^ 3
noncomputable def zSU12 (y : ℝ) : ℝ := 2 * y ^ 2 + y ^ 3
noncomputable def zSU23 (y : ℝ) : ℝ := 3 * y ^ 2 + 2 * y ^ 3
noncomputable def zSL2b (y : ℝ) : ℝ := y ^ 2 / (1 - y ^ 2)
noncomputable def zSL2f (y : ℝ) : ℝ := y ^ 3 / (1 - y ^ 2)
noncomputable def zSL2s1 (y : ℝ) : ℝ := (y ^ 2 + y ^ 3) / (1 - y ^ 2)
noncomputable def zSL2s2 (y : ℝ) : ℝ := (2 * y ^ 2 + 2 * y ^ 3) / (1 - y ^ 2)

/-- The rational sectors: `su(2)` and bosonic `su(1,1)` have `x̃_H = ½`; `su(2|3)` and `su(1,1|2)` have `x̃_H = ¼`. -/
theorem sectors_rational (y : ℝ) (hy : y ^ 2 = 1 / 2) :
    zSU2 y = 1 ∧ zSL2b y = 1 ∧ zSU23 (1 / 2) = 1 ∧ zSL2s2 (1 / 2) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zSU2; rw [hy]; norm_num
  · unfold zSL2b; rw [hy]; norm_num
  · unfold zSU23; norm_num
  · unfold zSL2s2; norm_num

/-- The table's `A₂ = 1 − z(−y_H²)` (the second winding sees the fermion sign): `½`, `27/32`, `2/3`, `9/10`. -/
theorem sectors_A2 :
    1 - zSU2 (-(1 / 2)) = 1 / 2 ∧ 1 - zSU23 (-(1 / 4)) = 27 / 32 ∧ 1 - zSL2b (-(1 / 2)) = 2 / 3 ∧
      1 - zSL2s2 (-(1 / 4)) = 9 / 10 := by
  unfold zSU2 zSU23 zSL2b zSL2s2; norm_num

/-- **The golden sectors**: `su(1|2)` and `su(1,1|1)` have their Hagedorn point at `y = 1/φ`, `x̃_H = φ⁻²`
(the table's `0.381966`). -/
theorem sectors_golden : zSU12 Real.goldenRatio⁻¹ = 1 ∧ zSL2s1 Real.goldenRatio⁻¹ = 1 := by
  have hφ := Real.goldenRatio_sq
  have hpos := Real.goldenRatio_pos
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.goldenRatio⁻¹ := ⟨_, rfl⟩
  rw [← hg]
  have hgφ : g * Real.goldenRatio = 1 := by rw [hg]; exact inv_mul_cancel₀ hpos.ne'
  have hg1 : g ^ 2 + g = 1 := by
    have e1 : g ^ 2 * Real.goldenRatio ^ 2 = 1 := by rw [← mul_pow, hgφ, one_pow]
    have e2 : g ^ 2 * (Real.goldenRatio + 1) = g * (g * Real.goldenRatio) + g ^ 2 := by ring
    rw [hgφ] at e2
    rw [hφ] at e1
    linarith
  have hg3 : g ^ 3 = 2 * g - 1 := by
    have : g ^ 2 = 1 - g := by linarith
    rw [pow_succ, this]; nlinarith
  have hgpos : 0 < g := by rw [hg]; exact inv_pos.mpr hpos
  refine ⟨?_, ?_⟩
  · unfold zSU12; nlinarith
  · unfold zSL2s1
    have hd : (1 - g ^ 2) ≠ 0 := by
      have : g ^ 2 = 1 - g := by linarith
      rw [this]; linarith
    rw [div_eq_one_iff_eq hd]; nlinarith

/-- **The golden sectors sit on the golden Kerr**: their Hagedorn Boltzmann factor `x̃_H = φ⁻²` is `κ₊/κ₋` of the
golden Kerr hole (the sealed `golden_kerr`: `κ₋/κ₊ = φ²`), and `1/(D − 1)` on the golden rung `D² − 5D + 5 = 0`
(the sealed `foldKerr_golden`). -/
theorem golden_sector_kerr {M : ℝ} (hM : 0 < M) {D : ℝ} (hD : 2 < D) (hgold : D ^ 2 - 5 * D + 5 = 0) :
    (Real.goldenRatio⁻¹) ^ 2 =
        RH.KerrComplexTime.kp M (2 * M / Real.sqrt 5) / RH.KerrComplexTime.km M (2 * M / Real.sqrt 5) ∧
      (Real.goldenRatio⁻¹) ^ 2 = 1 / (D - 1) := by
  obtain ⟨-, -, -, hk⟩ := RH.KerrComplexTime.golden_kerr hM
  have hr := (RH.KerrComplexTime.foldKerr_golden hD).mpr hgold
  rw [RH.KerrComplexTime.foldKerr_ratio hD] at hr
  refine ⟨?_, ?_⟩
  · rw [inv_pow, ← hk, inv_div]
  · rw [inv_pow, ← hr, one_div]

/-- The plastic sectors: `su(1|1)` and fermionic `su(1,1)` have their Hagedorn point at the root of `y³ + y² = 1`
(`x̃_H = y² = 0.569840`). -/
theorem sectors_plastic (y : ℝ) (hy : y ^ 3 + y ^ 2 = 1) (hy1 : 1 - y ^ 2 ≠ 0) : zSU11 y = 1 ∧ zSL2f y = 1 := by
  refine ⟨?_, ?_⟩
  · unfold zSU11; linarith
  · unfold zSL2f; rw [div_eq_one_iff_eq hy1]; linarith

/-- `su(2)`: the paper's exact `Q₄ = 4x³ + 8x⁴`, `c₃ = 2x³` at `x̃_H = ½`, `A₂ = ½` give `b/G̃² = −(½Q₄ + 2c₃²/A₂) = −¾`. -/
theorem su2_quartic :
    -((4 * (1 / 2 : ℝ) ^ 3 + 8 * (1 / 2 : ℝ) ^ 4) / 2 + 2 * (2 * (1 / 2 : ℝ) ^ 3) ^ 2 / (1 / 2)) = -(3 / 4) := by
  norm_num

/-- In the theory's own dictionary the sectors sit on these rungs: `su(2|3)` and `su(1,1|2)` (`y_H = ½`) on rung `10`,
and the golden sectors (`y_H = 1/φ`) on rung `φ⁶ + 1`, the dual of the golden rung `φ² + 1`. -/
theorem sector_rungs :
    yRung 10 = 1 / 2 ∧ yRung (Real.goldenRatio ^ 6 + 1) = Real.goldenRatio⁻¹ := by
  have hφ := Real.goldenRatio_sq
  have hpos := Real.goldenRatio_pos
  refine ⟨?_, ?_⟩
  · unfold yRung
    rw [show (10 : ℝ) - 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · unfold yRung
    rw [show Real.goldenRatio ^ 6 + 1 - 1 = (Real.goldenRatio ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h3 : Real.goldenRatio ^ 3 = 2 * Real.goldenRatio + 1 := by
      rw [pow_succ, hφ]; nlinarith
    rw [h3]
    have a : 2 * Real.goldenRatio + 1 + 1 ≠ 0 := by linarith
    rw [div_eq_iff a, show 2 * Real.goldenRatio + 1 - 1 = 2 * Real.goldenRatio by ring]
    have hne := hpos.ne'
    have hg : Real.goldenRatio⁻¹ * Real.goldenRatio = 1 := inv_mul_cancel₀ hne
    have h1 : Real.goldenRatio = 1 + Real.goldenRatio⁻¹ := by
      have h := congrArg (fun v => Real.goldenRatio⁻¹ * v) hφ
      beta_reduce at h
      rw [pow_two, ← mul_assoc, hg, one_mul, mul_add, hg, mul_one] at h
      linarith
    linear_combination 2 * h1 - 2 * hg

end RH.HawkingPage
