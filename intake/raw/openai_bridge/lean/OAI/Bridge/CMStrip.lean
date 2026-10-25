import OAI.Bridge.CMStripLevel

/-!
# The strip connection: the CM levels converge to `L(η, s)` on `Re s > ½` (2026-10-20)

`strip_tendsto` (the connection): the levels' continued complex-time evolutions `StripLevel.F` converge
to OpenAI's `L(η, ·)` locally uniformly on `Re s > ½`. This needs `η` nonprincipal and windows with
`N/(√q log q) → ∞`. `LFunction_ne_zero_of_strip_levels`: with local zero-freeness of the levels, Hurwitz's theorem
gives `L(η, s) ≠ 0` on `Re s > ½`. Mechanism and scope (`η` of order ≥ 3; not the trivial character):
`CMStripLevel.lean`.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.CMStrip
open SevenEighths SevenEighths.HeckeFamily Bridge.CMWindow Bridge.Hurwitz

variable {η : Character}

/-! ### Helpers: the scale `X = √q/2π`, and the tail of a theta function

For `t ≥ 1`, a theta function `θ_b` whose coefficients vanish below `N` and grow at most like `n²`
is at most `160·B·X³·e^{−Nt/(2X)}`. -/

/-- The scale `X = √q/2π`, so that `e^{−2πnt/√q} = e^{−nt/X}`. -/
def scale (q : ℝ) : ℝ := Real.sqrt q / (2 * π)

lemma scale_pos {q : ℝ} (hq : 0 < q) : 0 < scale q := by
  unfold scale; positivity

lemma exp_theta_eq {q : ℝ} (hq : 0 < q) (n : ℕ) (t : ℝ) :
    Real.exp (-2 * π * n * t / Real.sqrt q) = Real.exp (-((n : ℝ) * t / scale q)) := by
  congr 1
  unfold scale
  have : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp

lemma sq_mul_exp_le {X t : ℝ} (hX : 0 < X) (ht : 1 ≤ t) (n : ℕ) :
    (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / X)) ≤
      32 * X ^ 2 * Real.exp (-(3 / 4 * ((n : ℝ) * t / X))) := by
  have ht0 : 0 < t := by linarith
  set u : ℝ := (n : ℝ) * t / (4 * X) with hu
  have hu0 : 0 ≤ u := by positivity
  have h1 := Real.quadratic_le_exp_of_nonneg hu0
  have hu2 : u ^ 2 ≤ 2 * Real.exp u := by nlinarith
  have hn : (n : ℝ) = 4 * X * u / t := by rw [hu]; field_simp
  have hnt : (n : ℝ) * t / X = 4 * u := by rw [hu]; field_simp
  have e1 : Real.exp (-((n : ℝ) * t / X)) = Real.exp (-(4 * u)) := by rw [hnt]
  have e2 : Real.exp (-(3 / 4 * ((n : ℝ) * t / X))) = Real.exp (-(3 * u)) := by
    rw [hnt]; congr 1; ring
  rw [e1, e2]
  have h3 : Real.exp (-(4 * u)) = Real.exp (-(3 * u)) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hnsq : (n : ℝ) ^ 2 = 16 * X ^ 2 * u ^ 2 / t ^ 2 := by rw [hn]; field_simp; ring
  have ht2 : 1 ≤ t ^ 2 := by nlinarith
  rw [h3, hnsq]
  have hexp : 0 < Real.exp (-(3 * u)) := Real.exp_pos _
  have hexpu : 0 < Real.exp (-u) := Real.exp_pos _
  calc 16 * X ^ 2 * u ^ 2 / t ^ 2 * (Real.exp (-(3 * u)) * Real.exp (-u))
      ≤ 16 * X ^ 2 * u ^ 2 * (Real.exp (-(3 * u)) * Real.exp (-u)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply div_le_self (by positivity) ht2
    _ ≤ 16 * X ^ 2 * (2 * Real.exp u) * (Real.exp (-(3 * u)) * Real.exp (-u)) := by
        gcongr
    _ = 32 * X ^ 2 * Real.exp (-(3 * u)) * (Real.exp u * Real.exp (-u)) := by ring
    _ = 32 * X ^ 2 * Real.exp (-(3 * u)) := by rw [h4]; ring

lemma inv_one_sub_exp_le {X : ℝ} (hX : 1 ≤ X) :
    (1 - Real.exp (-(1 / (4 * X))))⁻¹ ≤ 5 * X := by
  have hX0 : 0 < X := by linarith
  set x : ℝ := 1 / (4 * X) with hx
  have hx0 : 0 < x := by positivity
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) * (1 + x) ≤ 1 := by
    have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-x) * (1 + x) ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := this
  have hpos : 0 < 1 - Real.exp (-x) := by
    have : Real.exp (-x) < 1 := by
      rw [Real.exp_lt_one_iff]; linarith
    linarith
  have key : x ≤ (1 - Real.exp (-x)) * (1 + x) := by nlinarith
  have hxX : x * (4 * X) = 1 := by rw [hx]; field_simp
  rw [inv_le_comm₀ hpos (by positivity)]
  have : (5 * X)⁻¹ * (1 + x) ≤ x := by
    have : (1 + x) ≤ 5 * X * x := by nlinarith
    calc (5 * X)⁻¹ * (1 + x) ≤ (5 * X)⁻¹ * (5 * X * x) := by gcongr
      _ = x := by field_simp
  nlinarith [Real.exp_pos (-x)]

/-- **Pointwise tail bound.** For `t ≥ 1`: a theta function with coefficients vanishing below `N` and
bounded by `B n²` is at most `160·B·X³·e^{−Nt/(2X)}`. -/
lemma norm_theta_le {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q t : ℝ} (hq : 0 < q) (hX : 1 ≤ scale q)
    (ht : 1 ≤ t) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) :
    ‖theta b q t‖ ≤ 160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) * t / (2 * scale q))) := by
  set X := scale q with hXdef
  have hX0 : 0 < X := by linarith
  set r : ℝ := Real.exp (-(1 / (4 * X))) with hr
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    rw [hr, Real.exp_lt_one_iff]
    have : 0 < 1 / (4 * X) := by positivity
    linarith
  set E : ℝ := 32 * B * X ^ 2 * Real.exp (-((N : ℝ) * t / (2 * X))) with hE
  have hE0 : 0 ≤ E := by positivity
  have hgeo : HasSum (fun n : ℕ => E * r ^ n) (E * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr0 hr1).mul_left E
  unfold theta
  refine (tsum_of_norm_bounded hgeo ?_).trans ?_
  · intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      exp_theta_eq hq]
    by_cases hn : n < N
    · rw [hbN n hn, norm_zero, zero_mul]; positivity
    · push Not at hn
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      calc ‖b n‖ * Real.exp (-((n : ℝ) * t / X))
          ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / X)) :=
            mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
        _ = B * ((n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / X))) := by ring
        _ ≤ B * (32 * X ^ 2 * Real.exp (-(3 / 4 * ((n : ℝ) * t / X)))) :=
            mul_le_mul_of_nonneg_left (sq_mul_exp_le hX0 ht n) hB
        _ ≤ B * (32 * X ^ 2 * (Real.exp (-((N : ℝ) * t / (2 * X))) * r ^ n)) := by
            apply mul_le_mul_of_nonneg_left _ hB
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [hr, ← Real.exp_nat_mul, ← Real.exp_add]
            apply Real.exp_le_exp.2
            have h1 : (N : ℝ) * t ≤ n * t := mul_le_mul_of_nonneg_right hn' (by linarith)
            have h2 : (n : ℝ) ≤ n * t := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have e1 : -((N : ℝ) * t / (2 * X)) + (n : ℝ) * -(1 / (4 * X)) =
                -((N : ℝ) * t * 2 + n * 1) / (4 * X) := by field_simp; ring
            have e2 : -(3 / 4 * ((n : ℝ) * t / X)) = -((n : ℝ) * t * 3) / (4 * X) := by
              field_simp
            rw [e1, e2]
            apply div_le_div_of_nonneg_right _ (by positivity)
            nlinarith
        _ = E * r ^ n := by rw [hE]; ring
  · have := inv_one_sub_exp_le hX
    calc E * (1 - r)⁻¹ ≤ E * (5 * X) := mul_le_mul_of_nonneg_left this hE0
      _ = _ := by rw [hE]; ring

lemma integrableOn_rpow_mul_exp {m b : ℝ} (hm : -1 < m) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ m * Real.exp (-b * t)) (Set.Ioi 1) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := m) (b := b) hm (by norm_num) hb
  simp only [Real.rpow_one] at h
  exact h.mono_set (Set.Ioi_subset_Ioi zero_le_one)

/-- The terms of a theta function are summable, when the coefficients grow like `n²`. -/
lemma summable_theta_term {b : ℕ → ℂ} {B q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) :
    Summable (fun n : ℕ => b n * ((Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ) : ℂ)) := by
  have hX := scale_pos hq
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := t / scale q) (by positivity)).mul_left B
  refine Summable.of_norm_bounded hs (fun n => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), exp_theta_eq hq]
  calc ‖b n‖ * Real.exp (-((n : ℝ) * t / scale q))
      ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / scale q)) :=
        mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
    _ = B * ((n : ℝ) ^ 2 * Real.exp (-(t / scale q) * n)) := by
        rw [mul_assoc]; congr 3; ring

lemma theta_decomp {S a b : ℕ → ℂ} {c : ℂ} {Ba Bb q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (hS : ∀ n, S n = c * a n + b n) (ha : ∀ n, ‖a n‖ ≤ Ba * (n : ℝ) ^ 2)
    (hb : ∀ n, ‖b n‖ ≤ Bb * (n : ℝ) ^ 2) :
    theta S q t = c * theta a q t + theta b q t := by
  unfold theta
  rw [← tsum_mul_left, ← Summable.tsum_add]
  · exact tsum_congr (fun n => by rw [hS n]; ring)
  · exact (summable_theta_term hq ht ha).mul_left c |>.congr (fun n => by ring)
  · exact summable_theta_term hq ht hb

lemma continuousOn_theta {b : ℕ → ℂ} {B q : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) : ContinuousOn (theta b q) (Set.Ici 1) := by
  have hX := scale_pos hq
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := 1 / scale q) (by positivity)).mul_left B
  unfold theta
  refine continuousOn_tsum (u := fun n : ℕ => B * ((n : ℝ) ^ 2 * Real.exp (-(1 / scale q) * n)))
    (fun n => ?_) hs (fun n t ht => ?_)
  · apply Continuous.continuousOn
    fun_prop
  · have ht1 : 1 ≤ t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      exp_theta_eq hq]
    calc ‖b n‖ * Real.exp (-((n : ℝ) * t / scale q))
        ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / scale q)) :=
          mul_le_mul_of_nonneg_right (hb n) (Real.exp_pos _).le
      _ ≤ B * (n : ℝ) ^ 2 * Real.exp (-(1 / scale q) * n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.2
          have : (n : ℝ) ≤ n * t := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
          have h2 : (n : ℝ) / scale q ≤ n * t / scale q := div_le_div_of_nonneg_right this hX.le
          have : -(1 / scale q) * n = -((n : ℝ) / scale q) := by ring
          rw [this]; linarith
      _ = _ := by ring

lemma norm_theta_cpow_le {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q m t : ℝ} {w : ℂ} (hq : 0 < q)
    (hX : 1 ≤ scale q) (ht : 1 ≤ t) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) (hw : w.re ≤ m) :
    ‖theta b q t * (t : ℂ) ^ w‖ ≤
      160 * B * scale q ^ 3 * (t ^ m * Real.exp (-((N : ℝ) / (2 * scale q)) * t)) := by
  have ht0 : 0 < t := by linarith
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
  have h1 := norm_theta_le (N := N) hq hX ht hB hbN hb
  have h2 : t ^ w.re ≤ t ^ m := Real.rpow_le_rpow_of_exponent_le ht hw
  have e : -((N : ℝ) * t / (2 * scale q)) = -((N : ℝ) / (2 * scale q)) * t := by ring
  rw [e] at h1
  calc ‖theta b q t‖ * t ^ w.re
      ≤ (160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (2 * scale q)) * t)) * t ^ m :=
        mul_le_mul h1 h2 (Real.rpow_nonneg ht0.le _) (by positivity)
    _ = _ := by ring

lemma integrableOn_theta_cpow {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q m : ℝ} {w : ℂ} (hq : 0 < q)
    (hX : 1 ≤ scale q) (hB : 0 ≤ B) (hN : 1 ≤ N) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) (hw : w.re ≤ m) (hm : -1 < m) :
    IntegrableOn (fun t : ℝ => theta b q t * (t : ℂ) ^ w) (Set.Ioi 1) := by
  have hX0 : 0 < scale q := by linarith
  have hrate : 0 < (N : ℝ) / (2 * scale q) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have hg := (integrableOn_rpow_mul_exp hm hrate).const_mul (160 * B * scale q ^ 3)
  refine Integrable.mono' hg ?_ ?_
  · have hc : ContinuousOn (fun t : ℝ => theta b q t * (t : ℂ) ^ w) (Set.Ioi 1) := by
      refine ((continuousOn_theta hq hB hb).mono Set.Ioi_subset_Ici_self).mul ?_
      intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by have : (1 : ℝ) < t := ht; linarith
      exact (Complex.continuousAt_ofReal_cpow_const t w (Or.inr ht0)).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioi
  · exact ae_restrict_of_forall_mem measurableSet_Ioi
      (fun t ht => norm_theta_cpow_le hq hX (le_of_lt ht) hB hbN hb hw)

lemma norm_integral_theta_le {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q m : ℝ} {w : ℂ} (hq : 0 < q)
    (hX : 1 ≤ scale q) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) (hy : scale q ≤ N) (hw : w.re ≤ m) (hm : -1 < m) :
    ‖∫ t in Set.Ioi (1 : ℝ), theta b q t * (t : ℂ) ^ w‖ ≤
      160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))) *
        ∫ t in Set.Ioi (1 : ℝ), t ^ m * Real.exp (-(1 / 4) * t) := by
  have hX0 : 0 < scale q := by linarith
  set y : ℝ := (N : ℝ) / scale q with hy'
  have hy1 : 1 ≤ y := by rw [hy', le_div_iff₀ hX0]; linarith
  have hg := (integrableOn_rpow_mul_exp hm (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
    (160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))))
  have hle : ∀ t ∈ Set.Ioi (1 : ℝ), ‖theta b q t * (t : ℂ) ^ w‖ ≤
      160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))) *
        (t ^ m * Real.exp (-(1 / 4) * t)) := by
    intro t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    refine (norm_theta_cpow_le hq hX ht1 hB hbN hb hw).trans ?_
    have hexp : Real.exp (-((N : ℝ) / (2 * scale q)) * t) ≤
        Real.exp (-((N : ℝ) / (4 * scale q))) * Real.exp (-(1 / 4) * t) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have e1 : (N : ℝ) / (2 * scale q) = y / 2 := by rw [hy']; field_simp
      have e2 : (N : ℝ) / (4 * scale q) = y / 4 := by rw [hy']; field_simp
      rw [e1, e2]
      nlinarith
    have hm0 : 0 ≤ t ^ m := Real.rpow_nonneg (by linarith) _
    have hc : 0 ≤ 160 * B * scale q ^ 3 := by positivity
    calc 160 * B * scale q ^ 3 * (t ^ m * Real.exp (-((N : ℝ) / (2 * scale q)) * t))
        ≤ 160 * B * scale q ^ 3 * (t ^ m *
            (Real.exp (-((N : ℝ) / (4 * scale q))) * Real.exp (-(1 / 4) * t))) := by
          gcongr
      _ = _ := by ring
  calc ‖∫ t in Set.Ioi (1 : ℝ), theta b q t * (t : ℂ) ^ w‖
      ≤ ∫ t in Set.Ioi (1 : ℝ), 160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) / (4 * scale q))) *
        (t ^ m * Real.exp (-(1 / 4) * t)) :=
        norm_integral_le_of_norm_le hg (ae_restrict_of_forall_mem measurableSet_Ioi hle)
    _ = _ := by rw [integral_const_mul]

/-! ### The lattice theta function of `η` as a norm-fiber theta series -/

lemma elementCoeff_zero_of_nonprincipal (hη : η.residue ≠ 1) : elementCoeff η 0 = 0 := by
  unfold elementCoeff
  rw [map_zero]
  exact HeckeCharacterAnalytic.residue_zero_of_nonprincipal η hη

/-- Summability of the unit-invariant sum transfers to the ideal sum. -/
lemma summable_generator {g : O → ℂ} (hg : Summable g) (_hu : ∀ (u : Oˣ) (z : O), g (u.val * z) = g z) :
    Summable (fun I : UnrestrictedIdealReindex.NonzeroIdeal =>
      g (ConcretePrimeRowBridge.idealGenerator I.val)) := by
  have hs : Summable (fun p : Oˣ × UnrestrictedIdealReindex.NonzeroIdeal =>
      g (p.1.val * ConcretePrimeRowBridge.idealGenerator p.2.val)) :=
    UnrestrictedIdealReindex.unitIdealEquiv.summable_iff.mpr (hg.subtype _)
  have := hs.comp_injective (i := fun I : UnrestrictedIdealReindex.NonzeroIdeal => ((1 : Oˣ), I))
    (fun I J h => (Prod.ext_iff.1 h).2)
  simpa [Function.comp_def] using this

theorem hasSum_normFiber_of_element (hη : η.residue ≠ 1) (φ : ℕ → ℂ)
    (hs : Summable (fun z : O => elementCoeff η z * φ (Ideal.absNorm (Ideal.span {z})))) :
    HasSum (fun n : ℕ => ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n * φ n)
      ((6 : ℂ)⁻¹ * ∑' z : O, elementCoeff η z * φ (Ideal.absNorm (Ideal.span {z}))) := by
  set g : O → ℂ := fun z => elementCoeff η z * φ (Ideal.absNorm (Ideal.span {z})) with hg
  have h0 : g 0 = 0 := by simp [hg, elementCoeff_zero_of_nonprincipal hη]
  have hu : ∀ (u : Oˣ) (z : O), g (u.val * z) = g z := by
    intro u z
    simp only [hg, elementCoeff_unit_mul, Ideal.span_singleton_mul_left_unit u.isUnit]
  have h6 := UnrestrictedIdealReindex.tsum_unit_invariant_of_zero g hs h0 hu
  have hgen : ∀ I : UnrestrictedIdealReindex.NonzeroIdeal,
      g (ConcretePrimeRowBridge.idealGenerator I.val) = idealCoeff η I.val * φ (Ideal.absNorm I.val) := by
    intro I
    simp only [hg, elementCoeff]
    rw [ConcretePrimeRowBridge.span_idealGenerator]
    congr 1
    exact (IdealCharacter.ofResidue_of_generator η.modulus η.residue η.unit_trivial I.property
      (ConcretePrimeRowBridge.span_idealGenerator I.val)).symm
  set h : Ideal O → ℂ := fun I => idealCoeff η I * φ (Ideal.absNorm I) with hh
  have hsumN : Summable (fun I : UnrestrictedIdealReindex.NonzeroIdeal => h I.val) := by
    have := summable_generator hs hu
    simpa only [hgen] using this
  have hsumI : Summable h := by
    refine (Subtype.val_injective.summable_iff ?_).1 hsumN
    intro I hI
    have hI0 : I = 0 := by
      by_contra hne
      exact hI ⟨⟨I, hne⟩, rfl⟩
    rw [hI0]
    simp only [hh, idealCoeff_zero, zero_mul]
  have htsum : ∑' I : UnrestrictedIdealReindex.NonzeroIdeal, h I.val = ∑' I : Ideal O, h I := by
    apply tsum_subtype_eq_of_support_subset
    intro I hI
    refine fun hI0 => hI ?_
    simp only [hh, hI0, idealCoeff_zero, zero_mul]
  have hfib := hsumI.hasSum.tsum_fiberwise Ideal.absNorm
  change HasSum (fun n : ℕ => ∑' I : {I : Ideal O // Ideal.absNorm I = n}, h I.val) _ at hfib
  have hfn : ∀ n : ℕ, ∑' I : {I : Ideal O // Ideal.absNorm I = n}, h I.val =
      ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n * φ n := by
    intro n
    have : ∀ I : {I : Ideal O // Ideal.absNorm I = n}, h I.val = idealCoeff η I.val * φ n := by
      intro I; simp only [hh, I.property]
    simp_rw [this]
    rw [tsum_mul_right, SmoothMobiusCorrection.normFiber_tsum]
  simp_rw [hfn] at hfib
  have h6' : ∑' I : Ideal O, h I = (6 : ℂ)⁻¹ * ∑' z : O, g z := by
    rw [h6, ← htsum]
    simp only [hgen]
    field_simp
    rfl
  rw [← h6']
  exact hfib

/-- **The lattice theta function of a nonprincipal `η` is six times its norm-fiber theta series.**
`Σ_{z∈O} η(z) e^{−π N(z) τ} = 6 Σ_n a(n) e^{−π n τ}`, where `a = normFiberCoeff (idealCoeff η)`. -/
theorem hasSum_normFiber_theta (hη : η.residue ≠ 1) {τ : ℝ} (hτ : 0 < τ) :
    HasSum (fun n : ℕ => ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n *
        ((Real.exp (-π * n * τ) : ℝ) : ℂ))
      ((6 : ℂ)⁻¹ * (HeckeTheta.pair (coefficients η)).f τ) := by
  set φ : ℕ → ℂ := fun n => ((Real.exp (-π * n * τ) : ℝ) : ℂ) with hφ
  have hg : HasSum (fun z : O => elementCoeff η z * φ (Ideal.absNorm (Ideal.span {z})))
      ((HeckeTheta.pair (coefficients η)).f τ) := by
    apply coordinateEquiv.hasSum_iff.mp
    have h := HeckeTheta.theta_hasSum (coefficients η) hτ
    convert h using 1
    funext n
    simp only [Function.comp_apply, hφ, periodicCoeff_eq_elementCoeff, normForm_eq_absNorm_span]
    rfl
  have := hasSum_normFiber_of_element hη φ hg.summable
  rwa [hg.tsum_eq] at this

/-- The lattice theta pair of a nonprincipal `η` is strong: `f₀ = g₀ = 0`. -/
lemma isStrongFEPair (hη : η.residue ≠ 1) : IsStrongFEPair (HeckeTheta.pair (coefficients η)) :=
  ⟨by rw [HeckeTheta.pair_f₀, HeckeCharacterAnalytic.coefficients_zero_of_nonprincipal η hη],
   HeckeTheta.pair_g₀_eq_zero _ (HeckeCharacterAnalytic.coefficients_sum_eq_zero η hη)⟩

/-- `θ_a(t) = f(2t/√q)/6` where `f` is the lattice theta function of `η`. -/
lemma theta_a_eq (hη : η.residue ≠ 1) {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t =
      (6 : ℂ)⁻¹ * (HeckeTheta.pair (coefficients η)).f (2 / Real.sqrt q * t) := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have h := (hasSum_normFiber_theta hη (τ := 2 / Real.sqrt q * t) (by positivity)).tsum_eq
  rw [← h]
  unfold theta
  refine tsum_congr (fun n => ?_)
  congr 2
  congr 1
  field_simp

/-- **Mellin transform of the norm-fiber theta series.** For every `s`,
`∫_0^∞ θ_a(t) t^{s−1} dt = (1/6)(√q/2)^s Λ_η(s)` (convergent), where `Λ_η` is the completed lattice
function. -/
lemma mellin_theta_a (hη : η.residue ≠ 1) {q : ℝ} (hq : 0 < q) (s : ℂ) :
    IntegrableOn (fun t : ℝ => theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t *
        (t : ℂ) ^ (s - 1)) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t *
        (t : ℂ) ^ (s - 1) =
      (6 : ℂ)⁻¹ * (((2 / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * HeckeTheta.completed (coefficients η) s := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set c : ℝ := 2 / Real.sqrt q with hc
  have hc0 : 0 < c := by positivity
  set P := HeckeTheta.pair (coefficients η) with hP
  have hS := isStrongFEPair hη
  have hM := hS.hasMellin s
  have hkey : ∀ t ∈ Set.Ioi (0 : ℝ),
      theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t * (t : ℂ) ^ (s - 1) =
        (t : ℂ) ^ (s - 1) • ((6 : ℂ)⁻¹ • P.f (c * t)) := by
    intro t ht
    rw [theta_a_eq hη hq ht, smul_eq_mul, smul_eq_mul]
    ring
  have hconv : MellinConvergent (fun t => (6 : ℂ)⁻¹ • P.f (c * t)) s :=
    ((MellinConvergent.comp_mul_left (f := P.f) hc0).2 hM.1).const_smul (6 : ℂ)⁻¹
  constructor
  · exact hconv.congr_fun (fun t ht => (hkey t ht).symm) measurableSet_Ioi
  · rw [setIntegral_congr_fun measurableSet_Ioi hkey]
    have h1 : mellin (fun t => (6 : ℂ)⁻¹ • P.f (c * t)) s = (6 : ℂ)⁻¹ • mellin (fun t => P.f (c * t)) s :=
      mellin_const_smul (fun t => P.f (c * t)) s (6 : ℂ)⁻¹
    have h2 := mellin_comp_mul_left P.f s hc0
    have h3 : mellin P.f s = P.Λ s := hM.2
    change mellin (fun t => (6 : ℂ)⁻¹ • P.f (c * t)) s = _
    rw [h1, h2, h3, smul_eq_mul, smul_eq_mul]
    simp only [HeckeTheta.completed, hP]
    ring

/-- The Mellin integral of `θ_a` over `(1, ∞)` is the full Mellin transform minus the small-`t` part. -/
lemma integral_Ioi_one_theta_a (hη : η.residue ≠ 1) {q : ℝ} (hq : 0 < q) (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t *
        (t : ℂ) ^ (s - 1) =
      (6 : ℂ)⁻¹ * (((2 / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * HeckeTheta.completed (coefficients η) s -
        ∫ t in Set.Ioc (0 : ℝ) 1, theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t *
          (t : ℂ) ^ (s - 1) := by
  obtain ⟨hint, hval⟩ := mellin_theta_a hη hq s
  have h1 : IntegrableOn (fun t : ℝ => theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t *
      (t : ℂ) ^ (s - 1)) (Set.Ioc 0 1) := hint.mono_set Set.Ioc_subset_Ioi_self
  have h2 : IntegrableOn (fun t : ℝ => theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t *
      (t : ℂ) ^ (s - 1)) (Set.Ioi 1) := hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hsplit := setIntegral_union (Set.Ioc_disjoint_Ioi (le_refl (1 : ℝ))) measurableSet_Ioi h1 h2
  rw [Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)] at hsplit
  rw [← hval, hsplit]
  ring

/-- Small-`x` bound for the lattice theta function of a nonprincipal `η`: `f(x) = O(x)` as `x → 0⁺`. -/
lemma lattice_theta_small (hη : η.residue ≠ 1) :
    ∃ C τ₀ : ℝ, 0 < τ₀ ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ τ₀ →
      ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x := by
  have h := (isStrongFEPair hη).hf_zero 1
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioc_subset] at hC
  obtain ⟨τ₀, hτ₀, hsub⟩ := hC
  refine ⟨max C 0, τ₀, hτ₀, le_max_right _ _, fun x hx hxτ => ?_⟩
  have hmem := hsub ⟨hx, hxτ⟩
  simp only [Set.mem_ofPred_eq, Real.rpow_one, Real.norm_eq_abs, abs_of_pos hx] at hmem
  exact hmem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx.le)

/-- The small-`t` part of the Mellin integral is `O(1/√q)`. -/
lemma norm_integral_Ioc_theta_a_le (hη : η.residue ≠ 1) {q C τ₀ : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt q ≤ τ₀) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∫ t in Set.Ioc (0 : ℝ) 1, theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t *
        (t : ℂ) ^ (s - 1)‖ ≤ C * (2 / Real.sqrt q) / 6 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set c : ℝ := 2 / Real.sqrt q with hc
  have hc0 : 0 < c := by positivity
  have hmeas : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by simp
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t * (t : ℂ) ^ (s - 1)‖ ≤
        C * c / 6 := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [theta_a_eq hη hq ht0, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hf' := hf (c * t) (by positivity) (by nlinarith)
    have hpow : t ^ (s - 1).re = t ^ s.re / t := by
      rw [Complex.sub_re, Complex.one_re, Real.rpow_sub_one ht0.ne']
    have hle : t ^ s.re ≤ 1 := Real.rpow_le_one ht0.le ht1 hs
    have h6 : ‖(6 : ℂ)⁻¹‖ = 1 / 6 := by simp
    rw [h6, hpow]
    calc 1 / 6 * ‖(HeckeTheta.pair (coefficients η)).f (c * t)‖ * (t ^ s.re / t)
        ≤ 1 / 6 * (C * (c * t)) * (t ^ s.re / t) := by gcongr
      _ = C * c / 6 * t ^ s.re := by field_simp
      _ ≤ C * c / 6 * 1 := by gcongr
      _ = C * c / 6 := mul_one _
  have h := norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume) hmeas hbound
  simpa [Measure.real] using h

lemma cpow_two_div_sqrt {q : ℝ} (hq : 0 < q) (s : ℂ) :
    (((2 / Real.sqrt q : ℝ) : ℂ)) ^ (-s) = (π : ℂ) ^ s * ((scale q : ℝ) : ℂ) ^ s := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  have hX := scale_pos hq
  have hx : 0 < 2 / Real.sqrt q := by positivity
  have hxy : (2 / Real.sqrt q) * (π * scale q) = 1 := by
    unfold scale; field_simp
  have h1 : (((2 / Real.sqrt q : ℝ) : ℂ)) ^ s * (((π * scale q : ℝ) : ℂ)) ^ s = 1 := by
    rw [← Complex.mul_cpow_ofReal_nonneg hx.le (by positivity), ← Complex.ofReal_mul, hxy]
    simp
  rw [Complex.cpow_neg, inv_eq_of_mul_eq_one_right h1, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le hX.le]

/-- The coefficient difference `S − 6a`: it vanishes on the window and grows at most like `12 n²`. -/
def diffCoeff (Lv : StripLevel η) (n : ℕ) : ℂ :=
  Lv.coeff n - 6 * ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n

lemma diffCoeff_window (Lv : StripLevel η) (hc : Lv.c = 6) {n : ℕ} (hn : n < Lv.N) :
    diffCoeff Lv n = 0 := by
  unfold diffCoeff
  rw [Lv.cm_window n hn, hc]
  ring

lemma rpow_three_halves_le_sq (n : ℕ) : (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    calc (n : ℝ) ^ ((3 : ℝ) / 2) ≤ (n : ℝ) ^ ((2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = (n : ℝ) ^ 2 := by rw [Real.rpow_natCast]

lemma diffCoeff_bound (Lv : StripLevel η)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2) (n : ℕ) :
    ‖diffCoeff Lv n‖ ≤ 12 * (n : ℝ) ^ 2 := by
  unfold diffCoeff
  calc ‖Lv.coeff n - 6 * ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖
      ≤ ‖Lv.coeff n‖ + ‖6 * ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ := norm_sub_le _ _
    _ ≤ 6 * (n : ℝ) ^ 2 + 6 * (1 * (n : ℝ) ^ 2) := by
        gcongr
        · exact (Lv.norm_coeff_le n).trans (by gcongr; exact rpow_three_halves_le_sq n)
        · rw [norm_mul]; simp only [Complex.norm_ofNat]; linarith [ha n]
    _ = 12 * (n : ℝ) ^ 2 := by ring

lemma dual_bound_sq (Lv : StripLevel η) (n : ℕ) : ‖Lv.D n‖ ≤ 6 * (n : ℝ) ^ 2 :=
  (Lv.dual_bound n).trans (by gcongr; exact rpow_three_halves_le_sq n)

/-- **Level-wise error formula.** `F − L` is the small-`t` part of the lattice Mellin integral plus the
two tails (the main sum past the window, and the dual sum). -/
lemma F_sub_L_eq (hη : η.residue ≠ 1) (Lv : StripLevel η) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hN1 : 1 ≤ Lv.N)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2)
    {s : ℂ} (hs : 0 < s.re) :
    Lv.F s - LFunction η s =
      (-(∫ t in Set.Ioc (0 : ℝ) 1, theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) Lv.q t *
          (t : ℂ) ^ (s - 1)) +
        ((∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1)) -
          ∫ t in Set.Ioi (1 : ℝ), theta Lv.D Lv.q t * (t : ℂ) ^ (1 - s)) / 6) /
      (((scale Lv.q : ℝ) : ℂ) ^ s * Complex.Gamma s) := by
  have hq := Lv.q_pos
  have hX0 : 0 < scale Lv.q := by linarith
  have hΓ : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs
  have hA : ((scale Lv.q : ℝ) : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (by exact_mod_cast hX0.ne')
  have hπ : (π : ℂ) ^ s ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    push Not
    intro h
    exact absurd h (by exact_mod_cast Real.pi_pos.ne')
  -- the integral of the level's main theta function
  have hint_a : IntegrableOn (fun t : ℝ => theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η))
      Lv.q t * (t : ℂ) ^ (s - 1)) (Set.Ioi 1) :=
    (mellin_theta_a hη hq s).1.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hint_b : IntegrableOn (fun t : ℝ => theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1))
      (Set.Ioi 1) :=
    integrableOn_theta_cpow (m := s.re - 1) (N := Lv.N) hq hX (by norm_num) hN1
      (fun n hn => diffCoeff_window Lv hc hn) (diffCoeff_bound Lv ha) (by simp) (by linarith)
  have hSint : ∫ t in Set.Ioi (1 : ℝ), theta Lv.coeff Lv.q t * (t : ℂ) ^ (s - 1) =
      6 * (∫ t in Set.Ioi (1 : ℝ), theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) Lv.q t *
          (t : ℂ) ^ (s - 1)) +
        ∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1) := by
    rw [← integral_const_mul, ← integral_add (hint_a.const_mul 6) hint_b]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    have := theta_decomp (c := 6) hq ht0 (S := Lv.coeff)
      (a := ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) (b := diffCoeff Lv)
      (fun n => by unfold diffCoeff; ring) ha (diffCoeff_bound Lv ha)
    simp only [this]
    ring
  unfold StripLevel.F completed
  rw [show Real.sqrt Lv.q / (2 * π) = scale Lv.q from rfl]
  rw [hSint, integral_Ioi_one_theta_a hη hq s, cpow_two_div_sqrt hq s, hc]
  simp only [LFunction, continuedLattice, HeckeTheta.latticeL]
  field_simp
  ring

/-- The exponential-power integral appearing in the tail bounds. -/
def tailConst (R : ℝ) : ℝ := ∫ t in Set.Ioi (1 : ℝ), t ^ R * Real.exp (-(1 / 4) * t)

/-- **Level-wise error bound.** -/
lemma norm_F_sub_L_le (hη : η.residue ≠ 1) (Lv : StripLevel η) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {s : ℂ} (hs : 0 < s.re) {R G : ℝ} (hR : 1 ≤ R) (hsR : s.re ≤ R + 1)
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) :
    ‖Lv.F s - LFunction η s‖ ≤
      G * (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by
  have hq := Lv.q_pos
  have hX0 : 0 < scale Lv.q := by linarith
  have hN1 : 1 ≤ Lv.N := by
    have : (1 : ℝ) ≤ Lv.N := hX.trans hy
    exact_mod_cast this
  rw [F_sub_L_eq hη Lv hc hX hN1 ha hs]
  set A : ℂ := ((scale Lv.q : ℝ) : ℂ) ^ s with hA
  have hAnorm : 1 ≤ ‖A‖ := by
    rw [hA, Complex.norm_cpow_eq_rpow_re_of_pos hX0]
    exact Real.one_le_rpow hX hs.le
  set Rr := ∫ t in Set.Ioc (0 : ℝ) 1, theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η))
    Lv.q t * (t : ℂ) ^ (s - 1) with hRr
  set Mb := ∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1) with hMb
  set MD := ∫ t in Set.Ioi (1 : ℝ), theta Lv.D Lv.q t * (t : ℂ) ^ (1 - s) with hMD
  have hRr' : ‖Rr‖ ≤ C * (2 / Real.sqrt Lv.q) / 6 :=
    norm_integral_Ioc_theta_a_le hη hq hC hf hτ hs.le
  have hMb' : ‖Mb‖ ≤ 160 * 12 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) *
      tailConst R :=
    norm_integral_theta_le hq hX (by norm_num) (fun n hn => diffCoeff_window Lv hc hn)
      (diffCoeff_bound Lv ha) hy (by simp; linarith) (by linarith)
  have hMD' : ‖MD‖ ≤ 160 * 6 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) *
      tailConst R :=
    norm_integral_theta_le hq hX (by norm_num) Lv.dual_window (dual_bound_sq Lv) hy
      (by simp; linarith) (by linarith)
  have hJ : 0 ≤ tailConst R := by
    unfold tailConst
    refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_))
    have : 0 < t := lt_trans zero_lt_one ht
    simp only [Pi.zero_apply]
    positivity
  have hE : 0 ≤ scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R := by
    positivity
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hT : ‖-Rr + (Mb - MD) / 6‖ ≤ C * (2 / Real.sqrt Lv.q) / 6 +
      480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R) := by
    calc ‖-Rr + (Mb - MD) / 6‖ ≤ ‖-Rr‖ + ‖(Mb - MD) / 6‖ := norm_add_le _ _
      _ = ‖Rr‖ + ‖Mb - MD‖ / 6 := by
          rw [norm_neg, norm_div]; simp
      _ ≤ ‖Rr‖ + (‖Mb‖ + ‖MD‖) / 6 := by gcongr; exact norm_sub_le _ _
      _ ≤ C * (2 / Real.sqrt Lv.q) / 6 + (160 * 12 * scale Lv.q ^ 3 *
            Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R +
          160 * 6 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R) / 6 := by
          gcongr
      _ = _ := by ring
  have hΓinv : ‖Complex.Gamma s‖⁻¹ ≤ G := by rwa [norm_inv] at hG
  have hΓ0 : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos hs)
  have hA0 : 0 < ‖A‖ := by linarith
  have hAinv : ‖A‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hAnorm
  rw [norm_div, norm_mul]
  calc ‖-Rr + (Mb - MD) / 6‖ / (‖A‖ * ‖Complex.Gamma s‖)
      = ‖-Rr + (Mb - MD) / 6‖ * (‖A‖⁻¹ * ‖Complex.Gamma s‖⁻¹) := by rw [div_eq_mul_inv, mul_inv]
    _ ≤ ‖-Rr + (Mb - MD) / 6‖ * (1 * G) := by
        gcongr
    _ ≤ (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) * (1 * G) := by
        gcongr
    _ = _ := by ring

/-! ### The sequence of levels -/

lemma eventually_N_gt (levels : ℕ → StripLevel η)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop) (n : ℕ) :
    ∀ᶠ k in atTop, n < (levels k).N := by
  have h1 := hN.eventually_ge_atTop 1
  have h2 := (Real.tendsto_sqrt_atTop.comp hq).eventually_ge_atTop ((n : ℝ) + 1)
  filter_upwards [h1, h2] with k hk1 hk2
  have hsq : 0 < Real.sqrt (levels k).q := by
    have : (0 : ℝ) < n + 1 := by positivity
    exact lt_of_lt_of_le this hk2
  have h3 : Real.sqrt (levels k).q ≤ ((levels k).N : ℝ) := by rwa [one_le_div hsq] at hk1
  have h4 : (n : ℝ) < ((levels k).N : ℝ) := by
    have : Real.sqrt (levels k).q ≥ (n : ℝ) + 1 := hk2
    linarith
  exact_mod_cast h4

/-- The norm-fiber coefficients of `η` grow at most like `n²`. (Along a sequence of levels with
`N → ∞`, `a(n) = S(n)/6` for `n < N`, and `|S(n)| ≤ 6 n^{3/2}`.) -/
lemma normFiber_bound (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop) (n : ℕ) :
    ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2 := by
  obtain ⟨k, hk⟩ := (eventually_N_gt levels hq hN n).exists
  have hcm := (levels k).cm_window n hk
  rw [hc k] at hcm
  have h := (levels k).norm_coeff_le n
  rw [hcm, norm_mul] at h
  have h6 : ‖(6 : ℂ)‖ = 6 := by simp
  rw [h6] at h
  have h7 : ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ (n : ℝ) ^ ((3 : ℝ) / 2) := by
    linarith
  linarith [rpow_three_halves_le_sq n]

/-- **Logarithmic window.** The window outgrows `√q` by a logarithm: `q^m e^{−N/√q} → 0` for every `m`
(equivalently `N/(√q log q) → ∞`; see `logWindow_of_div_log`). This is what the dual estimate needs:
the weaker `N/√q → ∞` alone does not beat the polynomial size `q^{O(1)}` of the dual tail. -/
def LogWindow (levels : ℕ → StripLevel η) : Prop :=
  ∀ m : ℕ, Tendsto (fun k => (levels k).q ^ m *
    Real.exp (-(((levels k).N : ℝ) / Real.sqrt (levels k).q))) atTop (𝓝 0)

/-- `N/(√q log q) → ∞` gives the logarithmic window. -/
lemma logWindow_of_div_log (levels : ℕ → StripLevel η)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (h : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) : LogWindow levels := by
  intro m
  have hinv : Tendsto (fun k => ((levels k).q)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hq
  refine squeeze_zero' ?_ ?_ hinv
  · exact Filter.Eventually.of_forall (fun k => by
      have := (levels k).q_pos
      positivity)
  · filter_upwards [h.eventually_ge_atTop ((m : ℝ) + 1), hq.eventually_gt_atTop 1] with k hk hq1
    have hq0 : 0 < (levels k).q := by linarith
    have hsq : 0 < Real.sqrt (levels k).q := Real.sqrt_pos.2 hq0
    have hlog : 0 < Real.log (levels k).q := Real.log_pos hq1
    have h1 : ((m : ℝ) + 1) * Real.log (levels k).q ≤ ((levels k).N : ℝ) / Real.sqrt (levels k).q := by
      rw [le_div_iff₀ (by positivity)] at hk
      rw [le_div_iff₀ hsq]
      nlinarith
    have h2 : Real.exp (-(((levels k).N : ℝ) / Real.sqrt (levels k).q)) ≤
        Real.exp (-(((m : ℝ) + 1) * Real.log (levels k).q)) := Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-(((m : ℝ) + 1) * Real.log (levels k).q)) = ((levels k).q ^ (m + 1))⁻¹ := by
      have e : ((m : ℝ) + 1) * Real.log (levels k).q = ((m + 1 : ℕ) : ℝ) * Real.log (levels k).q := by
        push_cast; ring
      rw [e, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hq0]
    calc (levels k).q ^ m * Real.exp (-(((levels k).N : ℝ) / Real.sqrt (levels k).q))
        ≤ (levels k).q ^ m * ((levels k).q ^ (m + 1))⁻¹ := by
          rw [← h3]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((levels k).q)⁻¹ := by field_simp; ring

lemma tail_term_le {q N : ℝ} (hq : 1 ≤ q) (hN : 0 ≤ N) :
    scale q ^ 3 * Real.exp (-(N / (4 * scale q))) ≤ q ^ 2 * Real.exp (-(N / Real.sqrt q)) := by
  have hq0 : 0 < q := by linarith
  have hs1 : 1 ≤ Real.sqrt q := by rw [Real.one_le_sqrt]; exact hq
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hX0 := scale_pos hq0
  have hXle : scale q ≤ Real.sqrt q := by
    unfold scale
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  have h1 : scale q ^ 3 ≤ q ^ 2 := by
    have hc : Real.sqrt q ^ 3 = Real.sqrt q * q := by
      calc Real.sqrt q ^ 3 = Real.sqrt q * (Real.sqrt q * Real.sqrt q) := by ring
        _ = Real.sqrt q * q := by rw [hsq]
    calc scale q ^ 3 ≤ Real.sqrt q ^ 3 := by gcongr
      _ = Real.sqrt q * q := hc
      _ ≤ q * q := by
          apply mul_le_mul_of_nonneg_right _ hq0.le
          nlinarith
      _ = q ^ 2 := by ring
  have h2 : Real.exp (-(N / (4 * scale q))) ≤ Real.exp (-(N / Real.sqrt q)) := by
    apply Real.exp_le_exp.2
    have h4 : 4 * scale q ≤ Real.sqrt q := by
      unfold scale
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three, Real.sqrt_nonneg q]
    have := div_le_div_of_nonneg_left hN (by positivity) h4
    linarith
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-- **The strip connection, with a logarithmic window.** The levels' continued evolutions converge to
`L(η, ·)` locally uniformly on `Re s > ½` (in fact the proof works on all of `Re s > 0`), provided the
windows outgrow `√q` by a logarithm (`LogWindow`: `q^m e^{−N/√q} → 0` for all `m`, e.g.
`N/(√q log q) → ∞`; for the CM levels `N/√q ≈ √p/|D|`, which is polynomial in `q`).

Proof: `F − L = −R + (M_b − M_D)/6` over `X^s Γ(s)` (`F_sub_L_eq`), where `R` is the small-`t` part of
the lattice Mellin integral, `O(1/√q)` since the lattice theta function of a nonprincipal `η` is `O(x)`
as `x → 0`; `M_b` is the main sum past the window and `M_D` the dual sum, both bounded by
`X³ e^{−N/4X}` times a constant (`norm_integral_theta_le`). -/
theorem strip_tendsto_of_log (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop)
    (hlog : LogWindow levels) :
    TendstoLocallyUniformlyOn (fun k => (levels k).F) (LFunction η) atTop {s : ℂ | 1 / 2 < s.re} := by
  obtain ⟨C, τ₀, hτ₀, hC, hf⟩ := lattice_theta_small hη
  have ha := normFiber_bound levels hc hq hN
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact
    (isOpen_lt continuous_const Complex.continuous_re)]
  intro K hKU hKc
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.exists_norm_le
  set R : ℝ := max R₀ 1 with hRdef
  have hR1 : 1 ≤ R := le_max_right _ _
  have hGcont : Continuous (fun s : ℂ => (Complex.Gamma s)⁻¹) := by
    have := Complex.differentiable_one_div_Gamma.continuous
    simpa only [one_div] using this
  obtain ⟨G, hG⟩ := hKc.exists_bound_of_continuousOn hGcont.continuousOn
  set J : ℝ := tailConst R with hJ
  -- the error bound tends to zero
  have h1 : Tendsto (fun k => 2 / Real.sqrt (levels k).q) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hq)
  have h2 : Tendsto (fun k => scale (levels k).q ^ 3 *
      Real.exp (-(((levels k).N : ℝ) / (4 * scale (levels k).q)))) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (hlog 2)
    · exact Filter.Eventually.of_forall (fun k => by
        have := scale_pos (levels k).q_pos
        positivity)
    · filter_upwards [hq.eventually_ge_atTop 1] with k hk
      exact tail_term_le hk (Nat.cast_nonneg _)
  have hlim : Tendsto (fun k => G * (C * (2 / Real.sqrt (levels k).q) / 6 +
      480 * (scale (levels k).q ^ 3 *
        Real.exp (-(((levels k).N : ℝ) / (4 * scale (levels k).q))) * J))) atTop (𝓝 0) := by
    have := (((h1.const_mul C).div_const 6).add ((h2.mul_const J).const_mul 480)).const_mul G
    simpa using this
  have hev1 := hlim.eventually_lt_const hε
  have hev2 : ∀ᶠ k in atTop, 1 ≤ scale (levels k).q := by
    filter_upwards [hq.eventually_ge_atTop ((2 * π) ^ 2)] with k hk
    have hq0 : 0 < (levels k).q := lt_of_lt_of_le (by positivity) hk
    unfold scale
    rw [le_div_iff₀ (by positivity), one_mul]
    exact Real.le_sqrt_of_sq_le hk
  have hev3 : ∀ᶠ k in atTop, scale (levels k).q ≤ ((levels k).N : ℝ) := by
    filter_upwards [hN.eventually_ge_atTop 1, hq.eventually_gt_atTop 0] with k hk hq0
    have hsq : 0 < Real.sqrt (levels k).q := Real.sqrt_pos.2 hq0
    have h3 : Real.sqrt (levels k).q ≤ ((levels k).N : ℝ) := by rwa [one_le_div hsq] at hk
    have h4 : scale (levels k).q ≤ Real.sqrt (levels k).q := by
      unfold scale
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_gt_three, Real.sqrt_nonneg (levels k).q]
    linarith
  have hev4 : ∀ᶠ k in atTop, 2 / Real.sqrt (levels k).q ≤ τ₀ :=
    (h1.eventually_lt_const hτ₀).mono (fun k hk => hk.le)
  filter_upwards [hev1, hev2, hev3, hev4] with k hk1 hk2 hk3 hk4
  intro s hs
  have hsre : 0 < s.re := by
    have := hKU hs
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have hsR : s.re ≤ R + 1 := by
    have h1 : s.re ≤ ‖s‖ := Complex.re_le_norm s
    have h2 : ‖s‖ ≤ R₀ := hR₀ s hs
    have h3 : R₀ ≤ R := le_max_left _ _
    linarith
  rw [dist_comm, dist_eq_norm]
  exact lt_of_le_of_lt (norm_F_sub_L_le hη (levels k) (hc k) hk2 hk3 ha hC hf hk4 hsre hR1 hsR
    (hG s hs)) hk1

/-- **The connection: the levels converge to `L(η, ·)` on the strip.** `η` is nonprincipal, and the windows
outgrow `√q` by a logarithm (`N/(√q log q) → ∞`; for the CM levels `N/√q ≈ √p/|D|`). The main sum is a
smoothed partial sum of `L(η, s)` of length `√q`, exact inside the window. The dual sum vanishes on the
window and decays like `e^{−2πN/√q}` beyond it. -/
theorem strip_tendsto (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) :
    TendstoLocallyUniformlyOn (fun k => (levels k).F) (LFunction η) atTop {s : ℂ | 1 / 2 < s.re} := by
  have hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hNlog
    filter_upwards [hq.eventually_ge_atTop (Real.exp 1)] with k hk
    have hq0 : 0 < (levels k).q := lt_of_lt_of_le (Real.exp_pos 1) hk
    have hlog1 : 1 ≤ Real.log (levels k).q := by
      rw [Real.le_log_iff_exp_le hq0]; exact hk
    rw [← div_div]
    exact div_le_self (by positivity) hlog1
  exact strip_tendsto_of_log hη levels hc hq hN (logWindow_of_div_log levels hq hNlog)

/-- **`L(η, s) ≠ 0` on `Re s > ½` from the strip levels.** Combine the strip convergence with local
zero-freeness: each compact part of the half-plane is eventually zero-free for the levels. -/
theorem LFunction_ne_zero_of_strip_levels (hη : η.residue ≠ 1) (levels : ℕ → StripLevel η)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    (hzf : ∀ K ⊆ {s : ℂ | 1 / 2 < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0)
    (s : ℂ) (hs : 1 / 2 < s.re) : LFunction η s ≠ 0 :=
  LFunction_ne_zero_of_locally_zeroFree_limit η (fun k => (levels k).F)
    (fun k => (levels k).F_differentiableOn.mono (fun z hz => by
      simp only [Set.mem_ofPred_eq] at hz ⊢; linarith))
    hzf (strip_tendsto hη levels hc hq hNlog) s hs

end Bridge.CMStrip

end

end OAI

#print axioms OAI.Bridge.CMStrip.strip_tendsto_of_log
#print axioms OAI.Bridge.CMStrip.strip_tendsto
#print axioms OAI.Bridge.CMStrip.LFunction_ne_zero_of_strip_levels
