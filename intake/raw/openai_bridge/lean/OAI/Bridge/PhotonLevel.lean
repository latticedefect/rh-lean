import OAI.Bridge.StrongFrontExp

/-!
# The photon level structure (2026-10-20)

The trivial-character CM levels (the photon tower for `ζ`), as `CMStrip.StripLevel` is for the cubic `η`.

**Target** (`PhotonTarget`): a weight-1 theta `θ_b(t) = Σ_{n ≥ 0} b(n) e^{−2πnt/√Q}` with constant term `b₀`
and functional equation `θ_b(1/y) = y·θ_b(y)`. For `L_*` this is the Epstein sum over the three classes of
discriminant `−108`, so `Q = 108` and `b₀ = 3/2`. Its completed function and L-function are
`Λ_b(s) = ∫_1^∞ (θ_b − b₀)(t^{s−1} + t^{−s}) dt + b₀/(s−1) − b₀/s` and `L_b(s) = Λ_b(s)/((√Q/2π)^s Γ(s))`.

**Level** (`PhotonLevel`): coefficients `S` with `S(n) = 6 b(n)` for `n < N` (the CM window, `n = 0` included,
so `S(0) = 6 b₀`: the photon constant), and the Fricke identity `θ_S(1/y) = y²·θ_S(y)` (`D = S`, `ε = −1`).
Its completed function is `M(s) = ∫_1^∞ (θ_S − S₀)(t^{s−1} + t^{1−s}) dt + S₀/(s−2) − S₀/s`. Then
`F(s) = M(s)/(6 X^s Γ(s))`, with `X = √q/2π`. The renormalized level is
`R(s) = F(s) − λ^{s−2} Λ_b(2−s)/(X^s Γ(s))`, with `λ = √(Q/q)`; this is `F − X^{2−2s} Γ(2−s)/Γ(s) · L_b(2−s)`.

**The exact identity** (`R_sub_L_eq`):
`R(s) − L_b(s) = (Δ(s)/6 − λ^{−s} E(s) − λ^{s−2} E(2−s)) / (X^s Γ(s))`, where
`E(s) = ∫_{1/λ}^∞ (θ_b − b₀) v^{−s} dv` is exponentially small in `√(q/Q)`, and `Δ` is the window tail
(coefficients `S − 6b`, which vanish below `N`). Every polar term cancels. The `λ^{−1}/(s−1)` poles of the main
and dual parts cancel each other (Ward), and the photon constant `S₀ = 6b₀` cancels the rest.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.PhotonLevels
open Bridge.CMStrip

/-! ### Helpers: theta functions with the constant term removed -/

namespace Aux

/-- The coefficients with the constant term removed. -/
def zap (a : ℕ → ℂ) : ℕ → ℂ := fun n => if n = 0 then 0 else a n

lemma zap_bound {a : ℕ → ℂ} {B K : ℝ} (ha : ∀ n, ‖a n‖ ≤ B * (n : ℝ) ^ 2 + K) (n : ℕ) :
    ‖zap a n‖ ≤ (max B 0 + max K 0) * (n : ℝ) ^ 2 := by
  unfold zap
  split_ifs with h
  · subst h; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have hn : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    calc ‖a n‖ ≤ B * (n : ℝ) ^ 2 + K := ha n
      _ ≤ max B 0 * (n : ℝ) ^ 2 + max K 0 * (n : ℝ) ^ 2 := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        · calc K ≤ max K 0 := le_max_left _ _
            _ ≤ max K 0 * (n : ℝ) ^ 2 := le_mul_of_one_le_right (le_max_right _ _) hn
      _ = _ := by ring

lemma bound_nonneg {a : ℕ → ℂ} {B : ℝ} (ha : ∀ n, ‖a n‖ ≤ B * (n : ℝ) ^ 2) : 0 ≤ B := by
  have := (norm_nonneg _).trans (ha 1)
  simpa using this

/-- `θ_a − a₀ = θ_{a − a₀δ₀}`. -/
lemma theta_sub {a : ℕ → ℂ} {B q t : ℝ} (hq : 0 < q) (ht : 0 < t)
    (ha : ∀ n, ‖zap a n‖ ≤ B * (n : ℝ) ^ 2) :
    theta a q t - a 0 = theta (zap a) q t := by
  have hs := summable_theta_term hq ht ha
  have hs' : Summable (fun n : ℕ => a n * ((Real.exp (-2 * π * n * t / Real.sqrt q) : ℝ) : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_nat_add_iff 1).mpr hs).congr (fun n => ?_)
    simp [zap]
  unfold theta
  rw [hs.tsum_eq_zero_add, hs'.tsum_eq_zero_add]
  simp [zap]

lemma continuousOn_theta_Ici {c : ℕ → ℂ} {B q a : ℝ} (hq : 0 < q) (ha : 0 < a) (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ B * (n : ℝ) ^ 2) : ContinuousOn (theta c q) (Set.Ici a) := by
  have hX := scale_pos hq
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := a / scale q) (by positivity)).mul_left B
  unfold theta
  refine continuousOn_tsum (u := fun n : ℕ => B * ((n : ℝ) ^ 2 * Real.exp (-(a / scale q) * n)))
    (fun n => ?_) hs (fun n t ht => ?_)
  · apply Continuous.continuousOn
    fun_prop
  · have ht1 : a ≤ t := ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      exp_theta_eq hq]
    calc ‖c n‖ * Real.exp (-((n : ℝ) * t / scale q))
        ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / scale q)) :=
          mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le
      _ ≤ B * (n : ℝ) ^ 2 * Real.exp (-(a / scale q) * n) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.2
          have : (n : ℝ) * a ≤ n * t := mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg n)
          have h2 : (n : ℝ) * a / scale q ≤ n * t / scale q := div_le_div_of_nonneg_right this hX.le
          have : -(a / scale q) * n = -((n : ℝ) * a / scale q) := by ring
          rw [this]; linarith
      _ = _ := by ring

/-- The decay constant of `norm_theta_le_exp`. -/
def decayConst (B q : ℝ) : ℝ :=
  Real.exp (1 / scale q) * ∑' n : ℕ, B * ((n : ℝ) ^ 2 * Real.exp (-(1 / scale q) * n))

/-- **Exponential decay** for `t ≥ 1`: `‖θ_c(t)‖ ≤ K·e^{−t/X}` when `c` grows like `n²`
(so `c 0 = 0`). -/
lemma norm_theta_le_exp {c : ℕ → ℂ} {B q t : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    (hc : ∀ n, ‖c n‖ ≤ B * (n : ℝ) ^ 2) (ht : 1 ≤ t) :
    ‖theta c q t‖ ≤ decayConst B q * Real.exp (-(1 / scale q) * t) := by
  have hX := scale_pos hq
  have hs := (Real.summable_pow_mul_exp_neg_nat_mul 2 (r := 1 / scale q) (by positivity)).mul_left B
  set E : ℝ := Real.exp (-(1 / scale q) * (t - 1)) with hE
  have hgeo := hs.hasSum.mul_right E
  unfold theta
  refine (tsum_of_norm_bounded hgeo ?_).trans ?_
  · intro n
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      exp_theta_eq hq]
    calc ‖c n‖ * Real.exp (-((n : ℝ) * t / scale q))
        ≤ B * (n : ℝ) ^ 2 * Real.exp (-((n : ℝ) * t / scale q)) :=
          mul_le_mul_of_nonneg_right (hc n) (Real.exp_pos _).le
      _ ≤ B * (n : ℝ) ^ 2 * (Real.exp (-(1 / scale q) * n) * E) := by
          rcases Nat.eq_zero_or_pos n with h0 | hpos
          · subst h0; simp
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [hE, ← Real.exp_add]
          apply Real.exp_le_exp.2
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
          have : (n : ℝ) + (t - 1) ≤ n * t := by nlinarith
          have e : -(1 / scale q) * n + -(1 / scale q) * (t - 1) = -(((n : ℝ) + (t - 1)) / scale q) := by
            field_simp; ring
          rw [e, neg_le_neg_iff]
          exact div_le_div_of_nonneg_right this hX.le
      _ = B * ((n : ℝ) ^ 2 * Real.exp (-(1 / scale q) * n)) * E := by ring
  · rw [hE, decayConst, mul_comm (Real.exp _) _, mul_assoc]
    apply le_of_eq
    congr 1
    rw [← Real.exp_add]
    congr 1
    ring

lemma integrableOn_theta_cpow_Ioi {c : ℕ → ℂ} {B q : ℝ} (hq : 0 < q) (w : ℂ)
    (hc : ∀ n, ‖c n‖ ≤ B * (n : ℝ) ^ 2) :
    IntegrableOn (fun t : ℝ => theta c q t * (t : ℂ) ^ w) (Set.Ioi 1) := by
  have hB := bound_nonneg hc
  have hX := scale_pos hq
  set m : ℝ := max w.re 0
  have hg := (integrableOn_rpow_mul_exp (m := m) (b := 1 / scale q)
    (by have := le_max_right w.re 0; linarith) (by positivity)).const_mul (decayConst B q)
  refine Integrable.mono' hg ?_ ?_
  · have hc' : ContinuousOn (fun t : ℝ => theta c q t * (t : ℂ) ^ w) (Set.Ioi 1) := by
      refine ((continuousOn_theta hq hB hc).mono Set.Ioi_subset_Ici_self).mul ?_
      intro t ht
      have ht0 : (t : ℝ) ≠ 0 := by have : (1 : ℝ) < t := ht; linarith
      exact (Complex.continuousAt_ofReal_cpow_const t w (Or.inr ht0)).continuousWithinAt
    exact hc'.aestronglyMeasurable measurableSet_Ioi
  · refine ae_restrict_of_forall_mem measurableSet_Ioi (fun t ht => ?_)
    have ht1 : 1 ≤ t := le_of_lt ht
    have ht0 : 0 < t := by linarith
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have h1 := norm_theta_le_exp hq hB hc ht1
    have h2 : t ^ w.re ≤ t ^ m := Real.rpow_le_rpow_of_exponent_le ht1 (le_max_left _ _)
    have hK : 0 ≤ decayConst B q * Real.exp (-(1 / scale q) * t) :=
      (norm_nonneg _).trans h1
    calc ‖theta c q t‖ * t ^ w.re
        ≤ (decayConst B q * Real.exp (-(1 / scale q) * t)) * t ^ m :=
          mul_le_mul h1 h2 (Real.rpow_nonneg ht0.le _) hK
      _ = _ := by ring

/-- Level-scale theta is target theta rescaled by `λ = √(Q/q)`. -/
lemma rescale (c : ℕ → ℂ) {Q q : ℝ} (hQ : 0 < Q) (hq : 0 < q) (t : ℝ) :
    theta c q t = theta c Q (Real.sqrt (Q / q) * t) := by
  unfold theta
  congr 1; funext n
  congr 3
  rw [Real.sqrt_div hQ.le q]
  have h1 : Real.sqrt Q ≠ 0 := (Real.sqrt_pos.2 hQ).ne'
  have h2 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  field_simp

/-- The substitution `u = λt` on `(1, ∞)`. -/
lemma subst_Ioi (h : ℝ → ℂ) {l : ℝ} (hl : 0 < l) (w : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), h (l * t) * (t : ℂ) ^ (w - 1) =
      (l : ℂ) ^ (-w) * ∫ u in Set.Ioi l, h u * (u : ℂ) ^ (w - 1) := by
  have hl' : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have e : ∀ t : ℝ, 0 < t → h (l * t) * (t : ℂ) ^ (w - 1) =
      (l : ℂ) ^ (1 - w) * (h (l * t) * (((l * t : ℝ)) : ℂ) ^ (w - 1)) := by
    intro t ht
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hl.le ht.le]
    have : (l : ℂ) ^ (1 - w) * (l : ℂ) ^ (w - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hl']; simp
    linear_combination -(h (l * t) * (t : ℂ) ^ (w - 1)) * this
  rw [setIntegral_congr_fun measurableSet_Ioi (fun t ht => e t (lt_trans one_pos ht))]
  have hc := integral_comp_mul_left_Ioi (fun u => h u * (u : ℂ) ^ (w - 1)) 1 hl
  simp only [mul_one] at hc
  rw [integral_const_mul, hc, Complex.real_smul, ← mul_assoc]
  congr 1
  rw [Complex.ofReal_inv, Complex.cpow_sub _ _ hl', Complex.cpow_one, Complex.cpow_neg]
  field_simp

/-- **The fold at 1.** For `0 < λ ≤ 1` and `g(1/u) = u(g(u) + c) − c`:
`∫_λ^∞ g u^{w−1} = ∫_1^∞ g(u^{w−1} + u^{−w}) + c/(w−1) − c/w − ∫_{1/λ}^∞ g v^{−w}
  − cλ^{w−1}/(w−1) + cλ^w/w`. -/
lemma J_eq_gen {g : ℝ → ℂ} {c : ℂ} {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {w : ℂ} (hw0 : w ≠ 0)
    (hw1 : w ≠ 1) (hcont : ContinuousOn g (Set.Ici l))
    (hint : ∀ z : ℂ, IntegrableOn (fun u : ℝ => g u * (u : ℂ) ^ z) (Set.Ioi 1))
    (hfe : ∀ u : ℝ, 0 < u → g u⁻¹ = u * (g u + c) - c) :
    ∫ u in Set.Ioi l, g u * (u : ℂ) ^ (w - 1) =
      ((∫ u in Set.Ioi (1 : ℝ), g u * ((u : ℂ) ^ (w - 1) + (u : ℂ) ^ (-w))) + c / (w - 1) - c / w) -
        (∫ v in Set.Ioi (1 / l), g v * (v : ℂ) ^ (-w)) - c * (l : ℂ) ^ (w - 1) / (w - 1) +
          c * (l : ℂ) ^ w / w := by
  have hIcc : Set.uIcc l 1 = Set.Icc l 1 := Set.uIcc_of_le hl1
  have hpos : ∀ u ∈ Set.uIcc l 1, 0 < u := fun u hu => by
    rw [hIcc] at hu; exact lt_of_lt_of_le hl0 hu.1
  have hcp : ∀ z : ℂ, ContinuousOn (fun u : ℝ => (u : ℂ) ^ z) (Set.uIcc l 1) := fun z u hu =>
    (Complex.continuousAt_ofReal_cpow_const u z (Or.inr (hpos u hu).ne')).continuousWithinAt
  have hgc : ContinuousOn g (Set.uIcc l 1) :=
    hcont.mono (by rw [hIcc]; exact Set.Icc_subset_Ici_self)
  have hInt1 : IntervalIntegrable (fun u : ℝ => g u * (u : ℂ) ^ (w - 1)) volume l 1 :=
    (hgc.mul (hcp _)).intervalIntegrable
  rw [← intervalIntegral.integral_interval_add_Ioi' hInt1 (hint _)]
  have hfe' : Set.EqOn (fun u : ℝ => g u * (u : ℂ) ^ (w - 1))
      (fun u : ℝ => g u⁻¹ * (u : ℂ) ^ (w - 2) + c * (u : ℂ) ^ (w - 2) - c * (u : ℂ) ^ (w - 1))
      (Set.uIcc l 1) := by
    intro u hu
    have hu0 := hpos u hu
    have hu0' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have e : (u : ℂ) ^ (w - 2) = (u : ℂ) ^ (w - 1) * (u : ℂ)⁻¹ := by
      rw [show w - 2 = (w - 1) + (-1) by ring, Complex.cpow_add _ _ hu0', Complex.cpow_neg_one]
    simp only
    rw [hfe u hu0, e]
    field_simp
    ring
  rw [intervalIntegral.integral_congr hfe']
  have hA : IntervalIntegrable (fun u : ℝ => g u⁻¹ * (u : ℂ) ^ (w - 2)) volume l 1 := by
    apply ContinuousOn.intervalIntegrable
    refine ContinuousOn.congr
      (f := fun u : ℝ => ((u : ℂ) * (g u + c) - c) * (u : ℂ) ^ (w - 2)) ?_ ?_
    · exact (((Complex.continuous_ofReal.continuousOn).mul (hgc.add continuousOn_const)).sub
        continuousOn_const).mul (hcp _)
    · intro u hu
      simp only [hfe u (hpos u hu)]
  have hB2 : IntervalIntegrable (fun u : ℝ => c * (u : ℂ) ^ (w - 2)) volume l 1 :=
    (continuousOn_const.mul (hcp _)).intervalIntegrable
  have hB1 : IntervalIntegrable (fun u : ℝ => c * (u : ℂ) ^ (w - 1)) volume l 1 :=
    (continuousOn_const.mul (hcp _)).intervalIntegrable
  have h0 : (0 : ℝ) ∉ Set.uIcc l 1 := fun h => lt_irrefl _ (hpos 0 h)
  rw [intervalIntegral.integral_sub (hA.add hB2) hB1, intervalIntegral.integral_add hA hB2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cpow (Or.inr ⟨fun h => hw1 (by linear_combination h), h0⟩),
    integral_cpow (Or.inr ⟨fun h => hw0 (by linear_combination h), h0⟩)]
  -- the change of variables `v = 1/u`
  have hcov : ∫ u in l..1, g u⁻¹ * (u : ℂ) ^ (w - 2) =
      ∫ v in (1 : ℝ)..(1 / l), g v * (v : ℂ) ^ (-w) := by
    have hmin : min l 1 = l := min_eq_left hl1
    have h := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonpos
      (f := fun x : ℝ => x⁻¹) (f' := fun x : ℝ => -(x ^ 2)⁻¹)
      (g := fun v : ℝ => g v * (v : ℂ) ^ (-w)) (a := l) (b := 1)
      (ContinuousOn.inv₀ continuousOn_id (fun x hx => (hpos x hx).ne'))
      (fun x hx => by
        have : 0 < x := by rw [hmin] at hx; exact lt_trans hl0 hx.1
        exact hasDerivAt_inv this.ne')
      (fun x _ => by
        have : 0 ≤ (x ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg x)
        linarith)
    simp only [Function.comp_def, inv_one] at h
    rw [intervalIntegral.integral_symm (1 / l) 1, one_div, ← h, ← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    have hu0 := hpos u hu
    have hu0' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have harg : (u : ℂ).arg ≠ π := by
      rw [Complex.arg_ofReal_of_nonneg hu0.le]; exact Real.pi_pos.ne
    simp only
    rw [Complex.real_smul, Complex.ofReal_inv, Complex.inv_cpow _ _ harg, Complex.cpow_neg, inv_inv,
      Complex.cpow_sub _ _ hu0', Complex.cpow_two]
    push_cast
    field_simp
  rw [hcov]
  have hl1' : (1 : ℝ) ≤ 1 / l := by rw [le_div_iff₀ hl0]; linarith
  have hsplit := intervalIntegral.integral_interval_add_Ioi (hint (-w))
    ((hint (-w)).mono_set (Set.Ioi_subset_Ioi hl1'))
  have hadd : ∫ u in Set.Ioi (1 : ℝ), g u * ((u : ℂ) ^ (w - 1) + (u : ℂ) ^ (-w)) =
      (∫ u in Set.Ioi (1 : ℝ), g u * (u : ℂ) ^ (w - 1)) +
        ∫ u in Set.Ioi (1 : ℝ), g u * (u : ℂ) ^ (-w) := by
    rw [← integral_add (hint _) (hint _)]
    congr 1; funext u; ring
  rw [hadd, ← hsplit]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  rw [show w - 2 + 1 = w - 1 by ring, show w - 1 + 1 = w by ring]
  ring

end Aux

/-- **The photon target:** a weight-1 theta with constant term. -/
structure PhotonTarget where
  b : ℕ → ℂ
  Q : ℝ
  Q_pos : 0 < Q
  B : ℝ
  b_bound : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2 + ‖b 0‖
  fe : ∀ y : ℝ, 0 < y → theta b Q (1 / y) = (y : ℂ) * theta b Q y

namespace PhotonTarget

variable (T : PhotonTarget)

/-- The target's completed function `Λ_b`. -/
def completed (s : ℂ) : ℂ :=
  (∫ t in Set.Ioi (1 : ℝ), (theta T.b T.Q t - T.b 0) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (-s))) +
    T.b 0 / (s - 1) - T.b 0 / s

/-- The target's L-function `L_b = Λ_b/((√Q/2π)^s Γ(s))`. -/
def L (s : ℂ) : ℂ := T.completed s / (((scale T.Q : ℝ) : ℂ) ^ s * Complex.Gamma s)

/-- The far tail `E_a(s) = ∫_a^∞ (θ_b − b₀) v^{−s} dv`. -/
def farTail (a : ℝ) (s : ℂ) : ℂ :=
  ∫ v in Set.Ioi a, (theta T.b T.Q v - T.b 0) * (v : ℂ) ^ (-s)

/-- The bound constant of the target coefficients with `b₀` removed. -/
def B' : ℝ := max T.B 0 + max ‖T.b 0‖ 0

lemma zap_b_bound (n : ℕ) : ‖Aux.zap T.b n‖ ≤ T.B' * (n : ℝ) ^ 2 :=
  Aux.zap_bound T.b_bound n

lemma theta_sub_eq {q t : ℝ} (hq : 0 < q) (ht : 0 < t) :
    theta T.b q t - T.b 0 = theta (Aux.zap T.b) q t :=
  Aux.theta_sub hq ht T.zap_b_bound

lemma continuousOn_theta_sub {q a : ℝ} (hq : 0 < q) (ha : 0 < a) :
    ContinuousOn (fun t => theta T.b q t - T.b 0) (Set.Ici a) := by
  refine (Aux.continuousOn_theta_Ici hq ha (Aux.bound_nonneg T.zap_b_bound)
    T.zap_b_bound).congr (fun t ht => ?_)
  exact T.theta_sub_eq hq (lt_of_lt_of_le ha ht)

lemma integrableOn_theta_sub {q : ℝ} (hq : 0 < q) (z : ℂ) :
    IntegrableOn (fun t : ℝ => (theta T.b q t - T.b 0) * (t : ℂ) ^ z) (Set.Ioi 1) := by
  refine (Aux.integrableOn_theta_cpow_Ioi hq z T.zap_b_bound).congr_fun (fun t ht => ?_)
    measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
  simp only [T.theta_sub_eq hq ht0]

/-- **Step 4:** for `0 < λ ≤ 1`, `∫_λ^∞ (θ_b − b₀) u^{w−1} du = Λ_b(w) − E_{1/λ}(w) − b₀λ^{w−1}/(w−1) + b₀λ^w/w`. -/
lemma integral_Ioi_eq {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∫ u in Set.Ioi l, (theta T.b T.Q u - T.b 0) * (u : ℂ) ^ (w - 1) =
      T.completed w - T.farTail (1 / l) w - T.b 0 * (l : ℂ) ^ (w - 1) / (w - 1) +
        T.b 0 * (l : ℂ) ^ w / w := by
  have hQ := T.Q_pos
  have hfe : ∀ u : ℝ, 0 < u →
      theta T.b T.Q u⁻¹ - T.b 0 = u * ((theta T.b T.Q u - T.b 0) + T.b 0) - T.b 0 := by
    intro u hu
    rw [← one_div, T.fe u hu]
    ring
  exact Aux.J_eq_gen (g := fun u => theta T.b T.Q u - T.b 0) hl0 hl1 hw0 hw1
    (T.continuousOn_theta_sub hQ hl0) (T.integrableOn_theta_sub hQ) hfe

end PhotonTarget

/-- **A photon level** over the target `T`. -/
structure PhotonLevel (T : PhotonTarget) where
  S : ℕ → ℂ
  q : ℝ
  q_pos : 0 < q
  Q_le : T.Q ≤ q
  N : ℕ
  N_pos : 0 < N
  window : ∀ n, n < N → S n = 6 * T.b n
  C : ℝ
  diff_bound : ∀ n, ‖S n - 6 * T.b n‖ ≤ C * (n : ℝ) ^ 2
  fricke : ∀ y : ℝ, 0 < y → theta S q (1 / y) = ((y : ℂ) ^ 2) * theta S q y

namespace PhotonLevel

variable {T : PhotonTarget} (P : PhotonLevel T)

/-- `λ = √(Q/q)`. -/
def lam : ℝ := Real.sqrt (T.Q / P.q)

/-- The level's completed function. -/
def M (s : ℂ) : ℂ :=
  (∫ t in Set.Ioi (1 : ℝ), (theta P.S P.q t - P.S 0) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))) +
    P.S 0 / (s - 2) - P.S 0 / s

/-- The level's L-function `F = M/(6 X^s Γ(s))`. -/
def F (s : ℂ) : ℂ := P.M s / (6 * (((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s))

/-- **The renormalized level:** the dual's main part removed, `R = F − λ^{s−2} Λ_b(2−s)/(X^s Γ(s))`. -/
def R (s : ℂ) : ℂ :=
  P.F s - ((P.lam : ℝ) : ℂ) ^ (s - 2) * T.completed (2 - s) / (((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s)

/-- The window tail `Δ(s) = ∫_1^∞ θ_{S−6b}(t)(t^{s−1} + t^{1−s}) dt`. -/
def Δ (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), theta (fun n => P.S n - 6 * T.b n) P.q t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))

lemma lam_pos : 0 < P.lam := Real.sqrt_pos.2 (div_pos T.Q_pos P.q_pos)

lemma lam_le_one : P.lam ≤ 1 := by
  unfold lam
  rw [Real.sqrt_le_one]
  exact (div_le_one P.q_pos).2 P.Q_le

lemma lam_mul_scale : P.lam * scale P.q = scale T.Q := by
  unfold lam scale
  rw [Real.sqrt_div T.Q_pos.le]
  have h2 : Real.sqrt P.q ≠ 0 := (Real.sqrt_pos.2 P.q_pos).ne'
  field_simp

/-- **Steps 1 and 3:** the level-scale Mellin piece, through the target. -/
lemma integral_level_eq {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ 1) :
    ∫ t in Set.Ioi (1 : ℝ), (theta T.b P.q t - T.b 0) * (t : ℂ) ^ (w - 1) =
      ((P.lam : ℝ) : ℂ) ^ (-w) * (T.completed w - T.farTail (1 / P.lam) w) -
        T.b 0 * ((P.lam : ℝ) : ℂ)⁻¹ / (w - 1) + T.b 0 / w := by
  have hrs : ∀ t, theta T.b P.q t = theta T.b T.Q (P.lam * t) :=
    Aux.rescale T.b T.Q_pos P.q_pos
  simp_rw [hrs]
  rw [Aux.subst_Ioi (fun u => theta T.b T.Q u - T.b 0) P.lam_pos w,
    T.integral_Ioi_eq P.lam_pos P.lam_le_one hw0 hw1]
  have hl' : ((P.lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr P.lam_pos.ne'
  have hz : ((P.lam : ℝ) : ℂ) ^ w ≠ 0 := fun h => hl' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
  rw [Complex.cpow_sub _ _ hl', Complex.cpow_one, Complex.cpow_neg]
  field_simp

/-- **Step 5:** every polar term cancels. -/
lemma M_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ 2) :
    P.M s = 6 * (((P.lam : ℝ) : ℂ) ^ (-s) * (T.completed s - T.farTail (1 / P.lam) s) +
      ((P.lam : ℝ) : ℂ) ^ (s - 2) * (T.completed (2 - s) - T.farTail (1 / P.lam) (2 - s))) +
        P.Δ s := by
  have hq := P.q_pos
  have hS0 : P.S 0 = 6 * T.b 0 := P.window 0 P.N_pos
  set D : ℕ → ℂ := fun n => P.S n - 6 * T.b n with hDdef
  have hD : ∀ n, ‖D n‖ ≤ max P.C 0 * (n : ℝ) ^ 2 := fun n =>
    (P.diff_bound n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hzS : ∀ n, Aux.zap P.S n = 6 * Aux.zap T.b n + D n := by
    intro n
    unfold Aux.zap
    split_ifs with h
    · subst h; simp [hDdef, hS0]
    · simp [hDdef]
  have hzSb : ∀ n, ‖Aux.zap P.S n‖ ≤ (6 * T.B' + max P.C 0) * (n : ℝ) ^ 2 := by
    intro n
    rw [hzS n]
    calc ‖6 * Aux.zap T.b n + D n‖ ≤ ‖6 * Aux.zap T.b n‖ + ‖D n‖ := norm_add_le _ _
      _ = 6 * ‖Aux.zap T.b n‖ + ‖D n‖ := by rw [norm_mul]; norm_num
      _ ≤ 6 * (T.B' * (n : ℝ) ^ 2) + max P.C 0 * (n : ℝ) ^ 2 := by
        gcongr
        · exact T.zap_b_bound n
        · exact hD n
      _ = _ := by ring
  have hpt : ∀ t : ℝ, 0 < t →
      theta P.S P.q t - P.S 0 = 6 * (theta T.b P.q t - T.b 0) + theta D P.q t := by
    intro t ht
    rw [Aux.theta_sub hq ht hzSb, T.theta_sub_eq hq ht,
      theta_decomp hq ht hzS T.zap_b_bound hD]
  have e : Set.EqOn (fun t : ℝ => (theta P.S P.q t - P.S 0) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)))
      (fun t : ℝ => (6 * ((theta T.b P.q t - T.b 0) * (t : ℂ) ^ (s - 1)) +
        6 * ((theta T.b P.q t - T.b 0) * (t : ℂ) ^ (2 - s - 1))) +
          theta D P.q t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))) (Set.Ioi 1) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans one_pos ht
    simp only
    rw [hpt t ht0, show (2 : ℂ) - s - 1 = 1 - s by ring]
    ring
  have hi1 := (T.integrableOn_theta_sub hq (s - 1)).const_mul 6
  have hi2 := (T.integrableOn_theta_sub hq (2 - s - 1)).const_mul 6
  have hi3 : IntegrableOn (fun t : ℝ => theta D P.q t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)))
      (Set.Ioi 1) := by
    refine ((Aux.integrableOn_theta_cpow_Ioi hq (s - 1) hD).add
      (Aux.integrableOn_theta_cpow_Ioi hq (1 - s) hD)).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]
    ring
  have hi12 : IntegrableOn (fun t : ℝ => 6 * ((theta T.b P.q t - T.b 0) * (t : ℂ) ^ (s - 1)) +
      6 * ((theta T.b P.q t - T.b 0) * (t : ℂ) ^ (2 - s - 1))) (Set.Ioi 1) := hi1.add hi2
  unfold M
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_add hi12 hi3,
    integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    P.integral_level_eq h0 h1,
    P.integral_level_eq (w := 2 - s) (fun h => h2 (by linear_combination -h))
      (fun h => h1 (by linear_combination -h))]
  have hΔ : P.Δ s = ∫ t in Set.Ioi (1 : ℝ),
      theta D P.q t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)) := rfl
  rw [← hΔ, hS0, show -(2 - s) = s - 2 by ring]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hs2 : s - 2 ≠ 0 := sub_ne_zero.mpr h2
  have hs1' : 2 - s - 1 ≠ 0 := fun h => h1 (by linear_combination -h)
  have hs2' : 2 - s ≠ 0 := fun h => h2 (by linear_combination -h)
  have hpolar : -(6 * (T.b 0 * ((P.lam : ℝ) : ℂ)⁻¹ / (s - 1))) -
      6 * (T.b 0 * ((P.lam : ℝ) : ℂ)⁻¹ / (2 - s - 1)) + 6 * (T.b 0 / (2 - s)) +
        6 * T.b 0 / (s - 2) = 0 := by
    field_simp
    ring
  linear_combination hpolar

/-- **The exact identity.** Every polar term cancels; what is left is the window tail and the far tails. -/
theorem R_sub_L_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) (h2 : s ≠ 2) (hΓ : Complex.Gamma s ≠ 0) :
    P.R s - T.L s =
      (P.Δ s / 6 - ((P.lam : ℝ) : ℂ) ^ (-s) * T.farTail (1 / P.lam) s -
          ((P.lam : ℝ) : ℂ) ^ (s - 2) * T.farTail (1 / P.lam) (2 - s)) /
        (((scale P.q : ℝ) : ℂ) ^ s * Complex.Gamma s) := by
  have hl0 := P.lam_pos
  have hl' : ((P.lam : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl0.ne'
  have hX0 := scale_pos P.q_pos
  have hX' : ((scale P.q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX0.ne'
  have hz : ((P.lam : ℝ) : ℂ) ^ s ≠ 0 := fun h => hl' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hY : ((scale P.q : ℝ) : ℂ) ^ s ≠ 0 := fun h => hX' ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have hXQ : ((scale T.Q : ℝ) : ℂ) ^ s = ((P.lam : ℝ) : ℂ) ^ s * ((scale P.q : ℝ) : ℂ) ^ s := by
    rw [← P.lam_mul_scale, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hl0.le hX0.le]
  unfold R F PhotonTarget.L
  rw [P.M_eq h0 h1 h2, hXQ, Complex.cpow_neg]
  field_simp
  ring

end PhotonLevel

end Bridge.PhotonLevels

end

end OAI

#print axioms OAI.Bridge.PhotonLevels.PhotonLevel.R_sub_L_eq
