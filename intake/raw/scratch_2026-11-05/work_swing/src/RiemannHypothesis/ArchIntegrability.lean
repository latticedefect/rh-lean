import RiemannHypothesis.Payment
import RiemannHypothesis.ArchKernel

/-!
# τ₀ and the integrability of ĝ(τ)²·k(τ) on (0,∞)

Extracted verbatim from `Close.lean` (2026-07-04). Contents: `τ₀` — the
unique root of Re ψ(¼ + iτ/2) = ln π on (0,∞); continuity of
ĝ(τ) = ∫g(w)cos(τw)dw; the bound |ĝ(τ)| ≤ ‖g″‖₁/τ² (two integrations by
parts); |k(τ)| ≤ C₀ + C₁τ² from |k′| ≤ ½Σ16/(n+1)²; and integrability of
ĝ(τ)²·k(τ) on (0,∞). All proved. Statements byte-identical to their
`Close.lean` originals; the `TheProof` namespace is preserved so every
downstream reference stands unchanged.
-/

namespace RiemannHypothesis
namespace TheProof

/-- **τ₀** — the arch kernel's single crossing (the seam of the near/far
split; `6.2898…`, asymptotically `2π`). Defined from `ArchKernel`'s
existence-and-uniqueness (in the fill queue behind the digamma series). -/
noncomputable def τ₀ : ℝ :=
  (ArchKernel.existsUnique_archKernel_root).exists.choose

lemma τ₀_pos : 0 < τ₀ :=
  (ArchKernel.existsUnique_archKernel_root).exists.choose_spec.1

lemma τ₀_root : archKernel τ₀ = 0 :=
  (ArchKernel.existsUnique_archKernel_root).exists.choose_spec.2

/-! ### Socket 1, worked backwards (2026-07-04): three sub-sockets, assembly
PROVED. Sketch rows: `KernelTools` + `IntegrablePowMulExp` ("use THIS, not
hand-rolled") for the comparison shape; the growth bound from ArchKernel's
own series pieces (inherits the keystone through the series identity —
acceptable, one queue). -/

/-- **Socket 1a.** The cosine transform of a window is continuous
(dominated convergence against the integrable envelope `|g|`;
`g` is continuous with compact support from `IsWindow`). -/
lemma cosTransform_continuous (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) : Continuous (cosTransform g) := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hgc : Continuous g := hg.smooth.continuous
  have hsupp : HasCompactSupport g := by
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
      fun w hw => hg.support w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · have hw0 : w < 0 := by linarith
      rw [abs_of_neg hw0]; linarith
    · have hw0 : 0 < w := by linarith
      rw [abs_of_pos hw0]; exact h
  have hgint : MeasureTheory.Integrable (fun w => |g w|) :=
    (hgc.integrable_of_hasCompactSupport hsupp).abs
  refine MeasureTheory.continuous_of_dominated
    (bound := fun w => |g w|) ?_ ?_ hgint ?_
  · exact fun τ =>
      (hgc.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
  · refine fun τ => Filter.Eventually.of_forall fun w => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  · exact Filter.Eventually.of_forall fun w =>
      continuous_const.mul (Real.continuous_cos.comp
        (continuous_id.mul continuous_const))

/-- **Socket 1b.** Quadratic decay of the transform — two integrations by
parts, boundary terms dying on the compact support: `|ĝ(τ)| ≤ C/τ²` on
`τ ≥ 1`. -/
lemma cosTransform_sq_decay (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) :
    ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ τ → |cosTransform g τ| ≤ C / τ ^ 2 := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hgc : Continuous g := hg.smooth.continuous
  -- the derivative ladder: smoothness and vanishing descend together
  have hzero : ∀ w, Real.log x / 2 < |w| → g w = 0 := hg.support
  have hopen : IsOpen {w : ℝ | Real.log x / 2 < |w|} :=
    isOpen_lt continuous_const continuous_abs
  have hzero' : ∀ w, Real.log x / 2 < |w| → deriv g w = 0 := by
    intro w hw
    have hev : g =ᶠ[nhds w] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv => hzero v hv
    rw [hev.deriv_eq, deriv_const]
  have hzero'' : ∀ w, Real.log x / 2 < |w| → deriv (deriv g) w = 0 := by
    intro w hw
    have hev : deriv g =ᶠ[nhds w] (fun _ => (0 : ℝ)) :=
      Filter.eventually_of_mem (hopen.mem_nhds hw) fun v hv => hzero' v hv
    rw [hev.deriv_eq, deriv_const]
  have hcs : ∀ f : ℝ → ℝ, (∀ w, Real.log x / 2 < |w| → f w = 0) →
      HasCompactSupport f := by
    intro f hf
    refine HasCompactSupport.intro
      (isCompact_Icc (a := -(Real.log x / 2)) (b := Real.log x / 2))
      fun w hw => hf w ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hw
    rcases hw with h | h
    · have hw0 : w < 0 := by linarith
      rw [abs_of_neg hw0]; linarith
    · have hw0 : 0 < w := by linarith
      rw [abs_of_pos hw0]; exact h
  have hpair := contDiff_infty_iff_deriv.mp hg.smooth
  have hdiff : Differentiable ℝ g := hpair.1
  have hsmooth' := hpair.2
  have hpair' := contDiff_infty_iff_deriv.mp hsmooth'
  have hdiff' : Differentiable ℝ (deriv g) := hpair'.1
  have hsmooth'' := hpair'.2
  have hCint : MeasureTheory.Integrable (fun w => |deriv (deriv g) w|) :=
    (hsmooth''.continuous.integrable_of_hasCompactSupport
      (hcs _ hzero'')).abs
  -- boundary limits: a vanishing-tail factor kills any product
  have htend : ∀ f v : ℝ → ℝ, (∀ w, Real.log x / 2 < |w| → f w = 0) →
      Filter.Tendsto (f * v) Filter.atBot (nhds 0) ∧
      Filter.Tendsto (f * v) Filter.atTop (nhds 0) := by
    intro f v hf
    constructor
    · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_le_atBot (-(Real.log x / 2 + 1))] with w hw
      have h0 : f w = 0 := hf w (by rw [abs_of_neg (by linarith)]; linarith)
      simp [h0]
    · refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      filter_upwards [Filter.eventually_ge_atTop (Real.log x / 2 + 1)] with w hw
      have h0 : f w = 0 := hf w (by rw [abs_of_pos (by linarith)]; linarith)
      simp [h0]
  refine ⟨∫ w, |deriv (deriv g) w|, fun τ hτ => ?_⟩
  have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le one_pos hτ
  have hτne : τ ≠ 0 := ne_of_gt hτ0
  have hccos : Continuous fun w : ℝ => Real.cos (τ * w) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hcsin : Continuous fun w : ℝ => Real.sin (τ * w) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hinner : ∀ w : ℝ, HasDerivAt (fun w : ℝ => τ * w) τ w := by
    intro w; simpa using (hasDerivAt_id w).const_mul τ
  -- FIRST integration by parts: u = g, v = sin(τw)/τ, v′ = cos(τw)
  have hv1 : ∀ w : ℝ, HasDerivAt (fun w => Real.sin (τ * w) / τ)
      (Real.cos (τ * w)) w := by
    intro w
    have hsin : HasDerivAt (fun w : ℝ => Real.sin (τ * w))
        (Real.cos (τ * w) * τ) w := (Real.hasDerivAt_sin (τ * w)).comp w (hinner w)
    have h := hsin.div_const τ
    refine h.congr_deriv ?_
    field_simp
  have hint1 : MeasureTheory.Integrable
      (g * fun w => Real.cos (τ * w)) :=
    (hgc.mul hccos).integrable_of_hasCompactSupport ((hcs g hzero).mul_right)
  have hint1' : MeasureTheory.Integrable
      (deriv g * fun w => Real.sin (τ * w) / τ) :=
    ((hsmooth'.continuous).mul (hcsin.div_const τ)).integrable_of_hasCompactSupport
      ((hcs _ hzero').mul_right)
  have hIBP1 := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := g) (v := fun w => Real.sin (τ * w) / τ)
    (u' := deriv g) (v' := fun w => Real.cos (τ * w))
    (fun w _ => (hdiff w).hasDerivAt) (fun w _ => hv1 w) hint1 hint1'
    (htend g _ hzero).1 (htend g _ hzero).2
  -- SECOND integration by parts: u = g′, v = −cos(τw)/τ, v′ = sin(τw)
  have hv2 : ∀ w : ℝ, HasDerivAt (fun w => -Real.cos (τ * w) / τ)
      (Real.sin (τ * w)) w := by
    intro w
    have hcos : HasDerivAt (fun w : ℝ => Real.cos (τ * w))
        (-Real.sin (τ * w) * τ) w := (Real.hasDerivAt_cos (τ * w)).comp w (hinner w)
    have h := hcos.neg.div_const τ
    refine h.congr_deriv ?_
    field_simp
  have hint2 : MeasureTheory.Integrable
      (deriv g * fun w => Real.sin (τ * w)) :=
    ((hsmooth'.continuous).mul hcsin).integrable_of_hasCompactSupport
      ((hcs _ hzero').mul_right)
  have hint2' : MeasureTheory.Integrable
      (deriv (deriv g) * fun w => -Real.cos (τ * w) / τ) :=
    ((hsmooth''.continuous).mul ((hccos.neg).div_const τ)).integrable_of_hasCompactSupport
      ((hcs _ hzero'').mul_right)
  have hIBP2 := MeasureTheory.integral_mul_deriv_eq_deriv_mul
    (u := deriv g) (v := fun w => -Real.cos (τ * w) / τ)
    (u' := deriv (deriv g)) (v' := fun w => Real.sin (τ * w))
    (fun w _ => (hdiff' w).hasDerivAt) (fun w _ => hv2 w) hint2 hint2'
    (htend (deriv g) _ hzero').1 (htend (deriv g) _ hzero').2
  -- assemble: ĝ(τ) = −(1/τ²)·∫ g″(w)·cos(τw)
  have h1 : (∫ w, g w * Real.cos (τ * w))
      = -∫ w, deriv g w * (Real.sin (τ * w) / τ) := by
    simpa only [sub_self, zero_sub] using hIBP1
  have h2 : (∫ w, deriv g w * Real.sin (τ * w))
      = -∫ w, deriv (deriv g) w * (-Real.cos (τ * w) / τ) := by
    simpa only [sub_self, zero_sub] using hIBP2
  have hkey : cosTransform g τ =
      -(1 / τ ^ 2) * ∫ w, deriv (deriv g) w * Real.cos (τ * w) := by
    have e2 : (∫ w, deriv g w * (Real.sin (τ * w) / τ))
        = (∫ w, deriv g w * Real.sin (τ * w)) / τ := by
      rw [← MeasureTheory.integral_div]
      congr 1; funext w; ring
    have e3 : (∫ w, deriv (deriv g) w * (-Real.cos (τ * w) / τ))
        = -((∫ w, deriv (deriv g) w * Real.cos (τ * w)) / τ) := by
      rw [← MeasureTheory.integral_div, ← MeasureTheory.integral_neg]
      congr 1; funext w; ring
    show (∫ w, g w * Real.cos (τ * w)) = _
    rw [h1, e2, h2, e3]
    field_simp
  -- the bound: |∫ g″·cos| ≤ ∫ |g″|
  have hbnd : |∫ w, deriv (deriv g) w * Real.cos (τ * w)|
      ≤ ∫ w, |deriv (deriv g) w| := by
    calc |∫ w, deriv (deriv g) w * Real.cos (τ * w)|
        ≤ ∫ w, |deriv (deriv g) w * Real.cos (τ * w)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ w, |deriv (deriv g) w| := by
          refine MeasureTheory.integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun w => abs_nonneg _) hCint
            (Filter.Eventually.of_forall fun w => ?_)
          show |deriv (deriv g) w * Real.cos (τ * w)| ≤ |deriv (deriv g) w|
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  rw [hkey, abs_mul, abs_neg, abs_div, abs_one, abs_pow, abs_of_pos hτ0]
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff_of_pos_right (by positivity)]
  exact hbnd

/-- **Socket 1c.** Quadratic growth of the arch kernel — proved by a route
STRONGER than registered: `|k′| ≤ B/2` uniformly (the trigamma sum against
the ¼-shifts, the strictMono proof's own chain made quantitative), so growth
is linear by the mean-value inequality, absorbed into `τ²`. Inherits the
keystone through `hasDerivAt_digamma`. -/
lemma archKernel_growth :
    ∃ C₀ C₁ : ℝ, ∀ τ : ℝ, 1 ≤ τ → |archKernel τ| ≤ C₀ + C₁ * τ ^ 2 := by
  classical
  -- the uniform envelope: B = Σ' 16/(n+1)² dominates ‖ψ′‖ on the ¼-line
  set B : ℝ := ∑' n : ℕ, (16 : ℝ) / ((n : ℝ) + 1) ^ 2 with hBdef
  have hbase : Summable (fun n : ℕ => (16 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
      (Real.summable_one_div_nat_pow (p := 2)).mpr (by norm_num)
    have h2 := (summable_nat_add_iff 1).mpr h
    push_cast at h2
    simpa [div_eq_mul_inv] using h2.mul_left (16 : ℝ)
  have hB0 : 0 ≤ B := tsum_nonneg fun n => by positivity
  -- the termwise norm bound, once, for every z on the ¼-line
  have hterm : ∀ (z : ℂ), z.re = 1 / 4 → ∀ n : ℕ,
      ‖((z + (n : ℂ)) ^ 2)⁻¹‖ ≤ 16 / ((n : ℝ) + 1) ^ 2 := by
    intro z hzre4 n
    have hznn : z.re + (n : ℝ) ≤ ‖z + (n : ℂ)‖ := by
      have := Complex.re_le_norm (z + (n : ℂ))
      simp only [Complex.add_re, Complex.natCast_re] at this; linarith
    rw [hzre4] at hznn
    have h1 : ((n : ℝ) + 1) / 4 ≤ ‖z + (n : ℂ)‖ := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith
    have h2 : (((n : ℝ) + 1) / 4) ^ 2 ≤ ‖z + (n : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [norm_inv, norm_pow]
    calc (‖z + (n : ℂ)‖ ^ 2)⁻¹ ≤ ((((n : ℝ) + 1) / 4) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) h2
      _ = 16 / ((n : ℝ) + 1) ^ 2 := by rw [div_pow, inv_div]; norm_num
  -- the derivative function D t = −Im(ψ′(¼+it/2))/2 and its two facts
  set D : ℝ → ℝ := fun t =>
    -((∑' n : ℕ, (((1 / 4 + (t : ℂ) / 2 * Complex.I) + (n : ℂ)) ^ 2)⁻¹).im) / 2
    with hDdef
  have hkey : ∀ t : ℝ, HasDerivAt archKernel (D t) t ∧ |D t| ≤ B / 2 := by
    intro t
    set z : ℂ := 1 / 4 + (t : ℂ) / 2 * Complex.I with hz
    have hzre : (0 : ℝ) < z.re := by rw [hz]; simp
    have hzre4 : z.re = 1 / 4 := by rw [hz]; simp
    set S : ℂ := ∑' n : ℕ, ((z + (n : ℂ)) ^ 2)⁻¹ with hS
    have hnormsum : Summable (fun n : ℕ => ‖((z + (n : ℂ)) ^ 2)⁻¹‖) :=
      Summable.of_nonneg_of_le (fun n => norm_nonneg _) (hterm z hzre4) hbase
    have hSsum : Summable (fun n : ℕ => ((z + (n : ℂ)) ^ 2)⁻¹) :=
      Summable.of_norm hnormsum
    -- the composed derivative (the strictMono proof's chain, verbatim)
    have hofReal : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hg : HasDerivAt (fun s : ℝ => 1 / 4 + (s : ℂ) / 2 * Complex.I)
        (Complex.I / 2) t := by
      have := ((hofReal.div_const 2).mul_const Complex.I).const_add (1 / 4 : ℂ)
      refine this.congr_deriv ?_; ring
    have hd : HasDerivAt Complex.digamma S z := ArchKernel.hasDerivAt_digamma hzre
    have hcomp : HasDerivAt
        (fun s : ℝ => Complex.digamma (1 / 4 + (s : ℂ) / 2 * Complex.I))
        ((Complex.I / 2) • S) t := hd.scomp t hg
    have hre : HasDerivAt
        (fun s : ℝ => (Complex.digamma (1 / 4 + (s : ℂ) / 2 * Complex.I)).re)
        (Complex.reCLM ((Complex.I / 2) • S)) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp
    have hk : HasDerivAt archKernel (-(S.im) / 2) t := by
      have h := hre.sub_const (Real.log Real.pi)
      refine h.congr_deriv ?_
      rw [Complex.reCLM_apply, smul_eq_mul,
        show (Complex.I / 2 * S) = (S * Complex.I) / 2 by ring,
        Complex.div_ofNat_re, Complex.mul_I_re]
    have hDt : D t = -(S.im) / 2 := by rw [hDdef]
    constructor
    · rw [hDt]; exact hk
    · rw [hDt]
      have him : |S.im| ≤ ‖S‖ := Complex.abs_im_le_norm S
      have hnorm : ‖S‖ ≤ B := by
        calc ‖S‖ ≤ ∑' n : ℕ, ‖((z + (n : ℂ)) ^ 2)⁻¹‖ :=
              norm_tsum_le_tsum_norm hnormsum
          _ ≤ B := Summable.tsum_le_tsum (hterm z hzre4) hnormsum hbase
      rw [abs_div, abs_neg]
      have h2 : |(2 : ℝ)| = 2 := by norm_num
      rw [h2]
      linarith [le_trans him hnorm]
  -- mean value on [1, τ]: linear growth, absorbed into τ²
  refine ⟨|archKernel 1|, B / 2, fun τ hτ => ?_⟩
  have hmvt : ‖archKernel τ - archKernel 1‖ ≤ B / 2 * ‖τ - 1‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hkey t).1.hasDerivWithinAt)
      (fun t _ => by simpa [Real.norm_eq_abs] using (hkey t).2)
      (convex_Icc (1 : ℝ) τ)
      (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ τ - 1)] at hmvt
  have htri : |archKernel τ| ≤ |archKernel 1| + |archKernel τ - archKernel 1| := by
    have h := abs_sub_abs_le_abs_sub (archKernel τ) (archKernel 1)
    linarith
  have hgrow : B / 2 * (τ - 1) ≤ B / 2 * τ ^ 2 := by
    have h1 : τ - 1 ≤ τ ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ τ)
        (by linarith : (0 : ℝ) ≤ τ - 1)]
    exact mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- **Socket 1 (technical).** The archimedean integrand is integrable on
every window: `ĝ` decays like a Schwartz function for smooth compactly
supported `g`, and `k(τ)` grows only logarithmically. -/
lemma arch_integrable (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi 0) := by
  obtain ⟨C, hC⟩ := cosTransform_sq_decay x hx g hg
  obtain ⟨C₀, C₁, hK⟩ := archKernel_growth
  have hC0 : (0 : ℝ) ≤ C := by
    have h1 := hC 1 le_rfl
    have := le_trans (abs_nonneg _) h1
    simpa using this
  have hcont : Continuous fun τ => cosTransform g τ ^ 2 * archKernel τ :=
    ((cosTransform_continuous x hx g hg).pow 2).mul ArchKernel.archKernel_continuous
  -- the bounded band: continuity on the compact closure
  have h01 : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioc (0 : ℝ) 1) :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  -- the tail: comparison against C²C₀·τ⁻⁴ + C²C₁·τ⁻²
  have h1i : MeasureTheory.IntegrableOn
      (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Set.Ioi (1 : ℝ)) := by
    have h4 : MeasureTheory.IntegrableOn (fun τ : ℝ => τ ^ (-4 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    have h2 : MeasureTheory.IntegrableOn (fun τ : ℝ => τ ^ (-2 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
    have hmaj : MeasureTheory.IntegrableOn
        (fun τ : ℝ => C ^ 2 * C₀ * τ ^ (-4 : ℝ) + C ^ 2 * C₁ * τ ^ (-2 : ℝ))
        (Set.Ioi (1 : ℝ)) :=
      ((h4.const_mul (C ^ 2 * C₀)).add (h2.const_mul (C ^ 2 * C₁)))
    refine MeasureTheory.Integrable.mono' hmaj
      (hcont.aestronglyMeasurable.restrict) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with τ hτ
    have hτ1 : (1 : ℝ) ≤ τ := le_of_lt hτ
    have hτ0 : (0 : ℝ) < τ := lt_of_lt_of_le one_pos hτ1
    have hg1 : |cosTransform g τ| ≤ C / τ ^ 2 := hC τ hτ1
    have hk1 : |archKernel τ| ≤ C₀ + C₁ * τ ^ 2 := hK τ hτ1
    have hk0 : (0 : ℝ) ≤ C₀ + C₁ * τ ^ 2 := le_trans (abs_nonneg _) hk1
    have hsq : cosTransform g τ ^ 2 ≤ (C / τ ^ 2) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hg1 2
      simpa [sq_abs] using this
    have hbound : cosTransform g τ ^ 2 * |archKernel τ|
        ≤ (C / τ ^ 2) ^ 2 * (C₀ + C₁ * τ ^ 2) :=
      mul_le_mul hsq hk1 (abs_nonneg _) (by positivity)
    have hrw4 : τ ^ (-4 : ℝ) = 1 / τ ^ (4 : ℕ) := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hτ0.le, Real.rpow_natCast]
      simp [one_div]
    have hrw2 : τ ^ (-2 : ℝ) = 1 / τ ^ (2 : ℕ) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg hτ0.le, Real.rpow_natCast]
      simp [one_div]
    calc ‖cosTransform g τ ^ 2 * archKernel τ‖
        = cosTransform g τ ^ 2 * |archKernel τ| := by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg _)]
      _ ≤ (C / τ ^ 2) ^ 2 * (C₀ + C₁ * τ ^ 2) := hbound
      _ = C ^ 2 * C₀ * (1 / τ ^ (4 : ℕ)) + C ^ 2 * C₁ * (1 / τ ^ (2 : ℕ)) := by
          have hτ2 : (τ : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp
      _ = C ^ 2 * C₀ * τ ^ (-4 : ℝ) + C ^ 2 * C₁ * τ ^ (-2 : ℝ) := by
          rw [hrw4, hrw2]
  have hunion : Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.Ioc_union_Ioi_eq_Ioi zero_le_one
  rw [← hunion]
  exact h01.union h1i

end TheProof
end RiemannHypothesis


/-! ## The near band's crude floor (C4, landed 2026-07-05) -/
namespace RiemannHypothesis.Payment

open RiemannHypothesis MeasureTheory


theorem nearBand_mirror_bound (x : ℝ) (hx : 1 < x) :
    ∃ K : ℝ, 0 ≤ K ∧
      |(1 / Real.pi) * ∫ τ in Set.Ioc 0 RiemannHypothesis.TheProof.τ₀,
          cosTransform (Payment.mirrorMode x hx) τ ^ 2 * archKernel τ|
        ≤ (16 / Real.pi) * K * RiemannHypothesis.TheProof.τ₀
            * Real.sinh (Real.log x / 4) ^ 2 := by
  have hLpos : 0 < Real.log x := Real.log_pos hx
  -- the carrier: continuity, compact support, integrability, nonnegativity
  have hg_cont : Continuous (mirrorMode x hx) := by
    have : Continuous (fun w => Real.cosh (w / 2) * mirrorBump x hx w) :=
      (Real.continuous_cosh.comp (continuous_id.div_const 2)).mul (mirrorBump x hx).continuous
    exact this
  have hg_supp : HasCompactSupport (mirrorMode x hx) := by
    have : HasCompactSupport (fun w => Real.cosh (w / 2) * mirrorBump x hx w) :=
      (mirrorBump x hx).hasCompactSupport.mul_left
    exact this
  have hg_int : MeasureTheory.Integrable (mirrorMode x hx) :=
    hg_cont.integrable_of_hasCompactSupport hg_supp
  have hg_nonneg : ∀ w, 0 ≤ mirrorMode x hx w := fun w =>
    mul_nonneg (Real.cosh_pos _).le (mirrorBump x hx).nonneg
  -- ∫|g| = ∫ g  (g ≥ 0)
  have hIabs : (∫ w, |mirrorMode x hx w|) = ∫ w, mirrorMode x hx w := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with w
    exact abs_of_nonneg (hg_nonneg w)
  -- pointwise: g(w) ≤ indicator_{Ioc(-L/2,L/2)}(cosh(w/2))(w)
  have hpt : ∀ w, mirrorMode x hx w
      ≤ (Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)).indicator
          (fun w => Real.cosh (w / 2)) w := by
    intro w
    by_cases hw : w ∈ Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)
    · rw [Set.indicator_of_mem hw]
      show Real.cosh (w / 2) * mirrorBump x hx w ≤ Real.cosh (w / 2)
      calc Real.cosh (w / 2) * mirrorBump x hx w
          ≤ Real.cosh (w / 2) * 1 :=
            mul_le_mul_of_nonneg_left (mirrorBump x hx).le_one (Real.cosh_pos _).le
        _ = Real.cosh (w / 2) := mul_one _
    · rw [Set.indicator_of_notMem hw]
      show Real.cosh (w / 2) * mirrorBump x hx w ≤ 0
      have hbz : mirrorBump x hx w = 0 := by
        refine (mirrorBump x hx).zero_of_le_dist ?_
        show Real.log x / 2 ≤ dist w 0
        rw [Real.dist_eq, sub_zero]
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hw
        rcases hw with h | h
        · rw [abs_of_nonpos (by linarith : w ≤ 0)]; linarith
        · rw [abs_of_pos (by linarith : 0 < w)]; linarith
      rw [hbz, mul_zero]
  -- integrability of the indicator (continuous on the compact Icc, restrict to Ioc)
  have hcosh_cont : Continuous (fun w : ℝ => Real.cosh (w / 2)) :=
    Real.continuous_cosh.comp (continuous_id.div_const 2)
  have hind_int : MeasureTheory.Integrable
      ((Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)).indicator
        (fun w => Real.cosh (w / 2))) := by
    rw [MeasureTheory.integrable_indicator_iff measurableSet_Ioc]
    exact (hcosh_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  -- the antiderivative and the FTC value
  have hle : -(Real.log x / 2) ≤ Real.log x / 2 := by linarith
  have hderiv : ∀ w : ℝ, HasDerivAt (fun w => 2 * Real.sinh (w / 2))
      (Real.cosh (w / 2)) w := by
    intro w
    have h1 : HasDerivAt (fun w : ℝ => w / 2) (1 / 2 : ℝ) w := (hasDerivAt_id w).div_const 2
    have h4 := ((Real.hasDerivAt_sinh (w / 2)).comp w h1).const_mul (2 : ℝ)
    have heq : (2 : ℝ) * (Real.cosh (w / 2) * (1 / 2)) = Real.cosh (w / 2) := by ring
    rw [heq] at h4
    exact h4
  have hint_ii : IntervalIntegrable (fun w => Real.cosh (w / 2))
      MeasureTheory.volume (-(Real.log x / 2)) (Real.log x / 2) :=
    hcosh_cont.intervalIntegrable _ _
  have hIntCompute : (∫ w in Set.Ioc (-(Real.log x / 2)) (Real.log x / 2),
      Real.cosh (w / 2)) = 4 * Real.sinh (Real.log x / 4) := by
    rw [← intervalIntegral.integral_of_le hle,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hderiv w) hint_ii]
    show 2 * Real.sinh (Real.log x / 2 / 2) - 2 * Real.sinh (-(Real.log x / 2) / 2)
      = 4 * Real.sinh (Real.log x / 4)
    rw [show Real.log x / 2 / 2 = Real.log x / 4 by ring,
        show -(Real.log x / 2) / 2 = -(Real.log x / 4) by ring, Real.sinh_neg]
    ring
  -- (ii) ∫ g ≤ 4 sinh(log x / 4)
  have hIgb : (∫ w, mirrorMode x hx w) ≤ 4 * Real.sinh (Real.log x / 4) := by
    calc (∫ w, mirrorMode x hx w)
        ≤ ∫ w, (Set.Ioc (-(Real.log x / 2)) (Real.log x / 2)).indicator
            (fun w => Real.cosh (w / 2)) w :=
          MeasureTheory.integral_mono hg_int hind_int hpt
      _ = ∫ w in Set.Ioc (-(Real.log x / 2)) (Real.log x / 2), Real.cosh (w / 2) :=
          MeasureTheory.integral_indicator measurableSet_Ioc
      _ = 4 * Real.sinh (Real.log x / 4) := hIntCompute
  -- (i) |cosTransform g τ| ≤ ∫|g|
  have hCT : ∀ τ : ℝ, |cosTransform (mirrorMode x hx) τ| ≤ ∫ w, |mirrorMode x hx w| := by
    intro τ
    have hcos : Continuous (fun w => Real.cos (τ * w)) :=
      Real.continuous_cos.comp (continuous_const.mul continuous_id)
    have hint1 : MeasureTheory.Integrable (fun w => mirrorMode x hx w * Real.cos (τ * w)) :=
      (hg_cont.mul hcos).integrable_of_hasCompactSupport hg_supp.mul_right
    have hexpand : cosTransform (mirrorMode x hx) τ
        = ∫ w, mirrorMode x hx w * Real.cos (τ * w) := rfl
    rw [hexpand]
    calc |∫ w, mirrorMode x hx w * Real.cos (τ * w)|
        ≤ ∫ w, |mirrorMode x hx w * Real.cos (τ * w)| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ w, |mirrorMode x hx w| :=
          MeasureTheory.integral_mono hint1.abs hg_int.abs (fun w => by
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  -- combine (i)+(ii): |cosTransform g τ| ≤ 4 sinh(log x / 4)
  have hCTbound : ∀ τ : ℝ, |cosTransform (mirrorMode x hx) τ|
      ≤ 4 * Real.sinh (Real.log x / 4) := by
    intro τ
    calc |cosTransform (mirrorMode x hx) τ| ≤ ∫ w, |mirrorMode x hx w| := hCT τ
      _ = ∫ w, mirrorMode x hx w := hIabs
      _ ≤ 4 * Real.sinh (Real.log x / 4) := hIgb
  -- (iii) |archKernel| ≤ K on the compact [0, τ₀]  (continuity ⇒ attains a max)
  have habs_cont : Continuous (fun τ => |archKernel τ|) := ArchKernel.archKernel_continuous.abs
  obtain ⟨c, -, hc_max⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) TheProof.τ₀)).exists_isMaxOn
      ⟨0, le_refl 0, TheProof.τ₀_pos.le⟩ habs_cont.continuousOn
  set K : ℝ := |archKernel c| with hKdef
  have hK : ∀ τ ∈ Set.Icc (0 : ℝ) TheProof.τ₀, |archKernel τ| ≤ K :=
    fun τ hτ => isMaxOn_iff.mp hc_max τ hτ
  have hK0 : 0 ≤ K := abs_nonneg _
  -- the uniform pointwise bound of the integrand on (0, τ₀]
  have hbound : ∀ τ ∈ Set.Ioc (0 : ℝ) TheProof.τ₀,
      ‖cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ‖
        ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 * K := by
    intro τ hτ
    have hτIcc : τ ∈ Set.Icc (0 : ℝ) TheProof.τ₀ := ⟨le_of_lt hτ.1, hτ.2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hk : |archKernel τ| ≤ K := hK τ hτIcc
    have hct2 : cosTransform (mirrorMode x hx) τ ^ 2
        ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 := by
      rw [(sq_abs (cosTransform (mirrorMode x hx) τ)).symm]
      calc |cosTransform (mirrorMode x hx) τ| ^ 2
          ≤ (4 * Real.sinh (Real.log x / 4)) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hCTbound τ) 2
        _ = 16 * Real.sinh (Real.log x / 4) ^ 2 := by ring
    calc cosTransform (mirrorMode x hx) τ ^ 2 * |archKernel τ|
        ≤ (16 * Real.sinh (Real.log x / 4) ^ 2) * K :=
          mul_le_mul hct2 hk (abs_nonneg _) (by positivity)
      _ = 16 * Real.sinh (Real.log x / 4) ^ 2 * K := by ring
  -- (iv) finite measure of the band and its real value
  have hfin : MeasureTheory.volume (Set.Ioc (0 : ℝ) TheProof.τ₀) < ⊤ := by
    rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hmeas : MeasureTheory.volume.real (Set.Ioc (0 : ℝ) TheProof.τ₀) = TheProof.τ₀ := by
    rw [MeasureTheory.measureReal_def, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal TheProof.τ₀_pos.le]
  -- the set-integral norm bound
  have hint_abs : |∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
        cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
      ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 * K * TheProof.τ₀ := by
    rw [← Real.norm_eq_abs]
    calc ‖∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
          cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ‖
        ≤ 16 * Real.sinh (Real.log x / 4) ^ 2 * K
            * MeasureTheory.volume.real (Set.Ioc (0 : ℝ) TheProof.τ₀) :=
          MeasureTheory.norm_setIntegral_le_of_norm_le_const hfin hbound
      _ = 16 * Real.sinh (Real.log x / 4) ^ 2 * K * TheProof.τ₀ := by rw [hmeas]
  -- assemble
  refine ⟨K, hK0, ?_⟩
  have hπ : (0 : ℝ) < 1 / Real.pi := by positivity
  rw [abs_mul, abs_of_pos hπ]
  calc (1 / Real.pi) * |∫ τ in Set.Ioc (0 : ℝ) TheProof.τ₀,
        cosTransform (mirrorMode x hx) τ ^ 2 * archKernel τ|
      ≤ (1 / Real.pi) * (16 * Real.sinh (Real.log x / 4) ^ 2 * K * TheProof.τ₀) :=
        mul_le_mul_of_nonneg_left hint_abs hπ.le
    _ = (16 / Real.pi) * K * TheProof.τ₀ * Real.sinh (Real.log x / 4) ^ 2 := by ring

end RiemannHypothesis.Payment
