import OAI.Bridge.FrontStrip

/-!
# The strong front (2026-10-20)

`CMStrip.norm_F_sub_L_le` bounds a strip level's distance from `L(η, s)` by the small-`t` Mellin piece `R_r` of the
target theta plus the window tail. Its only weak term is `‖R_r‖ ≤ C·(2/√q)/6`. That comes from the linear bound
`‖f(x)‖ ≤ C·x` on OpenAI's lattice theta at 0 (`lattice_theta_small`, `hf_zero 1`).

* `norm_F_sub_L_le_of` (**proved**): the same bound with any `‖R_r‖ ≤ E₀` in place of the weak term.
* `lattice_theta_small_pow` (**proved**): `‖f(x)‖ ≤ C_r·x^r` near 0 for every `r` (`hf_zero r`).
* `norm_integral_Ioc_theta_a_le_pow` (**proved**): `‖R_r‖ ≤ C_r·(2/√q)^r/6` for every `r ≥ 1`.
* `strip_zero_pinned_pow` (**proved**): a level zero has `‖L(η, ρ)‖ ≤ G·(C_r (2/√q)^r/6 + window tail)`. The error
  is super-polynomial in `q`, so the front outgrows every multiple of `log q`.
* `lattice_theta_exp_small` (**proved**): `‖f(x)‖ ≤ C·e^{−c/x}` near 0 for non-principal `η`.
  By the functional equation `f(x) = ε x^{−1} g(1/x)`, and the dual theta `g` has no constant term because
  `Σ w = 0`. It is built from Mathlib's Hurwitz kernels, which decay exponentially
  (`HurwitzZeta.isBigO_atTop_evenKernel_sub` and the others). This gives the `√q` front the data shows.
-/

namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped Real

namespace Bridge.StrongFront
open SevenEighths SevenEighths.HeckeFamily Bridge.CMWindow Bridge.CMStrip

variable {η : Character}

/-- The small-`t` Mellin piece of the target theta. -/
def smallPiece (q : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioc (0 : ℝ) 1, theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t * (t : ℂ) ^ (s - 1)

/-- **The level-wise error with the small-`t` piece as an input.** -/
theorem norm_F_sub_L_le_of (hη : η.residue ≠ 1) (Lv : StripLevel η) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2)
    {s : ℂ} (hs : 0 < s.re) {R G E₀ : ℝ} (hR : 1 ≤ R) (hsR : s.re ≤ R + 1)
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) (hsmall : ‖smallPiece (η := η) Lv.q s‖ ≤ E₀) :
    ‖Lv.F s - LFunction η s‖ ≤
      G * (E₀ + 480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by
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
  have hRr' : ‖Rr‖ ≤ E₀ := hsmall
  have hMb' : ‖Mb‖ ≤ 160 * 12 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) *
      tailConst R :=
    norm_integral_theta_le hq hX (by norm_num) (fun n hn => diffCoeff_window Lv hc hn)
      (diffCoeff_bound Lv ha) hy (by simp; linarith) (by linarith)
  have hMD' : ‖MD‖ ≤ 160 * 6 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) *
      tailConst R :=
    norm_integral_theta_le hq hX (by norm_num) Lv.dual_window (dual_bound_sq Lv) hy
      (by simp; linarith) (by linarith)
  have hT : ‖-Rr + (Mb - MD) / 6‖ ≤ E₀ +
      480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R) := by
    calc ‖-Rr + (Mb - MD) / 6‖ ≤ ‖-Rr‖ + ‖(Mb - MD) / 6‖ := norm_add_le _ _
      _ = ‖Rr‖ + ‖Mb - MD‖ / 6 := by
          rw [norm_neg, norm_div]; simp
      _ ≤ ‖Rr‖ + (‖Mb‖ + ‖MD‖) / 6 := by gcongr; exact norm_sub_le _ _
      _ ≤ E₀ + (160 * 12 * scale Lv.q ^ 3 *
            Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R +
          160 * 6 * scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R) / 6 := by
          gcongr
      _ = _ := by ring
  have hG0 : 0 ≤ G := (norm_nonneg _).trans hG
  have hΓ0 : 0 < ‖Complex.Gamma s‖ := norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos hs)
  have hA0 : 0 < ‖A‖ := by linarith
  have hAinv : ‖A‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hAnorm
  have hΓinv : ‖Complex.Gamma s‖⁻¹ ≤ G := by rwa [norm_inv] at hG
  rw [norm_div, norm_mul]
  calc ‖-Rr + (Mb - MD) / 6‖ / (‖A‖ * ‖Complex.Gamma s‖)
      = ‖-Rr + (Mb - MD) / 6‖ * (‖A‖⁻¹ * ‖Complex.Gamma s‖⁻¹) := by rw [div_eq_mul_inv, mul_inv]
    _ ≤ ‖-Rr + (Mb - MD) / 6‖ * (1 * G) := by gcongr
    _ ≤ (E₀ + 480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) *
        (1 * G) := by gcongr
    _ = _ := by ring

/-- **Every power near 0:** `‖f(x)‖ ≤ C_r·x^r` (`hf_zero r`). -/
lemma lattice_theta_small_pow (hη : η.residue ≠ 1) (r : ℝ) :
    ∃ C τ₀ : ℝ, 0 < τ₀ ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ τ₀ →
      ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x ^ r := by
  have h := (isStrongFEPair hη).hf_zero r
  rw [Asymptotics.isBigO_iff] at h
  obtain ⟨C, hC⟩ := h
  rw [Filter.Eventually, mem_nhdsGT_iff_exists_Ioc_subset] at hC
  obtain ⟨τ₀, hτ₀, hsub⟩ := hC
  refine ⟨max C 0, τ₀, hτ₀, le_max_right _ _, fun x hx hxτ => ?_⟩
  have hmem := hsub ⟨hx, hxτ⟩
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hx r)] at hmem
  exact hmem.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hx.le r))

/-- **The small-`t` piece is `O((2/√q)^r)`** for every `r ≥ 1`. -/
lemma norm_integral_Ioc_theta_a_le_pow (hη : η.residue ≠ 1) {q C τ₀ r : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hr : 1 ≤ r)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x ^ r)
    (hτ : 2 / Real.sqrt q ≤ τ₀) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖smallPiece (η := η) q s‖ ≤ C * (2 / Real.sqrt q) ^ r / 6 := by
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq
  set c : ℝ := 2 / Real.sqrt q with hc
  have hc0 : 0 < c := by positivity
  have hmeas : MeasureTheory.volume (Set.Ioc (0 : ℝ) 1) < ⊤ := by simp
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖theta (ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η)) q t * (t : ℂ) ^ (s - 1)‖ ≤
        C * c ^ r / 6 := by
    intro t ht
    obtain ⟨ht0, ht1⟩ := ht
    rw [theta_a_eq hη hq ht0, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hf' := hf (c * t) (by positivity) (by nlinarith)
    have h6 : ‖(6 : ℂ)⁻¹‖ = 1 / 6 := by simp
    rw [h6, Complex.sub_re, Complex.one_re]
    have hexp : t ^ r * t ^ (s.re - 1) ≤ 1 := by
      rw [← Real.rpow_add ht0]
      exact Real.rpow_le_one ht0.le ht1 (by linarith)
    calc 1 / 6 * ‖(HeckeTheta.pair (coefficients η)).f (c * t)‖ * t ^ (s.re - 1)
        ≤ 1 / 6 * (C * (c * t) ^ r) * t ^ (s.re - 1) := by gcongr
      _ = C * c ^ r / 6 * (t ^ r * t ^ (s.re - 1)) := by
          rw [Real.mul_rpow hc0.le ht0.le]; ring
      _ ≤ C * c ^ r / 6 * 1 := by gcongr
      _ = C * c ^ r / 6 := mul_one _
  have h := norm_setIntegral_le_of_norm_le_const (μ := MeasureTheory.volume) hmeas hbound
  simpa [smallPiece, Measure.real] using h

/-- **Super-polynomial front.** A zero of a strip level is pinned to `L(η, s)` within `G·(C_r (2/√q)^r/6 + tail)`,
for every `r ≥ 1`. -/
theorem strip_zero_pinned_pow (hη : η.residue ≠ 1) (Lv : StripLevel η) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ r : ℝ} (hC : 0 ≤ C) (hr : 1 ≤ r)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * x ^ r)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {ρ : ℂ} (hρ : 0 < ρ.re) {R G : ℝ} (hR : 1 ≤ R) (hρR : ρ.re ≤ R + 1)
    (hG : ‖(Complex.Gamma ρ)⁻¹‖ ≤ G) (hzero : Lv.F ρ = 0) :
    ‖LFunction η ρ‖ ≤ G * (C * (2 / Real.sqrt Lv.q) ^ r / 6 +
      480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R)) := by
  have h := norm_F_sub_L_le_of hη Lv hc hX hy ha hρ hR hρR hG
    (norm_integral_Ioc_theta_a_le_pow hη Lv.q_pos hC hr hf hτ hρ.le)
  rwa [hzero, zero_sub, norm_neg] at h

/-- `g − g₀` decays exponentially at `+∞`. -/
def ExpDecayAtTop (g : ℝ → ℂ) (g₀ : ℂ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ (fun x => g x - g₀) =O[atTop] (fun x => Real.exp (-c * x))

lemma isBigO_exp_neg_mul_of_le {c c' : ℝ} (h : c' ≤ c) :
    (fun x : ℝ => Real.exp (-c * x)) =O[atTop] (fun x => Real.exp (-c' * x)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
  exact Real.exp_le_exp.2 (by nlinarith)

lemma ExpDecayAtTop.add {f g : ℝ → ℂ} {a b : ℂ} (hf : ExpDecayAtTop f a) (hg : ExpDecayAtTop g b) :
    ExpDecayAtTop (fun x => f x + g x) (a + b) := by
  obtain ⟨c, hc, hfO⟩ := hf
  obtain ⟨d, hd, hgO⟩ := hg
  refine ⟨min c d, lt_min hc hd, ?_⟩
  have h1 := hfO.trans (isBigO_exp_neg_mul_of_le (min_le_left c d))
  have h2 := hgO.trans (isBigO_exp_neg_mul_of_le (min_le_right c d))
  exact (h1.add h2).congr_left (fun x => by ring)

lemma ExpDecayAtTop.const_mul {f : ℝ → ℂ} {a : ℂ} (hf : ExpDecayAtTop f a) (w : ℂ) :
    ExpDecayAtTop (fun x => w * f x) (w * a) := by
  obtain ⟨c, hc, hfO⟩ := hf
  exact ⟨c, hc, (hfO.const_mul_left w).congr_left (fun x => by ring)⟩

lemma ExpDecayAtTop.zero : ExpDecayAtTop (fun _ => 0) 0 :=
  ⟨1, one_pos, by simpa using Asymptotics.isBigO_zero (fun x : ℝ => Real.exp (-1 * x)) atTop⟩

lemma ExpDecayAtTop.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℂ} {a : ι → ℂ}
    (h : ∀ i ∈ s, ExpDecayAtTop (F i) (a i)) :
    ExpDecayAtTop (fun x => ∑ i ∈ s, F i x) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ExpDecayAtTop.zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma ExpDecayAtTop.isBigO_one {f : ℝ → ℂ} {a : ℂ} (hf : ExpDecayAtTop f a) :
    f =O[atTop] (fun _ => (1 : ℝ)) := by
  obtain ⟨c, hc, hfO⟩ := hf
  have h1 : (fun x : ℝ => Real.exp (-c * x)) =O[atTop] (fun _ => (1 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, norm_one, one_mul]
    exact Real.exp_le_one_iff.2 (by nlinarith)
  exact ((hfO.trans h1).add (Asymptotics.isBigO_const_one ℝ a atTop)).congr_left
    (fun x => by ring)

lemma ExpDecayAtTop.mul {f g : ℝ → ℂ} {a b : ℂ} (hf : ExpDecayAtTop f a) (hg : ExpDecayAtTop g b) :
    ExpDecayAtTop (fun x => f x * g x) (a * b) := by
  have hg1 := hg.isBigO_one
  obtain ⟨c, hc, hfO⟩ := hf
  obtain ⟨d, hd, hgO⟩ := hg
  refine ⟨min c d, lt_min hc hd, ?_⟩
  have h1 : (fun x => (f x - a) * g x) =O[atTop] (fun x => Real.exp (-min c d * x)) := by
    simpa using (hfO.trans (isBigO_exp_neg_mul_of_le (min_le_left c d))).mul hg1
  have h2 : (fun x => a * (g x - b)) =O[atTop] (fun x => Real.exp (-min c d * x)) :=
    (hgO.trans (isBigO_exp_neg_mul_of_le (min_le_right c d))).const_mul_left a
  exact (h1.add h2).congr_left (fun x => by ring)

lemma ExpDecayAtTop.comp_mul {f : ℝ → ℂ} {a : ℂ} (hf : ExpDecayAtTop f a) {u : ℝ} (hu : 0 < u) :
    ExpDecayAtTop (fun x => f (u * x)) a := by
  obtain ⟨c, hc, hfO⟩ := hf
  refine ⟨c * u, mul_pos hc hu, ?_⟩
  have ht : Tendsto (fun x : ℝ => u * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hu).2 tendsto_id
  exact (hfO.comp_tendsto ht).congr_right (fun x => by simp only [Function.comp]; ring_nf)

/-- The dual Hurwitz kernel `cosKernel a − 1` decays exponentially (Mathlib). -/
lemma expDecayAtTop_hurwitzEven (a : UnitAddCircle) :
    ExpDecayAtTop (HurwitzZeta.hurwitzEvenFEPair a).g (HurwitzZeta.hurwitzEvenFEPair a).g₀ := by
  obtain ⟨p, hp, h⟩ := HurwitzZeta.isBigO_atTop_cosKernel_sub a
  exact ⟨p, hp, by simpa [HurwitzZeta.hurwitzEvenFEPair] using Complex.isBigO_ofReal_left.mpr h⟩

lemma expDecayAtTop_rescale (P : WeakFEPair ℂ) (hPf : ContinuousOn P.f (Set.Ioi 0))
    (hPg : ContinuousOn P.g (Set.Ioi 0)) (u : ℝ) (hu : 0 < u) (h : ExpDecayAtTop P.g P.g₀) :
    ExpDecayAtTop (ThetaProduct.rescale P hPf hPg u hu).g (ThetaProduct.rescale P hPf hPg u hu).g₀ :=
  h.comp_mul (inv_pos.2 hu)

lemma expDecayAtTop_product (P Q : WeakFEPair ℂ)
    (hPf : ContinuousOn P.f (Set.Ioi 0)) (hPg : ContinuousOn P.g (Set.Ioi 0))
    (hQf : ContinuousOn Q.f (Set.Ioi 0)) (hQg : ContinuousOn Q.g (Set.Ioi 0))
    (hP : ExpDecayAtTop P.g P.g₀) (hQ : ExpDecayAtTop Q.g Q.g₀) :
    ExpDecayAtTop (ThetaProduct.product P Q hPf hPg hQf hQg).g
      (ThetaProduct.product P Q hPf hPg hQf hQg).g₀ :=
  hP.mul hQ

lemma expDecayAtTop_parityPair (a b L : ℝ) (hL : 0 < L) (e : Fin 2) :
    ExpDecayAtTop (EisensteinTheta.parityPair a b L hL e).g
      (EisensteinTheta.parityPair a b L hL e).g₀ := by
  unfold EisensteinTheta.parityPair ThetaProduct.rectangularPair
  exact expDecayAtTop_product _ _ _ _ _ _
    (expDecayAtTop_rescale _ _ _ _ _ (expDecayAtTop_hurwitzEven _))
    (expDecayAtTop_rescale _ _ _ _ _ (expDecayAtTop_hurwitzEven _))

lemma expDecayAtTop_finitePair {ι : Type*} [Fintype ι] (P : ι → WeakFEPair ℂ)
    (hk : ∀ i, (P i).k = 1) (w : ι → ℂ) (h : ∀ i, ExpDecayAtTop (P i).g (P i).g₀) :
    ExpDecayAtTop (HeckeTheta.finitePair P hk w).g (HeckeTheta.finitePair P hk w).g₀ := by
  have := ExpDecayAtTop.sum Finset.univ (fun i _ => (h i).const_mul (w i * (P i).ε))
  convert this using 1
  · funext x
    simp [HeckeTheta.finitePair, Finset.sum_apply]
  · rfl

/-- **The dual lattice theta decays exponentially:** `g(y) − g₀ = O(e^{−c y})` at `+∞`. -/
lemma expDecayAtTop_pair {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ) :
    ExpDecayAtTop (HeckeTheta.pair w).g (HeckeTheta.pair w).g₀ :=
  expDecayAtTop_finitePair _ _ _ (fun _ => expDecayAtTop_parityPair _ _ _ _ _)

/-- `y e^{−c y} ≤ (2/c) e^{−(c/2) y}`. -/
lemma mul_exp_neg_le {c y : ℝ} (hc : 0 < c) :
    y * Real.exp (-c * y) ≤ 2 / c * Real.exp (-(c / 2) * y) := by
  have ht : c / 2 * y ≤ Real.exp (c / 2 * y) := by
    have := Real.add_one_le_exp (c / 2 * y); linarith
  have hsplit : Real.exp (-c * y) = Real.exp (-(c / 2) * y) * Real.exp (-(c / 2) * y) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-(c / 2) * y) = (Real.exp (c / 2 * y))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hE := Real.exp_pos (c / 2 * y)
  have hle : y * Real.exp (-(c / 2) * y) ≤ 2 / c := by
    rw [hinv, ← div_eq_mul_inv, div_le_iff₀ hE]
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **The strong input (proved).** Exponential decay of OpenAI's lattice theta at 0 for non-principal
`η`, through the functional equation and the dual theta's vanishing constant term. -/
lemma lattice_theta_exp_small (hη : η.residue ≠ 1) :
    ∃ C c τ₀ : ℝ, 0 < c ∧ 0 < τ₀ ∧ 0 ≤ C ∧ ∀ x : ℝ, 0 < x → x ≤ τ₀ →
      ‖(HeckeTheta.pair (coefficients η)).f x‖ ≤ C * Real.exp (-c / x) := by
  set P := HeckeTheta.pair (coefficients η) with hP
  obtain ⟨c, hc, hO⟩ := expDecayAtTop_pair (coefficients η)
  have hg₀ : P.g₀ = 0 := (isStrongFEPair hη).hg₀
  rw [← hP, hg₀] at hO
  obtain ⟨C, hC⟩ := hO.bound
  rw [Filter.eventually_atTop] at hC
  obtain ⟨X, hX⟩ := hC
  set Y := max X 1 with hYdef
  have hY1 : 1 ≤ Y := le_max_right _ _
  have hY0 : 0 < Y := by linarith
  refine ⟨max C 0 * (2 / c), c / 2, 1 / Y, half_pos hc, by positivity,
    by positivity, fun x hx hxτ => ?_⟩
  have hy : 0 < 1 / x := by positivity
  have hyY : Y ≤ 1 / x := by
    rw [le_div_iff₀ hx]
    rw [le_div_iff₀ hY0] at hxτ
    linarith
  have hfe := P.h_feq (1 / x) hy
  rw [one_div_one_div] at hfe
  have hk : P.k = 1 := HeckeTheta.pair_k _
  have hε : P.ε = 1 := rfl
  rw [hfe, hk, hε, Real.rpow_one, smul_eq_mul, norm_mul, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hy.le]
  have hgb := hX (1 / x) (le_trans (le_max_left _ _) hyY)
  rw [sub_zero, Real.norm_of_nonneg (Real.exp_pos _).le] at hgb
  have hkey := mul_exp_neg_le (y := 1 / x) hc
  have hexp : -(c / 2) * (1 / x) = -(c / 2) / x := by ring
  rw [hexp] at hkey
  calc 1 / x * ‖P.g (1 / x)‖ ≤ 1 / x * (max C 0 * Real.exp (-c * (1 / x))) := by
        gcongr
        exact hgb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    _ = max C 0 * (1 / x * Real.exp (-c * (1 / x))) := by ring
    _ ≤ max C 0 * (2 / c * Real.exp (-(c / 2) / x)) := by gcongr
    _ = max C 0 * (2 / c) * Real.exp (-(c / 2) / x) := by ring

end Bridge.StrongFront

end

end OAI

#print axioms OAI.Bridge.StrongFront.norm_F_sub_L_le_of
#print axioms OAI.Bridge.StrongFront.strip_zero_pinned_pow
#print axioms OAI.Bridge.StrongFront.lattice_theta_exp_small
