-- MOVED from intake/raw/plans_2026-11-16/modular_bootstrap/Paper.lean@b75b7a677 (whole file, raw).
/-
`RH.Bootstrap.Paper` — the statements of hexagon:2611.00174v1, "The spinless modular bootstrap at large central charge",
that are provable at the pin with Mathlib alone.  Intake, not built.  The paper written out: `paper/`; notes: `NOTES.md`.
Each theorem names the place in the paper it comes from.  The application to the proof is `Bootstrap.lean`.
-/
import Mathlib

namespace RH.Bootstrap.Paper

open MeasureTheory Real

/-! ## The constants of Theorem 1 -/

/-- The paper's `x₁* = arcsinh(1)/π` (Theorem 1). -/
noncomputable def xStar : ℝ := Real.arsinh 1 / π

/-- The paper's slope `Λ_V = 12π²/(π² + 4 arcsinh² 1)` (Theorem 1). -/
noncomputable def lamV : ℝ := 12 * π ^ 2 / (π ^ 2 + 4 * Real.arsinh 1 ^ 2)

/-- `sinh(π x₁*) = 1`: where the extremal potential first touches the Cardy line (after (1.2); Lemma 6.5(c)). -/
theorem sinh_pi_xStar : Real.sinh (π * xStar) = 1 := by
  have h : π * xStar = Real.arsinh 1 := by
    unfold xStar
    field_simp
  rw [h, Real.sinh_arsinh]

/-- `cosh(π x₁*) = √2` (used in Lemma 6.7 and (6.22)). -/
theorem cosh_pi_xStar : Real.cosh (π * xStar) = Real.sqrt 2 := by
  have h := Real.cosh_sq (π * xStar)
  rw [sinh_pi_xStar] at h
  have hpos := Real.cosh_pos (π * xStar)
  rw [← Real.sqrt_sq hpos.le, h]
  norm_num

/-- `1/Λ_V = 1/12 + (x₁*)²/3` ((2.19) with Theorem 1). -/
theorem inv_lamV : 1 / lamV = 1 / 12 + xStar ^ 2 / 3 := by
  unfold lamV xStar
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have h : π ^ 2 + 4 * Real.arsinh 1 ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem arsinh_one_pos : 0 < Real.arsinh 1 := Real.arsinh_pos_iff.mpr one_pos

theorem arsinh_one_lt_one : Real.arsinh 1 < 1 := by
  have h : (1:ℝ) < Real.sinh 1 := Real.self_lt_sinh_iff.mpr one_pos
  calc Real.arsinh 1 < Real.arsinh (Real.sinh 1) := Real.arsinh_lt_arsinh.mpr h
    _ = 1 := Real.arsinh_sinh 1

theorem xStar_pos : 0 < xStar := div_pos arsinh_one_pos Real.pi_pos

/-- `Λ_V < 12`: the slope stays short of the BTZ threshold (Table 1, last row; section 2.4). -/
theorem lamV_lt_twelve : lamV < 12 := by
  unfold lamV
  have ha := arsinh_one_pos
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [sq_pos_of_pos ha]

/-- `6 < Λ_V`: the slope is beyond Hellerman's (Table 1, first row). -/
theorem six_lt_lamV : 6 < lamV := by
  unfold lamV
  have ha := arsinh_one_pos
  have ha1 := arsinh_one_lt_one
  have ha2 : Real.arsinh 1 ^ 2 < 1 := by nlinarith
  have hpi : (9:ℝ) < π ^ 2 := by nlinarith [Real.pi_gt_three]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

/-! ## Section 2 — the problem -/

/-- The crossing kernel `Ξ_β(t) = e^{−2πβt} − β⁻¹ e^{−2πt/β}` ((2.4)). -/
noncomputable def Xi (β t : ℝ) : ℝ := Real.exp (-2 * π * β * t) - β⁻¹ * Real.exp (-2 * π * t / β)

/-- The crossing kernel vanishes at the self-dual point. -/
theorem Xi_one (t : ℝ) : Xi 1 t = 0 := by simp [Xi]

/-- The crossing kernel is odd under `β ↦ 1/β` up to the factor `β`: `Ξ_{1/β} = −β Ξ_β` (the form the crossing equation
(2.3) takes on the kernel). -/
theorem Xi_inv {β : ℝ} (hβ : 0 < β) (t : ℝ) : Xi β⁻¹ t = -β * Xi β t := by
  have hβ' := hβ.ne'
  unfold Xi
  have h1 : -2 * π * β⁻¹ * t = -2 * π * t / β := by field_simp
  have h2 : -2 * π * t / β⁻¹ = -2 * π * β * t := by field_simp
  rw [h1, h2, inv_inv]
  field_simp
  ring

/-- **The functional of lowest order (section 2.2).** `∂_β Ξ_β` at `β = 1` is `(1 − 4πt) e^{−2πt}`. -/
theorem hasDerivAt_Xi_one (t : ℝ) :
    HasDerivAt (fun β => Xi β t) ((1 - 4 * π * t) * Real.exp (-2 * π * t)) 1 := by
  have h1 : HasDerivAt (fun β : ℝ => Real.exp (-2 * π * β * t))
      (Real.exp (-2 * π * 1 * t) * (-2 * π * t)) 1 := by
    have h : HasDerivAt (fun β : ℝ => -2 * π * β * t) (-2 * π * t) 1 := by
      have := ((hasDerivAt_id (1:ℝ)).const_mul (-2 * π)).mul_const t
      simpa using this
    exact h.exp
  have hinv : HasDerivAt (fun β : ℝ => β⁻¹) (-((1:ℝ) ^ 2)⁻¹) 1 := hasDerivAt_inv one_ne_zero
  have h3 : HasDerivAt (fun β : ℝ => Real.exp (-2 * π * t / β))
      (Real.exp (-2 * π * t / 1) * (-2 * π * t * (-((1:ℝ) ^ 2)⁻¹))) 1 := by
    have h : HasDerivAt (fun β : ℝ => -2 * π * t / β) (-2 * π * t * (-((1:ℝ) ^ 2)⁻¹)) 1 := by
      simpa [div_eq_mul_inv] using hinv.const_mul (-2 * π * t)
    exact h.exp
  have h5 := h1.sub (hinv.mul h3)
  refine h5.congr_deriv ?_
  norm_num
  ring

/-- **The bootstrap bound (section 2.2).** A sum rule `g_vac + Σ dₙ g(tₙ) = 0` with positive degeneracies, a functional
positive on the vacuum and nonnegative from `T` on: some `tₙ` lies below `T`. -/
theorem gap_of_feasible {ι : Type*} (t d : ι → ℝ) (g : ℝ → ℝ) (gvac S T : ℝ)
    (hd : ∀ n, 0 < d n) (hsum : HasSum (fun n => d n * g (t n)) S)
    (hrule : gvac + S = 0) (hvac : 0 < gvac) (hg : ∀ u, T ≤ u → 0 ≤ g u) :
    ∃ n, t n < T := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have : 0 ≤ S := hsum.nonneg (fun n => mul_nonneg (hd n).le (hg _ (h n)))
  linarith

/-- **No bound below the threshold (section 2.4, Friedan–Keller).** With `g_vac = −∫ g ρ_C` ((2.15)) and `ρ_C ≥ 0`, a
functional that is nonnegative on all of `t > 0` has `g_vac ≤ 0`: it is not feasible. -/
theorem no_bound_below_threshold {g ρ : ℝ → ℝ} (hg : ∀ t, 0 < t → 0 ≤ g t) (hρ : ∀ t, 0 < t → 0 ≤ ρ t) :
    -∫ t in Set.Ioi (0:ℝ), g t * ρ t ≤ 0 := by
  have h : 0 ≤ ∫ t in Set.Ioi (0:ℝ), g t * ρ t :=
    setIntegral_nonneg measurableSet_Ioi (fun t ht => mul_nonneg (hg t ht) (hρ t ht))
  linarith

/-- **The half-mass condition ((2.16)), abstract form.** If `∫ h ≤ 0` then the negative part of `h` carries at least half
of `∫ |h|`.  In the paper `h = g · V` with `V ≥ 0` the Cardy weight and `∫ g V = −g_vac/2π ≤ 0`. -/
theorem half_mass {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    (hint : Integrable h μ) (hneg : ∫ a, h a ∂μ ≤ 0) :
    (1 / 2) * ∫ a, |h a| ∂μ ≤ ∫ a, max (-h a) 0 ∂μ := by
  have hm : Integrable (fun a => max (-h a) 0) μ := hint.neg.pos_part
  have habs : (fun a => |h a|) = fun a => h a + 2 * max (-h a) 0 := by
    funext a
    rcases le_total (h a) 0 with h0 | h0
    · rw [abs_of_nonpos h0, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h0, max_eq_right (by linarith)]; ring
  have : ∫ a, |h a| ∂μ = ∫ a, h a ∂μ + 2 * ∫ a, max (-h a) 0 ∂μ := by
    rw [habs, integral_add hint (hm.const_mul 2), integral_const_mul]
  linarith

/-- **Theorem 4 from Theorem 3 (section 6.1), abstract form.** If the negative part of `h` lives in a set `s` (the
functional is nonnegative beyond its last sign change), `∫ h ≤ 0` (weak feasibility), and `s` carries less than half of
`∫ |h|` (the concentration bound), there is a contradiction: no weakly feasible functional has its last sign change
inside the region the concentration bound empties. -/
theorem optimality_of_concentration {α : Type*} [MeasurableSpace α] {μ : Measure α} {h : α → ℝ}
    {s : Set α} (hs : MeasurableSet s) (hint : Integrable h μ) (hneg : ∫ a, h a ∂μ ≤ 0)
    (hsupp : ∀ a, a ∉ s → 0 ≤ h a) {ε : ℝ} (hε : ε < 1 / 2) (hM : 0 < ∫ a, |h a| ∂μ)
    (hconc : ∫ a in s, |h a| ∂μ ≤ ε * ∫ a, |h a| ∂μ) : False := by
  have hm := half_mass hint hneg
  have hle : ∫ a, max (-h a) 0 ∂μ ≤ ∫ a, s.indicator (fun a => |h a|) a ∂μ := by
    refine integral_mono hint.neg.pos_part (hint.abs.indicator hs) (fun a => ?_)
    by_cases ha : a ∈ s
    · show max (-h a) 0 ≤ s.indicator (fun a => |h a|) a
      rw [Set.indicator_of_mem ha]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    · show max (-h a) 0 ≤ s.indicator (fun a => |h a|) a
      rw [Set.indicator_of_notMem ha]
      exact max_le (by linarith [hsupp a ha]) le_rfl
  rw [integral_indicator hs] at hle
  nlinarith [mul_pos (sub_pos.mpr hε) hM]

/-- **The Cardy weight has nonnegative Taylor coefficients ((2.13)).** For `a ≥ 2`, `aᵏ − 2(a−1)ᵏ + (a−2)ᵏ ≥ 0`, by
convexity of `α ↦ αᵏ`. -/
theorem cardy_coeff_nonneg {a : ℝ} (ha : 2 ≤ a) (k : ℕ) :
    0 ≤ a ^ k - 2 * (a - 1) ^ k + (a - 2) ^ k := by
  have hc := (convexOn_pow k).2 (Set.mem_Ici.mpr (by linarith : (0:ℝ) ≤ a))
    (Set.mem_Ici.mpr (by linarith : (0:ℝ) ≤ a - 2))
    (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num : (0:ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hc
  have h1 : (1 / 2 : ℝ) * a + 1 / 2 * (a - 2) = a - 1 := by ring
  rw [h1] at hc
  linarith

/-- The coefficients of `t⁰` and `t¹` in the Cardy weight vanish and the bracket at `k = 2` is `2` ((2.13), Lemma B.2(a)). -/
theorem cardy_coeff_low (a : ℝ) :
    a ^ 0 - 2 * (a - 1) ^ 0 + (a - 2) ^ 0 = 0 ∧ a ^ 1 - 2 * (a - 1) ^ 1 + (a - 2) ^ 1 = 0 ∧
      a ^ 2 - 2 * (a - 1) ^ 2 + (a - 2) ^ 2 = 2 := by
  refine ⟨by norm_num, by ring, by ring⟩

/-- The leading coefficient of the Cardy weight: `(4π²)²/(2!)² · 2 = 8π⁴` ((2.13): `V(t) ≥ 8π⁴t²`). -/
theorem cardy_v2 : (4 * π ^ 2) ^ 2 / ((Nat.factorial 2 : ℝ)) ^ 2 * 2 = 8 * π ^ 4 := by
  norm_num [Nat.factorial]
  ring

/-! ## Section 3 — the sheet map of the warm-up -/

/-- The sheet map `(ξ, τ) ↦ (τ²ξ + τ/(2πi), −1/τ)` ((3.6)). -/
noncomputable def sheetMap (p : ℂ × ℂ) : ℂ × ℂ :=
  (p.2 ^ 2 * p.1 + p.2 / (2 * π * Complex.I), -1 / p.2)

/-- The sheet map is an involution ((3.6)). -/
theorem sheetMap_involutive {ξ τ : ℂ} (hτ : τ ≠ 0) : sheetMap (sheetMap (ξ, τ)) = (ξ, τ) := by
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [sheetMap, Prod.mk.injEq]
  constructor
  · field_simp
    ring
  · field_simp

/-- `tanh(w + iπ/2) = 1/tanh w` (used for (3.11)). -/
theorem tanh_add_half_pi_I (w : ℂ) (hs : Complex.sinh w ≠ 0) :
    Complex.tanh (w + (π / 2 : ℝ) * Complex.I) = 1 / Complex.tanh w := by
  have h1 : Complex.sin ((π / 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp
  have h2 : Complex.cos ((π / 2 : ℝ) : ℂ) = 0 := by
    rw [← Complex.ofReal_cos, Real.cos_pi_div_two]; simp
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.tanh_eq_sinh_div_cosh, Complex.sinh_add, Complex.cosh_add,
    Complex.sinh_mul_I, Complex.cosh_mul_I, h1, h2]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  ring

/-! ## Section 6 — the closed forms of the extremal potential -/

/-- **The antiderivative behind the key identity ((6.20)).** `d/du [arcsin u · arcsinh u] = arcsinh u/√(1−u²) +
arcsin u/√(1+u²)` on `(−1, 1)`. -/
theorem hasDerivAt_arcsin_mul_arsinh {u : ℝ} (h1 : -1 < u) (h2 : u < 1) :
    HasDerivAt (fun u => Real.arcsin u * Real.arsinh u)
      (Real.arsinh u / Real.sqrt (1 - u ^ 2) + Real.arcsin u / Real.sqrt (1 + u ^ 2)) u := by
  have ha := Real.hasDerivAt_arcsin h1.ne' h2.ne
  have hb := Real.hasDerivAt_arsinh u
  refine (ha.mul hb).congr_deriv ?_
  ring

/-- The value of the key identity ((6.20)): `(1/π) · arcsin 1 · arcsinh 1 = ½ arcsinh 1`. -/
theorem key_identity_value : (1 / π) * (Real.arcsin 1 * Real.arsinh 1) = Real.arsinh 1 / 2 := by
  rw [Real.arcsin_one]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp

/-- **The extremal potential vanishes on the edges (Lemma 6.5(c)).** `−(2π/3) x₁* + (4/3)·½ arcsinh 1 = 0`: the place
where `arcsinh(1)/π` enters the rigorous argument. -/
theorem U_edge_zero : -(2 * π / 3) * xStar + 4 / 3 * (Real.arsinh 1 / 2) = 0 := by
  unfold xStar
  have hpi : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- The momentum at the vacuum: `p(i/2) = (1/π) arcsinh(sin(π/2)) = x₁*` (Lemma 6.5(a)). -/
theorem p_vacuum : (1 / π) * Real.arsinh (Real.sin (π * (1 / 2))) = xStar := by
  rw [show π * (1 / 2) = π / 2 by ring, Real.sin_pi_div_two]
  unfold xStar
  ring

/-- **The spectral curve on the imaginary axis ((1.4), Lemma 6.5).** For `b = iy` and `πp = arcsinh(sin πy)`,
`sinh πb = i sinh πp`. -/
theorem curve_imag_axis (y : ℝ) :
    Complex.sinh (((π * y : ℝ) : ℂ) * Complex.I)
      = Complex.I * Complex.sinh ((Real.arsinh (Real.sin (π * y)) : ℝ)) := by
  rw [Complex.sinh_mul_I, ← Complex.ofReal_sinh, Real.sinh_arsinh, ← Complex.ofReal_sin]
  ring

/-- **The integrand of the Cardy deficit is positive inside the tip (Lemma 6.7).** For `0 ≤ s < x₁*`,
`π/2 − arcsin(sinh πs) > 0`. -/
theorem deficit_integrand_pos {s : ℝ} (hs : s < xStar) :
    0 < π / 2 - Real.arcsin (Real.sinh (π * s)) := by
  have h : Real.sinh (π * s) < 1 := by
    rw [← sinh_pi_xStar]
    exact Real.sinh_lt_sinh.mpr (mul_lt_mul_of_pos_left hs Real.pi_pos)
  linarith [Real.arcsin_lt_pi_div_two.mpr h]

/-- The constants of the effective rate ((6.26)): with `κ₀ = (8/9)√(2π)` and `λ₀ = 3.6`, `κ₀ λ₀ > 8`. -/
theorem kappa_lambda_gt_eight : 8 < 8 / 9 * Real.sqrt (2 * π) * 3.6 := by
  have h : (2.5:ℝ) < Real.sqrt (2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_d2]
  nlinarith

/-! ## Section 8 — the variable of the Laguerre generating function -/

/-- `ϖ(β) = (β − 1)/(β + 1)` (before (8.3)). -/
noncomputable def varpi (β : ℝ) : ℝ := (β - 1) / (β + 1)

/-- `β ↦ 1/β` is `ϖ ↦ −ϖ` (before (8.3)). -/
theorem varpi_inv {β : ℝ} (hβ : 0 < β) : varpi β⁻¹ = -varpi β := by
  have h1 : β ≠ 0 := hβ.ne'
  have h2 : β + 1 ≠ 0 := by positivity
  have h3 : β⁻¹ + 1 ≠ 0 := by positivity
  unfold varpi
  field_simp
  ring

/-- `1 − ϖ = 2/(β + 1)` (before (8.3)). -/
theorem one_sub_varpi {β : ℝ} (hβ : 0 < β) : 1 - varpi β = 2 / (β + 1) := by
  have h2 : β + 1 ≠ 0 := by positivity
  unfold varpi
  field_simp
  ring

/-- `½ + ϖ/(1 − ϖ) = β/2` (before (8.3)): the exponent of the generating function is that of `e_β`. -/
theorem half_add_varpi {β : ℝ} (hβ : 0 < β) : 1 / 2 + varpi β / (1 - varpi β) = β / 2 := by
  have h2 : β + 1 ≠ 0 := by positivity
  rw [one_sub_varpi hβ]
  unfold varpi
  field_simp
  ring

/-- `ϖ((1 + z)/(1 − z)) = z`: the Abel mean moves the modulus to `β_r` with `ϖ(β_r) = r ϖ(β)` ((8.8)). -/
theorem varpi_cayley {z : ℝ} (hz : 1 - z ≠ 0) : varpi ((1 + z) / (1 - z)) = z := by
  have h1 : (1 + z) / (1 - z) - 1 = 2 * z / (1 - z) := by field_simp; ring
  have h2 : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
  rw [varpi, h1, h2]
  field_simp

/-! ## Appendix B — the window at the threshold -/

/-- **Lemma B.3, the arithmetic.** With `N = ∫₀^∞ |g|` split at `t* = 1/4π` into `A + B`, `S = sup |g|`, the bounds
`A ≤ t* S`, `S ≤ 2π N` (from `ĝ = −g` and `|J₀| ≤ 1`) and `B ≤ (2/π²) M` (from `V ≥ π²/2` beyond `t*`) give
`N ≤ (4/π²) M` and `S ≤ (8/π) M` ((B.4)). -/
theorem lemma_B3_arith {N A B S M : ℝ} (hN : N = A + B) (hA : A ≤ 1 / (4 * π) * S)
    (hS : S ≤ 2 * π * N) (hB : B ≤ 2 / π ^ 2 * M) :
    N ≤ 4 / π ^ 2 * M ∧ S ≤ 8 / π * M := by
  have hpi : 0 < π := Real.pi_pos
  have hA' : A ≤ N / 2 := by
    calc A ≤ 1 / (4 * π) * S := hA
      _ ≤ 1 / (4 * π) * (2 * π * N) := by gcongr
      _ = N / 2 := by field_simp; ring
  have h4 : 4 / π ^ 2 * M = 2 * (2 / π ^ 2 * M) := by ring
  have hNle : N ≤ 4 / π ^ 2 * M := by rw [h4]; linarith
  refine ⟨hNle, ?_⟩
  calc S ≤ 2 * π * N := hS
    _ ≤ 2 * π * (4 / π ^ 2 * M) := by gcongr
    _ = 8 / π * M := by field_simp; ring

/-! ## The objects of the paper and its main theorems, stated

Nothing in this section is proved.  The definitions are the paper's; each `def … : Prop` is the statement of one of its
results, to be used as a named hypothesis.  Throughout `cp` is the paper's `c′ = c − 1` and `a = c′/12`; the standing
assumption `c ≥ 40` is `39 ≤ cp`. -/

/-- The entire function `B(w) = Σ wᵏ/(k!)²`: `I₀(2√w)` for `w ≥ 0` and `J₀(2√(−w))` for `w ≤ 0`.  The paper's two Bessel
kernels are `K_α(t) = I₀(4π√(αt)) = B(4π²αt)` and `J₀(4π√(st)) = B(−4π²st)`. -/
noncomputable def besselB (w : ℝ) : ℝ := ∑' k : ℕ, w ^ k / ((k.factorial : ℝ)) ^ 2

/-- The Cardy kernel `K_α(t) = I₀(4π√(αt))` ((2.11)). -/
noncomputable def cardyK (α t : ℝ) : ℝ := besselB (4 * π ^ 2 * α * t)

/-- The Cardy weight `V = K_a − 2K_{a−1} + K_{a−2}` ((2.12)); the Cardy density is `ρ_C = 2πV`. -/
noncomputable def cardyV (a t : ℝ) : ℝ := cardyK a t - 2 * cardyK (a - 1) t + cardyK (a - 2) t

/-- The planar radial Fourier transform in the variable `t` ((2.9)): `ĝ(s) = 2π ∫₀^∞ g(t) J₀(4π√(st)) dt`. -/
noncomputable def hankel (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  2 * π * ∫ t in Set.Ioi (0:ℝ), g t * besselB (-(4 * π ^ 2 * s * t))

/-- The Cardy-weighted mass `M[g] = ∫₀^∞ |g| V dt` ((2.16)). -/
noncomputable def cardyMass (a : ℝ) (g : ℝ → ℝ) : ℝ := ∫ t in Set.Ioi (0:ℝ), |g t| * cardyV a t

/-- **The class Ā (Definition 2.5):** real continuous functions on `[0, ∞)` that are integrable, are sent to minus
themselves by the transform (2.9), and have finite Cardy-weighted mass. -/
structure InClass (a : ℝ) (g : ℝ → ℝ) : Prop where
  cont : ContinuousOn g (Set.Ici 0)
  int : IntegrableOn g (Set.Ioi 0)
  odd : ∀ s, 0 ≤ s → hankel g s = -g s
  mass : IntegrableOn (fun t => |g t| * cardyV a t) (Set.Ioi 0)

/-- The value on the vacuum, `g_vac = −∫₀^∞ g ρ_C dt` with `ρ_C = 2πV` ((2.15), Definition 2.5). -/
noncomputable def gvac (a : ℝ) (g : ℝ → ℝ) : ℝ := -(2 * π * ∫ t in Set.Ioi (0:ℝ), g t * cardyV a t)

/-- Feasible at `T` (Definition 2.3): nonnegative from `T` on, positive on the vacuum. -/
def FeasibleAt (a : ℝ) (g : ℝ → ℝ) (T : ℝ) : Prop := (∀ t, 0 ≤ t → T ≤ t → 0 ≤ g t) ∧ 0 < gvac a g

/-- Weakly feasible at `T` (Definition 2.3): nonnegative from `T` on, nonnegative on the vacuum. -/
def WeaklyFeasibleAt (a : ℝ) (g : ℝ → ℝ) (T : ℝ) : Prop := (∀ t, 0 ≤ t → T ≤ t → 0 ≤ g t) ∧ 0 ≤ gvac a g

/-- The reduced partition function `Ẑ(β) = e^{2πβa}(1 − e^{−2πβ})² + Σ dₙ e^{−2πβtₙ}` ((2.2)). -/
noncomputable def Zhat {ι : Type} (a : ℝ) (t d : ι → ℝ) (β : ℝ) : ℝ :=
  Real.exp (2 * π * β * a) * (1 - Real.exp (-2 * π * β)) ^ 2 + ∑' n, d n * Real.exp (-2 * π * β * t n)

/-- **An admissible spectrum (Definition 2.1):** positive degeneracies, `tₙ > −a`, locally finite, `Ẑ` finite and
satisfying the crossing equation `Ẑ(β) = β⁻¹ Ẑ(1/β)` ((2.3)). -/
structure Admissible {ι : Type} (a : ℝ) (t d : ι → ℝ) : Prop where
  pos : ∀ n, 0 < d n
  unitary : ∀ n, -a < t n
  locFinite : ∀ R : ℝ, {n | t n ≤ R}.Finite
  summable : ∀ β, 0 < β → Summable (fun n => d n * Real.exp (-2 * π * β * t n))
  crossing : ∀ β, 0 < β → Zhat a t d β = β⁻¹ * Zhat a t d β⁻¹

/-- The best gap bound `T_V(c)` ((2.20)), as a function of `c′`.  (The paper sets it to `+∞` when no functional is
feasible; `sInf` of the empty set is `0` here, which matters only below the `c` of Theorem 5.) -/
noncomputable def TV (cp : ℝ) : ℝ := sInf {T | ∃ g, InClass (cp / 12) g ∧ FeasibleAt (cp / 12) g T}

/-- The Cardy deficit `κ(δ) = (4/3) ∫_{x₁*−δ}^{x₁*} (π/2 − arcsin(sinh πs)) ds` (Lemma 6.7, (6.24)). -/
noncomputable def deficit (δ : ℝ) : ℝ :=
  4 / 3 * ∫ s in (xStar - δ)..xStar, (π / 2 - Real.arcsin (Real.sinh (π * s)))

/-- `κ_tip = 4·2^{3/4}/(9√π)` ((6.22)). -/
noncomputable def kappaTip : ℝ := 4 * (2:ℝ) ^ (3 / 4 : ℝ) / (9 * Real.sqrt π)

/-- `A₁ = (2/3) x₁* κ_tip^{−2/3} (7/4)^{2/3}` ((7.5); printed value `0.483`). -/
noncomputable def A1 : ℝ := 2 / 3 * xStar * kappaTip ^ (-(2 / 3) : ℝ) * (7 / 4 : ℝ) ^ (2 / 3 : ℝ)

/-- **Theorem 1 (the slope; proved, computer-assisted):** `T_V(c)/c′ → ξ₁* = (x₁*)²/3` ((2.21)). -/
def Theorem1 : Prop :=
  Filter.Tendsto (fun cp : ℝ => TV cp / cp) Filter.atTop (nhds (xStar ^ 2 / 3))

/-- **Theorem 2 (certification; proved):** for `c ≥ 40`, a member of the class feasible at some `T > 0` forces every
admissible spectrum to have a primary with `tₙ < T`. -/
def Theorem2 : Prop :=
  ∀ cp : ℝ, 39 ≤ cp → ∀ (g : ℝ → ℝ) (T : ℝ), InClass (cp / 12) g → 0 < T → FeasibleAt (cp / 12) g T →
    ∀ (ι : Type) [Countable ι] (t d : ι → ℝ), Admissible (cp / 12) t d → ∃ n, t n < T

/-- **Theorem 3 (concentration; proved):** for every `δ ∈ (0, x₁*)` there is `C_δ` with, for all `c ≥ 40` and every
member `g` of the class, whatever its signs, `∫₀^{c′(x₁*−δ)²/3} |g| V ≤ C_δ c′⁴ e^{−κ(δ)c′} M[g]` ((6.1)). -/
def Theorem3 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < xStar → ∃ C : ℝ, ∀ cp : ℝ, 39 ≤ cp → ∀ g : ℝ → ℝ, InClass (cp / 12) g →
    ∫ t in Set.Ioc (0:ℝ) (cp * (xStar - δ) ^ 2 / 3), |g t| * cardyV (cp / 12) t
      ≤ C * cp ^ 4 * Real.exp (-(deficit δ * cp)) * cardyMass (cp / 12) g

/-- **Theorem 4 (optimality; proved), first statement:** for every `Λ > Λ_V` there is `c₀(Λ)` beyond which no nonzero
member of the class is weakly feasible at a `T` with `T + a ≤ c/Λ`. -/
def Theorem4 : Prop :=
  ∀ Λ : ℝ, lamV < Λ → ∃ cp0 : ℝ, ∀ cp : ℝ, cp0 ≤ cp → 39 ≤ cp → ∀ (g : ℝ → ℝ) (T : ℝ),
    InClass (cp / 12) g → (∃ t, 0 ≤ t ∧ g t ≠ 0) → WeaklyFeasibleAt (cp / 12) g T →
      (cp + 1) / Λ < T + cp / 12

/-- **Theorem 4, the rate ((6.3)):** beyond some `c₀`, every nonzero weakly feasible member has its last sign change at
least `ξ₁* c′ − 0.44 c′^{1/3} log^{2/3} c′`. -/
def Theorem4Rate : Prop :=
  ∃ cp0 : ℝ, ∀ cp : ℝ, cp0 ≤ cp → 39 ≤ cp → ∀ (g : ℝ → ℝ) (T : ℝ),
    InClass (cp / 12) g → (∃ t, 0 ≤ t ∧ g t ≠ 0) → WeaklyFeasibleAt (cp / 12) g T →
      xStar ^ 2 / 3 * cp - 0.44 * cp ^ (1 / 3 : ℝ) * Real.log cp ^ (2 / 3 : ℝ) ≤ T

/-- **Theorem 5 (attainment; proved, computer-assisted), in the form used for Theorem 1:** beyond some `c₀ ≥ 40` there is
a member of the class feasible at `ξ₁* c′ + A₁ c′^{1/3} + O(1)`. -/
def Theorem5 : Prop :=
  ∃ cp0 B : ℝ, 39 ≤ cp0 ∧ ∀ cp : ℝ, cp0 ≤ cp → ∃ (g : ℝ → ℝ) (T : ℝ),
    InClass (cp / 12) g ∧ FeasibleAt (cp / 12) g T ∧ T ≤ xStar ^ 2 / 3 * cp + A1 * cp ^ (1 / 3 : ℝ) + B

/-- **Lemma B.2(a), the lower bound:** `V(t) ≥ 8π⁴t²` for `t > 0`, `c ≥ 40`. -/
def LemmaB2a : Prop := ∀ cp : ℝ, 39 ≤ cp → ∀ t : ℝ, 0 < t → 8 * π ^ 4 * t ^ 2 ≤ cardyV (cp / 12) t

/-- **Lemma B.2(c):** `V(t) ≥ 0.9 K_a(t)` for `t ≥ ξ₁* c′`. -/
def LemmaB2c : Prop :=
  ∀ cp : ℝ, 39 ≤ cp → ∀ t : ℝ, xStar ^ 2 / 3 * cp ≤ t → 0.9 * cardyK (cp / 12) t ≤ cardyV (cp / 12) t

/-- **Lemma B.2(d):** `V(t) ≤ (4π²t/a) K_a(t) ≤ (4π²t/a) e^{4π√(at)}` for `t > 0`. -/
def LemmaB2d : Prop :=
  ∀ cp : ℝ, 39 ≤ cp → ∀ t : ℝ, 0 < t →
    cardyV (cp / 12) t ≤ 4 * π ^ 2 * t / (cp / 12) * cardyK (cp / 12) t ∧
      cardyK (cp / 12) t ≤ Real.exp (4 * π * Real.sqrt (cp / 12 * t))

/-- **Lemma B.3 ((B.4)):** for every member of the class, `∫₀^∞ |g| ≤ (4/π²) M[g]` and `sup |g| ≤ (8/π) M[g]`. -/
def LemmaB3 : Prop :=
  ∀ cp : ℝ, 39 ≤ cp → ∀ g : ℝ → ℝ, InClass (cp / 12) g →
    (∫ t in Set.Ioi (0:ℝ), |g t|) ≤ 4 / π ^ 2 * cardyMass (cp / 12) g ∧
      ∀ t, 0 ≤ t → |g t| ≤ 8 / π * cardyMass (cp / 12) g

/-! ## Lemma 6.3 — the uniformizing map and the fold of the slits

On the real boundary of the upper half-plane the conformal map of Lemma 6.3 is `b(z) = (1/2π) log((z − 1)/(z(z + 1)))`.
Each slit is the image of an interval folded at its tip; the fold is `z ↦ (z + 1)/(z − 1)`, and the tips are its fixed
points `1 ± √2`, where `e^{2πb} = 3 − 2√2 = e^{−2πx₁*}`. -/

/-- `e^{2πb(z)} = (z − 1)/(z(z + 1))` ((6.12)). -/
noncomputable def unif (z : ℝ) : ℝ := (z - 1) / (z * (z + 1))

/-- The fold of the slits: `z ↦ (z + 1)/(z − 1)`. -/
noncomputable def foldMap (z : ℝ) : ℝ := (z + 1) / (z - 1)

/-- The uniformizing map takes the same value at `z` and at its fold: the two lips of a slit. -/
theorem unif_fold {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hm1 : z ≠ -1) : unif (foldMap z) = unif z := by
  unfold unif foldMap
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have a2 : z + 1 ≠ 0 := fun h => hm1 (by linarith)
  have e1 : (z + 1) / (z - 1) - 1 = 2 / (z - 1) := by field_simp; ring
  have e2 : (z + 1) / (z - 1) + 1 = 2 * z / (z - 1) := by field_simp; ring
  rw [e1, e2]
  field_simp

/-- The fold is an involution. -/
theorem foldMap_involutive {z : ℝ} (h1 : z ≠ 1) : foldMap (foldMap z) = z := by
  unfold foldMap
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have e1 : (z + 1) / (z - 1) - 1 = 2 / (z - 1) := by field_simp; ring
  have e2 : (z + 1) / (z - 1) + 1 = 2 * z / (z - 1) := by field_simp; ring
  rw [e1, e2]
  field_simp

/-- The tips: the fixed points of the fold are `1 ± √2` (Lemma 6.3, (C.1)). -/
theorem foldMap_fixed_iff {z : ℝ} (h1 : z ≠ 1) :
    foldMap z = z ↔ z = 1 + Real.sqrt 2 ∨ z = 1 - Real.sqrt 2 := by
  unfold foldMap
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_eq_iff a1]
  constructor
  · intro h
    have h' : (z - 1 - Real.sqrt 2) * (z - 1 + Real.sqrt 2) = 0 := by
      linear_combination (-1 : ℝ) * h - hs
    rcases mul_eq_zero.mp h' with h'' | h''
    · left; linarith
    · right; linarith
  · rintro (h | h) <;> rw [h] <;> linear_combination (-1 : ℝ) * hs

/-- `e^{πx₁*} = 1 + √2`. -/
theorem exp_pi_xStar : Real.exp (π * xStar) = 1 + Real.sqrt 2 := by
  have h : π * xStar = Real.arsinh 1 := by
    unfold xStar
    field_simp
  rw [h, Real.exp_arsinh]
  norm_num

/-- `e^{−2πx₁*} = 3 − 2√2`. -/
theorem exp_neg_two_pi_xStar : Real.exp (-(2 * π * xStar)) = 3 - 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : -(2 * π * xStar) = -(π * xStar) + -(π * xStar) := by ring
  rw [e, Real.exp_add, Real.exp_neg, exp_pi_xStar, ← mul_inv]
  exact inv_eq_of_mul_eq_one_right (by linear_combination (-(2 * Real.sqrt 2 + 1)) * hs)

/-- At the tip the uniformizing map is `3 − 2√2`. -/
theorem unif_tip : unif (1 + Real.sqrt 2) = 3 - 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  unfold unif
  rw [div_eq_iff (by positivity)]
  linear_combination (2 * Real.sqrt 2 + 3) * hs

/-- **The tip of the slit is `x₁*`** (Lemma 6.3: `b(1 ∓ √2) = ±x₁*`): `(1/2π) log(unif(1 + √2)) = −x₁*`. -/
theorem b_tip : 1 / (2 * π) * Real.log (unif (1 + Real.sqrt 2)) = -xStar := by
  have hpi : π ≠ 0 := Real.pi_ne_zero
  rw [unif_tip, ← exp_neg_two_pi_xStar, Real.log_exp]
  field_simp

/-! ## The fold is the Frobenius swap at the place 2

In `α = z − 1` the fold is `α ↦ 2/α`: the exchange of the two roots `α`, `β = 2/α` of a Hecke factor
`1 − (α + β)t + 2t²` at the prime 2.  With `α = 2^s` it is the reflection `s ↦ 1 − s`, and the tip is `s = ½`.  The
uniformizing variable is `e^{−2πb} = z · z* = (1 + α)(1 + β)`, the factor at `t = −1`; on the fixed circle `|α|² = 2`
(the line `Re s = ½`) it is the perfect square `|z|²`, and it runs over the gap `|b| ≤ x₁*` between the tips. -/

/-- **The fold is the swap `α ↦ 2/α`** in `α = z − 1`. -/
theorem foldMap_eq_swap {z : ℝ} (h1 : z ≠ 1) : foldMap z = 1 + 2 / (z - 1) := by
  unfold foldMap
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  rw [div_eq_iff a1, add_mul, div_mul_cancel₀ _ a1]
  ring

/-- **`e^{−2πb(z)} = z · z*`**: the uniformizing variable is the inverse of the product of a point and its fold. -/
theorem unif_mul_fold {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hm1 : z ≠ -1) : unif z * (z * foldMap z) = 1 := by
  unfold unif foldMap
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have a2 : z + 1 ≠ 0 := fun h => hm1 (by linarith)
  field_simp

/-- **`e^{−2πb}` is the Hecke factor of the prime 2 at `t = −1`**: with `z = 1 + α`,
`1/unif(z) = 1 − (α + 2/α)t + 2t²` at `t = −1`, which is `(1 + α)(1 + 2/α)`. -/
theorem inv_unif_hecke {α : ℝ} (h0 : α ≠ 0) (h1 : α ≠ -1) (h2 : α ≠ -2) :
    (unif (1 + α))⁻¹ = 1 - (α + 2 / α) * (-1) + 2 * (-1) ^ 2 := by
  unfold unif
  have a1 : 1 + α ≠ 0 := fun h => h1 (by linarith)
  have a2 : 1 + α + 1 ≠ 0 := fun h => h2 (by linarith)
  rw [inv_div, show 1 + α - 1 = α by ring]
  field_simp
  ring

/-- **The fold is the reflection `s ↦ 1 − s`** in the coordinate `z = 1 + 2^s`. -/
theorem fold_rpow (s : ℝ) : foldMap (1 + (2:ℝ) ^ s) = 1 + (2:ℝ) ^ (1 - s) := by
  have hpos : 0 < (2:ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) _
  rw [foldMap_eq_swap (by linarith), add_sub_cancel_left, Real.rpow_sub (by norm_num), Real.rpow_one]

/-- The tip is `s = ½`: `1 + 2^{1/2} = 1 + √2`. -/
theorem tip_rpow : 1 + (2:ℝ) ^ ((1:ℝ) / 2) = 1 + Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow]

/-- **On the fixed circle of the fold the uniformizing variable is a perfect square**: for `|z − 1|² = 2`,
`(z − 1)/(z(z + 1)) = 1/|z|²` (there the fold is complex conjugation). -/
theorem unifC_circle {z : ℂ} (hz : Complex.normSq (z - 1) = 2) :
    (z - 1) / (z * (z + 1)) = 1 / (Complex.normSq z : ℂ) := by
  have hw : (z - 1) * (starRingEnd ℂ) (z - 1) = 2 := by
    rw [Complex.mul_conj, hz]; norm_num
  have h1 : z - 1 ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have h0 : z ≠ 0 := by
    intro h; rw [h] at hz; norm_num at hz
  have hc : (starRingEnd ℂ) z ≠ 0 := by simpa using h0
  have e : z + 1 = (z - 1) * (starRingEnd ℂ) z := by
    rw [map_sub, map_one] at hw
    linear_combination (-1 : ℂ) * hw
  rw [← Complex.mul_conj, e]
  field_simp

/-- On the circle `z = 1 + √2 e^{iθ}`, `|z|² = 3 + 2√2 cos θ`. -/
theorem normSq_circle (θ : ℝ) :
    Complex.normSq (1 + (Real.sqrt 2 : ℂ) * Complex.exp (θ * Complex.I))
      = 3 + 2 * Real.sqrt 2 * Real.cos θ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : 1 + (Real.sqrt 2 : ℂ) * Complex.exp (θ * Complex.I)
      = ((1 + Real.sqrt 2 * Real.cos θ : ℝ) : ℂ) + ((Real.sqrt 2 * Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [e, Complex.normSq_add_mul_I]
  linear_combination (Real.cos θ ^ 2 + Real.sin θ ^ 2) * hs + 2 * Real.sin_sq_add_cos_sq θ

/-- `e^{2πx₁*} = 3 + 2√2`. -/
theorem exp_two_pi_xStar : Real.exp (2 * π * xStar) = 3 + 2 * Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : 2 * π * xStar = π * xStar + π * xStar := by ring
  rw [e, Real.exp_add, exp_pi_xStar]
  linear_combination hs

/-- **The fixed circle is the gap between the tips**: on `z = 1 + √2 e^{iθ}`, `|log |z|²| ≤ 2πx₁*`, that is
`|b| ≤ x₁*`, with the tips at `θ = 0` and `θ = π`. -/
theorem circle_in_gap (θ : ℝ) :
    |Real.log (3 + 2 * Real.sqrt 2 * Real.cos θ)| ≤ 2 * π * xStar := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hlt : 2 * Real.sqrt 2 < 3 := by nlinarith
  have hc1 := Real.cos_le_one θ
  have hc2 := Real.neg_one_le_cos θ
  have hlo : 3 - 2 * Real.sqrt 2 ≤ 3 + 2 * Real.sqrt 2 * Real.cos θ := by nlinarith
  have hhi : 3 + 2 * Real.sqrt 2 * Real.cos θ ≤ 3 + 2 * Real.sqrt 2 := by nlinarith
  have hN : 0 < 3 + 2 * Real.sqrt 2 * Real.cos θ := by linarith
  rw [abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le hN, exp_neg_two_pi_xStar]
    exact hlo
  · rw [Real.log_le_iff_le_exp hN, exp_two_pi_xStar]
    exact hhi

/-- **On the slit, `e^{−2πb}` is a temperature difference**: at `z = 1 − 2^{D/4}`,
`1/unif(z) = 3 − (2^{D/4} + 2^{1 − D/4})`; the ends `2^{D/4} = 1, 2` are excluded (there `b = ∞`). -/
theorem inv_unif_temp {D : ℝ} (h1 : (2:ℝ) ^ (D / 4) ≠ 1) (h2 : (2:ℝ) ^ (D / 4) ≠ 2) :
    (unif (1 - (2:ℝ) ^ (D / 4)))⁻¹ = 3 - ((2:ℝ) ^ (D / 4) + (2:ℝ) ^ (1 - D / 4)) := by
  have hpos : 0 < (2:ℝ) ^ (D / 4) := Real.rpow_pos_of_pos (by norm_num) _
  rw [Real.rpow_sub (by norm_num), Real.rpow_one]
  generalize (2:ℝ) ^ (D / 4) = u at *
  have a1 : 1 - u ≠ 0 := fun h => h1 (by linarith)
  have a2 : 1 - u + 1 ≠ 0 := fun h => h2 (by linarith)
  unfold unif
  rw [inv_div, show 1 - u - 1 = -u by ring]
  field_simp
  ring

/-! ## Section 4 — the quarter-turn, the momentum, and the spectral curve

In the half-plane of (4.11) the Fourier transform is the quarter-turn `R(z) = (1 + z)/(1 − z)`.  It is minus the fold;
`z ↦ −z` exchanges position and momentum (`e^{2πp(z)} = e^{2πb(−z)}`); and the curve (4.13),
`cosh 2πp + cosh 2πb = 2`, is an identity of the uniformization. -/

/-- The quarter-turn `R(z) = (1 + z)/(1 − z)` (section 4.4). -/
noncomputable def quarterTurn (z : ℝ) : ℝ := (1 + z) / (1 - z)

/-- **The Fourier quarter-turn is minus the fold.** -/
theorem quarterTurn_eq_neg_fold {z : ℝ} (h1 : z ≠ 1) : quarterTurn z = -foldMap z := by
  unfold quarterTurn foldMap
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have a2 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  rw [eq_neg_iff_add_eq_zero, div_add_div _ _ a2 a1, div_eq_zero_iff]
  left
  ring

/-- `R² = −1/z`: twice the quarter-turn is the change of sign of the square root. -/
theorem quarterTurn_sq {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) : quarterTurn (quarterTurn z) = -(1 / z) := by
  unfold quarterTurn
  have a2 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have e1 : 1 + (1 + z) / (1 - z) = 2 / (1 - z) := by field_simp; ring
  have e2 : 1 - (1 + z) / (1 - z) = -(2 * z) / (1 - z) := by field_simp; ring
  rw [e1, e2]
  field_simp

/-- The quarter-turn fixes `z = i`, the point `b = p = 0`: the BTZ threshold, `τ = i`. -/
theorem quarterTurnC_I : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
  have h : (1 - Complex.I) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [div_eq_iff h]
  linear_combination Complex.I_sq

/-- **At the BTZ threshold `e^{2πb} = 1`**: the uniformizing variable at `z = i`. -/
theorem unifC_I : (Complex.I - 1) / (Complex.I * (Complex.I + 1)) = 1 := by
  have h : Complex.I * (Complex.I + 1) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
  rw [div_eq_iff h]
  linear_combination (-1 : ℂ) * Complex.I_sq

/-- **The BTZ threshold is the prime above 2**: `z = i` is `α = z − 1 = −1 + i`, on the fixed circle `|α|² = 2`,
and `(−1 + i)(−1 − i) = 2`. -/
theorem btz_gaussian_prime :
    Complex.normSq (Complex.I - 1) = 2 ∧ (-1 + Complex.I) * (-1 - Complex.I) = 2 := by
  constructor
  · rw [Complex.normSq_apply]; simp; norm_num
  · linear_combination (-1 : ℂ) * Complex.I_sq

/-- **The vacuum**: at `z = √2 − 1`, `e^{2πb} = −1`, that is `b = ±i/2`. -/
theorem unif_vacuum : unif (Real.sqrt 2 - 1) = -1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  unfold unif
  rw [div_eq_iff (mul_ne_zero (by linarith) (by linarith))]
  linear_combination hs

/-- The vacuum is the image of the tip under `z ↦ 1/z`: `(1 + √2)⁻¹ = √2 − 1`. -/
theorem vacuum_inv_tip : (1 + Real.sqrt 2)⁻¹ = Real.sqrt 2 - 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  exact inv_eq_of_mul_eq_one_right (by linear_combination hs)

/-- **`z ↦ −z` exchanges position and momentum**: `e^{2πb(−z)} = −(z + 1)/(z(z − 1))`, which is `e^{2πp(z)}` of (4.11). -/
theorem unif_neg {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) : unif (-z) = -((z + 1) / (z * (z - 1))) := by
  unfold unif
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have a2 : -z + 1 ≠ 0 := by
    intro h; apply a1; linarith
  field_simp
  ring

/-- **`b ∘ R = −p`** in exponential form: `e^{2πb(Rz)} · e^{2πp(z)} = 1`. -/
theorem unif_quarterTurn {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hm1 : z ≠ -1) :
    unif (quarterTurn z) * unif (-z) = 1 := by
  rw [unif_neg h0 h1]
  unfold unif quarterTurn
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have a2 : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have a3 : z + 1 ≠ 0 := fun h => hm1 (by linarith)
  have a4 : 1 + z ≠ 0 := fun h => hm1 (by linarith)
  have e1 : (1 + z) / (1 - z) - 1 = 2 * z / (1 - z) := by field_simp; ring
  have e2 : (1 + z) / (1 - z) + 1 = 2 / (1 - z) := by field_simp; ring
  rw [e1, e2]
  field_simp
  ring

/-- **The spectral curve (4.13), `cosh 2πp + cosh 2πb = 2`, is an identity of the uniformization**: with
`u = e^{2πb(z)}` and `v = e^{2πp(z)} = e^{2πb(−z)}`, `(u + 1/u)/2 + (v + 1/v)/2 = 2`. -/
theorem spectral_curve {z : ℝ} (h0 : z ≠ 0) (h1 : z ≠ 1) (hm1 : z ≠ -1) :
    (unif z + (unif z)⁻¹) / 2 + (unif (-z) + (unif (-z))⁻¹) / 2 = 2 := by
  rw [unif_neg h0 h1]
  unfold unif
  have a1 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have a3 : z + 1 ≠ 0 := fun h => hm1 (by linarith)
  rw [inv_div, inv_neg, inv_div]
  field_simp
  ring

end RH.Bootstrap.Paper

#print axioms RH.Bootstrap.Paper.sinh_pi_xStar
#print axioms RH.Bootstrap.Paper.cosh_pi_xStar
#print axioms RH.Bootstrap.Paper.inv_lamV
#print axioms RH.Bootstrap.Paper.arsinh_one_pos
#print axioms RH.Bootstrap.Paper.arsinh_one_lt_one
#print axioms RH.Bootstrap.Paper.xStar_pos
#print axioms RH.Bootstrap.Paper.lamV_lt_twelve
#print axioms RH.Bootstrap.Paper.six_lt_lamV
#print axioms RH.Bootstrap.Paper.Xi_one
#print axioms RH.Bootstrap.Paper.Xi_inv
#print axioms RH.Bootstrap.Paper.hasDerivAt_Xi_one
#print axioms RH.Bootstrap.Paper.gap_of_feasible
#print axioms RH.Bootstrap.Paper.no_bound_below_threshold
#print axioms RH.Bootstrap.Paper.half_mass
#print axioms RH.Bootstrap.Paper.optimality_of_concentration
#print axioms RH.Bootstrap.Paper.cardy_coeff_nonneg
#print axioms RH.Bootstrap.Paper.cardy_coeff_low
#print axioms RH.Bootstrap.Paper.cardy_v2
#print axioms RH.Bootstrap.Paper.sheetMap_involutive
#print axioms RH.Bootstrap.Paper.tanh_add_half_pi_I
#print axioms RH.Bootstrap.Paper.hasDerivAt_arcsin_mul_arsinh
#print axioms RH.Bootstrap.Paper.key_identity_value
#print axioms RH.Bootstrap.Paper.U_edge_zero
#print axioms RH.Bootstrap.Paper.p_vacuum
#print axioms RH.Bootstrap.Paper.curve_imag_axis
#print axioms RH.Bootstrap.Paper.deficit_integrand_pos
#print axioms RH.Bootstrap.Paper.kappa_lambda_gt_eight
#print axioms RH.Bootstrap.Paper.varpi_inv
#print axioms RH.Bootstrap.Paper.one_sub_varpi
#print axioms RH.Bootstrap.Paper.half_add_varpi
#print axioms RH.Bootstrap.Paper.varpi_cayley
#print axioms RH.Bootstrap.Paper.lemma_B3_arith
#print axioms RH.Bootstrap.Paper.unif_fold
#print axioms RH.Bootstrap.Paper.foldMap_involutive
#print axioms RH.Bootstrap.Paper.foldMap_fixed_iff
#print axioms RH.Bootstrap.Paper.exp_pi_xStar
#print axioms RH.Bootstrap.Paper.exp_neg_two_pi_xStar
#print axioms RH.Bootstrap.Paper.unif_tip
#print axioms RH.Bootstrap.Paper.b_tip
#print axioms RH.Bootstrap.Paper.foldMap_eq_swap
#print axioms RH.Bootstrap.Paper.unif_mul_fold
#print axioms RH.Bootstrap.Paper.inv_unif_hecke
#print axioms RH.Bootstrap.Paper.fold_rpow
#print axioms RH.Bootstrap.Paper.tip_rpow
#print axioms RH.Bootstrap.Paper.unifC_circle
#print axioms RH.Bootstrap.Paper.normSq_circle
#print axioms RH.Bootstrap.Paper.exp_two_pi_xStar
#print axioms RH.Bootstrap.Paper.circle_in_gap
#print axioms RH.Bootstrap.Paper.inv_unif_temp
#print axioms RH.Bootstrap.Paper.quarterTurn_eq_neg_fold
#print axioms RH.Bootstrap.Paper.quarterTurn_sq
#print axioms RH.Bootstrap.Paper.quarterTurnC_I
#print axioms RH.Bootstrap.Paper.unifC_I
#print axioms RH.Bootstrap.Paper.btz_gaussian_prime
#print axioms RH.Bootstrap.Paper.unif_vacuum
#print axioms RH.Bootstrap.Paper.vacuum_inv_tip
#print axioms RH.Bootstrap.Paper.unif_neg
#print axioms RH.Bootstrap.Paper.unif_quarterTurn
#print axioms RH.Bootstrap.Paper.spectral_curve
