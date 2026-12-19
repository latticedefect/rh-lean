import Vendor.Whole.Dec16.WilsonHecke.WilsonHecke
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The one-link Wilson ratios as Bessel ratios: positivity, and the Hecke edge at spin 1

Tom, 2026-12-16: "Prove the open half", "Build it". The open half of Seth Schultz's chain is
`RH.WilsonHecke.WilsonBelowEdge`: `0 < W_k < H_k` for `k ≥ 2` when `r1 β = sech η`. Here: all of `0 < W_k`, and
`W₂ < H₂`; what is left is `W_k < H_k` for `k ≥ 3` (`WilsonBelowEdgeFromThree`, `wilsonBelowEdge_of_fromThree`).

* **The Bessel integrals** `J_n(x) = ∫₀^π e^{x cos θ} cos nθ dθ = π I_n(x)` (`bJ`): differentiation under the integral
  (`hasDerivAt_expIntegral`), the three-term recurrence `x(J_n − J_{n+2}) = 2(n + 1)J_{n+1}` by parts (`bJ_rec`), the
  derivative `J_n' = J_{n+1} + (n/x)J_n` (`hasDerivAt_bJ`), Poisson's form `(2n − 1)!! J_n(x) = xⁿ ∫₀^π e^{x cos θ}
  sin^{2n}θ dθ` (`bJ_poisson`, by induction through the recurrence and one more integration by parts, `bP_ibp`), hence
  `J_n(x) > 0` for `x > 0` (`bJ_pos`).
* **The tree's Wilson ratio is a Bessel ratio** (`decayRatio_eq`): `decayRatio k β = J_{k+1}(2β)/J₁(2β)` for `β > 0`,
  from `χ_k sin θ = sin (k + 1)θ` (`RH.BoostRotation.su2Char_mul_sin`) and the recurrence; so `0 < W_k`
  (`decayRatio_pos`).
* **The Riccati equation** of `m = J₂/J₁ = r1` (`hasDerivAt_mR`): `m' = 1 − m² − 3m/x`.
* **Spin 1** (`wilson_two_lt_edge`, `sandwich_two`): `W₂ < H₂` is `G = m(4 − m²) − x(1 − m²) > 0` (with `W₂ = 1 − 4m/x`,
  `H₂ = 3m²/(4 − m²)`). `G > 0` on `(0, 1]` from `J₃ < xJ₂/6`, `J₂ < xJ₁/4` (`gW_pos_small`); past it a barrier
  (`pos_of_barrier`): at a zero of `G` the Riccati equation gives `x(1 − m²) G' = m³(1 − m²)(2 + m²) > 0`
  (`gW'_pos_of_zero`), so `G` never reaches zero (`gW_pos`).

For `k ≥ 3` the same barrier, run one spin at a time (`r_n = J_{n+1}/J_n` against `h_n = H_n/H_{n−1}`, with the previous
step bounding `x` at a touching point through `r_n = 1/r_{n−1} − 2n/x`), closes numerically for `n = 2..40` and
`η ∈ [10⁻³, 10²]` with relative margin at least 0.2, but its last inequality, a sum of eleven `sinh`s in `η` with
coefficients polynomial in `n`, vanishes to order `η⁹` and is not proved here (notes
`intake/raw/plans_2026-12-16/wilson_bessel/`).

Mathlib only past the tree's `RH.BoostRotation`, `RH.ClassGaugeBridge`, `RH.HeckeAngleLaw`, `RH.WilsonHecke`; rh-lean's
pin.
-/

set_option autoImplicit false

namespace RH.WilsonBessel

open Real RH.BoostRotation RH.ClassGaugeBridge RH.HeckeAngleLaw RH.WilsonHecke intervalIntegral Set Filter Topology

/-! ## The Bessel integrals -/

/-- **`π I_n(x)`** as the tree has it: `∫₀^π e^{x cos θ} cos nθ dθ`. -/
noncomputable def bJ (n : ℕ) (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, exp (x * cos θ) * cos ((n : ℝ) * θ)

/-- **Poisson's integral** `∫₀^π e^{x cos θ} sin^{2n} θ dθ`, positive at every `x`. -/
noncomputable def bP (n : ℕ) (x : ℝ) : ℝ := ∫ θ in (0 : ℝ)..π, exp (x * cos θ) * sin θ ^ (2 * n)

private theorem ii {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f MeasureTheory.volume 0 π :=
  hf.intervalIntegrable _ _

/-- **Differentiation under the integral**: `d/dx ∫ e^{x cos θ} g = ∫ cos θ · e^{x cos θ} g`. -/
theorem hasDerivAt_expIntegral {g : ℝ → ℝ} (hg : Continuous g) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ θ in (0 : ℝ)..π, exp (x * cos θ) * g θ)
      (∫ θ in (0 : ℝ)..π, cos θ * (exp (x₀ * cos θ) * g θ)) x₀ := by
  have hbound : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0 : ℝ) π → ∀ x ∈ Metric.ball x₀ 1,
      ‖cos θ * (exp (x * cos θ) * g θ)‖ ≤ exp (|x₀| + 1) * |g θ| := by
    refine Eventually.of_forall (fun θ _ x hx => ?_)
    rw [Metric.mem_ball, Real.dist_eq] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
    have h1 : |cos θ| ≤ 1 := abs_cos_le_one θ
    have h3 : |x * cos θ| ≤ |x| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h1
    have h4 : |x| ≤ |x₀| + 1 := by have := abs_sub_abs_le_abs_sub x x₀; linarith
    have h2 : exp (x * cos θ) ≤ exp (|x₀| + 1) := exp_le_exp.2 (by linarith [le_abs_self (x * cos θ)])
    calc |cos θ| * (exp (x * cos θ) * |g θ|) ≤ 1 * (exp (|x₀| + 1) * |g θ|) := by
          gcongr
      _ = exp (|x₀| + 1) * |g θ| := one_mul _
  have hdiff : ∀ᵐ θ ∂MeasureTheory.volume, θ ∈ Set.uIoc (0 : ℝ) π → ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun x => exp (x * cos θ) * g θ) (cos θ * (exp (x * cos θ) * g θ)) x := by
    refine Eventually.of_forall (fun θ _ x _ => ?_)
    have h := (((hasDerivAt_id x).mul_const (cos θ)).exp).mul_const (g θ)
    simp only [id] at h
    refine h.congr_deriv ?_
    ring
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := 0) (b := π)
    (F := fun x θ => exp (x * cos θ) * g θ) (F' := fun x θ => cos θ * (exp (x * cos θ) * g θ))
    (x₀ := x₀) (bound := fun θ => exp (|x₀| + 1) * |g θ|) (Metric.ball_mem_nhds x₀ one_pos)
    (Eventually.of_forall (fun x => (Continuous.aestronglyMeasurable (by fun_prop))))
    (ii (by fun_prop)) (Continuous.aestronglyMeasurable (by fun_prop)) hbound (ii (by fun_prop)) hdiff
  exact key.2

/-- **The three-term recurrence** (by parts): `x (J_n − J_{n+2}) = 2(n + 1) J_{n+1}`. -/
theorem bJ_rec (n : ℕ) (x : ℝ) : x * (bJ n x - bJ (n + 2) x) = 2 * ((n : ℝ) + 1) * bJ (n + 1) x := by
  have hF : ∀ θ, HasDerivAt (fun θ => sin (((n + 1 : ℕ) : ℝ) * θ) * exp (x * cos θ))
      (((n : ℝ) + 1) * (exp (x * cos θ) * cos (((n + 1 : ℕ) : ℝ) * θ)) -
        x / 2 * (exp (x * cos θ) * cos ((n : ℝ) * θ) - exp (x * cos θ) * cos (((n + 2 : ℕ) : ℝ) * θ))) θ := by
    intro θ
    have h1 := ((hasDerivAt_id θ).const_mul (((n + 1 : ℕ) : ℝ))).sin
    have h2 := ((hasDerivAt_cos θ).const_mul x).exp
    have e1 : cos ((n : ℝ) * θ) = cos (((n + 1 : ℕ) : ℝ) * θ) * cos θ + sin (((n + 1 : ℕ) : ℝ) * θ) * sin θ := by
      rw [← cos_sub]; congr 1; push_cast; ring
    have e2 : cos (((n + 2 : ℕ) : ℝ) * θ) =
        cos (((n + 1 : ℕ) : ℝ) * θ) * cos θ - sin (((n + 1 : ℕ) : ℝ) * θ) * sin θ := by
      rw [← cos_add]; congr 1; push_cast; ring
    refine (h1.mul h2).congr_deriv ?_
    simp only [id]
    rw [e1, e2]
    push_cast
    ring
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun θ _ => hF θ) (ii (by fun_prop))
  have hs : sin (((n + 1 : ℕ) : ℝ) * π) = 0 := sin_nat_mul_pi (n + 1)
  rw [hs, mul_zero, zero_mul, sin_zero, zero_mul, sub_self] at h
  rw [integral_sub (ii (by fun_prop)) (ii (by fun_prop)), integral_const_mul, integral_const_mul,
    integral_sub (ii (by fun_prop)) (ii (by fun_prop))] at h
  unfold bJ
  linarith

/-- The derivative of `J₀` is `J₁`. -/
theorem hasDerivAt_bJ_zero (x : ℝ) : HasDerivAt (bJ 0) (bJ 1 x) x := by
  have h := hasDerivAt_expIntegral (g := fun θ => cos (((0 : ℕ) : ℝ) * θ)) (by fun_prop) x
  refine h.congr_deriv ?_
  unfold bJ
  congr 1; ext θ
  simp
  ring

/-- The derivative of `J_{n+1}` is `(J_n + J_{n+2})/2`. -/
theorem hasDerivAt_bJ_succ (n : ℕ) (x : ℝ) : HasDerivAt (bJ (n + 1)) ((bJ n x + bJ (n + 2) x) / 2) x := by
  have h := hasDerivAt_expIntegral (g := fun θ => cos (((n + 1 : ℕ) : ℝ) * θ)) (by fun_prop) x
  refine h.congr_deriv ?_
  unfold bJ
  rw [← integral_add (ii (by fun_prop)) (ii (by fun_prop)), ← integral_div]
  congr 1; ext θ
  have e1 : cos ((n : ℝ) * θ) = cos (((n + 1 : ℕ) : ℝ) * θ) * cos θ + sin (((n + 1 : ℕ) : ℝ) * θ) * sin θ := by
    rw [← cos_sub]; congr 1; push_cast; ring
  have e2 : cos (((n + 2 : ℕ) : ℝ) * θ) =
      cos (((n + 1 : ℕ) : ℝ) * θ) * cos θ - sin (((n + 1 : ℕ) : ℝ) * θ) * sin θ := by
    rw [← cos_add]; congr 1; push_cast; ring
  rw [e1, e2]; ring

/-- **The derivative in one form for every `n`**: `J_n' = J_{n+1} + (n/x) J_n`, `x ≠ 0`. -/
theorem hasDerivAt_bJ (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (bJ n) (bJ (n + 1) x + (n : ℝ) / x * bJ n x) x := by
  cases n with
  | zero => simpa using hasDerivAt_bJ_zero x
  | succ m =>
    refine (hasDerivAt_bJ_succ m x).congr_deriv ?_
    have hr := bJ_rec m x
    push_cast
    field_simp
    linear_combination hr

/-- `J_{n+1}(0) = 0`. -/
theorem bJ_succ_zero (n : ℕ) : bJ (n + 1) 0 = 0 := by
  have h := bJ_rec n 0
  have : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  nlinarith [h]

/-! ## Positivity through Poisson's form -/

/-- `(2n − 1)!!`. -/
noncomputable def dfac : ℕ → ℝ
  | 0 => 1
  | n + 1 => dfac n * (2 * n + 1)

theorem dfac_pos (n : ℕ) : 0 < dfac n := by
  induction n with
  | zero => simp [dfac]
  | succ n ih => simp only [dfac]; positivity

theorem hasDerivAt_bP (n : ℕ) (x : ℝ) :
    HasDerivAt (bP n) (∫ θ in (0 : ℝ)..π, cos θ * (exp (x * cos θ) * sin θ ^ (2 * n))) x :=
  hasDerivAt_expIntegral (g := fun θ => sin θ ^ (2 * n)) (by fun_prop) x

/-- **Poisson's form by parts**: `(2n + 1) ∫ cos θ e^{x cos θ} sin^{2n} θ = x P_{n+1}`. -/
theorem bP_ibp (n : ℕ) (x : ℝ) :
    (2 * (n : ℝ) + 1) * (∫ θ in (0 : ℝ)..π, cos θ * (exp (x * cos θ) * sin θ ^ (2 * n))) = x * bP (n + 1) x := by
  have hF : ∀ θ, HasDerivAt (fun θ => sin θ ^ (2 * n + 1) * exp (x * cos θ))
      ((2 * (n : ℝ) + 1) * (cos θ * (exp (x * cos θ) * sin θ ^ (2 * n))) -
        x * (exp (x * cos θ) * sin θ ^ (2 * (n + 1)))) θ := by
    intro θ
    have h1 := (hasDerivAt_sin θ).pow (2 * n + 1)
    have h2 := ((hasDerivAt_cos θ).const_mul x).exp
    refine (h1.mul h2).congr_deriv ?_
    rw [Nat.add_sub_cancel, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ, pow_succ]
    simp only [Pi.pow_apply, Pi.mul_apply]
    push_cast
    ring
  have h := integral_eq_sub_of_hasDerivAt (a := 0) (b := π) (fun θ _ => hF θ) (ii (by fun_prop))
  rw [sin_pi, sin_zero, zero_pow (by omega), zero_mul, zero_mul, sub_self] at h
  rw [integral_sub (ii (by fun_prop)) (ii (by fun_prop)), integral_const_mul, integral_const_mul] at h
  unfold bP
  linarith

/-- **Poisson's form**: `(2n − 1)!! · J_n(x) = xⁿ P_n(x)`. -/
theorem bJ_poisson (n : ℕ) (x : ℝ) : bJ n x * dfac n = x ^ n * bP n x := by
  induction n generalizing x with
  | zero =>
    simp only [dfac, mul_one, pow_zero, one_mul]
    unfold bJ bP
    congr 1; ext θ; simp
  | succ n ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · rw [bJ_succ_zero]; simp
    have hfun : (fun y => bJ n y * dfac n) = fun y => y ^ n * bP n y := funext ih
    have d1 : HasDerivAt (fun y => bJ n y * dfac n) ((bJ (n + 1) x + (n : ℝ) / x * bJ n x) * dfac n) x :=
      (hasDerivAt_bJ n hx).mul_const _
    have d2 : HasDerivAt (fun y => y ^ n * bP n y)
        ((n : ℝ) * x ^ (n - 1) * bP n x +
          x ^ n * ∫ θ in (0 : ℝ)..π, cos θ * (exp (x * cos θ) * sin θ ^ (2 * n))) x :=
      (hasDerivAt_pow n x).mul (hasDerivAt_bP n x)
    rw [hfun] at d1
    have heq := d1.unique d2
    have hibp := bP_ibp n x
    have hih := ih x
    have hterm : (n : ℝ) / x * bJ n x * dfac n = (n : ℝ) * x ^ (n - 1) * bP n x := by
      rw [mul_assoc, hih]
      cases n with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        field_simp
        ring
    have h2n : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
    simp only [dfac]
    have : bJ (n + 1) x * dfac n * (2 * (n : ℝ) + 1) =
        x ^ n * ((2 * (n : ℝ) + 1) * ∫ θ in (0 : ℝ)..π, cos θ * (exp (x * cos θ) * sin θ ^ (2 * n))) := by
      have := heq
      rw [add_mul, hterm] at this
      linear_combination (2 * (n : ℝ) + 1) * this
    rw [hibp] at this
    rw [pow_succ]
    linear_combination this

theorem bP_pos (n : ℕ) (x : ℝ) : 0 < bP n x :=
  intervalIntegral_pos_of_pos_on (ii (by fun_prop))
    (fun θ hθ => mul_pos (exp_pos _) (pow_pos (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2) _)) pi_pos

/-- **`I_n(x) > 0` for `x > 0`.** -/
theorem bJ_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < bJ n x := by
  have h := bJ_poisson n x
  have hd := dfac_pos n
  have : 0 < x ^ n * bP n x := mul_pos (pow_pos hx n) (bP_pos n x)
  nlinarith

/-! ## The tree's Wilson ratios are Bessel ratios -/

theorem classMoment_eq (k : ℕ) (β : ℝ) :
    classMoment k β = (bJ k (2 * β) - bJ (k + 2) (2 * β)) / 2 := by
  unfold classMoment classWeight bJ
  rw [← integral_sub (ii (by fun_prop)) (ii (by fun_prop)), ← integral_div]
  congr 1; ext θ
  have hs := su2Char_mul_sin θ k
  have e1 : cos ((k : ℝ) * θ) = cos (((k : ℝ) + 1) * θ) * cos θ + sin (((k : ℝ) + 1) * θ) * sin θ := by
    rw [← cos_sub]; congr 1; ring
  have e2 : cos (((k + 2 : ℕ) : ℝ) * θ) = cos (((k : ℝ) + 1) * θ) * cos θ - sin (((k : ℝ) + 1) * θ) * sin θ := by
    rw [← cos_add]; congr 1; push_cast; ring
  calc su2Char k θ * (exp (2 * β * cos θ) * sin θ ^ 2)
      = exp (2 * β * cos θ) * (su2Char k θ * sin θ) * sin θ := by ring
    _ = _ := by rw [hs, e1, e2]; ring

theorem classZ_eq (β : ℝ) : classZ β = (bJ 0 (2 * β) - bJ 2 (2 * β)) / 2 := by
  have : classZ β = classMoment 0 β := by
    unfold classZ classMoment; congr 1; ext θ; rw [su2Char_zero, one_mul]
  rw [this, classMoment_eq]

/-- **The tree's spin-`k/2` Wilson ratio is `I_{k+1}(2β)/I₁(2β)`.** -/
theorem decayRatio_eq (k : ℕ) {β : ℝ} (hβ : 0 < β) :
    decayRatio k β = bJ (k + 1) (2 * β) / bJ 1 (2 * β) := by
  have hx : 0 < 2 * β := by positivity
  set x := 2 * β with hxdef
  have rk := bJ_rec k x
  have r0 := bJ_rec 0 x
  have h1 := bJ_pos 1 hx
  push_cast at r0
  unfold decayRatio
  rw [classMoment_eq, classZ_eq, ← hxdef]
  have hden : (0 : ℝ) < ((k : ℝ) + 1) * ((bJ 0 x - bJ 2 x) / 2) := by
    have : bJ 0 x - bJ 2 x = 2 * bJ 1 x / x := by field_simp; linarith
    rw [this]; positivity
  rw [div_eq_div_iff hden.ne' h1.ne']
  have key : x * ((bJ k x - bJ (k + 2) x) / 2 * bJ 1 x -
      bJ (k + 1) x * (((k : ℝ) + 1) * ((bJ 0 x - bJ 2 x) / 2))) = 0 := by
    linear_combination (bJ 1 x / 2) * rk - (((k : ℝ) + 1) * bJ (k + 1) x / 2) * r0
  have := (mul_eq_zero.1 key).resolve_left hx.ne'
  linarith

/-- **The open half's first part: `0 < W_k` at every positive coupling.** -/
theorem decayRatio_pos (k : ℕ) {β : ℝ} (hβ : 0 < β) : 0 < decayRatio k β := by
  rw [decayRatio_eq k hβ]
  exact div_pos (bJ_pos _ (by positivity)) (bJ_pos _ (by positivity))

/-! ## A barrier -/

/-- **A barrier**: if `g a > 0` and `g' > 0` at every zero of `g` on `[a, b]`, then `g b > 0`. -/
theorem pos_of_barrier {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt g (g' x) x) (ha : 0 < g a)
    (hz : ∀ x ∈ Icc a b, g x = 0 → 0 < g' x) : 0 < g b := by
  by_contra hb
  push Not at hb
  have hcont : ContinuousOn g (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  set S := Icc a b ∩ g ⁻¹' Iic 0 with hSdef
  have hSc : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hSne : S.Nonempty := ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hSb : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
  set x0 := sInf S
  have hx0 : x0 ∈ S := hSc.csInf_mem hSne hSb
  have hax0 : a < x0 := by
    rcases eq_or_lt_of_le hx0.1.1 with h | h
    · exfalso; have := hx0.2; rw [← h] at this; simp only [mem_preimage, mem_Iic] at this; linarith
    · exact h
  have hpos : ∀ y ∈ Ioo a x0, 0 < g y := by
    intro y hy
    by_contra hy'
    push Not at hy'
    have : y ∈ S := ⟨⟨hy.1.le, (hy.2.le.trans hx0.1.2)⟩, hy'⟩
    have := csInf_le hSb this
    linarith [hy.2]
  have hev : ∀ᶠ y in 𝓝[<] x0, y ∈ Ioo a x0 := Ioo_mem_nhdsLT hax0
  have hdx0 := hd x0 hx0.1
  have hg0 : g x0 = 0 := by
    have hle : g x0 ≤ 0 := hx0.2
    have hge : 0 ≤ g x0 :=
      ge_of_tendsto (hdx0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (hev.mono fun y hy => (hpos y hy).le)
    linarith
  have hd0 := hz x0 hx0.1 hg0
  have hsl : Tendsto (slope g x0) (𝓝[<] x0) (𝓝 (g' x0)) :=
    (hasDerivAt_iff_tendsto_slope.1 hdx0).mono_left (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
  have hev2 : ∀ᶠ y in 𝓝[<] x0, 0 < slope g x0 y := hsl.eventually (lt_mem_nhds hd0)
  have hev3 : ∀ᶠ y in 𝓝[<] x0, y < x0 := self_mem_nhdsWithin
  obtain ⟨y, hy1, hy2, hy3⟩ := (hev.and (hev2.and hev3)).exists
  rw [slope_def_field, hg0, sub_zero] at hy2
  have hneg : y - x0 < 0 := by linarith
  have := hpos y hy1
  have : g y / (y - x0) < 0 := div_neg_of_pos_of_neg this hneg
  linarith

/-! ## Spin 1: `W₂ < H₂` -/

/-- The spin-½ ratio as a function of `x = 2β`: `I₂(x)/I₁(x)`. -/
noncomputable def mR (x : ℝ) : ℝ := bJ 2 x / bJ 1 x

theorem r1_eq_mR {β : ℝ} (hβ : 0 < β) : r1 β = mR (2 * β) := by
  unfold r1 mR; rw [decayRatio_eq 1 hβ]

theorem mR_pos {x : ℝ} (hx : 0 < x) : 0 < mR x := div_pos (bJ_pos 2 hx) (bJ_pos 1 hx)

theorem mR_lt_one {x : ℝ} (hx : 0 < x) : mR x < 1 := by
  have h := r1_lt_one (x / 2)
  rwa [r1_eq_mR (half_pos hx), show 2 * (x / 2) = x by ring] at h

/-- **The Riccati equation of the spin-½ ratio**: `m' = 1 − m² − 3m/x`. -/
theorem hasDerivAt_mR {x : ℝ} (hx : 0 < x) :
    HasDerivAt mR (1 - mR x ^ 2 - 3 * mR x / x) x := by
  have h1 := bJ_pos 1 hx
  have r1 := bJ_rec 1 x
  have d := (hasDerivAt_bJ 2 hx.ne').div (hasDerivAt_bJ 1 hx.ne') h1.ne'
  refine d.congr_deriv ?_
  unfold mR
  push_cast at r1 ⊢
  field_simp
  linear_combination (-(bJ 1 x)) * r1

/-- `G(x) = m(4 − m²) − x(1 − m²)`; `W₂ < H₂` is `G > 0`. -/
noncomputable def gW (x : ℝ) : ℝ := mR x * (4 - mR x ^ 2) - x * (1 - mR x ^ 2)

noncomputable def gW' (x : ℝ) : ℝ :=
  (1 - mR x ^ 2 - 3 * mR x / x) * (4 - 3 * mR x ^ 2) - (1 - mR x ^ 2) +
    2 * x * mR x * (1 - mR x ^ 2 - 3 * mR x / x)

theorem hasDerivAt_gW {x : ℝ} (hx : 0 < x) : HasDerivAt gW (gW' x) x := by
  have hm := hasDerivAt_mR hx
  have h := (hm.mul ((hasDerivAt_const x (4 : ℝ)).sub (hm.pow 2))).sub
    ((hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub (hm.pow 2)))
  refine h.congr_deriv ?_
  unfold gW'
  simp only [id, Pi.sub_apply, Pi.pow_apply]
  push_cast
  field_simp
  ring

/-- **At a zero of `G` its derivative is `m³(2 + m²)/x > 0`.** -/
theorem gW'_pos_of_zero {x : ℝ} (hx : 0 < x) (hz : gW x = 0) : 0 < gW' x := by
  have hm0 := mR_pos hx
  have hm1 := mR_lt_one hx
  set M := mR x with hM
  set Mp := 1 - M ^ 2 - 3 * M / x with hMp
  have hxMp : x * Mp = x * (1 - M ^ 2) - 3 * M := by rw [hMp]; field_simp
  have hz' : M * (4 - M ^ 2) - x * (1 - M ^ 2) = 0 := hz
  have hG : gW' x = Mp * (4 - 3 * M ^ 2) - (1 - M ^ 2) + 2 * x * M * Mp := rfl
  have key : x * (1 - M ^ 2) * gW' x = M ^ 3 * (1 - M ^ 2) * (2 + M ^ 2) := by
    rw [hG]
    linear_combination (1 - M ^ 2) * (4 - 3 * M ^ 2 + 2 * x * M) * hxMp +
      (M - 1) * (M + 1) * (-M ^ 2 + 2 * M * x + 3) * hz'
  have hA : 0 < x * (1 - M ^ 2) := by nlinarith
  have hB : 0 < M ^ 3 * (1 - M ^ 2) * (2 + M ^ 2) := by
    have : 0 < 1 - M ^ 2 := by nlinarith
    positivity
  by_contra hneg
  push Not at hneg
  nlinarith

/-- **The start**: `G > 0` on `(0, 1]`, from `J₃ < x J₂/6`, `J₂ < x J₁/4` and the recurrences. -/
theorem gW_pos_small {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < gW x := by
  have ha := bJ_pos 1 hx0
  have e : gW x = (bJ 2 x * (4 * bJ 1 x ^ 2 - bJ 2 x ^ 2) - x * bJ 1 x * (bJ 1 x ^ 2 - bJ 2 x ^ 2)) / bJ 1 x ^ 3 := by
    unfold gW mR; field_simp
  have hb := bJ_pos 2 hx0
  have hc := bJ_pos 3 hx0
  have hd := bJ_pos 4 hx0
  have r1 := bJ_rec 1 x
  have r2 := bJ_rec 2 x
  push_cast at r1 r2
  set a := bJ 1 x; set b := bJ 2 x; set c := bJ 3 x; set d := bJ 4 x
  -- 4b = x(a − c), 6c = x(b − d)
  have hb_lt : 4 * b < x * a := by nlinarith
  have hc_lt : 6 * c < x * b := by nlinarith
  have hb_gt : 6 * x * a < b * (24 + x ^ 2) := by nlinarith
  have h3 : 0 < (x * a - b) * (24 + x ^ 2) - 6 * x * a := by nlinarith
  have hprod : 0 < (b * (24 + x ^ 2) - 6 * x * a) * ((x * a - b) * (24 + x ^ 2) - 6 * x * a) :=
    mul_pos (by linarith) h3
  -- b(xa − b) > 6x²a²(18 + x²)/(24 + x²)² ≥ x²a²/6
  have hq : x ^ 2 * a ^ 2 / 6 < b * (x * a - b) := by
    have e : (b * (24 + x ^ 2) - 6 * x * a) * ((x * a - b) * (24 + x ^ 2) - 6 * x * a) =
        (24 + x ^ 2) ^ 2 * (b * (x * a - b)) - 6 * x ^ 2 * a ^ 2 * (18 + x ^ 2) := by ring
    rw [e] at hprod
    have hx2 : x ^ 2 ≤ 1 := by nlinarith
    have : x ^ 2 * a ^ 2 * (24 + x ^ 2) ^ 2 ≤ 36 * x ^ 2 * a ^ 2 * (18 + x ^ 2) := by
      have : (24 + x ^ 2) ^ 2 ≤ 36 * (18 + x ^ 2) := by nlinarith
      have hxa : 0 ≤ x ^ 2 * a ^ 2 := by positivity
      nlinarith
    have h24 : 0 < (24 + x ^ 2) ^ 2 := by positivity
    rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)]
    nlinarith
  -- a³ G = −x a² c + b²(xa − b) > b (b(xa − b) − x²a²/6) > 0
  have hnum : 0 < b * (4 * a ^ 2 - b ^ 2) - x * a * (a ^ 2 - b ^ 2) := by
    have e : b * (4 * a ^ 2 - b ^ 2) - x * a * (a ^ 2 - b ^ 2) = -(x * a ^ 2 * c) + b ^ 2 * (x * a - b) := by
      have : 4 * b = x * a - x * c := by linarith
      nlinarith
    rw [e]
    have : x * a ^ 2 * c < x * a ^ 2 * (x * b / 6) := by
      have : c < x * b / 6 := by linarith
      have : 0 < x * a ^ 2 := by positivity
      nlinarith
    nlinarith
  rw [e]
  positivity

/-- **`G > 0` at every `x > 0`**: the start on `(0, 1]`, then the barrier. -/
theorem gW_pos {x : ℝ} (hx : 0 < x) : 0 < gW x := by
  rcases le_or_gt x 1 with h | h
  · exact gW_pos_small hx h
  · exact pos_of_barrier h.le (fun y hy => hasDerivAt_gW (by linarith [hy.1]))
      (gW_pos_small one_pos le_rfl) (fun y hy hz => gW'_pos_of_zero (by linarith [hy.1]) hz)

theorem boostChar_two (η : ℝ) : boostChar 2 η = 4 * cosh η ^ 2 - 1 := by
  rw [boostChar_succ_succ, boostChar_one, boostChar_zero]; ring

/-- **The open half at spin 1**: if `r1 β = sech η`, `β, η > 0`, then `W₂ < H₂`. -/
theorem wilson_two_lt_edge {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hr : r1 β = 1 / cosh η) :
    decayRatio 2 β < heckeEdge 2 η := by
  have hx : 0 < 2 * β := by positivity
  set x := 2 * β with hxdef
  have hc1 : 1 < cosh η := one_lt_cosh.2 hη.ne'
  set c := cosh η with hcdef
  have hM : mR x = 1 / c := by rw [← r1_eq_mR hβ, hr]
  have hG := gW_pos hx
  unfold gW at hG
  rw [hM] at hG
  have ha := bJ_pos 1 hx
  have r1 := bJ_rec 1 x
  push_cast at r1
  have hW : decayRatio 2 β = 1 - 4 / (c * x) := by
    rw [decayRatio_eq 2 hβ, ← hxdef]
    have hm : bJ 2 x / bJ 1 x = 1 / c := hM
    have h3 : bJ 3 x = bJ 1 x - 4 * bJ 2 x / x := by field_simp; linarith
    calc bJ (2 + 1) x / bJ 1 x = 1 - 4 * (bJ 2 x / bJ 1 x) / x := by
          rw [show 2 + 1 = 3 from rfl, h3]; field_simp
      _ = 1 - 4 / (c * x) := by rw [hm]; field_simp
  rw [hW]
  unfold heckeEdge
  rw [boostChar_two, ← hcdef]
  have hc0 : 0 < c := by linarith
  have key : x * c * (c ^ 2 - 1) < 4 * c ^ 2 - 1 := by
    have h3 : 0 < c ^ 3 := by positivity
    have : 0 < (1 / c * (4 - (1 / c) ^ 2) - x * (1 - (1 / c) ^ 2)) * c ^ 3 := mul_pos hG h3
    have e : (1 / c * (4 - (1 / c) ^ 2) - x * (1 - (1 / c) ^ 2)) * c ^ 3 = 4 * c ^ 2 - 1 - x * c * (c ^ 2 - 1) := by
      field_simp
    linarith
  have hd : 0 < 4 * c ^ 2 - 1 := by nlinarith
  rw [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, sub_lt_iff_lt_add, div_add_div _ _ hd.ne' (by positivity),
    lt_div_iff₀ (by positivity)]
  nlinarith

/-- **The chain at spin 1**: `0 < W₂ < H₂ < W₁²`. -/
theorem sandwich_two {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hr : r1 β = 1 / cosh η) :
    0 < decayRatio 2 β ∧ decayRatio 2 β < heckeEdge 2 η ∧ heckeEdge 2 η < decayRatio 1 β ^ 2 :=
  ⟨decayRatio_pos 2 hβ, wilson_two_lt_edge hβ hη hr, edge_lt_decayRatio_one_pow hη hr le_rfl⟩

/-! ## What is left of the open half -/

/-- **From spin 3/2 on**: `W_k < H_k` for `k ≥ 3`, at every coupling matched at spin ½. -/
def WilsonBelowEdgeFromThree : Prop :=
  ∀ β η : ℝ, 0 < β → 0 < η → r1 β = 1 / cosh η → ∀ k : ℕ, 3 ≤ k → decayRatio k β < heckeEdge k η

/-- **The open half reduces to `k ≥ 3`**: positivity and spin 1 are proved here. -/
theorem wilsonBelowEdge_of_fromThree (h : WilsonBelowEdgeFromThree) : WilsonBelowEdge := by
  intro β η hβ hη hr k hk
  refine ⟨decayRatio_pos k hβ, ?_⟩
  rcases (show k = 2 ∨ 3 ≤ k by omega) with rfl | h3
  · exact wilson_two_lt_edge hβ hη hr
  · exact h β η hβ hη hr k h3

end RH.WilsonBessel
