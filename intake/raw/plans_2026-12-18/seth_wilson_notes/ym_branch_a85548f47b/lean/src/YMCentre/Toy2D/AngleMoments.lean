import Mathlib

/-!
# Cosine moments for the 2D toy (`YMCentre/Toy2D/AngleMoments.lean`)

[AUTHOR: Claude (CLAUDE-T10-A) — pending non-author 3-Lens review by Antigravity]
CLAUDE-T10-A-B2. See `DESIGN.md` §2.1. SIGN-ONLY moment recursions (no Bessel functions):
* `M n k = ∫₀^π cos^n θ cos kθ`: `M (n+1) (k+1) = (M n k + M n (k+2))/2`, `M (n+1) 0 = M n 1`;
  hence `M_nonneg`, `M_self_pos`.
* `D n j = ∫₀^π (cos θ + ½)^n (cos jθ − cos (j+1)θ)`: `(c+½) d_j = ½(d_{j-1}+d_j+d_{j+1})`,
  `(c+½) d_0 = ½ d_1`; hence `D_nonneg`.
Calibration: `calib_toy2d_v3.py` checks D, E (exact `Fraction` recursions, n ≤ 30, j ≤ 32).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace YMCentre.Toy2D

open Real intervalIntegral MeasureTheory


/-- Cosine moments `M n k = ∫₀^π cos^n θ cos(kθ) dθ`. -/
def M (n k : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π, Real.cos θ ^ n * Real.cos ((k : ℝ) * θ)

/-- Shifted moments `D n j = ∫₀^π (cos θ + ½)^n (cos jθ − cos (j+1)θ) dθ`. -/
def D (n j : ℕ) : ℝ :=
  ∫ θ in (0 : ℝ)..π, (Real.cos θ + 1 / 2) ^ n *
    (Real.cos ((j : ℝ) * θ) - Real.cos (((j + 1 : ℕ) : ℝ) * θ))

lemma integral_cos_nat_mul (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, Real.cos ((k : ℝ) * θ) = if k = 0 then π else 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [if_neg hk.ne', intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hk',
      integral_cos, mul_zero, Real.sin_zero, Real.sin_nat_mul_pi, sub_self, smul_zero]

lemma iip (f : ℝ → ℝ) (hf : Continuous f) : IntervalIntegrable f volume 0 π :=
  hf.intervalIntegrable _ _

lemma cont_cos_mul (k : ℝ) : Continuous fun θ : ℝ => Real.cos (k * θ) :=
  Real.continuous_cos.comp (continuous_const.mul continuous_id)

lemma iiM (n : ℕ) (k : ℝ) :
    IntervalIntegrable (fun θ : ℝ => Real.cos θ ^ n * Real.cos (k * θ)) volume 0 π :=
  (by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ n * Real.cos (k * θ)).intervalIntegrable _ _

lemma iiH (n : ℕ) (k : ℝ) :
    IntervalIntegrable (fun θ : ℝ => (Real.cos θ + 1 / 2) ^ n * Real.cos (k * θ)) volume 0 π :=
  (by fun_prop : Continuous fun θ : ℝ => (Real.cos θ + 1 / 2) ^ n * Real.cos (k * θ)).intervalIntegrable
    _ _

/-! ## 1. Cosine moments `M` -/

lemma M_zero (k : ℕ) : M 0 k = if k = 0 then π else 0 := by
  simp only [M, pow_zero, one_mul]; exact integral_cos_nat_mul k

/-- `cos θ cos((k+1)θ) = (cos kθ + cos((k+2)θ))/2`. -/
lemma cos_mul_cos_succ (k : ℕ) (θ : ℝ) :
    Real.cos θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      (Real.cos ((k : ℝ) * θ) + Real.cos (((k + 2 : ℕ) : ℝ) * θ)) / 2 := by
  have h1 : Real.cos (((k + 2 : ℕ) : ℝ) * θ) =
      Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ -
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
    rw [← Real.cos_add]; congr 1; push_cast; ring
  have h2 : Real.cos ((k : ℝ) * θ) =
      Real.cos (((k + 1 : ℕ) : ℝ) * θ) * Real.cos θ +
        Real.sin (((k + 1 : ℕ) : ℝ) * θ) * Real.sin θ := by
    rw [← Real.cos_sub]; congr 1; push_cast; ring
  rw [h1, h2]; ring

lemma M_succ_zero (n : ℕ) : M (n + 1) 0 = M n 1 := by
  unfold M; congr 1; ext θ; simp [pow_succ]

lemma M_succ_succ (n k : ℕ) : M (n + 1) (k + 1) = (M n k + M n (k + 2)) / 2 := by
  unfold M
  have h : ∀ θ : ℝ, Real.cos θ ^ (n + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      (Real.cos θ ^ n * Real.cos ((k : ℝ) * θ) +
        Real.cos θ ^ n * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) / 2 := by
    intro θ; rw [pow_succ, mul_assoc, cos_mul_cos_succ]; ring
  simp_rw [h]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add (iiM n k) (iiM n ((k + 2 : ℕ) : ℝ))]

theorem M_nonneg : ∀ n k : ℕ, 0 ≤ M n k := by
  intro n
  induction n with
  | zero => intro k; rw [M_zero]; split_ifs <;> linarith [Real.pi_pos]
  | succ n ih =>
    intro k
    cases k with
    | zero => rw [M_succ_zero]; exact ih 1
    | succ k => rw [M_succ_succ]; linarith [ih k, ih (k + 2)]

theorem M_self_pos : ∀ k : ℕ, 0 < M k k := by
  intro k
  induction k with
  | zero => rw [M_zero, if_pos rfl]; exact Real.pi_pos
  | succ k ih => rw [M_succ_succ]; linarith [M_nonneg k (k + 2)]

/-! ## 2. Shifted moments `D` (via `Mh n k = ∫ (cos θ + ½)^n cos kθ`) -/

/-- `Mh n k = ∫₀^π (cos θ + ½)^n cos(kθ) dθ`. -/
def Mh (n k : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π, (Real.cos θ + 1 / 2) ^ n * Real.cos ((k : ℝ) * θ)

private lemma cont_h (n : ℕ) (k : ℝ) :
    Continuous fun θ : ℝ => (Real.cos θ + 1 / 2) ^ n * Real.cos (k * θ) :=
  ((Real.continuous_cos.add continuous_const).pow n).mul (cont_cos_mul _)

lemma D_eq (n j : ℕ) : D n j = Mh n j - Mh n (j + 1) := by
  unfold D Mh
  rw [← intervalIntegral.integral_sub (iip _ (cont_h n _)) (iip _ (cont_h n _))]
  congr 1; ext θ; ring

lemma Mh_zero (k : ℕ) : Mh 0 k = if k = 0 then π else 0 := by
  simp only [Mh, pow_zero, one_mul]; exact integral_cos_nat_mul k

lemma Mh_succ_zero (n : ℕ) : Mh (n + 1) 0 = Mh n 1 + Mh n 0 / 2 := by
  unfold Mh
  have h : ∀ θ : ℝ, (Real.cos θ + 1 / 2) ^ (n + 1) * Real.cos (((0 : ℕ) : ℝ) * θ) =
      (Real.cos θ + 1 / 2) ^ n * Real.cos (((1 : ℕ) : ℝ) * θ) +
        (Real.cos θ + 1 / 2) ^ n * Real.cos (((0 : ℕ) : ℝ) * θ) / 2 := by
    intro θ; simp only [Nat.cast_zero, Nat.cast_one, zero_mul, one_mul, Real.cos_zero, pow_succ]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (iip _ (cont_h n _))
    (iip _ ((cont_h n _).div_const 2)), intervalIntegral.integral_div]

lemma Mh_succ_succ (n k : ℕ) :
    Mh (n + 1) (k + 1) = (Mh n k + Mh n (k + 2)) / 2 + Mh n (k + 1) / 2 := by
  unfold Mh
  have h : ∀ θ : ℝ, (Real.cos θ + 1 / 2) ^ (n + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * θ) =
      ((Real.cos θ + 1 / 2) ^ n * Real.cos ((k : ℝ) * θ) +
        (Real.cos θ + 1 / 2) ^ n * Real.cos (((k + 2 : ℕ) : ℝ) * θ)) / 2 +
        (Real.cos θ + 1 / 2) ^ n * Real.cos (((k + 1 : ℕ) : ℝ) * θ) / 2 := by
    intro θ
    have e := cos_mul_cos_succ k θ
    rw [pow_succ]
    linear_combination (Real.cos θ + 1 / 2) ^ n * e
  simp_rw [h]
  rw [intervalIntegral.integral_add (((iiH n k).add (iiH n ((k + 2 : ℕ) : ℝ))).div_const 2)
      ((iiH n ((k + 1 : ℕ) : ℝ)).div_const 2), intervalIntegral.integral_div,
    intervalIntegral.integral_div, intervalIntegral.integral_add (iiH n k) (iiH n ((k + 2 : ℕ) : ℝ))]

lemma D_zero (j : ℕ) : D 0 j = if j = 0 then π else 0 := by
  rw [D_eq, Mh_zero, Mh_zero, if_neg (Nat.succ_ne_zero j)]
  split_ifs <;> simp

lemma D_succ_zero (n : ℕ) : D (n + 1) 0 = D n 1 / 2 := by
  have h1 : Mh (n + 1) 1 = (Mh n 0 + Mh n 2) / 2 + Mh n 1 / 2 := Mh_succ_succ n 0
  have e0 : D (n + 1) 0 = Mh (n + 1) 0 - Mh (n + 1) 1 := D_eq (n + 1) 0
  have e1 : D n 1 = Mh n 1 - Mh n 2 := D_eq n 1
  rw [e0, e1, Mh_succ_zero, h1]; ring

lemma D_succ_succ (n j : ℕ) :
    D (n + 1) (j + 1) = (D n j + D n (j + 1) + D n (j + 2)) / 2 := by
  have h1 : Mh (n + 1) (j + 1) = (Mh n j + Mh n (j + 2)) / 2 + Mh n (j + 1) / 2 := Mh_succ_succ n j
  have h2 : Mh (n + 1) (j + 2) = (Mh n (j + 1) + Mh n (j + 3)) / 2 + Mh n (j + 2) / 2 :=
    Mh_succ_succ n (j + 1)
  have e0 : D (n + 1) (j + 1) = Mh (n + 1) (j + 1) - Mh (n + 1) (j + 2) := D_eq _ _
  have e1 : D n (j + 1) = Mh n (j + 1) - Mh n (j + 2) := D_eq _ _
  have e2 : D n (j + 2) = Mh n (j + 2) - Mh n (j + 3) := D_eq _ _
  rw [e0, e1, e2, D_eq n j, h1, h2]; ring

theorem D_nonneg : ∀ n j : ℕ, 0 ≤ D n j := by
  intro n
  induction n with
  | zero => intro j; rw [D_zero]; split_ifs <;> linarith [Real.pi_pos]
  | succ n ih =>
    intro j
    cases j with
    | zero => rw [D_succ_zero]; linarith [ih 1]
    | succ j => rw [D_succ_succ]; linarith [ih j, ih (j + 1), ih (j + 2)]


end YMCentre.Toy2D
