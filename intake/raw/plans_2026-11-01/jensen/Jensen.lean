import Mathlib
import Vendor.Nov01.Polya
import Theorems.Thm_RH_Thesis_Polya_iteratedDeriv_xiLine_even
import Theorems.Thm_RH_Thesis_Polya_iteratedDeriv_xiLine_odd
import Theorems.Thm_RH_Thesis_Polya_HZero_polya_even

/-!
# Jensen (2026-11-01): the Jensen-polynomial / Turán route at the 1D level

Tom: "it can go to 1d", "okay so launch that then".

See `NOTES.md` beside this file for sources, what is proved, the exact remaining `sorry`s and the verdict.
-/

namespace RH.Jensen

open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya

/-! ## §1  Pólya's kernel is positive; the moments `b m` -/

/-- The `n`-th term of Pólya's kernel (the summand of the frozen `Phi`). -/
noncomputable def phiTerm (u : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)) *
    Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

theorem Phi_eq_tsum (u : ℝ) : Phi u = ∑' n, phiTerm u n := rfl

theorem phiTerm_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) : 0 ≤ phiTerm u n := by
  unfold phiTerm
  refine mul_nonneg ?_ (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hsplit : Real.exp (9 * u / 2) = Real.exp (5 * u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  have hpi : (3 : ℝ) < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have h5 := Real.exp_pos (5 * u / 2)
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hn4 : (n : ℝ) ^ 4 = (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := by ring
  rw [hn4]
  have key : 3 ≤ 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) := by
    have : 2 * Real.pi ≤ 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) := by
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
      nlinarith [Real.pi_pos]
    linarith
  have hb : 0 ≤ Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hb]

theorem phiTerm_one_pos {u : ℝ} (hu : 0 ≤ u) : 0 < phiTerm u 1 := by
  unfold phiTerm
  refine mul_pos ?_ (Real.exp_pos _)
  have he : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hsplit : Real.exp (9 * u / 2) = Real.exp (5 * u / 2) * Real.exp (2 * u) := by
    rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  have hpi : (3 : ℝ) < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  have h5 := Real.exp_pos (5 * u / 2)
  push_cast
  have h1 : (3 : ℝ) * Real.exp (5 * u / 2) < 2 * Real.pi * Real.exp (5 * u / 2) := by
    nlinarith [Real.exp_pos (5 * u / 2)]
  have h2 : 2 * Real.pi * Real.exp (5 * u / 2) ≤ 2 * Real.pi * Real.exp (5 * u / 2) * Real.exp (2 * u) := by
    nlinarith [Real.pi_pos, Real.exp_pos (5 * u / 2)]
  nlinarith

/-- For `n ≥ 1` and `u ≥ 0`: `e^{-π n² e^{2u}} ≤ e^{π} e^{-π n} e^{-π e^{2u}}` (the step inside the frozen `Phi_bound`). -/
theorem exp_neg_sq_le {u : ℝ} (hu : 0 ≤ u) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) ≤
      Real.exp Real.pi * Real.exp (-Real.pi * n) * Real.exp (-(Real.pi * Real.exp (2 * u))) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : ((n : ℝ) ^ 2 - 1) * 1 ≤ ((n : ℝ) ^ 2 - 1) * Real.exp (2 * u) :=
    mul_le_mul_of_nonneg_left hE (by nlinarith)
  have : (n : ℝ) ^ 2 * Real.exp (2 * u) ≥ Real.exp (2 * u) + (n - 1) := by nlinarith
  nlinarith [Real.pi_pos]

theorem summable_phiTerm {u : ℝ} (hu : 0 ≤ u) : Summable (phiTerm u) := by
  have hmaj : Summable (fun n : ℕ =>
      (2 * Real.pi ^ 2 * Real.exp (9 * u / 2)) * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * n))) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos).mul_left _
  refine Summable.of_nonneg_of_le (fun n => phiTerm_nonneg hu n) (fun n => ?_) hmaj
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · simp [phiTerm]
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have he2u : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hexp_le : Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) ≤ Real.exp (-Real.pi * n) := by
    apply Real.exp_le_exp.mpr
    have hstep : (n : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hstep Real.pi_pos.le]
  have hterm_le : 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)
      ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2) := by
    have : (0:ℝ) ≤ 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by positivity
    linarith
  have hT := phiTerm_nonneg hu n
  unfold phiTerm at hT ⊢
  have hA : 0 ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by
    by_contra h
    rw [not_le] at h
    have := mul_neg_of_neg_of_pos h (Real.exp_pos (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))))
    linarith
  calc _ ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)) * Real.exp (-Real.pi * n) :=
        mul_le_mul hterm_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- **Pólya's kernel is positive on `u ≥ 0`** (termwise: `2π n² e^{2u} > 3`). -/
theorem Phi_pos_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 < Phi u := by
  rw [Phi_eq_tsum]
  exact (summable_phiTerm hu).tsum_pos (fun n => phiTerm_nonneg hu n) 1 (phiTerm_one_pos hu)

/-- **Pólya's kernel is positive everywhere** (`Φ` is even: the sealed `polya_even`). -/
theorem Phi_pos (u : ℝ) : 0 < Phi u := by
  rcases le_total 0 u with hu | hu
  · exact Phi_pos_of_nonneg hu
  · rw [← RH.Thesis.Polya.HZero.polya_even u]
    exact Phi_pos_of_nonneg (by linarith)

/-- The moments of Pólya's kernel, `b m = ∫_0^∞ u^{2m} Φ(u) du`. -/
noncomputable def b (m : ℕ) : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ (2 * m) * Phi u

/-- `u^k Φ(u)` is integrable on `(0, ∞)` for every `k`. -/
theorem integrableOn_pow_mul_Phi (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * Phi u) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  refine Integrable.mono' ((integrableOn_gauss_dexp 0 (9 / 2 + 1)).const_mul (C * k.factorial))
    ((by have := Phi_measurable; fun_prop : Measurable fun u : ℝ => u ^ k * Phi u).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu'.le k)]
  have h4 : u ^ k ≤ k.factorial * Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu'.le k
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at this
    linarith
  have h3 := hC u hu'.le
  calc u ^ k * |Phi u| ≤ (k.factorial * Real.exp u) * (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) := by
        gcongr
    _ = C * k.factorial * Real.exp (0 * u ^ 2 + (9 / 2 + 1) * u - Real.pi * Real.exp (2 * u)) := by
        rw [show (k.factorial * Real.exp u) * (C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) =
          C * k.factorial * (Real.exp u * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u))) by ring,
          ← Real.exp_add]
        congr 2; ring

/-- **The moments are positive**: `b m > 0`. -/
theorem b_pos (m : ℕ) : 0 < b m := by
  unfold b
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < u ^ (2 * m) * Phi u :=
    fun u hu => mul_pos (pow_pos hu _) (Phi_pos u)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] (fun u : ℝ => u ^ (2 * m) * Phi u) := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact (hpos u hu).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (integrableOn_pow_mul_Phi _)]
  have hsupp : Function.support (fun u : ℝ => u ^ (2 * m) * Phi u) ∩ Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) :=
    Set.inter_eq_right.mpr (fun u hu => ne_of_gt (hpos u hu))
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-! ## §2  The Taylor expansion of `Ξ` in the moments -/

theorem xiLine_differentiable : Differentiable ℂ xiLine := by
  have : xiLine = fun t : ℂ => RH.Thesis.Xi.xi (1 / 2 + t * I) := rfl
  rw [this]
  exact RH.Thesis.Xi.xi_differentiable.comp (by fun_prop)

/-- **Taylor expansion of `Ξ` at `0` in the moments of `Φ`**:
`Ξ(z) = 4 Σ_m (-1)^m b(m) z^{2m} / (2m)!`, for every complex `z` (from the sealed moment identity). -/
theorem hasSum_xiLine (z : ℂ) :
    HasSum (fun m : ℕ => 4 * (-1) ^ m * (b m : ℂ) * z ^ (2 * m) / ((2 * m).factorial : ℂ)) (xiLine z) := by
  have h := Complex.hasSum_taylorSeries_of_entire xiLine_differentiable 0 z
  have hinj : Function.Injective (fun m : ℕ => 2 * m) := fun a c h => by simpa using h
  have hzero : ∀ n ∉ Set.range (fun m : ℕ => 2 * m),
      ((n.factorial : ℂ)⁻¹ • (z - 0) ^ n • iteratedDeriv n xiLine 0) = 0 := by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := by
      rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact absurd ⟨k, by simp only; omega⟩ hn
      · exact ⟨k, hk⟩
    rw [RH.Thesis.Polya.iteratedDeriv_xiLine_odd]
    simp
  have h2 := (hinj.hasSum_iff hzero).mpr h
  refine h2.congr_fun ?_
  intro m
  simp only [Function.comp_apply, sub_zero, smul_eq_mul]
  rw [RH.Thesis.Polya.iteratedDeriv_xiLine_even]
  unfold b
  field_simp

/-- The Jensen-normalised Taylor coefficients: `γ(m) = 4 b(m) m! / (2m)!`, so that `Ξ(z) = Σ γ(m) (-z²)^m / m!`
(this is the `γ` of Griffin–Ono–Rolen–Zagier, `ξ(1/2 + z) = Σ γ(m) z^{2m}/m!`). -/
noncomputable def γ (m : ℕ) : ℝ := 4 * b m * m.factorial / (2 * m).factorial

theorem γ_pos (m : ℕ) : 0 < γ m := by
  unfold γ
  have := b_pos m
  positivity

/-- `Ξ(z) = Σ_m γ(m) (-z²)^m / m!`. -/
theorem hasSum_xiLine_γ (z : ℂ) :
    HasSum (fun m : ℕ => (γ m : ℂ) * (-z ^ 2) ^ m / (m.factorial : ℂ)) (xiLine z) := by
  refine (hasSum_xiLine z).congr_fun fun m => ?_
  unfold γ
  have h1 : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h2 : ((2 * m).factorial : ℂ) ≠ 0 := by exact_mod_cast (2 * m).factorial_ne_zero
  push_cast
  rw [neg_pow, ← pow_mul]
  field_simp

/-! ## §3  Jensen polynomials; degree 2 is the Turán inequality -/

open Polynomial in
/-- The Jensen polynomial of degree `d` and shift `n` of `Ξ`: `J^{d,n}(X) = Σ_{j=0}^{d} C(d,j) γ(n+j) X^j`. -/
noncomputable def jensenPoly (d n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C ((d.choose j : ℝ) * γ (n + j)) * Polynomial.X ^ j

/-- A real polynomial is *hyperbolic* when all its complex zeros are real. -/
def Hyperbolic (p : Polynomial ℝ) : Prop := ∀ z : ℂ, Polynomial.aeval z p = 0 → z.im = 0

theorem aeval_jensenPoly (d n : ℕ) (w : ℂ) :
    Polynomial.aeval w (jensenPoly d n) =
      ∑ j ∈ Finset.range (d + 1), (((d.choose j : ℝ) * γ (n + j) : ℝ) : ℂ) * w ^ j := by
  unfold jensenPoly
  simp [map_sum, Polynomial.aeval_C, Polynomial.aeval_X_pow]

/-- **A real quadratic `c + 2βz + a z²` (`a > 0`) has only real zeros iff `a c ≤ β²`.** -/
theorem quadratic_realRoots_iff {a β c : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, (c : ℂ) + 2 * β * z + a * z ^ 2 = 0 → z.im = 0) ↔ a * c ≤ β ^ 2 := by
  constructor
  · intro h
    by_contra hlt
    rw [not_le] at hlt
    set s := Real.sqrt (a * c - β ^ 2) with hs
    have hs2 : s ^ 2 = a * c - β ^ 2 := Real.sq_sqrt (by linarith)
    have hspos : 0 < s := Real.sqrt_pos.mpr (by linarith)
    have hroot := h ⟨-β / a, s / a⟩ (by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_two,
          Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.mul_im]
        field_simp
        nlinarith
      · simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          pow_two, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_im]
        field_simp
        ring)
    simp only at hroot
    have : s / a > 0 := div_pos hspos ha
    linarith
  · intro hac z hz
    have hre := congrArg Complex.re hz
    have him := congrArg Complex.im hz
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, pow_two,
      Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, Complex.mul_im, Complex.add_im,
      Complex.zero_im] at hre him
    by_contra hy
    have hx : β + a * z.re = 0 := by
      have : z.im * (2 * β + 2 * a * z.re) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hy
      · linarith
    have hy2 : 0 < z.im ^ 2 := by positivity
    have h1 : a * z.im ^ 2 = c - a * z.re ^ 2 := by
      have hb : β = -(a * z.re) := by linarith
      subst hb
      linear_combination -hre
    have h2 : a * (a * z.im ^ 2) = a * c - β ^ 2 := by
      have hb : β = -(a * z.re) := by linarith
      rw [h1, hb]; ring
    have h3 : 0 < a * (a * z.im ^ 2) := by positivity
    linarith

theorem aeval_jensenPoly_two (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (jensenPoly 2 n) =
      (γ n : ℂ) + 2 * (γ (n + 1) : ℝ) * z + (γ (n + 2) : ℝ) * z ^ 2 := by
  rw [aeval_jensenPoly]
  simp [Finset.sum_range_succ, Nat.choose]

/-- `γ`'s Turán inequality is the `b`-moment inequality of Csordas–Norfolk–Varga, exactly:
`γ(n) γ(n+2) ≤ γ(n+1)²  ↔  (2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²`. -/
theorem γ_turan_iff_b (n : ℕ) :
    γ (n + 2) * γ n ≤ γ (n + 1) ^ 2 ↔
      (2 * n + 1) * b n * b (n + 2) ≤ (2 * n + 3) * b (n + 1) ^ 2 := by
  have hF : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast (2 * n).factorial_pos
  have hN : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  set K : ℝ := 4 * (n.factorial : ℝ) ^ 2 /
    (((2 * n).factorial : ℝ) ^ 2 * (2 * n + 1) ^ 2 * (2 * n + 3)) with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  have e1 : γ (n + 2) * γ n = K * ((2 * n + 1) * b n * b (n + 2)) := by
    simp only [γ, hK]
    rw [show 2 * (n + 2) = (2 * n + 1 + 1) + 1 + 1 by ring, show n + 2 = n + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  have e2 : γ (n + 1) ^ 2 = K * ((2 * n + 3) * b (n + 1) ^ 2) := by
    simp only [γ, hK]
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [e1, e2]
  exact mul_le_mul_iff_of_pos_left hKpos

/-- **Degree-2 Jensen hyperbolicity is the Turán inequality** (for every shift `n`):
`J^{2,n}` has only real zeros iff `(2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²`, i.e. with `m = n+1`,
`b(m)² ≥ ((2m-1)/(2m+1)) b(m-1) b(m+1)`. -/
theorem hyperbolic_two_iff_turan (n : ℕ) :
    Hyperbolic (jensenPoly 2 n) ↔ (2 * n + 1) * b n * b (n + 2) ≤ (2 * n + 3) * b (n + 1) ^ 2 := by
  rw [← γ_turan_iff_b, ← quadratic_realRoots_iff (γ_pos (n + 2))]
  unfold Hyperbolic
  simp only [aeval_jensenPoly_two]

/-! ## §4  Pólya's direction: hyperbolic Jensen polynomials (shift 0, every degree) give RH

`J^{d,0}(-z²/d) → Ξ(z)` locally uniformly (the coefficient `C(d,j)/d^j` rises to `1/j!`), each `z ↦ J^{d,0}(-z²/d)` has
only real zeros when `J^{d,0}` is hyperbolic (its coefficients are positive, so its real zeros are negative), and the
sealed real-zero door (`rh_of_realRooted_approximants`, Hurwitz) closes. -/

/-- The scaled binomial weight `C(d,j)/d^j`. -/
noncomputable def jw (d j : ℕ) : ℝ := (d.choose j : ℝ) * (1 / (d : ℝ)) ^ j

theorem jw_nonneg (d j : ℕ) : 0 ≤ jw d j := by unfold jw; positivity

theorem jw_le (d j : ℕ) (hd : 1 ≤ d) : jw d j ≤ 1 / (j.factorial : ℝ) := by
  unfold jw
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Nat.choose_le_pow_div (α := ℝ) j d
  rw [one_div_pow]
  calc (d.choose j : ℝ) * (1 / (d : ℝ) ^ j) ≤ ((d : ℝ) ^ j / j.factorial) * (1 / (d : ℝ) ^ j) := by
        gcongr
    _ = 1 / (j.factorial : ℝ) := by field_simp

theorem tendsto_jw (j : ℕ) : Tendsto (fun d => jw d j) atTop (𝓝 (1 / (j.factorial : ℝ))) := by
  have hr : Tendsto (fun n : ℕ => (n : ℝ) * (1 / (n : ℝ))) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    field_simp
  have := ProbabilityTheory.tendsto_choose_mul_pow_atTop (p := fun n : ℕ => 1 / (n : ℝ)) j hr
  simpa [jw, one_pow] using this

/-- The `d`-th Jensen approximant `G d z = Σ_j C(d,j)/d^j γ(j) (-z²)^j = J^{d,0}(-z²/d)`. -/
noncomputable def jensenApprox (d : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (d + 1), ((jw d j * γ j : ℝ) : ℂ) * (-z ^ 2) ^ j

theorem jensenApprox_eq_aeval (d : ℕ) (z : ℂ) :
    jensenApprox d z = Polynomial.aeval (-z ^ 2 / (d : ℂ)) (jensenPoly d 0) := by
  rw [aeval_jensenPoly, jensenApprox]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [jw, zero_add]
  push_cast
  rw [div_pow]
  ring

theorem jensenApprox_differentiable (d : ℕ) : Differentiable ℂ (jensenApprox d) := by
  unfold jensenApprox
  fun_prop

theorem hasSum_jensenApprox (d : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ => ((jw d j * γ j : ℝ) : ℂ) * (-z ^ 2) ^ j) (jensenApprox d z) := by
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  simp only [Finset.mem_range, not_lt] at hj
  simp [jw, Nat.choose_eq_zero_of_lt (show d < j by omega)]

/-- `Σ γ(j) R^{2j}/j!` converges (it is `Ξ(iR)`). -/
theorem summable_γ_pow (R : ℝ) :
    Summable (fun j : ℕ => γ j * (R ^ 2) ^ j / (j.factorial : ℝ)) := by
  have h := (hasSum_xiLine_γ (I * R)).summable
  have h' : (fun j : ℕ => (γ j : ℂ) * (-(I * R) ^ 2) ^ j / (j.factorial : ℂ)) =
      fun j : ℕ => ((γ j * (R ^ 2) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
    funext j
    rw [mul_pow, Complex.I_sq]
    push_cast
    ring
  rw [h'] at h
  exact Complex.summable_ofReal.mp h

/-- The uniform error bound `E d R = Σ_j (1/j! - C(d,j)/d^j) γ(j) R^{2j}`. -/
noncomputable def jensenErr (d : ℕ) (R : ℝ) : ℝ :=
  ∑' j : ℕ, (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j

theorem tendsto_jensenErr (R : ℝ) : Tendsto (fun d => jensenErr d R) atTop (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun d j => (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j)
    (g := fun _ => 0) (bound := fun j => γ j * (R ^ 2) ^ j / (j.factorial : ℝ))
    (summable_γ_pow R)
    (fun j => by
      have := ((tendsto_const_nhds (x := 1 / (j.factorial : ℝ))).sub (tendsto_jw j)).mul_const
        (γ j * (R ^ 2) ^ j)
      simpa [mul_assoc] using this)
    (by
      filter_upwards [eventually_ge_atTop 1] with d hd j
      have h1 := jw_le d j hd
      have h2 := jw_nonneg d j
      have hg := (γ_pos j).le
      have hR : 0 ≤ (R ^ 2) ^ j := by positivity
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := sub_nonneg.mpr h1; positivity)]
      have : (1 / (j.factorial : ℝ) - jw d j) ≤ 1 / (j.factorial : ℝ) := by linarith
      calc (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j
          ≤ 1 / (j.factorial : ℝ) * γ j * (R ^ 2) ^ j := by gcongr
        _ = γ j * (R ^ 2) ^ j / (j.factorial : ℝ) := by ring)
  simpa [jensenErr] using h

theorem norm_xiLine_sub_jensenApprox_le {d : ℕ} (hd : 1 ≤ d) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖xiLine z - jensenApprox d z‖ ≤ jensenErr d R := by
  have hdiff := (hasSum_xiLine_γ z).sub (hasSum_jensenApprox d z)
  have hbound : ∀ j : ℕ, ‖(γ j : ℂ) * (-z ^ 2) ^ j / (j.factorial : ℂ) - ((jw d j * γ j : ℝ) : ℂ) * (-z ^ 2) ^ j‖
      ≤ (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j := by
    intro j
    have h1 := jw_le d j hd
    have hg := (γ_pos j).le
    have heq : (γ j : ℂ) * (-z ^ 2) ^ j / (j.factorial : ℂ) - ((jw d j * γ j : ℝ) : ℂ) * (-z ^ 2) ^ j
        = (((1 / (j.factorial : ℝ) - jw d j) * γ j : ℝ) : ℂ) * (-z ^ 2) ^ j := by
      push_cast; ring
    rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by have := sub_nonneg.mpr h1; positivity), norm_pow, norm_neg, norm_pow]
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have : ‖z‖ ^ 2 ≤ R ^ 2 := by gcongr
    have hc : 0 ≤ (1 / (j.factorial : ℝ) - jw d j) * γ j := by
      have := sub_nonneg.mpr h1; positivity
    gcongr
  have hsum : HasSum (fun j : ℕ => (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j) (jensenErr d R) := by
    have hs : Summable (fun j : ℕ => (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j) := by
      refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (summable_γ_pow R)
      · have := sub_nonneg.mpr (jw_le d j hd); have := (γ_pos j).le; positivity
      · have h2 := jw_nonneg d j
        have hg := (γ_pos j).le
        have hR : 0 ≤ (R ^ 2) ^ j := by positivity
        have : (1 / (j.factorial : ℝ) - jw d j) ≤ 1 / (j.factorial : ℝ) := by linarith
        calc (1 / (j.factorial : ℝ) - jw d j) * γ j * (R ^ 2) ^ j
            ≤ 1 / (j.factorial : ℝ) * γ j * (R ^ 2) ^ j := by gcongr
          _ = γ j * (R ^ 2) ^ j / (j.factorial : ℝ) := by ring
    exact hs.hasSum
  rw [← hdiff.tsum_eq]
  exact tsum_of_norm_bounded hsum hbound

theorem tendstoLocallyUniformly_jensenApprox :
    TendstoLocallyUniformly (fun k : ℕ => jensenApprox (k + 1)) xiLine atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have ht := (tendsto_jensenErr R).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with k hk z hz
  have hzR : ‖z‖ ≤ R := by simpa using hR hz
  rw [dist_eq_norm]
  exact (norm_xiLine_sub_jensenApprox_le (by omega) hzR).trans_lt hk

/-- A zero of `J^{d,0}(-z²/d)` (`J^{d,0}` hyperbolic, `d ≥ 1`) is real. -/
theorem jensenApprox_realRooted {d : ℕ} (hd : 1 ≤ d) (hH : Hyperbolic (jensenPoly d 0)) (z : ℂ)
    (hz : jensenApprox d z = 0) : z.im = 0 := by
  rw [jensenApprox_eq_aeval] at hz
  set w := -z ^ 2 / (d : ℂ) with hw
  have hwim := hH w hz
  have hwre : w = ((w.re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [hwim]
  -- a real zero of a polynomial with positive coefficients is negative
  have hneg : w.re < 0 := by
    by_contra hge
    rw [not_lt] at hge
    rw [hwre, aeval_jensenPoly] at hz
    have hreal : (∑ j ∈ Finset.range (d + 1), (((d.choose j : ℝ) * γ (0 + j) : ℝ) : ℂ) * ((w.re : ℝ) : ℂ) ^ j)
        = ((∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * γ (0 + j) * w.re ^ j : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hreal, Complex.ofReal_eq_zero] at hz
    have hpos : 0 < ∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * γ (0 + j) * w.re ^ j := by
      rw [Finset.sum_range_succ']
      have h0 : 0 < (d.choose 0 : ℝ) * γ (0 + 0) * w.re ^ 0 := by
        simp only [Nat.choose_zero_right, pow_zero]; have := γ_pos 0; simpa using this
      have hrest : 0 ≤ ∑ j ∈ Finset.range d, (d.choose (j + 1) : ℝ) * γ (0 + (j + 1)) * w.re ^ (j + 1) :=
        Finset.sum_nonneg fun j _ => by have := (γ_pos (0 + (j + 1))).le; positivity
      linarith
    linarith
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hz2 : z ^ 2 = ((-(d : ℝ) * w.re : ℝ) : ℂ) := by
    have : z ^ 2 = -((d : ℂ) * w) := by rw [hw]; field_simp
    rw [this, congrArg (fun t => (d : ℂ) * t) hwre]; push_cast; ring
  have hre := congrArg Complex.re hz2
  have him := congrArg Complex.im hz2
  simp only [pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hre him
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have hpos : 0 < -(d : ℝ) * w.re := by nlinarith
  by_contra hy
  have hx : z.re = 0 := by
    have : z.re * z.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h hy
  rw [hx] at hre
  nlinarith [sq_nonneg z.im]

/-- **Pólya's direction of the Jensen criterion, proved**: if every Jensen polynomial `J^{d,0}` of `Ξ` (`d ≥ 1`, shift `0`)
is hyperbolic, Mathlib's `RiemannHypothesis` holds. -/
theorem rh_of_jensen_hyperbolic (h : ∀ d, 1 ≤ d → Hyperbolic (jensenPoly d 0)) :
    _root_.RiemannHypothesis :=
  rh_of_realRooted_approximants (fun k => jensenApprox (k + 1))
    (fun k => jensenApprox_differentiable (k + 1))
    (fun k z hz => jensenApprox_realRooted (by omega) (h (k + 1) (by omega)) z hz)
    tendstoLocallyUniformly_jensenApprox

/-! ## §5  A general Turán theorem: log-concavity of `f(√s)` gives the moment inequality

For a positive kernel `f` on `(0, ∞)` with moments `B k = ∫ t^{2k} f`, the inequality
`(2n+1) B(n) B(n+2) ≤ (2n+3) B(n+1)²` follows from the monotonicity of `q(t) = -f'(t)/(t f(t))` (equivalently: `s ↦ log f(√s)`
is concave).  Proof: integrate by parts, `(2k+1) B k = ∫ t^{2k+1} (-f')`, and symmetrise the resulting double integral:
the integrand is `f(s) f(x) (s x)^{2n+2} (x² - s²) (q(x) - q(s)) ≥ 0` (a Chebyshev-type argument). -/

section GeneralTuran

variable (f : ℝ → ℝ)

/-- The even moments of a kernel on `(0, ∞)`. -/
noncomputable def mom (k : ℕ) : ℝ := ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k) * f t

variable {f}

/-- Integration by parts: `∫_0^∞ t^{2k+1} f'(t) dt = -(2k+1) ∫_0^∞ t^{2k} f(t) dt`. -/
theorem integral_pow_mul_deriv {f' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hint : ∀ k : ℕ, IntegrableOn (fun t => t ^ k * f t) (Set.Ioi 0))
    (hint' : ∀ k : ℕ, IntegrableOn (fun t => t ^ k * f' t) (Set.Ioi 0))
    (hzero : ∀ k : ℕ, Tendsto (fun t => t ^ (k + 1) * f t) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ k : ℕ, Tendsto (fun t => t ^ k * f t) atTop (𝓝 0)) (k : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k + 1) * f' t = -((2 * k + 1) * mom f k) := by
  have hu : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => t ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := fun t _ => by
    simpa using hasDerivAt_pow (2 * k + 1) t
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (a' := 0) (b' := 0) hu hderiv
    (hint' (2 * k + 1)) (by
      have := (hint (2 * k)).const_mul (((2 * k + 1 : ℕ) : ℝ))
      exact IntegrableOn.congr_fun this (fun t _ => by simp only [Pi.mul_apply]; ring) measurableSet_Ioi)
    (hzero (2 * k)) (htop (2 * k + 1))
  rw [h, mom]
  have : ∫ t in Set.Ioi (0 : ℝ), ((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k) * f t
      = ((2 * k + 1 : ℕ) : ℝ) * ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k) * f t := by
    rw [← integral_const_mul]; congr 1; funext t; ring
  rw [this]
  push_cast
  ring

/-- **The general Turán theorem.**  If `f > 0` on `(0, ∞)`, its moments and those of `f'` converge, the boundary terms
vanish, and `q(t) = -f'(t)/(t f(t))` is monotone on `(0, ∞)` (i.e. `log f(√s)` is concave), then
`(2n+1) B(n) B(n+2) ≤ (2n+3) B(n+1)²` for every `n`. -/
theorem turan_of_monotone {f' : ℝ → ℝ} (hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hpos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < f t)
    (hint : ∀ k : ℕ, IntegrableOn (fun t => t ^ k * f t) (Set.Ioi 0))
    (hint' : ∀ k : ℕ, IntegrableOn (fun t => t ^ k * f' t) (Set.Ioi 0))
    (hzero : ∀ k : ℕ, Tendsto (fun t => t ^ (k + 1) * f t) (𝓝[>] 0) (𝓝 0))
    (htop : ∀ k : ℕ, Tendsto (fun t => t ^ k * f t) atTop (𝓝 0))
    (hq : MonotoneOn (fun t => -f' t / (t * f t)) (Set.Ioi 0)) (n : ℕ) :
    (2 * n + 1) * mom f n * mom f (n + 2) ≤ (2 * n + 3) * mom f (n + 1) ^ 2 := by
  set μ := volume.restrict (Set.Ioi (0 : ℝ)) with hμ
  set g : ℝ → ℝ := fun t => -f' t with hg
  set q : ℝ → ℝ := fun t => -f' t / (t * f t) with hqdef
  have hgq : ∀ t ∈ Set.Ioi (0 : ℝ), g t = q t * (t * f t) := fun t ht => by
    have : t * f t ≠ 0 := (mul_pos ht (hpos t ht)).ne'
    simp only [hg, hqdef]; rw [div_mul_cancel₀ _ this]
  have hIBP := integral_pow_mul_deriv hderiv hint hint' hzero htop
  -- the `g`-moments
  have hG : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k + 1) * g t = (2 * k + 1) * mom f k := by
    intro k
    have : ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k + 1) * g t = -∫ t in Set.Ioi (0 : ℝ), t ^ (2 * k + 1) * f' t := by
      rw [← integral_neg]; congr 1; funext t; simp only [hg]; ring
    rw [this, hIBP]; ring
  have hintg : ∀ k : ℕ, Integrable (fun t => t ^ k * g t) μ := fun k => by
    have := (hint' k).neg
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [hg, Pi.neg_apply]; ring
  -- the four one-variable functions
  set F1 : ℝ → ℝ := fun s => s ^ (2 * (n + 1)) * f s
  set F2 : ℝ → ℝ := fun s => s ^ (2 * (n + 2)) * f s
  set G1 : ℝ → ℝ := fun x => x ^ (2 * (n + 1) + 1) * g x
  set G2 : ℝ → ℝ := fun x => x ^ (2 * n + 1) * g x
  have iF1 : Integrable F1 μ := hint _
  have iF2 : Integrable F2 μ := hint _
  have iG1 : Integrable G1 μ := hintg _
  have iG2 : Integrable G2 μ := hintg _
  have e11 : (∫ z, F1 z.1 * G1 z.2 ∂(μ.prod μ)) = mom f (n + 1) * ((2 * (n + 1) + 1) * mom f (n + 1)) := by
    rw [integral_prod_mul]
    change mom f (n + 1) * (∫ t in Set.Ioi 0, t ^ (2 * (n + 1) + 1) * g t) = _
    rw [hG]; push_cast; ring
  have e22 : (∫ z, F2 z.1 * G2 z.2 ∂(μ.prod μ)) = mom f (n + 2) * ((2 * n + 1) * mom f n) := by
    rw [integral_prod_mul]
    change mom f (n + 2) * (∫ t in Set.Ioi 0, t ^ (2 * n + 1) * g t) = _
    rw [hG]
  have e11' : (∫ z, G1 z.1 * F1 z.2 ∂(μ.prod μ)) = ((2 * (n + 1) + 1) * mom f (n + 1)) * mom f (n + 1) := by
    rw [integral_prod_mul]
    change (∫ t in Set.Ioi 0, t ^ (2 * (n + 1) + 1) * g t) * mom f (n + 1) = _
    rw [hG]; push_cast; ring
  have e22' : (∫ z, G2 z.1 * F2 z.2 ∂(μ.prod μ)) = ((2 * n + 1) * mom f n) * mom f (n + 2) := by
    rw [integral_prod_mul]
    change (∫ t in Set.Ioi 0, t ^ (2 * n + 1) * g t) * mom f (n + 2) = _
    rw [hG]
  have i11 := iF1.mul_prod iG1
  have i22 := iF2.mul_prod iG2
  have i11' := iG1.mul_prod iF1
  have i22' := iG2.mul_prod iF2
  -- the symmetrised integrand is nonnegative on `(0,∞)²`
  have hae : ∀ᵐ z ∂(μ.prod μ), z.1 ∈ Set.Ioi (0 : ℝ) ∧ z.2 ∈ Set.Ioi (0 : ℝ) := by
    rw [hμ, Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
    exact hz
  have hnn : 0 ≤ ∫ z, ((F1 z.1 * G1 z.2 - F2 z.1 * G2 z.2) + (G1 z.1 * F1 z.2 - G2 z.1 * F2 z.2)) ∂(μ.prod μ) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hae] with z hz
    obtain ⟨hs, hx⟩ := hz
    set s := z.1
    set x := z.2
    have hs' : (0 : ℝ) < s := hs
    have hx' : (0 : ℝ) < x := hx
    have hmono : 0 ≤ (x - s) * (q x - q s) := by
      rcases le_total s x with hsx | hxs
      · exact mul_nonneg (by linarith) (by have := hq hs hx hsx; simp only [hqdef] at this ⊢; linarith)
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
          (by have := hq hx hs hxs; simp only [hqdef] at this ⊢; linarith)
    have key : (F1 s * G1 x - F2 s * G2 x) + (G1 s * F1 x - G2 s * F2 x) =
        f s * f x * (s * x) ^ (2 * n + 2) * (x + s) * ((x - s) * (q x - q s)) := by
      simp only [F1, F2, G1, G2]
      rw [hgq s hs, hgq x hx]
      ring
    show 0 ≤ (F1 s * G1 x - F2 s * G2 x) + (G1 s * F1 x - G2 s * F2 x)
    rw [key]
    have := hpos s hs; have := hpos x hx
    positivity
  rw [integral_add (f := fun z : ℝ × ℝ => F1 z.1 * G1 z.2 - F2 z.1 * G2 z.2)
      (g := fun z : ℝ × ℝ => G1 z.1 * F1 z.2 - G2 z.1 * F2 z.2) (i11.sub i22) (i11'.sub i22'),
    integral_sub i11 i22, integral_sub i11' i22', e11, e22, e11', e22'] at hnn
  nlinarith [hnn]

end GeneralTuran

/-! ## §6  `Φ'`: termwise derivative, its bound, `Φ' < 0` away from `0` -/

/-- The derivative of the `n`-th term:
`(15π²n⁴e^{9u/2} − (15/2)πn²e^{5u/2} − 4π³n⁶e^{13u/2}) e^{−πn²e^{2u}}`. -/
noncomputable def phiTermD (u : ℝ) (n : ℕ) : ℝ :=
  (15 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 15 / 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)
      - 4 * Real.pi ^ 3 * (n : ℝ) ^ 6 * Real.exp (13 * u / 2)) *
    Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

theorem hasDerivAt_phiTerm (n : ℕ) (u : ℝ) : HasDerivAt (fun u => phiTerm u n) (phiTermD u n) u := by
  have h9 : HasDerivAt (fun x : ℝ => Real.exp (9 * x / 2)) (Real.exp (9 * u / 2) * (9 * 1 / 2)) u :=
    (((hasDerivAt_id' u).const_mul 9).div_const 2).exp
  have h5 : HasDerivAt (fun x : ℝ => Real.exp (5 * x / 2)) (Real.exp (5 * u / 2) * (5 * 1 / 2)) u :=
    (((hasDerivAt_id' u).const_mul 5).div_const 2).exp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (2 * x)) (Real.exp (2 * u) * (2 * 1)) u :=
    ((hasDerivAt_id' u).const_mul 2).exp
  have hy := ((h2.const_mul (Real.pi * (n : ℝ) ^ 2)).neg).exp
  have hA := ((h9.const_mul (2 * Real.pi ^ 2 * (n : ℝ) ^ 4)).sub (h5.const_mul (3 * Real.pi * (n : ℝ) ^ 2))).mul hy
  unfold phiTerm
  refine hA.congr_deriv ?_
  unfold phiTermD
  simp only [Pi.neg_apply, Pi.sub_apply]
  rw [show Real.exp (13 * u / 2) = Real.exp (2 * u) * (Real.exp (2 * u) * Real.exp (5 * u / 2)) by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf,
    show Real.exp (9 * u / 2) = Real.exp (2 * u) * Real.exp (5 * u / 2) by
      rw [← Real.exp_add]; ring_nf]
  ring

/-- For `u ≥ 0`: `13u/2 ≤ π e^{2u}`. -/
theorem lin_le_pi_exp {u : ℝ} (hu : 0 ≤ u) : 13 * u / 2 ≤ Real.pi * Real.exp (2 * u) := by
  have h := Real.quadratic_le_exp_of_nonneg (show 0 ≤ 2 * u by linarith)
  have hp := Real.pi_gt_three
  nlinarith [sq_nonneg u, sq_nonneg (u - 1 / 24)]

/-- The term bound: `|phiTermD u n| ≤ K e^π n⁶ e^{−πn} · e^{13u/2 − π e^{2u}}` for `u ≥ 0`. -/
theorem abs_phiTermD_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    |phiTermD u n| ≤ (15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * Real.exp Real.pi *
      ((n : ℝ) ^ 6 * Real.exp (-Real.pi * n)) * Real.exp (13 * u / 2 - Real.pi * Real.exp (2 * u)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [phiTermD]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have e9 : Real.exp (9 * u / 2) ≤ Real.exp (13 * u / 2) := Real.exp_le_exp.mpr (by linarith)
  have e5 : Real.exp (5 * u / 2) ≤ Real.exp (13 * u / 2) := Real.exp_le_exp.mpr (by linarith)
  have n24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by norm_num)
  have n46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := pow_le_pow_right₀ hn1 (by norm_num)
  have hcoef : |15 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 15 / 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)
      - 4 * Real.pi ^ 3 * (n : ℝ) ^ 6 * Real.exp (13 * u / 2)| ≤
      (15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * ((n : ℝ) ^ 6 * Real.exp (13 * u / 2)) := by
    have a1 : 15 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2) ≤
        15 * Real.pi ^ 2 * ((n : ℝ) ^ 6 * Real.exp (13 * u / 2)) := by
      rw [mul_assoc]; gcongr
    have a2 : 15 / 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) ≤
        8 * Real.pi * ((n : ℝ) ^ 6 * Real.exp (13 * u / 2)) := by
      have : (n : ℝ) ^ 2 * Real.exp (5 * u / 2) ≤ (n : ℝ) ^ 6 * Real.exp (13 * u / 2) := by gcongr
      have h0 : 0 ≤ (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by positivity
      nlinarith
    have b1 : 0 ≤ 15 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2) := by positivity
    have b2 : 0 ≤ 15 / 2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by positivity
    have b3 : 0 ≤ 4 * Real.pi ^ 3 * (n : ℝ) ^ 6 * Real.exp (13 * u / 2) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have hexp := exp_neg_sq_le hu hn
  unfold phiTermD
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc _ ≤ ((15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * ((n : ℝ) ^ 6 * Real.exp (13 * u / 2))) *
        (Real.exp Real.pi * Real.exp (-Real.pi * n) * Real.exp (-(Real.pi * Real.exp (2 * u)))) :=
        mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
    _ = _ := by
        rw [show 13 * u / 2 - Real.pi * Real.exp (2 * u) = 13 * u / 2 + -(Real.pi * Real.exp (2 * u)) by ring,
          Real.exp_add]
        ring

theorem summable_phiTermD_bound :
    Summable (fun n : ℕ => (15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * Real.exp Real.pi *
      ((n : ℝ) ^ 6 * Real.exp (-Real.pi * n))) :=
  (Real.summable_pow_mul_exp_neg_nat_mul 6 Real.pi_pos).mul_left _

/-- **`Φ` is differentiable on `(0, ∞)`, termwise.** -/
theorem hasDerivAt_Phi {u : ℝ} (hu : 0 < u) : HasDerivAt Phi (∑' n, phiTermD u n) u := by
  have hfun : Phi = fun z => ∑' n, phiTerm z n := rfl
  rw [hfun]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n z => phiTerm z n) (g' := fun n z => phiTermD z n)
    summable_phiTermD_bound isOpen_Ioi isPreconnected_Ioi (fun n y _ => hasDerivAt_phiTerm n y)
    (fun n y hy => ?_) (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (summable_phiTerm (by norm_num)) hu
  have hy' : (0 : ℝ) ≤ y := le_of_lt hy
  rw [Real.norm_eq_abs]
  refine (abs_phiTermD_le hy' n).trans ?_
  have h1 : Real.exp (13 * y / 2 - Real.pi * Real.exp (2 * y)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [lin_le_pi_exp hy'])
  have h0 : 0 ≤ (15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * Real.exp Real.pi *
      ((n : ℝ) ^ 6 * Real.exp (-Real.pi * n)) := by have := Real.pi_pos; positivity
  calc _ ≤ (15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * Real.exp Real.pi *
        ((n : ℝ) ^ 6 * Real.exp (-Real.pi * n)) * 1 := by gcongr
    _ = _ := mul_one _

theorem deriv_Phi_eq {u : ℝ} (hu : 0 < u) : deriv Phi u = ∑' n, phiTermD u n := (hasDerivAt_Phi hu).deriv

/-- `|Φ'(u)| ≤ C' e^{13u/2 − π e^{2u}}` on `u > 0`. -/
theorem abs_deriv_Phi_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u →
    |deriv Phi u| ≤ C * Real.exp (13 * u / 2 - Real.pi * Real.exp (2 * u)) := by
  set c : ℕ → ℝ := fun n => (15 * Real.pi ^ 2 + 8 * Real.pi + 4 * Real.pi ^ 3) * Real.exp Real.pi *
      ((n : ℝ) ^ 6 * Real.exp (-Real.pi * n))
  have hc0 : ∀ n, 0 ≤ c n := fun n => by have := Real.pi_pos; positivity
  refine ⟨∑' n, c n, tsum_nonneg hc0, fun u hu => ?_⟩
  rw [deriv_Phi_eq hu, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (summable_phiTermD_bound.hasSum.mul_right _) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact abs_phiTermD_le hu.le n

/-- `phiTermD` in the variable `y = π n² e^{2u}`: `π n² e^{5u/2} (15 y − 15/2 − 4 y²) e^{−y}`. -/
theorem phiTermD_eq (u : ℝ) (n : ℕ) :
    phiTermD u n = Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) *
      (15 * (Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)) - 15 / 2
        - 4 * (Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)) ^ 2) *
      Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) := by
  unfold phiTermD
  rw [show Real.exp (13 * u / 2) = Real.exp (2 * u) * (Real.exp (2 * u) * Real.exp (5 * u / 2)) by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf,
    show Real.exp (9 * u / 2) = Real.exp (2 * u) * Real.exp (5 * u / 2) by
      rw [← Real.exp_add]; ring_nf]
  ring

theorem phiTermD_neg {u : ℝ} (hu : 1 / 100 ≤ u) {n : ℕ} (hn : 1 ≤ n) : phiTermD u n < 0 := by
  rw [phiTermD_eq]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp := Real.pi_gt_d2
  have he : (1.02 : ℝ) ≤ Real.exp (2 * u) := by
    have := Real.add_one_le_exp (2 * u); linarith
  have hy : (3.2 : ℝ) ≤ Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) := by
    have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h1 : (3.2 : ℝ) ≤ Real.pi * Real.exp (2 * u) := by nlinarith
    have h2 : Real.pi * Real.exp (2 * u) ≤ Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) := by
      have := mul_le_mul_of_nonneg_left hn2 (mul_nonneg Real.pi_pos.le (Real.exp_pos (2 * u)).le)
      nlinarith
    linarith
  set y := Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)
  have hq : 15 * y - 15 / 2 - 4 * y ^ 2 < 0 := by nlinarith
  have hpos : 0 < Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by positivity
  have := mul_neg_of_pos_of_neg hpos hq
  exact mul_neg_of_neg_of_pos this (Real.exp_pos _)

theorem summable_phiTermD {u : ℝ} (hu : 0 ≤ u) : Summable (phiTermD u) := by
  refine Summable.of_norm_bounded ((summable_phiTermD_bound).mul_right
    (Real.exp (13 * u / 2 - Real.pi * Real.exp (2 * u)))) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact abs_phiTermD_le hu n

/-- **`Φ' < 0` on `u ≥ 1/100`** (every term of `Φ'` is negative there: `y = πn²e^{2u} ≥ 3.2` and `4y² − 15y + 15/2 > 0`). -/
theorem deriv_Phi_neg_of_ge {u : ℝ} (hu : 1 / 100 ≤ u) : deriv Phi u < 0 := by
  have hu0 : 0 < u := by linarith
  rw [deriv_Phi_eq hu0]
  have hs := summable_phiTermD hu0.le
  have hle : ∀ n, phiTermD u n ≤ 0 := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [phiTermD]
    · exact (phiTermD_neg hu hn).le
  have := hs.neg.tsum_pos (fun n => by simpa using hle n) 1 (by simpa using phiTermD_neg hu le_rfl)
  rw [tsum_neg] at this
  linarith

/-! ## §7  The Turán inequalities for `Φ`, from one property of `Φ` -/

/-- **The one analytic input of the Turán route**: `q(t) = −Φ'(t)/(t Φ(t))` is monotone on `(0, ∞)`, equivalently
`s ↦ log Φ(√s)` is concave on `(0, ∞)`, equivalently `t Φ Φ'' − t Φ'² − Φ Φ' ≤ 0` there.  (A property of `Φ` alone; it is
not RH-strength.  Numerically `q` rises from `≈ 18.73` at `0⁺` to `≈ 41.8` at `t = 1`; see NOTES.md.) -/
def PhiLogConcave : Prop := MonotoneOn (fun t => -deriv Phi t / (t * Phi t)) (Set.Ioi 0)

theorem abs_Phi_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 ≤ u → |Phi u| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  refine ⟨C, hC0, fun u hu => (hC u hu).trans ?_⟩
  have : Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith [lin_le_pi_exp hu])
  calc C * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) ≤ C * 1 := by gcongr
    _ = C := mul_one C

theorem integrableOn_pow_mul_deriv_Phi (k : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ k * deriv Phi u) (Set.Ioi 0) := by
  obtain ⟨C, hC0, hC⟩ := abs_deriv_Phi_le
  refine Integrable.mono' ((integrableOn_gauss_dexp 0 (13 / 2 + 1)).const_mul (C * k.factorial))
    ((by have := measurable_deriv Phi; fun_prop : Measurable fun u : ℝ => u ^ k * deriv Phi u).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  refine Eventually.of_forall fun u hu => ?_
  have hu' : (0 : ℝ) < u := hu
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu'.le k)]
  have h4 : u ^ k ≤ k.factorial * Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu'.le k
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at this
    linarith
  have h3 := hC u hu'
  calc u ^ k * |deriv Phi u| ≤ (k.factorial * Real.exp u) * (C * Real.exp (13 * u / 2 - Real.pi * Real.exp (2 * u))) := by
        gcongr
    _ = C * k.factorial * Real.exp (0 * u ^ 2 + (13 / 2 + 1) * u - Real.pi * Real.exp (2 * u)) := by
        rw [show (k.factorial * Real.exp u) * (C * Real.exp (13 * u / 2 - Real.pi * Real.exp (2 * u))) =
          C * k.factorial * (Real.exp u * Real.exp (13 * u / 2 - Real.pi * Real.exp (2 * u))) by ring,
          ← Real.exp_add]
        congr 2; ring

theorem tendsto_pow_mul_Phi_zero (k : ℕ) :
    Tendsto (fun t => t ^ (k + 1) * Phi t) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := abs_Phi_le
  have hlim : Tendsto (fun t : ℝ => C * |t| ^ (k + 1)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => C * |t| ^ (k + 1)) (𝓝 0) (𝓝 (C * |0| ^ (k + 1))) :=
      (continuous_const.mul (continuous_abs.pow (k + 1))).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : (0 : ℝ) < t := ht
  rw [Real.norm_eq_abs, abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC t ht'.le) (by positivity)

theorem tendsto_pow_mul_Phi_atTop (k : ℕ) : Tendsto (fun t => t ^ k * Phi t) atTop (𝓝 0) := by
  obtain ⟨C, hC0, hC⟩ := Phi_bound
  have hlim : Tendsto (fun t : ℝ => C * k.factorial * Real.exp (-t)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (C * k.factorial)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [poly_le_exp_two_mul 0 (13 / 2), eventually_gt_atTop 0] with t hpoly ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht.le k)]
  have h4 : t ^ k ≤ k.factorial * Real.exp t := by
    have := Real.pow_div_factorial_le_exp t ht.le k
    rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at this
    linarith
  have h3 := hC t ht.le
  have hC' : 0 ≤ C * k.factorial := by positivity
  calc t ^ k * |Phi t| ≤ (k.factorial * Real.exp t) * (C * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t))) := by
        gcongr
    _ = C * k.factorial * Real.exp (t + (9 * t / 2 - Real.pi * Real.exp (2 * t))) := by
        rw [Real.exp_add]; ring
    _ ≤ C * k.factorial * Real.exp (-t) := by
        gcongr
        nlinarith

/-- **The Turán inequalities for Pólya's kernel, from `PhiLogConcave`** (proved; the input is the hypothesis):
`(2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²` for every `n`, i.e. `b(m)² ≥ ((2m−1)/(2m+1)) b(m−1) b(m+1)` for `m ≥ 1`. -/
theorem turan_of_phiLogConcave (hq : PhiLogConcave) (n : ℕ) :
    (2 * n + 1) * b n * b (n + 2) ≤ (2 * n + 3) * b (n + 1) ^ 2 :=
  turan_of_monotone (f := Phi) (f' := deriv Phi)
    (fun _ ht => (hasDerivAt_Phi ht).differentiableAt.hasDerivAt)
    (fun t _ => Phi_pos t) integrableOn_pow_mul_Phi integrableOn_pow_mul_deriv_Phi
    tendsto_pow_mul_Phi_zero tendsto_pow_mul_Phi_atTop hq n

/-- …and so, from `PhiLogConcave`, every degree-2 Jensen polynomial `J^{2,n}` of `Ξ` is hyperbolic. -/
theorem jensen_two_hyperbolic_of_phiLogConcave (hq : PhiLogConcave) (n : ℕ) :
    Hyperbolic (jensenPoly 2 n) :=
  (hyperbolic_two_iff_turan n).mpr (turan_of_phiLogConcave hq n)

/-! ## §8  Skeleton: the literature statements not proved here (each `sorry` is marked, exact, and named in NOTES.md) -/

/-- **SKELETON (Csordas–Norfolk–Varga 1986, key lemma).**  `log Φ(√s)` is concave on `(0, ∞)`.  Not proved here: it needs
`Φ''` termwise and a uniform inequality on all of `(0, ∞)` (the `n = 1` term dominates for large `t`; near `t = 0` the
balance is delicate, cf. `Φ'(0) = 0` with the `n = 1` term of `Φ'` positive on `(0, 0.0023)`). -/
theorem phi_logConcave : PhiLogConcave := by
  sorry

/-- **The Turán inequalities (CNV 1986), non-strict form**, modulo the skeleton `phi_logConcave` only. -/
theorem turan (n : ℕ) : (2 * n + 1) * b n * b (n + 2) ≤ (2 * n + 3) * b (n + 1) ^ 2 :=
  turan_of_phiLogConcave phi_logConcave n

/-- **SKELETON (Pólya 1926).**  `Φ'(u) < 0` on `0 < u < 1/100` (the range `u ≥ 1/100` is `deriv_Phi_neg_of_ge`, proved). -/
theorem deriv_Phi_neg_of_lt {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 100) : deriv Phi u < 0 := by
  sorry

/-- Pólya: `Φ' < 0` on `(0, ∞)` (proved for `u ≥ 1/100`; the skeleton `deriv_Phi_neg_of_lt` below it). -/
theorem deriv_Phi_neg {u : ℝ} (hu : 0 < u) : deriv Phi u < 0 := by
  rcases lt_or_ge u (1 / 100) with h | h
  · exact deriv_Phi_neg_of_lt hu h
  · exact deriv_Phi_neg_of_ge h

/-- **SKELETON (Pólya 1927 / Jensen 1913, the converse direction).**  RH implies every Jensen polynomial of `Ξ` is
hyperbolic.  Needs the Laguerre–Pólya class: Hadamard's product for `Ξ` (genus 0 in `-z²`), closure of LP under `d/dx`,
and Jensen's theorem that `J^{d,0}` of an LP function is hyperbolic (Pólya–Schur multiplier sequences).  None of it is in
Mathlib at the pin. -/
theorem jensen_hyperbolic_of_rh (h : _root_.RiemannHypothesis) (d n : ℕ) : Hyperbolic (jensenPoly d n) := by
  sorry

/-- **Pólya's criterion**: RH iff every Jensen polynomial of `Ξ` is hyperbolic.  `←` is proved
(`rh_of_jensen_hyperbolic`, shift `0` suffices); `→` is the skeleton `jensen_hyperbolic_of_rh`. -/
theorem rh_iff_jensen_hyperbolic :
    _root_.RiemannHypothesis ↔ ∀ d n : ℕ, Hyperbolic (jensenPoly d n) :=
  ⟨fun h d n => jensen_hyperbolic_of_rh h d n, fun h => rh_of_jensen_hyperbolic fun d _ => h d 0⟩

/-- **SKELETON (Griffin–Ono–Rolen–Zagier 2019, Theorem 1).**  For each degree `d`, `J^{d,n}` is hyperbolic for all
sufficiently large shifts `n`.  (Their `γ` is this file's `γ`: `ξ(1/2 + z) = Σ γ(m) z^{2m}/m!`.)  Proof: the
renormalised `J^{d,n}` converge to the Hermite polynomial `H_d`, which has distinct real roots, using the asymptotics of
`γ(n)` from the saddle-point analysis of the `Φ`-moments; not formalised here (NOTES.md §5). -/
theorem gorz (d : ℕ) : ∃ N : ℕ, ∀ n, N ≤ n → Hyperbolic (jensenPoly d n) := by
  sorry

end RH.Jensen
