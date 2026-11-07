import Mathlib
import Vendor.Nov01.Polya
import Theorems.Thm_RH_Thesis_Polya_iteratedDeriv_xiLine_even
import Theorems.Thm_RH_Thesis_Polya_iteratedDeriv_xiLine_odd
import Theorems.Thm_RH_Thesis_Polya_HZero_polya_even
import Theorems.Thm_RH_DLadder_Low_mellin_P2reg_eq_zero_iff_zeta
import Theorems.Thm_RH_DLadder_Four_mellin_P4reg_eq_zero_iff_zeta
import Theorems.Thm_RH_DLadder_mellin_P8reg_eq_zero_iff_zeta
import Theorems.Thm_RH_Hardy_hardy_zeta
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_DLadder_Low_grh_strip_of_d2_lines
import Theorems.Thm_RH_DLadder_Low_d2_lines_of_rh
import Theorems.Thm_RH_DLadder_Four_rh_strip_of_d4_lines
import Theorems.Thm_RH_DLadder_Four_d4_lines_of_rh
import Theorems.Thm_RH_DLadder_rh_strip_of_e8_lines
import Theorems.Thm_RH_DLadder_e8_lines_of_rh

-- Intake (not built), 2026-11-05: scratch file work_hammer/JensenClosed.lean of the hammer session (Tom: "hammer in lean",
-- "scratch pad is dangerous intake is our layer"), laid under namespace RH.Plans.Hammer.JensenClosed; `#print axioms` lines dropped.
-- OPEN: this file carries two skeleton sorries, jensen_hyperbolic_of_rh and gorz, off the RH path.

namespace RH.Plans.Hammer.JensenClosed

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

/-! ## §7½  `PhiLogConcave`, proved: a verbatim copy of the body of `LogConcave.lean` (namespace `RH.Jensen.LC`),
kept in sync by `certgen/plug.py` -/

namespace LC

open Filter Topology

/-! ## §A  Polynomials as coefficient lists (Horner form) -/

/-- `pl [c₀, c₁, …] y = c₀ + c₁ y + c₂ y² + …` (Horner). -/
noncomputable def pl : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => c + y * pl cs y

/-- The derivative of `pl cs`. -/
noncomputable def plD : List ℝ → ℝ → ℝ
  | [], _ => 0
  | _ :: cs, y => pl cs y + y * plD cs y

/-- The absolute-value polynomial. -/
def absL (cs : List ℝ) : List ℝ := cs.map abs

@[simp] theorem pl_nil (y : ℝ) : pl [] y = 0 := rfl
@[simp] theorem pl_cons (c : ℝ) (cs : List ℝ) (y : ℝ) : pl (c :: cs) y = c + y * pl cs y := rfl
@[simp] theorem plD_nil (y : ℝ) : plD [] y = 0 := rfl
@[simp] theorem plD_cons (c : ℝ) (cs : List ℝ) (y : ℝ) : plD (c :: cs) y = pl cs y + y * plD cs y := rfl
@[simp] theorem absL_nil : absL [] = [] := rfl
@[simp] theorem absL_cons (c : ℝ) (cs : List ℝ) : absL (c :: cs) = |c| :: absL cs := rfl

theorem hasDerivAt_pl (cs : List ℝ) (y : ℝ) : HasDerivAt (pl cs) (plD cs y) y := by
  induction cs with
  | nil =>
    rw [show pl [] = fun _ => (0 : ℝ) from funext fun _ => rfl]
    exact hasDerivAt_const y (0 : ℝ)
  | cons c cs ih =>
    have h := (hasDerivAt_const y c).add ((hasDerivAt_id y).mul ih)
    rw [show pl (c :: cs) = fun y => c + id y * pl cs y from funext fun _ => rfl]
    refine h.congr_deriv ?_
    simp

theorem pl_absL_nonneg (cs : List ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ pl (absL cs) y := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [absL_cons, pl_cons]; have := abs_nonneg c; positivity

theorem plD_absL_nonneg (cs : List ℝ) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ plD (absL cs) y := by
  induction cs with
  | nil => simp
  | cons c cs ih => simp only [absL_cons, plD_cons]; have := pl_absL_nonneg cs hy; positivity

theorem abs_pl_le (cs : List ℝ) {y : ℝ} (hy : 0 ≤ y) : |pl cs y| ≤ pl (absL cs) y := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [absL_cons, pl_cons]
    calc |c + y * pl cs y| ≤ |c| + |y * pl cs y| := abs_add_le _ _
      _ = |c| + y * |pl cs y| := by rw [abs_mul, abs_of_nonneg hy]
      _ ≤ |c| + y * pl (absL cs) y := by gcongr

theorem pl_absL_mono (cs : List ℝ) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    pl (absL cs) y ≤ pl (absL cs) z := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [absL_cons, pl_cons]
    have h0 := pl_absL_nonneg cs hy
    have : y * pl (absL cs) y ≤ z * pl (absL cs) z := mul_le_mul hyz ih h0 (by linarith)
    linarith

theorem plD_absL_mono (cs : List ℝ) {y z : ℝ} (hy : 0 ≤ y) (hyz : y ≤ z) :
    plD (absL cs) y ≤ plD (absL cs) z := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [absL_cons, plD_cons]
    have h0 := plD_absL_nonneg cs hy
    have h1 := pl_absL_mono cs hy hyz
    have : y * plD (absL cs) y ≤ z * plD (absL cs) z := mul_le_mul hyz ih h0 (by linarith)
    linarith

/-- Scaling: `pl |cs| (λ y) ≤ λ^len · pl |cs| y` for `λ ≥ 1`, `y ≥ 0`. -/
theorem pl_absL_scale (cs : List ℝ) {l y : ℝ} (hl : 1 ≤ l) (hy : 0 ≤ y) :
    pl (absL cs) (l * y) ≤ l ^ cs.length * pl (absL cs) y := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [absL_cons, pl_cons, List.length_cons]
    have hl0 : 0 ≤ l := by linarith
    have h0 := pl_absL_nonneg cs hy
    have hp1 : 1 ≤ l ^ (cs.length + 1) := one_le_pow₀ hl
    have hc := abs_nonneg c
    calc |c| + l * y * pl (absL cs) (l * y) ≤ |c| + l * y * (l ^ cs.length * pl (absL cs) y) := by
          gcongr
      _ = |c| + l ^ (cs.length + 1) * (y * pl (absL cs) y) := by ring
      _ ≤ l ^ (cs.length + 1) * |c| + l ^ (cs.length + 1) * (y * pl (absL cs) y) := by
          nlinarith
      _ = _ := by ring

/-- Growth: `|pl cs y| ≤ (Σ|cᵢ|) (1+y)^len` on `y ≥ 0`. -/
theorem pl_absL_le_pow (cs : List ℝ) {y : ℝ} (hy : 0 ≤ y) :
    pl (absL cs) y ≤ pl (absL cs) 1 * (1 + y) ^ cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [absL_cons, pl_cons, List.length_cons, one_mul]
    have h0 := pl_absL_nonneg cs hy
    have h1 : 0 ≤ pl (absL cs) 1 := pl_absL_nonneg cs zero_le_one
    have hc := abs_nonneg c
    have hp : 1 ≤ (1 + y) ^ cs.length := one_le_pow₀ (by linarith)
    have hp' : 0 ≤ (1 + y) ^ cs.length := by positivity
    rw [pow_succ]
    have a1 : |c| ≤ |c| * ((1 + y) ^ cs.length * (1 + y)) :=
      le_mul_of_one_le_right hc (by nlinarith)
    have a2 : y * pl (absL cs) y ≤ pl (absL cs) 1 * ((1 + y) ^ cs.length * (1 + y)) :=
      calc y * pl (absL cs) y ≤ y * (pl (absL cs) 1 * (1 + y) ^ cs.length) := mul_le_mul_of_nonneg_left ih hy
        _ ≤ (1 + y) * (pl (absL cs) 1 * (1 + y) ^ cs.length) := by nlinarith [mul_nonneg h1 hp']
        _ = _ := by ring
    rw [add_mul]
    linarith

/-- Lipschitz bound on `[0, R]`. -/
theorem abs_pl_sub_le (cs : List ℝ) {y z R : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hyR : y ≤ R) (hzR : z ≤ R) :
    |pl cs y - pl cs z| ≤ |y - z| * plD (absL cs) R := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [absL_cons, plD_cons, pl_cons]
    have hR : 0 ≤ R := le_trans hy hyR
    have e : c + y * pl cs y - (c + z * pl cs z) = (y - z) * pl cs y + z * (pl cs y - pl cs z) := by ring
    rw [e]
    have h1 : |pl cs y| ≤ pl (absL cs) R := (abs_pl_le cs hy).trans (pl_absL_mono cs hy hyR)
    have h2 := plD_absL_nonneg cs hR
    calc |(y - z) * pl cs y + z * (pl cs y - pl cs z)|
        ≤ |(y - z) * pl cs y| + |z * (pl cs y - pl cs z)| := abs_add_le _ _
      _ = |y - z| * |pl cs y| + z * |pl cs y - pl cs z| := by rw [abs_mul, abs_mul, abs_of_nonneg hz]
      _ ≤ |y - z| * pl (absL cs) R + R * (|y - z| * plD (absL cs) R) := by
          gcongr
      _ = |y - z| * (pl (absL cs) R + R * plD (absL cs) R) := by ring

/-- An upper bound for `pl cs s` on `0 ≤ s ≤ w` (Horner with sign tracking). -/
noncomputable def plUp : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, w => c + max 0 (w * plUp cs w)

@[simp] theorem plUp_nil (w : ℝ) : plUp [] w = 0 := rfl
@[simp] theorem plUp_cons (c : ℝ) (cs : List ℝ) (w : ℝ) : plUp (c :: cs) w = c + max 0 (w * plUp cs w) := rfl

theorem pl_le_plUp (cs : List ℝ) {s w : ℝ} (hs : 0 ≤ s) (hsw : s ≤ w) : pl cs s ≤ plUp cs w := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [pl_cons, plUp_cons]
    have : s * pl cs s ≤ max 0 (w * plUp cs w) := by
      rcases le_total 0 (plUp cs w) with h | h
      · calc s * pl cs s ≤ s * plUp cs w := mul_le_mul_of_nonneg_left ih hs
          _ ≤ w * plUp cs w := mul_le_mul_of_nonneg_right hsw h
          _ ≤ _ := le_max_right _ _
      · calc s * pl cs s ≤ s * plUp cs w := mul_le_mul_of_nonneg_left ih hs
          _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs h
          _ ≤ _ := le_max_left _ _
    linarith

/-- Nonnegative coefficients give a nonnegative polynomial on `s ≥ 0`. -/
theorem pl_nonneg_of_coeffs (cs : List ℝ) (hc : ∀ c ∈ cs, 0 ≤ c) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pl cs s := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    simp only [pl_cons]
    have h1 := hc c (by simp)
    have h2 := ih (fun d hd => hc d (by simp [hd]))
    positivity

/-! ## §B  The generic term `π n² e^{5u/2} p(π n² e^{2u}) e^{−π n² e^{2u}}` and its derivative -/

/-- The generic term. -/
noncomputable def gT (p : ℝ → ℝ) (u : ℝ) (n : ℕ) : ℝ :=
  Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) * p (Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)) *
    Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))

/-- The generic series. -/
noncomputable def gS (p : ℝ → ℝ) (u : ℝ) : ℝ := ∑' n, gT p u n

theorem hasDerivAt_gT {p p' q : ℝ → ℝ} (hp : ∀ y, HasDerivAt p (p' y) y)
    (hq : ∀ y, q y = 5 / 2 * p y + 2 * y * (p' y - p y)) (n : ℕ) (u : ℝ) :
    HasDerivAt (fun u => gT p u n) (gT q u n) u := by
  set c := Real.pi * (n : ℝ) ^ 2 with hc
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * u) * (2 * 1)) u :=
    ((hasDerivAt_id' u).const_mul 2).exp
  have hY : HasDerivAt (fun u : ℝ => c * Real.exp (2 * u)) (c * (Real.exp (2 * u) * (2 * 1))) u :=
    h2.const_mul c
  have h5 : HasDerivAt (fun x : ℝ => Real.exp (5 * x / 2)) (Real.exp (5 * u / 2) * (5 * 1 / 2)) u :=
    (((hasDerivAt_id' u).const_mul 5).div_const 2).exp
  have hpY : HasDerivAt (fun u => p (c * Real.exp (2 * u))) (p' (c * Real.exp (2 * u)) *
      (c * (Real.exp (2 * u) * (2 * 1)))) u := (hp (c * Real.exp (2 * u))).comp u hY
  have hE := hY.neg.exp
  have hA := ((h5.const_mul c).mul hpY).mul hE
  unfold gT
  rw [← hc]
  refine hA.congr_deriv ?_
  rw [hq]
  simp only [Pi.neg_apply, Pi.mul_apply]
  ring

/-- `e^{2u} ≥ 1/2` for `u > −1/4`. -/
theorem exp_two_mul_ge_half {u : ℝ} (hu : -1 / 4 < u) : 1 / 2 ≤ Real.exp (2 * u) := by
  have h1 : Real.exp (-1 / 2) ≤ Real.exp (2 * u) := Real.exp_le_exp.mpr (by linarith)
  have h2 : (1 : ℝ) / 2 ≤ Real.exp (-1 / 2) := by
    have := Real.add_one_le_exp (-1 / 2 : ℝ)
    linarith
  linarith

/-- The majorant: `|gT q u n| ≤ M e^{−n/2}` on `u > −1/4`. -/
theorem abs_gT_le {q : ℝ → ℝ} {A : ℝ} {N : ℕ} (hA : 0 ≤ A) (hq : ∀ Y, 0 ≤ Y → |q Y| ≤ A * (1 + Y) ^ N)
    {u : ℝ} (hu : -1 / 4 < u) (n : ℕ) :
    |gT q u n| ≤ (2 * A * ((N + 3).factorial * 2 ^ (N + 3) * Real.exp (1 / 2))) *
      ((n : ℝ) ^ 0 * Real.exp (-(1 / 2) * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gT]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Y := Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) with hYdef
  have hE := exp_two_mul_ge_half hu
  have hEpos := Real.exp_pos (2 * u)
  have hpi := Real.pi_gt_three
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have hY0 : 0 ≤ Y := by positivity
  -- `π n² e^{5u/2} ≤ 2 (1+Y)³`
  have hpre : Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) ≤ 2 * (1 + Y) ^ 3 := by
    have ha : Real.pi * (n : ℝ) ^ 2 ≤ 2 * Y := by
      rw [hYdef]; have : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
      nlinarith
    have hb : Real.exp (5 * u / 2) ≤ 1 + Y ^ 2 := by
      rcases le_total u 0 with h | h
      · have : Real.exp (5 * u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        nlinarith [sq_nonneg Y]
      · have h1 : Real.exp (5 * u / 2) ≤ Real.exp (2 * u) ^ 2 := by
          rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by push_cast; linarith)
        have h2 : Real.exp (2 * u) ≤ Y := by
          rw [hYdef]
          have : 1 ≤ Real.pi * (n : ℝ) ^ 2 := by nlinarith
          nlinarith
        have h3 : Real.exp (2 * u) ^ 2 ≤ Y ^ 2 := by gcongr
        linarith
    have hpn : 0 ≤ Real.pi * (n : ℝ) ^ 2 := by positivity
    calc Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) ≤ (2 * Y) * (1 + Y ^ 2) :=
          mul_le_mul ha hb (Real.exp_pos _).le (by positivity)
      _ ≤ 2 * (1 + Y) ^ 3 := by nlinarith [sq_nonneg Y]
  -- `(1+Y)^M e^{−Y} ≤ M! 2^M e^{1/2} e^{−Y/2}`
  have hM : (1 + Y) ^ (N + 3) ≤ (N + 3).factorial * 2 ^ (N + 3) * Real.exp (1 / 2) * Real.exp (Y / 2) := by
    have h := Real.pow_div_factorial_le_exp ((1 + Y) / 2) (by positivity) (N + 3)
    have hf : (0 : ℝ) < (N + 3).factorial := by exact_mod_cast (N + 3).factorial_pos
    rw [div_le_iff₀ hf, div_pow] at h
    have e : Real.exp ((1 + Y) / 2) = Real.exp (1 / 2) * Real.exp (Y / 2) := by
      rw [← Real.exp_add]; ring_nf
    rw [e] at h
    have h2 : (0 : ℝ) < 2 ^ (N + 3) := by positivity
    rw [div_le_iff₀ h2] at h
    linarith
  have hYn : (n : ℝ) ≤ Y := by
    rw [hYdef]
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 1 ≤ Real.pi * Real.exp (2 * u) := by nlinarith
    calc (n : ℝ) ≤ (n : ℝ) ^ 2 := h1
      _ = 1 * (n : ℝ) ^ 2 := by ring
      _ ≤ (Real.pi * Real.exp (2 * u)) * (n : ℝ) ^ 2 := by gcongr
      _ = _ := by ring
  unfold gT
  rw [← hYdef]
  have hqY := hq Y hY0
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)),
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (Y / 2) * Real.exp (-Y) ≤ Real.exp (-(1 / 2) * n) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  have hP : 0 ≤ (1 + Y) ^ N := by positivity
  calc Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) * |q Y| * Real.exp (-Y)
      ≤ (2 * (1 + Y) ^ 3) * (A * (1 + Y) ^ N) * Real.exp (-Y) := by gcongr
    _ = 2 * A * ((1 + Y) ^ (N + 3) * Real.exp (-Y)) := by ring
    _ ≤ 2 * A * (((N + 3).factorial * 2 ^ (N + 3) * Real.exp (1 / 2) * Real.exp (Y / 2)) * Real.exp (-Y)) := by
        gcongr
    _ = 2 * A * ((N + 3).factorial * 2 ^ (N + 3) * Real.exp (1 / 2)) * (Real.exp (Y / 2) * Real.exp (-Y)) := by
        ring
    _ ≤ 2 * A * ((N + 3).factorial * 2 ^ (N + 3) * Real.exp (1 / 2)) * Real.exp (-(1 / 2) * n) := by
        gcongr
    _ = _ := by simp

theorem summable_gT {q : ℝ → ℝ} {A : ℝ} {N : ℕ} (hA : 0 ≤ A) (hq : ∀ Y, 0 ≤ Y → |q Y| ≤ A * (1 + Y) ^ N)
    {u : ℝ} (hu : -1 / 4 < u) : Summable (gT q u) :=
  Summable.of_norm_bounded ((Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : (0 : ℝ) < 1 / 2)).mul_left _)
    (fun n => by rw [Real.norm_eq_abs]; exact abs_gT_le hA hq hu n)

/-- **Termwise differentiation of the generic series** on `u > −1/4`. -/
theorem hasDerivAt_gS {p p' q : ℝ → ℝ} (hp : ∀ y, HasDerivAt p (p' y) y)
    (hq : ∀ y, q y = 5 / 2 * p y + 2 * y * (p' y - p y))
    {Ap Aq : ℝ} {Np Nq : ℕ} (hAp : 0 ≤ Ap) (hpb : ∀ Y, 0 ≤ Y → |p Y| ≤ Ap * (1 + Y) ^ Np)
    (hAq : 0 ≤ Aq) (hqb : ∀ Y, 0 ≤ Y → |q Y| ≤ Aq * (1 + Y) ^ Nq) {u : ℝ} (hu : -1 / 4 < u) :
    HasDerivAt (gS p) (gS q u) u := by
  have hfun : gS p = fun z => ∑' n, gT p z n := rfl
  rw [hfun]
  exact hasDerivAt_tsum_of_isPreconnected
    ((Real.summable_pow_mul_exp_neg_nat_mul 0 (by norm_num : (0 : ℝ) < 1 / 2)).mul_left _)
    isOpen_Ioi isPreconnected_Ioi (fun n y _ => hasDerivAt_gT hp hq n y)
    (fun n y hy => by rw [Real.norm_eq_abs]; exact abs_gT_le hAq hqb hy n)
    (show (0 : ℝ) ∈ Set.Ioi (-1 / 4) by norm_num) (summable_gT hAp hpb (by norm_num)) hu

/-- The list version: `pl cs` satisfies the growth hypothesis. -/
theorem pl_growth (cs : List ℝ) : ∀ Y, 0 ≤ Y → |pl cs Y| ≤ pl (absL cs) 1 * (1 + Y) ^ cs.length :=
  fun _ hY => (abs_pl_le cs hY).trans (pl_absL_le_pow cs hY)

theorem hasDerivAt_gS_pl {cs ds : List ℝ}
    (hq : ∀ y, pl ds y = 5 / 2 * pl cs y + 2 * y * (plD cs y - pl cs y)) {u : ℝ} (hu : -1 / 4 < u) :
    HasDerivAt (gS (pl cs)) (gS (pl ds) u) u :=
  hasDerivAt_gS (hasDerivAt_pl cs) hq (pl_absL_nonneg cs zero_le_one) (pl_growth cs)
    (pl_absL_nonneg ds zero_le_one) (pl_growth ds) hu

/-! ## §C  The kernel's derivatives `S k = Φ^{(k)}`, and evenness -/

/-- The coefficient lists of `p₀ … p₆`, where `p₀ = 2y − 3` and `p_{k+1} = (5/2) p_k + 2y (p_k' − p_k)`. -/
noncomputable def cs : ℕ → List ℝ
  | 0 => [-3, 2]
  | 1 => [-15 / 2, 15, -4]
  | 2 => [-75 / 4, 165 / 2, -56, 8]
  | 3 => [-375 / 8, 1635 / 4, -529, 180, -16]
  | 4 => [-1875 / 16, 15465 / 8, -4256, 2588, -528, 32]
  | 5 => [-9375 / 32, 142935 / 16, -126121 / 4, 30510, -10720, 1456, -64]
  | 6 => [-46875 / 64, 1305165 / 32, -445627 / 2, 644791 / 2, -173580, 39640, -3840, 128]
  | _ => []

theorem cs_step (k : ℕ) (hk : k ≤ 5) (y : ℝ) :
    pl (cs (k + 1)) y = 5 / 2 * pl (cs k) y + 2 * y * (plD (cs k) y - pl (cs k) y) := by
  interval_cases k <;> simp only [cs, pl_cons, pl_nil, plD_cons, plD_nil] <;> ring

/-- `S k = Φ^{(k)}` as a series. -/
noncomputable def S (k : ℕ) (u : ℝ) : ℝ := gS (pl (cs k)) u

theorem hasDerivAt_S {k : ℕ} (hk : k ≤ 5) {u : ℝ} (hu : -1 / 4 < u) :
    HasDerivAt (S k) (S (k + 1) u) u :=
  hasDerivAt_gS_pl (cs_step k hk) hu

theorem Phi_eq_S0 : RH.Thesis.Polya.Phi = S 0 := by
  funext u
  show (∑' n : ℕ, _) = ∑' n, gT (pl (cs 0)) u n
  congr 1
  funext n
  unfold gT
  simp only [cs, pl_cons, pl_nil]
  rw [show Real.exp (9 * u / 2) = Real.exp (5 * u / 2) * Real.exp (2 * u) by
    rw [← Real.exp_add]; ring_nf]
  ring

theorem S0_even (u : ℝ) : S 0 (-u) = S 0 u := by
  rw [← Phi_eq_S0]; exact RH.Thesis.Polya.HZero.polya_even u

/-- Parity transfers through a derivative. -/
theorem parity_deriv {f g : ℝ → ℝ} {a s : ℝ} (hf : ∀ u, |u| < a → f (-u) = s * f u)
    (hg : ∀ u, |u| < a → HasDerivAt f (g u) u) : ∀ u, |u| < a → g (-u) = -s * g u := by
  intro u hu
  have hu' : |-u| < a := by rwa [abs_neg]
  have h1 : HasDerivAt (fun v => f (-v)) (g (-u) * (-1)) u :=
    (hg (-u) hu').comp u (hasDerivAt_neg u)
  have hev : (fun v => f (-v)) =ᶠ[𝓝 u] (fun v => s * f v) := by
    have ho : IsOpen {v : ℝ | |v| < a} := isOpen_lt continuous_abs continuous_const
    filter_upwards [ho.mem_nhds hu] with v hv
    exact hf v hv
  have h2 : HasDerivAt (fun v => s * f v) (g (-u) * (-1)) u := h1.congr_of_eventuallyEq hev.symm
  have h3 : HasDerivAt (fun v => s * f v) (s * g u) u := (hg u hu).const_mul s
  have := h2.unique h3
  linarith

theorem S_parity : ∀ k : ℕ, k ≤ 5 → ∀ u, |u| < 1 / 4 → S k (-u) = (-1) ^ k * S k u := by
  intro k
  induction k with
  | zero => intro _ u _; simpa using S0_even u
  | succ k ih =>
    intro hk u hu
    have h := parity_deriv (f := S k) (g := S (k + 1)) (a := 1 / 4) (s := (-1) ^ k)
      (ih (by omega)) (fun v hv => hasDerivAt_S (by omega) (by
        have := (abs_lt.mp hv).1; linarith)) u hu
    rw [h, pow_succ]; ring

theorem S_odd_zero {k : ℕ} (hk : k ≤ 5) (hodd : Odd k) : S k 0 = 0 := by
  have h := S_parity k hk 0 (by norm_num)
  rw [neg_zero, hodd.neg_one_pow] at h
  linarith

theorem S1_zero : S 1 0 = 0 := S_odd_zero (by norm_num) (by decide)
theorem S3_zero : S 3 0 = 0 := S_odd_zero (by norm_num) (by decide)
theorem S5_zero : S 5 0 = 0 := S_odd_zero (by norm_num) (by decide)

/-! ## §D  Splitting off the first terms; the tail bound -/

/-- `y = π e^{2u}`. -/
noncomputable def Yv (u : ℝ) : ℝ := Real.pi * Real.exp (2 * u)

/-- The common factor `K = π e^{5u/2} e^{−y}`. -/
noncomputable def Kf (u : ℝ) : ℝ := Real.pi * Real.exp (5 * u / 2) * Real.exp (-Yv u)

theorem Kf_pos (u : ℝ) : 0 < Kf u := by unfold Kf; have := Real.pi_pos; positivity

theorem Yv_pos (u : ℝ) : 0 < Yv u := by unfold Yv; have := Real.pi_pos; positivity

/-- The normalised term `n² p(n² y) e^{−(n²−1) y}`. -/
noncomputable def fN (p : ℝ → ℝ) (y : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * p ((n : ℝ) ^ 2 * y) * Real.exp (-(((n : ℝ) ^ 2 - 1) * y))

theorem gT_eq (p : ℝ → ℝ) (u : ℝ) (n : ℕ) : gT p u n = Kf u * fN p (Yv u) n := by
  unfold gT Kf fN Yv
  rw [show Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u) = (n : ℝ) ^ 2 * (Real.pi * Real.exp (2 * u)) by ring,
    show -((n : ℝ) ^ 2 * (Real.pi * Real.exp (2 * u))) =
      -(Real.pi * Real.exp (2 * u)) + -(((n : ℝ) ^ 2 - 1) * (Real.pi * Real.exp (2 * u))) by ring,
    Real.exp_add]
  ring

/-- The tail term bound: for `n = j + m`, `|fN| ≤ m² |p|(m² y) e^{−(m²−1)y} · q^j`. -/
theorem abs_fN_le (c : List ℝ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 ≤ y) (j : ℕ) :
    |fN (pl c) y (j + m)| ≤ ((m : ℝ) ^ 2 * pl (absL c) ((m : ℝ) ^ 2 * y) *
        Real.exp (-(((m : ℝ) ^ 2 - 1) * y))) *
      Real.exp (-((2 * m + 1) * y - 2 * (c.length + 1) / m)) ^ j := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set n : ℝ := ((j + m : ℕ) : ℝ) with hn
  have hnm : n = j + m := by rw [hn]; push_cast; ring
  set l : ℝ := (n / m) ^ 2 with hl
  have hl1 : 1 ≤ l := by
    rw [hl]; have : 1 ≤ n / m := by rw [le_div_iff₀ hm0, hnm]; have := j.cast_nonneg (α := ℝ); linarith
    nlinarith
  have hn2 : n ^ 2 * y = l * ((m : ℝ) ^ 2 * y) := by rw [hl]; field_simp
  unfold fN
  rw [← hn]
  have hpa := abs_pl_le c (show 0 ≤ n ^ 2 * y by positivity)
  have hsc := pl_absL_scale c hl1 (show 0 ≤ (m : ℝ) ^ 2 * y by positivity)
  rw [← hn2] at hsc
  -- `l^{L+1} ≤ e^{2(L+1) j/m}`
  have hnm' : n / m ≤ Real.exp (j / m) := by
    have := Real.add_one_le_exp ((j : ℝ) / m)
    rw [hnm]; rw [show ((j : ℝ) + m) / m = j / m + 1 by field_simp]; linarith
  have hlpow : l ^ (c.length + 1) ≤ Real.exp (2 * (c.length + 1) * j / m) := by
    rw [hl, ← pow_mul]
    have h0 : 0 ≤ n / m := by rw [hnm]; positivity
    calc (n / m) ^ (2 * (c.length + 1)) ≤ Real.exp (j / m) ^ (2 * (c.length + 1)) := by gcongr
      _ = Real.exp (2 * (c.length + 1) * j / m) := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hexp : Real.exp (-((n ^ 2 - 1) * y)) ≤
      Real.exp (-(((m : ℝ) ^ 2 - 1) * y)) * Real.exp (-((2 * m + 1) * j * y)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have hj : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
        nlinarith
    rw [hnm]; nlinarith
  have hq : Real.exp (-((2 * m + 1) * y - 2 * (c.length + 1) / m)) ^ j =
      Real.exp (2 * (c.length + 1) * j / m) * Real.exp (-((2 * m + 1) * j * y)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; field_simp; ring
  rw [hq, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ n ^ 2), abs_of_pos (Real.exp_pos _)]
  have hpa0 := pl_absL_nonneg c (show 0 ≤ (m : ℝ) ^ 2 * y by positivity)
  have hn2' : n ^ 2 = (m : ℝ) ^ 2 * l := by rw [hl]; field_simp
  calc n ^ 2 * |pl c (n ^ 2 * y)| * Real.exp (-((n ^ 2 - 1) * y))
      ≤ n ^ 2 * (l ^ c.length * pl (absL c) ((m : ℝ) ^ 2 * y)) *
          (Real.exp (-(((m : ℝ) ^ 2 - 1) * y)) * Real.exp (-((2 * m + 1) * j * y))) := by
        gcongr; exact hpa.trans hsc
    _ = (m : ℝ) ^ 2 * pl (absL c) ((m : ℝ) ^ 2 * y) * Real.exp (-(((m : ℝ) ^ 2 - 1) * y)) *
          l ^ (c.length + 1) * Real.exp (-((2 * m + 1) * j * y)) := by rw [hn2', pow_succ]; ring
    _ ≤ (m : ℝ) ^ 2 * pl (absL c) ((m : ℝ) ^ 2 * y) * Real.exp (-(((m : ℝ) ^ 2 - 1) * y)) *
          Real.exp (2 * (c.length + 1) * j / m) * Real.exp (-((2 * m + 1) * j * y)) := by gcongr
    _ = _ := by ring

/-- **Splitting**: `gS (pl c) u = K · (Σ_{n<m} fN n + ρ)` with the explicit tail bound. -/
theorem gS_split (c : List ℝ) {m : ℕ} (hm : 1 ≤ m) (u : ℝ) {q0 : ℝ} (hq0 : q0 < 1)
    (hq : Real.exp (-((2 * m + 1) * Yv u - 2 * (c.length + 1) / m)) ≤ q0) :
    ∃ ρ : ℝ, |ρ| ≤ (m : ℝ) ^ 2 * pl (absL c) ((m : ℝ) ^ 2 * Yv u) *
        Real.exp (-(((m : ℝ) ^ 2 - 1) * Yv u)) / (1 - q0) ∧
      gS (pl c) u = Kf u * (∑ n ∈ Finset.range m, fN (pl c) (Yv u) n + ρ) := by
  set y := Yv u
  have hy : 0 ≤ y := (Yv_pos u).le
  set C := (m : ℝ) ^ 2 * pl (absL c) ((m : ℝ) ^ 2 * y) * Real.exp (-(((m : ℝ) ^ 2 - 1) * y)) with hC
  set q := Real.exp (-((2 * m + 1) * y - 2 * (c.length + 1) / m)) with hqdef
  have hC0 : 0 ≤ C := by have := pl_absL_nonneg c (show 0 ≤ (m : ℝ) ^ 2 * y by positivity); positivity
  have hq0' : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := lt_of_le_of_lt hq hq0
  have hgeo : HasSum (fun j : ℕ => C * q ^ j) (C * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0' hq1).mul_left C
  have hsumT : Summable (fun j => fN (pl c) y (j + m)) :=
    Summable.of_norm_bounded hgeo.summable (fun j => by rw [Real.norm_eq_abs]; exact abs_fN_le c hm hy j)
  have hsum : Summable (fN (pl c) y) := (summable_nat_add_iff m).mp hsumT
  refine ⟨∑' j, fN (pl c) y (j + m), ?_, ?_⟩
  · calc |∑' j, fN (pl c) y (j + m)| ≤ C * (1 - q)⁻¹ := by
          rw [← Real.norm_eq_abs]
          exact tsum_of_norm_bounded hgeo (fun j => by rw [Real.norm_eq_abs]; exact abs_fN_le c hm hy j)
      _ ≤ C / (1 - q0) := by
          rw [div_eq_mul_inv]; gcongr
  · unfold gS
    simp_rw [gT_eq]
    rw [tsum_mul_left, ← hsum.sum_add_tsum_nat_add m]

/-! ## §E  The reduction: `q` is monotone once `D = tΦΦ'' − tΦ'² − ΦΦ' ≤ 0` -/

/-- `D(t) = t Φ Φ'' − t Φ'² − Φ Φ'`. -/
noncomputable def Dfun (t : ℝ) : ℝ := t * S 0 t * S 2 t - t * S 1 t ^ 2 - S 0 t * S 1 t

theorem deriv_Phi_eq_S1 {t : ℝ} (ht : -1 / 4 < t) : deriv RH.Thesis.Polya.Phi t = S 1 t := by
  rw [Phi_eq_S0]; exact (hasDerivAt_S (by norm_num) ht).deriv

theorem monotone_of_D (hpos : ∀ t, 0 < t → 0 < S 0 t) (hD : ∀ t, 0 < t → Dfun t ≤ 0) :
    MonotoneOn (fun t => -deriv RH.Thesis.Polya.Phi t / (t * RH.Thesis.Polya.Phi t)) (Set.Ioi 0) := by
  have heq : Set.EqOn (fun t => -S 1 t / (t * S 0 t))
      (fun t => -deriv RH.Thesis.Polya.Phi t / (t * RH.Thesis.Polya.Phi t)) (Set.Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    simp only
    rw [deriv_Phi_eq_S1 (by linarith), Phi_eq_S0]
  refine MonotoneOn.congr ?_ heq
  have hder : ∀ t, 0 < t → HasDerivAt (fun t => -S 1 t / (t * S 0 t)) (-Dfun t / (t * S 0 t) ^ 2) t := by
    intro t ht
    have h1 := (hasDerivAt_S (k := 1) (by norm_num) (show -1 / 4 < t by linarith)).neg
    have h0 := hasDerivAt_S (k := 0) (by norm_num) (show -1 / 4 < t by linarith)
    have hd := (hasDerivAt_id t).mul h0
    have hne : t * S 0 t ≠ 0 := (mul_pos ht (hpos t ht)).ne'
    have := h1.div hd (by simpa using hne)
    refine this.congr_deriv ?_
    simp only [id, Dfun, Pi.mul_apply, Pi.neg_apply]
    norm_num
    ring
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => -Dfun t / (t * S 0 t) ^ 2) (convex_Ioi 0) ?_ ?_ ?_
  · intro t ht
    exact (hder t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    exact (hder t ht).hasDerivWithinAt
  · intro t ht
    rw [interior_Ioi] at ht
    have := hD t ht
    have : 0 ≤ -Dfun t := by linarith
    positivity

/-! ## §F  The analytic range `t ≥ 4/25`: the `n = 1` term dominates (Tom's log-log picture)

With `y = π e^{2t}` and `S_k = K (p_k(y) + ρ_k)`, the inequality `D ≤ 0` follows from
`G := (y − π)(σ₁² − σ₀σ₂) + (y + π) σ₀σ₁ ≥ 0` and `tanh t ≤ t` (i.e. `(y − π)/(y + π) ≤ t`).  `G ≥ 0` is a
polynomial inequality in `y` once `e^{−3y} ≤ 1/T₁₂(3y)` and `e^{−3y} ≤ ε₁`. -/

/-- `tanh t ≤ t` in the form `y − π ≤ t (y + π)`, `y = π e^{2t}`. -/
theorem tanh_le {t : ℝ} (ht : 0 ≤ t) : Yv t - Real.pi ≤ t * (Yv t + Real.pi) := by
  have hmono : MonotoneOn (fun t : ℝ => t * (Real.exp (2 * t) + 1) - (Real.exp (2 * t) - 1)) (Set.Ici 0) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => t * (Real.exp (2 * t) + 1) - (Real.exp (2 * t) - 1))
        (1 - Real.exp (2 * x) + 2 * x * Real.exp (2 * x)) x := by
      intro x
      have h2 : HasDerivAt (fun t : ℝ => Real.exp (2 * t)) (Real.exp (2 * x) * (2 * 1)) x :=
        ((hasDerivAt_id' x).const_mul 2).exp
      have := ((hasDerivAt_id' x).mul (h2.add_const 1)).sub (h2.sub_const 1)
      refine this.congr_deriv ?_
      ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun x => 1 - Real.exp (2 * x) + 2 * x * Real.exp (2 * x)) (convex_Ici 0) ?_ ?_ ?_
    · exact fun x _ => (hd x).continuousAt.continuousWithinAt
    · exact fun x _ => (hd x).hasDerivWithinAt
    · intro x _
      have h1 := Real.add_one_le_exp (-(2 * x))
      have h3 : Real.exp (-(2 * x)) * Real.exp (2 * x) = 1 := by rw [← Real.exp_add]; simp
      have h4 := Real.exp_pos (2 * x)
      nlinarith
  have h := hmono (Set.self_mem_Ici) ht ht
  simp only [mul_zero, Real.exp_zero, zero_mul, sub_self] at h
  unfold Yv
  have hp := Real.pi_pos
  nlinarith

/-- The `m = 2` splitting for `k ≤ 2`: `S k t = K (p_k(y) + ρ)`, `|ρ| ≤ (4000/999) |p_k|(4y) e^{−3y}`. -/
theorem S_split2 {k : ℕ} (hk : k ≤ 2) {t : ℝ} (hy : 4 ≤ Yv t) :
    ∃ ρ : ℝ, |ρ| ≤ 4000 / 999 * pl (absL (cs k)) (4 * Yv t) * Real.exp (-(3 * Yv t)) ∧
      S k t = Kf t * (pl (cs k) (Yv t) + ρ) := by
  have hL : ((cs k).length : ℝ) ≤ 4 := by interval_cases k <;> norm_num [cs]
  have hq : Real.exp (-((2 * ((2 : ℕ) : ℝ) + 1) * Yv t - 2 * ((cs k).length + 1) / ((2 : ℕ) : ℝ))) ≤ 1 / 1000 := by
    have harg : 15 ≤ 5 * Yv t - (((cs k).length : ℝ) + 1) := by linarith
    rw [show (2 * ((2 : ℕ) : ℝ) + 1) * Yv t - 2 * (((cs k).length : ℝ) + 1) / ((2 : ℕ) : ℝ) =
      5 * Yv t - (((cs k).length : ℝ) + 1) by push_cast; ring]
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have he := Real.exp_le_exp.mpr harg
    have hx := Real.pow_div_factorial_le_exp (15 : ℝ) (by norm_num) 4
    norm_num [Nat.factorial] at hx
    norm_num
    linarith
  obtain ⟨ρ, hρ, hS⟩ := gS_split (cs k) (m := 2) (by norm_num) t (by norm_num) hq
  refine ⟨ρ, ?_, ?_⟩
  · calc |ρ| ≤ _ := hρ
      _ = _ := by push_cast; ring_nf
  · unfold S; rw [hS]
    simp [Finset.sum_range_succ, fN]

/-- Algebra: the perturbation of `G` is bounded by the products of the bounds. -/
theorem G_lower {A B a0 a1 a2 r0 r1 r2 R0 R1 R2 : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h0 : |r0| ≤ R0) (h1 : |r1| ≤ R1) (h2 : |r2| ≤ R2) :
    A * (a1 ^ 2 - a0 * a2) + B * (a0 * a1) -
        (A * (2 * |a1| * R1 + |a0| * R2 + |a2| * R0 + R0 * R2) + B * (|a0| * R1 + |a1| * R0 + R0 * R1))
      ≤ A * ((a1 + r1) ^ 2 - (a0 + r0) * (a2 + r2)) + B * ((a0 + r0) * (a1 + r1)) := by
  have lb : ∀ {x r R : ℝ}, |r| ≤ R → -(|x| * R) ≤ x * r := fun {x r R} h => by
    have := neg_abs_le (x * r); rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg x)]
  have ub : ∀ {x r R : ℝ}, |r| ≤ R → x * r ≤ |x| * R := fun {x r R} h => by
    have := le_abs_self (x * r); rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left h (abs_nonneg x)]
  have hR0 : 0 ≤ R0 := le_trans (abs_nonneg _) h0
  have f1 := mul_le_mul_of_nonneg_left (lb (x := a1) h1) hA
  have f2 := mul_le_mul_of_nonneg_left (ub (x := a0) h2) hA
  have f3 := mul_le_mul_of_nonneg_left (ub (x := a2) h0) hA
  have f4 := mul_le_mul_of_nonneg_left (ub (x := r0) h2) hA
  have f4' : |r0| * R2 ≤ R0 * R2 := mul_le_mul_of_nonneg_right h0 (le_trans (abs_nonneg _) h2)
  have f5 := mul_le_mul_of_nonneg_left (lb (x := a0) h1) hB
  have f6 := mul_le_mul_of_nonneg_left (lb (x := a1) h0) hB
  have f7 := mul_le_mul_of_nonneg_left (lb (x := r0) h1) hB
  have f7' : |r0| * R1 ≤ R0 * R1 := mul_le_mul_of_nonneg_right h0 (le_trans (abs_nonneg _) h1)
  have f8 := mul_nonneg hA (sq_nonneg r1)
  have f9 := mul_le_mul_of_nonneg_left f4' hA
  have f10 := mul_le_mul_of_nonneg_left f7' hB
  nlinarith

/-- The explicit polynomials of the large-`t` certificate. -/
noncomputable def b1f (y : ℝ) : ℝ := 4 * y ^ 2 - 15 * y + 15 / 2
noncomputable def r0f (y : ℝ) : ℝ := 4000 / 999 * (3 + 8 * y)
noncomputable def r1f (y : ℝ) : ℝ := 4000 / 999 * (15 / 2 + 60 * y + 64 * y ^ 2)
noncomputable def r2f (y : ℝ) : ℝ := 4000 / 999 * (75 / 4 + 330 * y + 896 * y ^ 2 + 512 * y ^ 3)
noncomputable def pa2f (y : ℝ) : ℝ := 75 / 4 + 165 / 2 * y + 56 * y ^ 2 + 8 * y ^ 3
noncomputable def K1f (y : ℝ) : ℝ :=
  (y - 3.141592) * (2 * b1f y * r1f y + (2 * y - 3) * r2f y + pa2f y * r0f y) +
    (y + 3.141593) * ((2 * y - 3) * r1f y + b1f y * r0f y)
noncomputable def K2f (y : ℝ) : ℝ := (y - 3.141592) * (r0f y * r2f y) + (y + 3.141593) * (r0f y * r1f y)
noncomputable def Pf (y : ℝ) : ℝ :=
  (y - 3.141593) * (16 * y ^ 3 - 48 * y ^ 2 + 60 * y) - (y + 3.141593) * ((2 * y - 3) * b1f y)
noncomputable def Tf (x : ℝ) : ℝ := ∑ i ∈ Finset.range 12, x ^ i / (i.factorial : ℝ)
noncomputable def Rf (y : ℝ) : ℝ := Pf y * Tf (3 * y) - K1f y - 2310611 / 1000000000000 * K2f y

/-- **The large-`t` certificate**: after `y = 4.326 + s` every coefficient is positive. -/
theorem Rf_nonneg {y : ℝ} (hy : 4.326 ≤ y) : 0 ≤ Rf y := by
  obtain ⟨s, hs, rfl⟩ : ∃ s, 0 ≤ s ∧ y = 4.326 + s := ⟨y - 4.326, by linarith, by ring⟩
  unfold Rf Pf Tf K1f K2f b1f r0f r1f r2f pa2f
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  ring_nf
  positivity

theorem Yv_ge {t : ℝ} (ht : 4 / 25 ≤ t) : 4.326 ≤ Yv t := by
  have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 8 / 25 by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h2 : Real.exp (8 / 25) ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
  have hp := Real.pi_gt_d6
  unfold Yv
  nlinarith

theorem exp_neg_three_le {y : ℝ} (hy : 4.326 ≤ y) : Real.exp (-(3 * y)) ≤ 2310611 / 1000000000000 := by
  have h1 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 6489 / 4000 by norm_num) 12
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h1
  norm_num at h1
  have h8 : Real.exp (6489 / 4000) ^ 8 = Real.exp 12.978 := by
    rw [← Real.exp_nat_mul]; norm_num
  have h2 : (1000000000000 / 2310611 : ℝ) ≤ Real.exp 12.978 := by
    rw [← h8]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h1 8)
    norm_num
  have h3 : Real.exp (-(3 * y)) ≤ Real.exp (-12.978) := Real.exp_le_exp.mpr (by linarith)
  calc Real.exp (-(3 * y)) ≤ Real.exp (-12.978) := h3
    _ = (Real.exp 12.978)⁻¹ := Real.exp_neg _
    _ ≤ (1000000000000 / 2310611 : ℝ)⁻¹ := by gcongr
    _ = _ := by norm_num

theorem pl_cs0 (y : ℝ) : pl (cs 0) y = 2 * y - 3 := by simp only [cs, pl_cons, pl_nil]; ring
theorem pl_cs1 (y : ℝ) : pl (cs 1) y = -(b1f y) := by simp only [cs, pl_cons, pl_nil, b1f]; ring
noncomputable def a2f (y : ℝ) : ℝ := 8 * y ^ 3 - 56 * y ^ 2 + 165 / 2 * y - 75 / 4
theorem pl_cs2 (y : ℝ) : pl (cs 2) y = a2f y := by
  simp only [cs, pl_cons, pl_nil, a2f]; ring
theorem pa_cs0 (y : ℝ) : 4000 / 999 * pl (absL (cs 0)) (4 * y) = r0f y := by
  simp only [cs, absL_cons, absL_nil, pl_cons, pl_nil, r0f]; norm_num; ring
theorem pa_cs1 (y : ℝ) : 4000 / 999 * pl (absL (cs 1)) (4 * y) = r1f y := by
  simp only [cs, absL_cons, absL_nil, pl_cons, pl_nil, r1f]; norm_num; ring
theorem pa_cs2 (y : ℝ) : 4000 / 999 * pl (absL (cs 2)) (4 * y) = r2f y := by
  simp only [cs, absL_cons, absL_nil, pl_cons, pl_nil, r2f]; norm_num; ring
theorem abs_a2f_le {y : ℝ} (hy : 0 ≤ y) : |a2f y| ≤ pa2f y := by
  have h := abs_pl_le (cs 2) hy
  rw [pl_cs2] at h
  have e : pl (absL (cs 2)) y = pa2f y := by
    simp only [cs, absL_cons, absL_nil, pl_cons, pl_nil, pa2f]; norm_num; ring
  rwa [e] at h

theorem Pf_le_G1 {y : ℝ} (hy : 4 ≤ y) :
    Pf y ≤ (y - Real.pi) * ((-b1f y) ^ 2 - (2 * y - 3) * a2f y) + (y + Real.pi) * ((2 * y - 3) * -b1f y) := by
  have hpi2 := Real.pi_lt_d6
  have hb1 : 0 ≤ b1f y := by unfold b1f; nlinarith
  have hA : 0 ≤ 16 * y ^ 3 - 48 * y ^ 2 + 60 * y := by nlinarith
  have hB : 0 ≤ (2 * y - 3) * b1f y := mul_nonneg (by linarith) hb1
  have e : (y - Real.pi) * ((-b1f y) ^ 2 - (2 * y - 3) * a2f y) + (y + Real.pi) * ((2 * y - 3) * -b1f y) - Pf y =
      (3.141593 - Real.pi) * ((16 * y ^ 3 - 48 * y ^ 2 + 60 * y) + (2 * y - 3) * b1f y) := by
    unfold Pf b1f a2f; ring
  have : 0 ≤ (3.141593 - Real.pi) * ((16 * y ^ 3 - 48 * y ^ 2 + 60 * y) + (2 * y - 3) * b1f y) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem bracket_le {y E : ℝ} (hy : 4 ≤ y) (hE : 0 ≤ E) :
    (y - Real.pi) * (2 * |-b1f y| * (r1f y * E) + |2 * y - 3| * (r2f y * E) +
          |a2f y| * (r0f y * E) + r0f y * E * (r2f y * E)) +
        (y + Real.pi) * (|2 * y - 3| * (r1f y * E) + |-b1f y| * (r0f y * E) + r0f y * E * (r1f y * E)) ≤
      E * K1f y + E ^ 2 * K2f y := by
  have hpi1 := Real.pi_gt_d6
  have hpi2 := Real.pi_lt_d6
  have hb1 : 0 ≤ b1f y := by unfold b1f; nlinarith
  have hr0 : 0 ≤ r0f y := by unfold r0f; positivity
  have hr1 : 0 ≤ r1f y := by unfold r1f; positivity
  have hr2 : 0 ≤ r2f y := by unfold r2f; positivity
  have habs0 : |2 * y - 3| = 2 * y - 3 := abs_of_pos (by linarith)
  have habs1 : |-b1f y| = b1f y := by rw [abs_neg, abs_of_nonneg hb1]
  have habs2 := abs_a2f_le (show 0 ≤ y by linarith)
  rw [habs0, habs1]
  have hy0 : 0 ≤ 2 * y - 3 := by linarith
  calc (y - Real.pi) * (2 * b1f y * (r1f y * E) + (2 * y - 3) * (r2f y * E) +
        |a2f y| * (r0f y * E) + r0f y * E * (r2f y * E)) +
      (y + Real.pi) * ((2 * y - 3) * (r1f y * E) + b1f y * (r0f y * E) + r0f y * E * (r1f y * E))
      ≤ (y - 3.141592) * (2 * b1f y * (r1f y * E) + (2 * y - 3) * (r2f y * E) +
        pa2f y * (r0f y * E) + r0f y * E * (r2f y * E)) +
      (y + 3.141593) * ((2 * y - 3) * (r1f y * E) + b1f y * (r0f y * E) + r0f y * E * (r1f y * E)) := by
        gcongr
        linarith
    _ = E * K1f y + E ^ 2 * K2f y := by unfold K1f K2f; ring

theorem poly_final {y : ℝ} (hy : 4.326 ≤ y) :
    Real.exp (-(3 * y)) * K1f y + Real.exp (-(3 * y)) ^ 2 * K2f y ≤ Pf y := by
  set E := Real.exp (-(3 * y)) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hR := Rf_nonneg hy
  have hT : Tf (3 * y) ≤ Real.exp (3 * y) := Real.sum_le_exp_of_nonneg (by linarith) 12
  have hT1 : 1 ≤ Tf (3 * y) := by
    unfold Tf
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    have : 0 ≤ ∑ i ∈ Finset.range 11, (3 * y) ^ (i + 1) / ((i + 1).factorial : ℝ) :=
      Finset.sum_nonneg fun i _ => by have : 0 ≤ 3 * y := by linarith
                                      positivity
    linarith
  have hET : E * Tf (3 * y) ≤ 1 := by
    have : E * Real.exp (3 * y) = 1 := by rw [hE, ← Real.exp_add]; simp
    calc E * Tf (3 * y) ≤ E * Real.exp (3 * y) := by gcongr
      _ = 1 := this
  have hE1 : E ≤ 2310611 / 1000000000000 := exp_neg_three_le hy
  have hb1 : 0 ≤ b1f y := by unfold b1f; nlinarith
  have hr0 : 0 ≤ r0f y := by unfold r0f; have : 0 ≤ y := by linarith
                             positivity
  have hr1 : 0 ≤ r1f y := by unfold r1f; have : 0 ≤ y := by linarith
                             positivity
  have hr2 : 0 ≤ r2f y := by unfold r2f; have : 0 ≤ y := by linarith
                             positivity
  have hpa2 : 0 ≤ pa2f y := by unfold pa2f; have : 0 ≤ y := by linarith
                               positivity
  have hK1 : 0 ≤ K1f y := by
    unfold K1f
    have : 0 ≤ y - 3.141592 := by linarith
    have : 0 ≤ y + 3.141593 := by linarith
    have : 0 ≤ 2 * y - 3 := by linarith
    positivity
  have hK2 : 0 ≤ K2f y := by
    unfold K2f
    have : 0 ≤ y - 3.141592 := by linarith
    have : 0 ≤ y + 3.141593 := by linarith
    positivity
  unfold Rf at hR
  have hPT : K1f y + 2310611 / 1000000000000 * K2f y ≤ Pf y * Tf (3 * y) := by linarith
  have hP : 0 ≤ Pf y := by
    have : 0 ≤ Pf y * Tf (3 * y) := by linarith [mul_nonneg (show (0:ℝ) ≤ 2310611 / 1000000000000 by norm_num) hK2]
    exact nonneg_of_mul_nonneg_left this (by linarith)
  have h1 : E ^ 2 * K2f y ≤ E * (2310611 / 1000000000000 * K2f y) := by
    rw [pow_two, mul_assoc]; gcongr
  have h2 : E * (K1f y + 2310611 / 1000000000000 * K2f y) ≤ E * (Pf y * Tf (3 * y)) := by gcongr
  have h3 : E * (Pf y * Tf (3 * y)) ≤ Pf y := by
    calc E * (Pf y * Tf (3 * y)) = Pf y * (E * Tf (3 * y)) := by ring
      _ ≤ Pf y * 1 := by gcongr
      _ = Pf y := mul_one _
  calc E * K1f y + E ^ 2 * K2f y ≤ E * K1f y + E * (2310611 / 1000000000000 * K2f y) := by linarith
    _ = E * (K1f y + 2310611 / 1000000000000 * K2f y) := by ring
    _ ≤ Pf y := h2.trans h3

theorem G_nonneg {y ρ0 ρ1 ρ2 : ℝ} (hy : 4.326 ≤ y)
    (h0 : |ρ0| ≤ r0f y * Real.exp (-(3 * y))) (h1 : |ρ1| ≤ r1f y * Real.exp (-(3 * y)))
    (h2 : |ρ2| ≤ r2f y * Real.exp (-(3 * y))) :
    0 ≤ (y - Real.pi) * ((-b1f y + ρ1) ^ 2 - (2 * y - 3 + ρ0) * (a2f y + ρ2)) +
      (y + Real.pi) * ((2 * y - 3 + ρ0) * (-b1f y + ρ1)) := by
  have hpi2 := Real.pi_lt_d6
  have hl := G_lower (A := y - Real.pi) (B := y + Real.pi) (a0 := 2 * y - 3) (a1 := -b1f y)
    (a2 := a2f y) (by linarith) (by linarith [Real.pi_pos]) h0 h1 h2
  have hG1 := Pf_le_G1 (show 4 ≤ y by linarith)
  have hbr := bracket_le (show 4 ≤ y by linarith) (Real.exp_pos (-(3 * y))).le
  have hfin := poly_final hy
  linarith

/-- **`D ≤ 0` on `t ≥ 4/25`** (given `Φ > 0` and `Φ' < 0` there). -/
theorem D_nonpos_large {t : ℝ} (ht : 4 / 25 ≤ t) (h0 : 0 < S 0 t) (h1 : S 1 t < 0) : Dfun t ≤ 0 := by
  have hy := Yv_ge ht
  obtain ⟨ρ0, hρ0, hS0⟩ := S_split2 (k := 0) (by norm_num) (show 4 ≤ Yv t by linarith)
  obtain ⟨ρ1, hρ1, hS1⟩ := S_split2 (k := 1) (by norm_num) (show 4 ≤ Yv t by linarith)
  obtain ⟨ρ2, hρ2, hS2⟩ := S_split2 (k := 2) (by norm_num) (show 4 ≤ Yv t by linarith)
  rw [pa_cs0] at hρ0; rw [pa_cs1] at hρ1; rw [pa_cs2] at hρ2
  rw [pl_cs0] at hS0; rw [pl_cs1] at hS1; rw [pl_cs2] at hS2
  have hG := G_nonneg hy hρ0 hρ1 hρ2
  have htanh := tanh_le (show 0 ≤ t by linarith)
  generalize Yv t = y at hy hS0 hS1 hS2 hG htanh
  generalize hK : Kf t = K at hS0 hS1 hS2
  have hKp : 0 < K := hK ▸ Kf_pos t
  generalize 2 * y - 3 + ρ0 = σ0 at hS0 hG
  generalize -b1f y + ρ1 = σ1 at hS1 hG
  generalize a2f y + ρ2 = σ2 at hS2 hG
  have hs0 : 0 < σ0 := by rw [hS0] at h0; exact pos_of_mul_pos_right h0 hKp.le
  have hs1 : σ1 < 0 := by rw [hS1] at h1; exact neg_of_mul_neg_right h1 hKp.le
  have hpi2 := Real.pi_lt_d6
  have hpy : 0 < y - Real.pi := by linarith
  have hpy' : 0 < y + Real.pi := by linarith [Real.pi_pos]
  have hm : σ0 * σ1 < 0 := mul_neg_of_pos_of_neg hs0 hs1
  have hW : 0 < σ1 ^ 2 - σ0 * σ2 := by
    by_contra hcon
    have hcon' : σ1 ^ 2 - σ0 * σ2 ≤ 0 := le_of_not_gt hcon
    have := mul_nonpos_of_nonneg_of_nonpos hpy.le hcon'
    have := mul_neg_of_pos_of_neg hpy' hm
    linarith
  have hkey : 0 ≤ t * (σ1 ^ 2 - σ0 * σ2) + σ0 * σ1 := by
    have h1 : (y - Real.pi) * (σ1 ^ 2 - σ0 * σ2) ≤ t * (y + Real.pi) * (σ1 ^ 2 - σ0 * σ2) :=
      mul_le_mul_of_nonneg_right htanh hW.le
    have h2 : 0 ≤ (y + Real.pi) * (t * (σ1 ^ 2 - σ0 * σ2) + σ0 * σ1) := by nlinarith
    rcases le_or_gt 0 (t * (σ1 ^ 2 - σ0 * σ2) + σ0 * σ1) with h' | h'
    · exact h'
    · have := mul_neg_of_pos_of_neg hpy' h'; linarith
  have e : Dfun t = -(K ^ 2 * (t * (σ1 ^ 2 - σ0 * σ2) + σ0 * σ1)) := by
    unfold Dfun; rw [hS0, hS1, hS2]; ring
  rw [e]
  have : 0 ≤ K ^ 2 * (t * (σ1 ^ 2 - σ0 * σ2) + σ0 * σ1) := by positivity
  linarith

/-! ## §G  The small range `0 < t ≤ 4/25`: evenness and three monotone quantities

Write `α = Φ'/t` and `β = (tΦ'' − Φ')/t³`, so that `D = t³ (Φ β − α²)`.  On `[0, 4/25]`, `Φ` decreases and `α`
increases: the derivative of `α` is `(tΦ'' − Φ')/t²`, and `tΦ'' − Φ'` vanishes at `0` with derivative `tΦ⁽³⁾ ≥ 0`.
Also `β` decreases: its derivative is `(t²Φ⁽³⁾ − 3tΦ'' + 3Φ')/t⁴`, whose numerator vanishes at `0` with derivative
`t(tΦ⁽⁴⁾ − Φ⁽³⁾)`, and `tΦ⁽⁴⁾ − Φ⁽³⁾` vanishes at `0` with derivative `tΦ⁽⁵⁾ ≤ 0`.  The odd derivatives vanish at `0`
because `Φ` is even (`S1_zero`, `S3_zero`, `S5_zero`).  The signs come from `Φ⁽⁶⁾ ≤ 0` on `[0, 4/25]` and two point
values. -/

theorem mono_of {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ} (hd : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_hasDerivWithinAt_nonneg hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hnn x (interior_subset hx))

theorem anti_of {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ} (hd : ∀ x ∈ D, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_hasDerivWithinAt_nonpos hD (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => hnp x (interior_subset hx))

/-- The cut. -/
noncomputable def u1 : ℝ := 4 / 25

theorem hasDerivAt_S_Icc {k : ℕ} (hk : k ≤ 5) : ∀ x ∈ Set.Icc 0 u1, HasDerivAt (S k) (S (k + 1) x) x :=
  fun x hx => hasDerivAt_S hk (by linarith [hx.1])

/-- The sign chain on `[0, u1]`, from `S 6 ≤ 0` there and `S 4 u1 > 0`, `S 2 u1 < 0`. -/
structure Chain : Prop where
  S0_anti : AntitoneOn (S 0) (Set.Icc 0 u1)
  S1_nonpos : ∀ x ∈ Set.Icc 0 u1, S 1 x ≤ 0
  S3_nonneg : ∀ x ∈ Set.Icc 0 u1, 0 ≤ S 3 x
  S4_le : ∀ x ∈ Set.Icc 0 u1, S 4 x ≤ S 4 0
  S5_nonpos : ∀ x ∈ Set.Icc 0 u1, S 5 x ≤ 0

theorem zero_mem_Icc_u1 : (0 : ℝ) ∈ Set.Icc 0 u1 := ⟨le_rfl, by unfold u1; norm_num⟩
theorem u1_mem_Icc_u1 : u1 ∈ Set.Icc 0 u1 := ⟨by unfold u1; norm_num, le_rfl⟩

theorem chain_of (hS6 : ∀ x ∈ Set.Icc 0 u1, S 6 x ≤ 0) (hS4u : 0 < S 4 u1) (hS2u : S 2 u1 < 0) : Chain := by
  have h0 := zero_mem_Icc_u1
  have hu := u1_mem_Icc_u1
  have a5 := anti_of (convex_Icc 0 u1) (hasDerivAt_S_Icc (k := 5) (by norm_num)) hS6
  have S5np : ∀ x ∈ Set.Icc 0 u1, S 5 x ≤ 0 := fun x hx => by
    have := a5 h0 hx hx.1; rw [S5_zero] at this; exact this
  have a4 := anti_of (convex_Icc 0 u1) (hasDerivAt_S_Icc (k := 4) (by norm_num)) S5np
  have S4nn : ∀ x ∈ Set.Icc 0 u1, 0 ≤ S 4 x := fun x hx => by
    have := a4 hx hu hx.2; linarith
  have m3 := mono_of (convex_Icc 0 u1) (hasDerivAt_S_Icc (k := 3) (by norm_num)) S4nn
  have S3nn : ∀ x ∈ Set.Icc 0 u1, 0 ≤ S 3 x := fun x hx => by
    have := m3 h0 hx hx.1; rw [S3_zero] at this; exact this
  have m2 := mono_of (convex_Icc 0 u1) (hasDerivAt_S_Icc (k := 2) (by norm_num)) S3nn
  have S2np : ∀ x ∈ Set.Icc 0 u1, S 2 x ≤ 0 := fun x hx => by
    have := m2 hx hu hx.2; linarith
  have a1 := anti_of (convex_Icc 0 u1) (hasDerivAt_S_Icc (k := 1) (by norm_num)) S2np
  have S1np : ∀ x ∈ Set.Icc 0 u1, S 1 x ≤ 0 := fun x hx => by
    have := a1 h0 hx hx.1; rw [S1_zero] at this; exact this
  exact ⟨anti_of (convex_Icc 0 u1) (hasDerivAt_S_Icc (k := 0) (by norm_num)) S1np, S1np, S3nn,
    fun x hx => a4 h0 hx hx.1, S5np⟩

/-- `f(0) = 0` and `f' ≥ 0` on `[0, u1]` give `f ≥ 0` there. -/
theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x ∈ Set.Icc 0 u1, HasDerivAt f (f' x) x)
    (hnn : ∀ x ∈ Set.Icc 0 u1, 0 ≤ f' x) : ∀ x ∈ Set.Icc 0 u1, 0 ≤ f x := fun x hx => by
  have := mono_of (convex_Icc 0 u1) hd hnn zero_mem_Icc_u1 hx hx.1
  rwa [h0] at this

theorem nonpos_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x ∈ Set.Icc 0 u1, HasDerivAt f (f' x) x)
    (hnp : ∀ x ∈ Set.Icc 0 u1, f' x ≤ 0) : ∀ x ∈ Set.Icc 0 u1, f x ≤ 0 := fun x hx => by
  have := anti_of (convex_Icc 0 u1) hd hnp zero_mem_Icc_u1 hx hx.1
  rwa [h0] at this

/-- `g = tΦ'' − Φ' ≥ 0` on `[0, u1]`. -/
theorem g_nonneg (C : Chain) : ∀ x ∈ Set.Icc 0 u1, 0 ≤ x * S 2 x - S 1 x := by
  refine nonneg_of_deriv (f' := fun x => x * S 3 x) (by simp [S1_zero]) (fun x hx => ?_)
    (fun x hx => mul_nonneg hx.1 (C.S3_nonneg x hx))
  have := ((hasDerivAt_id x).mul (hasDerivAt_S_Icc (k := 2) (by norm_num) x hx)).sub
    (hasDerivAt_S_Icc (k := 1) (by norm_num) x hx)
  refine this.congr_deriv ?_
  simp

/-- `k = tΦ⁽⁴⁾ − Φ⁽³⁾ ≤ 0` on `[0, u1]`. -/
theorem k_nonpos (C : Chain) : ∀ x ∈ Set.Icc 0 u1, x * S 4 x - S 3 x ≤ 0 := by
  refine nonpos_of_deriv (f' := fun x => x * S 5 x) (by simp [S3_zero]) (fun x hx => ?_)
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos hx.1 (C.S5_nonpos x hx))
  have := ((hasDerivAt_id x).mul (hasDerivAt_S_Icc (k := 4) (by norm_num) x hx)).sub
    (hasDerivAt_S_Icc (k := 3) (by norm_num) x hx)
  refine this.congr_deriv ?_
  simp

/-- `h = t²Φ⁽³⁾ − 3tΦ'' + 3Φ' ≤ 0` on `[0, u1]`. -/
theorem h_nonpos (C : Chain) : ∀ x ∈ Set.Icc 0 u1, x ^ 2 * S 3 x - 3 * x * S 2 x + 3 * S 1 x ≤ 0 := by
  refine nonpos_of_deriv (f' := fun x => x * (x * S 4 x - S 3 x)) (by simp [S1_zero]) (fun x hx => ?_)
    (fun x hx => mul_nonpos_of_nonneg_of_nonpos hx.1 (k_nonpos C x hx))
  have h3 := hasDerivAt_S_Icc (k := 3) (by norm_num) x hx
  have h2 := hasDerivAt_S_Icc (k := 2) (by norm_num) x hx
  have h1 := hasDerivAt_S_Icc (k := 1) (by norm_num) x hx
  have := ((((hasDerivAt_id x).pow 2).mul h3).sub (((hasDerivAt_id x).const_mul 3).mul h2)).add (h1.const_mul 3)
  refine this.congr_deriv ?_
  simp; ring

/-- `β(t) ≤ Φ⁽⁴⁾(0)/3`, i.e. `tΦ'' − Φ' ≤ Φ⁽⁴⁾(0) t³/3`, on `[0, u1]`. -/
theorem beta_le_S4zero (C : Chain) : ∀ x ∈ Set.Icc 0 u1, x * S 2 x - S 1 x ≤ S 4 0 * x ^ 3 / 3 := by
  have hn : ∀ x ∈ Set.Icc 0 u1, 0 ≤ S 4 0 * x - S 3 x := by
    refine nonneg_of_deriv (f' := fun x => S 4 0 - S 4 x) (by simp [S3_zero]) (fun x hx => ?_)
      (fun x hx => by have := C.S4_le x hx; linarith)
    have := ((hasDerivAt_id x).const_mul (S 4 0)).sub (hasDerivAt_S_Icc (k := 3) (by norm_num) x hx)
    refine this.congr_deriv ?_
    simp
  have hm : ∀ x ∈ Set.Icc 0 u1, 0 ≤ S 4 0 * x ^ 3 / 3 - (x * S 2 x - S 1 x) := by
    refine nonneg_of_deriv (f' := fun x => x * (S 4 0 * x - S 3 x)) (by simp [S1_zero]) (fun x hx => ?_)
      (fun x hx => mul_nonneg hx.1 (hn x hx))
    have h2 := hasDerivAt_S_Icc (k := 2) (by norm_num) x hx
    have h1 := hasDerivAt_S_Icc (k := 1) (by norm_num) x hx
    have := ((((hasDerivAt_id x).pow 3).const_mul (S 4 0)).div_const 3).sub (((hasDerivAt_id x).mul h2).sub h1)
    refine this.congr_deriv ?_
    simp; ring
  intro x hx; have := hm x hx; linarith

/-- `α = Φ'/t` is monotone on `(0, u1]`. -/
theorem alpha_mono (C : Chain) : MonotoneOn (fun x => S 1 x / x) (Set.Ioc 0 u1) := by
  refine mono_of (f' := fun x => (x * S 2 x - S 1 x) / x ^ 2) (convex_Ioc 0 u1) (fun x hx => ?_)
    (fun x hx => div_nonneg (g_nonneg C x ⟨hx.1.le, hx.2⟩) (sq_nonneg x))
  have hx' : x ∈ Set.Icc 0 u1 := ⟨hx.1.le, hx.2⟩
  have := (hasDerivAt_S_Icc (k := 1) (by norm_num) x hx').div (hasDerivAt_id x) hx.1.ne'
  refine this.congr_deriv ?_
  simp; ring

/-- `β = (tΦ'' − Φ')/t³` is antitone on `(0, u1]`. -/
theorem beta_anti (C : Chain) : AntitoneOn (fun x => (x * S 2 x - S 1 x) / x ^ 3) (Set.Ioc 0 u1) := by
  refine anti_of (f' := fun x => (x ^ 2 * S 3 x - 3 * x * S 2 x + 3 * S 1 x) / x ^ 4) (convex_Ioc 0 u1)
    (fun x hx => ?_) (fun x hx => div_nonpos_of_nonpos_of_nonneg (h_nonpos C x ⟨hx.1.le, hx.2⟩) (by positivity))
  have hx' : x ∈ Set.Icc 0 u1 := ⟨hx.1.le, hx.2⟩
  have h2 := hasDerivAt_S_Icc (k := 2) (by norm_num) x hx'
  have h1 := hasDerivAt_S_Icc (k := 1) (by norm_num) x hx'
  have := (((hasDerivAt_id x).mul h2).sub h1).div ((hasDerivAt_id x).pow 3) (by simpa using pow_ne_zero 3 hx.1.ne')
  refine this.congr_deriv ?_
  have hx0 : x ≠ 0 := hx.1.ne'
  simp
  field_simp
  ring

theorem D_eq_cube {t : ℝ} (ht : t ≠ 0) :
    Dfun t = t ^ 3 * (S 0 t * ((t * S 2 t - S 1 t) / t ^ 3) - (S 1 t / t) ^ 2) := by
  unfold Dfun; field_simp; ring

/-- The first interval `(0, b]`: `β ≤ Φ⁽⁴⁾(0)/3` and `Φ ≤ Φ(0)`. -/
theorem D_nonpos_first (hpos : ∀ t, 0 < t → 0 < S 0 t) (C : Chain) {b A0 A4 al : ℝ} (hb : 0 < b) (hbu : b ≤ u1)
    (h0 : S 0 0 ≤ A0) (h4 : S 4 0 ≤ A4) (hal : S 1 b ≤ b * al) (hal0 : al < 0) (hA0 : 0 ≤ A0)
    (hfin : A0 * (A4 / 3) ≤ al ^ 2) : ∀ t ∈ Set.Ioc 0 b, Dfun t ≤ 0 := by
  intro t ht
  have ht0 : 0 < t := ht.1
  have htI : t ∈ Set.Icc 0 u1 := ⟨ht0.le, ht.2.trans hbu⟩
  rw [D_eq_cube ht0.ne']
  have hS0 : S 0 t ≤ A0 := (C.S0_anti zero_mem_Icc_u1 htI ht0.le).trans h0
  have hβ0 : 0 ≤ (t * S 2 t - S 1 t) / t ^ 3 := div_nonneg (g_nonneg C t htI) (by positivity)
  have hβ : (t * S 2 t - S 1 t) / t ^ 3 ≤ A4 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have := beta_le_S4zero C t htI
    have h4' : S 4 0 * t ^ 3 / 3 ≤ A4 * t ^ 3 / 3 := by gcongr
    linarith
  have hα : S 1 t / t ≤ al := by
    have h1 := alpha_mono C ⟨ht0, ht.2.trans hbu⟩ ⟨hb, hbu⟩ ht.2
    simp only at h1
    have h2 : S 1 b / b ≤ al := by rw [div_le_iff₀ hb]; linarith
    linarith
  have hα2 : al ^ 2 ≤ (S 1 t / t) ^ 2 := by nlinarith
  have hS0p := (hpos t ht0).le
  have : S 0 t * ((t * S 2 t - S 1 t) / t ^ 3) ≤ A0 * (A4 / 3) := by
    calc S 0 t * ((t * S 2 t - S 1 t) / t ^ 3) ≤ A0 * ((t * S 2 t - S 1 t) / t ^ 3) := by gcongr
      _ ≤ A0 * (A4 / 3) := by gcongr
  have : S 0 t * ((t * S 2 t - S 1 t) / t ^ 3) - (S 1 t / t) ^ 2 ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this

/-- A later interval `[a, b]`: `Φ ≤ Φ(a)`, `β ≤ β(a)`, `α ≤ α(b)`. -/
theorem D_nonpos_mid (hpos : ∀ t, 0 < t → 0 < S 0 t) (C : Chain) {a b A0 B al : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbu : b ≤ u1) (h0 : S 0 a ≤ A0) (hB : a * S 2 a - S 1 a ≤ a ^ 3 * B) (hal : S 1 b ≤ b * al) (hal0 : al < 0)
    (hA0 : 0 ≤ A0) (hfin : A0 * B ≤ al ^ 2) : ∀ t ∈ Set.Icc a b, Dfun t ≤ 0 := by
  intro t ht
  have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have htI : t ∈ Set.Icc 0 u1 := ⟨ht0.le, ht.2.trans hbu⟩
  have haI : a ∈ Set.Icc 0 u1 := ⟨ha.le, hab.trans hbu⟩
  rw [D_eq_cube ht0.ne']
  have hS0 : S 0 t ≤ A0 := (C.S0_anti haI htI ht.1).trans h0
  have hβ0 : 0 ≤ (t * S 2 t - S 1 t) / t ^ 3 := div_nonneg (g_nonneg C t htI) (by positivity)
  have hβ : (t * S 2 t - S 1 t) / t ^ 3 ≤ B := by
    have h1 := beta_anti C ⟨ha, hab.trans hbu⟩ ⟨ht0, ht.2.trans hbu⟩ ht.1
    simp only at h1
    have h2 : (a * S 2 a - S 1 a) / a ^ 3 ≤ B := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hα : S 1 t / t ≤ al := by
    have h1 := alpha_mono C ⟨ht0, ht.2.trans hbu⟩ ⟨hb, hbu⟩ ht.2
    simp only at h1
    have h2 : S 1 b / b ≤ al := by rw [div_le_iff₀ hb]; linarith
    linarith
  have hα2 : al ^ 2 ≤ (S 1 t / t) ^ 2 := by nlinarith
  have hS0p := (hpos t ht0).le
  have : S 0 t * ((t * S 2 t - S 1 t) / t ^ 3) ≤ A0 * B := by
    calc S 0 t * ((t * S 2 t - S 1 t) / t ^ 3) ≤ A0 * ((t * S 2 t - S 1 t) / t ^ 3) := by gcongr
      _ ≤ A0 * B := by gcongr
  have : S 0 t * ((t * S 2 t - S 1 t) / t ^ 3) - (S 1 t / t) ^ 2 ≤ 0 := by linarith
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) this

/-! ## §H  Rigorous point evaluation (rational enclosures; `norm_num` does the arithmetic) -/

/-- The `m = 3` splitting: `S = K (p(y) + 4 p(4y) e^{−3y} + ρ)`, `|ρ| ≤ 18 |p|(9y) e^{−8y}`, for `u ≥ 0`. -/
theorem gS_split3 (c : List ℝ) (hL : c.length ≤ 8) {u : ℝ} (hu : 0 ≤ u) :
    ∃ ρ : ℝ, |ρ| ≤ 18 * pl (absL c) (9 * Yv u) * Real.exp (-Yv u) ^ 8 ∧
      gS (pl c) u = Kf u * (pl c (Yv u) + 4 * pl c (4 * Yv u) * Real.exp (-Yv u) ^ 3 + ρ) := by
  have hy : 3 ≤ Yv u := by
    unfold Yv
    have h1 : 1 ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    nlinarith [Real.pi_gt_three]
  have hL' : (c.length : ℝ) ≤ 8 := by exact_mod_cast hL
  have hq : Real.exp (-((2 * ((3 : ℕ) : ℝ) + 1) * Yv u - 2 * (c.length + 1) / ((3 : ℕ) : ℝ))) ≤ 1 / 2 := by
    have harg : 1 ≤ (2 * ((3 : ℕ) : ℝ) + 1) * Yv u - 2 * (c.length + 1) / ((3 : ℕ) : ℝ) := by
      push_cast; linarith
    have h1 := Real.add_one_le_exp ((2 * ((3 : ℕ) : ℝ) + 1) * Yv u - 2 * (c.length + 1) / ((3 : ℕ) : ℝ))
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  obtain ⟨ρ, hρ, hS⟩ := gS_split c (m := 3) (by norm_num) u (by norm_num) hq
  refine ⟨ρ, ?_, ?_⟩
  · calc |ρ| ≤ _ := hρ
      _ = _ := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
  · rw [hS]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, fN]
    rw [← Real.exp_nat_mul]
    push_cast
    ring_nf
    simp

/-- Enclosure of `pl c y` on a short interval (Lipschitz). -/
theorem pl_encl (c : List ℝ) {y ylo yhi : ℝ} (h0 : 0 ≤ ylo) (h1 : ylo ≤ y) (h2 : y ≤ yhi) :
    pl c ylo - (yhi - ylo) * plD (absL c) yhi ≤ pl c y ∧ pl c y ≤ pl c ylo + (yhi - ylo) * plD (absL c) yhi := by
  have h := abs_pl_sub_le c (show 0 ≤ y by linarith) h0 h2 (by linarith)
  rw [abs_of_nonneg (show 0 ≤ y - ylo by linarith)] at h
  have hD := plD_absL_nonneg c (show 0 ≤ yhi by linarith)
  have h3 : (y - ylo) * plD (absL c) yhi ≤ (yhi - ylo) * plD (absL c) yhi := by gcongr
  rw [abs_le] at h
  constructor <;> linarith [h.1, h.2]

/-- Enclosure of `σ = p(y) + 4 p(4y) X³ + ρ`. -/
theorem sigma_encl (c : List ℝ) {y X ρ ylo yhi Xlo Xhi T : ℝ} (hy1 : ylo ≤ y) (hy2 : y ≤ yhi) (hylo : 0 ≤ ylo)
    (hX1 : Xlo ≤ X) (hX2 : X ≤ Xhi) (hXlo : 0 ≤ Xlo) (hρ : |ρ| ≤ T) :
    (pl c ylo - (yhi - ylo) * plD (absL c) yhi) +
        4 * min ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
          ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) - T ≤
      pl c y + 4 * pl c (4 * y) * X ^ 3 + ρ ∧
    pl c y + 4 * pl c (4 * y) * X ^ 3 + ρ ≤
      (pl c ylo + (yhi - ylo) * plD (absL c) yhi) +
        4 * max ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
          ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) + T := by
  obtain ⟨a1, a2⟩ := pl_encl c hylo hy1 hy2
  obtain ⟨b1, b2⟩ := pl_encl c (by linarith : 0 ≤ 4 * ylo) (by linarith : 4 * ylo ≤ 4 * y)
    (by linarith : 4 * y ≤ 4 * yhi)
  have hX3 : Xlo ^ 3 ≤ X ^ 3 := by gcongr
  have hX3' : X ^ 3 ≤ Xhi ^ 3 := by gcongr; linarith
  have hX0 : 0 ≤ X ^ 3 := by have : 0 ≤ X := by linarith
                             positivity
  rw [abs_le] at hρ
  set P := pl c (4 * y)
  set Pl := pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)
  set Pu := pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)
  have l1 : min (Pl * Xlo ^ 3) (Pl * Xhi ^ 3) ≤ P * X ^ 3 := by
    have : Pl * X ^ 3 ≤ P * X ^ 3 := mul_le_mul_of_nonneg_right b1 hX0
    rcases le_total 0 Pl with h | h
    · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_left hX3 h).trans this)
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonpos_left hX3' h).trans this)
  have l2 : P * X ^ 3 ≤ max (Pu * Xlo ^ 3) (Pu * Xhi ^ 3) := by
    have : P * X ^ 3 ≤ Pu * X ^ 3 := mul_le_mul_of_nonneg_right b2 hX0
    rcases le_total 0 Pu with h | h
    · exact this.trans ((mul_le_mul_of_nonneg_left hX3' h).trans (le_max_right _ _))
    · exact this.trans ((mul_le_mul_of_nonpos_left hX3 h).trans (le_max_left _ _))
  constructor <;> nlinarith

/-- Exponential enclosures of a rational point in `[0, 1]`. -/
theorem exp_encl {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : ℕ) (hn : 0 < n) :
    ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) ≤ Real.exp x ∧
      Real.exp x ≤ ∑ i ∈ Finset.range n, x ^ i / (i.factorial : ℝ) + x ^ n * (n + 1) / (n.factorial * n) :=
  ⟨Real.sum_le_exp_of_nonneg h0 n, Real.exp_bound' h0 h1 hn⟩

/-- The atoms `y = πe^{2a}`, `X = e^{−y}`, `K = π e^{5a/2} X` from enclosures of `e^{2a}`, `e^{y/8}`, `e^{5a/2}`. -/
theorem atoms_encl {a Elo Ehi ylo yhi Ulo Uhi Flo Fhi : ℝ} (hE1 : Elo ≤ Real.exp (2 * a))
    (hE2 : Real.exp (2 * a) ≤ Ehi) (hElo : 0 ≤ Elo) (hylo : ylo ≤ 3.141592 * Elo) (hyhi : 3.141593 * Ehi ≤ yhi)
    (hU1 : Ulo ≤ Real.exp (ylo / 8)) (hU2 : Real.exp (yhi / 8) ≤ Uhi) (hUlo : 0 < Ulo)
    (hF1 : Flo ≤ Real.exp (5 * a / 2)) (hF2 : Real.exp (5 * a / 2) ≤ Fhi) (hFlo : 0 ≤ Flo) :
    ylo ≤ Yv a ∧ Yv a ≤ yhi ∧ 1 / Uhi ^ 8 ≤ Real.exp (-Yv a) ∧ Real.exp (-Yv a) ≤ 1 / Ulo ^ 8 ∧
      3.141592 * Flo * (1 / Uhi ^ 8) ≤ Kf a ∧ Kf a ≤ 3.141593 * Fhi * (1 / Ulo ^ 8) := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hy1 : ylo ≤ Yv a := by unfold Yv; nlinarith [Real.exp_pos (2 * a)]
  have hy2 : Yv a ≤ yhi := by unfold Yv; nlinarith [Real.exp_pos (2 * a)]
  have e8 : ∀ z : ℝ, Real.exp z = Real.exp (z / 8) ^ 8 := fun z => by rw [← Real.exp_nat_mul]; ring_nf
  have hX1 : 1 / Uhi ^ 8 ≤ Real.exp (-Yv a) := by
    rw [Real.exp_neg, one_div]
    have : Real.exp (Yv a) ≤ Uhi ^ 8 := by
      calc Real.exp (Yv a) ≤ Real.exp yhi := Real.exp_le_exp.mpr hy2
        _ = Real.exp (yhi / 8) ^ 8 := e8 yhi
        _ ≤ Uhi ^ 8 := by gcongr
    gcongr
  have hX2 : Real.exp (-Yv a) ≤ 1 / Ulo ^ 8 := by
    rw [Real.exp_neg, one_div]
    have : Ulo ^ 8 ≤ Real.exp (Yv a) := by
      calc Ulo ^ 8 ≤ Real.exp (ylo / 8) ^ 8 := by gcongr
        _ = Real.exp ylo := (e8 ylo).symm
        _ ≤ Real.exp (Yv a) := Real.exp_le_exp.mpr hy1
    gcongr
  have hUhi : 0 < Uhi := by linarith [Real.exp_pos (yhi / 8)]
  refine ⟨hy1, hy2, hX1, hX2, ?_, ?_⟩
  · unfold Kf
    have h0 : 0 ≤ 1 / Uhi ^ 8 := by positivity
    calc 3.141592 * Flo * (1 / Uhi ^ 8) ≤ Real.pi * Real.exp (5 * a / 2) * (1 / Uhi ^ 8) := by gcongr
      _ ≤ _ := by gcongr
  · unfold Kf
    have hFhi : 0 ≤ Fhi := le_trans (Real.exp_pos _).le hF2
    calc Real.pi * Real.exp (5 * a / 2) * Real.exp (-Yv a) ≤ 3.141593 * Fhi * Real.exp (-Yv a) := by gcongr
      _ ≤ _ := by gcongr

/-- The upper end of the `σ` enclosure. -/
noncomputable def sUp (c : List ℝ) (ylo yhi Xlo Xhi : ℝ) : ℝ :=
  (pl c ylo + (yhi - ylo) * plD (absL c) yhi) +
    4 * max ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
      ((pl c (4 * ylo) + (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) +
    18 * pl (absL c) (9 * yhi) * Xhi ^ 8

/-- The lower end of the `σ` enclosure. -/
noncomputable def sLo (c : List ℝ) (ylo yhi Xlo Xhi : ℝ) : ℝ :=
  (pl c ylo - (yhi - ylo) * plD (absL c) yhi) +
    4 * min ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xlo ^ 3)
      ((pl c (4 * ylo) - (4 * yhi - 4 * ylo) * plD (absL c) (4 * yhi)) * Xhi ^ 3) -
    18 * pl (absL c) (9 * yhi) * Xhi ^ 8

/-- `gS (pl c) a = K σ` with `sLo ≤ σ ≤ sUp`. -/
theorem gS_encl (c : List ℝ) (hL : c.length ≤ 8) {a ylo yhi Xlo Xhi : ℝ} (ha : 0 ≤ a)
    (hy1 : ylo ≤ Yv a) (hy2 : Yv a ≤ yhi) (hylo : 0 ≤ ylo)
    (hX1 : Xlo ≤ Real.exp (-Yv a)) (hX2 : Real.exp (-Yv a) ≤ Xhi) (hXlo : 0 ≤ Xlo) :
    ∃ σ, gS (pl c) a = Kf a * σ ∧ sLo c ylo yhi Xlo Xhi ≤ σ ∧ σ ≤ sUp c ylo yhi Xlo Xhi := by
  obtain ⟨ρ, hρ, hS⟩ := gS_split3 c hL ha
  have hT : |ρ| ≤ 18 * pl (absL c) (9 * yhi) * Xhi ^ 8 := by
    refine hρ.trans ?_
    have h1 := pl_absL_mono c (show 0 ≤ 9 * Yv a by linarith) (show 9 * Yv a ≤ 9 * yhi by linarith)
    have h2 : Real.exp (-Yv a) ^ 8 ≤ Xhi ^ 8 := by gcongr
    have h0 := pl_absL_nonneg c (show 0 ≤ 9 * Yv a by linarith)
    have h0' : 0 ≤ 18 * pl (absL c) (9 * yhi) := by linarith
    calc 18 * pl (absL c) (9 * Yv a) * Real.exp (-Yv a) ^ 8 ≤ 18 * pl (absL c) (9 * yhi) * Real.exp (-Yv a) ^ 8 := by
          gcongr
      _ ≤ _ := by gcongr
  obtain ⟨l, u⟩ := sigma_encl c hy1 hy2 hylo hX1 hX2 hXlo hT
  exact ⟨_, hS, l, u⟩

theorem gS_upper (c : List ℝ) (hL : c.length ≤ 8) {a ylo yhi Xlo Xhi Khi σhi : ℝ} (ha : 0 ≤ a)
    (hy1 : ylo ≤ Yv a) (hy2 : Yv a ≤ yhi) (hylo : 0 ≤ ylo)
    (hX1 : Xlo ≤ Real.exp (-Yv a)) (hX2 : Real.exp (-Yv a) ≤ Xhi) (hXlo : 0 ≤ Xlo)
    (hK : Kf a ≤ Khi) (hσ : sUp c ylo yhi Xlo Xhi ≤ σhi) (hσ0 : 0 ≤ σhi) : gS (pl c) a ≤ Khi * σhi := by
  obtain ⟨σ, hS, -, hu⟩ := gS_encl c hL ha hy1 hy2 hylo hX1 hX2 hXlo
  rw [hS]
  calc Kf a * σ ≤ Kf a * σhi := mul_le_mul_of_nonneg_left (hu.trans hσ) (Kf_pos a).le
    _ ≤ Khi * σhi := mul_le_mul_of_nonneg_right hK hσ0

theorem gS_upper_neg (c : List ℝ) (hL : c.length ≤ 8) {a ylo yhi Xlo Xhi Klo σhi : ℝ} (ha : 0 ≤ a)
    (hy1 : ylo ≤ Yv a) (hy2 : Yv a ≤ yhi) (hylo : 0 ≤ ylo)
    (hX1 : Xlo ≤ Real.exp (-Yv a)) (hX2 : Real.exp (-Yv a) ≤ Xhi) (hXlo : 0 ≤ Xlo)
    (hK : Klo ≤ Kf a) (hσ : sUp c ylo yhi Xlo Xhi ≤ σhi) (hσ0 : σhi ≤ 0) : gS (pl c) a ≤ Klo * σhi := by
  obtain ⟨σ, hS, -, hu⟩ := gS_encl c hL ha hy1 hy2 hylo hX1 hX2 hXlo
  rw [hS]
  calc Kf a * σ ≤ Kf a * σhi := mul_le_mul_of_nonneg_left (hu.trans hσ) (Kf_pos a).le
    _ ≤ Klo * σhi := mul_le_mul_of_nonpos_right hK hσ0

theorem gS_lower (c : List ℝ) (hL : c.length ≤ 8) {a ylo yhi Xlo Xhi Klo σlo : ℝ} (ha : 0 ≤ a)
    (hy1 : ylo ≤ Yv a) (hy2 : Yv a ≤ yhi) (hylo : 0 ≤ ylo)
    (hX1 : Xlo ≤ Real.exp (-Yv a)) (hX2 : Real.exp (-Yv a) ≤ Xhi) (hXlo : 0 ≤ Xlo)
    (hK : Klo ≤ Kf a) (hσ : σlo ≤ sLo c ylo yhi Xlo Xhi) (hσ0 : 0 ≤ σlo) :
    Klo * σlo ≤ gS (pl c) a := by
  obtain ⟨σ, hS, hl, -⟩ := gS_encl c hL ha hy1 hy2 hylo hX1 hX2 hXlo
  rw [hS]
  calc Klo * σlo ≤ Kf a * σlo := mul_le_mul_of_nonneg_right hK hσ0
    _ ≤ Kf a * σ := mul_le_mul_of_nonneg_left (hσ.trans hl) (Kf_pos a).le

/-- Linearity: `gS (a p − q) = a gS p − gS q`. -/
theorem gS_lin {c d e : List ℝ} {a : ℝ} (he : ∀ y, pl e y = a * pl c y - pl d y) (u : ℝ) (hu : 0 ≤ u) :
    gS (pl e) u = a * gS (pl c) u - gS (pl d) u := by
  have hc := summable_gT (pl_absL_nonneg c zero_le_one) (pl_growth c) (show -1 / 4 < u by linarith)
  have hd := summable_gT (pl_absL_nonneg d zero_le_one) (pl_growth d) (show -1 / 4 < u by linarith)
  unfold gS
  rw [← tsum_mul_left, ← (hc.mul_left a).tsum_sub hd]
  congr 1; funext n
  unfold gT; rw [he]; ring

/-- The list of `a p₂ − p₁`. -/
noncomputable def cb (a : ℝ) : List ℝ := [-75 / 4 * a + 15 / 2, 165 / 2 * a - 15, -56 * a + 4, 8 * a]

theorem pl_cb (a y : ℝ) : pl (cb a) y = a * pl (cs 2) y - pl (cs 1) y := by
  simp only [cb, cs, pl_cons, pl_nil]; ring

theorem beta_eq (a : ℝ) (ha : 0 ≤ a) : a * S 2 a - S 1 a = gS (pl (cb a)) a :=
  (gS_lin (pl_cb a) a ha).symm

/-- The `σ₆ ≤ 0` step on a `y`-subinterval, via shifted Horner upper bounds. -/
theorem sigma6_nonpos {c sh1 sh2 : List ℝ} {yl yr Xlo Xhi y X ρ : ℝ}
    (hsh1 : ∀ s, pl sh1 s = pl c (yl + s)) (hsh2 : ∀ s, pl sh2 s = pl c (4 * yl + s))
    (hy1 : yl ≤ y) (hy2 : y ≤ yr) (hyl : 0 ≤ yl) (hX1 : Xlo ≤ X) (hX2 : X ≤ Xhi) (hXlo : 0 ≤ Xlo)
    (hρ : |ρ| ≤ 18 * pl (absL c) (9 * y) * X ^ 8)
    (hfin : plUp sh1 (yr - yl) + 4 * max (plUp sh2 (4 * yr - 4 * yl) * Xlo ^ 3)
      (plUp sh2 (4 * yr - 4 * yl) * Xhi ^ 3) + 18 * pl (absL c) (9 * yr) * Xhi ^ 8 ≤ 0) :
    pl c y + 4 * pl c (4 * y) * X ^ 3 + ρ ≤ 0 := by
  have h1 : pl c y ≤ plUp sh1 (yr - yl) := by
    have := pl_le_plUp sh1 (show 0 ≤ y - yl by linarith) (show y - yl ≤ yr - yl by linarith)
    rwa [hsh1, add_sub_cancel] at this
  have h2 : pl c (4 * y) ≤ plUp sh2 (4 * yr - 4 * yl) := by
    have := pl_le_plUp sh2 (show 0 ≤ 4 * y - 4 * yl by linarith) (show 4 * y - 4 * yl ≤ 4 * yr - 4 * yl by linarith)
    rwa [hsh2, add_sub_cancel] at this
  have hX0 : 0 ≤ X := by linarith
  have hX3 : Xlo ^ 3 ≤ X ^ 3 := by gcongr
  have hX3' : X ^ 3 ≤ Xhi ^ 3 := by gcongr
  have h3 : pl c (4 * y) * X ^ 3 ≤ max (plUp sh2 (4 * yr - 4 * yl) * Xlo ^ 3) (plUp sh2 (4 * yr - 4 * yl) * Xhi ^ 3) := by
    have : pl c (4 * y) * X ^ 3 ≤ plUp sh2 (4 * yr - 4 * yl) * X ^ 3 := mul_le_mul_of_nonneg_right h2 (by positivity)
    rcases le_total 0 (plUp sh2 (4 * yr - 4 * yl)) with h | h
    · exact this.trans ((mul_le_mul_of_nonneg_left hX3' h).trans (le_max_right _ _))
    · exact this.trans ((mul_le_mul_of_nonpos_left hX3 h).trans (le_max_left _ _))
  have h4 : 18 * pl (absL c) (9 * y) * X ^ 8 ≤ 18 * pl (absL c) (9 * yr) * Xhi ^ 8 := by
    have := pl_absL_mono c (show 0 ≤ 9 * y by linarith) (show 9 * y ≤ 9 * yr by linarith)
    have h0 := pl_absL_nonneg c (show 0 ≤ 9 * y by linarith)
    have h8 : X ^ 8 ≤ Xhi ^ 8 := by gcongr
    have h0' : 0 ≤ 18 * pl (absL c) (9 * yr) := by linarith
    calc 18 * pl (absL c) (9 * y) * X ^ 8 ≤ 18 * pl (absL c) (9 * yr) * X ^ 8 := by gcongr
      _ ≤ _ := by gcongr
  have h5 := (abs_le.mp hρ).2
  linarith

-- BEGIN GENERATED (certgen/emit.py)
/-! ## §I  The certificate numbers

Generated by `certgen/emit.py` (exact rationals, `/usr/bin/python3`); every number is re-checked here by `norm_num`.
Grid `0 < 17/200 < 1/10 < 3/25 < 7/50 < 4/25`; `π ∈ (3.141592, 3.141593)` (`Real.pi_gt_d6`, `Real.pi_lt_d6`);
`exp` of a rational point in `[0,1]` from its Taylor polynomial (`Real.sum_le_exp_of_nonneg`, `Real.exp_bound'`). -/

theorem atoms_0 : (392699 / 125000 : ℝ) ≤ Yv 0 ∧ Yv 0 ≤ (3.141593 : ℝ) ∧ (108034758235033 / 2500000000000000 : ℝ) ≤ Real.exp (-Yv 0) ∧ Real.exp (-Yv 0) ≤ (216069732540181 / 5000000000000000 : ℝ) ∧
    (3394011321931 / 25000000000000 : ℝ) ≤ Kf 0 ∧ Kf 0 ≤ (0.13576063185203 : ℝ) := by
  have hE1 : (1 : ℝ) ≤ Real.exp (2 * 0) := by simp
  have hE2 : Real.exp (2 * 0) ≤ (1 : ℝ) := by simp
  have hF1 : (1 : ℝ) ≤ Real.exp (5 * 0 / 2) := by simp
  have hF2 : Real.exp (5 * 0 / 2) ≤ (1 : ℝ) := by simp
  have hU1 : (185121568687 / 125000000000 : ℝ) ≤ Real.exp ((392699 / 125000 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((3.141593 : ℝ) / 8) ≤ (740486367309 / 500000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_encl hE1 hE2 (by norm_num) (by norm_num) (by norm_num) hU1 hU2
    (by norm_num) hF1 hF2 (by norm_num)
  exact ⟨h1, h2, le_trans (by norm_num) h3, le_trans h4 (by norm_num), le_trans (by norm_num) h5,
    le_trans h6 (by norm_num)⟩

theorem atoms_a1 : (2327340149 / 625000000 : ℝ) ≤ Yv (17 / 200 : ℝ) ∧ Yv (17 / 200 : ℝ) ≤ (18618727119 / 5000000000 : ℝ) ∧ (0.0241433711331729 : ℝ) ≤ Real.exp (-Yv (17 / 200 : ℝ)) ∧ Real.exp (-Yv (17 / 200 : ℝ)) ≤ (1886203105691 / 78125000000000 : ℝ) ∧
    (1172587562021 / 12500000000000 : ℝ) ≤ Kf (17 / 200 : ℝ) ∧ Kf (17 / 200 : ℝ) ≤ (58629466263 / 625000000000 : ℝ) := by
  have hE1 : (29632621283 / 25000000000 : ℝ) ≤ Real.exp (2 * (17 / 200 : ℝ)) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hE2 : Real.exp (2 * (17 / 200 : ℝ)) ≤ (1.185304851321 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hF1 : (247353222713 / 200000000000 : ℝ) ≤ Real.exp (5 * (17 / 200 : ℝ) / 2) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hF2 : Real.exp (5 * (17 / 200 : ℝ) / 2) ≤ (618383056783 / 500000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hU1 : (1.592759473363 : ℝ) ≤ Real.exp ((2327340149 / 625000000 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((18618727119 / 5000000000 : ℝ) / 8) ≤ (1.592759709371 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_encl hE1 hE2 (by norm_num) (by norm_num) (by norm_num) hU1 hU2
    (by norm_num) hF1 hF2 (by norm_num)
  exact ⟨h1, h2, le_trans (by norm_num) h3, le_trans h4 (by norm_num), le_trans (by norm_num) h5,
    le_trans h6 (by norm_num)⟩

theorem atoms_a2 : (19185745669 / 5000000000 : ℝ) ≤ Yv (1 / 10 : ℝ) ∧ Yv (1 / 10 : ℝ) ≤ (3.8371503553 : ℝ) ∧ (53887344560699 / 2500000000000000 : ℝ) ≤ Real.exp (-Yv (1 / 10 : ℝ)) ∧ Real.exp (-Yv (1 / 10 : ℝ)) ≤ (107774820768549 / 5000000000000000 : ℝ) ∧
    (4347505915579 / 50000000000000 : ℝ) ≤ Kf (1 / 10 : ℝ) ∧ Kf (1 / 10 : ℝ) ≤ (1739005043973 / 20000000000000 : ℝ) := by
  have hE1 : (15267534477 / 12500000000 : ℝ) ≤ Real.exp (2 * (1 / 10 : ℝ)) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hE2 : Real.exp (2 * (1 / 10 : ℝ)) ≤ (1.221402758161 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hF1 : (1.284025416687 : ℝ) ≤ Real.exp (5 * (1 / 10 : ℝ) / 2) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hF2 : Real.exp (5 * (1 / 10 : ℝ) / 2) ≤ (80251588543 / 62500000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hU1 : (403874650827 / 250000000000 : ℝ) ≤ Real.exp ((19185745669 / 5000000000 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((3.8371503553 : ℝ) / 8) ≤ (64619953999 / 40000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_encl hE1 hE2 (by norm_num) (by norm_num) (by norm_num) hU1 hU2
    (by norm_num) hF1 hF2 (by norm_num)
  exact ⟨h1, h2, le_trans (by norm_num) h3, le_trans h4 (by norm_num), le_trans (by norm_num) h5,
    le_trans h6 (by norm_num)⟩

theorem atoms_a3 : (19968730803 / 5000000000 : ℝ) ≤ Yv (3 / 25 : ℝ) ∧ Yv (3 / 25 : ℝ) ≤ (499218429 / 125000000 : ℝ) ∧ (36861034869931 / 2000000000000000 : ℝ) ≤ Real.exp (-Yv (3 / 25 : ℝ)) ∧ Real.exp (-Yv (3 / 25 : ℝ)) ≤ (0.0184305408676927 : ℝ) ∧
    (0.07815839906877 : ℝ) ≤ Kf (3 / 25 : ℝ) ∧ Kf (3 / 25 : ℝ) ≤ (488490770743 / 6250000000000 : ℝ) := by
  have hE1 : (1.271249150321 : ℝ) ≤ Real.exp (2 * (3 / 25 : ℝ)) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hE2 : Real.exp (2 * (3 / 25 : ℝ)) ≤ (635624575161 / 500000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hF1 : (674929403787 / 500000000000 : ℝ) ≤ Real.exp (5 * (3 / 25 : ℝ) / 2) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hF2 : Real.exp (5 * (3 / 25 : ℝ) / 2) ≤ (1.349858807577 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hU1 : (1.647432919581 : ℝ) ≤ Real.exp ((19968730803 / 5000000000 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((499218429 / 125000000 : ℝ) / 8) ≤ (1.647433181401 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_encl hE1 hE2 (by norm_num) (by norm_num) (by norm_num) hU1 hU2
    (by norm_num) hF1 hF2 (by norm_num)
  exact ⟨h1, h2, le_trans (by norm_num) h3, le_trans h4 (by norm_num), le_trans (by norm_num) h5,
    le_trans h6 (by norm_num)⟩

theorem atoms_a4 : (4.1567340333 : ℝ) ≤ Yv (7 / 50 : ℝ) ∧ Yv (7 / 50 : ℝ) ≤ (20783676783 / 5000000000 : ℝ) ∧ (0.0156585942933439 : ℝ) ≤ Real.exp (-Yv (7 / 50 : ℝ)) ∧ Real.exp (-Yv (7 / 50 : ℝ)) ≤ (31317230028921 / 2000000000000000 : ℝ) ∧
    (0.06980806867697 : ℝ) ≤ Kf (7 / 50 : ℝ) ∧ Kf (7 / 50 : ℝ) ≤ (0.06980818327551 : ℝ) := by
  have hE1 : (82695613271 / 62500000000 : ℝ) ≤ Real.exp (2 * (7 / 50 : ℝ)) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hE2 : Real.exp (2 * (7 / 50 : ℝ)) ≤ (661564906169 / 500000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hF1 : (283813509717 / 200000000000 : ℝ) ≤ Real.exp (5 * (7 / 50 : ℝ) / 2) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hF2 : Real.exp (5 * (7 / 50 : ℝ) / 2) ≤ (709533774297 / 500000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hU1 : (84067055453 / 50000000000 : ℝ) ≤ Real.exp ((4.1567340333 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((20783676783 / 5000000000 : ℝ) / 8) ≤ (210167673397 / 125000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_encl hE1 hE2 (by norm_num) (by norm_num) (by norm_num) hU1 hU2
    (by norm_num) hF1 hF2 (by norm_num)
  exact ⟨h1, h2, le_trans (by norm_num) h3, le_trans h4 (by norm_num), le_trans (by norm_num) h5,
    le_trans h6 (by norm_num)⟩

theorem atoms_a5 : (21631867837 / 5000000000 : ℝ) ≤ Yv (4 / 25 : ℝ) ∧ Yv (4 / 25 : ℝ) ≤ (21631874723 / 5000000000 : ℝ) ∧ (66076836006883 / 5000000000000000 : ℝ) ≤ Real.exp (-Yv (4 / 25 : ℝ)) ∧ Real.exp (-Yv (4 / 25 : ℝ)) ≤ (129056498063 / 9765625000000 : ℝ) ∧
    (0.06193652139989 : ℝ) ≤ Kf (4 / 25 : ℝ) ∧ Kf (4 / 25 : ℝ) ≤ (3096831320781 / 50000000000000 : ℝ) := by
  have hE1 : (344281941083 / 250000000000 : ℝ) ≤ Real.exp (2 * (4 / 25 : ℝ)) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hE2 : Real.exp (2 * (4 / 25 : ℝ)) ≤ (1.377127764337 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hF1 : (1.491824697611 : ℝ) ≤ Real.exp (5 * (4 / 25 : ℝ) / 2) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 10)
  have hF2 : Real.exp (5 * (4 / 25 : ℝ) / 2) ≤ (372956174411 / 250000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 10 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  have hU1 : (1.717374542599 : ℝ) ≤ Real.exp ((21631867837 / 5000000000 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((21631874723 / 5000000000 : ℝ) / 8) ≤ (858687419123 / 500000000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_encl hE1 hE2 (by norm_num) (by norm_num) (by norm_num) hU1 hU2
    (by norm_num) hF1 hF2 (by norm_num)
  exact ⟨h1, h2, le_trans (by norm_num) h3, le_trans h4 (by norm_num), le_trans (by norm_num) h5,
    le_trans h6 (by norm_num)⟩

theorem S0_0 : S 0 0 ≤ (0.13576063185203 : ℝ) * (1645165217049 / 500000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_0
  exact gS_upper (cs 0) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S0_a1 : S 0 (17 / 200 : ℝ) ≤ (58629466263 / 625000000000 : ℝ) * (4.448998938187 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a1
  exact gS_upper (cs 0) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S1_a1 : S 1 (17 / 200 : ℝ) ≤ (1172587562021 / 12500000000000 : ℝ) * (-7.14666952697 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a1
  exact gS_upper_neg (cs 1) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h5
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem B_a1 : (17 / 200 : ℝ) * S 2 (17 / 200 : ℝ) - S 1 (17 / 200 : ℝ) ≤ (58629466263 / 625000000000 : ℝ) * (423296090717 / 500000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a1
  rw [beta_eq _ (by norm_num)]
  exact gS_upper (cb _) (by simp [cb]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cb, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S0_a2 : S 0 (1 / 10 : ℝ) ≤ (1739005043973 / 20000000000000 : ℝ) * (2337705118757 / 500000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a2
  exact gS_upper (cs 0) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S1_a2 : S 1 (1 / 10 : ℝ) ≤ (4347505915579 / 50000000000000 : ℝ) * (-1108298382607 / 125000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a2
  exact gS_upper_neg (cs 1) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h5
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem B_a2 : (1 / 10 : ℝ) * S 2 (1 / 10 : ℝ) - S 1 (1 / 10 : ℝ) ≤ (1739005043973 / 20000000000000 : ℝ) * (73044437273 / 50000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a2
  rw [beta_eq _ (by norm_num)]
  exact gS_upper (cb _) (by simp [cb]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cb, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S0_a3 : S 0 (3 / 25 : ℝ) ≤ (488490770743 / 6250000000000 : ℝ) * (124705495953 / 25000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a3
  exact gS_upper (cs 0) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S1_a3 : S 1 (3 / 25 : ℝ) ≤ (0.07815839906877 : ℝ) * (-2853382910287 / 250000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a3
  exact gS_upper_neg (cs 1) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h5
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem B_a3 : (3 / 25 : ℝ) * S 2 (3 / 25 : ℝ) - S 1 (3 / 25 : ℝ) ≤ (488490770743 / 6250000000000 : ℝ) * (85279850217 / 31250000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a3
  rw [beta_eq _ (by norm_num)]
  exact gS_upper (cb _) (by simp [cb]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cb, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S0_a4 : S 0 (7 / 50 : ℝ) ≤ (0.06980818327551 : ℝ) * (1328483834171 / 250000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a4
  exact gS_upper (cs 0) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S1_a4 : S 1 (7 / 50 : ℝ) ≤ (0.06980806867697 : ℝ) * (-3568986112499 / 250000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a4
  exact gS_upper_neg (cs 1) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h5
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem B_a4 : (7 / 50 : ℝ) * S 2 (7 / 50 : ℝ) - S 1 (7 / 50 : ℝ) ≤ (0.06980818327551 : ℝ) * (4.68763895101 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a4
  rw [beta_eq _ (by norm_num)]
  exact gS_upper (cb _) (by simp [cb]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cb, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S1_a5 : S 1 (4 / 25 : ℝ) ≤ (0.06193652139989 : ℝ) * (-17.483093151277 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a5
  exact gS_upper_neg (cs 1) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h5
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S4_0 : S 4 0 ≤ (0.13576063185203 : ℝ) * (747884694049053 / 250000000000 : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_0
  exact gS_upper (cs 4) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h6
    (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def]) (by norm_num)

theorem S4_u1_pos : 0 < S 4 u1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a5
  have := gS_lower (cs 4) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h5
    (σlo := (906040601407029 / 500000000000 : ℝ)) (by simp only [sLo, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [min_def])
    (by norm_num)
  unfold u1 S
  exact lt_of_lt_of_le (by norm_num) this

theorem S2_u1_neg : S 2 u1 < 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := atoms_a5
  have := gS_upper_neg (cs 2) (by simp [cs]) (by norm_num) h1 h2 (by norm_num) h3 h4 (by norm_num) h5
    (σhi := (-61.930828363509 : ℝ)) (by simp only [sUp, cs, pl_cons, pl_nil, plD_cons, plD_nil, absL_cons, absL_nil]; norm_num [max_def])
    (by norm_num)
  unfold u1 S
  exact lt_of_le_of_lt this (by norm_num)

/-- `y` lies in `[3.14, 4.33]` on `[0, u1]`. -/
theorem Yv_range {x : ℝ} (hx : x ∈ Set.Icc 0 u1) : (3.14 : ℝ) ≤ Yv x ∧ Yv x ≤ 4.33 := by
  have h5 := (atoms_a5).2.1
  constructor
  · unfold Yv
    have : 1 ≤ Real.exp (2 * x) := Real.one_le_exp (by linarith [hx.1])
    nlinarith [Real.pi_gt_d2]
  · have : Yv x ≤ Yv (4 / 25) := by
      unfold Yv
      have : Real.exp (2 * x) ≤ Real.exp (2 * (4 / 25)) := Real.exp_le_exp.mpr (by have := hx.2; unfold u1 at this; linarith)
      nlinarith [Real.pi_pos]
    linarith

theorem expneg_encl {y yl yr Ulo Uhi : ℝ} (hy1 : yl ≤ y) (hy2 : y ≤ yr) (hU1 : Ulo ≤ Real.exp (yl / 8))
    (hU2 : Real.exp (yr / 8) ≤ Uhi) (hUlo : 0 < Ulo) : 1 / Uhi ^ 8 ≤ Real.exp (-y) ∧ Real.exp (-y) ≤ 1 / Ulo ^ 8 := by
  have e8 : ∀ z : ℝ, Real.exp z = Real.exp (z / 8) ^ 8 := fun z => by rw [← Real.exp_nat_mul]; ring_nf
  have hUhi : 0 < Uhi := by linarith [Real.exp_pos (yr / 8)]
  rw [Real.exp_neg, one_div, one_div]
  constructor
  · have : Real.exp y ≤ Uhi ^ 8 := by
      calc Real.exp y ≤ Real.exp yr := Real.exp_le_exp.mpr hy2
        _ = Real.exp (yr / 8) ^ 8 := e8 yr
        _ ≤ Uhi ^ 8 := by gcongr
    gcongr
  · have : Ulo ^ 8 ≤ Real.exp y := by
      calc Ulo ^ 8 ≤ Real.exp (yl / 8) ^ 8 := by gcongr
        _ = Real.exp yl := (e8 yl).symm
        _ ≤ Real.exp y := Real.exp_le_exp.mpr hy1
    gcongr

noncomputable def sh6_0 : List ℝ := [(-30825032219849099 / 195312500000 : ℝ), (-1755106644202223 / 7812500000 : ℝ), (1518903186027 / 39062500 : ℝ), (16940992387 / 156250 : ℝ), (61100016 / 3125 : ℝ), (-3876872 / 625 : ℝ), (-25664 / 25 : ℝ), (128 : ℝ)]
noncomputable def sh6'_0 : List ℝ := [(-34816803777122183407 / 390625000000 : ℝ), (154041238876426717 / 7812500000 : ℝ), (777222964595199 / 19531250 : ℝ), (2102351123947 / 156250 : ℝ), (6580657524 / 3125 : ℝ), (108937048 / 625 : ℝ), (185344 / 25 : ℝ), (128 : ℝ)]
theorem sigma6_0 {y X ρ : ℝ} (hy1 : (157 / 50 : ℝ) ≤ y) (hy2 : y ≤ (18 / 5 : ℝ)) (hX : X = Real.exp (-y))
    (hρ : |ρ| ≤ 18 * pl (absL (cs 6)) (9 * y) * X ^ 8) : pl (cs 6) y + 4 * pl (cs 6) (4 * y) * X ^ 3 + ρ ≤ 0 := by
  have hU1 : (1.480677865281 : ℝ) ≤ Real.exp ((157 / 50 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((18 / 5 : ℝ) / 8) ≤ (1.568312185491 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨hX1, hX2⟩ := expneg_encl hy1 hy2 hU1 hU2 (by norm_num)
  rw [← hX] at hX1 hX2
  refine sigma6_nonpos (sh1 := sh6_0) (sh2 := sh6'_0) (yl := (157 / 50 : ℝ)) (yr := (18 / 5 : ℝ)) (Xlo := (0.0273237224471767 : ℝ)) (Xhi := (54103497377469 / 1250000000000000 : ℝ))
    (fun s => by simp only [sh6_0, cs, pl_cons, pl_nil]; ring) (fun s => by simp only [sh6'_0, cs, pl_cons, pl_nil]; ring)
    hy1 hy2 (by norm_num) (le_trans (by norm_num) hX1) (le_trans hX2 (by norm_num)) (by norm_num) hρ ?_
  simp only [sh6_0, sh6'_0, cs, plUp_cons, plUp_nil, pl_cons, pl_nil, absL_cons, absL_nil]
  norm_num [max_def]

noncomputable def sh6_1 : List ℝ := [(-1208225513931 / 5000000 : ℝ), (-56974265547 / 500000 : ℝ), (1291613443 / 6250 : ℝ), (32368667 / 250 : ℝ), (61572 / 25 : ℝ), (-211688 / 25 : ℝ), (-3072 / 5 : ℝ), (128 : ℝ)]
noncomputable def sh6'_1 : List ℝ := [(969016566440721 / 5000000 : ℝ), (183126819257013 / 500000 : ℝ), (1056447614257 / 6250 : ℝ), (8957480027 / 250 : ℝ), (102844308 / 25 : ℝ), (6631192 / 25 : ℝ), (45312 / 5 : ℝ), (128 : ℝ)]
theorem sigma6_1 {y X ρ : ℝ} (hy1 : (18 / 5 : ℝ) ≤ y) (hy2 : y ≤ (4 : ℝ)) (hX : X = Real.exp (-y))
    (hρ : |ρ| ≤ 18 * pl (absL (cs 6)) (9 * y) * X ^ 8) : pl (cs 6) y + 4 * pl (cs 6) (4 * y) * X ^ 3 + ρ ≤ 0 := by
  have hU1 : (1.56831218549 : ℝ) ≤ Real.exp ((18 / 5 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((4 : ℝ) / 8) ≤ (1.648721270701 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨hX1, hX2⟩ := expneg_encl hy1 hy2 hU1 hU2 (by norm_num)
  rw [← hX] at hX1 hX2
  refine sigma6_nonpos (sh1 := sh6_1) (sh2 := sh6'_1) (yl := (18 / 5 : ℝ)) (yr := (4 : ℝ)) (Xlo := (91578194443283 / 5000000000000000 : ℝ)) (Xhi := (0.0273237224473161 : ℝ))
    (fun s => by simp only [sh6_1, cs, pl_cons, pl_nil]; ring) (fun s => by simp only [sh6'_1, cs, pl_cons, pl_nil]; ring)
    hy1 hy2 (by norm_num) (le_trans (by norm_num) hX1) (le_trans hX2 (by norm_num)) (by norm_num) hρ ?_
  simp only [sh6_1, sh6'_1, cs, plUp_cons, plUp_nil, pl_cons, pl_nil, absL_cons, absL_nil]
  norm_num [max_def]

noncomputable def sh6_2 : List ℝ := [(-15737523 / 64 : ℝ), (3617229 / 32 : ℝ), (717529 / 2 : ℝ), (238391 / 2 : ℝ), (-15660 : ℝ), (-9512 : ℝ), (-256 : ℝ), (128 : ℝ)]
noncomputable def sh6'_2 : List ℝ := [(88907920005 / 64 : ℝ), (40288175181 / 32 : ℝ), (831972757 / 2 : ℝ), (139440311 / 2 : ℝ), (6602100 : ℝ), (359128 : ℝ), (10496 : ℝ), (128 : ℝ)]
theorem sigma6_2 {y X ρ : ℝ} (hy1 : (4 : ℝ) ≤ y) (hy2 : y ≤ (4.33 : ℝ)) (hX : X = Real.exp (-y))
    (hρ : |ρ| ≤ 18 * pl (absL (cs 6)) (9 * y) * X ^ 8) : pl (cs 6) y + 4 * pl (cs 6) (4 * y) * X ^ 3 + ρ ≤ 0 := by
  have hU1 : (1.6487212707 : ℝ) ≤ Real.exp ((4 : ℝ) / 8) :=
    le_trans (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num) (Real.sum_le_exp_of_nonneg (by norm_num) 14)
  have hU2 : Real.exp ((4.33 : ℝ) / 8) ≤ (107384575747 / 62500000000 : ℝ) :=
    le_trans (Real.exp_bound' (by norm_num) (by norm_num) (show 0 < 14 by norm_num)) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num)
  obtain ⟨hX1, hX2⟩ := expneg_encl hy1 hy2 hU1 hU2 (by norm_num)
  rw [← hX] at hX1 hX2
  refine sigma6_nonpos (sh1 := sh6_2) (sh2 := sh6'_2) (yl := (4 : ℝ)) (yr := (4.33 : ℝ)) (Xlo := (65837737450313 / 5000000000000000 : ℝ)) (Xhi := (5723637152733 / 312500000000000 : ℝ))
    (fun s => by simp only [sh6_2, cs, pl_cons, pl_nil]; ring) (fun s => by simp only [sh6'_2, cs, pl_cons, pl_nil]; ring)
    hy1 hy2 (by norm_num) (le_trans (by norm_num) hX1) (le_trans hX2 (by norm_num)) (by norm_num) hρ ?_
  simp only [sh6_2, sh6'_2, cs, plUp_cons, plUp_nil, pl_cons, pl_nil, absL_cons, absL_nil]
  norm_num [max_def]

/-- **`Φ⁽⁶⁾ ≤ 0` on `[0, 4/25]`.** -/
theorem S6_nonpos : ∀ x ∈ Set.Icc 0 u1, S 6 x ≤ 0 := by
  intro x hx
  obtain ⟨ρ, hρ, hS⟩ := gS_split3 (cs 6) (by simp [cs]) hx.1
  unfold S; rw [hS]
  refine mul_nonpos_of_nonneg_of_nonpos (Kf_pos x).le ?_
  obtain ⟨hy0, hy3⟩ := Yv_range hx
  rcases le_or_gt (Yv x) 3.6 with h1 | h1
  · exact sigma6_0 (by linarith) (by linarith) rfl hρ
  rcases le_or_gt (Yv x) 4.0 with h2 | h2
  · exact sigma6_1 (by linarith) (by linarith) rfl hρ
  · exact sigma6_2 (by linarith) (by linarith) rfl hρ

/-- **`D ≤ 0` on `(0, 4/25]`.** -/
theorem D_nonpos_small (hpos : ∀ t, 0 < t → 0 < S 0 t) : ∀ t ∈ Set.Ioc 0 u1, Dfun t ≤ 0 := by
  have C := chain_of S6_nonpos S4_u1_pos S2_u1_neg
  intro t ht
  rcases le_or_gt t (17 / 200 : ℝ) with h0 | h0
  · exact D_nonpos_first hpos C (b := (17 / 200 : ℝ)) (A0 := (1116743347 / 2500000000 : ℝ)) (A4 := (406.1331944663 : ℝ)) (al := (-15774297971 / 2000000000 : ℝ)) (by norm_num) (by unfold u1; norm_num)
      (le_trans S0_0 (by norm_num)) (le_trans S4_0 (by norm_num)) (le_trans S1_a1 (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) t ⟨ht.1, h0⟩
  rcases le_or_gt t (1 / 10 : ℝ) with h1 | h1
  · exact D_nonpos_mid hpos C (a := (17 / 200 : ℝ)) (b := (1 / 10 : ℝ)) (A0 := (0.4173478931 : ℝ)) (B := (646581692521 / 5000000000 : ℝ)) (al := (-7.7093340393 : ℝ)) (by norm_num) (by norm_num)
      (by unfold u1; norm_num) (le_trans S0_a1 (by norm_num)) (le_trans B_a1 (by norm_num))
      (le_trans S1_a2 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) t ⟨h0.le, h1⟩
  rcases le_or_gt t (3 / 25 : ℝ) with h2 | h2
  · exact D_nonpos_mid hpos C (a := (1 / 10 : ℝ)) (b := (3 / 25 : ℝ)) (A0 := (0.4065280993 : ℝ)) (B := (31756161213 / 250000000 : ℝ)) (al := (-7.4338613399 : ℝ)) (by norm_num) (by norm_num)
      (by unfold u1; norm_num) (le_trans S0_a2 (by norm_num)) (le_trans B_a2 (by norm_num))
      (le_trans S1_a3 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) t ⟨h1.le, h2⟩
  rcases le_or_gt t (7 / 50 : ℝ) with h3 | h3
  · exact D_nonpos_mid hpos C (a := (3 / 25 : ℝ)) (b := (7 / 50 : ℝ)) (A0 := (1949359483 / 5000000000 : ℝ)) (B := (246864709697 / 2000000000 : ℝ)) (al := (-7.1184007899 : ℝ)) (by norm_num) (by norm_num)
      (by unfold u1; norm_num) (le_trans S0_a3 (by norm_num)) (le_trans B_a3 (by norm_num))
      (le_trans S1_a4 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) t ⟨h2.le, h3⟩
  exact D_nonpos_mid hpos C (a := (7 / 50 : ℝ)) (b := (4 / 25 : ℝ)) (A0 := (0.3709561719 : ℝ)) (B := (37267169167 / 312500000 : ℝ)) (al := (-33838811659 / 5000000000 : ℝ)) (by norm_num) (by norm_num)
      (by unfold u1; norm_num) (le_trans S0_a4 (by norm_num)) (le_trans B_a4 (by norm_num))
      (le_trans S1_a5 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) t ⟨h3.le, by unfold u1 at ht; exact ht.2⟩

-- END GENERATED

/-! ## §J  `log Φ(√s)` is concave -/

/-- **`q(t) = −Φ'(t)/(tΦ(t))` is monotone on `(0, ∞)`**, i.e. `log Φ(√s)` is concave, given `Φ > 0` and `Φ' < 0` on
`t ≥ 1/100` (both proved in `Jensen.lean`: `Phi_pos`, `deriv_Phi_neg_of_ge`).  Cut `u₁ = 4/25`: on `(0, u₁]` the
`α/β` monotonicity scheme with the generated point certificates (§G–§I); on `[u₁, ∞)` the `n = 1` term dominates and
`G(y) ≥ 0` is a polynomial certificate (§F). -/
theorem phi_logConcave_of (hpos : ∀ t, 0 < RH.Thesis.Polya.Phi t)
    (hneg : ∀ t, 1 / 100 ≤ t → deriv RH.Thesis.Polya.Phi t < 0) :
    MonotoneOn (fun t => -deriv RH.Thesis.Polya.Phi t / (t * RH.Thesis.Polya.Phi t)) (Set.Ioi 0) := by
  have hpos' : ∀ t, 0 < t → 0 < S 0 t := fun t _ => by rw [← Phi_eq_S0]; exact hpos t
  refine monotone_of_D hpos' (fun t ht => ?_)
  rcases le_or_gt t u1 with h | h
  · exact D_nonpos_small hpos' t ⟨ht, h⟩
  · have hu : 4 / 25 ≤ t := by unfold u1 at h; linarith
    refine D_nonpos_large hu (hpos' t ht) ?_
    have := hneg t (by linarith)
    rwa [deriv_Phi_eq_S1 (by linarith)] at this

end LC

/-- **`log Φ(√s)` is concave on `(0, ∞)`** (the Csordas–Norfolk–Varga key input), **proved**: `LC.phi_logConcave_of`
(§7½) from `Phi_pos` and `deriv_Phi_neg_of_ge`.  Cut `u₁ = 4/25`; below it an `α/β` monotonicity scheme on the
evenness of `Φ` with rational point certificates, above it the `n = 1` term dominates (a polynomial certificate). -/
theorem phi_logConcave : PhiLogConcave :=
  LC.phi_logConcave_of Phi_pos (fun _ ht => deriv_Phi_neg_of_ge ht)

/-- **The Turán inequalities (CNV 1986), non-strict form**, unconditional:
`(2n+1) b(n) b(n+2) ≤ (2n+3) b(n+1)²` for every `n`. -/
theorem turan (n : ℕ) : (2 * n + 1) * b n * b (n + 2) ≤ (2 * n + 3) * b (n + 1) ^ 2 :=
  turan_of_phiLogConcave phi_logConcave n

/-- **Every degree-2 Jensen polynomial `J^{2,n}` of `Ξ` is hyperbolic**, unconditional. -/
theorem jensen_two_hyperbolic (n : ℕ) : Hyperbolic (jensenPoly 2 n) :=
  jensen_two_hyperbolic_of_phiLogConcave phi_logConcave n

/-- `disc(aX³+bX²+cX+d) ≥ 0` and `a ≠ 0` force every complex root to be real. -/
theorem cubic_root_real_of_disc_nonneg {a b c d : ℝ} (ha : a ≠ 0)
    (hdisc : 0 ≤ 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2)
    {z : ℂ} (hz : (a : ℂ) * z ^ 3 + b * z ^ 2 + c * z + d = 0) : z.im = 0 := by
  by_contra hv
  set u := z.re
  set v := z.im
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_im, Complex.add_im, Complex.zero_re, Complex.zero_im] at hre him
  -- the third root r, from Vieta: b = −a(r + 2u)
  set r := -b / a - 2 * u with hr
  have hb : b = -a * (r + 2 * u) := by rw [hr]; field_simp; ring
  -- the imaginary equation fixes c, the real one fixes d
  have hc : c = a * (u ^ 2 + v ^ 2 + 2 * u * r) := by
    have h1 : v * (a * (3 * u ^ 2 - v ^ 2) + 2 * b * u + c) = 0 := by nlinarith [him]
    have h2 : a * (3 * u ^ 2 - v ^ 2) + 2 * b * u + c = 0 := (mul_eq_zero.mp h1).resolve_left hv
    rw [hb] at h2; nlinarith [h2]
  have hd : d = -a * r * (u ^ 2 + v ^ 2) := by
    rw [hb, hc] at hre; nlinarith [hre]
  have key : 18 * a * b * c * d - 4 * b ^ 3 * d + b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 27 * a ^ 2 * d ^ 2
      = -4 * a ^ 4 * v ^ 2 * ((u - r) ^ 2 + v ^ 2) ^ 2 := by
    rw [hb, hc, hd]; ring
  rw [key] at hdisc
  have hv2 : 0 < v ^ 2 := by positivity
  have ha4 : 0 < a ^ 4 := by positivity
  have hq : 0 < ((u - r) ^ 2 + v ^ 2) ^ 2 := by positivity
  nlinarith [mul_pos (mul_pos ha4 hv2) hq]

theorem aeval_jensenPoly_three (n : ℕ) (z : ℂ) :
    Polynomial.aeval z (jensenPoly 3 n) =
      (γ n : ℂ) + 3 * (γ (n + 1) : ℝ) * z + 3 * (γ (n + 2) : ℝ) * z ^ 2 + (γ (n + 3) : ℝ) * z ^ 3 := by
  rw [aeval_jensenPoly]
  simp [Finset.sum_range_succ, Nat.choose]

/-- **The d = 3 rung reduces to the higher-order Turán inequality.** -/
theorem hyperbolic_three_of_HOT (n : ℕ)
    (h : (γ (n + 1) * γ (n + 2) - γ n * γ (n + 3)) ^ 2
      ≤ 4 * (γ (n + 1) ^ 2 - γ n * γ (n + 2)) * (γ (n + 2) ^ 2 - γ (n + 1) * γ (n + 3))) :
    Hyperbolic (jensenPoly 3 n) := by
  intro z hz
  rw [aeval_jensenPoly_three] at hz
  have ha : γ (n + 3) ≠ 0 := (γ_pos _).ne'
  refine cubic_root_real_of_disc_nonneg (a := γ (n + 3)) (b := 3 * γ (n + 2)) (c := 3 * γ (n + 1)) (d := γ n) ha
    ?_ ?_
  · nlinarith [h]
  · rw [← hz]; push_cast; ring

theorem γ_zero_eq : γ 0 = 4 * b 0 := by simp [γ]
theorem γ_one_eq : γ 1 = 2 * b 1 := by simp [γ, Nat.factorial]; ring
theorem γ_two_eq : γ 2 = b 2 / 3 := by simp [γ, Nat.factorial]; ring
theorem γ_three_eq : γ 3 = b 3 / 30 := by simp [γ, Nat.factorial]; ring

/-- **The d = 3 rung at shift 0, in the moments of Φ.** -/
theorem hyperbolic_three_zero_of_moments
    (h : (2 * b 1 * b 2 / 3 - 2 * b 0 * b 3 / 15) ^ 2
      ≤ 4 * (4 * b 1 ^ 2 - 4 * b 0 * b 2 / 3) * (b 2 ^ 2 / 9 - b 1 * b 3 / 15)) :
    Hyperbolic (jensenPoly 3 0) := by
  apply hyperbolic_three_of_HOT 0
  simp only [zero_add]
  rw [γ_zero_eq, γ_one_eq, γ_two_eq, γ_three_eq]
  convert h using 1 <;> ring

/-- **The d = 3 rung in moments relative to the Gaussian.** With `μ_m = b_m / (Γ(m+½)/2)`, the shift-0 cubic rung is the
classical higher-order Turán inequality for `μ`; the Gaussian is `μ ≡ const`, where it is an equality. -/
theorem hyperbolic_three_zero_of_mu (c : ℝ) (hc : 0 < c) (μ : ℕ → ℝ)
    (hb0 : b 0 = μ 0 * c) (hb1 : b 1 = μ 1 * (c / 2)) (hb2 : b 2 = μ 2 * (3 * c / 4))
    (hb3 : b 3 = μ 3 * (15 * c / 8))
    (h : (μ 1 * μ 2 - μ 0 * μ 3) ^ 2 ≤ 4 * (μ 1 ^ 2 - μ 0 * μ 2) * (μ 2 ^ 2 - μ 1 * μ 3)) :
    Hyperbolic (jensenPoly 3 0) := by
  apply hyperbolic_three_zero_of_moments
  rw [hb0, hb1, hb2, hb3]
  have hc4 : 0 < c ^ 4 := by positivity
  have e1 : (2 * (μ 1 * (c / 2)) * (μ 2 * (3 * c / 4)) / 3 - 2 * (μ 0 * c) * (μ 3 * (15 * c / 8)) / 15) ^ 2
      = c ^ 4 / 16 * (μ 1 * μ 2 - μ 0 * μ 3) ^ 2 := by ring
  have e2 : 4 * (4 * (μ 1 * (c / 2)) ^ 2 - 4 * (μ 0 * c) * (μ 2 * (3 * c / 4)) / 3)
      * ((μ 2 * (3 * c / 4)) ^ 2 / 9 - μ 1 * (c / 2) * (μ 3 * (15 * c / 8)) / 15)
      = c ^ 4 / 16 * (4 * (μ 1 ^ 2 - μ 0 * μ 2) * (μ 2 ^ 2 - μ 1 * μ 3)) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- **The prime packet over the free packet**: `R(s) = Φ(√s) e^{s}`. -/
noncomputable def Rpk (s : ℝ) : ℝ := Phi (s ^ (1 / 2 : ℝ)) * Real.exp s

/-- **Φ's moments as Gamma-weighted averages of `R`**: `b_m = ½ ∫_{s>0} s^{m−½} e^{−s} R(s) ds`, so
`b_m / (Γ(m+½)/2)` is the average of `R` against the Gamma(m+½) law: each rung is a positivity statement about `R`. -/
theorem b_eq_gamma_avg (m : ℕ) :
    b m = ∫ s in Set.Ioi (0 : ℝ), (1 / 2) * s ^ ((m : ℝ) - 1 / 2) * Real.exp (-s) * Rpk s := by
  unfold b
  rw [← integral_comp_rpow_Ioi (fun u => u ^ (2 * m) * Phi u) (p := (1 / 2 : ℝ)) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  have hpow : (s ^ (1 / 2 : ℝ)) ^ (2 * m) = s ^ (m : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0.le]; push_cast; ring_nf
  simp only [smul_eq_mul, Rpk]
  rw [hpow, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
  have e : s ^ ((m : ℝ) - 1 / 2) = s ^ (1 / 2 - 1 : ℝ) * s ^ (m : ℝ) := by
    rw [← Real.rpow_add hs0]; ring_nf
  rw [e]
  have hx : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  linear_combination (-(1 / 2 * (s ^ (1 / 2 - 1 : ℝ) * s ^ (m : ℝ)) * Phi (s ^ (1 / 2 : ℝ)))) * hx

/-! ## §8  Skeleton: the literature statements not proved here (each `sorry` is marked, exact, and named in NOTES.md) -/

/-- **SKELETON (Pólya 1926).**  `Φ'(u) < 0` on `0 < u < 1/100` (the range `u ≥ 1/100` is `deriv_Phi_neg_of_ge`, proved). -/
theorem deriv_Phi_neg_of_lt {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 100) : deriv Phi u < 0 := by
  have C := LC.chain_of LC.S6_nonpos LC.S4_u1_pos LC.S2_u1_neg
  have hb : (17 / 200 : ℝ) ∈ Set.Ioc 0 LC.u1 := ⟨by norm_num, by unfold LC.u1; norm_num⟩
  have ha : u ∈ Set.Ioc 0 LC.u1 := ⟨hu0, by unfold LC.u1; linarith⟩
  have hmono := LC.alpha_mono C ha hb (by linarith)
  have hS1b : LC.S 1 (17 / 200 : ℝ) < 0 := lt_of_le_of_lt LC.S1_a1 (by norm_num)
  have hq : LC.S 1 (17 / 200 : ℝ) / (17 / 200) < 0 := div_neg_of_neg_of_pos hS1b (by norm_num)
  have hu' : LC.S 1 u / u < 0 := lt_of_le_of_lt hmono hq
  rw [LC.deriv_Phi_eq_S1 (by linarith)]
  have := (div_neg_iff.mp hu')
  rcases this with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact absurd h2 (not_lt.mpr hu0.le)
  · exact h1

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

end RH.Plans.Hammer.JensenClosed

namespace RH.DimensionCollapse

open RH.DLadder

/-- `D = 8`: every zero of the `E₈` spectrum in the strip sits on `Re s = 1` or `Re s = 7`. -/
def E8Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 8 → s ≠ 2 →
  mellin (fun u => ((RH.E8Absorption.P8reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 7

/-- `D = 4`: every zero of the `ℤ⁴` spectrum off the family `4^{1−s/2} = 1` sits on `Re s = 1` or `Re s = 3`. -/
def D4Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 4 → s ≠ 2 → (4 : ℂ) ^ (1 - s / 2) ≠ 1 →
  mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) s = 0 → s.re = 1 ∨ s.re = 3

/-- `D = 2`: the two copies merged, every zero of the `ℤ²` spectrum on the centre line `Re s = 1`. -/
def D2Lines : Prop := ∀ s : ℂ, 0 < s.re → s.re < 2 →
  mellin (fun u => ((RH.DLadder.Low.P2reg u : ℝ) : ℂ)) s = 0 → s.re = 1

/-- From the strip statement to Mathlib's `RiemannHypothesis`. -/
theorem rh_of_strip (h : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.re = 1 / 2) :
    _root_.RiemannHypothesis := by
  refine RH.riemann_hypothesis_of_zeta_ne_zero fun s hs hζ => ?_
  have hs1 : s.re < 1 := by
    by_contra h'; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h') hζ
  have := h s hζ (by linarith) hs1
  linarith

/-- **D = 8**: RH ⟺ the `E₈` lines. -/
theorem rh_iff_e8Lines : _root_.RiemannHypothesis ↔ E8Lines :=
  ⟨fun hRH _ h0 h1 h2 hz => e8_lines_of_rh hRH h0 h1 h2 hz,
   fun h => rh_of_strip fun _ hρ h0 h1 => rh_strip_of_e8_lines h hρ h0 h1⟩

/-- **D = 4**: RH ⟺ the `ℤ⁴` lines. -/
theorem rh_iff_d4Lines : _root_.RiemannHypothesis ↔ D4Lines :=
  ⟨fun hRH _ h0 h1 h2 h3 hz => RH.DLadder.Four.d4_lines_of_rh hRH h0 h1 h2 h3 hz,
   fun h => rh_of_strip fun _ hρ h0 h1 => RH.DLadder.Four.rh_strip_of_d4_lines h hρ h0 h1⟩

/-- **The rungs D = 8 and D = 4 are the same statement.** -/
theorem e8Lines_iff_d4Lines : E8Lines ↔ D4Lines := rh_iff_e8Lines.symm.trans rh_iff_d4Lines

/-- GRH for `χ₋₄` in the strip. -/
def GRHchi4 : Prop := ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 →
  DirichletCharacter.LFunction RH.DLadder.Low.chiC ρ = 0 → ρ.re = 1 / 2

/-- **The collapse, D = 2**: the merged lines ⟺ RH ∧ GRH(χ₋₄). -/
theorem d2Lines_iff : D2Lines ↔ _root_.RiemannHypothesis ∧ GRHchi4 := by
  constructor
  · intro h
    obtain ⟨hZ, hL⟩ := RH.DLadder.Low.grh_strip_of_d2_lines h
    exact ⟨rh_of_strip fun ρ hρ h0 h1 => hZ ρ h0 h1 hρ, hL⟩
  · rintro ⟨hRH, hL⟩ _ h0 h1 hz
    exact RH.DLadder.Low.d2_lines_of_rh hRH hL h0 h1 hz

/-- **The collapse implies every rung above it**: the D = 2 merge gives the D = 4 and D = 8 lines. -/
theorem d2Lines_imp_higher (h : D2Lines) : D4Lines ∧ E8Lines :=
  ⟨rh_iff_d4Lines.mp (d2Lines_iff.mp h).1, rh_iff_e8Lines.mp (d2Lines_iff.mp h).1⟩


end RH.DimensionCollapse


/-! ## Jensen and Hardy wired into the dimension collapse -/

namespace RH.JHCollapse

open RH.Plans.Hammer.JensenClosed.RH.Jensen in
/-- **Jensen → the collapse**: hyperbolic Jensen polynomials at every degree (Pólya) give the E₈ lines. -/
theorem e8Lines_of_jensen (h : ∀ d, 1 ≤ d → Hyperbolic (jensenPoly d 0)) : RH.DimensionCollapse.E8Lines :=
  RH.DimensionCollapse.rh_iff_e8Lines.mp (rh_of_jensen_hyperbolic h)

open RH.Plans.Hammer.JensenClosed.RH.Jensen in
/-- **Jensen → the collapse**, the ℤ⁴ rung. -/
theorem d4Lines_of_jensen (h : ∀ d, 1 ≤ d → Hyperbolic (jensenPoly d 0)) : RH.DimensionCollapse.D4Lines :=
  RH.DimensionCollapse.rh_iff_d4Lines.mp (rh_of_jensen_hyperbolic h)

lemma hardy_pos (T : ℝ) : ∃ t : ℝ, T < t ∧ 0 < t ∧ riemannZeta (1 / 2 + t * Complex.I) = 0 := by
  obtain ⟨t, ht, h0⟩ := RH.Hardy.hardy_zeta (max T 0)
  exact ⟨t, lt_of_le_of_lt (le_max_left _ _) ht, lt_of_le_of_lt (le_max_right _ _) ht, h0⟩

lemma ne_two_of_im {s : ℂ} (h : s.im ≠ 0) : s ≠ 2 := fun hs => h (by rw [hs]; simp)

/-- **Hardy in dimension 8, unconditionally**: the E₈ spectrum has zeros on its line `Re s = 1` beyond every height,
and their mirror copies on `Re s = 7`. -/
theorem hardy_e8 (T : ℝ) : ∃ t : ℝ, T < t ∧
    mellin (fun u => ((RH.E8Absorption.P8reg u : ℝ) : ℂ)) (1 + 2 * t * Complex.I) = 0 ∧
    mellin (fun u => ((RH.E8Absorption.P8reg u : ℝ) : ℂ)) (7 + 2 * t * Complex.I) = 0 := by
  obtain ⟨t, ht, htp, hz⟩ := hardy_pos T
  refine ⟨t, ht, ?_, ?_⟩
  · refine (RH.DLadder.mellin_P8reg_eq_zero_iff_zeta (by simp) (by norm_num)
      (ne_two_of_im (by simp; exact htp.ne'))).mpr (Or.inl ?_)
    rw [show (1 + 2 * (t : ℂ) * Complex.I) / 2 = 1 / 2 + t * Complex.I by ring]; exact hz
  · refine (RH.DLadder.mellin_P8reg_eq_zero_iff_zeta (by norm_num) (by norm_num)
      (ne_two_of_im (by simp; exact htp.ne'))).mpr (Or.inr ?_)
    rw [show (7 + 2 * (t : ℂ) * Complex.I) / 2 - 3 = 1 / 2 + t * Complex.I by ring]; exact hz

/-- **Hardy in dimension 4**: zeros of the ℤ⁴ spectrum on `Re s = 1` and `Re s = 3` beyond every height. -/
theorem hardy_d4 (T : ℝ) : ∃ t : ℝ, T < t ∧
    mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) (1 + 2 * t * Complex.I) = 0 ∧
    mellin (fun u => ((RH.DLadder.Four.P4reg u : ℝ) : ℂ)) (3 + 2 * t * Complex.I) = 0 := by
  obtain ⟨t, ht, htp, hz⟩ := hardy_pos T
  refine ⟨t, ht, ?_, ?_⟩
  · refine (RH.DLadder.Four.mellin_P4reg_eq_zero_iff_zeta (by simp) (by norm_num)
      (ne_two_of_im (by simp; exact htp.ne'))).mpr (Or.inl ?_)
    rw [show (1 + 2 * (t : ℂ) * Complex.I) / 2 = 1 / 2 + t * Complex.I by ring]; exact hz
  · refine (RH.DLadder.Four.mellin_P4reg_eq_zero_iff_zeta (by norm_num) (by norm_num)
      (ne_two_of_im (by simp; exact htp.ne'))).mpr (Or.inr (Or.inl ?_))
    rw [show (3 + 2 * (t : ℂ) * Complex.I) / 2 - 1 = 1 / 2 + t * Complex.I by ring]; exact hz

/-- **Hardy at the collapse, D = 2**: the merged ℤ² spectrum has zeros on its centre line `Re s = 1` beyond every
height. -/
theorem hardy_d2 (T : ℝ) : ∃ t : ℝ, T < t ∧
    mellin (fun u => ((RH.DLadder.Low.P2reg u : ℝ) : ℂ)) (1 + 2 * t * Complex.I) = 0 := by
  obtain ⟨t, ht, htp, hz⟩ := hardy_pos T
  refine ⟨t, ht, (RH.DLadder.Low.mellin_P2reg_eq_zero_iff_zeta (by simp) (by norm_num)).mpr (Or.inl ?_)⟩
  rw [show (1 + 2 * (t : ℂ) * Complex.I) / 2 = 1 / 2 + t * Complex.I by ring]; exact hz

#print axioms e8Lines_of_jensen
#print axioms d4Lines_of_jensen
#print axioms hardy_e8
#print axioms hardy_d4
#print axioms hardy_d2

end RH.JHCollapse
