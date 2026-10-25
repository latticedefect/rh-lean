import RHClose.DeBruijnNewman
import RHClose.PhiPositivity
import RiemannHypothesis.HurwitzZeros
import RiemannHypothesis.PolyaTransform
import RiemannHypothesis.PolyaKernelSchwartz

/-!
# `RealRootedClosed` — the de Bruijn–Newman door with its non-classical hypotheses retired (skeleton, 2026-09-05)

`RHClose/DeBruijnNewman.lean` proves `rh_of_lambda_nonpos : PolyaTransform → NewmanMonotone → DeBruijnLargeTime →
IsClosed RealRootedTimes → Λ ≤ 0 → RH` and records that `IsClosed RealRootedTimes` was added as a hypothesis,
"true classically, honest to carry." Two of its five hypotheses are not classical citations:

* `PolyaTransform` — **already proved in the tree**: `RiemannHypothesis.PolyaKernel.polyaTransform_holds`.
* `IsClosed RealRootedTimes` — proved here. The set `{t : every zero of H_t is real}` is closed because
  `t ↦ H_t` is continuous into the locally-uniform topology (dominated convergence with the file's own majorant
  `e^{tu²}|Φ(u)|·cosh(R·u)` on `|z| ≤ R`) and real-rootedness passes to locally uniform limits of nonzero entire
  functions — Hurwitz, already in the kernel as `HurwitzZeros.im_eq_zero_of_limit` (the lemma
  `rh_of_leeYangRepresentation` stands on). `H_t ≠ 0` because `H_t(0) = ∫_{u>0} e^{tu²}Φ(u) du > 0`
  (`PhiPositivity.phi_nonneg_of_nonneg`, and `Φ > 0` on `u ≥ 0` termwise: `2π²n⁴e^{9u/2} > 3πn²e^{5u/2}` since
  `2π > 3`).

With both discharged, the door reads **`rh_of_lambda_nonpos' : NewmanMonotone → DeBruijnLargeTime → Λ ≤ 0 → RH`** —
de Bruijn 1950, Newman 1976, and the constant. Nothing else. Neither classical theorem is attempted here; both are
named in `DeBruijnNewman.lean` and absent from every corpus (Laguerre–Pólya / Hermite–Poulain / Pólya–Schur: zero
hits in Mathlib v4.28, SpherePacking, and our trees — searched 2026-09-05 under those names, `multiplier sequence`,
`realRooted`, `hyperbolic polynomial`; Mathlib has only Rolle-type root counting for polynomials,
`Polynomial.card_roots_le_derivative`).

Rebuild rule: stands on `RHClose/DeBruijnNewman.lean` (`H`, `integrable_majorant`, `integrable_majorant_shift`,
`integrable_integrand`, `H_differentiable`, `RealRootedTimes`, `Lambda`, `rh_of_lambda_nonpos`),
`RiemannHypothesis/HurwitzZeros.lean` (`im_eq_zero_of_limit`), `RiemannHypothesis/PolyaTransform.lean`
(`polyaTransform_holds`), `RHClose/PhiPositivity.lean` (`term_nonneg`, `phi_nonneg_of_nonneg`),
`RiemannHypothesis/PolyaKernelSchwartz.lean` (decay, continuity, summability of `Phi`), Mathlib
`MeasureTheory/Integral/DominatedConvergence.lean` (`tendsto_integral_of_dominated_convergence`),
`Topology/UniformSpace/UniformConvergence.lean` (`TendstoLocallyUniformly`, `tendstoLocallyUniformly_iff_forall_isCompact`),
`Topology/Sequences.lean` (`isClosed_of_closure_subset`, `IsSeqClosed.isClosed`, `isSeqClosed_iff_isClosed`).
-/

namespace RHClose.RealRootedClosed

open RHClose.DeBruijnNewman RiemannHypothesis.PolyaKernel Filter Topology

noncomputable section

/-! ## §1 `H_t` is never the zero function -/

/-- **Φ's defining series is summable at every `u ≥ 0`.** Each term is bounded by
`(2π²e^{9u/2})·n⁴·e^{-πn}`: `n² ≤ n⁴` (`pow_le_pow_right₀`, `n ≥ 1`), `e^{5u/2} ≤ e^{9u/2}`
(`u ≥ 0`), and `n²e^{2u} ≥ n` (`e^{2u} ≥ 1`), so `e^{-πn²e^{2u}} ≤ e^{-πn}`; the majorant is
summable by `Real.summable_pow_mul_exp_neg_nat_mul`. `PolyaKernelSchwartz.lean`'s own
`summable_phi_term` is `private` (file-scoped), so this is re-derived here rather than reused. -/
private theorem phi_term_summable {u : ℝ} (hu : 0 ≤ u) :
    Summable (fun n : ℕ => (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))
      * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))) := by
  have hmaj : Summable (fun n : ℕ =>
      (2 * Real.pi ^ 2 * Real.exp (9 * u / 2)) * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * n))) :=
    (Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos).mul_left _
  apply Summable.of_nonneg_of_le (fun n => RHClose.PhiPositivity.term_nonneg hu n) (fun n => ?_) hmaj
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0; simp
  have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have he2u : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
  have hn24 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 4 := pow_le_pow_right₀ hn1' (by norm_num)
  have he59 : Real.exp (5 * u / 2) ≤ Real.exp (9 * u / 2) := Real.exp_le_exp.mpr (by linarith)
  have hexp_le : Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u))) ≤ Real.exp (-Real.pi * n) := by
    apply Real.exp_le_exp.mpr
    have hstep : (n : ℝ) ≤ (n : ℝ) ^ 2 * Real.exp (2 * u) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hstep Real.pi_pos.le]
  have hterm_le : 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2)
      ≤ 2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2) := by
    have : (0:ℝ) ≤ 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2) := by positivity
    linarith
  calc (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)
        - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u / 2))
        * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * u)))
      ≤ (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u / 2)) * Real.exp (-Real.pi * n) :=
        mul_le_mul hterm_le hexp_le (Real.exp_pos _).le (by positivity)
    _ = (2 * Real.pi ^ 2 * Real.exp (9 * u / 2)) * ((n : ℝ) ^ 4 * Real.exp (-Real.pi * n)) := by
        ring

/-- `Φ > 0` on `u ≥ 0`: each term `(2π²n⁴e^{9u/2} − 3πn²e^{5u/2})e^{−πn²e^{2u}}` is positive there (`2πn²e^{2u} > 3`),
so the sum is positive. -/
theorem phi_pos_of_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 < Phi u := by
  have hsummable := phi_term_summable hu
  have hnn := fun n : ℕ => RHClose.PhiPositivity.term_nonneg hu n
  have hpos1 : 0 < (2 * Real.pi ^ 2 * ((1:ℕ) : ℝ) ^ 4 * Real.exp (9 * u / 2)
      - 3 * Real.pi * ((1:ℕ) : ℝ) ^ 2 * Real.exp (5 * u / 2))
    * Real.exp (-(Real.pi * ((1:ℕ) : ℝ) ^ 2 * Real.exp (2 * u))) := by
    have he2u : (1 : ℝ) ≤ Real.exp (2 * u) := Real.one_le_exp (by linarith)
    have hpi : (3 : ℝ) < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hsplit : Real.exp (9 * u / 2) = Real.exp (5 * u / 2) * Real.exp (2 * u) := by
      rw [← Real.exp_add]; ring_nf
    push_cast
    apply mul_pos _ (Real.exp_pos _)
    rw [hsplit]
    have h1 : (3 : ℝ) * Real.exp (5 * u / 2) < 2 * Real.pi * Real.exp (5 * u / 2) := by
      nlinarith [Real.exp_pos (5 * u / 2)]
    have h2 : 2 * Real.pi * Real.exp (5 * u / 2) ≤ 2 * Real.pi * Real.exp (5 * u / 2) * Real.exp (2 * u) := by
      nlinarith [Real.pi_pos, Real.exp_pos (5 * u / 2)]
    nlinarith
  unfold Phi
  exact hsummable.tsum_pos hnn 1 hpos1

/-- `H_t(0) = ∫_{u>0} e^{tu²}Φ(u) du > 0` — a positive continuous integrand on a set of positive measure. -/
theorem H_apply_zero_pos (t : ℝ) : 0 < (H t 0).re := by
  have hpos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Real.exp (t * u ^ 2) * Phi u :=
    fun u hu => mul_pos (Real.exp_pos _) (phi_pos_of_nonneg (le_of_lt hu))
  have heq : Set.EqOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u|)
      (fun u : ℝ => Real.exp (t * u ^ 2) * Phi u) (Set.Ioi (0 : ℝ)) := by
    intro u hu
    dsimp only
    rw [abs_of_pos (phi_pos_of_nonneg (le_of_lt hu))]
  have hint : MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * Phi u) (Set.Ioi (0 : ℝ)) :=
    (integrable_majorant t).congr_fun heq measurableSet_Ioi
  have hHeq : H t (0 : ℂ) = ((∫ u in Set.Ioi (0 : ℝ), Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) := by
    unfold H
    have hstep : (fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) * Complex.cos ((0 : ℂ) * u))
        = fun u : ℝ => ((Real.exp (t * u ^ 2) * Phi u : ℝ) : ℂ) := by
      funext u; rw [zero_mul, Complex.cos_zero, mul_one]
    rw [hstep]; exact integral_ofReal
  rw [hHeq, Complex.ofReal_re]
  have hnn : 0 ≤ᵐ[MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))]
      (fun u : ℝ => Real.exp (t * u ^ 2) * Phi u) := by
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
    exact (hpos u hu).le
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
  have hsupp : Function.support (fun u : ℝ => Real.exp (t * u ^ 2) * Phi u) ∩ Set.Ioi (0 : ℝ)
      = Set.Ioi (0 : ℝ) :=
    Set.inter_eq_right.mpr (fun u hu => ne_of_gt (hpos u hu))
  rw [hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem H_ne_zero (t : ℝ) : H t ≠ 0 := by
  intro h
  have := H_apply_zero_pos t
  rw [h] at this
  simp at this

/-! ## §2 Continuity of `t ↦ H_t` in the locally uniform topology -/

/-- **`cos` is at most exponential in the imaginary part.** Re-derived from `Complex.cosh_mul_I`,
`Complex.two_cosh`, `Complex.mul_I_re` — the same route as `DeBruijnNewman.lean`'s `norm_cos_le`,
which is `private` (file-scoped) and so cannot be reused directly. -/
private theorem norm_cos_le' (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  have h1 : Complex.cos w = Complex.cosh (w * Complex.I) := (Complex.cosh_mul_I w).symm
  have h2 := Complex.two_cosh (w * Complex.I)
  have heq : Complex.cosh (w * Complex.I)
      = (Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2 := by
    rw [eq_div_iff (two_ne_zero)]
    linear_combination h2
  rw [h1, heq]
  have htri : ‖(Complex.exp (w * Complex.I) + Complex.exp (-(w * Complex.I))) / 2‖
      ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-(w * Complex.I))‖) / 2 := by
    rw [norm_div, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
    apply div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)
  refine htri.trans ?_
  rw [Complex.norm_exp, Complex.norm_exp]
  have hre1 : (w * Complex.I).re = -w.im := Complex.mul_I_re w
  have hre2 : (-(w * Complex.I)).re = w.im := by
    rw [Complex.neg_re, hre1]; ring
  rw [hre1, hre2]
  have hb1 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (neg_le_abs w.im)
  have hb2 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.mpr (le_abs_self w.im)
  linarith

/-- **The shifted majorant, re-derived.** `e^{t u²}|Φ(u)|e^{a u}` is integrable on `Ioi 0` for
every `t, a`: `a u ≤ u² + a²/4` (AM-GM) absorbs the linear term into one extra unit of the
Gaussian, reducing to `integrable_majorant (t+1)` (public), scaled by `e^{a²/4}`.
`DeBruijnNewman.lean`'s own `integrable_majorant_shift` is `private`, so this stands on the public
`integrable_majorant` instead of reusing it. -/
private theorem integrable_shift_majorant (t a : ℝ) :
    MeasureTheory.IntegrableOn (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
      (Set.Ioi (0 : ℝ)) := by
  have hg : MeasureTheory.IntegrableOn
      (fun u : ℝ => Real.exp (a ^ 2 / 4) * (Real.exp ((t + 1) * u ^ 2) * |Phi u|))
      (Set.Ioi (0 : ℝ)) := (integrable_majorant (t + 1)).const_mul (Real.exp (a ^ 2 / 4))
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := polya_smooth.continuous
    fun_prop
  apply hg.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  have hkey : a * u ≤ u ^ 2 + a ^ 2 / 4 := by nlinarith [sq_nonneg (u - a / 2)]
  have hstep : Real.exp (a * u) ≤ Real.exp (a ^ 2 / 4) * Real.exp (u ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hexp_comb : Real.exp (t * u ^ 2) * Real.exp (u ^ 2) = Real.exp ((t + 1) * u ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hnn : (0:ℝ) ≤ Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc Real.exp (t * u ^ 2) * |Phi u| * Real.exp (a * u)
      ≤ Real.exp (t * u ^ 2) * |Phi u| * (Real.exp (a ^ 2 / 4) * Real.exp (u ^ 2)) :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = Real.exp (a ^ 2 / 4) * (Real.exp (t * u ^ 2) * Real.exp (u ^ 2) * |Phi u|) := by ring
    _ = Real.exp (a ^ 2 / 4) * (Real.exp ((t + 1) * u ^ 2) * |Phi u|) := by rw [hexp_comb]

/-- **The difference-of-flows majorant.** `|e^{t₁u²}-e^{t₂u²}|·|Φ(u)|·e^{au}` is integrable on
`Ioi 0`: bound the difference by `2·e^{Mu²}` with `M := max t₁ t₂`, reducing to
`integrable_shift_majorant M a`. -/
private theorem integrable_exp_diff_shift (t₁ t₂ a : ℝ) :
    MeasureTheory.IntegrableOn
      (fun u : ℝ => |Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)| * |Phi u| * Real.exp (a * u))
      (Set.Ioi (0 : ℝ)) := by
  set M : ℝ := max t₁ t₂ with hMdef
  have hg : MeasureTheory.IntegrableOn
      (fun u : ℝ => 2 * (Real.exp (M * u ^ 2) * |Phi u| * Real.exp (a * u)))
      (Set.Ioi (0 : ℝ)) := (integrable_shift_majorant M a).const_mul 2
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => |Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)| * |Phi u| * Real.exp (a * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    have := polya_smooth.continuous
    fun_prop
  apply hg.mono' hmeas
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have h1 : Real.exp (t₁ * u ^ 2) ≤ Real.exp (M * u ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left t₁ t₂) (sq_nonneg u))
  have h2 : Real.exp (t₂ * u ^ 2) ≤ Real.exp (M * u ^ 2) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right t₁ t₂) (sq_nonneg u))
  have habs : |Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)| ≤ 2 * Real.exp (M * u ^ 2) := by
    rw [abs_le]
    constructor <;> nlinarith [Real.exp_pos (t₁ * u ^ 2), Real.exp_pos (t₂ * u ^ 2)]
  have hnn : (0:ℝ) ≤ |Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)| * |Phi u| * Real.exp (a * u) := by
    positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  calc |Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)| * |Phi u| * Real.exp (a * u)
      ≤ (2 * Real.exp (M * u ^ 2)) * |Phi u| * Real.exp (a * u) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (abs_nonneg _)) (Real.exp_pos _).le
    _ = 2 * (Real.exp (M * u ^ 2) * |Phi u| * Real.exp (a * u)) := by ring

/-- **`H t₁ - H t₂` as a single integral**, factoring the exponential difference out of the
common `cos(zu)` and `Φ(u)` factors. -/
private theorem H_sub_integral (t₁ t₂ : ℝ) (z : ℂ) :
    H t₁ z - H t₂ z = ∫ u in Set.Ioi (0 : ℝ),
      (((Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)) * Phi u : ℝ) : ℂ) * Complex.cos (z * u) := by
  unfold H
  rw [← MeasureTheory.integral_sub (integrable_integrand t₁ z) (integrable_integrand t₂ z)]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u _
  push_cast
  ring

/-- **The uniform distance bound.** For `‖z‖ ≤ R`, `‖H t₁ z - H t₂ z‖` is bounded by an integral
that does not depend on `z`. -/
private theorem H_dist_le {t₁ t₂ : ℝ} {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖H t₁ z - H t₂ z‖ ≤ ∫ u in Set.Ioi (0 : ℝ),
      |Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)| * |Phi u| * Real.exp (R * u) := by
  rw [H_sub_integral]
  apply MeasureTheory.norm_integral_le_of_norm_le (integrable_exp_diff_shift t₁ t₂ R)
  filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
  have hu0 : 0 < u := hu
  rw [norm_mul]
  have h1 : ‖(((Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)) * Phi u : ℝ) : ℂ)‖
      = |Real.exp (t₁ * u ^ 2) - Real.exp (t₂ * u ^ 2)| * |Phi u| := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have h2 : ‖Complex.cos (z * (u : ℂ))‖ ≤ Real.exp (R * u) := by
    have hb := norm_cos_le' (z * (u : ℂ))
    have him : (z * (u : ℂ)).im = z.im * u := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hu0] at hb
    refine hb.trans (Real.exp_le_exp.mpr ?_)
    have hzim : |z.im| ≤ R := (Complex.abs_im_le_norm z).trans hz
    exact mul_le_mul_of_nonneg_right hzim hu0.le
  rw [h1]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **The difference integral tends to `0`.** Dominated convergence: pointwise the integrand
`→ 0` (continuity of `exp`), dominated eventually (once `tₙ ≤ t₀+1`) by
`2·e^{(t₀+1)u²}|Φ(u)|e^{Ru}`, integrable via `integrable_shift_majorant`. -/
private theorem tendsto_exp_diff_integral_zero {t₀ : ℝ} {tn : ℕ → ℝ}
    (h : Tendsto tn atTop (𝓝 t₀)) (R : ℝ) :
    Tendsto (fun n => ∫ u in Set.Ioi (0 : ℝ),
      |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| * |Phi u| * Real.exp (R * u)) atTop (𝓝 0) := by
  have hbound_int : MeasureTheory.IntegrableOn
      (fun u : ℝ => 2 * (Real.exp ((t₀ + 1) * u ^ 2) * |Phi u| * Real.exp (R * u)))
      (Set.Ioi (0 : ℝ)) := (integrable_shift_majorant (t₀ + 1) R).const_mul 2
  have hmeas : ∀ᶠ n in atTop, MeasureTheory.AEStronglyMeasurable
      (fun u : ℝ => |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| * |Phi u| * Real.exp (R * u))
      (MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards with n
    have := polya_smooth.continuous
    fun_prop
  have hle : ∀ᶠ n in atTop, ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      ‖|Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| * |Phi u| * Real.exp (R * u)‖
        ≤ 2 * (Real.exp ((t₀ + 1) * u ^ 2) * |Phi u| * Real.exp (R * u)) := by
    have hev : ∀ᶠ n in atTop, tn n < t₀ + 1 :=
      h.eventually (isOpen_Iio.mem_nhds (Set.mem_Iio.mpr (by linarith)))
    filter_upwards [hev] with n hn
    filter_upwards [MeasureTheory.self_mem_ae_restrict measurableSet_Ioi] with u hu
    have h1 : Real.exp (tn n * u ^ 2) ≤ Real.exp ((t₀ + 1) * u ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hn.le (sq_nonneg u))
    have h2 : Real.exp (t₀ * u ^ 2) ≤ Real.exp ((t₀ + 1) * u ^ 2) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u))
    have habs : |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| ≤ 2 * Real.exp ((t₀ + 1) * u ^ 2) := by
      rw [abs_le]
      constructor <;> nlinarith [Real.exp_pos (t₀ * u ^ 2), Real.exp_pos (tn n * u ^ 2)]
    have hnn : (0:ℝ) ≤ |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| * |Phi u| * Real.exp (R * u) := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| * |Phi u| * Real.exp (R * u)
        ≤ (2 * Real.exp ((t₀ + 1) * u ^ 2)) * |Phi u| * Real.exp (R * u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right habs (abs_nonneg _)) (Real.exp_pos _).le
      _ = 2 * (Real.exp ((t₀ + 1) * u ^ 2) * |Phi u| * Real.exp (R * u)) := by ring
  have hlim : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Set.Ioi (0 : ℝ))),
      Tendsto (fun n => |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| * |Phi u| * Real.exp (R * u))
        atTop (𝓝 0) := by
    filter_upwards with u
    have hc : Tendsto (fun n => Real.exp (tn n * u ^ 2)) atTop (𝓝 (Real.exp (t₀ * u ^ 2))) :=
      (Real.continuous_exp.tendsto (t₀ * u ^ 2)).comp (h.mul_const (u ^ 2))
    have hc2 : Tendsto (fun n => Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := Real.exp (t₀ * u ^ 2)) (f := atTop)).sub hc
      simpa using this
    have hc3 : Tendsto (fun n => |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)|) atTop (𝓝 0) := by
      have := hc2.abs
      simpa using this
    have := hc3.mul_const (|Phi u| * Real.exp (R * u))
    simpa [mul_assoc] using this
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u : ℝ => 2 * (Real.exp ((t₀ + 1) * u ^ 2) * |Phi u| * Real.exp (R * u))) hmeas hle hbound_int hlim
  rwa [MeasureTheory.integral_zero] at hDCT

/-- **Uniform convergence on a closed ball.** `H (tₙ n) → H t₀` uniformly on `closedBall 0 R`,
via `Metric.tendstoUniformlyOn_iff`: the distance is bounded by the `z`-independent
`tendsto_exp_diff_integral_zero` integral, which is eventually `< ε`. -/
private theorem tendsto_H_uniformlyOn_closedBall {t₀ : ℝ} {tn : ℕ → ℝ}
    (h : Tendsto tn atTop (𝓝 t₀)) (R : ℝ) :
    TendstoUniformlyOn (fun n z => H (tn n) z) (H t₀) atTop (Metric.closedBall (0 : ℂ) R) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hD := tendsto_exp_diff_integral_zero h R
  have hev : ∀ᶠ n in atTop, (∫ u in Set.Ioi (0 : ℝ),
      |Real.exp (t₀ * u ^ 2) - Real.exp (tn n * u ^ 2)| * |Phi u| * Real.exp (R * u)) < ε :=
    hD.eventually (isOpen_Iio.mem_nhds hε)
  filter_upwards [hev] with n hn z hz
  have hzR : ‖z‖ ≤ R := by
    have hmem := Metric.mem_closedBall.mp hz
    rwa [dist_eq_norm, sub_zero] at hmem
  rw [dist_eq_norm]
  exact lt_of_le_of_lt (H_dist_le (t₁ := t₀) (t₂ := tn n) hzR) hn

/-- On `|z| ≤ R` and `t` in a bounded set the integrand is dominated by `e^{Tu²}|Φ(u)|·cosh(Ru)`, integrable
(`integrable_majorant_shift`); dominated convergence gives pointwise convergence of `H_{t_n}(z)`, and the same
majorant makes it uniform on the ball. -/
theorem tendsto_H_locallyUniformly {t₀ : ℝ} {tn : ℕ → ℝ} (h : Tendsto tn atTop (𝓝 t₀)) :
    TendstoLocallyUniformly (fun n z => H (tn n) z) (H t₀) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  exact (tendsto_H_uniformlyOn_closedBall h (max r 0)).mono
    (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))

/-! ## §3 The set of real-rooted times is closed -/

/-- **`RealRootedTimes` is closed.** If `t_n → t₀` with every `H_{t_n}` real-rooted, then `H_{t_n} → H_{t₀}`
locally uniformly, each `H_{t_n}` is entire, `H_{t₀}` is entire and nonzero, so by Hurwitz every zero of `H_{t₀}`
is real. -/
theorem realRootedTimes_isClosed : IsClosed RealRootedTimes := by
  apply isSeqClosed_iff_isClosed.mp
  intro tn t₀ hmem hlim z hz
  exact RiemannHypothesis.HurwitzZeros.im_eq_zero_of_limit
    (fun n => H_differentiable (tn n)) (H_differentiable t₀)
    (Filter.Eventually.of_forall hmem) (tendsto_H_locallyUniformly hlim) (H_ne_zero t₀) hz

/-! ## §4 The door, sharpened -/

/-- **`Λ ≤ 0 ⇒ RH`, on the two classical theorems alone.** `PolyaTransform` is `polyaTransform_holds`;
closedness is `realRootedTimes_isClosed`. -/
theorem rh_of_lambda_nonpos' (hN : NewmanMonotone) (hD : DeBruijnLargeTime) (h : Lambda ≤ 0) :
    RiemannHypothesis.RiemannHypothesis :=
  rh_of_lambda_nonpos RiemannHypothesis.PolyaKernel.polyaTransform_holds hN hD realRootedTimes_isClosed h

/-- The door at time `0` directly, with `PolyaTransform` discharged: `0 ∈ RealRootedTimes → RH`. -/
theorem rh_of_zero_mem (h0 : (0 : ℝ) ∈ RealRootedTimes) : RiemannHypothesis.RiemannHypothesis :=
  rh_of_H_zero_real_rooted RiemannHypothesis.PolyaKernel.polyaTransform_holds h0

end

end RHClose.RealRootedClosed
