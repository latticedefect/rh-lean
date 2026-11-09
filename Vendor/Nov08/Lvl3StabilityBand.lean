-- VENDORED from intake/raw/plans_2026-11-08/level_three/band_port/RiemannHypothesis/StabilityBand.lean@6bca1bb1 (whole file; commit 6bca1bb1, the thesis band reduction (sliced port), module StabilityBand): the module laid out at Gate A as Plans.Nov08.Lvl3StabilityBand, minus the
-- declarations frozen in [], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit50. Do not edit; regenerate.
import Vendor.Nov08.Lvl3ArchIntegrability
import Vendor.Nov08.Lvl3ArchKernel
import Vendor.Nov08.Lvl3Collapse
import Vendor.Nov08.Lvl3TheSwing
import Vendor.Nov08.Lvl3TowerLimitClosed
import Vendor.Nov08.Lvl3WeilForm

-- PORT (2026-11-08): the declarations of RiemannHypothesis.StabilityBand that the band theorems use (closure/band_closure.txt),
-- sliced from intake/raw/thesis_rh/lean_rh_final/RiemannHypothesis/StabilityBand.lean by band_port/slice.py.
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace RiemannHypothesis.StabilityBand
open MeasureTheory
open scoped ArithmeticFunction
/-- `Σ_{2 ≤ n ≤ x} Λ(n) n^{−½}` — indexed exactly as `Collapse.dirichletKernel`. -/
noncomputable def combMass (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (⌊x⌋₊ + 1),
    (if 2 ≤ n then ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) else 0)
/-- `μ_T = k(T) − 2·combMass x`: a lower bound for the collapsed multiplier on `[T, ∞)`. -/
noncomputable def farFloor (x T : ℝ) : ℝ := archKernel T - 2 * combMass x
/-- **The head form** `R(g) = 2M₀² + μ‖g‖² + (1/π)∫₀^T ĝ²(m_x − μ)`. -/
noncomputable def headForm (x T : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2 + farFloor x T * (∫ w, g w ^ 2)
    + (1 / Real.pi) * (∫ τ in Set.Ioc (0 : ℝ) T,
        cosTransform g τ ^ 2 * (Collapse.collapsedMultiplier x τ - farFloor x T))
/-- **The certificate, as a named Prop**: the head form is nonnegative on every
window at level `x₁`. Discharged outside the kernel by `sage/258_ball_certificate.sage`
at `(x₁, T) ∈ {(2.4, 45), (2.9, 45), (2.99, 45)}`. -/
def HeadCertificate (x₁ T : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x₁ g → 0 ≤ headForm x₁ T g
theorem abs_dirichletKernel_le (x τ : ℝ) :
    |Collapse.dirichletKernel x τ| ≤ combMass x := by
  unfold Collapse.dirichletKernel combMass
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  by_cases h2 : 2 ≤ n
  · simp only [if_pos h2]
    have hc : 0 ≤ ArithmeticFunction.vonMangoldt n * (n : ℝ) ^ (-(1 : ℝ)/2) :=
      mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [abs_mul, abs_of_nonneg hc]
    exact mul_le_of_le_one_right hc (Real.abs_cos_le_one _)
  · simp [if_neg h2]
/-- On `[T, ∞)` the collapsed multiplier sits above the far floor. -/
theorem collapsedMultiplier_ge_farFloor {x T τ : ℝ} (hT : 0 ≤ T) (hτ : T ≤ τ) :
    farFloor x T ≤ Collapse.collapsedMultiplier x τ := by
  unfold farFloor Collapse.collapsedMultiplier
  have hk : archKernel T ≤ archKernel τ :=
    ArchKernel.archKernel_strictMonoOn.monotoneOn (Set.mem_Ici.mpr hT)
      (Set.mem_Ici.mpr (le_trans hT hτ)) hτ
  have hD := (abs_le.mp (abs_dirichletKernel_le x τ)).2
  linarith
/-- `ĝ²·m_x` is integrable on the half-line (the two standing integrabilities). -/
theorem integrableOn_sq_mul_collapsed {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) :
    IntegrableOn (fun τ => cosTransform g τ ^ 2 * Collapse.collapsedMultiplier x τ)
      (Set.Ioi 0) := by
  have hk := TheProof.arch_integrable x hx g hg
  have hg2 := TheSwing.cosTransform_sq_integrableOn x hx g hg
  have hD : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Collapse.dirichletKernel x τ)
      (Set.Ioi 0) := by
    have hmul : IntegrableOn
        (fun τ => Collapse.dirichletKernel x τ * cosTransform g τ ^ 2) (Set.Ioi 0) := by
      refine Integrable.bdd_mul (c := combMass x) hg2 ?_ ?_
      · refine (Continuous.aestronglyMeasurable ?_).restrict
        unfold Collapse.dirichletKernel
        refine continuous_finset_sum _ fun n _ => ?_
        split_ifs
        · exact continuous_const.mul (Real.continuous_cos.comp
            (continuous_id.mul continuous_const))
        · exact continuous_const
      · filter_upwards with τ
        rw [Real.norm_eq_abs]
        exact abs_dirichletKernel_le x τ
    exact hmul.congr (Filter.Eventually.of_forall fun τ => mul_comm _ _)
  refine (hk.sub (hD.const_mul 2)).congr (Filter.Eventually.of_forall fun τ => ?_)
  simp only [Pi.sub_apply, Collapse.collapsedMultiplier]
  ring
/-- **`W_x(g) ≥ R(g)`**: the far band `[T, ∞)` pays at least `μ` per unit of its
spectral mass, and that mass is `‖g‖²` minus the head mass (Plancherel). -/
theorem weilForm_ge_headForm {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g)
    {T : ℝ} (hT : 0 < T) : headForm x T g ≤ weilForm x g := by
  rw [Collapse.weilForm_eq_diagonal_plus_pole hx hg]
  unfold headForm
  set μ : ℝ := farFloor x T with hμ
  set m : ℝ → ℝ := Collapse.collapsedMultiplier x with hm
  have hInt : IntegrableOn (fun τ => cosTransform g τ ^ 2 * m τ) (Set.Ioi 0) :=
    integrableOn_sq_mul_collapsed hx hg
  have hg2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioi 0) :=
    TheSwing.cosTransform_sq_integrableOn x hx g hg
  have hpl : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2) = Real.pi * ∫ w, g w ^ 2 :=
    TheSwing.window_plancherel x hx g hg
  -- the two splits at `T`
  have hsplit : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * m τ)
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * m τ)
        + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * m τ := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hInt.mono_set Set.Ioc_subset_Ioi_self)
        (hInt.mono_set (Set.Ioi_subset_Ioi hT.le)),
      Set.Ioc_union_Ioi_eq_Ioi hT.le]
  have hsplit_g : (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2)
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2)
        + ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hg2.mono_set Set.Ioc_subset_Ioi_self)
        (hg2.mono_set (Set.Ioi_subset_Ioi hT.le)),
      Set.Ioc_union_Ioi_eq_Ioi hT.le]
  -- far band: `m ≥ μ`
  have hfar : μ * (∫ τ in Set.Ioi T, cosTransform g τ ^ 2)
      ≤ ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * m τ := by
    have hmono := setIntegral_mono_on
      ((hg2.mono_set (Set.Ioi_subset_Ioi hT.le)).const_mul μ)
      (hInt.mono_set (Set.Ioi_subset_Ioi hT.le)) measurableSet_Ioi
      (fun τ hτ => by
        have h1 : μ ≤ m τ := by
          rw [hμ, hm]
          exact collapsedMultiplier_ge_farFloor hT.le (le_of_lt hτ)
        have h2 : 0 ≤ cosTransform g τ ^ 2 := sq_nonneg _
        show μ * cosTransform g τ ^ 2 ≤ cosTransform g τ ^ 2 * m τ
        nlinarith)
    rwa [integral_const_mul] at hmono
  -- head: `∫ ĝ²(m − μ) = ∫ ĝ² m − μ ∫ ĝ²`
  have hhead : (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * (m τ - μ))
      = (∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * m τ)
        - μ * ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 := by
    have h1 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * m τ) (Set.Ioc 0 T) :=
      hInt.mono_set Set.Ioc_subset_Ioi_self
    have h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Set.Ioc 0 T) :=
      hg2.mono_set Set.Ioc_subset_Ioi_self
    have := integral_sub h1 (h2.const_mul μ)
    rw [integral_const_mul] at this
    rw [← this]
    exact setIntegral_congr_fun measurableSet_Ioc (fun τ _ => by ring)
  -- assemble
  set X : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 * m τ with hX
  set Y : ℝ := ∫ τ in Set.Ioi T, cosTransform g τ ^ 2 * m τ with hY
  set Z : ℝ := ∫ τ in Set.Ioc (0 : ℝ) T, cosTransform g τ ^ 2 with hZ
  set N : ℝ := ∫ w, g w ^ 2 with hN
  have hfar2 : μ * (Real.pi * N - Z) ≤ Y := by
    have hIoi : (∫ τ in Set.Ioi T, cosTransform g τ ^ 2) = Real.pi * N - Z := by
      linarith [hsplit_g, hpl]
    rw [← hIoi]
    exact hfar
  have hπ : (0 : ℝ) < 1 / Real.pi := by positivity
  have hπne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hmul := mul_le_mul_of_nonneg_left hfar2 hπ.le
  have hid : (1 / Real.pi) * (μ * (Real.pi * N - Z)) = μ * N - (1 / Real.pi) * (μ * Z) := by
    have hp : (1 / Real.pi) * Real.pi = 1 := by field_simp
    linear_combination (μ * N) * hp
  rw [hhead, hsplit]
  have e1 : (1 / Real.pi) * (X - μ * Z) = (1 / Real.pi) * X - (1 / Real.pi) * (μ * Z) := by ring
  have e2 : (1 / Real.pi) * (X + Y) = (1 / Real.pi) * X + (1 / Real.pi) * Y := by ring
  rw [e1, e2]
  linarith [hmul, hid]
theorem isWindow_mono' {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {g : ℝ → ℝ}
    (hg : IsWindow x g) : IsWindow y g := by
  refine ⟨hg.smooth, hg.even, fun w hw => hg.support w ?_⟩
  have := Real.log_le_log hx hxy
  linarith
/-- **Stability on `(1, x₁]` from one certified level, for ANY `x₁ > 1`.** A level-`x`
window's comb is the same at every level `y ≥ x` (`TowerLimitClosed.weilForm_eq_of_le`:
the extra teeth `log n > log x` kill its autocorrelation), so the certificate at `x₁`
covers every level below it — teeth `n = 2, 3, 4, …` included. -/
theorem stability_band_of_certificate' {x₁ T : ℝ} (hx₁ : 1 < x₁) (hT : 0 < T)
    (hcert : HeadCertificate x₁ T) :
    ∀ x : ℝ, 1 < x → x ≤ x₁ → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g := by
  intro x hx hxx₁ g hg
  rw [← TowerLimitClosed.weilForm_eq_of_le hx hxx₁ hg]
  have hg₁ : IsWindow x₁ g := isWindow_mono' (by linarith) hxx₁ hg
  exact le_trans (hcert g hg₁) (weilForm_ge_headForm hx₁ hg₁ hT)
end RiemannHypothesis.StabilityBand
