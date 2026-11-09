import OneSidedProjectedRH

/-! Independent exact-surface checks. The reviewer types every intended object,
supplier and endpoint below. Definition checks use rfl; supplier checks use
only their named candidate constants. No new mathematical argument or estimate.
The source must compile with an empty log at the default limits. -/

run_cmd do
  let main ← Lean.getConstInfo
    ``DesertTargetAudit.V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound
  unless main.levelParams.isEmpty do
    Lean.throwError m!"V305_SURFACE_FAIL main has universe parameters"
  match main with
  | .thmInfo info =>
    match info.type with
    | .forallE _ (.const real [])
        (.forallE _ _ (.forallE _ (.app (.const hyp []) (.bvar 1)) (.const concl []) _) _) bi =>
      unless real == ``Real && bi == Lean.BinderInfo.default &&
          hyp == ``DesertTargetAudit.V305.OneSidedProjectedTwoWidthBound &&
          concl == ``RiemannHypothesis do
        Lean.throwError m!"V305_SURFACE_FAIL main binder/domain/endpoint"
    | _ => Lean.throwError m!"V305_SURFACE_FAIL main must have exactly three binders"
  | _ => Lean.throwError m!"V305_SURFACE_FAIL main constant is not a theorem"

open DesertTargetAudit MeasureTheory Set
namespace V305Review

theorem rh_is_mathlib :
    _root_.RiemannHypothesis =
      (∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1),
        s.re = 1 / 2) := rfl

theorem blk_literal (x w : ℝ) : V282.blk x w = Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊ := rfl

theorem kW_literal (x w : ℝ) (a : ℕ) :
    V282.kW x w a = ((∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) -
      Real.sqrt a * (∑ n ∈ V282.blk x w, (1 : ℝ) / n)) / a := rfl

theorem f_literal (n : ℕ) : V282.f n = (ArithmeticFunction.vonMangoldt n : ℝ) - 1 := rfl

theorem logMean_literal (x w : ℝ) :
    V298.logMean x w = (∑ n ∈ V282.blk x w, Real.log n) / ((V282.blk x w).card : ℝ) := rfl

theorem ell_literal (x w : ℝ) (n : ℕ) : V298.ell x w n = Real.log n - V298.logMean x w := rfl

theorem variance_literal (x w : ℝ) :
    V298.variance x w = ∑ n ∈ V282.blk x w, (V298.ell x w n) ^ 2 := rfl

theorem b_literal (x w : ℝ) :
    V298.b x w = (∑ n ∈ V282.blk x w, V282.kW x w n * Real.log n) / V298.variance x w := rfl

theorem ktilde_literal (x w : ℝ) (n : ℕ) :
    V298.ktilde x w n = V282.kW x w n - V298.b x w * V298.ell x w n := rfl

theorem Dtilde_literal (x w : ℝ) (g : ℕ → ℝ) :
    V298.Dtilde x w g = ∑ n ∈ V282.blk x w, V298.ktilde x w n * g n := rfl

theorem L_literal (w : ℝ) : V298.Continuum.L w = Real.log w := rfl

theorem A_literal (w : ℝ) : V298.Continuum.A w = 2 * (Real.sqrt w - 1) := rfl

theorem mean_literal (w : ℝ) :
    V298.Continuum.mean w = w * V298.Continuum.L w / (w - 1) - 1 := rfl

theorem V_literal (w : ℝ) :
    V298.Continuum.V w = ((w - 1) ^ 2 - w * (V298.Continuum.L w) ^ 2) / (w - 1) := rfl

theorem B_literal (w : ℝ) :
    V298.Continuum.B w = 4 * V298.Continuum.L w * (Real.sqrt w - 1) -
      (Real.sqrt w + 1) * (V298.Continuum.L w) ^ 2 := rfl

theorem beta_literal (w : ℝ) : V298.Continuum.beta w = V298.Continuum.B w / V298.Continuum.V w := rfl

theorem kappa_literal (w u : ℝ) :
    V298.Continuum.kappa w u = V298.Continuum.A w / u - V298.Continuum.L w / Real.sqrt u -
      V298.Continuum.beta w * (Real.log u - V298.Continuum.mean w) := rfl

theorem Y_literal (x w : ℝ) :
    V298.Continuum.Y x w =
      (1 / Real.sqrt x) * ∑ n ∈ V282.blk x w, V282.f n * V298.Continuum.kappa w ((n : ℝ) / x) := rfl

theorem M_literal (w : ℝ) (z : ℂ) :
    V298.Continuum.M w z = ∫ u in (1 : ℝ)..w, (V298.Continuum.kappa w u : ℂ) * (u : ℂ) ^ z := rfl

theorem integralMultiplier_is_M (w : ℝ) (z : ℂ) :
    V298.Mellin.integralMultiplier w z = V298.Continuum.M w z := rfl

theorem vonM_literal :
    Generations.vonM = fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) := rfl

theorem cutY_literal (w x : ℝ) :
    V298.Mellin.cutY w x = if 1 < x then (V298.Continuum.Y x w : ℂ) else 0 := rfl

theorem mellinReader_literal (w : ℝ) (s : ℂ) :
    V298.Mellin.mellinReader w s = mellin (V298.Mellin.cutY w) ((1 / 2 : ℂ) - s) := rfl

theorem correction_literal (w : ℝ) (s : ℂ) :
    V298.Mellin.correction w s =
      ∑ n ∈ Finset.Ico 1 ⌈w⌉₊, (V282.f n : ℂ) * (n : ℂ) ^ (-s) *
        ∫ u in (n : ℝ)..w, (V298.Continuum.kappa w u : ℂ) * (u : ℂ) ^ (s - 1) := rfl

theorem productContinuation_literal (w : ℝ) (s : ℂ) :
    V298.Mellin.productContinuation w s =
      V298.Mellin.mellinReader w s + V298.Mellin.correction w s := rfl

theorem common_zero_endpoint {z : ℂ} (hRe : -1 / 2 < z.re)
    (h2 : V298.Continuum.M 2 z = 0) (h4 : V298.Continuum.M 4 z = 0) : z = 0 :=
  V298.Continuum.common_zero hRe h2 h4

theorem entire_M_endpoint {w : ℝ} (hw : w = 2 ∨ w = 4) :
    Differentiable ℂ (V298.Continuum.M w) :=
  V298.Continuum.differentiable_M hw

theorem multiplier_endpoint {ι : Type} (M G : ι → ℂ → ℂ)
    (hM : ∀ i, DifferentiableOn ℂ (M i) {s : ℂ | 1 / 2 < s.re})
    (hG : ∀ i, DifferentiableOn ℂ (G i) {s : ℂ | 1 / 2 < s.re})
    (hseries : ∀ i (s : ℂ), 1 < s.re →
      G i s = M i s * (LSeries Generations.vonM s - LSeries 1 s))
    (hcover : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → ∃ i, M i s ≠ 0) :
    _root_.RiemannHypothesis :=
  V298.riemannHypothesis_of_multiplier_continuations M G hM hG hseries hcover

theorem oneSided_literal (sigma : ℝ) :
    V305.OneSidedProjectedTwoWidthBound sigma =
      (∀ epsilon : ℝ, 0 < epsilon → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
        ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
          sigma * V298.Dtilde x w V282.f ≤ C * x ^ epsilon) := rfl

theorem main_rh : ∀ sigma : ℝ, (sigma = 1 ∨ sigma = -1) →
    V305.OneSidedProjectedTwoWidthBound sigma → _root_.RiemannHypothesis :=
  V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound

theorem main_rh_unfolded : ∀ sigma : ℝ, (sigma = 1 ∨ sigma = -1) →
    (∀ epsilon : ℝ, 0 < epsilon → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
      ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
        sigma * V298.Dtilde x w V282.f ≤ C * x ^ epsilon) → _root_.RiemannHypothesis :=
  V305.riemannHypothesis_of_oneSidedProjectedTwoWidthBound

theorem zetaReg_literal (s : ℂ) :
    Generations.zetaReg s = Function.update (fun z : ℂ => (z - 1) * riemannZeta z) 1 1 s := rfl

theorem zetaSing_literal : Generations.zetaSing = dslope Generations.zetaReg 1 := rfl

theorem tailMellin_literal (h : ℝ → ℝ) (s : ℂ) :
    V305.tailMellin h s = ∫ x : ℝ in Ioi 1, (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ) := rfl

theorem compactCutY_literal (w A : ℝ) :
    V305.compactCutY w A = (Iio A).indicator (V298.Mellin.cutY w) := rfl

theorem compact_split (w A x : ℝ) :
    V305.compactCutY w A x + (Ici A).indicator (V298.Mellin.cutY w) x = V298.Mellin.cutY w x :=
  V305.compactCutY_add_tail w A x

theorem tail_literal (sigma C epsilon A w x : ℝ) :
    V305.oneSidedTail sigma C epsilon A w x =
      if A ≤ x then C * x ^ epsilon - sigma * V298.Continuum.Y x w else 0 := rfl

theorem P_literal (b : ℝ) (s : ℂ) :
    V305.oneSidedP b s = (s - (b : ℂ)) * Generations.zetaReg s := rfl

theorem Q_literal (sigma C A b w : ℝ) (s : ℂ) :
    V305.oneSidedQ sigma C A b w s =
      (C : ℂ) * (A : ℂ) ^ ((b : ℂ) - s) * Generations.zetaReg s +
        (sigma : ℂ) * (s - (b : ℂ)) *
          (V298.Mellin.integralMultiplier w (s - 1) * deriv Generations.zetaReg s +
            Generations.zetaReg s *
              (V298.Mellin.integralMultiplier w (s - 1) * Generations.zetaSing s +
                V298.Mellin.correction w s +
                mellin (V305.compactCutY w A) ((1 / 2 : ℂ) - s))) := rfl

theorem positive_real_nonvanishing {r : ℝ} (hr : 0 < r) :
    Generations.zetaReg (r : ℂ) ≠ 0 := V305.zetaReg_ne_zero_of_pos_real hr

theorem signed_holomorphy (h : ℝ → ℝ) (b : ℝ)
    (hloc : LocallyIntegrableOn h (Ioi 1))
    (hconv : ∀ s : ℂ, b < s.re → IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ)) (Ioi 1)) :
    DifferentiableOn ℂ (V305.tailMellin h) {s : ℂ | b < s.re} :=
  V305.differentiableOn_tailMellin_of_integrable h b hloc hconv

theorem nonnegative_boundary (h : ℝ → ℝ) (P Q : ℂ → ℂ) (b r0 : ℝ)
    (hloc : LocallyIntegrableOn h (Ioi 1)) (hpos : ∀ x : ℝ, 1 < x → 0 ≤ h x)
    (hP : Differentiable ℂ P) (hQ : Differentiable ℂ Q)
    (hnz : ∀ r : ℝ, b < r → P (r : ℂ) ≠ 0)
    (hinit : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-(r0 : ℂ) - (1 / 2 : ℂ)) * (h x : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, max b r0 < s.re → P s * V305.tailMellin h s = Q s) :
    ∀ s : ℂ, b < s.re → IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s - (1 / 2 : ℂ)) * (h x : ℂ)) (Ioi 1) :=
  V305.nonnegative_mellin_integrable_of_entire_relation h P Q b r0 hloc hpos hP hQ hnz hinit hrel

theorem initial_convergence {w : ℝ} {s : ℂ} (hw : w = 2 ∨ w = 4) (hs : 3 / 2 < s.re) :
    MellinConvergent (V298.Mellin.cutY w) ((1 / 2 : ℂ) - s) :=
  V305.mellinConvergent_cutY_initial hw hs

theorem coarse_growth {w : ℝ} (hw : w = 2 ∨ w = 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 256 ≤ x → |V298.Continuum.Y x w| ≤ C * x :=
  V305.Y_coarse_bound hw

theorem product_series_without_H {w : ℝ} {s : ℂ} (hw : w = 2 ∨ w = 4) (hs : 1 < s.re)
    (hc : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ ((1 / 2 : ℂ) - s - 1) * V298.Mellin.cutY w x) (Ioi 0)) :
    V298.Mellin.productContinuation w s = V298.Mellin.integralMultiplier w (s - 1) *
      (LSeries Generations.vonM s - LSeries 1 s) :=
  V305.productContinuation_eq_LSeries_of_integrable hw hs hc

theorem compactJ_entire {w : ℝ} (hw : 1 ≤ w) (A : ℝ) :
    Differentiable ℂ (fun s : ℂ => mellin (V305.compactCutY w A) ((1 / 2 : ℂ) - s)) :=
  V305.differentiable_compactJ hw A

theorem P_entire (b : ℝ) : Differentiable ℂ (V305.oneSidedP b) :=
  V305.differentiable_oneSidedP b

theorem Q_entire {sigma C A b w : ℝ} (hw : 1 ≤ w) (hA : 0 < A) :
    Differentiable ℂ (V305.oneSidedQ sigma C A b w) := V305.differentiable_oneSidedQ hw hA

theorem entire_relation {sigma C epsilon A b w : ℝ} (hw : w = 2 ∨ w = 4)
    (hA : 1 < A) (hb : b = 1 / 2 + epsilon) {s : ℂ} (hs : 2 < s.re) (hbs : b < s.re) :
    V305.oneSidedP b s * V305.tailMellin (V305.oneSidedTail sigma C epsilon A w) s =
      V305.oneSidedQ sigma C A b w s := V305.oneSided_entire_relation hw hA hb hs hbs

theorem oneSided_convergence (sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
    (h : V305.OneSidedProjectedTwoWidthBound sigma) {w : ℝ} (hw : w = 2 ∨ w = 4)
    {s : ℂ} (hs : 1 / 2 < s.re) : MellinConvergent (V298.Mellin.cutY w) ((1 / 2 : ℂ) - s) :=
  V305.mellinConvergent_cutY_of_oneSided sigma hsigma h hw hs

theorem oneSided_product_holomorphy (sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
    (h : V305.OneSidedProjectedTwoWidthBound sigma) {w : ℝ} (hw : w = 2 ∨ w = 4) :
    DifferentiableOn ℂ (V298.Mellin.productContinuation w) {s : ℂ | 1 / 2 < s.re} :=
  V305.differentiableOn_productContinuation_of_oneSided sigma hsigma h hw

end V305Review
