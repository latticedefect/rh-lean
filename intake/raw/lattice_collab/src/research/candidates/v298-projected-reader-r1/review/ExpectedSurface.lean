import ProjectedCombined
import ProjectedRH

/-! V298 independent expected-surface module (fresh nonauthor reviewer).

No new mathematics. Every statement below is the reviewer's own literal
restatement of an intended object or endpoint. Each proof is either `rfl`
(the candidate definition unfolds to the stated term) or the candidate
constant itself (its type must elaborate against the reviewer's type).
The `run_cmd` blocks additionally check the main theorem syntactically:
exactly one explicit hypothesis, `ProjectedTwoWidthBound`, and the
conclusion Mathlib's root `RiemannHypothesis`. This module must compile with
an empty log; it emits no messages unless a check fails. -/

run_cmd do
  let main ← Lean.getConstInfo
    ``DesertTargetAudit.V298.riemannHypothesis_of_projectedTwoWidthBound
  unless main.levelParams.isEmpty do
    Lean.throwError m!"V298_SURFACE_FAIL main theorem has universe parameters"
  match main with
  | .thmInfo info =>
    match info.type with
    | .forallE _ (.const hyp []) (.const concl []) _ =>
      unless hyp == ``DesertTargetAudit.V298.ProjectedTwoWidthBound do
        Lean.throwError m!"V298_SURFACE_FAIL main theorem hypothesis is {hyp}"
      unless concl == ``RiemannHypothesis do
        Lean.throwError m!"V298_SURFACE_FAIL main theorem conclusion is {concl}"
    | _ =>
      Lean.throwError m!"V298_SURFACE_FAIL main theorem type is not H → RiemannHypothesis"
  | _ => Lean.throwError m!"V298_SURFACE_FAIL main constant is not a theorem"

run_cmd do
  let hdef ← Lean.getConstInfo ``DesertTargetAudit.V298.ProjectedTwoWidthBound
  match hdef with
  | .defnInfo info =>
    unless info.levelParams.isEmpty && info.type.isProp do
      Lean.throwError m!"V298_SURFACE_FAIL ProjectedTwoWidthBound is not a closed Prop"
  | _ => Lean.throwError m!"V298_SURFACE_FAIL ProjectedTwoWidthBound is not a definition"

open DesertTargetAudit

namespace V298Review

/-! ### Mathlib endpoint and the literal V282/V295 objects -/

theorem rh_is_mathlib :
    _root_.RiemannHypothesis =
      (∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1),
        s.re = 1 / 2) := rfl

theorem blk_literal (x w : ℝ) : V282.blk x w = Finset.Ico ⌈x⌉₊ ⌈w * x⌉₊ := rfl

theorem kW_literal (x w : ℝ) (a : ℕ) :
    V282.kW x w a = ((∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))) -
      Real.sqrt a * (∑ n ∈ V282.blk x w, (1 : ℝ) / n)) / a := rfl

theorem f_literal (n : ℕ) : V282.f n = (ArithmeticFunction.vonMangoldt n : ℝ) - 1 := rfl

theorem E_literal (x : ℝ) : V295.E x = ⌊Real.sqrt x⌋₊ := rfl

theorem Q_literal (x w : ℝ) : V295.Q x w = ⌈w * x / ((V295.E x : ℝ) + 1)⌉₊ - 1 := rfl

/-! ### The ordinary-log projected reader -/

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

theorem H_literal :
    V298.ProjectedTwoWidthBound =
      (∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
        |V298.Dtilde x 2 V282.f| + |V298.Dtilde x 4 V282.f| ≤ C * x ^ ε) := rfl

theorem B0_literal : V298.B0 = 8192 * Real.log 4 / (Real.log (7 / 5 : ℝ)) ^ 2 := rfl
theorem M0_literal : V298.M0 = 8 + V298.B0 * Real.log 4 := rfl
theorem J0_literal : V298.J0 = 6 + V298.B0 := rfl
theorem C0_literal : V298.C0 = 2 * V298.M0 + 3 * V298.J0 := rfl

theorem h_E_literal (E n : ℕ) : V298.h_E E n = if n ≤ E then V295.h n else 0 := rfl
theorem P_E_literal (E : ℕ) : V298.P_E E = V298.h_E E * V295.P := rfl

theorem lowerColumn_literal (x w : ℝ) (q : ℕ) :
    V298.lowerColumn x w q =
      ∑ m ∈ Finset.Ico (V295.E x + 1) ⌈w * x⌉₊ with q * m ∈ V282.blk x w,
        V298.ktilde x w (q * m) * V298.P_E (V295.E x) m := rfl

theorem fullWeighted_literal (x w : ℝ) :
    V298.fullWeighted x w =
      V298.Dtilde x w (fun n => (ArithmeticFunction.vonMangoldt * V298.P_E (V295.E x)) n) := rfl

/-! ### The continuum kernel and the literal multiplier -/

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

theorem D_literal (z : ℂ) : V298.Continuum.D z = z * (z + 1 / 2) * (z + 1) ^ 2 := rfl

theorem integralMultiplier_is_M (w : ℝ) (z : ℂ) :
    V298.Mellin.integralMultiplier w z = V298.Continuum.M w z := rfl

/-! ### Mellin objects and Mathlib's von Mangoldt series -/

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

/-! ### Endpoints, typed by the reviewer -/

theorem main_rh : V298.ProjectedTwoWidthBound → _root_.RiemannHypothesis :=
  V298.riemannHypothesis_of_projectedTwoWidthBound

theorem main_rh_unfolded :
    (∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      |V298.Dtilde x 2 V282.f| + |V298.Dtilde x 4 V282.f| ≤ C * x ^ ε) →
      _root_.RiemannHypothesis :=
  V298.riemannHypothesis_of_projectedTwoWidthBound

theorem combined_endpoint {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V298.Dtilde x w V282.f +
      ∑ q ∈ Finset.Icc 2 (V295.Q x w),
        ArithmeticFunction.vonMangoldt q * V298.lowerColumn x w q| ≤
      13 * V298.C0 * (1 + Real.log (4 * x)) :=
  V298.combined_abs_le hx hw

theorem fullWeighted_endpoint {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V298.fullWeighted x w| ≤ 13 * V298.C0 * (1 + Real.log (4 * x)) :=
  V298.fullWeighted_abs_le hx hw

theorem descent_endpoint {x : ℝ} (w : ℝ) (hx : 256 ≤ x) :
    V298.Dtilde x w V282.f +
      ∑ q ∈ Finset.Icc 2 (V295.Q x w),
        ArithmeticFunction.vonMangoldt q * V298.lowerColumn x w q =
      V298.fullWeighted x w :=
  V298.exact_descent_centered w hx

theorem variance_pos_endpoint {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    0 < V298.variance x w :=
  V298.variance_pos hx hw

theorem pointwise_endpoint {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4)
    {n : ℕ} (hn : n ∈ V282.blk x w) :
    |V298.ktilde x w n - (1 / Real.sqrt x) * V298.Continuum.kappa w ((n : ℝ) / x)| ≤
      V298.Continuum.Ckappa w / (x * Real.sqrt x) :=
  V298.Continuum.pointwise_error hx hw hn

theorem reader_error_endpoint {x w : ℝ} (hx : 256 ≤ x) (hw : w = 2 ∨ w = 4) :
    |V298.Dtilde x w V282.f - V298.Continuum.Y x w| ≤
      4 * V298.Continuum.Ckappa w * (1 + Real.log (4 * x)) / Real.sqrt x :=
  V298.Continuum.actual_reader_error hx hw

theorem D_mul_M_endpoint {w : ℝ} (hw : w = 2 ∨ w = 4) (z : ℂ) :
    V298.Continuum.D z * V298.Continuum.M w z =
      V298.Continuum.Apoly w z * (w : ℂ) ^ z + V298.Continuum.Bpoly w z :=
  V298.Continuum.D_mul_M hw z

theorem common_zero_endpoint {z : ℂ} (hRe : -1 / 2 < z.re)
    (h2 : V298.Continuum.M 2 z = 0) (h4 : V298.Continuum.M 4 z = 0) : z = 0 :=
  V298.Continuum.common_zero hRe h2 h4

theorem entire_M_endpoint {w : ℝ} (hw : w = 2 ∨ w = 4) :
    Differentiable ℂ (V298.Continuum.M w) :=
  V298.Continuum.differentiable_M hw

theorem product_series_endpoint (h : V298.ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) {s : ℂ} (hs : 1 < s.re) :
    V298.Mellin.productContinuation w s =
      V298.Mellin.integralMultiplier w (s - 1) *
        (LSeries Generations.vonM s - LSeries 1 s) :=
  V298.Mellin.productContinuation_eq_LSeries h hw hs

theorem product_holomorphic_endpoint (h : V298.ProjectedTwoWidthBound) {w : ℝ}
    (hw : w = 2 ∨ w = 4) :
    DifferentiableOn ℂ (V298.Mellin.productContinuation w) {s : ℂ | 1 / 2 < s.re} :=
  V298.Mellin.differentiableOn_productContinuation h hw

theorem multiplier_endpoint {ι : Type} (M G : ι → ℂ → ℂ)
    (hM : ∀ i, DifferentiableOn ℂ (M i) {s : ℂ | 1 / 2 < s.re})
    (hG : ∀ i, DifferentiableOn ℂ (G i) {s : ℂ | 1 / 2 < s.re})
    (hseries : ∀ i (s : ℂ), 1 < s.re →
      G i s = M i s * (LSeries Generations.vonM s - LSeries 1 s))
    (hcover : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → ∃ i, M i s ≠ 0) :
    _root_.RiemannHypothesis :=
  V298.riemannHypothesis_of_multiplier_continuations M G hM hG hseries hcover

end V298Review
