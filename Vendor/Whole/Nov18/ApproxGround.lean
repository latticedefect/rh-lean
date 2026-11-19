-- VENDORED from intake/raw/plans_2026-11-18/overlap_gap/ApproxGround.lean@8e09fae48 (whole file, sealed as it is; source sha256 04038751bb1734a45e766bcc67f88fa39d808d58d50222fdf8be3df76e20e3c3): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The ground-state overlap doors with the eigen-equation holding up to a width.

An approximate ground state at level `x` with bottom `m` and width `η` (`IsApproxGround`) is an even unit `L²`
function in the window whose eigen-equation holds up to `η`: `|B_x(ψ, h) − m ∫ ψ h| ≤ η (∫ h²)^{1/2}` for every
window `h`. A ground state is one of width 0 (`isApproxGround_of_isGroundState`). The cut-overlap doors use the
eigen-equation once, as `m ∫ θ h = B_∞(h, θ)`; for an approximate ground state this holds up to `η (∫ h²)^{1/2}`
(`approxGround_pairing`), and the mollified cuts of the kernel are bounded in `L²` uniformly in the cut
(`integral_sq_mol_xiCut_le`), so the doors go through when the widths tend to 0.
-/
import Vendor.Whole.Nov18.GroundStateExists
import Vendor.Whole.Nov17.KernelCut

open MeasureTheory Set Filter Topology RH.Thesis RH.Connections.NullWindow

namespace RH.OverlapGap

/-- An approximate ground state at level `x` with bottom `m` and width `η`: `m` is a lower bound of the form at level
`x` (`LowerAt x m`), and `ψ` is an even `L²` function vanishing outside `[−(log x)/2, (log x)/2]`, with `∫ ψ² = 1`,
such that `|B_x(ψ, h) − m ∫ ψ h| ≤ η (∫ h²)^{1/2}` for every window `h` of level `x`, where `B_x` is the polarised
Weil form at level `x` (`weilB x`). On the ground-state overlap route (the approximate ground-state door
`riemannHypothesis_of_approx_ground_overlap`). The overlap with the cut kernel may be asked of such a vector instead
of an exact ground state. -/
def IsApproxGround (x m η : ℝ) (ψ : ℝ → ℝ) : Prop :=
  LowerAt x m ∧ MemLp ψ 2 volume ∧ (∀ w, ψ (-w) = ψ w) ∧ (∀ w, Real.log x / 2 < |w| → ψ w = 0) ∧
    ∫ w, ψ w ^ 2 = 1 ∧
    ∀ h : ℝ → ℝ, IsWindow x h → |weilB x ψ h - m * ∫ w, ψ w * h w| ≤ η * Real.sqrt (∫ w, h w ^ 2)

/-- A ground state at level `x` with bottom `m` is an approximate ground state of width 0. On the ground-state overlap
route: the approximate doors contain the exact ground-state doors. -/
theorem isApproxGround_of_isGroundState {x m : ℝ} {θ : ℝ → ℝ} (hgs : IsGroundState x m θ) :
    IsApproxGround x m 0 θ := by
  obtain ⟨hlow, hL, hev, hsupp, hunit, heq⟩ := hgs
  refine ⟨hlow, hL, hev, hsupp, hunit, fun h hh => ?_⟩
  rw [(heq h hh).2, sub_self, abs_zero, zero_mul]

/-- For an approximate ground state `ψ` at level `x` with bottom `m` and width `η`, and a window `h` of a level `y`
with `1 < y ≤ x`, `|m ∫ ψ h − B_∞(h, ψ)| ≤ η (∫ h²)^{1/2}`, where `B_∞` is the whole-line polarised Weil form
(`weilBInf`): the bottom times the overlap with `h` is the form's pairing of `h` with `ψ`, up to the width. On the
ground-state overlap route (the approximate ground-state doors). -/
theorem approxGround_pairing {x m η : ℝ} {ψ : ℝ → ℝ} (hag : IsApproxGround x m η ψ) {y : ℝ} {h : ℝ → ℝ}
    (hy : 1 < y) (hyx : y ≤ x) (hh : IsWindow y h) :
    |m * (∫ w, ψ w * h w) - weilBInf h ψ| ≤ η * Real.sqrt (∫ w, h w ^ 2) := by
  obtain ⟨_, _, _, hsupp, _, heq⟩ := hag
  have hhx : IsWindow x h := ⟨hh.smooth, hh.even, fun w hw => hh.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [weilBInf_comm, weilBInf_eq_weilB hy hyx hsupp hh.support, abs_sub_comm]
  exact heq h hhx

/-- Approximate ground states `ψ k` at levels `x k` tending to infinity, with bottoms `m k` and widths `η k` tending
to 0, together with windows `h k` of levels `y k`, `1 < y k ≤ x k`, with `∫ h_k² ≤ B`, `B_∞(h_k, ψ_k)` tending to 0
and `|∫ ψ_k h_k| ≥ δ > 0`, give Mathlib's `RiemannHypothesis`: the bottoms tend to 0, and
`riemannHypothesis_of_lowerAt_tendsto` applies. On the ground-state overlap route: `riemannHypothesis_of_overlap` with
the eigen-equation holding up to the widths. -/
theorem riemannHypothesis_of_approx_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (ψ : ℕ → ℝ → ℝ) (hag : ∀ k, IsApproxGround (x k) (m k) (η k) (ψ k))
    (y : ℕ → ℝ) (hy : ∀ k, 1 < y k) (hyx : ∀ k, y k ≤ x k) (h : ℕ → ℝ → ℝ) (hh : ∀ k, IsWindow (y k) (h k))
    (B : ℝ) (hB : ∀ k, ∫ w, h k w ^ 2 ≤ B) (δ : ℝ) (hδ : 0 < δ) (hov : ∀ k, δ ≤ |∫ w, ψ k w * h k w|)
    (hnull : Tendsto (fun k => weilBInf (h k) (ψ k)) atTop (𝓝 0)) : _root_.RiemannHypothesis := by
  have hlim : Tendsto (fun k => (|weilBInf (h k) (ψ k)| + |η k| * Real.sqrt B) / δ) atTop (𝓝 0) := by
    have h1 := (hnull.abs.add (hη.abs.mul_const (Real.sqrt B))).div_const δ
    simpa using h1
  have hm : Tendsto m atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hlim
    have e := approxGround_pairing (hag k) (hy k) (hyx k) (hh k)
    have hs : Real.sqrt (∫ w, h k w ^ 2) ≤ Real.sqrt B := Real.sqrt_le_sqrt (hB k)
    have hηs : η k * Real.sqrt (∫ w, h k w ^ 2) ≤ |η k| * Real.sqrt B :=
      (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    have h1 : |m k| * δ ≤ |m k * ∫ w, ψ k w * h k w| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hov k) (abs_nonneg _)
    have h2 : |m k * ∫ w, ψ k w * h k w| ≤ |weilBInf (h k) (ψ k)| + |η k| * Real.sqrt B := by
      have t := abs_sub_abs_le_abs_sub (m k * ∫ w, ψ k w * h k w) (weilBInf (h k) (ψ k))
      linarith
    simp only [Real.norm_eq_abs]
    rw [le_div_iff₀ hδ]
    linarith
  exact riemannHypothesis_of_lowerAt_tendsto x hx m hm fun k => (hag k).1

/-- Approximate ground states `ψ k` at levels `x k` tending to infinity, with bottoms `m k` and widths `η k` tending
to 0, together with windows `h k` of levels `y k`, `1 < y k ≤ x k`, with `∫ h_k² ≤ B` that are null up to `ε k`
against every even unit `L²` function in the window of level `x k` (`NearNull`), with `ε k` tending to 0, and
`|∫ ψ_k h_k| ≥ δ > 0`, give Mathlib's `RiemannHypothesis`. On the ground-state overlap route:
`riemannHypothesis_of_nearNull_overlap` with the eigen-equation holding up to the widths. -/
theorem riemannHypothesis_of_approx_nearNull_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (ψ : ℕ → ℝ → ℝ) (hag : ∀ k, IsApproxGround (x k) (m k) (η k) (ψ k))
    (y : ℕ → ℝ) (hy : ∀ k, 1 < y k) (hyx : ∀ k, y k ≤ x k) (h : ℕ → ℝ → ℝ) (hh : ∀ k, IsWindow (y k) (h k))
    (B : ℝ) (hB : ∀ k, ∫ w, h k w ^ 2 ≤ B) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (hnn : ∀ k, NearNull (x k) (ε k) (h k)) (δ : ℝ) (hδ : 0 < δ) (hov : ∀ k, δ ≤ |∫ w, ψ k w * h k w|) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_approx_overlap x hx m η hη ψ hag y hy hyx h hh B hB δ hδ hov ?_
  refine squeeze_zero_norm (fun k => ?_) hε
  obtain ⟨_, hL, hev, hsupp, hunit, _⟩ := hag k
  rw [Real.norm_eq_abs]
  exact hnn k (ψ k) hL hev hsupp hunit

/-! ### The mollified cuts are bounded in `L²` -/

/-- Let `ρ` be a normalised smooth bump centred at 0 (`φ.normed volume`) of outer radius at most 1, and let `C₀ ≥ 0`
bound the kernel of `ξ` as `|Φ(u)| ≤ C₀ e^{−3|u|}`. Then at every cut `X` and every point `w`,
`|(ρ ⋆ Φ_X)(w)| ≤ C₀ e³ e^{−3|w|}`: the mollified cut decays like the kernel. On the ground-state overlap route: the
pointwise step of the uniform `L²` bound `integral_sq_mol_xiCut_le`. -/
theorem abs_mol_normed_xiCut_le (φ : ContDiffBump (0 : ℝ)) (hφ1 : φ.rOut ≤ 1) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (hC : ∀ u, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|))) (X w : ℝ) :
    |mol (φ.normed volume) (xiCut X) w| ≤ C₀ * Real.exp 3 * Real.exp (-(3 * |w|)) := by
  rw [mol_apply]
  set K : ℝ := C₀ * Real.exp 3 * Real.exp (-(3 * |w|)) with hK
  have hpt : ∀ v, ‖φ.normed volume v * xiCut X (w - v)‖ ≤ φ.normed volume v * K := by
    intro v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (φ.nonneg_normed v)]
    by_cases hv : φ.normed volume v = 0
    · rw [hv, zero_mul, zero_mul]
    · have hmem : v ∈ Function.support (φ.normed volume) := hv
      rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hmem
      have h1 : |w| - 1 ≤ |w - v| := by
        have := abs_sub_abs_le_abs_sub w v
        linarith
      refine mul_le_mul_of_nonneg_left ?_ (φ.nonneg_normed v)
      calc |xiCut X (w - v)| ≤ |xiKernel (w - v)| := abs_xiCut_le X _
        _ ≤ C₀ * Real.exp (-(3 * |w - v|)) := hC _
        _ ≤ C₀ * (Real.exp 3 * Real.exp (-(3 * |w|))) := by
            refine mul_le_mul_of_nonneg_left ?_ hC0
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by linarith)
        _ = K := by rw [hK]; ring
  have key := norm_integral_le_of_norm_le (f := fun v => φ.normed volume v * xiCut X (w - v))
    (φ.integrable_normed.mul_const K) (Eventually.of_forall hpt)
  rw [integral_mul_const, φ.integral_normed, one_mul] at key
  exact key

/-- Under the assumptions of `abs_mol_normed_xiCut_le`, at every cut `X`, `∫ (ρ ⋆ Φ_X)² ≤ ∫ (C₀ e³)² e^{−6|w|} dw`:
the mollified cuts of the kernel are bounded in `L²` by one constant. On the ground-state overlap route: with widths
tending to 0, the error in the eigen-equation against these windows tends to 0
(`riemannHypothesis_of_approx_kernel_overlap`). -/
theorem integral_sq_mol_xiCut_le (φ : ContDiffBump (0 : ℝ)) (hφ1 : φ.rOut ≤ 1) {C₀ : ℝ} (hC0 : 0 ≤ C₀)
    (hC : ∀ u, |xiKernel u| ≤ C₀ * Real.exp (-(3 * |u|))) (X : ℝ) :
    ∫ w, mol (φ.normed volume) (xiCut X) w ^ 2 ≤ ∫ w, (C₀ * Real.exp 3) ^ 2 * Real.exp (-(6 * |w|)) := by
  refine integral_mono_of_nonneg (Eventually.of_forall fun w => sq_nonneg _)
    ((integrable_exp_neg_mul_abs (c := 6) (by norm_num)).const_mul _) (Eventually.of_forall fun w => ?_)
  have hb := abs_mol_normed_xiCut_le φ hφ1 hC0 hC X w
  have hK : 0 ≤ C₀ * Real.exp 3 * Real.exp (-(3 * |w|)) := by positivity
  have e6 : Real.exp (-(6 * |w|)) = Real.exp (-(3 * |w|)) * Real.exp (-(3 * |w|)) := by
    rw [← Real.exp_add]; congr 1; ring
  have e : (C₀ * Real.exp 3) ^ 2 * Real.exp (-(6 * |w|)) = (C₀ * Real.exp 3 * Real.exp (-(3 * |w|))) ^ 2 := by
    rw [e6]; ring
  show mol (φ.normed volume) (xiCut X) w ^ 2 ≤ (C₀ * Real.exp 3) ^ 2 * Real.exp (-(6 * |w|))
  rw [e, ← sq_abs (mol (φ.normed volume) (xiCut X) w)]
  exact pow_le_pow_left₀ (abs_nonneg _) hb 2

/-! ### The doors for the cuts of the kernel -/

/-- Let `ρ` be a normalised smooth bump centred at 0 of outer radius at most 1 that is a window of level `yρ ≥ 1`.
Approximate ground states `ψ k` at levels `x k ≥ yρ e²` tending to infinity, with widths `η k` tending to 0, whose
overlap with the mollified cut `ρ ⋆ Φ_X`, `X = (log x k)/2 − 1 − (log yρ)/2`, stays at least one `δ > 0`, give
Mathlib's `RiemannHypothesis`. On the ground-state overlap route: `riemannHypothesis_of_kernel_overlap` with the
eigen-equation holding up to the widths. -/
theorem riemannHypothesis_of_approx_kernel_overlap (φ : ContDiffBump (0 : ℝ)) (hφ1 : φ.rOut ≤ 1) {yρ : ℝ}
    (hyρ : 1 ≤ yρ) (hρ : IsWindow yρ (φ.normed volume))
    (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (hxbig : ∀ k, yρ * Real.exp 2 ≤ x k)
    (m η : ℕ → ℝ) (hη : Tendsto η atTop (𝓝 0)) (ψ : ℕ → ℝ → ℝ)
    (hag : ∀ k, IsApproxGround (x k) (m k) (η k) (ψ k)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, δ ≤ |∫ w, ψ k w * mol (φ.normed volume) (xiCut (Real.log (x k) / 2 - 1 - Real.log yρ / 2)) w|) :
    _root_.RiemannHypothesis := by
  obtain ⟨C₀, hC0, hCk⟩ := xiKernel_abs_le_exp3
  obtain ⟨C, hC0', hC⟩ := nearNull_mol_xiCut hyρ hρ
  have hyρ0 : 0 < yρ := by linarith
  have he2 : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hxpos : ∀ k, 0 < x k := fun k => lt_of_lt_of_le (by positivity) (hxbig k)
  have hx1 : ∀ k, 1 < x k := fun k => lt_of_lt_of_le (by nlinarith) (hxbig k)
  have hX0 : ∀ k, 0 ≤ Real.log (x k) / 2 - 1 - Real.log yρ / 2 := by
    intro k
    have h1 : Real.log (yρ * Real.exp 2) ≤ Real.log (x k) :=
      Real.log_le_log (by positivity) (hxbig k)
    rw [Real.log_mul hyρ0.ne' (Real.exp_pos 2).ne', Real.log_exp] at h1
    linarith
  have hlevel : ∀ k, yρ * Real.exp (2 * (Real.log (x k) / 2 - 1 - Real.log yρ / 2 + 1)) = x k := by
    intro k
    have e : 2 * (Real.log (x k) / 2 - 1 - Real.log yρ / 2 + 1) = Real.log (x k) - Real.log yρ := by ring
    rw [e, Real.exp_sub, Real.exp_log (hxpos k), Real.exp_log hyρ0]
    field_simp
  have hh : ∀ k, IsWindow (x k) (mol (φ.normed volume) (xiCut (Real.log (x k) / 2 - 1 - Real.log yρ / 2))) := by
    intro k
    have hc := xiCut_isWindow (hX0 k)
    have hwin := isWindow_mol hyρ0 (Real.exp_pos _) hρ hc.even hc.support
      hc.smooth.continuous.locallyIntegrable
    rw [hlevel k] at hwin
    exact hwin
  have ha : Tendsto (fun k => Real.log (x k) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp hx).atTop_div_const (by norm_num)
  have hF : Tendsto (fun a : ℝ => C * (a + 1 / 2) * Real.exp (3 * a - 4 * (a - 1 - Real.log yρ / 2)))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 := ((h1.add (h2.const_mul (1 / 2))).const_mul (C * Real.exp (4 + 4 * (Real.log yρ / 2))))
    rw [mul_zero, add_zero, mul_zero] at h3
    refine h3.congr fun a => ?_
    have e : 3 * a - 4 * (a - 1 - Real.log yρ / 2) = (4 + 4 * (Real.log yρ / 2)) + (-a) := by ring
    have e2 : Real.exp (3 * a - 4 * (a - 1 - Real.log yρ / 2))
        = Real.exp (4 + 4 * (Real.log yρ / 2)) * Real.exp (-a) := by rw [e, Real.exp_add]
    rw [e2]
    ring
  have hε : Tendsto (fun k => C * (Real.log (x k) / 2 + 1 / 2)
      * Real.exp (3 * (Real.log (x k) / 2) - 4 * (Real.log (x k) / 2 - 1 - Real.log yρ / 2)))
      atTop (𝓝 0) := hF.comp ha
  exact riemannHypothesis_of_approx_nearNull_overlap x hx m η hη ψ hag x hx1 (fun _ => le_rfl)
    (fun k => mol (φ.normed volume) (xiCut (Real.log (x k) / 2 - 1 - Real.log yρ / 2))) hh
    _ (fun k => integral_sq_mol_xiCut_le φ hφ1 hC0 hCk _) _ hε
    (fun k => hC (x k) _ (hx1 k) (hX0 k)) δ hδ hov

/-- Approximate ground states `ψ k` at levels `x k` tending to infinity, with widths `η k` tending to 0, whose overlap
with the cut kernel `Φ_X = xiCut X`, `X = (log x k)/2 − 1`, stays at least one `δ > 0`, give Mathlib's
`RiemannHypothesis`. On the ground-state overlap route: `riemannHypothesis_of_cut_overlap` with the eigen-equation
holding up to the widths. -/
theorem riemannHypothesis_of_approx_cut_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (ψ : ℕ → ℝ → ℝ) (hag : ∀ k, IsApproxGround (x k) (m k) (η k) (ψ k))
    (δ : ℝ) (hδ : 0 < δ) (hov : ∀ k, δ ≤ |∫ w, ψ k w * xiCut (Real.log (x k) / 2 - 1) w|) :
    _root_.RiemannHypothesis := by
  obtain ⟨C₀, hC0, hC⟩ := xiKernel_abs_le_exp3
  obtain ⟨φ, hφ1, hclose⟩ := exists_bump_close (η := (δ / 4) ^ 2) (by positivity)
  have hρ : IsWindow (Real.exp (2 * φ.rOut)) (φ.normed volume) := isWindow_normed φ
  obtain ⟨R, hR⟩ := window_bounded hρ
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hlogy : Real.log (Real.exp (2 * φ.rOut)) / 2 = φ.rOut := by rw [Real.log_exp]; ring
  have ha : Tendsto (fun k => Real.log (x k) / 2) atTop atTop :=
    (Real.tendsto_log_atTop.comp hx).atTop_div_const (by norm_num)
  set M1 : ℝ := ∫ u, |xiKernel u| * Real.exp ((0 + 1) * |u|) with hM1
  have hM10 : 0 ≤ M1 := integral_nonneg fun u => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  set K : ℝ := R * (Real.exp (1 + φ.rOut) * M1) + C₀ * Real.exp 3 with hK
  have hK0 : 0 ≤ K := by positivity
  have hF : Tendsto (fun a : ℝ => (a + 1 / 2) * (K * Real.exp (-a))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero
    have h3 := ((h1.add (h2.const_mul (1 / 2))).const_mul K)
    rw [mul_zero, add_zero, mul_zero] at h3
    refine h3.congr fun a => ?_
    ring
  have hsmall : ∀ᶠ k in atTop, (Real.log (x k) / 2 + 1 / 2) * (K * Real.exp (-(Real.log (x k) / 2))) ≤ δ / 4 :=
    (hF.comp ha).eventually (Iic_mem_nhds (by positivity))
  have hbig : ∀ᶠ k in atTop, Real.exp (2 * φ.rOut) * Real.exp 2 ≤ x k :=
    hx.eventually_ge_atTop _
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hsmall.and hbig)
  have hov' : ∀ k, δ / 2 ≤ |∫ w, ψ (k + k₀) w * mol (φ.normed volume)
      (xiCut (Real.log (x (k + k₀)) / 2 - 1 - Real.log (Real.exp (2 * φ.rOut)) / 2)) w| := by
    intro k
    obtain ⟨hs, hb⟩ := hk₀ (k + k₀) (Nat.le_add_left k₀ k)
    obtain ⟨_, hL, _, hsupp, hunit, _⟩ := hag (k + k₀)
    set a : ℝ := Real.log (x (k + k₀)) / 2 with hadef
    have ha2 : 1 + φ.rOut ≤ a := by
      have h1 : Real.log (Real.exp (2 * φ.rOut) * Real.exp 2) ≤ Real.log (x (k + k₀)) :=
        Real.log_le_log (by positivity) hb
      rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp] at h1
      rw [hadef]
      linarith
    have hr0 : 0 < φ.rOut := φ.rOut_pos
    have ha0 : 0 ≤ a := by linarith
    have hX : 0 ≤ a - 1 := by linarith
    have hX' : 0 ≤ a - 1 - φ.rOut := by linarith
    rw [hlogy]
    have hcmp := abs_overlap_sub_le φ hφ1 hR (η := δ / 4) (by positivity)
      (by rw [show (δ / 4) ^ 2 = (δ / 4) ^ 2 from rfl]; exact hclose) hC0 hC ha0 hL hsupp hunit hX
      (a - 1 - φ.rOut)
    have t1 : (∫ u, |xiTail (a - 1 - φ.rOut) u|) ≤ Real.exp (-(1 * (a - 1 - φ.rOut))) * M1 := by
      have h := xiKernel_tail_le 0 (b := 1) (by norm_num) hX'
      have e : (∫ u, |xiKernel u - xiCut (a - 1 - φ.rOut) u| * Real.exp (0 * |u|))
          = ∫ u, |xiTail (a - 1 - φ.rOut) u| := by
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        show |xiKernel u - xiCut (a - 1 - φ.rOut) u| * Real.exp (0 * |u|) = |xiTail (a - 1 - φ.rOut) u|
        rw [zero_mul, Real.exp_zero, mul_one]
        rfl
      rw [e] at h
      exact h
    have e1 : Real.exp (-(1 * (a - 1 - φ.rOut))) = Real.exp (1 + φ.rOut) * Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(3 * (a - 1))) ≤ Real.exp 3 * Real.exp (-a) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have hcK : R * (∫ u, |xiTail (a - 1 - φ.rOut) u|) + C₀ * Real.exp (-(3 * (a - 1)))
        ≤ K * Real.exp (-a) := by
      have s1 : R * (∫ u, |xiTail (a - 1 - φ.rOut) u|)
          ≤ R * (Real.exp (1 + φ.rOut) * Real.exp (-a) * M1) := by
        rw [← e1]; exact mul_le_mul_of_nonneg_left t1 hR0
      have s2 : C₀ * Real.exp (-(3 * (a - 1))) ≤ C₀ * (Real.exp 3 * Real.exp (-a)) :=
        mul_le_mul_of_nonneg_left e3 hC0
      rw [hK]
      have e4 : (R * (Real.exp (1 + φ.rOut) * M1) + C₀ * Real.exp 3) * Real.exp (-a)
          = R * (Real.exp (1 + φ.rOut) * Real.exp (-a) * M1) + C₀ * (Real.exp 3 * Real.exp (-a)) := by
        ring
      rw [e4]
      linarith
    have hdiff : |(∫ w, ψ (k + k₀) w * mol (φ.normed volume) (xiCut (a - 1 - φ.rOut)) w)
        - ∫ w, ψ (k + k₀) w * xiCut (a - 1) w| ≤ δ / 4 + δ / 4 := by
      refine hcmp.trans (add_le_add le_rfl ?_)
      calc (a + 1 / 2) * (R * (∫ u, |xiTail (a - 1 - φ.rOut) u|) + C₀ * Real.exp (-(3 * (a - 1))))
          ≤ (a + 1 / 2) * (K * Real.exp (-a)) := mul_le_mul_of_nonneg_left hcK (by linarith)
        _ ≤ δ / 4 := hs
    have hplain := hov (k + k₀)
    have habs := abs_sub_abs_le_abs_sub (∫ w, ψ (k + k₀) w * xiCut (a - 1) w)
      (∫ w, ψ (k + k₀) w * mol (φ.normed volume) (xiCut (a - 1 - φ.rOut)) w)
    rw [abs_sub_comm] at habs
    linarith
  have hyρ : (1 : ℝ) ≤ Real.exp (2 * φ.rOut) := Real.one_le_exp (by linarith [φ.rOut_pos])
  exact riemannHypothesis_of_approx_kernel_overlap φ hφ1 hyρ hρ (fun k => x (k + k₀))
    (hx.comp (tendsto_add_atTop_nat k₀)) (fun k => (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).2)
    (fun k => m (k + k₀)) (fun k => η (k + k₀)) (hη.comp (tendsto_add_atTop_nat k₀))
    (fun k => ψ (k + k₀)) (fun k => hag (k + k₀)) (δ / 2) (by positivity) hov'

/-- The approximate ground-state door. Levels `x k` tending to infinity, widths `η k` tending to 0 and a `δ > 0` such
that at each level some approximate ground state, with the bottom of the form (`RH.GroundExists.bottom`) as its bottom
and width `η k`, has overlap `|∫ ψ Φ_X| ≥ δ` with the cut kernel at `X = (log x k)/2 − 1`, give Mathlib's
`RiemannHypothesis`. On the ground-state overlap route: the overlap input of
`RH.GroundExists.riemannHypothesis_of_ground_overlap`, asked of one vector near the bottom at each level instead of
every ground state. -/
theorem riemannHypothesis_of_approx_ground_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, ∃ ψ : ℝ → ℝ, IsApproxGround (x k) (RH.GroundExists.bottom (x k)) (η k) ψ ∧
      δ ≤ |∫ w, ψ w * xiCut (Real.log (x k) / 2 - 1) w|) :
    _root_.RiemannHypothesis := by
  choose ψ hψ using hov
  exact riemannHypothesis_of_approx_cut_overlap x hx (fun k => RH.GroundExists.bottom (x k)) η hη ψ
    (fun k => (hψ k).1) δ hδ (fun k => (hψ k).2)

/-- Under the hypotheses of `riemannHypothesis_of_approx_ground_overlap`, for every `n ≥ 3` with photon-free
positivity at level `n` (`PFLevel n`), the Weil form at level `n` is nonnegative on every window of level `n + 1` with
zero pole moment. This is the statement of `RH.Stitch.TransferStep.widen_core_ge_three`, obtained through
`widen_core_iff_riemannHypothesis`. On the ground-state overlap route: it gives the root's widening step from
approximate ground states. -/
theorem widen_core_ge_three_of_approx_ground_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, ∃ ψ : ℝ → ℝ, IsApproxGround (x k) (RH.GroundExists.bottom (x k)) (η k) ψ ∧
      δ ≤ |∫ w, ψ w * xiCut (Real.log (x k) / 2 - 1) w|)
    (n : ℕ) (hn : 3 ≤ n) (h : RH.Thesis.Transfer.PFLevel (n : ℝ)) :
    ∀ g : ℝ → ℝ, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g :=
  (RH.ConnectLeeYang.widen_core_iff_riemannHypothesis.mpr
    (riemannHypothesis_of_approx_ground_overlap x hx η hη δ hδ hov)) n (by omega) h

end RH.OverlapGap

#print axioms RH.OverlapGap.isApproxGround_of_isGroundState
#print axioms RH.OverlapGap.approxGround_pairing
#print axioms RH.OverlapGap.riemannHypothesis_of_approx_overlap
#print axioms RH.OverlapGap.riemannHypothesis_of_approx_nearNull_overlap
#print axioms RH.OverlapGap.abs_mol_normed_xiCut_le
#print axioms RH.OverlapGap.integral_sq_mol_xiCut_le
#print axioms RH.OverlapGap.riemannHypothesis_of_approx_kernel_overlap
#print axioms RH.OverlapGap.riemannHypothesis_of_approx_cut_overlap
#print axioms RH.OverlapGap.riemannHypothesis_of_approx_ground_overlap
#print axioms RH.OverlapGap.widen_core_ge_three_of_approx_ground_overlap
