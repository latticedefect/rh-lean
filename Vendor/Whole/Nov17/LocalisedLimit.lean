-- VENDORED from intake/raw/plans_2026-11-17/real_axis_door/LocalisedLimit.lean@78f64cc30 (whole file, sealed as it is; source sha256 57128b445f24bd78f472e5b4f22e74fda56b722285173736118150521c8431bb): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
/-
The localisation argument of this folder's `NOTES.md` §5, as a chain over the record's Weil form.

Proved here: lower bounds of the form against the `L²` norm that tend to 0 along levels tending to infinity give
Mathlib's `RiemannHypothesis` (step 4 of the argument), on the sealed `RH.Thesis.Transfer.weilForm_eq_of_le` and
`RH.Connections.allLevels_iff_rh`.

Stated here and not proved: the two analytic steps, as propositions over the record's definitions.
* `LocalisedCompactness` (step 2): ground states at levels tending to infinity that are exponentially localised at one
  rate above `½`, uniformly, have a subsequence whose bottoms converge to the eigenvalue of a localised eigenfunction of
  the form on the whole line.
* `WholeLineUniqueness` (step 3): a localised eigenfunction of the form on the whole line has eigenvalue 0.
The doors take them as hypotheses. Neither mentions a zero of `ζ` in its statement; by hand both are statements of
analysis that do not depend on RH (`NOTES.md` §5, §6).
-/
import Definitions.Def_RH_Connections_NullWindow
import Theorems.Thm_RH_Thesis_Transfer_weilForm_eq_of_le
import Theorems.Thm_RH_Connections_allLevels_iff_rh
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Theorems.Thm_RH_Thesis_Polya_H_zero
import Theorems.Thm_RH_Thesis_Polya_HZero_polya_even
import Vendor.Nov01.Polya

namespace RH.Connections.NullWindow

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Transfer
open scoped ArithmeticFunction

/-! ### Step 4: lower bounds tending to 0 -/

/-- `m` bounds the form at level `x` below against the `L²` norm: `m ∫ g² ≤ W_x(g)` on every window of level `x`. On
the Connes–van Suijlekom route: a lower bound for the bottom eigenvalue of the level's form, pole term included. -/
def LowerAt (x m : ℝ) : Prop := ∀ g : ℝ → ℝ, IsWindow x g → m * ∫ w, g w ^ 2 ≤ weilForm x g

/-- A lower bound at level `x` is a lower bound at every level `1 < y ≤ x`. On the route: the bottom eigenvalue does
not increase with the window. -/
theorem lowerAt_mono {x y m : ℝ} (hy : 1 < y) (hyx : y ≤ x) (h : LowerAt x m) : LowerAt y m := by
  intro g hg
  have hgx : IsWindow x g := ⟨hg.smooth, hg.even, fun w hw => hg.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  rw [← weilForm_eq_of_le hy hyx hg]
  exact h g hgx

/-- If lower bounds `m k` at levels `x k → ∞` tend to 0, the form is non-negative on every window of every level. On
the route: a bottom eigenvalue tending to 0 is a bottom eigenvalue that is never negative. -/
theorem weilForm_nonneg_of_lowerAt_tendsto (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (hm : Tendsto m atTop (𝓝 0)) (hlow : ∀ k, LowerAt (x k) (m k)) {y : ℝ} (hy : 1 < y) {g : ℝ → ℝ}
    (hg : IsWindow y g) : 0 ≤ weilForm y g := by
  have hev : ∀ᶠ k in atTop, m k * ∫ w, g w ^ 2 ≤ weilForm y g := by
    filter_upwards [hx.eventually_ge_atTop y] with k hk
    exact lowerAt_mono hy hk (hlow k) g hg
  have hlim : Tendsto (fun k => m k * ∫ w, g w ^ 2) atTop (𝓝 (0 * ∫ w, g w ^ 2)) := hm.mul_const _
  rw [zero_mul] at hlim
  exact le_of_tendsto hlim hev

/-- **Door.** Lower bounds of the form at levels tending to infinity that tend to 0 give Mathlib's
`RiemannHypothesis`. On the route: a bottom eigenvalue tending to 0 closes the localisation argument, on the sealed
`allLevels_iff_rh`. -/
theorem riemannHypothesis_of_lowerAt_tendsto (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (hm : Tendsto m atTop (𝓝 0)) (hlow : ∀ k, LowerAt (x k) (m k)) : _root_.RiemannHypothesis :=
  RH.Connections.allLevels_iff_rh.mp fun n hn => fun g hg _ =>
    weilForm_nonneg_of_lowerAt_tendsto x hx m hm hlow
      (by have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith) hg

/-- Lower bounds tending to 0 at levels tending to infinity exist exactly when Mathlib's `RiemannHypothesis` holds. On
the route: the input of `riemannHypothesis_of_lowerAt_tendsto` is exactly RH, on the sealed `stability_iff_rh` and
`thesisRH_iff_rh`. -/
theorem riemannHypothesis_iff_lowerAt_tendsto :
    _root_.RiemannHypothesis ↔
      ∃ (x m : ℕ → ℝ), Tendsto x atTop atTop ∧ Tendsto m atTop (𝓝 0) ∧ ∀ k, LowerAt (x k) (m k) := by
  constructor
  · intro hRH
    have hS : StabilityHypothesis := RH.Thesis.TheSwing.stability_iff_rh.mpr
      (RH.Connections.thesisRH_iff_rh.mpr hRH)
    refine ⟨fun k => (k : ℝ) + 2, fun _ => 0, ?_, tendsto_const_nhds, fun k g hg => ?_⟩
    · exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    · rw [zero_mul]
      exact hS _ (by have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
                     linarith) g hg
  · rintro ⟨x, m, hx, hm, hlow⟩
    exact riemannHypothesis_of_lowerAt_tendsto x hx m hm hlow

/-- The polarised form on the diagonal is the form. On the route: the weak eigen-equation of `IsGroundState`, tested
on the state itself, reads `W_x(θ) = m ∫ θ²`. -/
theorem weilB_self (x : ℝ) (g : ℝ → ℝ) : weilB x g g = weilForm x g := by
  unfold weilB weilForm primeComb RH.ConnectWeil.crossAutocorr autocorr
  rw [Finset.mul_sum]
  have e : ∀ τ, cosTransform g τ * cosTransform g τ * archKernel τ = cosTransform g τ ^ 2 * archKernel τ :=
    fun τ => by ring
  simp only [e]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun n _ => ?_
    ring

/-! ### The whole line -/

/-- The polarised Weil form with every `n` in the comb:
`B_∞(g, h) = 2 M₀(g) M₀(h) + (1/π) ∫₀^∞ ĝ ĥ k − Σ_n Λ(n) n^{−1/2} (C_{g,h} + C_{h,g})(log n)`. On the route: the form
of a level, with the level removed. -/
noncomputable def weilBInf (g h : ℝ → ℝ) : ℝ :=
  2 * poleMoment g * poleMoment h
    + (1 / Real.pi) * (∫ τ in Ioi (0 : ℝ), cosTransform g τ * cosTransform h τ * archKernel τ)
    - ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr g h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h g (Real.log (n : ℝ)))

/-- **A localised eigenfunction on the whole line** with eigenvalue `m`: an even `p`, not zero in `L²`, with
`∫ p² e^{2c|w|} < ∞` for some `c > ½`, such that for every window `h` of every level the comb is summable, `p̂ ĥ k` is
integrable on `(0, ∞)` and `B_∞(p, h) = m ∫ p h`. On the route: what a localised sequence of ground states converges
to. -/
def IsLocalisedEigen (m : ℝ) (p : ℝ → ℝ) : Prop :=
  (∀ w, p (-w) = p w) ∧
    (∃ c : ℝ, 1 / 2 < c ∧ Integrable (fun w => p w ^ 2 * Real.exp (2 * c * |w|))) ∧
    0 < ∫ w, p w ^ 2 ∧
    ∀ (y : ℝ) (h : ℝ → ℝ), 1 < y → IsWindow y h →
      Summable (fun n : ℕ => Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr p h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h p (Real.log (n : ℝ)))) ∧
      IntegrableOn (fun τ => cosTransform p τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧
      weilBInf p h = m * ∫ w, p w * h w

/-- **A ground state at level `x`** with bottom `m`: `m` is a lower bound of the form at level `x`, and `θ` is an even
`L²` function vanishing outside the window, with `∫ θ² = 1`, that satisfies the weak eigen-equation
`B_x(θ, h) = m ∫ θ h` against every window `h` of level `x` (`θ̂ ĥ k` integrable on `(0, ∞)`). On the route: the
ground state of the level's form, pole term included. -/
def IsGroundState (x m : ℝ) (θ : ℝ → ℝ) : Prop :=
  LowerAt x m ∧ MemLp θ 2 volume ∧ (∀ w, θ (-w) = θ w) ∧ (∀ w, Real.log x / 2 < |w| → θ w = 0) ∧
    ∫ w, θ w ^ 2 = 1 ∧
    ∀ h : ℝ → ℝ, IsWindow x h →
      IntegrableOn (fun τ => cosTransform θ τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧
        weilB x θ h = m * ∫ w, θ w * h w

/-- Functions vanishing outside `[−a, a]` and `[−b, b]` have zero cross-autocorrelation at every shift beyond `a + b`.
On the route: a window sees no shift longer than the two supports together. -/
theorem crossAutocorr_eq_zero_of_support {g h : ℝ → ℝ} {a b t : ℝ} (hg : ∀ w, a < |w| → g w = 0)
    (hh : ∀ w, b < |w| → h w = 0) (ht : a + b < |t|) : RH.ConnectWeil.crossAutocorr g h t = 0 := by
  unfold RH.ConnectWeil.crossAutocorr
  have e : (fun w => g w * h (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases hw : a < |w|
    · rw [hg w hw, zero_mul]
    · have hw' : |w| ≤ a := not_lt.mp hw
      have h1 : |t| ≤ |w + t| + |w| := by
        have h2 := abs_sub (w + t) w
        simpa using h2
      rw [hh (w + t) (by linarith), mul_zero]
  rw [e, integral_zero]

/-- For `θ` vanishing outside the window of level `x` and `h` outside the window of level `y ≤ x`, the comb's term at
`n` vanishes unless `1 ≤ n ≤ x`. On the route: the whole-line comb, on these functions, is the comb of level `x`. -/
theorem comb_term_eq_zero {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {θ h : ℝ → ℝ}
    (hθ : ∀ w, Real.log x / 2 < |w| → θ w = 0) (hh : ∀ w, Real.log y / 2 < |w| → h w = 0) {n : ℕ}
    (hn : n ∉ Finset.Icc 1 ⌊x⌋₊) :
    Λ n / Real.sqrt (n : ℝ) *
      (RH.ConnectWeil.crossAutocorr θ h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h θ (Real.log (n : ℝ))) = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hn
  rcases hn with h0 | h1
  · have hz : n = 0 := by omega
    subst hz
    simp
  · have hxn : x < (n : ℝ) := Nat.lt_of_floor_lt (not_le.mp h1)
    have hx1 : 1 < x := lt_of_lt_of_le hy hyx
    have hlog : Real.log x < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hxn
    have hly : Real.log y ≤ Real.log x := Real.log_le_log (by linarith) hyx
    have hpos : 0 < Real.log (n : ℝ) := lt_trans (Real.log_pos hx1) hlog
    have habs : Real.log x / 2 + Real.log y / 2 < |Real.log (n : ℝ)| := by
      rw [abs_of_pos hpos]; linarith
    rw [crossAutocorr_eq_zero_of_support hθ hh habs,
      crossAutocorr_eq_zero_of_support hh hθ (by rw [add_comm]; exact habs), add_zero, mul_zero]

/-- On `θ` vanishing outside the window of level `x` and `h` outside the window of level `y ≤ x`, the whole-line form
is the form of level `x`. On the route: the definition of `weilBInf` against the sealed `weilB`. -/
theorem weilBInf_eq_weilB {x y : ℝ} (hy : 1 < y) (hyx : y ≤ x) {θ h : ℝ → ℝ}
    (hθ : ∀ w, Real.log x / 2 < |w| → θ w = 0) (hh : ∀ w, Real.log y / 2 < |w| → h w = 0) :
    weilBInf θ h = weilB x θ h := by
  unfold weilBInf weilB
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) fun n hn => comb_term_eq_zero hy hyx hθ hh hn]

/-- A ground state at level `x` satisfies the whole-line eigen-equation against every window of level `y ≤ x`, with
its bottom as eigenvalue. On the route: the equation of a level is the whole-line equation on the windows the level
sees. -/
theorem groundState_wholeLine {x m : ℝ} {θ : ℝ → ℝ} (hgs : IsGroundState x m θ) {y : ℝ} {h : ℝ → ℝ}
    (hy : 1 < y) (hyx : y ≤ x) (hh : IsWindow y h) :
    Summable (fun n : ℕ => Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr θ h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h θ (Real.log (n : ℝ)))) ∧
      IntegrableOn (fun τ => cosTransform θ τ * cosTransform h τ * archKernel τ) (Ioi 0) ∧
      weilBInf θ h = m * ∫ w, θ w * h w := by
  obtain ⟨_, _, _, hsupp, _, heq⟩ := hgs
  have hhx : IsWindow x h := ⟨hh.smooth, hh.even, fun w hw => hh.support w (by
    have := Real.log_le_log (by linarith) hyx; linarith)⟩
  obtain ⟨hint, he⟩ := heq h hhx
  exact ⟨summable_of_ne_finset_zero fun n hn => comb_term_eq_zero hy hyx hsupp hh.support hn, hint, by
    rw [weilBInf_eq_weilB hy hyx hsupp hh.support, he]⟩

/-- The functions `θ k` are exponentially localised at one rate above `½`, uniformly in `k`:
`∫ θ_k² e^{2c|w|} ≤ C` with `c > ½`. On the route: the one bound the localisation argument asks of the ground
states. -/
def UniformlyLocalised (θ : ℕ → ℝ → ℝ) : Prop :=
  ∃ c C : ℝ, 1 / 2 < c ∧ ∀ k, ∫ w, θ k w ^ 2 * Real.exp (2 * c * |w|) ≤ C

/-- Uniformly localised ground states at levels tending to infinity have a subsequence along which the bottoms
converge to the eigenvalue of a localised eigenfunction on the whole line. On the route: the compactness hypothesis
of the door `riemannHypothesis_of_localised_ground_states`. -/
def LocalisedCompactness : Prop :=
  ∀ (x : ℕ → ℝ) (m : ℕ → ℝ) (θ : ℕ → ℝ → ℝ), Tendsto x atTop atTop → (∀ k, 1 < x k) →
    (∀ k, IsGroundState (x k) (m k) (θ k)) → UniformlyLocalised θ →
    ∃ (φ : ℕ → ℕ) (mInf : ℝ) (p : ℝ → ℝ), StrictMono φ ∧ Tendsto (fun j => m (φ j)) atTop (𝓝 mInf) ∧
      IsLocalisedEigen mInf p

/-- A localised eigenfunction on the whole line has eigenvalue 0. On the route: the uniqueness hypothesis of the
doors of the localised limit. -/
def WholeLineUniqueness : Prop := ∀ (m : ℝ) (p : ℝ → ℝ), IsLocalisedEigen m p → m = 0

/-- **Door.** Given `WholeLineUniqueness`, lower bounds of the form at levels tending to infinity that converge to
the eigenvalue of a localised eigenfunction on the whole line give Mathlib's `RiemannHypothesis`. On the route:
uniqueness on the whole line turns a convergent bottom into a bottom tending to 0. -/
theorem riemannHypothesis_of_localised_limit (hU : WholeLineUniqueness) (x : ℕ → ℝ)
    (hx : Tendsto x atTop atTop) (m : ℕ → ℝ) (hlow : ∀ k, LowerAt (x k) (m k)) (mInf : ℝ)
    (hm : Tendsto m atTop (𝓝 mInf)) (p : ℝ → ℝ) (hp : IsLocalisedEigen mInf p) : _root_.RiemannHypothesis := by
  have h0 : mInf = 0 := hU mInf p hp
  rw [h0] at hm
  exact riemannHypothesis_of_lowerAt_tendsto x hx m hm hlow

/-- **Door.** Given `LocalisedCompactness` and `WholeLineUniqueness`, ground states at levels tending to infinity
that are exponentially localised at
one rate above `½`, uniformly in the level, give Mathlib's `RiemannHypothesis`. On the route: the localisation
argument, with its one input from the ground states. -/
theorem riemannHypothesis_of_localised_ground_states (hC : LocalisedCompactness) (hU : WholeLineUniqueness)
    (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (hx1 : ∀ k, 1 < x k) (m : ℕ → ℝ) (θ : ℕ → ℝ → ℝ)
    (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (hloc : UniformlyLocalised θ) : _root_.RiemannHypothesis := by
  obtain ⟨φ, mInf, p, hφ, hm, hp⟩ := hC x m θ hx hx1 hgs hloc
  exact riemannHypothesis_of_localised_limit hU (fun j => x (φ j)) (hx.comp hφ.tendsto_atTop)
    (fun j => m (φ j)) (fun j => (hgs (φ j)).1) mInf hm p hp

/-! ### The overlap: a symmetric form, a null vector, a ground state

Eigenvectors of a symmetric form with different eigenvalues are orthogonal. For a ground state `θ` of level `x` with
bottom `m` and any window `h` of the level, `m ∫ θ h = B_∞(h, θ)`. If `h` is nearly null, the right side is small, so
either the bottom is small or the ground state is nearly orthogonal to `h`. No limit of ground states and no sum over
zeros is used. -/

/-- The whole-line polarised form is symmetric. -/
theorem weilBInf_comm (g h : ℝ → ℝ) : weilBInf g h = weilBInf h g := by
  have e1 : (fun τ => cosTransform g τ * cosTransform h τ * archKernel τ) =
      fun τ => cosTransform h τ * cosTransform g τ * archKernel τ := by
    funext τ; ring
  have e2 : (fun n : ℕ => Λ n / Real.sqrt (n : ℝ) *
      (RH.ConnectWeil.crossAutocorr g h (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr h g (Real.log (n : ℝ)))) =
      fun n : ℕ => Λ n / Real.sqrt (n : ℝ) *
        (RH.ConnectWeil.crossAutocorr h g (Real.log (n : ℝ)) + RH.ConnectWeil.crossAutocorr g h (Real.log (n : ℝ))) := by
    funext n; ring
  unfold weilBInf
  rw [e1, e2]
  ring

/-- For a ground state `θ` of level `x` with bottom `m` and a window `h` of level `y ≤ x`: `m ∫ θ h = B_∞(h, θ)`. On
the route: the bottom times the overlap with a window is the form's pairing of that window with the ground state. -/
theorem groundState_pairing {x m : ℝ} {θ : ℝ → ℝ} (hgs : IsGroundState x m θ) {y : ℝ} {h : ℝ → ℝ}
    (hy : 1 < y) (hyx : y ≤ x) (hh : IsWindow y h) : m * ∫ w, θ w * h w = weilBInf h θ := by
  rw [weilBInf_comm]
  exact ((groundState_wholeLine hgs hy hyx hh).2.2).symm

/-- Two functions that satisfy each other's whole-line eigen-equation with eigenvalues `m` and `m'` have
`(m − m') ∫ p q = 0`. On the route: eigenvectors of the symmetric form with different eigenvalues are orthogonal. -/
theorem eigen_orthogonal {m m' : ℝ} {p q : ℝ → ℝ} (hp : weilBInf p q = m * ∫ w, p w * q w)
    (hq : weilBInf q p = m' * ∫ w, q w * p w) : (m - m') * ∫ w, p w * q w = 0 := by
  have e : (∫ w, q w * p w) = ∫ w, p w * q w := by
    congr 1; funext w; ring
  rw [e, weilBInf_comm] at hq
  rw [sub_mul]
  linarith

/-- A function that is null against `p` and not orthogonal to it forces the eigenvalue of `p` to be 0. -/
theorem eigenvalue_eq_zero_of_null {m : ℝ} {p q : ℝ → ℝ} (hp : weilBInf p q = m * ∫ w, p w * q w)
    (hq : weilBInf q p = 0) (hne : ∫ w, p w * q w ≠ 0) : m = 0 := by
  have h := eigen_orthogonal hp (m' := 0) (by rw [hq, zero_mul])
  rw [sub_zero] at h
  exact (mul_eq_zero.mp h).resolve_right hne

/-- Every localised eigenfunction `p` on the whole line has a partner `q` on which `p`'s eigen-equation holds, which
is null against `p`, and which is not orthogonal to `p`. On the route: a hypothesis from which `WholeLineUniqueness`
follows. -/
def NullWitness : Prop :=
  ∀ (m : ℝ) (p : ℝ → ℝ), IsLocalisedEigen m p →
    ∃ q : ℝ → ℝ, weilBInf p q = m * ∫ w, p w * q w ∧ weilBInf q p = 0 ∧ ∫ w, p w * q w ≠ 0

/-- `WholeLineUniqueness` follows from `NullWitness`. On the route: uniqueness is orthogonality to a null vector. -/
theorem wholeLineUniqueness_of_nullWitness (h : NullWitness) : WholeLineUniqueness := fun m p hp => by
  obtain ⟨q, h1, h2, h3⟩ := h m p hp
  exact eigenvalue_eq_zero_of_null h1 h2 h3

/-- **Door.** Ground states `θ k` at levels `x k → ∞` and windows `h k` of the levels with `B_∞(h k, θ k) → 0` and
`|∫ θ_k h_k| ≥ δ > 0` give Mathlib's `RiemannHypothesis`. On the route: nearly null windows against which the ground
states keep an overlap; no limit of the ground states and no localisation is asked. -/
theorem riemannHypothesis_of_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ) (θ : ℕ → ℝ → ℝ)
    (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (y : ℕ → ℝ) (hy : ∀ k, 1 < y k) (hyx : ∀ k, y k ≤ x k)
    (h : ℕ → ℝ → ℝ) (hh : ∀ k, IsWindow (y k) (h k)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, δ ≤ |∫ w, θ k w * h k w|)
    (hnull : Tendsto (fun k => weilBInf (h k) (θ k)) atTop (𝓝 0)) : _root_.RiemannHypothesis := by
  have hm : Tendsto m atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) (by simpa using hnull.norm.div_const δ)
    have e := groundState_pairing (hgs k) (hy k) (hyx k) (hh k)
    have h1 : |m k| * δ ≤ |weilBInf (h k) (θ k)| := by
      rw [← e, abs_mul]
      exact mul_le_mul_of_nonneg_left (hov k) (abs_nonneg _)
    simp only [Real.norm_eq_abs]
    rw [le_div_iff₀ hδ]
    exact h1
  exact riemannHypothesis_of_lowerAt_tendsto x hx m hm fun k => (hgs k).1

/-- `h` is null, up to `ε`, against every even unit `L²` function in the window of level `x`:
`|B_∞(h, θ)| ≤ ε`. On the route: what a truncation of a whole-line null vector is at a level. -/
def NearNull (x ε : ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ θ : ℝ → ℝ, MemLp θ 2 volume → (∀ w, θ (-w) = θ w) → (∀ w, Real.log x / 2 < |w| → θ w = 0) →
    ∫ w, θ w ^ 2 = 1 → |weilBInf h θ| ≤ ε

/-- **Door.** Windows `h k` of levels `x k → ∞` that are null up to `ε k → 0`, and ground states that keep an overlap
`|∫ θ_k h_k| ≥ δ > 0` with them, give Mathlib's `RiemannHypothesis`. On the route: the first input is a statement
about nearly null windows alone; the second is the one input from the ground states. -/
theorem riemannHypothesis_of_nearNull_overlap (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (θ : ℕ → ℝ → ℝ) (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (y : ℕ → ℝ) (hy : ∀ k, 1 < y k)
    (hyx : ∀ k, y k ≤ x k) (h : ℕ → ℝ → ℝ) (hh : ∀ k, IsWindow (y k) (h k)) (ε : ℕ → ℝ)
    (hε : Tendsto ε atTop (𝓝 0)) (hnn : ∀ k, NearNull (x k) (ε k) (h k)) (δ : ℝ) (hδ : 0 < δ)
    (hov : ∀ k, δ ≤ |∫ w, θ k w * h k w|) : _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_overlap x hx m θ hgs y hy hyx h hh δ hδ hov ?_
  refine squeeze_zero_norm (fun k => ?_) hε
  obtain ⟨_, hL, hev, hsupp, hunit, _⟩ := hgs k
  rw [Real.norm_eq_abs]
  exact hnn k (θ k) hL hev hsupp hunit

/-- **Door, with rates.** Ground states `θ k` at levels `x k → ∞`, windows `h k` of the levels, and bounds
`0 < δ k ≤ |∫ θ_k h_k|` with `|B_∞(h k, θ k)| / δ k → 0` give Mathlib's `RiemannHypothesis`. On the route: the overlap
may tend to 0, as long as it stays above the windows' null defect. -/
theorem riemannHypothesis_of_overlap_rate (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (θ : ℕ → ℝ → ℝ) (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (y : ℕ → ℝ) (hy : ∀ k, 1 < y k)
    (hyx : ∀ k, y k ≤ x k) (h : ℕ → ℝ → ℝ) (hh : ∀ k, IsWindow (y k) (h k)) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hov : ∀ k, δ k ≤ |∫ w, θ k w * h k w|)
    (hnull : Tendsto (fun k => |weilBInf (h k) (θ k)| / δ k) atTop (𝓝 0)) : _root_.RiemannHypothesis := by
  have hm : Tendsto m atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => ?_) hnull
    have e := groundState_pairing (hgs k) (hy k) (hyx k) (hh k)
    have h1 : |m k| * δ k ≤ |weilBInf (h k) (θ k)| := by
      rw [← e, abs_mul]
      exact mul_le_mul_of_nonneg_left (hov k) (abs_nonneg _)
    simp only [Real.norm_eq_abs]
    rw [le_div_iff₀ (hδ k)]
    exact h1
  exact riemannHypothesis_of_lowerAt_tendsto x hx m hm fun k => (hgs k).1

/-- **Door, with rates.** Windows `h k` of levels `x k → ∞` that are null up to `ε k`, and ground states with
`0 < δ k ≤ |∫ θ_k h_k|` and `ε k / δ k → 0`, give Mathlib's `RiemannHypothesis`. On the route: the ground states'
overlap with nearly null windows need only stay above the windows' null defect. -/
theorem riemannHypothesis_of_nearNull_overlap_rate (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (θ : ℕ → ℝ → ℝ) (hgs : ∀ k, IsGroundState (x k) (m k) (θ k)) (y : ℕ → ℝ) (hy : ∀ k, 1 < y k)
    (hyx : ∀ k, y k ≤ x k) (h : ℕ → ℝ → ℝ) (hh : ∀ k, IsWindow (y k) (h k)) (ε : ℕ → ℝ)
    (hnn : ∀ k, NearNull (x k) (ε k) (h k)) (δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (hov : ∀ k, δ k ≤ |∫ w, θ k w * h k w|) (hrate : Tendsto (fun k => ε k / δ k) atTop (𝓝 0)) :
    _root_.RiemannHypothesis := by
  refine riemannHypothesis_of_overlap_rate x hx m θ hgs y hy hyx h hh δ hδ hov ?_
  refine squeeze_zero (fun k => div_nonneg (abs_nonneg _) (hδ k).le) (fun k => ?_) hrate
  obtain ⟨_, hL, hev, hsupp, hunit, _⟩ := hgs k
  exact div_le_div_of_nonneg_right (hnn k (θ k) hL hev hsupp hunit) (hδ k).le

/-! ### The kernel of `ξ`

Riemann's kernel `Φ`, with `ξ(½ + z) = ∫ Φ(u) e^{zu} du`. By hand it is a null vector of the whole-line form
(`NOTES.md` §7, §8); the receipt `2026-11-17_kernel_null_overlap` measures that to 35 digits. This section defines it
as a series, proves its convergence and decay, identifies it with twice the record's Pólya kernel
`RH.Thesis.Polya.Phi`, and from the sealed `RH.Thesis.Polya.H_zero` proves its transform (`kernelTransform`). The
nullity (`KernelNull`) is stated. The sealed explicit formula on windows, restated and polarised, is in
`ZeroSidePolar.lean`. -/

/-- The term of index `n + 1` of Riemann's kernel:
`2 (2π²(n+1)⁴ e^{9|u|/2} − 3π(n+1)² e^{5|u|/2}) e^{−π(n+1)² e^{2|u|}}`. -/
noncomputable def xiKernelTerm (n : ℕ) (u : ℝ) : ℝ :=
  2 * (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * |u| / 2)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * |u| / 2))
    * Real.exp (-(Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * |u|)))

/-- **The kernel of `ξ`**: `Φ(u) = Σ_{n ≥ 1} 2 (2π²n⁴ e^{9|u|/2} − 3πn² e^{5|u|/2}) e^{−πn² e^{2|u|}}`. On the route: the
function whose cut to a window is the nearly null window of the overlap doors. -/
noncomputable def xiKernel (u : ℝ) : ℝ := ∑' n : ℕ, xiKernelTerm n u

/-- The kernel is even. -/
theorem xiKernel_even (u : ℝ) : xiKernel (-u) = xiKernel u := by
  unfold xiKernel xiKernelTerm
  simp only [abs_neg]

/-- Each term of the kernel is at most a constant, depending on `u`, times `(n+1)⁴ e^{−π(n+1)}`. -/
theorem xiKernelTerm_abs_le (n : ℕ) (u : ℝ) :
    |xiKernelTerm n u| ≤ 2 * (2 * Real.pi ^ 2 * Real.exp (9 * |u| / 2) + 3 * Real.pi * Real.exp (5 * |u| / 2))
      * (((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi * ((n : ℝ) + 1)))) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set A : ℝ := 2 * Real.pi ^ 2 * Real.exp (9 * |u| / 2) with hA
  set B : ℝ := 3 * Real.pi * Real.exp (5 * |u| / 2) with hB
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; positivity
  have hN24 : N ^ 2 ≤ N ^ 4 := by
    have h1 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    nlinarith [sq_nonneg N]
  have hexp1 : (1 : ℝ) ≤ Real.exp (2 * |u|) := Real.one_le_exp (by positivity)
  have hE : Real.exp (-(Real.pi * N ^ 2 * Real.exp (2 * |u|))) ≤ Real.exp (-(Real.pi * N)) := by
    apply Real.exp_le_exp.mpr
    have h2 : N ≤ N ^ 2 * Real.exp (2 * |u|) := by
      have h3 : N ≤ N ^ 2 := by nlinarith
      have h4 : N ^ 2 ≤ N ^ 2 * Real.exp (2 * |u|) := le_mul_of_one_le_right (by positivity) hexp1
      linarith
    have h5 : Real.pi * N ≤ Real.pi * (N ^ 2 * Real.exp (2 * |u|)) :=
      mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    linarith [h5, mul_assoc Real.pi (N ^ 2) (Real.exp (2 * |u|))]
  have hterm : xiKernelTerm n u = 2 * (A * N ^ 4 - B * N ^ 2) * Real.exp (-(Real.pi * N ^ 2 * Real.exp (2 * |u|))) := by
    unfold xiKernelTerm
    rw [hA, hB, hN]
    ring
  have habs : |A * N ^ 4 - B * N ^ 2| ≤ (A + B) * N ^ 4 := by
    have ha : 0 ≤ A * N ^ 4 := by positivity
    have hb : 0 ≤ B * N ^ 2 := by positivity
    have hb' : B * N ^ 2 ≤ B * N ^ 4 := mul_le_mul_of_nonneg_left hN24 hBpos.le
    rw [abs_le]
    constructor <;> nlinarith
  rw [hterm, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |A * N ^ 4 - B * N ^ 2| * Real.exp (-(Real.pi * N ^ 2 * Real.exp (2 * |u|)))
      ≤ 2 * ((A + B) * N ^ 4) * Real.exp (-(Real.pi * N)) := by
        apply mul_le_mul (by linarith [habs]) hE (Real.exp_pos _).le (by positivity)
    _ = 2 * (A + B) * (N ^ 4 * Real.exp (-(Real.pi * N))) := by ring

/-- The series of the kernel converges at every `u`. On the route: `xiKernel` is its sum, not a default value. -/
theorem xiKernelTerm_summable (u : ℝ) : Summable fun n : ℕ => xiKernelTerm n u := by
  have h0 : Summable fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-Real.pi * n) :=
    Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos
  have h1 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi * ((n : ℝ) + 1))) := by
    refine ((summable_nat_add_iff 1).mpr h0).congr fun n => ?_
    push_cast
    ring_nf
  exact Summable.of_norm_bounded (h1.mul_left _) fun n => by
    rw [Real.norm_eq_abs]
    exact xiKernelTerm_abs_le n u

/-- The constant `Σ_n (n+1)⁴ e^{−πn}` of the kernel's decay bound. -/
noncomputable def xiKernelConst : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi * (n : ℝ)))

theorem xiKernelConst_summable : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi * (n : ℝ))) := by
  have h0 : Summable fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-Real.pi * n) :=
    Real.summable_pow_mul_exp_neg_nat_mul 4 Real.pi_pos
  have h1 : Summable fun n : ℕ => ((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi * ((n : ℝ) + 1))) := by
    refine ((summable_nat_add_iff 1).mpr h0).congr fun n => ?_
    push_cast
    ring_nf
  refine (h1.mul_left (Real.exp Real.pi)).congr fun n => ?_
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  ring

/-- Each term of the kernel carries the factor `e^{−π e^{2|u|}}`:
`|term_n(u)| ≤ 2 (2π² e^{9|u|/2} + 3π e^{5|u|/2}) e^{−π e^{2|u|}} · (n+1)⁴ e^{−πn}`. -/
theorem xiKernelTerm_abs_le_decay (n : ℕ) (u : ℝ) :
    |xiKernelTerm n u| ≤ 2 * (2 * Real.pi ^ 2 * Real.exp (9 * |u| / 2) + 3 * Real.pi * Real.exp (5 * |u| / 2))
      * Real.exp (-(Real.pi * Real.exp (2 * |u|))) * (((n : ℝ) + 1) ^ 4 * Real.exp (-(Real.pi * (n : ℝ)))) := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; linarith
  set A : ℝ := 2 * Real.pi ^ 2 * Real.exp (9 * |u| / 2) with hA
  set B : ℝ := 3 * Real.pi * Real.exp (5 * |u| / 2) with hB
  set t : ℝ := Real.exp (2 * |u|) with ht
  have hApos : 0 < A := by rw [hA]; positivity
  have hBpos : 0 < B := by rw [hB]; positivity
  have ht1 : (1 : ℝ) ≤ t := Real.one_le_exp (by positivity)
  have hN24 : N ^ 2 ≤ N ^ 4 := by
    have h1 : (1 : ℝ) ≤ N ^ 2 := by nlinarith
    nlinarith [sq_nonneg N]
  have hE : Real.exp (-(Real.pi * N ^ 2 * t)) ≤ Real.exp (-(Real.pi * t)) * Real.exp (-(Real.pi * (n : ℝ))) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h2 : t + (n : ℝ) ≤ N ^ 2 * t := by
      have h3 : (n : ℝ) ≤ (N ^ 2 - 1) * t := by
        have h4 : (n : ℝ) ≤ N ^ 2 - 1 := by rw [hN]; nlinarith
        have h5 : N ^ 2 - 1 ≤ (N ^ 2 - 1) * t := le_mul_of_one_le_right (by nlinarith) ht1
        linarith
      nlinarith
    have h6 : Real.pi * (t + (n : ℝ)) ≤ Real.pi * (N ^ 2 * t) := mul_le_mul_of_nonneg_left h2 Real.pi_pos.le
    nlinarith [h6]
  have hterm : xiKernelTerm n u = 2 * (A * N ^ 4 - B * N ^ 2) * Real.exp (-(Real.pi * N ^ 2 * t)) := by
    unfold xiKernelTerm
    rw [hA, hB, hN, ht]
    ring
  have habs : |A * N ^ 4 - B * N ^ 2| ≤ (A + B) * N ^ 4 := by
    have ha : 0 ≤ A * N ^ 4 := by positivity
    have hb : 0 ≤ B * N ^ 2 := by positivity
    have hb' : B * N ^ 2 ≤ B * N ^ 4 := mul_le_mul_of_nonneg_left hN24 hBpos.le
    rw [abs_le]
    constructor <;> nlinarith
  rw [hterm, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc 2 * |A * N ^ 4 - B * N ^ 2| * Real.exp (-(Real.pi * N ^ 2 * t))
      ≤ 2 * ((A + B) * N ^ 4) * (Real.exp (-(Real.pi * t)) * Real.exp (-(Real.pi * (n : ℝ)))) := by
        apply mul_le_mul (by linarith [habs]) hE (Real.exp_pos _).le (by positivity)
    _ = 2 * (A + B) * Real.exp (-(Real.pi * t)) * (N ^ 4 * Real.exp (-(Real.pi * (n : ℝ)))) := by ring

/-- **The kernel decays doubly exponentially**:
`|Φ(u)| ≤ 2 (2π² e^{9|u|/2} + 3π e^{5|u|/2}) e^{−π e^{2|u|}} · Σ_n (n+1)⁴ e^{−πn}`. On the route: every exponential moment
of the kernel is finite, and a cut of it at level `X` leaves a tail of that size at the cut. -/
theorem xiKernel_abs_le (u : ℝ) :
    |xiKernel u| ≤ 2 * (2 * Real.pi ^ 2 * Real.exp (9 * |u| / 2) + 3 * Real.pi * Real.exp (5 * |u| / 2))
      * Real.exp (-(Real.pi * Real.exp (2 * |u|))) * xiKernelConst := by
  have hs := (xiKernelConst_summable.mul_left
    (2 * (2 * Real.pi ^ 2 * Real.exp (9 * |u| / 2) + 3 * Real.pi * Real.exp (5 * |u| / 2))
      * Real.exp (-(Real.pi * Real.exp (2 * |u|))))).hasSum
  have h := tsum_of_norm_bounded hs fun n => by
    rw [Real.norm_eq_abs]
    exact xiKernelTerm_abs_le_decay n u
  rw [Real.norm_eq_abs, tsum_mul_left] at h
  exact h

/-- The transform of the kernel is `ξ`: `∫ Φ(u) e^{zu} du = ξ(½ + z)` for every complex `z` (Riemann). On the route:
it makes the kernel's transform vanish at every zero of `ξ`, which is why the kernel pairs to zero with windows. -/
def KernelTransform : Prop :=
  ∀ z : ℂ, ∫ u : ℝ, (xiKernel u : ℂ) * Complex.exp (z * (u : ℂ)) = RH.Thesis.Xi.xi (1 / 2 + z)

/-- The kernel of `ξ` is a null vector of the whole-line form: `B_∞(Φ, h) = 0` for every window `h` of every level. On
the route: the statement behind the nearly null windows of the overlap doors. -/
def KernelNull : Prop :=
  ∀ (y : ℝ) (h : ℝ → ℝ), 1 < y → IsWindow y h → weilBInf xiKernel h = 0

/-! ### The kernel is the record's Pólya kernel; its transform -/

/-- The kernel is twice the record's Pólya kernel at `|u|`. On the route: it carries the sealed results on
`RH.Thesis.Polya.Phi` to the kernel. -/
theorem xiKernel_eq_two_mul_Phi_abs (u : ℝ) : xiKernel u = 2 * RH.Thesis.Polya.Phi |u| := by
  set P : ℕ → ℝ := fun n => (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * |u| / 2)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * |u| / 2))
        * Real.exp (-(Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * |u|))) with hP
  have hterm : ∀ n : ℕ, xiKernelTerm n u = 2 * P (n + 1) := fun n => by
    simp only [hP, xiKernelTerm]
    push_cast
    ring
  have hs1 : Summable fun n : ℕ => P (n + 1) := by
    have h := (xiKernelTerm_summable u).mul_left (1 / 2)
    refine h.congr fun n => ?_
    rw [hterm]; ring
  have hs : Summable P := (summable_nat_add_iff 1).mp hs1
  have h0 : P 0 = 0 := by simp [hP]
  have hPhi : RH.Thesis.Polya.Phi |u| = ∑' n : ℕ, P n := rfl
  rw [hPhi, hs.tsum_eq_zero_add, h0, zero_add, ← tsum_mul_left]
  show (∑' n : ℕ, xiKernelTerm n u) = _
  exact tsum_congr hterm

/-- The kernel is twice the record's Pólya kernel, by the sealed evenness of the latter. -/
theorem xiKernel_eq_two_mul_Phi (u : ℝ) : xiKernel u = 2 * RH.Thesis.Polya.Phi u := by
  rw [xiKernel_eq_two_mul_Phi_abs]
  rcases abs_choice u with h | h
  · rw [h]
  · rw [h, RH.Thesis.Polya.HZero.polya_even]

theorem xiKernel_measurable : Measurable xiKernel := by
  have h : xiKernel = fun u => 2 * RH.Thesis.Polya.Phi u := funext xiKernel_eq_two_mul_Phi
  rw [h]
  exact RH.Thesis.Polya.Phi_measurable.const_mul 2

/-- A bound for the kernel on the whole line: `|Φ(u)| ≤ C e^{9|u|/2 − π e^{2|u|}}`. -/
theorem xiKernel_abs_le_dexp : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ,
    |xiKernel u| ≤ C * Real.exp (9 / 2 * |u| - Real.pi * Real.exp (2 * |u|)) := by
  obtain ⟨C, hC0, hC⟩ := RH.Thesis.Polya.Phi_bound
  refine ⟨2 * C, by positivity, fun u => ?_⟩
  rw [xiKernel_eq_two_mul_Phi_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
  have h := hC |u| (abs_nonneg u)
  have e : (9 : ℝ) / 2 * |u| = 9 * |u| / 2 := by ring
  rw [e]
  linarith

/-- `e^{L|u| − π e^{2|u|}}` is integrable on the line, for every `L`. -/
theorem integrable_dexp_abs (L : ℝ) :
    Integrable fun u : ℝ => Real.exp (L * |u| - Real.pi * Real.exp (2 * |u|)) := by
  have h0 : IntegrableOn (fun u : ℝ => Real.exp (L * |u| - Real.pi * Real.exp (2 * |u|))) (Ioi 0) := by
    refine (RH.Thesis.Polya.integrableOn_gauss_dexp 0 L).congr_fun (fun u hu => ?_) measurableSet_Ioi
    have hu' : |u| = u := abs_of_pos hu
    show Real.exp (0 * u ^ 2 + L * u - Real.pi * Real.exp (2 * u))
      = Real.exp (L * |u| - Real.pi * Real.exp (2 * |u|))
    rw [hu']; congr 1; ring
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (L * |u| - Real.pi * Real.exp (2 * |u|))) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h0
  have h := h1.union h0
  rwa [Iic_union_Ioi, integrableOn_univ] at h

/-- The kernel against `e^{c|u|}` is integrable, for every real `c`. -/
theorem xiKernel_integrable_mul_exp_abs (c : ℝ) :
    Integrable fun u : ℝ => xiKernel u * Real.exp (c * |u|) := by
  obtain ⟨C, hC0, hC⟩ := xiKernel_abs_le_dexp
  refine Integrable.mono' ((integrable_dexp_abs (9 / 2 + c)).const_mul C) ?_ ?_
  · exact (xiKernel_measurable.mul
      (by fun_prop : Continuous fun u : ℝ => Real.exp (c * |u|)).measurable).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |xiKernel u| * Real.exp (c * |u|)
        ≤ (C * Real.exp (9 / 2 * |u| - Real.pi * Real.exp (2 * |u|))) * Real.exp (c * |u|) :=
          mul_le_mul_of_nonneg_right (hC u) (Real.exp_pos _).le
      _ = C * Real.exp ((9 / 2 + c) * |u| - Real.pi * Real.exp (2 * |u|)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- The kernel against `e^{zu}` is integrable, for every complex `z`. -/
theorem xiKernel_integrable_cexp (z : ℂ) :
    Integrable fun u : ℝ => (xiKernel u : ℂ) * Complex.exp (z * (u : ℂ)) := by
  obtain ⟨C, hC0, hC⟩ := xiKernel_abs_le_dexp
  refine Integrable.mono' ((integrable_dexp_abs (9 / 2 + ‖z‖)).const_mul C) ?_ ?_
  · have hm := xiKernel_measurable
    exact (by fun_prop :
      Measurable fun u : ℝ => (xiKernel u : ℂ) * Complex.exp (z * (u : ℂ))).aestronglyMeasurable
  · refine Eventually.of_forall fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have h1 : (z * (u : ℂ)).re ≤ ‖z‖ * |u| := by
      calc (z * (u : ℂ)).re ≤ ‖z * (u : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖ * |u| := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |xiKernel u| * Real.exp ((z * (u : ℂ)).re)
        ≤ (C * Real.exp (9 / 2 * |u| - Real.pi * Real.exp (2 * |u|))) * Real.exp (‖z‖ * |u|) :=
          mul_le_mul (hC u) (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le
            (mul_nonneg hC0 (Real.exp_pos _).le)
      _ = C * Real.exp ((9 / 2 + ‖z‖) * |u| - Real.pi * Real.exp (2 * |u|)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- **Riemann's formula for the kernel.** `∫ Φ(u) e^{zu} du = ξ(½ + z)` for every complex `z`: the two half-lines
of the integral are the sealed cosine transform `RH.Thesis.Polya.H_zero` at `−iz`. On the route: the kernel's
transform vanishes at the zeros of `ξ`. -/
theorem kernelTransform : KernelTransform := by
  intro z
  set f : ℝ → ℂ := fun u => (xiKernel u : ℂ) * Complex.exp (z * (u : ℂ)) with hf
  have hint : Integrable f := xiKernel_integrable_cexp z
  have hsplit : ∫ u, f u = (∫ u in Iic (0 : ℝ), f u) + ∫ u in Ioi (0 : ℝ), f u :=
    (intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn).symm
  have hneg : ∫ u in Iic (0 : ℝ), f u = ∫ u in Ioi (0 : ℝ), f (-u) := by
    have h := integral_comp_neg_Ioi (0 : ℝ) f
    rw [neg_zero] at h
    exact h.symm
  have hintneg : IntegrableOn (fun u => f (-u)) (Ioi 0) := hint.comp_neg.integrableOn
  have hpt : ∀ u : ℝ, f (-u) + f u =
      4 * (((Real.exp (0 * u ^ 2) * RH.Thesis.Polya.Phi u : ℝ) : ℂ)
        * Complex.cos (-Complex.I * z * (u : ℂ))) := by
    intro u
    have e1 : -Complex.I * z * (u : ℂ) * Complex.I = z * (u : ℂ) := by
      linear_combination (-(z * (u : ℂ))) * Complex.I_sq
    have e2 : -(-Complex.I * z * (u : ℂ)) * Complex.I = -(z * (u : ℂ)) := by
      linear_combination (z * (u : ℂ)) * Complex.I_sq
    have e3 : z * ((-u : ℝ) : ℂ) = -(z * (u : ℂ)) := by push_cast; ring
    simp only [hf]
    rw [xiKernel_even u, xiKernel_eq_two_mul_Phi u, Complex.cos, e1, e2, e3]
    simp only [zero_mul, Real.exp_zero, one_mul]
    push_cast
    ring
  have hH := RH.Thesis.Polya.H_zero (-Complex.I * z)
  have hx : RH.Thesis.Polya.xiLine (-Complex.I * z) = RH.Thesis.Xi.xi (1 / 2 + z) := by
    have e : -Complex.I * z * Complex.I = z := by linear_combination (-z) * Complex.I_sq
    unfold RH.Thesis.Polya.xiLine
    rw [e]
  have hHdef : RH.Thesis.Polya.H 0 (-Complex.I * z) = ∫ u in Ioi (0 : ℝ),
      ((Real.exp (0 * u ^ 2) * RH.Thesis.Polya.Phi u : ℝ) : ℂ)
        * Complex.cos (-Complex.I * z * (u : ℂ)) := rfl
  rw [hsplit, hneg, ← integral_add hintneg hint.integrableOn]
  simp_rw [hpt]
  rw [integral_const_mul, ← hHdef, hH, hx]
  ring

/-- The kernel's transform vanishes at every zero of `ξ`: `∫ Φ(u) e^{(ρ − ½)u} du = 0` when `ξ(ρ) = 0`. On the
route: the zero side of the explicit formula for the kernel is zero term by term. -/
theorem kernelTransform_eq_zero {ρ : ℂ} (hρ : RH.Thesis.Xi.xi ρ = 0) :
    ∫ u : ℝ, (xiKernel u : ℂ) * Complex.exp ((ρ - 1 / 2) * (u : ℂ)) = 0 := by
  have h := kernelTransform (ρ - 1 / 2)
  have e : (1 : ℂ) / 2 + (ρ - 1 / 2) = ρ := by ring
  rw [e, hρ] at h
  exact h

end RH.Connections.NullWindow

#print axioms RH.Connections.NullWindow.lowerAt_mono
#print axioms RH.Connections.NullWindow.weilForm_nonneg_of_lowerAt_tendsto
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_lowerAt_tendsto
#print axioms RH.Connections.NullWindow.weilB_self
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_localised_limit
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_localised_ground_states
#print axioms RH.Connections.NullWindow.riemannHypothesis_iff_lowerAt_tendsto
#print axioms RH.Connections.NullWindow.crossAutocorr_eq_zero_of_support
#print axioms RH.Connections.NullWindow.comb_term_eq_zero
#print axioms RH.Connections.NullWindow.weilBInf_eq_weilB
#print axioms RH.Connections.NullWindow.groundState_wholeLine
#print axioms RH.Connections.NullWindow.weilBInf_comm
#print axioms RH.Connections.NullWindow.groundState_pairing
#print axioms RH.Connections.NullWindow.eigen_orthogonal
#print axioms RH.Connections.NullWindow.eigenvalue_eq_zero_of_null
#print axioms RH.Connections.NullWindow.wholeLineUniqueness_of_nullWitness
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_overlap
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_nearNull_overlap
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_overlap_rate
#print axioms RH.Connections.NullWindow.riemannHypothesis_of_nearNull_overlap_rate
#print axioms RH.Connections.NullWindow.xiKernel_even
#print axioms RH.Connections.NullWindow.xiKernelTerm_abs_le
#print axioms RH.Connections.NullWindow.xiKernelTerm_summable
#print axioms RH.Connections.NullWindow.xiKernelConst_summable
#print axioms RH.Connections.NullWindow.xiKernelTerm_abs_le_decay
#print axioms RH.Connections.NullWindow.xiKernel_abs_le
#print axioms RH.Connections.NullWindow.xiKernel_eq_two_mul_Phi_abs
#print axioms RH.Connections.NullWindow.xiKernel_eq_two_mul_Phi
#print axioms RH.Connections.NullWindow.xiKernel_measurable
#print axioms RH.Connections.NullWindow.xiKernel_abs_le_dexp
#print axioms RH.Connections.NullWindow.integrable_dexp_abs
#print axioms RH.Connections.NullWindow.xiKernel_integrable_mul_exp_abs
#print axioms RH.Connections.NullWindow.xiKernel_integrable_cexp
#print axioms RH.Connections.NullWindow.kernelTransform
#print axioms RH.Connections.NullWindow.kernelTransform_eq_zero
