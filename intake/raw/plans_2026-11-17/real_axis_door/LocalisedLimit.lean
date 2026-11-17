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
`RiemannHypothesis`. On the route: step 4 of the localisation argument, on the sealed `allLevels_iff_rh`. -/
theorem riemannHypothesis_of_lowerAt_tendsto (x : ℕ → ℝ) (hx : Tendsto x atTop atTop) (m : ℕ → ℝ)
    (hm : Tendsto m atTop (𝓝 0)) (hlow : ∀ k, LowerAt (x k) (m k)) : _root_.RiemannHypothesis :=
  RH.Connections.allLevels_iff_rh.mp fun n hn => fun g hg _ =>
    weilForm_nonneg_of_lowerAt_tendsto x hx m hm hlow
      (by have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith) hg

/-- Lower bounds tending to 0 at levels tending to infinity exist exactly when Mathlib's `RiemannHypothesis` holds. On
the route: the strength of step 4's input, on the sealed `stability_iff_rh` and `thesisRH_iff_rh`. -/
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
its bottom as eigenvalue. On the route: the start of step 2; the equation of a level is the whole-line equation on
the windows the level sees. -/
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

/-- **Step 2, stated.** Uniformly localised ground states at levels tending to infinity have a subsequence along which
the bottoms converge to the eigenvalue of a localised eigenfunction on the whole line. Not proved here. -/
def LocalisedCompactness : Prop :=
  ∀ (x : ℕ → ℝ) (m : ℕ → ℝ) (θ : ℕ → ℝ → ℝ), Tendsto x atTop atTop → (∀ k, 1 < x k) →
    (∀ k, IsGroundState (x k) (m k) (θ k)) → UniformlyLocalised θ →
    ∃ (φ : ℕ → ℕ) (mInf : ℝ) (p : ℝ → ℝ), StrictMono φ ∧ Tendsto (fun j => m (φ j)) atTop (𝓝 mInf) ∧
      IsLocalisedEigen mInf p

/-- **Step 3, stated.** A localised eigenfunction on the whole line has eigenvalue 0. Not proved here. -/
def WholeLineUniqueness : Prop := ∀ (m : ℝ) (p : ℝ → ℝ), IsLocalisedEigen m p → m = 0

/-- **Door.** Given step 3, lower bounds of the form at levels tending to infinity that converge to the eigenvalue of
a localised eigenfunction on the whole line give Mathlib's `RiemannHypothesis`. On the route: steps 3 and 4. -/
theorem riemannHypothesis_of_localised_limit (hU : WholeLineUniqueness) (x : ℕ → ℝ)
    (hx : Tendsto x atTop atTop) (m : ℕ → ℝ) (hlow : ∀ k, LowerAt (x k) (m k)) (mInf : ℝ)
    (hm : Tendsto m atTop (𝓝 mInf)) (p : ℝ → ℝ) (hp : IsLocalisedEigen mInf p) : _root_.RiemannHypothesis := by
  have h0 : mInf = 0 := hU mInf p hp
  rw [h0] at hm
  exact riemannHypothesis_of_lowerAt_tendsto x hx m hm hlow

/-- **Door.** Given steps 2 and 3, ground states at levels tending to infinity that are exponentially localised at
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

/-- **Step 3 from a null witness, stated.** Every localised eigenfunction `p` on the whole line has a partner `q` on
which `p`'s eigen-equation holds, which is null against `p`, and which is not orthogonal to `p`. Not proved here; by
hand `q` is a convolution of the kernel of `ξ`. -/
def NullWitness : Prop :=
  ∀ (m : ℝ) (p : ℝ → ℝ), IsLocalisedEigen m p →
    ∃ q : ℝ → ℝ, weilBInf p q = m * ∫ w, p w * q w ∧ weilBInf q p = 0 ∧ ∫ w, p w * q w ≠ 0

/-- Step 3 follows from the null witness. On the route: `WholeLineUniqueness` is orthogonality to a null vector. -/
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
