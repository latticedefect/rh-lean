import Vendor.Whole.Nov17.LocalisedLimit
import Vendor.Whole.Nov17.KernelLimit
import Vendor.Whole.Nov17.KernelCut
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero

/-!
# HodgeKernel: the Weil form as the pole-free form with the kernel of `ξ` removed (skeleton, with named `sorry`)

Tom, 2026-11-21, on our Connes–van Suijlekom route: "you should be connecting and solving not redoing it", "you can use
seal or intake peices", "make skelton with sorries and let he agent fill it".

The connection. The pole term of the whole-line form `weilBInf` is `2 M₀(g) M₀(h)`, of rank one, and the kernel `Φ` of
`ξ` (`xiKernel`) is a null vector of the whole-line form (`kernelNull`, sealed). With `H₀` the whole-line form without its
pole term and `M₀(Φ) = ξ(0) = ½`:

* `poleMoment_eq_neg_H0`: `M₀(h) = −H₀(Φ, h)` for every window `h`: the pole moment of a window is minus the pole-free
  form of the window against the kernel of `ξ`;
* `weilForm_eq_H0`: `weilForm x g = H₀(g, g) + 2 H₀(Φ, g)²`;
* `HodgeIndex`, `hodgeIndex_iff_stability`: with `H₀(Φ, Φ) = −½`, Weil positivity is the reversed Cauchy–Schwarz
  inequality `H₀(g, g) H₀(Φ, Φ) ≤ H₀(Φ, g)²`: the pole-free form has one negative direction, the kernel;
* `bottom_mul_overlap`: for a ground state `θ` with bottom `m`, `m ∫ θ h = H₀(h, θ) + 2 M₀(h) M₀(θ)`;
* the form relative to the kernel (`relPrime`, `relArch`, `weilForm_eq_rel`): for `f = g/Φ` the prime and archimedean
  parts are jump energies of `f` with weights `Φ(u)Φ(v)`, and the pole part is `2M₀(g)² − ∫ g² e^{−u/2}/Φ`.

Nodes proved by `sorry` (each a statement to be filled from the record, sealed or intake):
`poleMoment_xiKernel` (N1), `H0_kernel_self` (N3), `rel_null` (N5), `crossAutocorr_rel` (N6), `relArch_nonneg` (N7),
`weilBInf_split_rel` (N8). Filled: `weilForm_eq_weilBInf` (N2), `riemannHypothesis_of_stability` (N4).

On the proof path: the open input of the route is that the ground states keep an overlap with the kernel
(`RH.OverlapGap`, `[OPEN OVERLAP-Φ]`); here the same kernel is the distinguished vector of the form itself.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HodgeKernel

open MeasureTheory Set Filter Topology RH.Thesis RH.Thesis.Transfer RH.Connections.NullWindow
open scoped ArithmeticFunction

/-- The whole-line form without its pole term: `H₀(g, h) = B_∞(g, h) − 2 M₀(g) M₀(h)`, the archimedean pairing minus the
comb over every `n`. On the proof path it is the photon-free form whose one negative direction is the kernel of `ξ`. -/
def H0 (g h : ℝ → ℝ) : ℝ := weilBInf g h - 2 * poleMoment g * poleMoment h

/-- `H₀` is symmetric. -/
theorem H0_comm (g h : ℝ → ℝ) : H0 g h = H0 h g := by
  unfold H0
  rw [weilBInf_comm]
  ring

/-- **N1.** The pole moment of the kernel of `ξ` is `ξ(0) = ½`: `∫ Φ(u) e^{−u/2} du = ½`. From the sealed
`kernelTransform` at `z = −½` and the value `ξ(0) = ½`. On the proof path it normalises the kernel as the distinguished
vector. -/
theorem poleMoment_xiKernel : poleMoment xiKernel = 1 / 2 := sorry

/-- **(a)** The pole moment of a window is minus the pole-free form of the window against the kernel of `ξ`. On the
proof path it replaces the pole term by a pairing with the kernel. -/
theorem poleMoment_eq_neg_H0 {y : ℝ} {h : ℝ → ℝ} (hy : 1 < y) (hh : IsWindow y h) :
    poleMoment h = -H0 xiKernel h := by
  have h0 := kernelNull y h hy hh
  unfold H0
  rw [h0, poleMoment_xiKernel]
  ring

/-- The photon-free windows are the windows `H₀`-orthogonal to the kernel of `ξ`. -/
theorem photonFree_iff_orth {y : ℝ} {h : ℝ → ℝ} (hy : 1 < y) (hh : IsWindow y h) :
    poleMoment h = 0 ↔ H0 xiKernel h = 0 := by
  rw [poleMoment_eq_neg_H0 hy hh]
  exact neg_eq_zero

/-- **(b), polarised.** On windows the whole-line form is the pole-free form plus twice the product of the pairings
with the kernel. -/
theorem weilBInf_eq_H0_add {y y' : ℝ} {g h : ℝ → ℝ} (hy : 1 < y) (hg : IsWindow y g) (hy' : 1 < y')
    (hh : IsWindow y' h) : weilBInf g h = H0 g h + 2 * H0 xiKernel g * H0 xiKernel h := by
  have e1 := poleMoment_eq_neg_H0 hy hg
  have e2 := poleMoment_eq_neg_H0 hy' hh
  have e3 : weilBInf g h = H0 g h + 2 * poleMoment g * poleMoment h := by unfold H0; ring
  rw [e3, e1, e2]
  ring

/-- **N2.** On a window of level `x` the form of the level is the whole-line form. From the sealed `weilBInf_eq_weilB`
(a window vanishes outside `[−(log x)/2, (log x)/2]`) and `weilB_self`. -/
theorem weilForm_eq_weilBInf {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilForm x g = weilBInf g g := by
  rw [weilBInf_eq_weilB hx le_rfl hg.support hg.support, weilB_self]

/-- **(b)** The Weil form of a window is its pole-free form plus twice the square of its pairing with the kernel. -/
theorem weilForm_eq_H0 {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilForm x g = H0 g g + 2 * H0 xiKernel g ^ 2 := by
  rw [weilForm_eq_weilBInf hx hg, weilBInf_eq_H0_add hx hg hx hg]
  ring

/-- **N3.** The kernel is a negative vector of the pole-free form: `H₀(Φ, Φ) = −½`. The kernel is not a window; this
is `B_∞(Φ, Φ) = 0` (through the cuts `xiCut`, sealed `weilBInf_xiCut_tendsto_zero`, `weilBInf_xiCut_tendsto`) with
`M₀(Φ) = ½`. -/
theorem H0_kernel_self : H0 xiKernel xiKernel = -(1 / 2) := sorry

/-- **The index statement**: on windows the pole-free form satisfies the reversed Cauchy–Schwarz inequality against the
kernel of `ξ`, `H₀(g, g) H₀(Φ, Φ) ≤ H₀(Φ, g)²`. On the proof path it says the pole-free form has exactly one negative
direction. -/
def HodgeIndex : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → H0 g g * H0 xiKernel xiKernel ≤ H0 xiKernel g ^ 2

/-- **(c)** The index statement is Weil positivity at every level. -/
theorem hodgeIndex_iff_stability : HodgeIndex ↔ StabilityHypothesis := by
  constructor
  · intro H x hx g hg
    have h := H x hx g hg
    rw [H0_kernel_self] at h
    rw [weilForm_eq_H0 hx hg]
    linarith
  · intro S x hx g hg
    have h := S x hx g hg
    rw [weilForm_eq_H0 hx hg] at h
    rw [H0_kernel_self]
    linarith

/-- **N4.** Weil positivity at every level gives Mathlib's `RiemannHypothesis` (the sealed `stability_iff_rh` and
`riemann_hypothesis_of_zeta_ne_zero`; the proof is the last lines of `RH.ThermalChessboard.riemannHypothesis_of_rungs`,
intake). -/
theorem riemannHypothesis_of_stability (h : StabilityHypothesis) : _root_.RiemannHypothesis := by
  have hT : RH.Thesis.RiemannHypothesis := RH.Thesis.TheSwing.stability_iff_rh.mp h
  apply RH.riemann_hypothesis_of_zeta_ne_zero
  intro s hs hz
  by_cases h1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re h1 hz
  · have := hT s ⟨hz, by linarith, by linarith⟩
    linarith

/-- **Door.** The index statement gives `RiemannHypothesis`. -/
theorem riemannHypothesis_of_hodgeIndex (H : HodgeIndex) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_stability (hodgeIndex_iff_stability.mp H)

/-- **(f)** The eigen-equation of a ground state in the pole-free form: for a ground state `θ` of level `x` with bottom
`m` and a window `h` of a level `y ≤ x`, `m ∫ θ h = H₀(h, θ) + 2 M₀(h) M₀(θ)`. On the proof path it is the overlap
door's pairing with the pole term split off. -/
theorem bottom_mul_overlap {x m : ℝ} {θ : ℝ → ℝ} (hgs : IsGroundState x m θ) {y : ℝ} {h : ℝ → ℝ}
    (hy : 1 < y) (hyx : y ≤ x) (hh : IsWindow y h) :
    m * ∫ w, θ w * h w = H0 h θ + 2 * poleMoment h * poleMoment θ := by
  rw [groundState_pairing hgs hy hyx hh]
  unfold H0
  ring

/-- The same against the cut kernel: `m ∫ θ Φ_X = B_∞(Φ_X, θ)` for a cut inside the level. -/
theorem bottom_mul_cut_overlap {x m : ℝ} {θ : ℝ → ℝ} (hgs : IsGroundState x m θ) {X : ℝ} (hX : 0 ≤ X)
    (hXx : Real.exp (2 * (X + 1)) ≤ x) : m * ∫ w, θ w * xiCut X w = weilBInf (xiCut X) θ :=
  groundState_pairing hgs (by rw [Real.one_lt_exp_iff]; linarith) hXx (xiCut_isWindow hX)

/-! ## The form relative to the kernel: `f = g/Φ` -/

/-- `g²/Φ`, the function the kernel is paired with in the relative identity. -/
def sqOver (g : ℝ → ℝ) (u : ℝ) : ℝ := g u ^ 2 / xiKernel u

/-- **N5.** For a window `g` the kernel is null against `g²/Φ`: `B_∞(g²/Φ, Φ) = 0`. From `kernelNull` and
`weilBInf_comm`, once `g²/Φ` is a window of the level of `g` (`Φ` is positive, even and smooth: sealed
`xiKernel_contDiff`, `xiKernel_even`, and the positivity of the Pólya kernel `RH.Jensen.Phi_pos`). -/
theorem rel_null {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) : weilBInf (sqOver g) xiKernel = 0 := sorry

/-- The jump of `f = g/Φ` across the shift `t`, weighted by `Φ(u)Φ(u+t)`:
`∫ Φ(u) Φ(u+t) (g(u)/Φ(u) − g(u+t)/Φ(u+t))² du`. It is nonnegative where `Φ > 0`. -/
def relJump (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u, xiKernel u * xiKernel (u + t) * (g u / xiKernel u - g (u + t) / xiKernel (u + t)) ^ 2

/-- **N6.** The comb's shift term relative to the kernel:
`C_{g²/Φ, Φ}(t) + C_{Φ, g²/Φ}(t) − 2 C_{g, g}(t) = relJump g t` (expand the square; `Φ > 0`). -/
theorem crossAutocorr_rel {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) (t : ℝ) :
    RH.ConnectWeil.crossAutocorr (sqOver g) xiKernel t + RH.ConnectWeil.crossAutocorr xiKernel (sqOver g) t
      - 2 * RH.ConnectWeil.crossAutocorr g g t = relJump g t := sorry

/-- The primes' jump energy of `f = g/Φ` with weights `Φ(u)Φ(u + log n)`. -/
def relPrime (g : ℝ → ℝ) : ℝ :=
  ∑' n : ℕ, Λ n / Real.sqrt (n : ℝ) * relJump g (Real.log (n : ℝ))

/-- The archimedean part relative to the kernel:
`(1/π) ∫₀^∞ (ĝ² − \widehat{g²/Φ} · Φ̂) k`. -/
def relArch (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ),
    (cosTransform g τ ^ 2 - cosTransform (sqOver g) τ * cosTransform xiKernel τ) * archKernel τ

/-- **N7.** The archimedean part relative to the kernel is nonnegative: off the diagonal the archimedean kernel is a
negative jump kernel (the sealed `arch_eq_levy`: the archimedean term is `k(0)‖g‖²` plus the Lévy jump energy), so the
relative part is the Lévy jump energy of `f = g/Φ` with weights `Φ(u)Φ(v)`. -/
theorem relArch_nonneg {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) : 0 ≤ relArch g := sorry

/-- The pole part relative to the kernel: `2 M₀(g)² − ∫ g(u)² e^{−u/2}/Φ(u) du` (from `M₀(Φ) = ½`). -/
def relPole (g : ℝ → ℝ) : ℝ := 2 * poleMoment g ^ 2 - poleMoment (sqOver g)

/-- **N8.** `B_∞(g, g) − B_∞(g²/Φ, Φ) = relPole g + relArch g + relPrime g` for a window `g`: the three parts of
`weilBInf` taken term by term (the pole part with N1, the comb with N6 and the summability of both combs). -/
theorem weilBInf_split_rel {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilBInf g g - weilBInf (sqOver g) xiKernel = relPole g + relArch g + relPrime g := sorry

/-- **(d)** The Weil form relative to the kernel of `ξ`: for a window `g`,
`weilForm x g = 2 M₀(g)² − ∫ g² e^{−u/2}/Φ + relArch g + relPrime g`. -/
theorem weilForm_eq_rel {x : ℝ} {g : ℝ → ℝ} (hx : 1 < x) (hg : IsWindow x g) :
    weilForm x g = relPole g + relArch g + relPrime g := by
  rw [weilForm_eq_weilBInf hx hg, ← weilBInf_split_rel hx hg, rel_null hx hg, sub_zero]

/-- **The inequality RH becomes in this form**: for every window, the jump energies of `g/Φ` and the photon are at
least the weighted mass, `relArch g + relPrime g + 2 M₀(g)² ≥ ∫ g² e^{−u/2}/Φ`. -/
def RelPositive : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    poleMoment (sqOver g) ≤ relArch g + relPrime g + 2 * poleMoment g ^ 2

/-- The relative inequality is Weil positivity. -/
theorem relPositive_iff_stability : RelPositive ↔ StabilityHypothesis := by
  constructor
  · intro H x hx g hg
    have h := H x hx g hg
    rw [weilForm_eq_rel hx hg]
    unfold relPole
    linarith
  · intro S x hx g hg
    have h := S x hx g hg
    rw [weilForm_eq_rel hx hg] at h
    unfold relPole at h
    linarith

/-- **Door.** The relative inequality gives `RiemannHypothesis`. -/
theorem riemannHypothesis_of_relPositive (H : RelPositive) : _root_.RiemannHypothesis :=
  riemannHypothesis_of_stability (relPositive_iff_stability.mp H)

end RH.HodgeKernel
