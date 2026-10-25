import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import RiemannHypothesis.Zeros

/-!
# The truncated Weil form and the Stability Lemma

The window form `W_x(g)` of the explicit formula, term by term, and the one
open statement of the stability route:

* `IsWindow` — even smooth test functions supported in `[−(log x)/2, (log x)/2]`;
* the ingredients `poleMoment`, `cosTransform`, `autocorr`, `archKernel`,
  `primeComb` — all built from Mathlib's own objects (`Complex.digamma`,
  `ArithmeticFunction.vonMangoldt`, the Lebesgue integral);
* `weilForm` — `W_x(g) = 2M₀² + (1/π)∫ ĝ² k − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`;
* `StabilityHypothesis` — `W_x ⪰ 0` on all windows and levels: the ONE open
  joint, carried as a `Prop` (never an axiom);
* `weil_criterion_windows` — the cited classical step (Weil 1952, restricted to
  even compactly supported windows; sufficient by Paley–Wiener density);
* `vacuum_stability_implies_rh` — Stability ⟹ RH;
* `stability_of_norm_identity` / `stability_of_sq_representation` — any
  norm-square representation of `W_x` closes Stability (squares are not
  negative).

## Physical reading (the disguise map)

`weilForm` is **the vacuum energy of a window**, and `StabilityHypothesis` is
**vacuum stability**: no window can extract more from the primes than the
pole and the arch pay in. Term by term:

* `2·poleMoment²` — **the perfect square** (receipts 75/92): the pole term is
  `+(√2·M₀)²`, one paid photon square, rank-one exactly on the critical line;
  in the odd sector the same pole pays `−2M₀²`. The parity split is the
  mechanism's part 1.
* `archKernel` — the Riemann–Siegel density `2θ′`; **a thermal kernel in
  disguise** (its partial-fraction form is a Matsubara tower, receipt 91).
* `primeComb` — the matter extraction; the per-place weight `n^{−1/2}` is
  **minimal exactly at σ = ½** (kernel-checked per place in 428,
  `BackwardChain.comb_weight_eq_iff`) — criticality per prime, the Ward
  protection of the σ-line (428: `WardSigmaWeld`).
* `autocorr_eq_zero_of_window` — the comb's cutoff `n ≤ x` is forced by the
  window's own support: **adversary and probe are built from the same
  integers** (the δ-cell mechanism).

Provenance: `lean_rh_v428/ClassicalRH/Confluence/StabilityTheorem.lean`,
ported 2026-07-03 with the PoleParity cross-link dropped (not load-bearing).
Statements are meaning-fixed by the ledger (`proof.md`, "THE STABILITY
THEOREM, WRITTEN ONCE", 2026-07-02).
Audit: `Λ`, `digamma`, bump windows, integrals — Mathlib; no sphere-packing
overlap for the form itself (the packing analogue of this statement is the
Cohn–Elkies LP bound, structurally parallel, not substitutable).
-/

namespace RiemannHypothesis

open MeasureTheory
open scoped ArithmeticFunction

/-! ## The window class -/

/-- A **window at level x**: an even smooth test function supported in
`[−(log x)/2, (log x)/2]`, in the centered log coordinate `w` (`u = √x·e^w`). -/
structure IsWindow (x : ℝ) (g : ℝ → ℝ) : Prop where
  /-- smooth — the archimedean integrand is then genuinely integrable -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  /-- even under `w ↦ −w` -/
  even : ∀ w, g (-w) = g w
  /-- supported in `[−(log x)/2, (log x)/2]` -/
  support : ∀ w, Real.log x / 2 < |w| → g w = 0

/-! ## The Weil-form ingredients -/

/-- `M₀(g) = ∫ g(w) e^{−w/2} dw` — the pole moment (the zero-energy leg of
`−d²/dw² + ¼`). -/
noncomputable def poleMoment (g : ℝ → ℝ) : ℝ := ∫ w, g w * Real.exp (-w / 2)

/-- `ĝ(τ) = ∫ g(w) cos(τw) dw` — the Fourier transform of an even real window. -/
noncomputable def cosTransform (g : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ w, g w * Real.cos (τ * w)

/-- `A_g(t) = ∫ g(w) g(w+t) dw` — the autocorrelation. -/
noncomputable def autocorr (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, g w * g (w + t)

/-- `k(τ) = Re ψ(¼ + iτ/2) − ln π` — the archimedean kernel, from Mathlib's
`Complex.digamma`. -/
noncomputable def archKernel (τ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

/-- The prime comb `Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`. -/
noncomputable def primeComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- **The truncated Weil form**
`W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ ĝ(τ)² k(τ) dτ − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`. -/
noncomputable def weilForm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
    - 2 * primeComb x g
-- NOTE (2026-07-03 audit): the parentheses around the integral are load-bearing.
-- `∫ τ in s, …` notation extends to the end of the expression, so without them
-- the comb term parses INSIDE the τ-integral — a silent divergence from the
-- ledger formula. Found by the homogeneity proof `weilForm_smul` (Target.lean);
-- 428's `StabilityTheorem.weilForm` carries the same defect (flagged, not yet
-- fixed there).

/-! ## The Stability Lemma and the conditional theorem -/

/-- **THE STABILITY LEMMA** (the one open statement): `W_x ⪰ 0` for every
window level and every window. This `Prop` is the entire open mathematics of
the stability route, carried as a hypothesis, never as an axiom. -/
def StabilityHypothesis : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

/-- **Weil's criterion on windows (cite — Weil 1952).** Nonnegativity of the
truncated Weil form on every even compactly supported window at every level
`x > 1` implies every nontrivial zero of ζ lies on `Re s = ½`. The window
class is sufficient by Paley–Wiener density; the odd sector is carried by the
exact parity split of the pole term. -/
axiom weil_criterion_windows :
    StabilityHypothesis → ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2

/-- **Vacuum Stability ⟹ RH.** `#print axioms` shows exactly one project
axiom (`weil_criterion_windows`, the cited Weil-1952 step) plus the standard
trio; the open mathematics is the hypothesis, not an axiom. -/
theorem vacuum_stability_implies_rh (hstab : StabilityHypothesis) :
    ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  weil_criterion_windows hstab

/-! ## The closing shape: squares are not negative -/

/-- If some map `T` into a seminormed group represents the Weil form as
`W_x(g) = ‖T x g‖²` on windows, Stability follows — positivity by construction. -/
theorem stability_of_norm_identity {H : Type*} [SeminormedAddGroup H]
    (T : ℝ → (ℝ → ℝ) → H)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖T x g‖ ^ 2) :
    StabilityHypothesis := by
  intro x hx g hg
  rw [h x hx g hg]
  exact sq_nonneg _

/-- A pointwise square representation of the Weil form on windows closes
Stability. -/
theorem stability_of_sq_representation
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ r : ℝ, weilForm x g = r ^ 2) :
    StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨r, hr⟩ := h x hx g hg
  rw [hr]
  exact sq_nonneg r

/-! ## Window calculus -/

/-- The autocorrelation is even in `t` (translation invariance of Lebesgue
measure). -/
theorem autocorr_neg (g : ℝ → ℝ) (t : ℝ) : autocorr g (-t) = autocorr g t := by
  unfold autocorr
  have h := MeasureTheory.integral_sub_right_eq_self
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun y => g y * g (y + t)) t
  simp only [sub_add_cancel] at h
  rw [← h]
  congr 1
  ext w
  rw [sub_eq_add_neg, mul_comm]

/-- **Window support law**: autocorrelations of a level-x window vanish beyond
`log x` — the comb's cutoff `n ≤ x` is forced by the window itself. -/
theorem autocorr_eq_zero_of_window (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ)
    (hg : IsWindow x g) (t : ℝ) (ht : Real.log x < |t|) : autocorr g t = 0 := by
  unfold autocorr
  have key : (fun w => g w * g (w + t)) = fun _ => (0 : ℝ) := by
    funext w
    by_cases h : Real.log x / 2 < |w|
    · rw [hg.support w h]
      ring
    · push_neg at h
      have h2 : Real.log x / 2 < |w + t| := by
        have h1 := abs_sub_abs_le_abs_sub t (w + t)
        have e1 : t - (w + t) = -w := by ring
        rw [e1, abs_neg] at h1
        linarith
      rw [hg.support (w + t) h2]
      ring
  rw [key]
  simp

/-- The window class is inhabited at every level `x > 1` (non-vacuity of
`StabilityHypothesis`): a smooth even bump supported well inside the box. -/
theorem exists_window (x : ℝ) (hx : 1 < x) : ∃ g : ℝ → ℝ, IsWindow x g := by
  have hL : 0 < Real.log x := Real.log_pos hx
  have hrin : (0 : ℝ) < Real.log x / 8 := by linarith
  have hlt : Real.log x / 8 < Real.log x / 4 := by linarith
  set f : ContDiffBump (0 : ℝ) := ⟨Real.log x / 8, Real.log x / 4, hrin, hlt⟩ with hf
  refine ⟨f, ⟨f.contDiff, f.neg, ?_⟩⟩
  intro w hw
  refine f.zero_of_le_dist ?_
  show Real.log x / 4 ≤ dist w (0 : ℝ)
  rw [Real.dist_eq, sub_zero]
  linarith

end RiemannHypothesis
