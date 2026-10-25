import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OAI.Thesis.ClassicalRH.Confluence.Transport
import OAI.Thesis.ClassicalRH.Confluence.PoleParity

/-!
# The Stability Theorem — Vacuum Stability ⟹ RH (the final theorem, stability route)

Ledger (`proof.md`, "THE STABILITY THEOREM, WRITTEN ONCE", 2026-07-02):

> **THEOREM (Vacuum Stability ⟹ RH).** For x > 1, L = log x, even g on [−L/2, L/2]:
> W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ |ĝ(τ)|² k(τ) dτ − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n),
> M₀ = ∫ g e^{−w/2}, k(τ) = Re ψ(¼ + iτ/2) − ln π, A_g(t) = ∫ g(w) g(w+t) dw.
> IF (Stability) W_x ⪰ 0 for every window and every even g, THEN all nontrivial zeros have
> Re s = ½. Proof: Weil 1952 + exact parity split [receipted] + Paley–Wiener density. ∎
> **STABILITY LEMMA (the one open statement): W_x ⪰ 0 for all x.**

This module formalizes exactly that statement:

* the Weil-form ingredients (`poleMoment`, `cosTransform`, `autocorr`, `archKernel`,
  `primeComb`) and the window form `weilForm` — the objects of scripts 74/76/90/91/95,
  with `k` built from Mathlib's own `Complex.digamma`;
* `StabilityHypothesis` — the Stability Lemma, the ONE open joint, stated as a `Prop`
  (NOT an axiom: it is the open statement, carried as the hypothesis of the theorem,
  exactly as the ledger writes it);
* `weil_criterion_windows` — the cite-grade closing step (Weil 1952 restricted to even
  compactly-supported windows, sufficient by Paley–Wiener density; the parity split is the
  receipted C3, `PoleParity`), following this tree's convention for cited classical
  theorems not yet in Mathlib (cf. `weil_positivity_implies_rh`, WickFunctionalEquation);
* `vacuum_stability_implies_rh` — **the final theorem**: Stability ⟹ every nontrivial
  zero has Re s = ½;
* `stability_of_norm_identity` / `stability_of_sq_representation` — THE WALL, NAMED ONCE,
  as a formal target: exhibiting `T` with `W_x(g) = ‖T_x g‖²` closes the Stability Lemma
  (positivity by construction — "squares are not negative"; the Weil function-field
  template). Kernel-checked now; constructing `T` is the open mathematics.

Every statement here is meaning-fixed by the ledger; proofs may be filled by grinders but
statements are not to be altered (Authority Rule). The two support lemmas
(`autocorr_neg`, `autocorr_eq_zero_of_window`) are filled and kernel-verified (standard
axioms only); the module is sorry-free.
-/

namespace ClassicalRH.Confluence.StabilityTheorem

open MeasureTheory
open scoped ArithmeticFunction

/-! ## §1. The window class -/

/-- A **window at level x**: an even test function supported in `[−L/2, L/2]`, `L = log x`
(the ledger's "even g on [−L/2, L/2]"; the truncated Weil form of scripts 74/76/90 lives on
exactly this class, in the centered log coordinate `w`, `u = √x · e^w`). The smooth window
class guarantees absolute convergence of the archimedean integral (no Bochner totalization). -/
structure IsWindow (x : ℝ) (g : ℝ → ℝ) : Prop where
  /-- smooth (the instruments use smooth bases; Paley–Wiener density runs on smooth windows —
  on this class the archimedean integrand is genuinely integrable, so the Bochner integral
  never totalizes) -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  /-- even under the Fricke reflection `w ↦ −w` (the even sector of C3/§6.6(i)) -/
  even : ∀ w, g (-w) = g w
  /-- supported in `[−(log x)/2, (log x)/2]` -/
  support : ∀ w, Real.log x / 2 < |w| → g w = 0

/-! ## §2. The Weil-form ingredients (ledger formula, term by term) -/

/-- `M₀(g) = ∫ g(w) e^{−w/2} dw` — the pole moment. The weight `e^{−w/2}` is the
zero-energy pole leg: `(−d²/dw² + ¼) e^{−w/2} = 0`, kernel-checked in
`ZeroEnergyBridge.zero_energy_pole_leg`. -/
noncomputable def poleMoment (g : ℝ → ℝ) : ℝ := ∫ w, g w * Real.exp (-w / 2)

/-- `ĝ(τ) = ∫ g(w) cos(τw) dw` — for even real `g` this is the Fourier transform (the
sine part vanishes by parity). -/
noncomputable def cosTransform (g : ℝ → ℝ) (τ : ℝ) : ℝ := ∫ w, g w * Real.cos (τ * w)

/-- `A_g(t) = ∫ g(w) g(w+t) dw` — the autocorrelation (script 90's closed-form `corr`). -/
noncomputable def autocorr (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ w, g w * g (w + t)

/-- `k(τ) = Re ψ(¼ + iτ/2) − ln π` — the archimedean kernel (`2θ′`, the Riemann–Siegel
density; the Matsubara tower of script 91 is its partial-fraction form), built from
Mathlib's `Complex.digamma = logDeriv Gamma`. -/
noncomputable def archKernel (τ : ℝ) : ℝ :=
  (Complex.digamma (1 / 4 + (τ : ℂ) / 2 * Complex.I)).re - Real.log Real.pi

/-- The prime comb `Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)` (the subtracted term; per-place
weights kernel-checked minimal-at-½ in `BackwardChain.comb_weight_eq_iff`). -/
noncomputable def primeComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- **The truncated Weil form** `W_x(g)` — the ledger's formula verbatim:
`W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ |ĝ(τ)|² k(τ) dτ − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`.
The ground number: `qmin(x = 5, even) = 4.8056e-13`, triple-built (receipts 90/91/92). -/
noncomputable def weilForm (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
    - 2 * primeComb x g
-- [PAREN FIX 2026-07-05: load-bearing parens restore the documented formula —
-- without them the integral notation swallowed '− 2·primeComb' into the
-- integrand (the 07-03 flagged defect); kernel evidence in
-- RiemannHypothesis/SmashDictionary.lean (left_parse/right_parse).]

/-! ## §3. The Stability Lemma (the one open statement) and the final theorem -/

/-- **THE STABILITY LEMMA** (the one open statement): `W_x ⪰ 0` for every window level
and every even window function. Measured: PSD at σ = ½ and nowhere else (95), positive at
seven windows spanning `8.2e-8 → 1.3e-18` (95/96), one ghost pole-paid at every window
(92/95/96), refinement floor visibly positive (96). This `Prop` is the entire open
mathematics of the stability route — the content of the one axiom, in hypothesis form. -/
def StabilityHypothesis : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g

/-- **Weil's criterion on windows (cite — Weil 1952; Paley–Wiener density; parity split
receipted in `PoleParity`/script 75).** If the truncated Weil form is nonnegative on every
even window at every level x > 1, then every nontrivial zero of ζ lies on Re s = ½.

Cite-grade composition, following this tree's convention for classical theorems not in
Mathlib (cf. `weil_positivity_implies_rh`): Weil's explicit-formula positivity criterion
(1952), restricted to even compactly-supported test functions — a sufficient class by
Paley–Wiener density — with the odd sector carried by the exact parity split (script 75:
cross-parity elements exactly zero; the pole pays `+2M₀²` even / `−2M₀²` odd, C3). -/
axiom weil_criterion_windows :
    StabilityHypothesis → ∀ s : ℂ, Transport.IsNontrivialZero s → s.re = 1 / 2

/-- **THE FINAL THEOREM (Vacuum Stability ⟹ RH).** If the truncated Weil form is
nonnegative on every window at every level — the Stability Lemma, the one open joint —
then all nontrivial zeros of the Riemann zeta function have real part ½.

`#print axioms` on this theorem shows exactly one project axiom
(`weil_criterion_windows`, the cited Weil-1952 step) plus the standard trio; the open
mathematics is the hypothesis `StabilityHypothesis`, not an axiom. The five receipted
pillars behind the hypothesis: criticality (kernel-checked per place,
`BackwardChain.comb_weight_eq_iff`; measured `dW/dσ = 0` at `8e-25`), the off-seam gap
(AM–GM, kernel-checked; measured break at `δσ = 0.02`), one ghost pole-paid
(`RankOneCriterion.rank_one_criterion`, `RankOneInterlacing`), rigidity
(`WedgeIdentity`; Niven; the C10 winding jump), and scale transport (70/70 receipted;
`StabilityPillars.fractal_invariance`). -/
theorem vacuum_stability_implies_rh (hstab : StabilityHypothesis) :
    ∀ s : ℂ, Transport.IsNontrivialZero s → s.re = 1 / 2 :=
  weil_criterion_windows hstab

/-! ## §4. THE WALL, NAMED ONCE — the closing identity as a formal target

Ledger: "RH closes when W(g) ≥ 0 becomes W(g) = ‖Tg‖² — positivity by CONSTRUCTION. The
only move that has ever closed a Riemann Hypothesis (Weil, function fields …; nothing left
to check because squares are not negative)." The two theorems below are that sentence as
kernel-checked mathematics: any norm-square (or square) representation of `W_x` on windows
closes the Stability Lemma. Constructing the operator `T` (the crystal/tower's Born action
on the theta sector) is the open work these theorems aim at. -/

/-- **The wall's target shape (Hilbert form).** If some map `T` into a seminormed group
represents the Weil form as `W_x(g) = ‖T x g‖²` on windows, Stability follows — positivity
by construction. -/
theorem stability_of_norm_identity {H : Type*} [SeminormedAddGroup H]
    (T : ℝ → (ℝ → ℝ) → H)
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → weilForm x g = ‖T x g‖ ^ 2) :
    StabilityHypothesis := by
  intro x hx g hg
  rw [h x hx g hg]
  exact sq_nonneg _

/-- **The wall's target shape (scalar form).** A pointwise square representation of the
Weil form on windows closes Stability. -/
theorem stability_of_sq_representation
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ r : ℝ, weilForm x g = r ^ 2) :
    StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨r, hr⟩ := h x hx g hg
  rw [hr]
  exact sq_nonneg r

/-! ## §5. Cross-links and window calculus -/

/-- The pole term of `weilForm` is exactly the even-sector value of C3's abstract pole
algebra: `2·M₀² = poleTerm M₀ M₀` — the `+(√2·M₀)²` perfect square of the mechanism's
part 1 (`PoleParity.pole_parity_even_sq`). -/
theorem pole_term_is_even_sector (g : ℝ → ℝ) :
    2 * poleMoment g ^ 2 = PoleParity.poleTerm (poleMoment g) (poleMoment g) := by
  unfold PoleParity.poleTerm
  ring

/-- The autocorrelation is even in `t` (translation invariance of Lebesgue measure) — the
window form sees each prime once, symmetrically. -/
theorem autocorr_neg (g : ℝ → ℝ) (t : ℝ) : autocorr g (-t) = autocorr g t := by
  unfold autocorr
  have h := MeasureTheory.integral_sub_right_eq_self
    (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ)) (fun y => g y * g (y + t)) t
  simp only [sub_add_cancel] at h
  rw [← h]
  congr 1
  ext w
  rw [sub_eq_add_neg, mul_comm]

/-- **Window support law**: autocorrelations of a level-x window vanish beyond `log x` —
the comb's cutoff `n ≤ x` is forced by the window itself (`A_g(log n) = 0` for `n > x`),
the "adversary and probe built from the same integers" of the δ-cell mechanism. -/
theorem autocorr_eq_zero_of_window (x : ℝ) (_hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (t : ℝ) (ht : Real.log x < |t|) : autocorr g t = 0 := by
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

/-- The window class is inhabited at every level x > 1 (non-vacuity of `StabilityHypothesis`): a
smooth even bump supported well inside `[−(log x)/2, (log x)/2]`. -/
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

end ClassicalRH.Confluence.StabilityTheorem
