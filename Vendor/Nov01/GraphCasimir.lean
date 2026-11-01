-- VENDORED from intake/raw/plans_2026-11-01/thesis_xi/GraphCasimir.lean@01dd1d1 (whole file; from new-physics thesis_final/16_riemann_hypothesis/lean_rh_final/RHClose/GraphCasimir.lean @ new-physics d2df593fa; namespaces renamed): the module laid out at Gate A as Plans.Nov01.GraphCasimir, minus the
-- declarations frozen in ['Def_RH_Thesis_GraphCasimir'], namespaces {'RiemannHypothesis': 'RH.Thesis', 'RHClose': 'RH.Thesis'} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit24. Do not edit; regenerate.
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
import Vendor.Nov01.RealZeros
import Definitions.Def_RH_Thesis_GraphCasimir

/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/

/-!
# RH.Thesis.GraphCasimir — the graph Casimir `C = s(1−s)`, its floor `¼`, and the photon's zero mode

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

Searched for `casimir` across all four corpora: `RiemannHypothesis/Oscillator.lean`
(`creA_annA`, `casimir_nonneg` — the ARCHIMEDEAN Casimir `A†A = −∂²_w + ¼`, symbol `τ² + ¼`,
kernel `cosh(w/2)` = the photon) and `RHClose/PolyaCasimir.lean` (tonight's `2Φ = −½(−∂²+¼)K`).
The GRAPH Casimir — `C(λ) := s(1−s)` through the Ihara substitution — is absent. This file
supplies it and shows the two `¼`s are the same number.

## The object (Tom, 2026-09-04; BENCH 168a's replacement, receipts `sage/23_*`, `sage/24_*`)

For a Brandt eigenvalue `λ` at Hecke frequency `q`, the two Ihara poles are `s` and `1 − s` with

`λ = 2√q · cosh((s − ½) log q)`,  and  `C(λ) := s(1 − s)`.

* **A1 (exact, not numerical).** `cosh(½ log q) = (√q + 1/√q)/2 = (q+1)/(2√q)`, so the PHOTON
  eigenvalue `q + 1` is the image of `s = 0` and `s = 1`, hence `C = 0` EXACTLY, at every `q`
  (`cosh_half_log_vendored`, `photon_eigenvalue_vendored`, `photon_casimir_zero_vendored` below). This upgrades ch13 receipt
  107's machine-precision `arccosh((q+1)/(2√q)) = ½ log q` to a one-line algebraic identity.
* **A2/A3 (measured).** At 167: photon `C = 0`, fourteen matter modes in `[0.5315, 15.348]`,
  `max |Im C| = 0`. Across `{167,197,263,349} × {2,3,5,7}`, 16/16 rows: photon `C = 0` (exactly or
  `6.2e−61`), matter `C > ¼`.
* **A4 (why this coordinate).** The Casimir floor is `¼` at EVERY `q`, while the Hashimoto gap
  `(√q − 1)²` runs `0.1716, 0.5359, 1.5279, 2.7085, 6.7889` at `q = 2,3,5,7,13`. The floor is
  frequency-independent; the gap is not.
* **A5 (Tom killed his own reading, recorded so it stays killed).** `¼ = 1/σ₁` looked like the
  Bekenstein coefficient, but `σ₁ = Tr B₂(p)` is `{4, 1, 2, 3}` across the tower while the floor
  stays `¼` — 1 of 4. Coincidence at 167, NOT a mechanism. It is not claimed here and must not
  enter the ledger.

## What this file proves, and the point of it

On the critical line `s = ½ + iτ` one has `C = ¼ + τ²` (`casimir_critical_line`), which is exactly
the symbol of the archimedean Casimir `−∂²_w + ¼` (`Oscillator.lean`). So:

**`C ≥ ¼` at a finite place is the same positivity as `A†A ≥ ¼` at the archimedean place** — one
number `¼`, two places. `C > ¼` is strict Deligne; `C = 0` is the photon, which sits off the
Ramanujan circle precisely because the Eisenstein discriminant `(q+1)² − 4q = (q−1)²` is a perfect
square (`eisenstein_discriminant`), the same fact that made the photon's meeting frequency negative
in `RHClose/AngleFamilies.lean`. Identity-protected versus inequality-protected, once more.
-/

namespace RH.Thesis.GraphCasimir

open Complex
open scoped Real

noncomputable section

/-! ## A1 — the photon's zero mode, as an algebraic identity -/

/-- **`cosh(½ log q) = (q+1)/(2√q)`** for `q > 0` — the identity behind the photon's zero mode. -/
theorem cosh_half_log_vendored {q : ℝ} (hq : 0 < q) :
    Real.cosh (Real.log q / 2) = (q + 1) / (2 * Real.sqrt q) := by
  have hs : Real.exp (Real.log q / 2) = Real.sqrt q := by
    have h2 : Real.exp (Real.log q / 2) ^ 2 = q := by
      rw [← Real.exp_nat_mul]
      have : (2 : ℕ) * (Real.log q / 2) = Real.log q := by push_cast; ring
      rw [this, Real.exp_log hq]
    have hpos : 0 < Real.exp (Real.log q / 2) := Real.exp_pos _
    nlinarith [Real.sq_sqrt hq.le, Real.sqrt_nonneg q, h2, hpos]
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  rw [Real.cosh_eq, hs]
  have hinv : Real.exp (-(Real.log q / 2)) = (Real.sqrt q)⁻¹ := by
    rw [Real.exp_neg, hs]
  rw [hinv]
  have hq' : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq.le
  field_simp
  nlinarith [hq']




/-- **The photon.** At `s = 0` (equivalently `s = 1`) the Ihara eigenvalue is `q + 1`. -/
theorem photon_eigenvalue_vendored {q : ℝ} (hq : 0 < q) : iharaEig q 0 = q + 1 := by
  unfold iharaEig
  have h : ((0:ℝ) - 1/2) * Real.log q = -(Real.log q / 2) := by ring
  rw [h, Real.cosh_neg, cosh_half_log_vendored hq]
  have hsq : (0:ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq
  field_simp

theorem photon_eigenvalue_one {q : ℝ} (hq : 0 < q) : iharaEig q 1 = q + 1 := by
  unfold iharaEig
  have h : ((1:ℝ) - 1/2) * Real.log q = Real.log q / 2 := by ring
  rw [h, cosh_half_log_vendored hq]
  have hsq : (0:ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq
  field_simp




/-- **The photon's Casimir is `0`, exactly, at every frequency.** -/
theorem photon_casimir_zero_vendored : casimir 0 = 0 ∧ casimir 1 = 0 := by
  constructor <;> · unfold casimir; ring

/-! ## The floor `¼`, and the archimedean symbol -/

/-- **On the critical line the Casimir is `¼ + τ²`** — the symbol of `−∂²_w + ¼`. -/
theorem casimir_critical_line (τ : ℝ) :
    casimir (1 / 2 + (τ : ℂ) * I) = (1 / 4 + (τ : ℝ) ^ 2 : ℝ) := by
  unfold casimir
  have hI : (I : ℂ) * I = -1 := Complex.I_mul_I
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

/-- **The floor.** On the critical line the Casimir is real and at least `¼`, with equality exactly
at the centre `τ = 0`. Frequency-independent — this is A4. -/
theorem casimir_critical_line_ge_quarter_vendored (τ : ℝ) :
    (1 / 4 : ℝ) ≤ (casimir (1 / 2 + (τ : ℂ) * I)).re ∧
      (casimir (1 / 2 + (τ : ℂ) * I)).im = 0 := by
  rw [casimir_critical_line]
  constructor
  · simp only [Complex.ofReal_re]
    nlinarith [sq_nonneg τ]
  · simp only [Complex.ofReal_im]

/-- **The Casimir is real exactly on the critical line or the real axis.** For `s = σ + iτ`,
`Im C = τ(1 − 2σ)`, so `Im C = 0` iff `τ = 0` or `σ = ½`. This is the coordinate's whole point:
reality of `C` detects the critical line. -/
theorem casimir_im (σ τ : ℝ) :
    (casimir ((σ : ℂ) + (τ : ℂ) * I)).im = τ * (1 - 2 * σ) := by
  unfold casimir
  simp [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im]
  ring

/-- **The Eisenstein discriminant is a perfect square:** `(q+1)² − 4q = (q−1)²`. This is why the
photon's Ihara poles are the rational `s = 0, 1` rather than a conjugate pair on the critical line,
hence why its Casimir is `0` and not `≥ ¼` — the same fact that makes its meeting frequency negative
in `RHClose/AngleFamilies.lean`. -/
theorem eisenstein_discriminant (q : ℝ) : (q + 1) ^ 2 - 4 * q = (q - 1) ^ 2 := by ring

/-! ## RH in Casimir coordinates

The Casimir of a nontrivial zero is `ρ(1−ρ)`. By `casimir_im` its imaginary part is
`τ(1 − 2σ)`, and a nontrivial zero never sits on the real axis (`RealZeros.xiZero_im_ne_zero_vendored`,
proved in the tree from `riemannZeta_ne_zero_of_mem_Ioo_vendored`). So **the Casimir of a nontrivial zero is
real exactly when that zero is on the critical line** — which turns RH into a REALITY statement about
a single quantity, and by `casimir_critical_line_ge_quarter_vendored` into the SAME `≥ ¼` positivity the
archimedean Casimir `A†A = −∂²_w + ¼` carries (`Oscillator.lean`). One number `¼`, one criterion,
both places. -/

theorem casimir_im_eq (s : ℂ) : (casimir s).im = s.im * (1 - 2 * s.re) := by
  unfold casimir
  simp [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

/-- **A nontrivial zero's Casimir is real iff the zero is on the critical line.** -/
theorem casimir_im_eq_zero_iff_vendored {s : ℂ} (hs : RH.Thesis.IsNontrivialZero s) :
    (casimir s).im = 0 ↔ s.re = 1 / 2 := by
  have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff_vendored s).mpr hs
  have him : s.im ≠ 0 := RH.Thesis.xiZero_im_ne_zero_vendored hxi
  rw [casimir_im_eq]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h0 | h0
    · exact absurd h0 him
    · linarith
  · intro h
    rw [h]; ring

/-- **RH in Casimir coordinates: the Casimir of every nontrivial zero is REAL.** -/
theorem rh_iff_casimir_real_vendored :
    RH.Thesis.RiemannHypothesis ↔
      ∀ s : ℂ, RH.Thesis.IsNontrivialZero s → (casimir s).im = 0 := by
  constructor
  · intro h s hs
    exact (casimir_im_eq_zero_iff_vendored hs).mpr (h s hs)
  · intro h s hs
    exact (casimir_im_eq_zero_iff_vendored hs).mp (h s hs)

/-- **RH as the `¼` floor.** Equivalently: every nontrivial zero's Casimir is a real number `≥ ¼` —
the same positivity as the archimedean Casimir's, and the same floor the graph Casimir has at every
finite place. -/
theorem rh_iff_casimir_ge_quarter_vendored :
    RH.Thesis.RiemannHypothesis ↔
      ∀ s : ℂ, RH.Thesis.IsNontrivialZero s →
        (casimir s).im = 0 ∧ (1 / 4 : ℝ) ≤ (casimir s).re := by
  constructor
  · intro h s hs
    have hre : s.re = 1 / 2 := h s hs
    refine ⟨(casimir_im_eq_zero_iff_vendored hs).mpr hre, ?_⟩
    have hs' : s = 1 / 2 + (s.im : ℂ) * I := by
      apply Complex.ext <;> simp [hre]
    rw [hs', casimir_critical_line]
    simp only [Complex.ofReal_re]
    nlinarith [sq_nonneg s.im]
  · intro h s hs
    exact (casimir_im_eq_zero_iff_vendored hs).mp (h s hs).1


end

end RH.Thesis.GraphCasimir
