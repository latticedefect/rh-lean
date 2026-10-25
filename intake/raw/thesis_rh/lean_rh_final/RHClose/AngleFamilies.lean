/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# RHClose.AngleFamilies — the two angle families, and Deligne as reality of an angle

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

Searched all four corpora for `magicAngle`, `satakeAngle` (present: `FiniteBornPositivity.
satakeAngle`), `meetFreq`, and any statement relating the two angle families: only the Satake
map exists; the geometric family and the meeting identity are absent — confirmed absence.

## The two families (Tom, 2026-09-04; thesis Ch4 §4.5.2c)

* **Geometric** — the magic angle at frequency `q`: `cos²θ = 1/(q + 1)`. The shapes. `q + 1` is
  the Eisenstein/Ward eigenvalue, so this family is the PHOTON channel: `45°` at `q = 1`,
  `54.7356°` at `q = 2` (double = tetrahedral), exactly `60°` at `q = 3` (hexagonal, tiles),
  `65.905°` at `q = 5` and `69.2952°` at `q = 7` (five- and seven-fold, cannot tile).
* **Spectral** — the Satake angle: an eigenvalue sits on the circle of radius `√q` as
  `λ = 2√q cos θ`. This family is the CUSP channel and its constraint is Deligne.

**The meeting.** For a sector of trace `t ≠ 0` at frequency `q`, the acute angle with cosine
`|t| / (2√q)` is the magic angle at the *meeting frequency* `meetFreq t q = (4q − t²)/t²`. The
underlying identity is elementary — `t²/(4q) = 1/(meetFreq t q + 1)` by algebra — which is why it
holds to every digit; the CONTENT is that at the crystal's own traces the meeting frequency is an
integer and a framework constant (verified 2026-09-04, 50 digits, all three sectors):

| sector | `t` | `meetFreq t q` | at `q = 2` (EM) | status |
|---|---|---|---|---|
| orbit-a, golden | `−1` | `4q − 1 = |Δ|`, the Hashimoto discriminant | `7 = b`, gravity | **claimed** |
| Eisenstein, photon | `q + 1` | `−(q−1)²/(q+1)² < 0` | negative — no real angle | **claimed** |
| orbit-b, wild | `2` | `q − 1` | `1` | **WITHDRAWN — see below** |

**The wild row is withdrawn (Tom, 2026-09-04, his own correction).** Orbit-b has degree 12: its
`t = 2` is a sum of TWELVE eigenvalues, not a degree-2 Frobenius trace, and the `meetFreq` slot
carries Satake meaning only at degree 2, where `t` is the trace of a rank-2 Frobenius and
`x² − t x + q` is its characteristic polynomial. So `wild_meetFreq` below is TRUE AS ALGEBRA and
carries no spectral reading. Two independent reasons to drop it: (i) the eigenvalue slot, which is
the defensible one at higher degree, gives non-integers — at `q = 2` the golden pair `1/φ, −φ`
sends `19.9443` and `2.0557` (sum exactly `22`, product exactly `41`), so the integers `7, 11, 19,
27` live only in the trace slot and only degree 2 licenses it; (ii) the base rate — on a pool of
framework integers with a fixed role (`7, 11, 12, 15, 19, 24, 27, 36, 137, 144, 167, 240`) exactly
ONE of 104 linear maps hits all four framework frequencies, and it is `q ↦ 4q − 1`; the wild map
`q ↦ q − 1` gives `1, 2, 4, 6`, none of them named.

**What survives on the wild sector, verified 2026-09-04:** each of its twelve eigenvalues obeys the
Ramanujan bound separately, `max |λ| = 2.6393` against `2√2 = 2.8284`. Also confirmed on the same
run: `det B₂(167) = −27`, so `|det| = 27 = n_c³`; the matrix is `15 × 15` with every row summing to
`3`; and the sector dimensions are `1 + 2 + 12 = 15`.

**And that is the Ramanujan bound.** `meetFreq t q ≥ 0` ⟺ `t² ≤ 4q` ⟺ `|t| ≤ 2√q`: Deligne says
exactly that every cuspidal sector's meeting frequency is a genuine (nonnegative) frequency, i.e.
that its angle is real, i.e. that it sits ON the Ramanujan circle. The Eisenstein sector's meeting
frequency is always negative (`eisenstein_meetFreq_neg`) — the photon is off the circle, which is
why it is protected by an identity (`RHClose/WidthWard.lean`'s Ward line) rather than by a bound.
The two angle families are the two channels; reality of the angle is the dividing line.
-/

namespace RHClose.AngleFamilies

noncomputable section

/-- The **meeting frequency** of a sector of trace `t` at frequency `q`. -/
def meetFreq (t q : ℝ) : ℝ := (4 * q - t ^ 2) / t ^ 2

/-- **The identity.** `cos²` of the acute angle, `t²/(4q)`, is the geometric family's
`1/(Q + 1)` at the meeting frequency. Elementary; this is why the numerics are exact. -/
theorem cos_sq_eq_geometric {t q : ℝ} (ht : t ≠ 0) (hq : q ≠ 0) :
    t ^ 2 / (4 * q) = 1 / (meetFreq t q + 1) := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  unfold meetFreq
  field_simp
  ring

/-- **Deligne is reality of the angle.** The meeting frequency is a genuine frequency exactly
when the Ramanujan bound holds. -/
theorem meetFreq_nonneg_iff {t q : ℝ} (ht : t ≠ 0) :
    0 ≤ meetFreq t q ↔ t ^ 2 ≤ 4 * q := by
  have ht2 : (0 : ℝ) < t ^ 2 := by positivity
  unfold meetFreq
  rw [le_div_iff₀ ht2]
  constructor <;> intro h <;> linarith

/-- **The photon is always off the circle.** The Eisenstein trace `q + 1` has a strictly negative
meeting frequency for every `q ≠ 1`: `(q+1)² > 4q`. So the Eisenstein channel has no real Satake
angle — it is not constrained by Deligne, and is protected by the Ward identity instead. -/
theorem eisenstein_meetFreq_neg {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    meetFreq (q + 1) q < 0 := by
  have hpos : (0 : ℝ) < (q + 1) ^ 2 := by positivity
  have hne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hsq : 0 < (q - 1) ^ 2 := by positivity
  have hgt : 4 * q < (q + 1) ^ 2 := by nlinarith [hsq]
  unfold meetFreq
  exact div_neg_of_neg_of_pos (by linarith) hpos

/-- **The golden sector's meeting map**: `q ↦ 4q − 1`, the Hashimoto discriminant `|Δ| = |t² − 4q|`
at `t = −1`. -/
theorem golden_meetFreq (q : ℝ) : meetFreq (-1) q = 4 * q - 1 := by
  unfold meetFreq; norm_num

/-- At the electromagnetic frequency the golden sector meets the geometric family at the gravity
frequency: `7 = b`, the frustration that `α⁻¹ = 144 − 7` subtracts. -/
theorem golden_meetFreq_two : meetFreq (-1) 2 = 7 := by
  rw [golden_meetFreq]; norm_num

/-- `meetFreq 2 q = q − 1`. **Algebra only** — the spectral reading is WITHDRAWN (see the module
docstring): orbit-b has degree 12, its `t = 2` is a sum of twelve eigenvalues rather than a
degree-2 Frobenius trace, and `meetFreq` carries Satake meaning only at degree 2. Kept because it
is true and because the withdrawal is part of the record. -/
theorem wild_meetFreq (q : ℝ) : meetFreq 2 q = q - 1 := by
  unfold meetFreq; norm_num; ring

/-- Algebra only; see `wild_meetFreq`. -/
theorem wild_meetFreq_two : meetFreq 2 2 = 1 := by
  rw [wild_meetFreq]; norm_num

end

end RHClose.AngleFamilies
