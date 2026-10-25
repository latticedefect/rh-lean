import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import ClassicalRH.PerLevel

/-!
# `WindingFace` — the root-counting dichotomy behind the critical-radius winding jump

Work order (`CARVE_NEW_PROOF.md`, `ClassicalRH/Confluence/` folder): the topological
face of the confluence chain, formalizing the algebraic content behind the winding
jump computed numerically in `sage/84_ssh_winding_edge_states.json` — the winding of
the Ihara local factor `P(u) = q·u² − a·u + 1` around the circle `|u| = q^{-σ}` is
`ν = 2` for `σ < 1/2` and `ν = 0` for `σ > 1/2`, with the jump landing **exactly** at
`σ = 1/2` for all 14 cuspidal eigenvalues of `B₂(167)` at `q = 2` (script 84, checks
A–D, `all_pass = true`).

By the argument principle, the winding number of a polynomial (or any zero-free-on-
the-contour meromorphic function) around a closed curve counts the enclosed zeros
with multiplicity. This file proves the enclosed-root-count side of that fact — the
"root-membership dichotomy" — without redeveloping full complex-analytic winding-
number machinery (no contour integral, no `Complex.circleIntegral` index is
constructed here; that is a strictly larger undertaking than the confluence chain
needs). What is proved: for `q a : ℝ`, `q > 0`, and the Ramanujan/Hasse bound
`a² ≤ 4q` (`PerLevel`'s standing hypothesis, itself the PSD boundary of the degree
form by `DegreeForm.psd_iff_roots_on_circle`), **every** root of `P` lies exactly on
the critical circle `‖u‖ = 1/√q` (`roots_on_critical_circle`, re-exporting
`PerLevel.cuspidal_on_critical_circle`). Consequently no root lies in any smaller
disk (`no_roots_in_small_disk`) and every root lies in any larger disk
(`all_roots_in_large_disk`). Since `P` is a monic-up-to-leading-coefficient degree-2
polynomial over `ℂ` (`q ≠ 0`), it has exactly two roots counted with multiplicity;
`root_count_dichotomy` exhibits them explicitly as `x₁, x₂` (mining the explicit
quadratic-root construction from `DegreeForm.psd_iff_roots_on_circle`'s converse
direction, transported to `ℂ` where the discriminant `a² − 4q ≤ 0` always has a
square root `s = i·√(4q − a²)`) and shows the number of roots — counted with
multiplicity via `Polynomial.roots.filter` — inside the open disk of radius `r` is
`0` for `r < 1/√q` and `2` for `r > 1/√q`.

That is the whole mechanism behind the jump: the enclosed-root count is an integer
that lives on a single circle of roots, so it cannot pass through an intermediate
value of `1` as `r` increases through `1/√q` — the moment a root enters the disk,
*both* roots enter simultaneously (they are equidistant from the origin), so the
count jumps `0 → 2` in one step, exactly at the critical radius `r = 1/√q`
(equivalently `σ = 1/2` in `r = q^{-σ}`). This is the "integer cannot jump halfway"
statement of January's SSH/bulk-edge argument (Part IV) made framework-native: the
winding of the Ihara loop is integer-index protected, and the only radius at which
the index can change is forced, by `roots_on_critical_circle`, to be the critical
one. Feeds the confluence chain alongside `DegreeForm` and `PerLevel`; no new axioms.
-/

namespace ClassicalRH.Confluence

open Real Complex Polynomial

variable {q a : ℝ}

/-- **1.** Every root of the Ihara local factor `q·u² − a·u + 1` lies exactly on the
critical circle `‖u‖ = 1/√q`, given the Ramanujan/Hasse bound `a² ≤ 4q`. Re-exported
from `PerLevel.cuspidal_on_critical_circle` (the forward direction of
`DegreeForm.psd_iff_roots_on_circle`). -/
theorem roots_on_critical_circle (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) :
    ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → ‖u‖ = 1 / Real.sqrt q :=
  ClassicalRH.PerLevel.cuspidal_on_critical_circle q hq a (by linarith)

/-- **2.** No root sits in a disk strictly smaller than the critical radius: for
`r < 1/√q`, every root has `‖u‖ > r`, i.e. no root has `‖u‖ ≤ r`. Immediate from 1. -/
theorem no_roots_in_small_disk (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q)
    {r : ℝ} (hr : r < 1 / Real.sqrt q) :
    ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → r < ‖u‖ := by
  intro u hu
  rw [roots_on_critical_circle hq ha u hu]
  exact hr

/-- **3.** Every root sits inside any disk strictly larger than the critical radius:
for `r > 1/√q`, every root has `‖u‖ < r`. Immediate from 1. -/
theorem all_roots_in_large_disk (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q)
    {r : ℝ} (hr : 1 / Real.sqrt q < r) :
    ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → ‖u‖ < r := by
  intro u hu
  rw [roots_on_critical_circle hq ha u hu]
  exact hr

open scoped Classical in
/-- **4.** The counting form of the dichotomy. `P := q·X² − a·X + 1` over `ℂ` has
exactly two roots with multiplicity — an explicit pair `x₁, x₂` with
`P.roots = {x₁, x₂}` (so `P.roots.card = 2`, the honest degree-2 root count) — both
lying on the critical circle, and, combining with items 2/3 above: the number of
roots of `P`, counted with multiplicity, inside the open disk of radius `r` (encoded
as `(P.roots.filter (‖·‖ < r)).card`) is `0` for `r < 1/√q` and `2` for `r > 1/√q`.
This is the enclosed-root-count content of the winding jump `ν : 2 → 0` at the
critical radius from `sage/84_ssh_winding_edge_states.json`. -/
theorem root_count_dichotomy (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) :
    ∃ x1 x2 : ℂ,
      (C (q : ℂ) * X ^ 2 + C (-(a : ℂ)) * X + C 1).roots = ({x1, x2} : Multiset ℂ) ∧
      (C (q : ℂ) * X ^ 2 + C (-(a : ℂ)) * X + C 1).roots.card = 2 ∧
      ‖x1‖ = 1 / Real.sqrt q ∧ ‖x2‖ = 1 / Real.sqrt q ∧
      (∀ r : ℝ, r < 1 / Real.sqrt q →
        ((C (q : ℂ) * X ^ 2 + C (-(a : ℂ)) * X + C 1).roots.filter
            (fun u => ‖u‖ < r)).card = 0) ∧
      (∀ r : ℝ, 1 / Real.sqrt q < r →
        ((C (q : ℂ) * X ^ 2 + C (-(a : ℂ)) * X + C 1).roots.filter
            (fun u => ‖u‖ < r)).card = 2) := by
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hd : (0 : ℝ) ≤ 4 * q - a ^ 2 := by linarith
  set s : ℂ := Complex.I * (Real.sqrt (4 * q - a ^ 2) : ℝ) with hs_def
  have hss : s * s = (a : ℂ) ^ 2 - 4 * (q : ℂ) := by
    have h1 : s * s = (Complex.I * Complex.I) *
        (((Real.sqrt (4 * q - a ^ 2) : ℝ) : ℂ) * ((Real.sqrt (4 * q - a ^ 2) : ℝ) : ℂ)) := by
      rw [hs_def]; ring
    have h2 : ((Real.sqrt (4 * q - a ^ 2) : ℝ) : ℂ) * ((Real.sqrt (4 * q - a ^ 2) : ℝ) : ℂ)
        = ((4 * q - a ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hd]
    rw [h1, Complex.I_mul_I, h2]
    push_cast
    ring
  have hdiscrim : discrim (q : ℂ) (-(a : ℂ)) 1 = s * s := by
    rw [hss]; unfold discrim; ring
  set x1 : ℂ := ((a : ℂ) + s) / (2 * (q : ℂ)) with hx1_def
  set x2 : ℂ := ((a : ℂ) - s) / (2 * (q : ℂ)) with hx2_def
  have hEq1 : (q : ℂ) * (x1 * x1) + (-(a : ℂ)) * x1 + 1 = 0 :=
    (quadratic_eq_zero_iff hqne hdiscrim x1).mpr (Or.inl (by rw [hx1_def]; ring))
  have hEq2 : (q : ℂ) * (x2 * x2) + (-(a : ℂ)) * x2 + 1 = 0 :=
    (quadratic_eq_zero_iff hqne hdiscrim x2).mpr (Or.inr (by rw [hx2_def]; ring))
  have hEq1' : (q : ℂ) * x1 ^ 2 - (a : ℂ) * x1 + 1 = 0 := by linear_combination hEq1
  have hEq2' : (q : ℂ) * x2 ^ 2 - (a : ℂ) * x2 + 1 = 0 := by linear_combination hEq2
  have hn1 : ‖x1‖ = 1 / Real.sqrt q := roots_on_critical_circle hq ha x1 hEq1'
  have hn2 : ‖x2‖ = 1 / Real.sqrt q := roots_on_critical_circle hq ha x2 hEq2'
  have hroots : (C (q : ℂ) * X ^ 2 + C (-(a : ℂ)) * X + C 1).roots = ({x1, x2} : Multiset ℂ) := by
    rw [roots_quadratic_eq_pair_iff_of_ne_zero' hqne]
    constructor
    · rw [hx1_def, hx2_def]; field_simp; ring
    · rw [hx1_def, hx2_def]
      have hprod : (((a : ℂ) + s) / (2 * (q : ℂ))) * (((a : ℂ) - s) / (2 * (q : ℂ)))
          = ((a : ℂ) ^ 2 - s * s) / (4 * (q : ℂ) ^ 2) := by field_simp; ring
      rw [hprod, hss]
      field_simp
      ring
  refine ⟨x1, x2, hroots, ?_, hn1, hn2, ?_, ?_⟩
  · rw [hroots]; exact Multiset.card_pair x1 x2
  · intro r hr
    rw [hroots]
    have hnil : (({x1, x2} : Multiset ℂ)).filter (fun u => ‖u‖ < r) = 0 := by
      refine Multiset.filter_eq_nil.mpr fun u hu => ?_
      rcases Multiset.mem_cons.mp hu with h | hu2
      · rw [h, hn1]; exact not_lt.mpr hr.le
      · rw [Multiset.mem_singleton.mp hu2, hn2]; exact not_lt.mpr hr.le
    rw [hnil]; rfl
  · intro r hr
    rw [hroots]
    have hself : (({x1, x2} : Multiset ℂ)).filter (fun u => ‖u‖ < r) = ({x1, x2} : Multiset ℂ) := by
      refine Multiset.filter_eq_self.mpr fun u hu => ?_
      rcases Multiset.mem_cons.mp hu with h | hu2
      · rw [h, hn1]; exact hr
      · rw [Multiset.mem_singleton.mp hu2, hn2]; exact hr
    rw [hself]; exact Multiset.card_pair x1 x2

/-- **6 (bonus).** The reciprocal map `u ↦ 1/(q·u)` swaps roots of the Ihara local
factor into roots of the same factor: it is the algebraic shadow of the palindromy
`ν(σ) + ν(1 − σ) = 2` (check D of `sage/84_ssh_winding_edge_states.json`) — reflection
across the critical circle sends `r ↦ 1/(q·r)`, which fixes the critical radius
`r = 1/√q` and swaps a root's membership between the small and large disk exactly
when it swaps between the two sides of the critical line. -/
theorem root_reciprocal_swap (hq : 0 < q) (u : ℂ) (hu0 : u ≠ 0)
    (hu : q * u ^ 2 - a * u + 1 = 0) :
    q * (1 / ((q : ℂ) * u)) ^ 2 - a * (1 / ((q : ℂ) * u)) + 1 = 0 := by
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hune : u ≠ 0 := hu0
  field_simp
  linear_combination hu

/-- The reciprocal map is an isometric involution on norms up to the scale `1/q`:
`‖1/(q·u)‖ = 1/(q·‖u‖)`. Combined with `root_reciprocal_swap`, a root at the critical
radius `‖u‖ = 1/√q` is sent to a root at `‖1/(q·u)‖ = 1/√q` — the critical circle is
the fixed locus of the palindromy duality. -/
theorem root_reciprocal_norm (hq : 0 < q) (u : ℂ) :
    ‖1 / ((q : ℂ) * u)‖ = 1 / (q * ‖u‖) := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_of_pos hq]

end ClassicalRH.Confluence
