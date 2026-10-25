import Mathlib.NumberTheory.LSeries.HurwitzZeta
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.PSeries
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Norm
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta

/-!
# Probe: `DressingIdentity` (C9) + `WindingFace` (C10), ported verbatim from lean_rh_v428

Port of `ClassicalRH/Confluence/DressingIdentity.lean` and
`ClassicalRH/Confluence/WindingFace.lean` to a standalone, Mathlib-only probe. Both
source files pin the same Mathlib rev (`v4.28.0`) as this project, so declarations
are ported verbatim with names unchanged.

`DressingIdentity` stands entirely on Mathlib's `hurwitzZeta` machinery
(`Mathlib.NumberTheory.LSeries.HurwitzZeta`, `Mathlib.NumberTheory.LSeries.RiemannZeta`,
`Mathlib.Analysis.PSeries`) — no ClassicalRH-internal objects, ported as-is.

`WindingFace` stands on `Polynomial`/`Complex.abs` root algebra
(`Mathlib.Algebra.QuadraticDiscriminant`, `Mathlib.RingTheory.Polynomial.SmallDegreeVieta`,
`Mathlib.Analysis.Complex.Norm`), but its first lemma `roots_on_critical_circle` calls
`ClassicalRH.PerLevel.cuspidal_on_critical_circle` (`ClassicalRH/PerLevel.lean`). That
lemma is itself pure Mathlib algebra (no `BrandtData`/framework-internal types — only
`Real`/`Complex`/`Polynomial`), so it is inlined below as `cuspidal_on_critical_circle`
(verbatim from `PerLevel.lean`) rather than skipped, since dropping the ClassicalRH
*import* does not require dropping content that carries no ClassicalRH-internal
dependency. Everything downstream of it (`no_roots_in_small_disk`,
`all_roots_in_large_disk`, `root_count_dichotomy`, `root_reciprocal_swap`,
`root_reciprocal_norm`) is ported verbatim.
-/

namespace RiemannHypothesis.DressingWinding

/-! ## Section: Dressing (C9) — ported from `ClassicalRH.Confluence.DressingIdentity` -/

section Dressing

open HurwitzZeta Complex

/-- **The shifted Dirichlet series is summable** for `1 < s.re`, any real shift `x > 0`. -/
theorem summable_shifted {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => (1 : ℂ) / ((x : ℂ) + n) ^ s) := by
  rw [← summable_norm_iff]
  have heq : ∀ n : ℕ, ‖(1 : ℂ) / ((x : ℂ) + n) ^ s‖ = 1 / |(n : ℝ) + x| ^ s.re := by
    intro n
    have hxn : (0 : ℝ) < (n : ℝ) + x := by positivity
    rw [norm_div, norm_one, show (x : ℂ) + (n : ℂ) = (((n : ℝ) + x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos hxn, abs_of_pos hxn]
  simp only [heq]
  exact (Real.summable_one_div_nat_add_rpow x s.re).mpr hs

/-- **The dressing identity** (`Δψ_z = x^{−z}`): telescoping the defining sum
`ζ(z, x) = Σ_{n≥0} (x+n)^{−z}` against its unit shift `ζ(z, x+1)` peels off exactly the
`n = 0` term `x^{−z}`. -/
theorem dressing_identity {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + n) ^ s) - (∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + 1 + n) ^ s)
      = 1 / (x : ℂ) ^ s := by
  have hstep := (summable_shifted hx hs).tsum_eq_zero_add
  have h0 : (x : ℂ) + ((0 : ℕ) : ℂ) = (x : ℂ) := by push_cast; ring
  have hshift : (fun n : ℕ => (1 : ℂ) / ((x : ℂ) + (((n : ℕ) + 1 : ℕ) : ℂ)) ^ s)
      = fun n : ℕ => (1 : ℂ) / ((x : ℂ) + 1 + n) ^ s := by
    funext n
    have hbase : (x : ℂ) + (((n : ℕ) + 1 : ℕ) : ℂ) = (x : ℂ) + 1 + n := by push_cast; ring
    rw [hbase]
  rw [h0, hshift] at hstep
  rw [hstep]
  ring

/-- **The dressing identity, with the unshifted series identified as `hurwitzZeta`.** For
`x ∈ (0, 1]`, the first sum of `dressing_identity` *is* `HurwitzZeta.hurwitzZeta x s`. -/
theorem dressing_identity_hurwitzZeta {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) {s : ℂ}
    (hs : 1 < s.re) :
    hurwitzZeta (x : UnitAddCircle) s - (∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + 1 + n) ^ s)
      = 1 / (x : ℂ) ^ s := by
  have hcomm : hurwitzZeta (x : UnitAddCircle) s = ∑' n : ℕ, (1 : ℂ) / ((x : ℂ) + n) ^ s := by
    rw [← (hasSum_hurwitzZeta_of_one_lt_re ⟨hx0.le, hx1⟩ hs).tsum_eq]
    exact tsum_congr fun n => by rw [add_comm]
  rw [hcomm]
  exact dressing_identity hx0 hs

/-- **The trivial periodicity of `hurwitzZeta` on `UnitAddCircle`.** -/
theorem hurwitzZeta_coe_add_one (x : ℝ) (s : ℂ) :
    hurwitzZeta ((x + 1 : ℝ) : UnitAddCircle) s = hurwitzZeta (x : UnitAddCircle) s := by
  rw [AddCircle.coe_add_period (1 : ℝ) x]

/-- **Boundary value** (`ψ_z(0)` in the ledger's indexing of the eigenfunction family): the
tail sum `Σ_{n≥1} n^{−s}` *is* `riemannZeta s` for `1 < s.re`. -/
theorem boundary_value {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s) = riemannZeta s :=
  (zeta_eq_tsum_one_div_nat_add_one_cpow hs).symm

end Dressing

/-! ## Section: Winding (C10) — ported from `ClassicalRH.Confluence.WindingFace` -/

section Winding

open Real Complex Polynomial

variable {q a : ℝ}

/-- Inlined from `ClassicalRH.PerLevel.cuspidal_on_critical_circle` (`PerLevel.lean`): pure
Mathlib algebra (`Real`/`Complex`/`Polynomial` only, no `BrandtData` or other
ClassicalRH-internal object), so ported rather than skipped, to resolve the name
`ClassicalRH.PerLevel.cuspidal_on_critical_circle` used by `roots_on_critical_circle` below. -/
theorem cuspidal_on_critical_circle (q : ℝ) (hq : 0 < q) (lam : ℝ)
    (h_disc : lam ^ 2 - 4 * q ≤ 0) :
    ∀ u : ℂ, (q * u ^ 2 - lam * u + 1 = 0) →
    ‖u‖ = 1 / Real.sqrt q := by
  intro u hu
  set a := u.re; set b := u.im
  have hre : q * (a * a - b * b) - lam * a + 1 = 0 := by
    have := congr_arg Complex.re hu
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.add_re, Complex.one_re,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero] at this
    linarith
  have him : b * (2 * q * a - lam) = 0 := by
    have := congr_arg Complex.im hu
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.sub_im,
      Complex.add_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at this
    nlinarith
  have hkey : q * (a * a + b * b) = 1 := by
    rcases mul_eq_zero.mp him with hb | hab
    · simp only [hb, mul_zero, add_zero] at hre ⊢
      have hlam : lam = 2 * q * a := by
        nlinarith [sq_nonneg (2 * q * a - lam)]
      rw [hlam] at hre; nlinarith
    · have hlam : lam = 2 * q * a := by linarith
      rw [hlam] at hre; nlinarith
  have hns : Complex.normSq u = 1 / q := by
    have h1 : Complex.normSq u = a * a + b * b := Complex.normSq_apply u
    rw [h1]; field_simp; linarith
  rw [Complex.norm_def, hns, one_div, Real.sqrt_inv, one_div]

/-- **1.** Every root of the Ihara local factor `q·u² − a·u + 1` lies exactly on the
critical circle `‖u‖ = 1/√q`, given the Ramanujan/Hasse bound `a² ≤ 4q`. -/
theorem roots_on_critical_circle (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q) :
    ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → ‖u‖ = 1 / Real.sqrt q :=
  cuspidal_on_critical_circle q hq a (by linarith)

/-- **2.** No root sits in a disk strictly smaller than the critical radius. -/
theorem no_roots_in_small_disk (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q)
    {r : ℝ} (hr : r < 1 / Real.sqrt q) :
    ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → r < ‖u‖ := by
  intro u hu
  rw [roots_on_critical_circle hq ha u hu]
  exact hr

/-- **3.** Every root sits inside any disk strictly larger than the critical radius. -/
theorem all_roots_in_large_disk (hq : 0 < q) (ha : a ^ 2 ≤ 4 * q)
    {r : ℝ} (hr : 1 / Real.sqrt q < r) :
    ∀ u : ℂ, q * u ^ 2 - a * u + 1 = 0 → ‖u‖ < r := by
  intro u hu
  rw [roots_on_critical_circle hq ha u hu]
  exact hr

open scoped Classical in
/-- **4.** The counting form of the dichotomy. -/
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
factor into roots of the same factor. -/
theorem root_reciprocal_swap (hq : 0 < q) (u : ℂ) (hu0 : u ≠ 0)
    (hu : q * u ^ 2 - a * u + 1 = 0) :
    q * (1 / ((q : ℂ) * u)) ^ 2 - a * (1 / ((q : ℂ) * u)) + 1 = 0 := by
  have hqne : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hune : u ≠ 0 := hu0
  field_simp
  linear_combination hu

/-- The reciprocal map is an isometric involution on norms up to the scale `1/q`. -/
theorem root_reciprocal_norm (hq : 0 < q) (u : ℂ) :
    ‖1 / ((q : ℂ) * u)‖ = 1 / (q * ‖u‖) := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_real]
  simp only [Real.norm_eq_abs, abs_of_pos hq]

end Winding

end RiemannHypothesis.DressingWinding
