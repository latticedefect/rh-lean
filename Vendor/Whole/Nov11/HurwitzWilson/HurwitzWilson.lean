-- MOVED from intake/raw/plans_2026-11-11/hurwitz_wilson/HurwitzWilson.lean@b7e95cc6c (whole file, raw).
import Vendor.Whole.Nov11.YangmillsYm.Nonnegative
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# A Wilson action on the Hurwitz lattice, and the positivity of its crossing weight

The Hurwitz lattice in doubled coordinates is `{y ∈ ℤ⁴ : all yᵢ of one parity}`, its 24 shortest vectors (`units`) are
`±2eᵢ` and `(±1, ±1, ±1, ±1)`; a link joins `y` and `y + u`, and the smallest plaquettes are the triangles
`{y, y + u, y + w}` with `w − u` also a unit (`tri_iff`: exactly when `⟨u, w⟩ = 2`). The Wilson action puts
`β (1 − Re Tr U_△ / m)` on each triangle, `U_△` the ordered product of the link matrices.

* **Geometry** (finite computations, `decide`). `units_norm`, `tri_iff`, `tri_partners` (each link lies in 8 triangles
  at each end), `θ_units` (the reflection `θ y = (−y₁, y₂, y₃, y₄)` permutes the units), `no_plane_triangle` (no triangle
  lies in the plane `y₁ = 0`), `crossing_link_partners` (the link `2e₁` lies in the 8 triangles with third vertex
  `(1, ±1, ±1, ±1)`), and **`crossing_classification`**: every triangle with vertices on both sides of the plane has one
  vertex on the plane and two vertices at `y₁ = −1` and `y₁ = 1` joined by the link `2e₁`, so mirror images.
* **The crossing weight.** With the crossing links `x → θx` set to `1` (they form a matching, so a gauge transformation
  on the positive side does it), a crossing triangle's holonomy is `(θb)† b`, `b` its positive-side link and `θb` the
  mirror. `overlap_nnKernel` (`Re Tr(A B†)` is a positive kernel) and **`crossing_boltzmann_nnKernel`**: for `β ≥ 0`
  the Boltzmann weight `exp(−β Σ_t (1 − Re Tr((b'_t)† b_t)/m))` of any finite set of crossing triangles is an
  `NNKernel` (OpenAI's Yang–Mills submission, `YM/Analysis/Nonnegative.lean`) in the positive-half links `b` and their
  mirrors `b'`. `triangle_trace_gauge`: the triangle trace is gauge invariant.

The measure-level reflection positivity (product Haar measure on a finite Hurwitz torus, the gauge fixing, the
integration against positive-half observables) is not formalised here.
-/

set_option autoImplicit false
noncomputable section

namespace RH.HurwitzWilson

open Matrix
open scoped ComplexOrder

/-! ## The lattice in doubled coordinates -/

/-- `ℤ⁴`, doubled coordinates of the Hurwitz lattice. -/
abbrev Z4 := ℤ × ℤ × ℤ × ℤ

/-- `⟨u, v⟩` on `ℤ⁴`. -/
def dotZ (u v : Z4) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- The 24 shortest vectors: `±2eᵢ` and `(±1, ±1, ±1, ±1)`. -/
def units : List Z4 :=
  [(2, 0, 0, 0), (-2, 0, 0, 0), (0, 2, 0, 0), (0, -2, 0, 0),
   (0, 0, 2, 0), (0, 0, -2, 0), (0, 0, 0, 2), (0, 0, 0, -2),
   (1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
   (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1),
   (-1, 1, 1, 1), (-1, 1, 1, -1), (-1, 1, -1, 1), (-1, 1, -1, -1),
   (-1, -1, 1, 1), (-1, -1, 1, -1), (-1, -1, -1, 1), (-1, -1, -1, -1)]

theorem units_length : units.length = 24 := rfl

theorem units_nodup : units.Nodup := by decide

/-- Every unit has `|u|² = 4` (norm one in ordinary coordinates). -/
theorem units_norm : ∀ u ∈ units, dotZ u u = 4 := by decide

/-- `w − u` is a unit exactly when `⟨u, w⟩ = 2`: the triangles. -/
theorem tri_iff : ∀ u ∈ units, ∀ w ∈ units, (w - u ∈ units ↔ dotZ u w = 2) := by decide

/-- Each unit `u` has exactly 8 triangle partners `w`. -/
theorem tri_partners : ∀ u ∈ units, (units.filter fun w => dotZ u w = 2).length = 8 := by decide

/-- The reflection through the plane `y₁ = 0`. -/
def θ (y : Z4) : Z4 := (-y.1, y.2.1, y.2.2.1, y.2.2.2)

theorem θ_units : ∀ u ∈ units, θ u ∈ units := by decide

theorem θ_dot (u v : Z4) : dotZ (θ u) (θ v) = dotZ u v := by
  simp only [θ, dotZ]
  ring

/-- No triangle lies in the plane `y₁ = 0`. -/
theorem no_plane_triangle : ∀ u ∈ units, ∀ w ∈ units, u.1 = 0 → w.1 = 0 → dotZ u w ≠ 2 := by decide

/-- The link `2e₁` lies in exactly the 8 triangles with third vertex `(1, ±1, ±1, ±1)`. -/
theorem crossing_link_partners :
    units.filter (fun w => dotZ (2, 0, 0, 0) w = 2) =
      [(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, -1, 1), (1, 1, -1, -1),
       (1, -1, 1, 1), (1, -1, 1, -1), (1, -1, -1, 1), (1, -1, -1, -1)] := by decide

theorem units_first_bound : ∀ u ∈ units, -2 ≤ u.1 ∧ u.1 ≤ 2 := by decide

/-- The vertex offsets of the triangle based at `x`: `0`, `u`, `w`. -/
def offsets (u w : Z4) : List Z4 := [0, u, w]

/-- The triangle based at a site with first coordinate `a` has vertices on both sides of the plane. -/
def Crosses (a : ℤ) (u w : Z4) : Prop :=
  (∃ p ∈ offsets u w, a + p.1 < 0) ∧ (∃ p ∈ offsets u w, 0 < a + p.1)

instance (a : ℤ) (u w : Z4) : Decidable (Crosses a u w) := by unfold Crosses; infer_instance

/-- The shape of a crossing triangle: a vertex on the plane, and two vertices at `y₁ = −1` and `y₁ = 1` that differ by
`2e₁`. -/
def CrossShape (a : ℤ) (u w : Z4) : Prop :=
  (∃ r ∈ offsets u w, a + r.1 = 0) ∧
    ∃ p ∈ offsets u w, ∃ q ∈ offsets u w, a + p.1 = -1 ∧ a + q.1 = 1 ∧ q - p = (2, 0, 0, 0)

instance (a : ℤ) (u w : Z4) : Decidable (CrossShape a u w) := by unfold CrossShape; infer_instance

theorem crossing_classification_near :
    ∀ a ∈ [(-2 : ℤ), -1, 0, 1, 2], ∀ u ∈ units, ∀ w ∈ units, dotZ u w = 2 → Crosses a u w →
      CrossShape a u w := by decide

/-- **Every crossing triangle has the mirror shape.** For a triangle `{x, x + u, x + w}` (`u, w` units,
`⟨u, w⟩ = 2`, `x₁ = a`) with vertices on both sides of `y₁ = 0`: one vertex lies on the plane and the other two lie at
`y₁ = −1` and `y₁ = 1` and differ by `2e₁`, so they are mirror images under `θ`. Proof path: the crossing part of the
Wilson action is a sum over the links `x → θx` and the triangles through them. -/
theorem crossing_classification (a : ℤ) {u w : Z4} (hu : u ∈ units) (hw : w ∈ units) (ht : dotZ u w = 2)
    (hc : Crosses a u w) : CrossShape a u w := by
  have hbu := units_first_bound u hu
  have hbw := units_first_bound w hw
  by_cases ha : -2 ≤ a ∧ a ≤ 2
  · have hmem : a ∈ [(-2 : ℤ), -1, 0, 1, 2] := by
      obtain ⟨h1, h2⟩ := ha
      have : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases this with h | h | h | h | h <;> simp [h]
    exact crossing_classification_near a hmem u hu w hw ht hc
  · exfalso
    obtain ⟨⟨p, hp, hp0⟩, ⟨q, hq, hq0⟩⟩ := hc
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    all_goals (try simp only [Prod.fst_zero] at hp0 hq0)
    all_goals omega

/-! ## The Wilson weight of a triangle -/

variable {m : ℕ}

/-- The Wilson term `1 − Re Tr U / m` of a plaquette with holonomy `U`. -/
def wilsonTerm (U : Matrix (Fin m) (Fin m) ℂ) : ℝ := 1 - (U.trace).re / m

/-- The trace of a triangle's holonomy is gauge invariant. -/
theorem triangle_trace_gauge (g₁ g₂ g₃ U₁₂ U₂₃ U₃₁ : Matrix (Fin m) (Fin m) ℂ)
    (h₁ : star g₁ * g₁ = 1) (h₂ : star g₂ * g₂ = 1) (h₃ : star g₃ * g₃ = 1) :
    ((g₁ * U₁₂ * star g₂) * (g₂ * U₂₃ * star g₃) * (g₃ * U₃₁ * star g₁)).trace = (U₁₂ * U₂₃ * U₃₁).trace := by
  have e : (g₁ * U₁₂ * star g₂) * (g₂ * U₂₃ * star g₃) * (g₃ * U₃₁ * star g₁) =
      g₁ * (U₁₂ * (star g₂ * g₂) * U₂₃ * (star g₃ * g₃) * U₃₁) * star g₁ := by
    simp only [Matrix.mul_assoc]
  rw [e, h₂, h₃, Matrix.mul_one, Matrix.mul_one, trace_mul_comm, ← Matrix.mul_assoc, h₁, Matrix.one_mul]

/-! ## The crossing weight is a positive kernel -/

/-- `Re Tr(A B†)` is a positive kernel on matrices (the Frobenius real inner product). -/
theorem overlap_nnKernel :
    YM.Analysis.NNKernel fun A B : Matrix (Fin m) (Fin m) ℂ => (((A * star B).trace.re : ℝ) : ℂ) := by
  let P (i j : Fin m) (A : Matrix (Fin m) (Fin m) ℂ) : ℂ := (((A i j).re : ℝ) : ℂ)
  let Q (i j : Fin m) (A : Matrix (Fin m) (Fin m) ℂ) : ℂ := (((A i j).im : ℝ) : ℂ)
  let K (i j : Fin m) (A B : Matrix (Fin m) (Fin m) ℂ) : ℂ := star (P i j A) * P i j B + star (Q i j A) * Q i j B
  have hK : ∀ i j, YM.Analysis.NNKernel (K i j) := fun i j =>
    (YM.Analysis.NNKernel.gram (P i j)).plus (YM.Analysis.NNKernel.gram (Q i j))
  convert YM.Analysis.NNKernel.adds (fun i A B => ∑ j, K i j A B) Finset.univ
    (fun i _ => YM.Analysis.NNKernel.adds (K i) Finset.univ fun j _ => hK i j) using 1
  funext A B
  simp [Matrix.trace, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Complex.mul_re, K, P, Q]

/-- **The Boltzmann weight of the crossing triangles is a positive kernel.** For `β ≥ 0` and a finite set `T` of crossing
triangles, `(b, b') ↦ exp(−β Σ_t (1 − Re Tr((b'_t)† b_t)/m))` is an `NNKernel`, `b_t` the positive-side link of the
triangle `t` and `b'_t` its mirror. Proof path: the positivity of the Wilson weight across the reflection plane, the
step the submission's `YM.Slice.reflected_positive` rests on, for the Hurwitz lattice. -/
theorem crossing_boltzmann_nnKernel {T : Type*} [Fintype T] {β : ℝ} (hβ : 0 ≤ β) :
    YM.Analysis.NNKernel fun b b' : T → Matrix (Fin m) (Fin m) ℂ =>
      Complex.exp (((-β * ∑ t, wilsonTerm (star (b' t) * b t)) : ℝ) : ℂ) := by
  have hone : ∀ t : T, YM.Analysis.NNKernel fun b b' : T → Matrix (Fin m) (Fin m) ℂ =>
      (((b t * star (b' t)).trace.re : ℝ) : ℂ) := fun t =>
    (overlap_nnKernel (m := m)).titled (fun b : T → Matrix (Fin m) (Fin m) ℂ => b t)
  have hsum : YM.Analysis.NNKernel fun b b' : T → Matrix (Fin m) (Fin m) ℂ =>
      ∑ t, (((b t * star (b' t)).trace.re : ℝ) : ℂ) :=
    YM.Analysis.NNKernel.adds (fun (t : T) (b b' : T → Matrix (Fin m) (Fin m) ℂ) =>
      (((b t * star (b' t)).trace.re : ℝ) : ℂ)) Finset.univ fun t _ => hone t
  have hc : (0 : ℂ) ≤ ((β / m : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]
    positivity
  have hexp := (hsum.scaled hc).exp
  have hconst : (0 : ℂ) ≤ ((Real.exp (-β * Fintype.card T) : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]
    positivity
  have hfun : (fun b b' : T → Matrix (Fin m) (Fin m) ℂ =>
      Complex.exp (((-β * ∑ t, wilsonTerm (star (b' t) * b t)) : ℝ) : ℂ)) =
      fun b b' => ((Real.exp (-β * Fintype.card T) : ℝ) : ℂ) *
        Complex.exp (((β / m : ℝ) : ℂ) * ∑ t, (((b t * star (b' t)).trace.re : ℝ) : ℂ)) := by
    funext b b'
    have htr : ∀ t, (star (b' t) * b t).trace = (b t * star (b' t)).trace := fun t => trace_mul_comm _ _
    have hr : -β * ∑ t, wilsonTerm (star (b' t) * b t) =
        -β * Fintype.card T + (β / m) * ∑ t, (b t * star (b' t)).trace.re := by
      simp only [wilsonTerm, htr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, ← Finset.sum_div]
      ring
    rw [hr, Complex.ofReal_add, Complex.exp_add, Complex.ofReal_exp]
    push_cast
    ring
  rw [hfun]
  exact hexp.scaled hconst

end RH.HurwitzWilson

#print axioms RH.HurwitzWilson.units_norm
#print axioms RH.HurwitzWilson.tri_iff
#print axioms RH.HurwitzWilson.tri_partners
#print axioms RH.HurwitzWilson.θ_units
#print axioms RH.HurwitzWilson.no_plane_triangle
#print axioms RH.HurwitzWilson.crossing_link_partners
#print axioms RH.HurwitzWilson.crossing_classification
#print axioms RH.HurwitzWilson.triangle_trace_gauge
#print axioms RH.HurwitzWilson.overlap_nnKernel
#print axioms RH.HurwitzWilson.crossing_boltzmann_nnKernel
