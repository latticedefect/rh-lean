import Mathlib
import Vendor.Oct31.ThermoPacking
import Vendor.Oct31.ThermoCore
import Vendor.Whole.Nov18.JitterbugStates
import Vendor.Whole.Dec13.PhaseIndependence.GoldenWick
import Vendor.Whole.Dec13.BoostRotation.BoostRotation
import Vendor.Whole.Dec14.CodeDescent.CodeDescent
import Vendor.Whole.Dec14.LucasDiophantine.LucasDiophantine

/-!
# The jitterbug: one twist folds the cuboctahedron through the icosahedron to the octahedron

Tom, 2026-12-14: "wick fold unfold?", then "Yes, build it".

The twist family `P(t)` (`P`) is the twelve points `(0, ±1, ±t)` and their cyclic shifts, `t ≥ 0`.

* **The family** (§1–§2). `P(1)` is the tree's cuboctahedron at the same scale, the twelve minimal vectors of `D₃`
  (`P_one_eq_D3_min`, through `Thermo47.D3_min_eq_cuboct`); `P(0)` is the octahedron with each vertex counted twice
  (`P_zero`); as a set `P(t)` is the jitterbug-states module's `config 1 t` (`P_eq_config`). Its eight triangles
  `diag(e)·{(0, 1, t), (t, 0, 1), (1, t, 0)}` (`tri`) lie in `P(t)` (`tri_mem_P`) and are equilateral for every `t`,
  squared edge `2(t² − t + 1)` (`tri_equilateral`, from `RH.JitterbugStates.triangle_rigid`).
* **Angles** (§3). Triangle neighbours have cosine `t/(1 + t²)` (`cos_tri`): `1/2` at the cuboctahedron
  (`cos_tri_one`), `1/√5` at `t = φ^{±1}` (`cos_tri_golden`), where a fifth neighbour joins at the same angle
  (`cos_fifth_golden`, `edge_eq_mirror_iff`). For `t ≥ 0` the twelve points span six equiangular lines exactly at
  `t = φ⁻¹, φ` (`equiangular_iff`): the icosahedron. `P(1)` is a kissing configuration (`cuboct_kissing`, from
  `Thermo47.cuboct_kissing`).
* **Designs, by moments** (§4; `IsDesign`, `sphereMoment`). `P(t)` is a spherical 3-design for every `t`
  (`isDesign_three`); it is a 5-design exactly when `Σ x⁴ = 3 Σ x²y²`, i.e. `4(1 + t⁴) = 12t²`, `t⁴ − 3t² + 1 = 0`,
  `t² + t⁻² = 3`, `t = φ^{±1}` (`isDesign_five_iff`, `isDesign_four_iff`, `isDesign_five_iff_seed`, `golden_iff`); it is
  never a 6-design (`not_isDesign_six`). On the fold `t ∈ [0, 1]` the unfold to a 5-design happens at exactly one
  twist, `φ⁻¹` (`unfold_unique`). The definition is checked against the classical table: octahedron and cube are
  3-designs and not 4-designs (`octa_design`, `cube_design`).
* **The Lucas orbit** (§5). The design condition `t² + t⁻² = 3` is the seed of the tree's orbit `λ ↦ λ² − 2`:
  `t^{2^{k+1}} + t^{−2^{k+1}} = cheb 3 k = L_{2^{k+1}}` (`twist_orbit`, `twist_orbit_lucas`, through
  `Thermo47.cheb3_eq_lucas`), so `3, 7, 47, 2207` and `47 = t⁸ + t⁻⁸` (`twist_forty_seven`, `forty_seven_of_design`,
  agreeing with `Thermo47.forty_seven_golden`); more generally `t^{2n} + t^{−2n} = V_n(3, 1) = L_{2n}`
  (`twist_lucas`, `lucasV_three_one`, with `RH.LucasDiophantine`); the tree's two Lucas sequences agree
  (`lucas_agree`).
* **The design ladder** (§6, a parallel, not a map). `design_ladder`: the cuboctahedron is a 3-design and not a
  4-design, beside Hamming's `S(3, 4, 8)`; the icosahedron is a 5-design and not a 6-design, beside Golay's
  `S(5, 8, 24)` (`RH.CodeDescent.ham_steiner`, `golay_steiner`).
* **Wick** (§7). The twist `t > 0` is the boost of `RH.BoostRotation` at `q = t⁻²`, rapidity `η = −log t`
  (`rapidity_twist`). The mirror pair `(0, 1, ±t)` has circular cosine `tanh η` (`cos_mirror_eq_tanh`) and sine
  `sech η` (`sin_mirror_eq_sech`); triangle neighbours have cosine `1/(2 cosh η)` (`cos_tri_eq_sech`). The 5-design
  condition is `sinh² η = 1/4` (`seed_iff_sinh`), i.e. `|η| = log φ` (`isDesign_five_iff_rapidity`). At `t = φ⁻¹`
  the rapidity is `log φ`, `sinh = 1/2` (`euler_bridge`), and its velocity `tanh(log φ) = 1/√5 = cos θ₅` is the cosine
  of every pair of neighbours of the folded icosahedron, which meet at exactly `θ₅` (`golden_wick`). At the
  cuboctahedron the boost is at rest (`cuboct_at_rest`).
* **Fuller's jitterbug** (§8). For every `t`, scaled to edge `√2`, the eight triangles of `P(t)` are the
  cuboctahedron's triangles moved by one symmetric screw: a rotation in `SO(3)` about `(1, 1, 1)` and a slide along
  it, reflected into each octant, hinged at the twelve vertices (`P_is_screw`); each triangle turns about its own
  axis `e` (`screw_own_axis`). Conversely every hinged symmetric screw state has its twelve vertices on the curve
  `x² − xy + y² = 1` (`screw_classification`, using that a rotation about the axis commutes with the `120°` turn,
  `rot_commute`) and similar to `P(t)` for some `t ≥ 0` (`config_similar_P`). Together: `fuller_jitterbug`. The
  twist angle is `cos θ = (1 + t)/(2√(t² − t + 1))` (`twist_cos`), the thesis's face-twist formula
  (`twist_cos_sq`, `RH.JitterbugStates.faceTwist_cub`), `cos² θ = (7 + 3√5)/16` at `t = φ` (`twist_cos_sq_golden`).

What "Fuller's jitterbug" means here is the symmetric motion: the triangle of octant `e` is the mirror image
`diag(e)` of the triangle of `(+, +, +)`, turned about and slid along its own axis, hinged across the coordinate
mirrors. The free hinged mechanism of eight rigid triangles without that symmetry is not treated.

Cited, not proved: the sphere averages `(a − 1)‼(b − 1)‼(c − 1)‼/(a + b + c + 1)‼` (used as the definition of a design;
Delsarte–Goethals–Seidel 1977); that the six diagonals of the icosahedron are the only six equiangular lines in `ℝ³`
up to isometry (Haantjes 1948, Lemmens–Seidel 1973); Assmus–Mattson and Venkov (§6 is a parallel only).
Mathlib and the tree only; written fresh. Pin: rh-lean's (Lean v4.33.1, Mathlib `0df444a`).
-/

set_option autoImplicit false

namespace RH.Jitterbug

open Real Matrix
open scoped goldenRatio

/-! ## 1. The family -/

/-- A point of space `ℝ³`, as in `RH.JitterbugStates`. -/
abbrev V3 := Fin 3 → ℝ

/-- The dot product in coordinates. -/
theorem dot_eq (v w : V3) : v ⬝ᵥ w = v 0 * w 0 + v 1 * w 1 + v 2 * w 2 := by
  simp [dotProduct, Fin.sum_univ_three]

/-- **The twist family** `P(t)`: the twelve points `(0, ±1, ±t)` and their cyclic shifts `(±t, 0, ±1)`,
`(±1, ±t, 0)`, in that order, the signs running `(+, +), (+, −), (−, +), (−, −)`. It is a list, so at `t = 0` each
vertex of the octahedron is counted twice (`P_zero`). `P φ` is the usual coordinates of the icosahedron. -/
def P (t : ℝ) : List V3 :=
  [![0, 1, t], ![0, 1, -t], ![0, -1, t], ![0, -1, -t],
   ![t, 0, 1], ![-t, 0, 1], ![t, 0, -1], ![-t, 0, -1],
   ![1, t, 0], ![1, -t, 0], ![-1, t, 0], ![-1, -t, 0]]

theorem P_length (t : ℝ) : (P t).length = 12 := rfl

theorem mem_P {t : ℝ} {v : V3} :
    v ∈ P t ↔ v = ![0, 1, t] ∨ v = ![0, 1, -t] ∨ v = ![0, -1, t] ∨ v = ![0, -1, -t] ∨
      v = ![t, 0, 1] ∨ v = ![-t, 0, 1] ∨ v = ![t, 0, -1] ∨ v = ![-t, 0, -1] ∨
      v = ![1, t, 0] ∨ v = ![1, -t, 0] ∨ v = ![-1, t, 0] ∨ v = ![-1, -t, 0] := by
  simp [P]

/-- Every point of `P(t)` has squared length `1 + t²`. -/
theorem norm_of_mem_P {t : ℝ} {v : V3} (hv : v ∈ P t) : v ⬝ᵥ v = 1 + t ^ 2 := by
  rw [mem_P] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dotProduct, Fin.sum_univ_three] <;> ring

/-- `P(t)` is antipodal. -/
theorem neg_mem_P {t : ℝ} {v : V3} (hv : v ∈ P t) : -v ∈ P t := by
  rw [mem_P] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [P]

/-- As a set, `P(t)` is the configuration `RH.JitterbugStates.config 1 t` of the jitterbug-states module. -/
theorem P_eq_config (t : ℝ) : {v | v ∈ P t} = JitterbugStates.config 1 t := by
  ext v
  simp only [Set.mem_ofPred_eq, mem_P, JitterbugStates.config]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨1, t, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨1, -t, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨-1, t, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩
    · exact ⟨-1, -t, Or.inr rfl, Or.inr rfl, Or.inl rfl⟩
    · exact ⟨1, t, Or.inl rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨1, -t, Or.inl rfl, Or.inr rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨-1, t, Or.inr rfl, Or.inl rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨-1, -t, Or.inr rfl, Or.inr rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨1, t, Or.inl rfl, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨1, -t, Or.inl rfl, Or.inr rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨-1, t, Or.inr rfl, Or.inl rfl, Or.inr (Or.inr rfl)⟩
    · exact ⟨-1, -t, Or.inr rfl, Or.inr rfl, Or.inr (Or.inr rfl)⟩
  · rintro ⟨a, b, ha, hb, hv⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> simp

/-- **`t = 1` is the tree's cuboctahedron**, at the same scale: the points of `P(1)` are the twelve minimal vectors of
`D₃` (FCC), `Thermo47.D3shell 2`, which is `Thermo47.cuboct` (`Thermo47.D3_min_eq_cuboct`). -/
theorem P_one_eq_D3_min (v : V3) :
    v ∈ P 1 ↔ ∃ w ∈ Thermo47.D3shell 2, v = ![(w.1 : ℝ), (w.2.1 : ℝ), (w.2.2 : ℝ)] := by
  rw [Thermo47.D3_min_eq_cuboct_vendored, mem_P]
  simp only [Thermo47.cuboct, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(0, 1, 1), by simp, by simp⟩
    · exact ⟨(0, 1, -1), by simp, by simp⟩
    · exact ⟨(0, -1, 1), by simp, by simp⟩
    · exact ⟨(0, -1, -1), by simp, by simp⟩
    · exact ⟨(1, 0, 1), by simp, by simp⟩
    · exact ⟨(-1, 0, 1), by simp, by simp⟩
    · exact ⟨(1, 0, -1), by simp, by simp⟩
    · exact ⟨(-1, 0, -1), by simp, by simp⟩
    · exact ⟨(1, 1, 0), by simp, by simp⟩
    · exact ⟨(1, -1, 0), by simp, by simp⟩
    · exact ⟨(-1, 1, 0), by simp, by simp⟩
    · exact ⟨(-1, -1, 0), by simp, by simp⟩
  · rintro ⟨w, hw, rfl⟩
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `P(1)` has as many points as the tree's cuboctahedron. -/
theorem P_one_card : (P 1).length = Thermo47.cuboct.card := by
  rw [Thermo47.cuboct_card_vendored]; rfl

/-- The octahedron: the six points `±eᵢ`. -/
def octa : List V3 := [![0, 1, 0], ![0, -1, 0], ![0, 0, 1], ![0, 0, -1], ![1, 0, 0], ![-1, 0, 0]]

/-- **`t = 0` is the octahedron, each vertex counted twice.** -/
theorem P_zero : P 0 = octa.flatMap fun v => [v, v] := by
  simp [P, octa]

/-! ## 2. The eight triangles -/

/-- The base triangle at twist `t`: the point `(0, 1, t)` and its two cyclic shifts. -/
def base (t : ℝ) : Fin 3 → V3 := ![![0, 1, t], ![t, 0, 1], ![1, t, 0]]

/-- A sign triple, one sign per coordinate: the eight octants. -/
def Signs (e : V3) : Prop := ∀ i, e i = 1 ∨ e i = -1

theorem Signs.sq {e : V3} (he : Signs e) (i : Fin 3) : e i ^ 2 = 1 := by
  rcases he i with h | h <;> rw [h] <;> norm_num

/-- **The jitterbug triangle** of the octant `e`: the base triangle reflected by `diag(e)`, with vertices
`(0, e₁, e₂t)`, `(e₀t, 0, e₂)`, `(e₀, e₁t, 0)`. -/
noncomputable def tri (t : ℝ) (e : V3) (k : Fin 3) : V3 := diagonal e *ᵥ base t k

theorem diag_vec3 (e : V3) (a b c : ℝ) : diagonal e *ᵥ ![a, b, c] = ![e 0 * a, e 1 * b, e 2 * c] := by
  ext i; fin_cases i <;> simp [mulVec_diagonal]

theorem tri_eq (t : ℝ) (e : V3) :
    tri t e 0 = ![0, e 1, e 2 * t] ∧ tri t e 1 = ![e 0 * t, 0, e 2] ∧ tri t e 2 = ![e 0, e 1 * t, 0] := by
  simp [tri, base, diag_vec3]

/-- Every vertex of every jitterbug triangle is a point of `P(t)`. -/
theorem tri_mem_P {e : V3} (he : Signs e) (t : ℝ) (k : Fin 3) : tri t e k ∈ P t := by
  obtain ⟨h0, h1, h2⟩ := tri_eq t e
  rcases he 0 with a | a <;> rcases he 1 with b | b <;> rcases he 2 with c | c <;> fin_cases k <;>
    simp [h0, h1, h2, a, b, c, mem_P]

/-- The squared edge of the jitterbug triangles, `2(t² − t + 1)`. -/
def edgeSq (t : ℝ) : ℝ := 2 * (t ^ 2 - t + 1)

/-- The edge of the jitterbug triangles, `√(2(t² − t + 1))`. -/
noncomputable def edge (t : ℝ) : ℝ := √(edgeSq t)

theorem edgeSq_pos (t : ℝ) : 0 < edgeSq t := by
  unfold edgeSq; nlinarith [sq_nonneg (t - 1 / 2)]

theorem edge_sq (t : ℝ) : edge t ^ 2 = edgeSq t := Real.sq_sqrt (edgeSq_pos t).le

/-- **The eight triangles are equilateral for every `t`**, with squared edge `2(t² − t + 1)`: the jitterbug-states
module's `triangle_rigid` at `x = 1`, `y = t`. -/
theorem tri_equilateral (t : ℝ) {e : V3} (he : Signs e) :
    JitterbugStates.d2 (tri t e 0) (tri t e 1) = edgeSq t ∧
      JitterbugStates.d2 (tri t e 1) (tri t e 2) = edgeSq t ∧
      JitterbugStates.d2 (tri t e 2) (tri t e 0) = edgeSq t := by
  obtain ⟨h0, h1, h2⟩ := tri_eq t e
  have hA : tri t e 0 = JitterbugStates.cornerA 1 t (e 1) (e 2) := by
    rw [h0]; simp [JitterbugStates.cornerA]
  have hB : tri t e 1 = JitterbugStates.cornerB 1 t (e 0) (e 2) := by
    rw [h1]; simp [JitterbugStates.cornerB]
  have hC : tri t e 2 = JitterbugStates.cornerC 1 t (e 0) (e 1) := by
    rw [h2]; simp [JitterbugStates.cornerC]
  have hj : 2 * JitterbugStates.jnorm 1 t = edgeSq t := by simp [JitterbugStates.jnorm, edgeSq]; ring
  obtain ⟨r1, r2, r3⟩ := JitterbugStates.triangle_rigid 1 t (e 0) (e 1) (e 2) (he.sq 0) (he.sq 1) (he.sq 2)
  rw [hA, hB, hC, ← hj]
  exact ⟨r1, r2, r3⟩

/-- The edge at the three named states: `√2` at the cuboctahedron and the octahedron, `2/φ` at `t = φ⁻¹`, `2` at
`t = φ`. -/
theorem edgeSq_values : edgeSq 1 = 2 ∧ edgeSq 0 = 2 ∧ edgeSq φ⁻¹ = (2 * φ⁻¹) ^ 2 ∧ edgeSq φ = 2 ^ 2 := by
  have h := Real.goldenRatio_sq
  have hi : φ⁻¹ = φ - 1 := JitterbugStates.inv_gold_eq
  refine ⟨by norm_num [edgeSq], by norm_num [edgeSq], ?_, ?_⟩
  · rw [edgeSq, hi]; linear_combination (-2 : ℝ) * h
  · rw [edgeSq]; linear_combination 2 * h

/-- The squared distance between the mirror pair `(0, 1, t)`, `(0, 1, −t)` is `(2t)²`, and the jitterbug edge equals
it exactly when `t² + t − 1 = 0`: there the thirty edges of the icosahedron are equal. -/
theorem edge_eq_mirror_iff (t : ℝ) :
    JitterbugStates.d2 ![0, 1, t] ![0, 1, -t] = (2 * t) ^ 2 ∧ (edgeSq t = (2 * t) ^ 2 ↔ t ^ 2 + t - 1 = 0) := by
  refine ⟨?_, ?_⟩
  · simp [JitterbugStates.d2, Fin.sum_univ_three]; ring
  · rw [edgeSq]
    constructor
    · intro h; linear_combination (-1 / 2 : ℝ) * h
    · intro h; linear_combination (-2 : ℝ) * h

/-! ## 3. The golden twists and the angles -/

/-- `t⁴ − 3t² + 1 = (t − φ)(t − ψ)(t − φ⁻¹)(t + φ)`. -/
theorem seed_factor (t : ℝ) : t ^ 4 - 3 * t ^ 2 + 1 = (t - φ) * (t - ψ) * (t - φ⁻¹) * (t + φ) := by
  have h5 : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.inv_goldenRatio, Real.goldenRatio, Real.goldenConj]
  linear_combination (t ^ 2 / 2 - (3 + √5 ^ 2) / 16) * h5

/-- **The golden twists**: for `t ≥ 0`, `t⁴ − 3t² + 1 = 0` exactly at `t = φ⁻¹` and `t = φ`. -/
theorem golden_iff {t : ℝ} (ht : 0 ≤ t) : t ^ 4 - 3 * t ^ 2 + 1 = 0 ↔ t = φ⁻¹ ∨ t = φ := by
  rw [seed_factor]
  have hψ : ψ < 0 := Real.goldenConj_neg
  have hφ : 0 < φ := Real.goldenRatio_pos
  constructor
  · intro h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · right; linarith
        · exfalso; linarith
      · left; linarith
    · exfalso; linarith
  · rintro (rfl | rfl) <;> simp

/-- The seed of the Lucas orbit: for `t ≠ 0`, `t² + t⁻² = 3` is `t⁴ − 3t² + 1 = 0`. -/
theorem seed_iff {t : ℝ} (ht : t ≠ 0) : t ^ 2 + (t ^ 2)⁻¹ = 3 ↔ t ^ 4 - 3 * t ^ 2 + 1 = 0 := by
  have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  constructor
  · intro h
    have := congrArg (· * t ^ 2) h
    simp only [add_mul, inv_mul_cancel₀ h2] at this
    linear_combination this
  · intro h
    field_simp
    linear_combination h

theorem pos_of_golden {t : ℝ} (h : t = φ⁻¹ ∨ t = φ) : 0 < t := by
  rcases h with rfl | rfl
  · exact inv_pos.2 Real.goldenRatio_pos
  · exact Real.goldenRatio_pos

/-- At a golden twist `1 + t² = √5 t`. -/
theorem golden_norm {t : ℝ} (h0 : 0 < t) (h : t ^ 4 - 3 * t ^ 2 + 1 = 0) : 1 + t ^ 2 = √5 * t := by
  have hsq : (1 + t ^ 2) ^ 2 = 5 * t ^ 2 := by linear_combination h
  rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + t ^ 2), hsq, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq h0.le]

/-- The cosine of the angle between two points. -/
noncomputable def cosine (v w : V3) : ℝ := v ⬝ᵥ w / (√(v ⬝ᵥ v) * √(w ⬝ᵥ w))

theorem cosine_of_mem {t : ℝ} {v w : V3} (hv : v ∈ P t) (hw : w ∈ P t) :
    cosine v w = v ⬝ᵥ w / (1 + t ^ 2) := by
  rw [cosine, norm_of_mem_P hv, norm_of_mem_P hw, Real.mul_self_sqrt (by positivity)]

/-- **Neighbours along a jitterbug triangle** make the cosine `t/(1 + t²)`, for every `t` and all three edges of all
eight triangles. -/
theorem cos_tri (t : ℝ) {e : V3} (he : Signs e) :
    cosine (tri t e 0) (tri t e 1) = t / (1 + t ^ 2) ∧ cosine (tri t e 1) (tri t e 2) = t / (1 + t ^ 2) ∧
      cosine (tri t e 2) (tri t e 0) = t / (1 + t ^ 2) := by
  have m := tri_mem_P he t
  obtain ⟨h0, h1, h2⟩ := tri_eq t e
  rw [cosine_of_mem (m 0) (m 1), cosine_of_mem (m 1) (m 2), cosine_of_mem (m 2) (m 0), h0, h1, h2]
  simp only [dot_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1
  · linear_combination t * he.sq 2
  · linear_combination t * he.sq 0
  · linear_combination t * he.sq 1

/-- **At the cuboctahedron neighbours have cosine `1/2`.** -/
theorem cos_tri_one {e : V3} (he : Signs e) : cosine (tri 1 e 0) (tri 1 e 1) = 1 / 2 := by
  rw [(cos_tri 1 he).1]; norm_num

/-- **At a golden twist neighbours have cosine `1/√5`**, for `t = φ⁻¹` and `t = φ`. -/
theorem cos_tri_golden {t : ℝ} (ht : t = φ⁻¹ ∨ t = φ) {e : V3} (he : Signs e) :
    cosine (tri t e 0) (tri t e 1) = 1 / √5 := by
  have h0 := pos_of_golden ht
  have hs := (golden_iff h0.le).2 ht
  rw [(cos_tri t he).1, golden_norm h0 hs]
  field_simp

/-- The mirror pair `(0, 1, t)`, `(0, 1, −t)` has cosine `(1 − t²)/(1 + t²)`. -/
theorem cos_mirror (t : ℝ) : cosine ![0, 1, t] ![0, 1, -t] = (1 - t ^ 2) / (1 + t ^ 2) := by
  rw [cosine_of_mem (t := t) (by simp [mem_P]) (by simp [mem_P]), dot_eq]
  simp; ring

/-- The pair `(0, 1, t)`, `(0, −1, t)` has cosine `(t² − 1)/(1 + t²)`. -/
theorem cos_mirror' (t : ℝ) : cosine ![0, 1, t] ![0, -1, t] = (t ^ 2 - 1) / (1 + t ^ 2) := by
  rw [cosine_of_mem (t := t) (by simp [mem_P]) (by simp [mem_P]), dot_eq]
  simp; ring

/-- **The fifth neighbour.** At `t = φ⁻¹` the mirror pair, and at `t = φ` the pair `(0, 1, φ)`, `(0, −1, φ)`, also
has cosine `1/√5`: each point gains a fifth neighbour, and the folded configuration is the icosahedron. -/
theorem cos_fifth_golden :
    cosine ![0, 1, φ⁻¹] ![0, 1, -φ⁻¹] = 1 / √5 ∧ cosine ![0, 1, φ] ![0, -1, φ] = 1 / √5 := by
  have hφ := Real.goldenRatio_pos
  have hi : φ⁻¹ = φ - 1 := JitterbugStates.inv_gold_eq
  have hsq := Real.goldenRatio_sq
  refine ⟨?_, ?_⟩
  · rw [cos_mirror]
    have h0 : 0 < φ⁻¹ := inv_pos.2 hφ
    have hs := (golden_iff h0.le).2 (Or.inl rfl)
    have e1 : 1 - φ⁻¹ ^ 2 = φ⁻¹ := by rw [hi]; linear_combination (-1 : ℝ) * hsq
    rw [e1, golden_norm h0 hs]; field_simp
  · rw [cos_mirror']
    have hs := (golden_iff hφ.le).2 (Or.inr rfl)
    have e1 : φ ^ 2 - 1 = φ := by linear_combination hsq
    rw [e1, golden_norm hφ hs]; field_simp

/-- **The cuboctahedron is a kissing configuration**: two distinct points of `P(1)` have cosine at most `1/2`
(the tree's integer statement `Thermo47.cuboct_kissing`). -/
theorem cuboct_kissing {v w : V3} (hv : v ∈ P 1) (hw : w ∈ P 1) (hne : v ≠ w) : cosine v w ≤ 1 / 2 := by
  rw [cosine_of_mem hv hw]
  obtain ⟨v', hv', rfl⟩ := (P_one_eq_D3_min v).1 hv
  obtain ⟨w', hw', rfl⟩ := (P_one_eq_D3_min w).1 hw
  rw [Thermo47.D3_min_eq_cuboct_vendored] at hv' hw'
  have hne' : v' ≠ w' := by rintro rfl; exact hne rfl
  have hk := Thermo47.cuboct_kissing_vendored v' hv' w' hw' hne'
  have hk' : ((Thermo47.inner v' w' : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hk
  have hd : ![(v'.1 : ℝ), (v'.2.1 : ℝ), (v'.2.2 : ℝ)] ⬝ᵥ ![(w'.1 : ℝ), (w'.2.1 : ℝ), (w'.2.2 : ℝ)] =
      ((Thermo47.inner v' w' : ℤ) : ℝ) := by
    rw [dot_eq]
    simp only [Thermo47.inner, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    push_cast; ring
  rw [hd]; linarith

/-- The dot products inside `P(t)` take only the values `±(1 + t²)`, `±(1 − t²)`, `±t`. -/
theorem dot_sq_of_mem {t : ℝ} {v w : V3} (hv : v ∈ P t) (hw : w ∈ P t) :
    (v ⬝ᵥ w) ^ 2 = (1 + t ^ 2) ^ 2 ∨ (v ⬝ᵥ w) ^ 2 = (1 - t ^ 2) ^ 2 ∨ (v ⬝ᵥ w) ^ 2 = t ^ 2 := by
  rw [mem_P] at hv hw
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [dot_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;>
  first
    | (left; ring1)
    | (right; left; ring1)
    | (right; right; ring1)

/-- Six equiangular lines at `arccos(1/√5)`: every two points have squared cosine `1` (the same line) or `1/5`. -/
def Equiangular (L : List V3) : Prop := ∀ v ∈ L, ∀ w ∈ L, cosine v w ^ 2 = 1 ∨ cosine v w ^ 2 = 1 / 5

/-- **The icosahedron.** For `t ≥ 0` the twelve points of `P(t)` span six equiangular lines exactly at the golden
twists `t = φ⁻¹, φ`. (These six lines are the diagonals of the regular icosahedron; that they are the only six
equiangular lines in `ℝ³` up to isometry is classical, Haantjes 1948, and is cited, not proved here.) -/
theorem equiangular_iff {t : ℝ} (ht : 0 ≤ t) : Equiangular (P t) ↔ t = φ⁻¹ ∨ t = φ := by
  constructor
  · intro h
    have hv : (![0, 1, t] : V3) ∈ P t := by simp [mem_P]
    have hw : (![t, 0, 1] : V3) ∈ P t := by simp [mem_P]
    have hc : cosine ![0, 1, t] ![t, 0, 1] = t / (1 + t ^ 2) := by
      rw [cosine_of_mem hv hw, dot_eq]; simp
    have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
    rw [← golden_iff ht]
    rcases h _ hv _ hw with h1 | h1 <;> rw [hc, div_pow] at h1 <;> field_simp at h1
    · nlinarith [sq_nonneg t, sq_nonneg (t - 1)]
    · linear_combination (-1 : ℝ) * h1
  · intro hg v hv w hw
    have h0 := pos_of_golden hg
    have hs := (golden_iff h0.le).2 hg
    rw [cosine_of_mem hv hw, div_pow]
    have hρ : (1 + t ^ 2) ^ 2 = 5 * t ^ 2 := by linear_combination hs
    have hρ0 : (1 + t ^ 2) ^ 2 ≠ 0 := by positivity
    have ht2 : t ^ 2 ≠ 0 := by positivity
    rcases dot_sq_of_mem hv hw with h | h | h
    · left; rw [h, div_self hρ0]
    · right; rw [h, hρ]; field_simp; linear_combination hs
    · right; rw [h, hρ]; field_simp

/-! ## 4. Spherical designs, by moments -/

/-- The moment `∑_{v ∈ L} v₀^a v₁^b v₂^c`. -/
def mom (L : List V3) (a b c : ℕ) : ℝ := (L.map fun v => v 0 ^ a * v 1 ^ b * v 2 ^ c).sum

/-- The moments of `P(t)` in closed form. -/
theorem mom_P (t : ℝ) (a b c : ℕ) :
    mom (P t) a b c =
      (1 + (-1) ^ b) * (1 + (-1) ^ c) * 0 ^ a * t ^ c + (1 + (-1) ^ a) * (1 + (-1) ^ c) * 0 ^ b * t ^ a +
        (1 + (-1) ^ a) * (1 + (-1) ^ b) * 0 ^ c * t ^ b := by
  simp only [mom, P, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, neg_pow t, one_pow, mul_one]
  ring

/-- The average of `x^a y^b z^c` over the unit sphere `S²`: `(a − 1)‼(b − 1)‼(c − 1)‼/(a + b + c + 1)‼` when `a`, `b`,
`c` are all even, `0` otherwise (the classical formula; it is the definition here). -/
noncomputable def sphereMoment (a b c : ℕ) : ℝ :=
  if Even a ∧ Even b ∧ Even c then
    ((a - 1).doubleFactorial * (b - 1).doubleFactorial * (c - 1).doubleFactorial : ℕ) /
      ((a + b + c + 1).doubleFactorial : ℕ)
  else 0

/-- **A spherical `s`-design, by moments**: a nonempty list of points all at squared radius `ρ > 0` such that every
monomial of degree at most `s` has the sphere's average, `∑_{v ∈ L} v₀^a v₁^b v₂^c = |L| ρ^{(a+b+c)/2} ⟨x^a y^b z^c⟩`.
(Odd-degree monomials average to zero, so the power `(a + b + c)/2`, rounded down, only matters at even degree.) -/
def IsDesign (s : ℕ) (L : List V3) : Prop :=
  L ≠ [] ∧ ∃ ρ : ℝ, 0 < ρ ∧ (∀ v ∈ L, v ⬝ᵥ v = ρ) ∧
    ∀ a b c : ℕ, a + b + c ≤ s → mom L a b c = L.length * ρ ^ ((a + b + c) / 2) * sphereMoment a b c

/-- A design of strength `s` is one of every smaller strength. -/
theorem IsDesign.mono {s s' : ℕ} {L : List V3} (h : IsDesign s L) (hs : s' ≤ s) : IsDesign s' L := by
  obtain ⟨hL, ρ, hρ, hn, hm⟩ := h
  exact ⟨hL, ρ, hρ, hn, fun a b c hab => hm a b c (hab.trans hs)⟩

theorem P_ne_nil (t : ℝ) : P t ≠ [] := by simp [P]

/-- **`P(t)` is a spherical 3-design for every `t`.** -/
theorem isDesign_three (t : ℝ) : IsDesign 3 (P t) := by
  refine ⟨P_ne_nil t, 1 + t ^ 2, by positivity, fun v hv => norm_of_mem_P hv, ?_⟩
  intro a b c h
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 - a := by omega
  have hc : c ≤ 3 - a - b := by omega
  rw [mom_P, P_length]
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [sphereMoment, Nat.doubleFactorial] <;> ring

/-- At a root of `t⁴ − 3t² + 1`, `P(t)` is a spherical 5-design. -/
theorem isDesign_five_of {t : ℝ} (ht : t ^ 4 - 3 * t ^ 2 + 1 = 0) : IsDesign 5 (P t) := by
  refine ⟨P_ne_nil t, 1 + t ^ 2, by positivity, fun v hv => norm_of_mem_P hv, ?_⟩
  intro a b c h
  have ha : a ≤ 5 := by omega
  have hb : b ≤ 5 - a := by omega
  have hc : c ≤ 5 - a - b := by omega
  rw [mom_P, P_length]
  interval_cases a <;> interval_cases b <;> interval_cases c <;>
    norm_num [sphereMoment, Nat.doubleFactorial] <;>
    first
      | linear_combination (0 : ℝ) * ht
      | linear_combination (8 / 5 : ℝ) * ht
      | linear_combination (-4 / 5 : ℝ) * ht

theorem radius_of_isDesign {t ρ : ℝ} (hρ : ∀ v ∈ P t, v ⬝ᵥ v = ρ) : ρ = 1 + t ^ 2 := by
  have hv : (![0, 1, t] : V3) ∈ P t := by simp [mem_P]
  rw [← hρ _ hv, norm_of_mem_P hv]

/-- The 4-design condition `Σ x²y² = (4/5)(1 + t²)²` forces `t⁴ − 3t² + 1 = 0`. -/
theorem seed_of_isDesign_four {t : ℝ} (h : IsDesign 4 (P t)) : t ^ 4 - 3 * t ^ 2 + 1 = 0 := by
  obtain ⟨-, ρ, -, hρ, hm⟩ := h
  have hρ' := radius_of_isDesign hρ
  have := hm 2 2 0 (by norm_num)
  rw [mom_P, P_length, hρ'] at this
  norm_num [sphereMoment, Nat.doubleFactorial] at this
  linear_combination (-5 / 4 : ℝ) * this

/-- **`P(t)` is a 5-design exactly at the golden twists** (`t ≥ 0`): `Σ x⁴ = 3 Σ x²y²` is `4(1 + t⁴) = 12t²`. -/
theorem isDesign_five_iff {t : ℝ} (ht : 0 ≤ t) : IsDesign 5 (P t) ↔ t = φ⁻¹ ∨ t = φ := by
  rw [← golden_iff ht]
  exact ⟨fun h => seed_of_isDesign_four (h.mono (by norm_num)), isDesign_five_of⟩

/-- Strength 4 and strength 5 are the same condition on `P(t)` (it is antipodal). -/
theorem isDesign_four_iff {t : ℝ} (ht : 0 ≤ t) : IsDesign 4 (P t) ↔ t = φ⁻¹ ∨ t = φ := by
  rw [← golden_iff ht]
  exact ⟨seed_of_isDesign_four, fun h => (isDesign_five_of h).mono (by norm_num)⟩

/-- **`P(t)` is never a 6-design**: `Σ x⁴y² = Σ x²y⁴` forces `t² = t⁴`, and then `Σ x⁶` is wrong. -/
theorem not_isDesign_six (t : ℝ) : ¬ IsDesign 6 (P t) := by
  rintro ⟨-, ρ, -, hρ, hm⟩
  have hρ' := radius_of_isDesign hρ
  have e1 := hm 4 2 0 (by norm_num)
  have e2 := hm 2 4 0 (by norm_num)
  have e3 := hm 6 0 0 (by norm_num)
  rw [mom_P, P_length, hρ'] at e1 e2 e3
  norm_num [sphereMoment, Nat.doubleFactorial] at e1 e2 e3
  have h42 : t ^ 4 = t ^ 2 := by linear_combination (1 / 4 : ℝ) * e2 - (1 / 4 : ℝ) * e1
  have h6 : t ^ 6 = t ^ 2 := by
    have : t ^ 6 = t ^ 2 * t ^ 4 := by ring
    rw [this, h42]; linear_combination h42
  have hq : t ^ 2 = 1 / 4 := by nlinarith
  have : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [this, hq] at h42
  norm_num at h42

/-- **The strength of `P(t)`**, `t ≥ 0`: exactly 5 at the golden twists, exactly 3 elsewhere. -/
theorem design_strength {t : ℝ} (ht : 0 ≤ t) :
    IsDesign 3 (P t) ∧ ¬ IsDesign 6 (P t) ∧
      ((t = φ⁻¹ ∨ t = φ) → IsDesign 5 (P t)) ∧ (¬ (t = φ⁻¹ ∨ t = φ) → ¬ IsDesign 4 (P t)) :=
  ⟨isDesign_three t, not_isDesign_six t, (isDesign_five_iff ht).2, fun h h4 => h ((isDesign_four_iff ht).1 h4)⟩

/-- **The unfold happens at exactly one twist.** On the jitterbug's fold `t ∈ [0, 1]`, from the octahedron to the
cuboctahedron, `P(t)` rises from a 3-design to a 5-design only at `t = φ⁻¹`. -/
theorem unfold_unique {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : IsDesign 5 (P t) ↔ t = φ⁻¹ := by
  rw [isDesign_five_iff ht.1]
  constructor
  · rintro (h | h)
    · exact h
    · exfalso; have := ht.2; rw [h] at this; linarith [Real.one_lt_goldenRatio]
  · exact Or.inl

/-- The 5-design condition is the Lucas seed `t² + t⁻² = 3`. -/
theorem isDesign_five_iff_seed {t : ℝ} (ht : 0 < t) : IsDesign 5 (P t) ↔ t ^ 2 + (t ^ 2)⁻¹ = 3 := by
  rw [seed_iff ht.ne', golden_iff ht.le, isDesign_five_iff ht.le]

/-- The cube: the eight points `(±1, ±1, ±1)`. -/
def cube : List V3 :=
  [![1, 1, 1], ![1, 1, -1], ![1, -1, 1], ![1, -1, -1], ![-1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![-1, -1, -1]]

/-- **The definition agrees with the classical table** (Delsarte–Goethals–Seidel): the octahedron is a 3-design and
not a 4-design. -/
theorem octa_design : IsDesign 3 octa ∧ ¬ IsDesign 4 octa := by
  refine ⟨⟨by simp [octa], 1, one_pos, ?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [octa, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dotProduct, Fin.sum_univ_three]
  · intro a b c h
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 - a := by omega
    have hc : c ≤ 3 - a - b := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      norm_num [mom, octa, sphereMoment, Nat.doubleFactorial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · rintro ⟨-, ρ, -, hρ, hm⟩
    have h1 : ρ = 1 := by rw [← hρ ![1, 0, 0] (by simp [octa])]; simp [dotProduct, Fin.sum_univ_three]
    have := hm 4 0 0 (by norm_num)
    rw [h1] at this
    norm_num [mom, octa, sphereMoment, Nat.doubleFactorial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this

/-- The cube is a 3-design and not a 4-design. -/
theorem cube_design : IsDesign 3 cube ∧ ¬ IsDesign 4 cube := by
  refine ⟨⟨by simp [cube], 3, by norm_num, ?_, ?_⟩, ?_⟩
  · intro v hv
    simp only [cube, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [dot_eq]
  · intro a b c h
    have ha : a ≤ 3 := by omega
    have hb : b ≤ 3 - a := by omega
    have hc : c ≤ 3 - a - b := by omega
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      norm_num [mom, cube, sphereMoment, Nat.doubleFactorial, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  · rintro ⟨-, ρ, -, hρ, hm⟩
    have h1 : ρ = 3 := by rw [← hρ ![1, 1, 1] (by simp [cube])]; norm_num [dot_eq]
    have := hm 2 2 0 (by norm_num)
    rw [h1] at this
    norm_num [mom, cube, sphereMoment, Nat.doubleFactorial, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at this

/-! ## 5. The Lucas orbit `3 → 7 → 47 → 2207` -/

/-- **The golden twist seeds the tree's Lucas orbit.** If `t² + t⁻² = 3`, then `t^{2^{k+1}} + t^{−2^{k+1}}` is the
Chebyshev doubling orbit `Thermo47.cheb 3 k` (`λ ↦ λ² − 2` from `3`). -/
theorem twist_orbit {t : ℝ} (ht : t ≠ 0) (hs : t ^ 2 + (t ^ 2)⁻¹ = 3) (k : ℕ) :
    t ^ 2 ^ (k + 1) + (t ^ 2 ^ (k + 1))⁻¹ = (Thermo47.cheb 3 k : ℝ) := by
  induction k with
  | zero => simpa [Thermo47.cheb] using hs
  | succ k ih =>
    simp only [Thermo47.cheb]
    push_cast
    rw [← ih]
    have hp : t ^ 2 ^ (k + 1 + 1) = (t ^ 2 ^ (k + 1)) ^ 2 := by rw [← pow_mul, pow_succ]
    have hne : t ^ 2 ^ (k + 1) ≠ 0 := pow_ne_zero _ ht
    rw [hp]
    field_simp
    ring

/-- The orbit is the Lucas numbers at powers of two: `t^{2^{k+1}} + t^{−2^{k+1}} = L_{2^{k+1}}`
(`Thermo47.cheb3_eq_lucas`). -/
theorem twist_orbit_lucas {t : ℝ} (ht : t ≠ 0) (hs : t ^ 2 + (t ^ 2)⁻¹ = 3) (k : ℕ) :
    t ^ 2 ^ (k + 1) + (t ^ 2 ^ (k + 1))⁻¹ = (Thermo47.lucas (2 ^ (k + 1)) : ℝ) := by
  rw [twist_orbit ht hs k, Thermo47.cheb3_eq_lucas_vendored]

/-- **`47 = t⁸ + t⁻⁸`** at the golden twist, and the orbit runs `3, 7, 47, 2207`. -/
theorem twist_forty_seven {t : ℝ} (ht : t ≠ 0) (hs : t ^ 2 + (t ^ 2)⁻¹ = 3) :
    t ^ 2 + (t ^ 2)⁻¹ = 3 ∧ t ^ 4 + (t ^ 4)⁻¹ = 7 ∧ t ^ 8 + (t ^ 8)⁻¹ = 47 ∧ t ^ 16 + (t ^ 16)⁻¹ = 2207 := by
  obtain ⟨c0, c1, c2, c3⟩ := Thermo47.cheb3_values_vendored
  have h := twist_orbit ht hs
  refine ⟨hs, ?_, ?_, ?_⟩
  · have := h 1; rw [c1] at this; norm_num at this; exact this
  · have := h 2; rw [c2] at this; norm_num at this; exact this
  · have := h 3; rw [c3] at this; norm_num at this; exact this

/-- **The 5-design forces `47`**: if `P(t)` is a 5-design (`t > 0`), then `t⁸ + t⁻⁸ = 47`, and at `t = φ` this is
the tree's `Thermo47.forty_seven_golden`. -/
theorem forty_seven_of_design {t : ℝ} (ht : 0 < t) (h : IsDesign 5 (P t)) : t ^ 8 + (t ^ 8)⁻¹ = 47 :=
  (twist_forty_seven ht.ne' ((isDesign_five_iff_seed ht).1 h)).2.2.1

theorem forty_seven_golden_agrees : (47 : ℝ) = φ ^ 8 + (φ ^ 8)⁻¹ ∧ (47 : ℝ) = φ⁻¹ ^ 8 + (φ⁻¹ ^ 8)⁻¹ := by
  have hφ := Real.goldenRatio_pos
  refine ⟨(forty_seven_of_design hφ ((isDesign_five_iff hφ.le).2 (Or.inr rfl))).symm, ?_⟩
  exact (forty_seven_of_design (inv_pos.2 hφ) ((isDesign_five_iff (inv_pos.2 hφ).le).2 (Or.inl rfl))).symm

/-- The two Lucas sequences of the tree agree: `Thermo47.lucas n = RH.LucasDiophantine.lucas n` (both are
`φⁿ + ψⁿ`). -/
theorem lucas_agree (n : ℕ) : Thermo47.lucas n = RH.LucasDiophantine.lucas n := by
  have h : (Thermo47.lucas n : ℝ) = (RH.LucasDiophantine.lucas n : ℝ) := by
    rw [Thermo47.lucas_binet_vendored, RH.LucasDiophantine.lucas_binet]
  exact_mod_cast h

/-- `V_n(3, 1) = L_{2n}`: the Lucas sequence of `X² − 3X + 1`, whose roots are `φ²` and `ψ²`. -/
theorem lucasV_three_one (n : ℕ) :
    RH.LucasDiophantine.lucasV (3 : ℝ) 1 n = (RH.LucasDiophantine.lucas (2 * n) : ℝ) := by
  have h1 : φ ^ 2 + ψ ^ 2 = 3 := by
    rw [Real.goldenRatio_sq, Real.goldenConj_sq]; linarith [Real.goldenRatio_add_goldenConj]
  have h2 : φ ^ 2 * ψ ^ 2 = 1 := by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
  rw [RH.LucasDiophantine.lucasV_eq_of_roots h1 h2, RH.LucasDiophantine.lucas_binet, pow_mul, pow_mul]

/-- **Every even Lucas number at the golden twist**: if `t² + t⁻² = 3`, then `t^{2n} + t^{−2n} = V_n(3, 1) = L_{2n}`
for every `n` (`2, 3, 7, 18, 47, 123, …`); the doubling orbit is `n = 2^k`. -/
theorem twist_lucas {t : ℝ} (ht : t ≠ 0) (hs : t ^ 2 + (t ^ 2)⁻¹ = 3) (n : ℕ) :
    (t ^ 2) ^ n + ((t ^ 2) ^ n)⁻¹ = RH.LucasDiophantine.lucasV (3 : ℝ) 1 n ∧
      (t ^ 2) ^ n + ((t ^ 2) ^ n)⁻¹ = (RH.LucasDiophantine.lucas (2 * n) : ℝ) := by
  have h2 : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 ht)
  have hV := RH.LucasDiophantine.lucasV_eq_of_roots hs h2 n
  rw [inv_pow] at hV
  exact ⟨hV.symm, hV.symm.trans (lucasV_three_one n)⟩

/-! ## 6. The design ladder of the jitterbug beside the code ladder -/

/-- **The jitterbug's `3 → 5` beside the code ladder's `8 → 24`**, as a parallel, not a map. The cuboctahedron
`P(1)` is a spherical 3-design and not a 4-design, and the Hamming code's weight-4 words are a 3-design at length 8
(`S(3, 4, 8)`, `RH.CodeDescent.ham_steiner`); the icosahedron `P(φ⁻¹)` is a spherical 5-design and not a 6-design, and
the Golay code's octads are a 5-design at length 24 (`S(5, 8, 24)`, `RH.CodeDescent.golay_steiner`). -/
theorem design_ladder :
    (IsDesign 3 (P 1) ∧ ¬ IsDesign 4 (P 1)) ∧
      (∀ T : Finset (Fin 8), T.card = 3 →
        ∃! w, w ∈ RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.hamGen ∧ RH.CodeLadder.wt w = 4 ∧
          T ⊆ RH.CodeDescent.supp w) ∧
      (IsDesign 5 (P φ⁻¹) ∧ ¬ IsDesign 6 (P φ⁻¹)) ∧
      (∀ T : Finset (Fin 24), T.card = 5 →
        ∃! w, w ∈ RH.OpenAIERH.Tensor.rowCode RH.CodeLadder.golayGen ∧ RH.CodeLadder.wt w = 8 ∧
          T ⊆ RH.CodeDescent.supp w) := by
  refine ⟨⟨isDesign_three 1, fun h => ?_⟩, RH.CodeDescent.ham_steiner,
    ⟨(isDesign_five_iff (inv_pos.2 Real.goldenRatio_pos).le).2 (Or.inl rfl), not_isDesign_six _⟩,
    RH.CodeDescent.golay_steiner⟩
  have := seed_of_isDesign_four h
  norm_num at this

/-! ## 7. Wick: the twist is a boost -/

/-- The twist `t > 0` is the boost of `RH.BoostRotation` at `q = t⁻²`, of rapidity `η = ½ log q = −log t`. -/
theorem rapidity_twist (t : ℝ) : BoostRotation.rapidity (t ^ 2)⁻¹ = -Real.log t := by
  rw [BoostRotation.rapidity, Real.log_inv, Real.log_pow]; push_cast; ring

/-- **The mirror pair's circular cosine is the boost's velocity**: for every `t > 0`,
`cos∠((0, 1, t), (0, 1, −t)) = (1 − t²)/(1 + t²) = tanh η`, `η = −log t`. -/
theorem cos_mirror_eq_tanh {t : ℝ} (ht : 0 < t) :
    cosine ![0, 1, t] ![0, 1, -t] = Real.tanh (BoostRotation.rapidity (t ^ 2)⁻¹) := by
  rw [cos_mirror, BoostRotation.tanh_rapidity (by positivity)]
  have : t ^ 2 ≠ 0 := by positivity
  field_simp

/-- **Triangle neighbours see the time dilation**: `t/(1 + t²) = 1/(2 cosh η)`. -/
theorem cos_tri_eq_sech {t : ℝ} (ht : 0 < t) {e : V3} (he : Signs e) :
    cosine (tri t e 0) (tri t e 1) = 1 / (2 * Real.cosh (BoostRotation.rapidity (t ^ 2)⁻¹)) := by
  rw [(cos_tri t he).1, BoostRotation.cosh_rapidity (by positivity), Real.sqrt_inv, Real.sqrt_sq ht.le]
  have : t ≠ 0 := ht.ne'
  field_simp

/-- The sine of the mirror angle is the time dilation `sech η`. -/
theorem sin_mirror_eq_sech {t : ℝ} (ht : 0 < t) :
    Real.sin (Real.arccos (cosine ![0, 1, t] ![0, 1, -t])) =
      1 / Real.cosh (BoostRotation.rapidity (t ^ 2)⁻¹) := by
  rw [cos_mirror, Real.sin_arccos, BoostRotation.cosh_rapidity (by positivity), Real.sqrt_inv,
    Real.sqrt_sq ht.le]
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have key : 1 - ((1 - t ^ 2) / (1 + t ^ 2)) ^ 2 = (2 * t / (1 + t ^ 2)) ^ 2 := by
    field_simp; ring
  rw [key, Real.sqrt_sq (by positivity)]
  have : t ≠ 0 := ht.ne'
  field_simp

/-- **The 5-design condition is `sinh² η = 1/4`**: for `t > 0`, `t² + t⁻² = 3` exactly when the rapidity `η = −log t`
has `sinh² η = 1/4`. -/
theorem seed_iff_sinh {t : ℝ} (ht : 0 < t) :
    t ^ 2 + (t ^ 2)⁻¹ = 3 ↔ Real.sinh (BoostRotation.rapidity (t ^ 2)⁻¹) ^ 2 = 1 / 4 := by
  rw [BoostRotation.sinh_rapidity (by positivity), Real.sqrt_inv, Real.sqrt_sq ht.le, seed_iff ht.ne']
  have : t ≠ 0 := ht.ne'
  constructor
  · intro h; field_simp; linear_combination 4 * h
  · intro h; field_simp at h; linear_combination (1 / 4 : ℝ) * h

/-- **The unfold is at rapidity `log φ`**: for `t > 0`, `P(t)` is a 5-design exactly when the twist's rapidity
`η = −log t` has `|η| = log φ`. -/
theorem isDesign_five_iff_rapidity {t : ℝ} (ht : 0 < t) :
    IsDesign 5 (P t) ↔ |BoostRotation.rapidity (t ^ 2)⁻¹| = Real.log φ := by
  have hl : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  rw [isDesign_five_iff ht.le, rapidity_twist, abs_neg, abs_eq hl.le]
  have hφ := Real.goldenRatio_pos
  constructor
  · rintro (rfl | rfl)
    · right; rw [Real.log_inv]
    · left; rfl
  · rintro (h | h)
    · right; exact Real.log_injOn_pos (Set.mem_Ioi.2 ht) (Set.mem_Ioi.2 hφ) h
    · left
      rw [← Real.log_inv] at h
      exact Real.log_injOn_pos (Set.mem_Ioi.2 ht) (Set.mem_Ioi.2 (inv_pos.2 hφ)) h

/-- **The golden Wick pair on the jitterbug.** At the golden twist `t = φ⁻¹` the rapidity is `log t⁻¹ = log φ`, with
`sinh = 1/2` (`RH.PhaseIndependence.euler_bridge`), and its velocity `tanh(log φ) = 1/√5` is the circular cosine of
the folded configuration: the cosine of every pair of neighbours of the icosahedron `P(φ⁻¹)`, `cos θ₅`
(`RH.PhaseIndependence.tanh_log_goldenRatio_eq_cos_theta5`). Neighbours meet at exactly `θ₅ = arccos(1/√5)`. -/
theorem golden_wick {e : V3} (he : Signs e) :
    BoostRotation.rapidity (φ⁻¹ ^ 2)⁻¹ = Real.log φ ∧
      Real.sinh (BoostRotation.rapidity (φ⁻¹ ^ 2)⁻¹) = 1 / 2 ∧
      Real.tanh (BoostRotation.rapidity (φ⁻¹ ^ 2)⁻¹) = cosine (tri φ⁻¹ e 0) (tri φ⁻¹ e 1) ∧
      cosine (tri φ⁻¹ e 0) (tri φ⁻¹ e 1) = Real.cos RH.PhaseIndependence.theta5 ∧
      cosine ![0, 1, φ⁻¹] ![0, 1, -φ⁻¹] = Real.cos RH.PhaseIndependence.theta5 ∧
      Real.arccos (cosine (tri φ⁻¹ e 0) (tri φ⁻¹ e 1)) = RH.PhaseIndependence.theta5 := by
  have hr : BoostRotation.rapidity (φ⁻¹ ^ 2)⁻¹ = Real.log φ := by
    rw [rapidity_twist φ⁻¹, Real.log_inv, neg_neg]
  have hc : cosine (tri φ⁻¹ e 0) (tri φ⁻¹ e 1) = 1 / √5 := cos_tri_golden (Or.inl rfl) he
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr]; exact RH.PhaseIndependence.euler_bridge.2.2.1
  · rw [hr, hc, RH.PhaseIndependence.tanh_log_goldenRatio]
  · rw [hc, RH.PhaseIndependence.cos_theta5]
  · rw [cos_fifth_golden.1, RH.PhaseIndependence.cos_theta5]
  · rw [hc]; rfl

/-- At the cuboctahedron the boost is at rest: `η = 0`, and the mirror pair is orthogonal. -/
theorem cuboct_at_rest : BoostRotation.rapidity ((1 : ℝ) ^ 2)⁻¹ = 0 ∧ cosine ![0, 1, 1] ![0, 1, -1] = 0 := by
  refine ⟨by simp [BoostRotation.rapidity], ?_⟩
  rw [cos_mirror]; norm_num

/-! ## 8. Fuller's jitterbug: rigid triangles, each turning about its own axis -/

/-- The 3-fold axis `(1, 1, 1)`. -/
def axis : V3 := ![1, 1, 1]

/-- The cyclic shift `C(x, y, z) = (z, x, y)`, the turn by `120°` about the axis. -/
def cyc : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The circulant matrix `aI + bC + cC²`. -/
def circ (a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![a, c, b; b, a, c; c, b, a]

/-- The triangle with first vertex `(0, x, y)` and its cyclic shifts. -/
def baseXY (x y : ℝ) : Fin 3 → V3 := ![![0, x, y], ![y, 0, x], ![x, y, 0]]

/-- The rotation about the axis that carries the cuboctahedron's triangle to `baseXY x y`. -/
noncomputable def rotXY (x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  circ ((x + y + 1) / 3) ((y - 2 * x + 1) / 3) ((x - 2 * y + 1) / 3)

/-- The slide along the axis that goes with it. -/
noncomputable def heightXY (x y : ℝ) : ℝ := (x + y - 2) / 3

/-- **The symmetric screw state** with rotation `R` and slide `h`: the triangle of octant `e` is
`diag(e)(R T₀ + h·(1, 1, 1))`, `T₀ = base 1` the cuboctahedron's triangle `(0, 1, 1), (1, 0, 1), (1, 1, 0)`. -/
noncomputable def screw (R : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) (e : V3) (k : Fin 3) : V3 :=
  diagonal e *ᵥ (R *ᵥ base 1 k + h • axis)

/-- Flip the `i`-th sign. -/
noncomputable def flip (i : Fin 3) (e : V3) : V3 := Function.update e i (-e i)

/-- **Hinged**: vertex `i` of the triangle of octant `e` is vertex `i` of the triangle across the mirror `xᵢ = 0`,
as in the cuboctahedron. -/
def Hinged (R : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) : Prop :=
  ∀ e : V3, ∀ i : Fin 3, screw R h e i = screw R h (flip i e) i

/-- The vertex set of a screw state. -/
def screwSet (R : Matrix (Fin 3) (Fin 3) ℝ) (h : ℝ) : Set V3 := {v | ∃ e, Signs e ∧ ∃ k, v = screw R h e k}

theorem cyc_mulVec (v : V3) : cyc *ᵥ v = ![v 2, v 0, v 1] := by
  ext i; fin_cases i <;> simp [cyc, mulVec, dotProduct, Fin.sum_univ_three]

theorem circ_mem {a b c : ℝ} (h1 : a + b + c = 1) (h2 : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
    circ a b c ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  have h3 : a * b + b * c + c * a = 0 := by
    linear_combination (1 / 2 : ℝ) * (a + b + c + 1) * h1 - (1 / 2 : ℝ) * h2
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [circ, mul_apply, Fin.sum_univ_three] <;>
      first
        | linear_combination h2
        | linear_combination h3
  · rw [det_fin_three]
    simp [circ]
    linear_combination (a ^ 2 + b ^ 2 + c ^ 2 - a * b - b * c - c * a) * h1 + h2 - h3

theorem circ_axis {a b c : ℝ} (h1 : a + b + c = 1) : circ a b c *ᵥ axis = axis := by
  ext i; fin_cases i <;> simp [circ, axis, mulVec, dotProduct, Fin.sum_univ_three] <;> linear_combination h1

theorem rotXY_mem {x y : ℝ} (h : JitterbugStates.jnorm x y = 1) : rotXY x y ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  unfold JitterbugStates.jnorm at h
  exact circ_mem (by ring) (by linear_combination (2 / 3 : ℝ) * h)

theorem rotXY_axis (x y : ℝ) : rotXY x y *ᵥ axis = axis := circ_axis (by ring)

theorem rotXY_base (x y : ℝ) (k : Fin 3) : rotXY x y *ᵥ base 1 k + heightXY x y • axis = baseXY x y k := by
  ext i; fin_cases k <;> fin_cases i <;>
    simp [rotXY, circ, base, baseXY, axis, heightXY] <;> ring_nf

theorem diag_flip (e v : V3) (i : Fin 3) (hv : v i = 0) : diagonal e *ᵥ v = diagonal (flip i e) *ᵥ v := by
  ext j
  simp only [mulVec_diagonal, flip, Function.update_apply]
  split_ifs with hj
  · subst hj; simp [hv]
  · rfl

/-- **Forward: `P(t)` is a jitterbug state.** For every `t`, scaled to edge `√2`, the eight triangles of `P(t)` are the
cuboctahedron's triangles moved by one hinged symmetric screw: a rotation `R ∈ SO(3)` about the axis `(1, 1, 1)` and
a slide along it, reflected into each octant. -/
theorem P_is_screw (t : ℝ) :
    ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ axis = axis ∧ ∃ h : ℝ, Hinged R h ∧
      ∀ e k, (√(t ^ 2 - t + 1))⁻¹ • tri t e k = screw R h e k := by
  set x := JitterbugStates.stageX t
  set y := JitterbugStates.stageY t
  refine ⟨rotXY x y, rotXY_mem (JitterbugStates.stage_on_curve t), rotXY_axis x y, heightXY x y, ?_, ?_⟩
  · intro e i
    simp only [screw, rotXY_base]
    apply diag_flip
    fin_cases i <;> simp [baseXY]
  · intro e k
    simp only [screw, rotXY_base, tri]
    rw [← mulVec_smul]
    congr 1
    ext i
    fin_cases k <;> fin_cases i <;> simp [base, baseXY, x, y, JitterbugStates.stageX, JitterbugStates.stageY] <;>
      ring

/-- Each triangle turns about its own axis: `diag(e) R diag(e)` is a rotation fixing `e`, and the screw state's
triangle `e` is the cuboctahedron's triangle `e` turned by it and slid along `e`. -/
theorem screw_own_axis {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hax : R *ᵥ axis = axis) (h : ℝ) {e : V3} (he : Signs e) :
    diagonal e * R * diagonal e ∈ specialOrthogonalGroup (Fin 3) ℝ ∧
      (diagonal e * R * diagonal e) *ᵥ e = e ∧
      ∀ k, screw R h e k = (diagonal e * R * diagonal e) *ᵥ tri 1 e k + h • e := by
  have hD : diagonal e * diagonal e = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext i; have := he.sq i; linear_combination this
  have hDt : (diagonal e)ᵀ = diagonal e := diagonal_transpose e
  have hDe : diagonal e *ᵥ axis = e := by
    ext i; fin_cases i <;> simp [mulVec_diagonal, axis]
  obtain ⟨ho, hdet⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have hRR : R * Rᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).1 ho
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff]
    refine ⟨?_, ?_⟩
    · rw [transpose_mul, transpose_mul, hDt]
      calc diagonal e * R * diagonal e * (diagonal e * (Rᵀ * diagonal e))
          = diagonal e * R * (diagonal e * diagonal e) * (Rᵀ * diagonal e) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hD, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR, Matrix.one_mul, hD]
    · rw [det_mul, det_mul, hdet, mul_one, ← det_mul, hD, det_one]
  · have hDDe : diagonal e *ᵥ e = axis := by
      ext i
      rw [mulVec_diagonal]
      have h1 := he.sq i
      have h2 : axis i = 1 := by fin_cases i <;> rfl
      rw [h2]; linear_combination h1
    rw [← mulVec_mulVec, ← mulVec_mulVec, hDDe, hax, hDe]
  · intro k
    simp only [screw, tri, mulVec_add, mulVec_smul, hDe]
    congr 1
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec (base 1 k) (diagonal e) (diagonal e), hD, one_mulVec]

/-- The cross product. -/
def cross (u v : V3) : V3 := ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

theorem cross_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (u v : V3) :
    cross (M *ᵥ u) (M *ᵥ v) = (adjugate M)ᵀ *ᵥ cross u v := by
  rw [adjugate_fin_three]
  ext i; fin_cases i <;> simp [cross, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem adjugate_eq_transpose {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) :
    adjugate R = Rᵀ := by
  obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.1 hR
  have h1 : R * Rᵀ = 1 := (mem_orthogonalGroup_iff (Fin 3) ℝ).1 ho
  calc adjugate R = adjugate R * (R * Rᵀ) := by rw [h1, Matrix.mul_one]
    _ = (adjugate R * R) * Rᵀ := by rw [Matrix.mul_assoc]
    _ = Rᵀ := by rw [adjugate_mul, hd, one_smul, Matrix.one_mul]

theorem rot_cross {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ) (u v : V3) :
    R *ᵥ cross u v = cross (R *ᵥ u) (R *ᵥ v) := by
  rw [cross_mulVec, adjugate_eq_transpose hR, transpose_transpose]

theorem dot_rot {R : Matrix (Fin 3) (Fin 3) ℝ} (ho : Rᵀ * R = 1) (u v : V3) : (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ho, one_mulVec]

theorem cyc_eq (v : V3) : cyc *ᵥ v = (1 / 2 : ℝ) • ((axis ⬝ᵥ v) • axis - v + cross axis v) := by
  ext i; fin_cases i <;> simp [cyc, mulVec, dotProduct, Fin.sum_univ_three, axis, cross, vecHead, vecTail] <;> ring

/-- A rotation about the axis commutes with the `120°` turn about it. -/
theorem rot_commute {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hax : R *ᵥ axis = axis) (v : V3) : R *ᵥ (cyc *ᵥ v) = cyc *ᵥ (R *ᵥ v) := by
  have ho : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 hR).1
  have hdot : axis ⬝ᵥ (R *ᵥ v) = axis ⬝ᵥ v := by
    conv_lhs => rw [← hax]
    exact dot_rot ho axis v
  rw [cyc_eq, cyc_eq, mulVec_smul, mulVec_add, mulVec_sub, mulVec_smul, hax, rot_cross hR, hax, hdot]

theorem mem_config_iff (x y : ℝ) (v : V3) :
    v ∈ JitterbugStates.config x y ↔ ∃ e, Signs e ∧ ∃ k, v = diagonal e *ᵥ baseXY x y k := by
  have hs : ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) → Signs ![a, b, c] := by
    intro a b c ha hb hc i; fin_cases i <;> simpa
  simp only [JitterbugStates.config, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hv⟩
    obtain ⟨σ, hσ, rfl⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ a = σ * x := by
      rcases ha with rfl | rfl
      exacts [⟨1, Or.inl rfl, by ring⟩, ⟨-1, Or.inr rfl, by ring⟩]
    obtain ⟨τ, hτ, rfl⟩ : ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ b = τ * y := by
      rcases hb with rfl | rfl
      exacts [⟨1, Or.inl rfl, by ring⟩, ⟨-1, Or.inr rfl, by ring⟩]
    rcases hv with rfl | rfl | rfl
    · exact ⟨![1, σ, τ], hs _ _ _ (Or.inl rfl) hσ hτ, 0, by simp [baseXY, diag_vec3]⟩
    · exact ⟨![τ, 1, σ], hs _ _ _ hτ (Or.inl rfl) hσ, 1, by simp [baseXY, diag_vec3]⟩
    · exact ⟨![σ, τ, 1], hs _ _ _ hσ hτ (Or.inl rfl), 2, by simp [baseXY, diag_vec3]⟩
  · rintro ⟨e, he, k, rfl⟩
    have pm : ∀ (σ z : ℝ), (σ = 1 ∨ σ = -1) → (σ * z = z ∨ σ * z = -z) := by
      intro σ z h; rcases h with rfl | rfl <;> simp
    fin_cases k
    · exact ⟨e 1 * x, e 2 * y, pm _ _ (he 1), pm _ _ (he 2), Or.inl (by simp [baseXY, diag_vec3])⟩
    · exact ⟨e 2 * x, e 0 * y, pm _ _ (he 2), pm _ _ (he 0), Or.inr (Or.inl (by simp [baseXY, diag_vec3]))⟩
    · exact ⟨e 0 * x, e 1 * y, pm _ _ (he 0), pm _ _ (he 1), Or.inr (Or.inr (by simp [baseXY, diag_vec3]))⟩

/-- **Converse: every hinged symmetric screw state is on the jitterbug's curve.** If `R ∈ SO(3)` fixes the axis and
the triangles stay hinged, the twelve vertices are `RH.JitterbugStates.config x y` with `x² − xy + y² = 1`. -/
theorem screw_classification {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : R ∈ specialOrthogonalGroup (Fin 3) ℝ)
    (hax : R *ᵥ axis = axis) {h : ℝ} (hH : Hinged R h) :
    ∃ x y : ℝ, JitterbugStates.jnorm x y = 1 ∧ screwSet R h = JitterbugStates.config x y := by
  have ho : Rᵀ * R = 1 := (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 hR).1
  set A := R *ᵥ base 1 0 + h • axis with hA
  have hcax : cyc *ᵥ axis = axis := by rw [cyc_mulVec]; ext i; fin_cases i <;> rfl
  have hb1 : base 1 1 = cyc *ᵥ base 1 0 := by rw [cyc_mulVec]; ext i; fin_cases i <;> simp [base]
  have hb2 : base 1 2 = cyc *ᵥ base 1 1 := by rw [cyc_mulVec]; ext i; fin_cases i <;> simp [base]
  have hv1 : R *ᵥ base 1 1 + h • axis = cyc *ᵥ A := by
    rw [hA, mulVec_add, mulVec_smul, hcax, hb1, rot_commute hR hax]
  have hv2 : R *ᵥ base 1 2 + h • axis = cyc *ᵥ (cyc *ᵥ A) := by
    rw [← hv1, mulVec_add, mulVec_smul, hcax, hb2, rot_commute hR hax]
  -- the hinge across `x₀ = 0` puts the first vertex on that mirror
  have hA0 : A 0 = 0 := by
    have := congrFun (hH axis 0) 0
    simp only [screw] at this
    rw [← hA] at this
    simp only [mulVec_diagonal, flip, Function.update_self] at this
    have h1 : axis 0 = 1 := rfl
    rw [h1] at this
    linarith
  -- rigidity: the edge `A − CA` is the cuboctahedron's edge turned by `R`
  have hedge : (A - cyc *ᵥ A) ⬝ᵥ (A - cyc *ᵥ A) = 2 := by
    have : A - cyc *ᵥ A = R *ᵥ (base 1 0 - base 1 1) := by
      rw [← hv1, hA, mulVec_sub]; abel
    rw [this, dot_rot ho]
    simp [base, dotProduct, Fin.sum_univ_three]; norm_num
  refine ⟨A 1, A 2, ?_, ?_⟩
  · rw [cyc_mulVec, dot_eq] at hedge
    simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hA0] at hedge
    unfold JitterbugStates.jnorm
    linear_combination (1 / 2 : ℝ) * hedge
  · have hbase : ∀ k, R *ᵥ base 1 k + h • axis = baseXY (A 1) (A 2) k := by
      have h0 : A = baseXY (A 1) (A 2) 0 := by ext i; fin_cases i <;> simp [baseXY, hA0]
      have h1 : cyc *ᵥ A = baseXY (A 1) (A 2) 1 := by
        rw [cyc_mulVec]; ext i; fin_cases i <;> simp [baseXY, hA0]
      have h2 : cyc *ᵥ (cyc *ᵥ A) = baseXY (A 1) (A 2) 2 := by
        rw [cyc_mulVec, cyc_mulVec]; ext i; fin_cases i <;> simp [baseXY, hA0]
      intro k
      fin_cases k
      · exact h0
      · exact hv1.trans h1
      · exact hv2.trans h2
    ext v
    rw [mem_config_iff]
    simp only [screwSet, screw, Set.mem_ofPred_eq, hbase]

theorem config_abs (x y : ℝ) : JitterbugStates.config x y = JitterbugStates.config |x| |y| := by
  have key : ∀ (z a : ℝ), (a = z ∨ a = -z) ↔ (a = |z| ∨ a = -|z|) := by
    intro z a
    rcases abs_choice z with h | h <;> rw [h]
    rw [neg_neg]; exact or_comm
  ext v
  simp only [JitterbugStates.config, Set.mem_ofPred_eq, key x, key y]

theorem smul_mem_config {c : ℝ} (hc : c ≠ 0) (a b : ℝ) (w : V3) :
    c • w ∈ JitterbugStates.config (c * a) (c * b) ↔ w ∈ JitterbugStates.config a b := by
  have hb : ∀ k, baseXY (c * a) (c * b) k = c • baseXY a b k := by
    intro k; ext i; fin_cases k <;> fin_cases i <;> simp [baseXY]
  simp only [mem_config_iff, hb, mulVec_smul]
  constructor
  · rintro ⟨e, he, k, hk⟩; exact ⟨e, he, k, smul_right_injective V3 hc hk⟩
  · rintro ⟨e, he, k, rfl⟩; exact ⟨e, he, k, rfl⟩

/-- **Every configuration on the jitterbug's curve is similar to `P(t)` for some `t ≥ 0`.** -/
theorem config_similar_P {x y : ℝ} (hxy : JitterbugStates.jnorm x y = 1) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ c : ℝ, 0 < c ∧ JitterbugStates.config x y = {v | ∃ w ∈ P t, v = c • w} := by
  rw [config_abs]
  by_cases hx : x = 0
  · subst hx
    have hy2 : y ^ 2 = 1 := by unfold JitterbugStates.jnorm at hxy; linarith
    have hy : |y| = 1 := by
      rw [← Real.sqrt_sq (abs_nonneg y), sq_abs, hy2, Real.sqrt_one]
    refine ⟨0, le_rfl, 1, one_pos, ?_⟩
    rw [abs_zero, hy, ← JitterbugStates.ends_meet, ← P_eq_config]
    ext v; simp
  · have hc : 0 < |x| := abs_pos.2 hx
    refine ⟨|y| / |x|, by positivity, |x|, hc, ?_⟩
    have e2 : |y| = |x| * (|y| / |x|) := by field_simp
    ext v
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hv
      refine ⟨|x|⁻¹ • v, ?_, (smul_inv_smul₀ hc.ne' v).symm⟩
      have : |x| • (|x|⁻¹ • v) ∈ JitterbugStates.config (|x| * 1) (|x| * (|y| / |x|)) := by
        rw [smul_inv_smul₀ hc.ne', mul_one, ← e2]; exact hv
      rw [smul_mem_config hc.ne', ← P_eq_config] at this
      exact this
    · rintro ⟨w, hw, rfl⟩
      have hw' : w ∈ JitterbugStates.config 1 (|y| / |x|) := by rw [← P_eq_config]; exact hw
      have := (smul_mem_config hc.ne' 1 (|y| / |x|) w).2 hw'
      rwa [mul_one, ← e2] at this

/-- **Fuller's jitterbug is the twist family, up to similarity.** (1) For every `t`, the eight triangles of `P(t)`,
scaled to edge `√2`, are the cuboctahedron's triangles moved by a hinged symmetric screw: each turned about its own
3-fold axis by a rotation in `SO(3)` and slid along it (`P_is_screw`, `screw_own_axis`). (2) Conversely, every hinged
symmetric screw state of the cuboctahedron's eight triangles has its twelve vertices similar to `P(t)` for some
`t ≥ 0` (`screw_classification`, `config_similar_P`). -/
theorem fuller_jitterbug :
    (∀ t : ℝ, ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ axis = axis ∧ ∃ h : ℝ, Hinged R h ∧
        ∀ e k, (√(t ^ 2 - t + 1))⁻¹ • tri t e k = screw R h e k) ∧
      (∀ R ∈ specialOrthogonalGroup (Fin 3) ℝ, R *ᵥ axis = axis → ∀ h : ℝ, Hinged R h →
        ∃ t : ℝ, 0 ≤ t ∧ ∃ c : ℝ, 0 < c ∧ screwSet R h = {v | ∃ w ∈ P t, v = c • w}) := by
  refine ⟨P_is_screw, fun R hR hax h hH => ?_⟩
  obtain ⟨x, y, hxy, hset⟩ := screw_classification hR hax hH
  rw [hset]
  exact config_similar_P hxy

theorem trace_rotXY (x y : ℝ) : trace (rotXY x y) = x + y + 1 := by
  rw [trace_fin_three]; simp [rotXY, circ]; ring

/-- **The twist angle.** The rotation carrying the cuboctahedron's triangle to the triangle of `P(t)` turns it by the
angle `θ` with `cos θ = (tr R − 1)/2 = (1 + t)/(2√(t² − t + 1))`: `1` at the cuboctahedron, `1/2` (`60°`) at the
octahedron. -/
theorem twist_cos (t : ℝ) :
    (trace (rotXY (JitterbugStates.stageX t) (JitterbugStates.stageY t)) - 1) / 2 =
      (1 + t) / (2 * √(t ^ 2 - t + 1)) := by
  have hs : √(t ^ 2 - t + 1) ≠ 0 := (Real.sqrt_pos.2 (JitterbugStates.den_pos t)).ne'
  rw [trace_rotXY]
  simp only [JitterbugStates.stageX, JitterbugStates.stageY]
  field_simp
  ring

/-- Its square is the thesis's face-twist formula, the jitterbug-states module's `faceTwist_cub`. -/
theorem twist_cos_sq (t : ℝ) :
    ((trace (rotXY (JitterbugStates.stageX t) (JitterbugStates.stageY t)) - 1) / 2) ^ 2 =
      (JitterbugStates.eis 1 t * (starRingEnd ℂ) (JitterbugStates.eis 1 1)).re ^ 2 /
        (Complex.normSq (JitterbugStates.eis 1 t) * Complex.normSq (JitterbugStates.eis 1 1)) := by
  rw [JitterbugStates.faceTwist_cub, twist_cos, div_pow, mul_pow, Real.sq_sqrt (JitterbugStates.den_pos t).le]
  norm_num

/-- At the golden twist `t = φ` the face has turned by `θ` with `cos² θ = (7 + 3√5)/16` (`θ ≈ 22.24°`). -/
theorem twist_cos_sq_golden :
    ((trace (rotXY (JitterbugStates.stageX φ) (JitterbugStates.stageY φ)) - 1) / 2) ^ 2 = (7 + 3 * √5) / 16 := by
  rw [twist_cos_sq, JitterbugStates.faceTwist_cub, JitterbugStates.faceTwist_golden]

end RH.Jitterbug
