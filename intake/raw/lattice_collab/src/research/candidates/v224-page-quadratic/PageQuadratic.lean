import LatticeIntegral

/-!
# V224 page quadratic on the original octavians (structural only)

Exact algebraic identities on the unchanged original objects
`DesertOctavian.star`, `DesertOctavian.normSq`, `Generations.octB`,
`DesertOctavian.latticeVec`, `DesertOctavian.physicalVec` and
`DesertOctavian.latticeN`:

* `star_quadratic`: over every commutative ring, `u ⋆ u = (2 u₀) u - N(u) e₀`;
* `normSq_re_im`: `N(u) = u₀² + N(Im u)`;
* `actual_octavian_page_quadratic`: for the original octavian
  `u = physicalVec (latticeVec c)` with integer coordinates `c`, the trace
  `T = 2 u₀ = c 0` is an integer, `u ⋆ u = T u - n e₀` with `n = latticeN c`
  (the page quadratic `x² - T x + n`), `4 N(Im u) = 4 n - T²`, and
  `T² ≤ 4 n`, with equality iff `Im u = 0` iff `latticeVec c = a • e₀` for an
  integer `a` iff `c = m • unitCoeff` for an integer `m` (`unitCoeff` are the
  coordinates of the identity octavian `1`; `octB_col_zero` records column `0`).
  The form `c = c 0 • e₀` is false (`trace_sq_eq_coeff_single_counterexamples`).
  "Discriminant" (`T² - 4 n = -4 N(Im u)`) is used in comments only.

This module is structural only: it moves no RH node, supplies no signed
bound, growing-height statement or RH implication.
-/

namespace DesertOctavian.V224

open DesertOctavian

/-- The identity coordinate `e₀ = Pi.single 0 1`. -/
def e0 {R : Type*} [CommRing R] : Fin 8 → R := Pi.single 0 1

/-- The imaginary part: the coordinate vector with the identity coordinate set to `0`. -/
def imPart {R : Type*} [CommRing R] (u : Fin 8 → R) : Fin 8 → R := Function.update u 0 0

theorem e0_apply {R : Type*} [CommRing R] (i : Fin 8) :
    (e0 : Fin 8 → R) i = if i = 0 then 1 else 0 := by
  simp only [e0, Pi.single_apply]

theorem imPart_apply {R : Type*} [CommRing R] (u : Fin 8 → R) (i : Fin 8) :
    imPart u i = if i = 0 then 0 else u i := by
  simp only [imPart, Function.update_apply]

/-- (1) The octavian star square satisfies the quadratic `u ⋆ u = (2 u₀) u - N(u) e₀`. -/
theorem star_quadratic {R : Type*} [CommRing R] (u : Fin 8 → R) :
    DesertOctavian.star u u = (2 * u 0) • u - DesertOctavian.normSq u • (e0 : Fin 8 → R) := by
  funext i
  fin_cases i <;>
    simp only [DesertOctavian.star, DesertOctavian.normSq, e0_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_true,
      if_false] <;> ring

/-- (2) The norm splits into real and imaginary parts. -/
theorem normSq_re_im {R : Type*} [CommRing R] (u : Fin 8 → R) :
    DesertOctavian.normSq u = u 0 ^ 2 + DesertOctavian.normSq (imPart u) := by
  simp only [DesertOctavian.normSq, imPart_apply, Fin.isValue, Fin.reduceEq, if_true, if_false]
  ring

/-- `Im u = 0` iff `u` is the multiple `u₀ e₀` of the identity coordinate. -/
theorem imPart_eq_zero_iff {R : Type*} [CommRing R] (u : Fin 8 → R) :
    imPart u = 0 ↔ u = u 0 • (e0 : Fin 8 → R) := by
  constructor
  · intro h
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [e0_apply]
    · have hu := congrFun h i
      simp only [imPart_apply, hi, if_false, Pi.zero_apply] at hu
      simp [e0_apply, hi, hu]
  · intro h
    funext i
    by_cases hi : i = 0
    · simp [imPart_apply, hi]
    · have hu := congrFun h i
      simp only [Pi.smul_apply, e0_apply, hi, if_false, smul_eq_mul, mul_zero] at hu
      simp [imPart_apply, hi, hu]

theorem imPart_eq_zero_iff_exists {R : Type*} [CommRing R] (u : Fin 8 → R) :
    imPart u = 0 ↔ ∃ a : R, u = a • (e0 : Fin 8 → R) := by
  rw [imPart_eq_zero_iff]
  constructor
  · intro h
    exact ⟨u 0, h⟩
  · rintro ⟨a, rfl⟩
    funext i
    by_cases hi : i = 0
    · subst hi
      simp [e0_apply]
    · simp [e0_apply, hi]

theorem imPart_physicalVec (k : VecZ) :
    imPart (physicalVec k) = physicalVec (imPart k) := by
  funext i
  by_cases hi : i = 0
  · simp [imPart_apply, hi, physicalVec, castZ]
  · simp [imPart_apply, hi, physicalVec, castZ]

theorem physicalVec_eq_zero_iff (k : VecZ) : physicalVec k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [physicalVec, castZ, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hk : (k i : ℝ) = 0 := by linarith
    exact_mod_cast hk
  · rintro rfl
    funext i
    simp [physicalVec, castZ]

/-- (3a) The trace `2 u₀` of the original octavian is the integer coordinate `c 0`. -/
theorem physicalVec_latticeVec_trace (c : VecZ) :
    2 * physicalVec (latticeVec c) 0 = (c 0 : ℝ) := by
  simp only [physicalVec, castZ, Pi.smul_apply, smul_eq_mul, latticeVec_apply,
    Generations.octB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast
  ring

/-- (3b) The page quadratic `u ⋆ u = T u - n e₀`, `T = c 0`, `n = latticeN c`. -/
theorem physicalVec_latticeVec_star_self (c : VecZ) :
    DesertOctavian.star (physicalVec (latticeVec c)) (physicalVec (latticeVec c)) =
      (c 0 : ℝ) • physicalVec (latticeVec c) - (latticeN c : ℝ) • (e0 : VecR) := by
  rw [star_quadratic, physicalVec_latticeVec_trace, latticeN_eval]

/-- (3c) `4 N(Im u) = 4 n - T²` with `T = c 0`, `n = latticeN c`. -/
theorem physicalVec_latticeVec_four_normSq_imPart (c : VecZ) :
    4 * DesertOctavian.normSq (imPart (physicalVec (latticeVec c))) =
      ((4 * latticeN c - c 0 ^ 2 : ℤ) : ℝ) := by
  have h2 := normSq_re_im (physicalVec (latticeVec c))
  have hT := physicalVec_latticeVec_trace c
  have hN := latticeN_eval c
  push_cast
  rw [← hN, ← hT]
  linear_combination (-4 : ℝ) * h2

/-- (3d) The page discriminant inequality `T² ≤ 4 n`. -/
theorem latticeN_trace_sq_le (c : VecZ) : c 0 ^ 2 ≤ 4 * latticeN c := by
  have h := physicalVec_latticeVec_four_normSq_imPart c
  have hnn := normSq_nonneg (imPart (physicalVec (latticeVec c)))
  have hr : (0 : ℝ) ≤ ((4 * latticeN c - c 0 ^ 2 : ℤ) : ℝ) := by rw [← h]; positivity
  have hz : (0 : ℤ) ≤ 4 * latticeN c - c 0 ^ 2 := by exact_mod_cast hr
  linarith

/-- (3d) Equality `T² = 4 n` iff `Im u = 0`. -/
theorem latticeN_trace_sq_eq_iff_imPart (c : VecZ) :
    c 0 ^ 2 = 4 * latticeN c ↔ imPart (physicalVec (latticeVec c)) = 0 := by
  have h := physicalVec_latticeVec_four_normSq_imPart c
  rw [← normSq_eq_zero_iff]
  constructor
  · intro he
    have hz : (4 * latticeN c - c 0 ^ 2 : ℤ) = 0 := by rw [he]; ring
    rw [hz, Int.cast_zero] at h
    linarith
  · intro hn
    rw [hn, mul_zero] at h
    have hz : (4 * latticeN c - c 0 ^ 2 : ℤ) = 0 := by exact_mod_cast h.symm
    linarith

/-- (3d) Equality `T² = 4 n` iff `latticeVec c` is an integer multiple of `e₀`. -/
theorem latticeN_trace_sq_eq_iff_scalar (c : VecZ) :
    c 0 ^ 2 = 4 * latticeN c ↔ ∃ a : ℤ, latticeVec c = a • (e0 : VecZ) := by
  rw [latticeN_trace_sq_eq_iff_imPart, imPart_physicalVec, physicalVec_eq_zero_iff,
    imPart_eq_zero_iff_exists]

/-- Column `0` of the original basis matrix is `6 e₀`: `octB 0 0 = 6`, `octB i 0 = 0` for `i ≠ 0`. -/
theorem octB_col_zero (i : Fin 8) : Generations.octB i 0 = if i = 0 then 6 else 0 := by
  fin_cases i <;> rfl

/-- The integer coordinates of the identity octavian `1 = 12 e₀ / 12`. -/
def unitCoeff : VecZ := ![2, 0, 0, 0, 0, 0, -1, 0]

theorem latticeVec_unitCoeff : latticeVec unitCoeff = (12 : ℤ) • (e0 : VecZ) := by
  funext i
  fin_cases i <;>
    simp [latticeVec_apply, unitCoeff, Generations.octB, e0_apply]

/-- (3d) Equality `T² = 4 n` iff `c` is an integer multiple of `unitCoeff`, i.e. the
original octavian is an integer (the identity times `m`). -/
theorem latticeN_trace_sq_eq_iff_coeff (c : VecZ) :
    c 0 ^ 2 = 4 * latticeN c ↔ ∃ m : ℤ, c = m • unitCoeff := by
  rw [latticeN_trace_sq_eq_iff_scalar]
  constructor
  · rintro ⟨a, ha⟩
    have h1 := congrFun ha 1
    have h2 := congrFun ha 2
    have h3 := congrFun ha 3
    have h4 := congrFun ha 4
    have h5 := congrFun ha 5
    have h6 := congrFun ha 6
    have h7 := congrFun ha 7
    simp [latticeVec_apply, Generations.octB, e0_apply] at h1 h2 h3 h4 h5 h6 h7
    refine ⟨-c 6, ?_⟩
    funext i
    fin_cases i <;> simp [unitCoeff] <;> omega
  · rintro ⟨m, rfl⟩
    refine ⟨m * 12, ?_⟩
    have hl : latticeVec (m • unitCoeff) = m • latticeVec unitCoeff := by
      funext i
      simp [latticeVec, Finset.mul_sum, mul_assoc]
    rw [hl, latticeVec_unitCoeff, smul_smul]

/-- The form `T² = 4 n ↔ c = c 0 • e₀` fails in both directions on the original
octavians: `c = e₀` (the sixth root of unity `(1 + √-3)/2`) has `T = 1`, `n = 1`, and
`c = unitCoeff` has `T² = 4 n = 4` but `unitCoeff ≠ unitCoeff 0 • e₀`. -/
theorem trace_sq_eq_coeff_single_counterexamples :
    ((e0 : VecZ) = (e0 : VecZ) 0 • (e0 : VecZ) ∧ ¬ ((e0 : VecZ) 0 ^ 2 = 4 * latticeN e0)) ∧
    (unitCoeff 0 ^ 2 = 4 * latticeN unitCoeff ∧ unitCoeff ≠ unitCoeff 0 • (e0 : VecZ)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · simp [e0_apply]
  · simp [e0_apply, latticeN]
  · simp [unitCoeff, latticeN]
  · intro h
    have h6 := congrFun h 6
    simp [unitCoeff, e0_apply] at h6

/-- V224 endpoint: the page quadratic on every original octavian. -/
theorem actual_octavian_page_quadratic (c : VecZ) :
    2 * physicalVec (latticeVec c) 0 = (c 0 : ℝ) ∧
    DesertOctavian.star (physicalVec (latticeVec c)) (physicalVec (latticeVec c)) =
      (c 0 : ℝ) • physicalVec (latticeVec c) - (latticeN c : ℝ) • (e0 : VecR) ∧
    4 * DesertOctavian.normSq (imPart (physicalVec (latticeVec c))) =
      ((4 * latticeN c - c 0 ^ 2 : ℤ) : ℝ) ∧
    c 0 ^ 2 ≤ 4 * latticeN c ∧
    (c 0 ^ 2 = 4 * latticeN c ↔ imPart (physicalVec (latticeVec c)) = 0) ∧
    (c 0 ^ 2 = 4 * latticeN c ↔ ∃ a : ℤ, latticeVec c = a • (e0 : VecZ)) ∧
    (c 0 ^ 2 = 4 * latticeN c ↔ ∃ m : ℤ, c = m • unitCoeff) :=
  ⟨physicalVec_latticeVec_trace c, physicalVec_latticeVec_star_self c,
    physicalVec_latticeVec_four_normSq_imPart c, latticeN_trace_sq_le c,
    latticeN_trace_sq_eq_iff_imPart c, latticeN_trace_sq_eq_iff_scalar c,
    latticeN_trace_sq_eq_iff_coeff c⟩

end DesertOctavian.V224
