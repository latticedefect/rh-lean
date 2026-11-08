import LatticeIntegral
import LatticeClosure
import OperatorLaw

/-!
# V228 product blindness on the original octavians (structural only)

Unchanged original objects: `DesertOctavian.star`, `normSq`, `octConj`,
`Generations.octB`, `Generations.octC`, `Generations.starZ`, `latticeVec`,
`physicalVec` (`k/12`), `latticeN`, `conjCoefficients`, `shell`, and the
supplier `latticeProduct` / `physical_latticeProduct` (`LatticeClosure`).

* (1) `carry_blindness`: over every commutative ring, with
  `polar u v = normSq (u + v) - normSq u - normSq v`,
  `polar (a ⋆ (b ⋆ w)) w = polar ((a ⋆ b) ⋆ w) w = 2 (a ⋆ b)₀ normSq w`.
* (2) `unitList`: 240 explicit integer coefficient vectors `c` (coordinates in the
  original basis `octB`, i.e. the octavian `physicalVec (latticeVec c)`), with
  `latticeN c = 1`, no duplicates, and (2c) completeness:
  `c ∈ unitList ↔ latticeN c = 1`; equivalently `shell 1` is the image
  under `latticeVec` and `(shell 1).card = 240`.
  (2a) left and right multiplication by a unit (the original product,
  `starZ (latticeVec c) (latticeVec d) = 12 • latticeVec (latticeProduct c d)`)
  permute `unitList`, and so does conjugation.
  (2b) `degree8_certificate`: `Σ_{r,s,t} polar(r, conj(s t))^8 = 35942400`
  in the integral normalization (`polar` of two units lies in `{-2,…,2}`),
  on coefficients, on the physical vectors, and over `shell 1`.

This module is structural only: it moves no RH node and supplies no signed
bound, growing-height statement or RH implication.
-/

namespace DesertOctavian.V228

open DesertOctavian

/-! ## (1) Carry blindness over every commutative ring -/

section Carry

variable {R : Type*} [CommRing R]

/-- The polarization of the original norm. -/
def polar (u v : Fin 8 → R) : R := normSq (u + v) - normSq u - normSq v

/-- The identity coordinate. -/
def e0 : Fin 8 → R := ![1, 0, 0, 0, 0, 0, 0, 0]

theorem polar_eq_two_weightedInner (u v : Fin 8 → R) :
    polar u v = 2 * V133.weightedInner u v := by
  rw [polar, V133.normSq_add]
  ring

theorem star_add_left (x y w : Fin 8 → R) : star (x + y) w = star x w + star y w := by
  funext i
  fin_cases i <;>
    simp only [star, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem star_e0_left (w : Fin 8 → R) : star e0 w = w := by
  funext i
  fin_cases i <;>
    simp only [star, e0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem star_e0_right (x : Fin 8 → R) : star x e0 = x := by
  funext i
  fin_cases i <;>
    simp only [star, e0, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem polar_e0 (x : Fin 8 → R) : polar x e0 = 2 * x 0 := by
  rw [polar_eq_two_weightedInner]
  simp only [V133.weightedInner, e0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- The adjoint identity `B(a x, y) = B(x, ā y)` (from `V133.weightedInner_star`). -/
theorem polar_star_adjoint (a x y : Fin 8 → R) :
    polar (star a x) y = polar x (star (octConj a) y) := by
  rw [polar_eq_two_weightedInner, polar_eq_two_weightedInner, V133.weightedInner_star]

/-- Left multiplication scales the polarization by the norm (`star_octConj_left`). -/
theorem polar_star_left_both (x u v : Fin 8 → R) :
    polar (star x u) (star x v) = normSq x * polar u v := by
  rw [polar_eq_two_weightedInner, polar_eq_two_weightedInner, V133.weightedInner_star,
    star_octConj_left, V133.weightedInner_smul_right]
  ring

/-- Polarization of `normSq_star` in the left factor. -/
theorem polar_star_right_both (u v w : Fin 8 → R) :
    polar (star u w) (star v w) = polar u v * normSq w := by
  simp only [polar, ← star_add_left, normSq_star]
  ring

theorem carry_blindness_left (a b w : Fin 8 → R) :
    polar (star a (star b w)) w = 2 * (star a b) 0 * normSq w := by
  have h3 : polar (star a b) e0 = polar b (octConj a) := by
    rw [polar_star_adjoint, star_e0_right]
  rw [polar_star_adjoint, polar_star_right_both, ← h3, polar_e0]

theorem carry_blindness_right (a b w : Fin 8 → R) :
    polar (star (star a b) w) w = 2 * (star a b) 0 * normSq w := by
  have h := polar_star_right_both (star a b) e0 w
  rw [star_e0_left] at h
  rw [h, polar_e0]

/-- (1) V225 Y4: radial statistics of octavian dilations cannot see the associator. -/
theorem carry_blindness (a b w : Fin 8 → R) :
    polar (star a (star b w)) w = polar (star (star a b) w) w ∧
      polar (star (star a b) w) w = 2 * (star a b) 0 * normSq w :=
  ⟨(carry_blindness_left a b w).trans (carry_blindness_right a b w).symm,
    carry_blindness_right a b w⟩

/-- Right cancellation `(v ⋆ u) ⋆ ū = N(u) v`. -/
theorem star_star_octConj_right (v u : Fin 8 → R) :
    star (star v u) (octConj u) = normSq u • v := by
  funext i
  fin_cases i <;>
    simp only [star, octConj, normSq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> ring

end Carry

/-! ## (2) The 240 units of the original octavian lattice -/

/-- Units 0-29 of the explicit list (lexicographic order). -/
def unitChunk0 : List VecZ := [
  ![-2, 0, 0, 0, 0, 0, 1, 0],
  ![-1, -2, 0, 2, 0, -9, -5, -5],
  ![-1, -2, 0, 4, 0, -17, -10, -10],
  ![-1, -1, -2, -7, 1, 27, 18, 16],
  ![-1, -1, -2, -6, 1, 24, 15, 14],
  ![-1, -1, -1, -3, 0, 12, 8, 7],
  ![-1, -1, -1, -3, 1, 12, 8, 7],
  ![-1, -1, -1, -2, 0, 7, 5, 4],
  ![-1, -1, -1, -2, 1, 7, 5, 4],
  ![-1, -1, 0, 1, 0, -5, -2, -3],
  ![-1, -1, 0, 1, 0, -4, -2, -2],
  ![-1, -1, 0, 2, 0, -9, -5, -5],
  ![-1, -1, 0, 2, 0, -8, -5, -5],
  ![-1, -1, 1, 5, -1, -21, -12, -12],
  ![-1, -1, 1, 5, 0, -21, -12, -12],
  ![-1, -1, 1, 6, -1, -24, -15, -14],
  ![-1, -1, 1, 6, 0, -24, -15, -14],
  ![-1, -1, 2, 9, -1, -36, -22, -21],
  ![-1, -1, 2, 10, -1, -41, -25, -24],
  ![-1, 0, -2, -9, 1, 36, 23, 21],
  ![-1, 0, -2, -7, 1, 28, 18, 16],
  ![-1, 0, -1, -5, 0, 20, 13, 12],
  ![-1, 0, -1, -5, 1, 20, 13, 12],
  ![-1, 0, -1, -3, 0, 12, 8, 7],
  ![-1, 0, -1, -3, 1, 12, 8, 7],
  ![-1, 0, 0, -2, 0, 8, 6, 5],
  ![-1, 0, 0, -1, 0, 3, 3, 2],
  ![-1, 0, 0, -1, 0, 5, 3, 3],
  ![-1, 0, 0, 0, 0, 0, 0, 0],
  ![-1, 0, 0, 0, 0, 0, 1, 0]]

/-- Units 30-59 of the explicit list (lexicographic order). -/
def unitChunk1 : List VecZ := [
  ![-1, 0, 0, 1, 0, -5, -2, -3],
  ![-1, 0, 0, 1, 0, -3, -2, -2],
  ![-1, 0, 0, 2, 0, -8, -5, -5],
  ![-1, 0, 1, 3, -1, -12, -7, -7],
  ![-1, 0, 1, 3, 0, -12, -7, -7],
  ![-1, 0, 1, 5, -1, -20, -12, -12],
  ![-1, 0, 1, 5, 0, -20, -12, -12],
  ![-1, 0, 2, 7, -1, -28, -17, -16],
  ![-1, 0, 2, 9, -1, -36, -22, -21],
  ![-1, 1, -2, -10, 1, 41, 26, 24],
  ![-1, 1, -2, -9, 1, 36, 23, 21],
  ![-1, 1, -1, -6, 0, 24, 16, 14],
  ![-1, 1, -1, -6, 1, 24, 16, 14],
  ![-1, 1, -1, -5, 0, 21, 13, 12],
  ![-1, 1, -1, -5, 1, 21, 13, 12],
  ![-1, 1, 0, -2, 0, 8, 6, 5],
  ![-1, 1, 0, -2, 0, 9, 6, 5],
  ![-1, 1, 0, -1, 0, 4, 3, 2],
  ![-1, 1, 0, -1, 0, 5, 3, 3],
  ![-1, 1, 1, 2, -1, -7, -4, -4],
  ![-1, 1, 1, 2, 0, -7, -4, -4],
  ![-1, 1, 1, 3, -1, -12, -7, -7],
  ![-1, 1, 1, 3, 0, -12, -7, -7],
  ![-1, 1, 2, 6, -1, -24, -14, -14],
  ![-1, 1, 2, 7, -1, -27, -17, -16],
  ![-1, 2, 0, -4, 0, 17, 11, 10],
  ![-1, 2, 0, -2, 0, 9, 6, 5],
  ![0, -2, -2, -5, 1, 19, 12, 11],
  ![0, -2, -1, -1, 0, 3, 2, 2],
  ![0, -2, -1, -1, 1, 3, 2, 2]]

/-- Units 60-89 of the explicit list (lexicographic order). -/
def unitChunk2 : List VecZ := [
  ![0, -2, 0, 2, 0, -9, -5, -5],
  ![0, -2, 0, 3, 0, -14, -8, -8],
  ![0, -2, 0, 3, 0, -12, -8, -7],
  ![0, -2, 0, 4, 0, -17, -11, -10],
  ![0, -2, 1, 7, -1, -29, -18, -17],
  ![0, -2, 1, 7, 0, -29, -18, -17],
  ![0, -2, 2, 11, -1, -45, -28, -26],
  ![0, -1, -2, -8, 1, 32, 20, 19],
  ![0, -1, -2, -7, 1, 27, 17, 16],
  ![0, -1, -2, -6, 1, 24, 15, 14],
  ![0, -1, -2, -5, 1, 19, 12, 11],
  ![0, -1, -1, -4, 0, 15, 10, 9],
  ![0, -1, -1, -4, 1, 15, 10, 9],
  ![0, -1, -1, -3, 0, 12, 7, 7],
  ![0, -1, -1, -3, 1, 12, 7, 7],
  ![0, -1, -1, -2, 0, 7, 5, 4],
  ![0, -1, -1, -2, 1, 7, 5, 4],
  ![0, -1, -1, -1, 0, 4, 2, 2],
  ![0, -1, -1, -1, 1, 4, 2, 2],
  ![0, -1, 0, 0, 0, -1, 0, 0],
  ![0, -1, 0, 0, 0, 0, 0, 0],
  ![0, -1, 0, 1, 0, -5, -3, -3],
  ![0, -1, 0, 1, 0, -4, -3, -2],
  ![0, -1, 0, 2, 0, -9, -5, -5],
  ![0, -1, 0, 2, 0, -8, -5, -5],
  ![0, -1, 0, 3, 0, -13, -8, -8],
  ![0, -1, 0, 3, 0, -12, -8, -7],
  ![0, -1, 1, 4, -1, -16, -10, -9],
  ![0, -1, 1, 4, 0, -16, -10, -9],
  ![0, -1, 1, 5, -1, -21, -13, -12]]

/-- Units 90-119 of the explicit list (lexicographic order). -/
def unitChunk3 : List VecZ := [
  ![0, -1, 1, 5, 0, -21, -13, -12],
  ![0, -1, 1, 6, -1, -24, -15, -14],
  ![0, -1, 1, 6, 0, -24, -15, -14],
  ![0, -1, 1, 7, -1, -29, -18, -17],
  ![0, -1, 1, 7, 0, -29, -18, -17],
  ![0, -1, 2, 8, -1, -33, -20, -19],
  ![0, -1, 2, 9, -1, -36, -23, -21],
  ![0, -1, 2, 10, -1, -41, -25, -24],
  ![0, -1, 2, 11, -1, -44, -28, -26],
  ![0, 0, -3, -12, 1, 48, 30, 28],
  ![0, 0, -3, -12, 2, 48, 30, 28],
  ![0, 0, -2, -9, 1, 36, 23, 21],
  ![0, 0, -2, -8, 1, 31, 20, 18],
  ![0, 0, -2, -8, 1, 32, 20, 19],
  ![0, 0, -2, -8, 1, 33, 20, 19],
  ![0, 0, -2, -7, 1, 28, 17, 16],
  ![0, 0, -1, -5, 0, 20, 13, 12],
  ![0, 0, -1, -5, 1, 20, 13, 12],
  ![0, 0, -1, -4, 0, 15, 10, 9],
  ![0, 0, -1, -4, 0, 16, 10, 9],
  ![0, 0, -1, -4, 0, 17, 10, 10],
  ![0, 0, -1, -4, 1, 15, 10, 9],
  ![0, 0, -1, -4, 1, 16, 10, 9],
  ![0, 0, -1, -4, 1, 17, 10, 10],
  ![0, 0, -1, -3, 0, 12, 7, 7],
  ![0, 0, -1, -3, 1, 12, 7, 7],
  ![0, 0, 0, -2, 0, 8, 5, 5],
  ![0, 0, 0, -1, 0, 3, 3, 2],
  ![0, 0, 0, -1, 0, 5, 3, 3],
  ![0, 0, 0, 0, -1, 0, 0, 0]]

/-- Units 120-149 of the explicit list (lexicographic order). -/
def unitChunk4 : List VecZ := [
  ![0, 0, 0, 0, 1, 0, 0, 0],
  ![0, 0, 0, 1, 0, -5, -3, -3],
  ![0, 0, 0, 1, 0, -3, -3, -2],
  ![0, 0, 0, 2, 0, -8, -5, -5],
  ![0, 0, 1, 3, -1, -12, -7, -7],
  ![0, 0, 1, 3, 0, -12, -7, -7],
  ![0, 0, 1, 4, -1, -17, -10, -10],
  ![0, 0, 1, 4, -1, -16, -10, -9],
  ![0, 0, 1, 4, -1, -15, -10, -9],
  ![0, 0, 1, 4, 0, -17, -10, -10],
  ![0, 0, 1, 4, 0, -16, -10, -9],
  ![0, 0, 1, 4, 0, -15, -10, -9],
  ![0, 0, 1, 5, -1, -20, -13, -12],
  ![0, 0, 1, 5, 0, -20, -13, -12],
  ![0, 0, 2, 7, -1, -28, -17, -16],
  ![0, 0, 2, 8, -1, -33, -20, -19],
  ![0, 0, 2, 8, -1, -32, -20, -19],
  ![0, 0, 2, 8, -1, -31, -20, -18],
  ![0, 0, 2, 9, -1, -36, -23, -21],
  ![0, 0, 3, 12, -2, -48, -30, -28],
  ![0, 0, 3, 12, -1, -48, -30, -28],
  ![0, 1, -2, -11, 1, 44, 28, 26],
  ![0, 1, -2, -10, 1, 41, 25, 24],
  ![0, 1, -2, -9, 1, 36, 23, 21],
  ![0, 1, -2, -8, 1, 33, 20, 19],
  ![0, 1, -1, -7, 0, 29, 18, 17],
  ![0, 1, -1, -7, 1, 29, 18, 17],
  ![0, 1, -1, -6, 0, 24, 15, 14],
  ![0, 1, -1, -6, 1, 24, 15, 14],
  ![0, 1, -1, -5, 0, 21, 13, 12]]

/-- Units 150-179 of the explicit list (lexicographic order). -/
def unitChunk5 : List VecZ := [
  ![0, 1, -1, -5, 1, 21, 13, 12],
  ![0, 1, -1, -4, 0, 16, 10, 9],
  ![0, 1, -1, -4, 1, 16, 10, 9],
  ![0, 1, 0, -3, 0, 12, 8, 7],
  ![0, 1, 0, -3, 0, 13, 8, 8],
  ![0, 1, 0, -2, 0, 8, 5, 5],
  ![0, 1, 0, -2, 0, 9, 5, 5],
  ![0, 1, 0, -1, 0, 4, 3, 2],
  ![0, 1, 0, -1, 0, 5, 3, 3],
  ![0, 1, 0, 0, 0, 0, 0, 0],
  ![0, 1, 0, 0, 0, 1, 0, 0],
  ![0, 1, 1, 1, -1, -4, -2, -2],
  ![0, 1, 1, 1, 0, -4, -2, -2],
  ![0, 1, 1, 2, -1, -7, -5, -4],
  ![0, 1, 1, 2, 0, -7, -5, -4],
  ![0, 1, 1, 3, -1, -12, -7, -7],
  ![0, 1, 1, 3, 0, -12, -7, -7],
  ![0, 1, 1, 4, -1, -15, -10, -9],
  ![0, 1, 1, 4, 0, -15, -10, -9],
  ![0, 1, 2, 5, -1, -19, -12, -11],
  ![0, 1, 2, 6, -1, -24, -15, -14],
  ![0, 1, 2, 7, -1, -27, -17, -16],
  ![0, 1, 2, 8, -1, -32, -20, -19],
  ![0, 2, -2, -11, 1, 45, 28, 26],
  ![0, 2, -1, -7, 0, 29, 18, 17],
  ![0, 2, -1, -7, 1, 29, 18, 17],
  ![0, 2, 0, -4, 0, 17, 11, 10],
  ![0, 2, 0, -3, 0, 12, 8, 7],
  ![0, 2, 0, -3, 0, 14, 8, 8],
  ![0, 2, 0, -2, 0, 9, 5, 5]]

/-- Units 180-209 of the explicit list (lexicographic order). -/
def unitChunk6 : List VecZ := [
  ![0, 2, 1, 1, -1, -3, -2, -2],
  ![0, 2, 1, 1, 0, -3, -2, -2],
  ![0, 2, 2, 5, -1, -19, -12, -11],
  ![1, -2, 0, 2, 0, -9, -6, -5],
  ![1, -2, 0, 4, 0, -17, -11, -10],
  ![1, -1, -2, -7, 1, 27, 17, 16],
  ![1, -1, -2, -6, 1, 24, 14, 14],
  ![1, -1, -1, -3, 0, 12, 7, 7],
  ![1, -1, -1, -3, 1, 12, 7, 7],
  ![1, -1, -1, -2, 0, 7, 4, 4],
  ![1, -1, -1, -2, 1, 7, 4, 4],
  ![1, -1, 0, 1, 0, -5, -3, -3],
  ![1, -1, 0, 1, 0, -4, -3, -2],
  ![1, -1, 0, 2, 0, -9, -6, -5],
  ![1, -1, 0, 2, 0, -8, -6, -5],
  ![1, -1, 1, 5, -1, -21, -13, -12],
  ![1, -1, 1, 5, 0, -21, -13, -12],
  ![1, -1, 1, 6, -1, -24, -16, -14],
  ![1, -1, 1, 6, 0, -24, -16, -14],
  ![1, -1, 2, 9, -1, -36, -23, -21],
  ![1, -1, 2, 10, -1, -41, -26, -24],
  ![1, 0, -2, -9, 1, 36, 22, 21],
  ![1, 0, -2, -7, 1, 28, 17, 16],
  ![1, 0, -1, -5, 0, 20, 12, 12],
  ![1, 0, -1, -5, 1, 20, 12, 12],
  ![1, 0, -1, -3, 0, 12, 7, 7],
  ![1, 0, -1, -3, 1, 12, 7, 7],
  ![1, 0, 0, -2, 0, 8, 5, 5],
  ![1, 0, 0, -1, 0, 3, 2, 2],
  ![1, 0, 0, -1, 0, 5, 2, 3]]

/-- Units 210-239 of the explicit list (lexicographic order). -/
def unitChunk7 : List VecZ := [
  ![1, 0, 0, 0, 0, 0, -1, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 1, 0, -5, -3, -3],
  ![1, 0, 0, 1, 0, -3, -3, -2],
  ![1, 0, 0, 2, 0, -8, -6, -5],
  ![1, 0, 1, 3, -1, -12, -8, -7],
  ![1, 0, 1, 3, 0, -12, -8, -7],
  ![1, 0, 1, 5, -1, -20, -13, -12],
  ![1, 0, 1, 5, 0, -20, -13, -12],
  ![1, 0, 2, 7, -1, -28, -18, -16],
  ![1, 0, 2, 9, -1, -36, -23, -21],
  ![1, 1, -2, -10, 1, 41, 25, 24],
  ![1, 1, -2, -9, 1, 36, 22, 21],
  ![1, 1, -1, -6, 0, 24, 15, 14],
  ![1, 1, -1, -6, 1, 24, 15, 14],
  ![1, 1, -1, -5, 0, 21, 12, 12],
  ![1, 1, -1, -5, 1, 21, 12, 12],
  ![1, 1, 0, -2, 0, 8, 5, 5],
  ![1, 1, 0, -2, 0, 9, 5, 5],
  ![1, 1, 0, -1, 0, 4, 2, 2],
  ![1, 1, 0, -1, 0, 5, 2, 3],
  ![1, 1, 1, 2, -1, -7, -5, -4],
  ![1, 1, 1, 2, 0, -7, -5, -4],
  ![1, 1, 1, 3, -1, -12, -8, -7],
  ![1, 1, 1, 3, 0, -12, -8, -7],
  ![1, 1, 2, 6, -1, -24, -15, -14],
  ![1, 1, 2, 7, -1, -27, -18, -16],
  ![1, 2, 0, -4, 0, 17, 10, 10],
  ![1, 2, 0, -2, 0, 9, 5, 5],
  ![2, 0, 0, 0, 0, 0, -1, 0]]

/-- The 240 coefficient vectors `c` with `latticeN c = 1`, in lexicographic order. -/
def unitList : List VecZ :=
  unitChunk0 ++ unitChunk1 ++ unitChunk2 ++ unitChunk3 ++ unitChunk4 ++ unitChunk5 ++ unitChunk6 ++ unitChunk7

theorem unitList_length : unitList.length = 240 := by decide +kernel

/-- Integers `x` with `|p + d x| ≤ B` (for `0 < d`), as an explicit interval. -/
def rng (p d B : ℤ) : List ℤ :=
  (List.range ((B - p) / d + (B + p) / d + 1).toNat).map (fun n : ℕ => -((B + p) / d) + (n : ℤ))

theorem mem_rng {p d B x : ℤ} (hd : 0 < d) (h : |p + d * x| ≤ B) : x ∈ rng p d B := by
  rw [abs_le] at h
  have h1 : -x ≤ (B + p) / d := (Int.le_ediv_iff_mul_le hd).2 (by nlinarith)
  have h2 : x ≤ (B - p) / d := (Int.le_ediv_iff_mul_le hd).2 (by nlinarith)
  unfold rng
  rw [List.mem_map]
  refine ⟨(x + (B + p) / d).toNat, List.mem_range.2 ?_, ?_⟩
  · generalize (B + p) / d = q1 at *
    generalize (B - p) / d = q2 at *
    omega
  · generalize (B + p) / d = q1 at *
    omega

/-- The candidate box: `k = latticeVec c` is triangular in `c` with diagonal
`6, 3, 2, 2, 12, 6, 12, 12`, and `|k_i| ≤ 12, 8, 6, 4, 12, 8, 6, 4` on the unit sphere. -/
def candidates : List VecZ :=
  (rng 0 6 12).flatMap fun x0 => (rng 0 3 8).flatMap fun x1 => (rng 0 2 6).flatMap fun x2 =>
  (rng (3 * x1 - 8 * x2) 2 4).flatMap fun x3 => (rng (6 * x2) 12 12).flatMap fun x4 =>
  (rng (-3 * x1 + 24 * x3) 6 8).flatMap fun x5 =>
  (rng (6 * x0 - 8 * x2 + 32 * x3) 12 6).flatMap fun x6 =>
  (rng (3 * x1 - 8 * x2 + 6 * x3 - 6 * x5) 12 4).map fun x7 => ![x0, x1, x2, x3, x4, x5, x6, x7]

/-- Kernel evaluation (no native code): the unit-norm candidates are exactly `unitList`. -/
theorem candidates_filter :
    candidates.filter (fun c => decide (latticeN c = 1)) = unitList := by
  decide +kernel

theorem unitList_nodup : unitList.Nodup := by
  decide +kernel

/-- `144 latticeN c` as the weighted sum of squares of the coordinates of `latticeVec c`. -/
theorem latticeN_expand (c : VecZ) :
    144 * latticeN c = (6 * c 0) ^ 2 + 2 * (3 * c 1) ^ 2 + 3 * (2 * c 2) ^ 2 +
      6 * (3 * c 1 - 8 * c 2 + 2 * c 3) ^ 2 + (6 * c 2 + 12 * c 4) ^ 2 +
      2 * (-3 * c 1 + 24 * c 3 + 6 * c 5) ^ 2 + 3 * (6 * c 0 - 8 * c 2 + 32 * c 3 + 12 * c 6) ^ 2 +
      6 * (3 * c 1 - 8 * c 2 + 6 * c 3 - 6 * c 5 + 12 * c 7) ^ 2 := by
  unfold latticeN
  ring

private theorem abs_le_of_sq_lt {x B : ℤ} (hB : 0 ≤ B) (h : x ^ 2 < (B + 1) ^ 2) : |x| ≤ B :=
  Int.lt_add_one_iff.mp (abs_lt_of_sq_lt_sq h (by omega))

/-- (2c) Completeness of the search box. -/
theorem mem_candidates {c : VecZ} (h : latticeN c = 1) : c ∈ candidates := by
  have he := latticeN_expand c
  rw [h] at he
  have s0 := sq_nonneg (6 * c 0)
  have s1 := sq_nonneg (3 * c 1)
  have s2 := sq_nonneg (2 * c 2)
  have s3 := sq_nonneg (3 * c 1 - 8 * c 2 + 2 * c 3)
  have s4 := sq_nonneg (6 * c 2 + 12 * c 4)
  have s5 := sq_nonneg (-3 * c 1 + 24 * c 3 + 6 * c 5)
  have s6 := sq_nonneg (6 * c 0 - 8 * c 2 + 32 * c 3 + 12 * c 6)
  have s7 := sq_nonneg (3 * c 1 - 8 * c 2 + 6 * c 3 - 6 * c 5 + 12 * c 7)
  have b0 : |0 + 6 * c 0| ≤ 12 := by rw [zero_add]; exact abs_le_of_sq_lt (by norm_num) (by linarith)
  have b1 : |0 + 3 * c 1| ≤ 8 := by rw [zero_add]; exact abs_le_of_sq_lt (by norm_num) (by linarith)
  have b2 : |0 + 2 * c 2| ≤ 6 := by rw [zero_add]; exact abs_le_of_sq_lt (by norm_num) (by linarith)
  have b3 : |3 * c 1 - 8 * c 2 + 2 * c 3| ≤ 4 := abs_le_of_sq_lt (by norm_num) (by linarith)
  have b4 : |6 * c 2 + 12 * c 4| ≤ 12 := abs_le_of_sq_lt (by norm_num) (by linarith)
  have b5 : |-3 * c 1 + 24 * c 3 + 6 * c 5| ≤ 8 := abs_le_of_sq_lt (by norm_num) (by linarith)
  have b6 : |6 * c 0 - 8 * c 2 + 32 * c 3 + 12 * c 6| ≤ 6 :=
    abs_le_of_sq_lt (by norm_num) (by linarith)
  have b7 : |3 * c 1 - 8 * c 2 + 6 * c 3 - 6 * c 5 + 12 * c 7| ≤ 4 :=
    abs_le_of_sq_lt (by norm_num) (by linarith)
  simp only [candidates, List.mem_flatMap, List.mem_map]
  refine ⟨c 0, mem_rng (by norm_num) b0, c 1, mem_rng (by norm_num) b1,
    c 2, mem_rng (by norm_num) b2, c 3, mem_rng (by norm_num) b3,
    c 4, mem_rng (by norm_num) b4, c 5, mem_rng (by norm_num) b5,
    c 6, mem_rng (by norm_num) b6, c 7, mem_rng (by norm_num) b7, ?_⟩
  funext i
  fin_cases i <;> rfl

/-- (2) and (2c): `unitList` is exactly the set of coefficient vectors of norm one. -/
theorem mem_unitList_iff (c : VecZ) : c ∈ unitList ↔ latticeN c = 1 := by
  rw [← candidates_filter, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨mem_candidates h, h⟩⟩

theorem latticeN_of_mem {c : VecZ} (hc : c ∈ unitList) : latticeN c = 1 :=
  (mem_unitList_iff c).1 hc

/-! ### Physical vectors, the original product and conjugation -/

theorem latticeVec_add (c d : VecZ) : latticeVec (c + d) = latticeVec c + latticeVec d := by
  funext i
  simp only [latticeVec, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem physicalVec_add (k l : VecZ) : physicalVec (k + l) = physicalVec k + physicalVec l := by
  funext i
  simp only [physicalVec, castZ, Pi.smul_apply, Pi.add_apply, smul_eq_mul, Int.cast_add]
  ring

theorem latticeVec_injective {c d : VecZ} (h : latticeVec c = latticeVec d) : c = d := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  have h5 := congrFun h 5
  have h6 := congrFun h 6
  have h7 := congrFun h 7
  simp only [latticeVec_apply, Generations.octB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue] at h0 h1 h2 h3 h4 h5 h6 h7
  funext i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> omega

theorem physicalVec_injective {k l : VecZ} (h : physicalVec k = physicalVec l) : k = l := by
  funext i
  have hi := congrFun h i
  simp only [physicalVec, castZ, Pi.smul_apply, smul_eq_mul] at hi
  have : (k i : ℝ) = l i := by linarith
  exact_mod_cast this

theorem phys_injective {c d : VecZ}
    (h : physicalVec (latticeVec c) = physicalVec (latticeVec d)) : c = d :=
  latticeVec_injective (physicalVec_injective h)

/-- The physical polarization of two original octavians is the integer `polarC`. -/
def polarC (c d : VecZ) : ℤ := latticeN (c + d) - latticeN c - latticeN d

theorem polar_phys (c d : VecZ) :
    polar (physicalVec (latticeVec c)) (physicalVec (latticeVec d)) = (polarC c d : ℝ) := by
  rw [polar, ← physicalVec_add, ← latticeVec_add, latticeN_eval, latticeN_eval, latticeN_eval,
    polarC]
  push_cast
  ring

theorem latticeN_latticeProduct (c d : VecZ) :
    latticeN (latticeProduct c d) = latticeN c * latticeN d := by
  have h := normSq_star (physicalVec (latticeVec c)) (physicalVec (latticeVec d))
  rw [physical_latticeProduct, latticeN_eval, latticeN_eval, latticeN_eval] at h
  exact_mod_cast h

/-- The original integral product `starZ` of two lattice points is `12` times the
lattice point with coefficients `latticeProduct` (scale-12 coordinates). -/
theorem starZ_latticeVec (c d : VecZ) :
    Generations.starZ (latticeVec c) (latticeVec d) = 12 • latticeVec (latticeProduct c d) := by
  have h := physical_latticeProduct c d
  have hs : star (castZ (latticeVec c)) (castZ (latticeVec d)) =
      castZ (Generations.starZ (latticeVec c) (latticeVec d)) := star_intCast _ _
  simp only [physicalVec, star_smul_left, star_smul_right, hs, smul_smul] at h
  funext i
  have hi := congrFun h i
  simp only [castZ, Pi.smul_apply, smul_eq_mul] at hi
  have : (Generations.starZ (latticeVec c) (latticeVec d) i : ℝ) =
      12 * (latticeVec (latticeProduct c d) i : ℝ) := by linarith
  simp only [Pi.smul_apply]
  exact_mod_cast this

theorem octConj_physicalVec (k : VecZ) : octConj (physicalVec k) = physicalVec (conjZ k) := by
  funext i
  fin_cases i <;>
    simp [octConj, physicalVec, castZ, conjZ]

theorem octConj_phys (c : VecZ) :
    octConj (physicalVec (latticeVec c)) = physicalVec (latticeVec (conjCoefficients c)) := by
  rw [latticeVec_conj, octConj_physicalVec]

theorem latticeN_conjCoefficients (c : VecZ) : latticeN (conjCoefficients c) = latticeN c := by
  have h := normSq_octConj (physicalVec (latticeVec c))
  rw [octConj_phys, latticeN_eval, latticeN_eval] at h
  exact_mod_cast h

theorem conjCoefficients_involutive (c : VecZ) : conjCoefficients (conjCoefficients c) = c := by
  funext i
  fin_cases i <;> simp [conjCoefficients]

/-! ### (2a) Multiplication and conjugation permute the units -/

theorem perm_of_maps_to (f : VecZ → VecZ) (hmap : ∀ d ∈ unitList, f d ∈ unitList)
    (hinj : ∀ d ∈ unitList, ∀ d' ∈ unitList, f d = f d' → d = d') :
    (unitList.map f).Perm unitList := by
  refine ((List.Nodup.map_on hinj unitList_nodup).subperm ?_).perm_of_length_le (by simp)
  intro x hx
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
  exact hmap d hd

theorem latticeProduct_mem {c d : VecZ} (hc : c ∈ unitList) (hd : d ∈ unitList) :
    latticeProduct c d ∈ unitList := by
  rw [mem_unitList_iff, latticeN_latticeProduct, latticeN_of_mem hc, latticeN_of_mem hd]
  rfl

/-- (2a) Left multiplication by a unit permutes the units. -/
theorem unit_left_perm {c : VecZ} (hc : c ∈ unitList) :
    (unitList.map (latticeProduct c)).Perm unitList := by
  refine perm_of_maps_to _ (fun d hd => latticeProduct_mem hc hd) ?_
  intro d _ d' _ h
  apply phys_injective
  have h' := congrArg (fun x => star (octConj (physicalVec (latticeVec c)))
    (physicalVec (latticeVec x))) h
  simp only [← physical_latticeProduct, star_octConj_left, latticeN_eval,
    latticeN_of_mem hc, Int.cast_one, one_smul] at h'
  exact h'

/-- (2a) Right multiplication by a unit permutes the units. -/
theorem unit_right_perm {c : VecZ} (hc : c ∈ unitList) :
    (unitList.map (fun d => latticeProduct d c)).Perm unitList := by
  refine perm_of_maps_to _ (fun d hd => latticeProduct_mem hd hc) ?_
  intro d _ d' _ h
  apply phys_injective
  have h' := congrArg (fun x => star (physicalVec (latticeVec x))
    (octConj (physicalVec (latticeVec c)))) h
  simp only [← physical_latticeProduct, star_star_octConj_right, latticeN_eval,
    latticeN_of_mem hc, Int.cast_one, one_smul] at h'
  exact h'

/-- Conjugation permutes the units. -/
theorem unit_conj_perm : (unitList.map conjCoefficients).Perm unitList := by
  refine perm_of_maps_to _ (fun d hd => ?_) ?_
  · rw [mem_unitList_iff, latticeN_conjCoefficients]
    exact latticeN_of_mem hd
  · intro d _ d' _ h
    rw [← conjCoefficients_involutive d, h, conjCoefficients_involutive]

/-! ### (2b) The degree-8 certificate -/

/-- Coefficients of the identity octavian `1 = physicalVec (latticeVec oneC)`. -/
def oneC : VecZ := ![2, 0, 0, 0, 0, 0, -1, 0]

theorem phys_oneC : physicalVec (latticeVec oneC) = e0 := by
  funext i
  fin_cases i <;>
    simp [physicalVec, castZ, latticeVec_apply, oneC, Generations.octB, e0]

theorem oneC_mem : oneC ∈ unitList := by
  rw [mem_unitList_iff]
  decide

theorem latticeProduct_oneC (r : VecZ) : latticeProduct r oneC = r := by
  apply phys_injective
  rw [← physical_latticeProduct, phys_oneC, star_e0_right]

theorem polarC_latticeProduct (r a b : VecZ) :
    polarC (latticeProduct r a) (latticeProduct r b) = latticeN r * polarC a b := by
  have h := polar_star_left_both (physicalVec (latticeVec r)) (physicalVec (latticeVec a))
    (physicalVec (latticeVec b))
  rw [physical_latticeProduct, physical_latticeProduct, polar_phys, polar_phys,
    latticeN_eval] at h
  exact_mod_cast h

/-- The identity row: `Σ_u polar(1, u)^8 = 2·2^8 + 112 = 624` (kernel evaluation). -/
theorem sum_polar_oneC : (unitList.map fun u => polarC oneC u ^ 8).sum = 624 := by
  decide +kernel

/-- Every row: `Σ_u polar(r, u)^8 = 624` for each unit `r`. -/
theorem sum_polar_row {r : VecZ} (hr : r ∈ unitList) :
    (unitList.map fun u => polarC r u ^ 8).sum = 624 := by
  have hp := ((unit_left_perm hr).map (fun u => polarC r u ^ 8)).sum_eq
  rw [← hp, List.map_map, ← sum_polar_oneC]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply]
  have h1 : polarC r (latticeProduct r u) =
      polarC (latticeProduct r oneC) (latticeProduct r u) := by
    rw [latticeProduct_oneC]
  rw [h1, polarC_latticeProduct, latticeN_of_mem hr, one_mul]

theorem sum_const_unitList (a : ℤ) : (unitList.map fun _ => a).sum = 240 * a := by
  rw [List.map_const', List.sum_replicate, unitList_length]
  simp

/-- `Σ_{r,u} polar(r,u)^8 = 240 · 624`. -/
theorem degree8_pair_sum :
    (unitList.map fun r => (unitList.map fun u => polarC r u ^ 8).sum).sum = 149760 := by
  rw [List.map_congr_left (fun r hr => sum_polar_row hr), sum_const_unitList]
  norm_num

/-- The inner sum over `t`, reduced by (2a): `Σ_t polar(r, conj(s t))^8 = 624`. -/
theorem sum_inner {r s : VecZ} (hr : r ∈ unitList) (hs : s ∈ unitList) :
    (unitList.map fun t => polarC r (conjCoefficients (latticeProduct s t)) ^ 8).sum = 624 := by
  have h1 := ((unit_left_perm hs).map
    (fun u => polarC r (conjCoefficients u) ^ 8)).sum_eq
  have h2 := (unit_conj_perm.map (fun u => polarC r u ^ 8)).sum_eq
  rw [List.map_map] at h1 h2
  calc (unitList.map fun t => polarC r (conjCoefficients (latticeProduct s t)) ^ 8).sum
      = (unitList.map ((fun u => polarC r (conjCoefficients u) ^ 8) ∘ latticeProduct s)).sum :=
        rfl
    _ = (unitList.map fun u => polarC r (conjCoefficients u) ^ 8).sum := h1
    _ = (unitList.map ((fun u => polarC r u ^ 8) ∘ conjCoefficients)).sum := rfl
    _ = (unitList.map fun u => polarC r u ^ 8).sum := h2
    _ = 624 := sum_polar_row hr

/-- (2b) The degree-8 certificate on the integer coefficients. -/
theorem degree8_certificate :
    (unitList.map fun r => (unitList.map fun s => (unitList.map fun t =>
      polarC r (conjCoefficients (latticeProduct s t)) ^ 8).sum).sum).sum = 35942400 := by
  have h : ∀ r ∈ unitList, (unitList.map fun s => (unitList.map fun t =>
      polarC r (conjCoefficients (latticeProduct s t)) ^ 8).sum).sum = 240 * 624 := by
    intro r hr
    rw [List.map_congr_left (fun s hs => sum_inner hr hs), sum_const_unitList]
  rw [List.map_congr_left h, sum_const_unitList]
  norm_num

/-- The polar value in the certificate, on the physical octavians. -/
theorem polar_phys_conj_star (r s t : VecZ) :
    polar (physicalVec (latticeVec r))
        (octConj (star (physicalVec (latticeVec s)) (physicalVec (latticeVec t)))) =
      (polarC r (conjCoefficients (latticeProduct s t)) : ℝ) := by
  rw [physical_latticeProduct, octConj_phys, polar_phys]

/-- (2b) The degree-8 certificate on the physical octavians `physicalVec (latticeVec c)`. -/
theorem degree8_certificate_phys :
    (unitList.map fun r => (unitList.map fun s => (unitList.map fun t =>
      polar (physicalVec (latticeVec r))
        (octConj (star (physicalVec (latticeVec s)) (physicalVec (latticeVec t)))) ^ 8).sum).sum).sum
      = (35942400 : ℝ) := by
  simp only [polar_phys_conj_star]
  have h := congrArg (fun z : ℤ => (z : ℝ)) degree8_certificate
  simp only [Int.cast_list_sum, List.map_map] at h
  convert h using 1
  simp [Function.comp_def, Int.cast_list_sum, List.map_map]

/-! ### `shell 1` -/

theorem normZ_latticeVec (c : VecZ) :
    Generations.normZ (latticeVec c) = 144 * latticeN c := by
  have h := physicalVec_norm (latticeVec c)
  rw [latticeN_eval] at h
  have : (Generations.normZ (latticeVec c) : ℝ) = 144 * (latticeN c : ℝ) := by linarith
  exact_mod_cast this

/-- (2c) `shell 1` is the image of `unitList` under `latticeVec`. -/
theorem shell_one_eq : shell 1 = (unitList.map latticeVec).toFinset := by
  ext k
  simp only [mem_shell, IsOctavian, List.mem_toFinset, List.mem_map, mem_unitList_iff]
  constructor
  · rintro ⟨⟨c, rfl⟩, hk⟩
    refine ⟨c, ?_, rfl⟩
    rw [normZ_latticeVec] at hk
    omega
  · rintro ⟨c, hc, rfl⟩
    refine ⟨⟨c, rfl⟩, ?_⟩
    rw [normZ_latticeVec, hc]
    rfl

theorem unitList_map_latticeVec_nodup : (unitList.map latticeVec).Nodup :=
  List.Nodup.map_on (fun _ _ _ _ h => latticeVec_injective h) unitList_nodup

/-- (2c) The original unit shell has exactly 240 points. -/
theorem shell_one_card : (shell 1).card = 240 := by
  rw [shell_one_eq, List.toFinset_card_of_nodup unitList_map_latticeVec_nodup, List.length_map,
    unitList_length]

/-- (2b) over `shell 1`: `Σ_{k₁,k₂,k₃ ∈ shell 1} polar(k₁/12, conj((k₂/12)(k₃/12)))^8 = 35942400`. -/
theorem degree8_certificate_shell :
    ∑ k₁ ∈ shell 1, ∑ k₂ ∈ shell 1, ∑ k₃ ∈ shell 1,
      polar (physicalVec k₁) (octConj (star (physicalVec k₂) (physicalVec k₃))) ^ 8 =
      (35942400 : ℝ) := by
  rw [shell_one_eq]
  simp only [List.sum_toFinset _ unitList_map_latticeVec_nodup, List.map_map, Function.comp_def]
  exact degree8_certificate_phys

end DesertOctavian.V228
