import TauThreeDigits

/-!
# V318 left-Moufang lattice transport on the original octavians: ring laws (structural only)

Unchanged original objects, imported and never re-defined: `DesertOctavian.star`,
`DesertOctavian.normSq`, `DesertOctavian.octConj` (`ClockAlgebra.lean:9,29,33`) with the
committed `star_octConj_left`, `star_smul_left`, `star_smul_right`, `octConj_involutive`,
`normSq_octConj` (`ClockAlgebra.lean:129,150,158,124,119`); the committed V231 associator
`V231.assoc a b c = star (star a b) c - star a (star b c)` (`TauThreeDigits.lean:58`) with its
reviewed alternative-algebra lemmas `V231.assoc_mul_left_right` (`[x, y, x z] = [x, y, z] x`),
`V231.assoc_mul_first_mid'` (`[x z, x, y] = [y, z, x] x`), `V231.assoc_swap12`,
`V231.assoc_cyclic`, `V231.star_neg_left`; the V228 right cancellation
`V228.star_star_octConj_right` and `V228.star_add_left` (`ProductBlindness.lean`).
This module defines no new object (only the helper `ext8` and lemmas).

Over every commutative ring `R` and all `x y z q c v : Fin 8 → R`:
* (S1) left Moufang: `star z (star x (star z y)) = star (star (star z x) z) y`;
* (S2) the Λ-formula:
  `normSq v • star (octConj v) (star q c) = star (star (star (octConj v) q) (octConj v)) (star v c)`;
* (S3) the defect split D5:
  `star (octConj v) (star q c) - star (star (octConj v) q) c = V231.assoc v q c`;
* the left-inclusion law behind S4(a): `normSq v • star x (star v c) =
  star (octConj v) (star (star (star v x) v) c)` (S1 with `z = v`, then left alternativity);
* (S5) the D-law in record form:
  `star (star (star (star (octConj v) q) (octConj v)) v) c = normSq v • star (star (octConj v) q) c`.
(S1) is derived from the committed V231 identities; (S3) is checked coordinatewise (one lemma
per coordinate, `ring`), with default limits. Structural only: no weight coupling, history map,
sign, bound or RH claim.
-/

namespace DesertOctavian.V318

open DesertOctavian

/-- Componentwise extensionality on `Fin 8`. -/
theorem ext8 {α : Type*} {u v : Fin 8 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) (h6 : u 6 = v 6) (h7 : u 7 = v 7) :
    u = v := by
  funext s
  fin_cases s <;> assumption

section Ring

variable {R : Type*} [CommRing R]

/-! ### (S1) left Moufang -/

/-- The left-Moufang defect is a sum of two associators:
`((z x) z) y - z (x (z y)) = [z x, z, y] + [z, x, z y]`. -/
theorem moufang_defect_eq (x y z : Fin 8 → R) :
    star (star (star z x) z) y - star z (star x (star z y)) =
      V231.assoc (star z x) z y + V231.assoc z x (star z y) := by
  simp only [V231.assoc]
  abel

/-- The two associators cancel: `[z x, z, y] + [z, x, z y] = ([y, x, z] + [z, x, y]) z = 0`. -/
theorem moufang_assoc_sum (x y z : Fin 8 → R) :
    V231.assoc (star z x) z y + V231.assoc z x (star z y) = 0 := by
  have h1 : V231.assoc (star z x) z y = star (V231.assoc y x z) z :=
    V231.assoc_mul_first_mid' z y x
  have h2 : V231.assoc z x (star z y) = star (V231.assoc z x y) z :=
    V231.assoc_mul_left_right z x y
  rw [h1, h2, V231.assoc_swap12 x y z, V231.assoc_cyclic z x y, V231.star_neg_left]
  abel

/-- (S1) Left Moufang: `z (x (z y)) = ((z x) z) y`, over every commutative ring. -/
theorem left_moufang (x y z : Fin 8 → R) :
    star z (star x (star z y)) = star (star (star z x) z) y := by
  have h : star (star (star z x) z) y - star z (star x (star z y)) = 0 := by
    rw [moufang_defect_eq, moufang_assoc_sum]
  exact (sub_eq_zero.mp h).symm

/-! ### (S2) the Λ-formula -/

/-- (S2) The Λ-formula: `N(v) v̄ (q c) = ((v̄ q) v̄) (v c)`. -/
theorem lambda_formula (q c v : Fin 8 → R) :
    normSq v • star (octConj v) (star q c) =
      star (star (star (octConj v) q) (octConj v)) (star v c) := by
  rw [← left_moufang q (star v c) (octConj v), star_octConj_left v c, star_smul_right,
    star_smul_right]

/-- The left-inclusion law behind S4(a): `N(v) x (v c) = v̄ (((v x) v) c)`. -/
theorem moufang_left_incl (x c v : Fin 8 → R) :
    normSq v • star x (star v c) = star (octConj v) (star (star (star v x) v) c) := by
  rw [← left_moufang x c v, star_octConj_left]

/-! ### (S3) the defect split D5 -/

theorem defect_split_0 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 0 = V231.assoc v q c 0 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem defect_split_1 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 1 = V231.assoc v q c 1 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem defect_split_2 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 2 = V231.assoc v q c 2 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem defect_split_3 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 3 = V231.assoc v q c 3 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem defect_split_4 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 4 = V231.assoc v q c 4 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem defect_split_5 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 5 = V231.assoc v q c 5 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem defect_split_6 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 6 = V231.assoc v q c 6 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem defect_split_7 (q c v : Fin 8 → R) :
    (star (octConj v) (star q c) - star (star (octConj v) q) c) 7 = V231.assoc v q c 7 := by
  simp only [V231.assoc, star, octConj, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- (S3) The defect split D5: `v̄ (q c) - (v̄ q) c = [v, q, c]`. -/
theorem defect_split (q c v : Fin 8 → R) :
    star (octConj v) (star q c) - star (star (octConj v) q) c = V231.assoc v q c :=
  ext8 (defect_split_0 q c v) (defect_split_1 q c v) (defect_split_2 q c v)
    (defect_split_3 q c v) (defect_split_4 q c v) (defect_split_5 q c v)
    (defect_split_6 q c v) (defect_split_7 q c v)

/-! ### (S5) the D-law in record form -/

/-- Right cancellation `(x ⋆ ū) ⋆ u = N(u) x`, from the V228 right cancellation. -/
theorem star_octConj_star_right (x u : Fin 8 → R) :
    star (star x (octConj u)) u = normSq u • x := by
  simpa only [octConj_involutive, normSq_octConj] using
    V228.star_star_octConj_right x (octConj u)

/-- (S5) The D-law in record form: `(((v̄ q) v̄) v) c = N(v) ((v̄ q) c)`. -/
theorem dLaw_record (q c v : Fin 8 → R) :
    star (star (star (star (octConj v) q) (octConj v)) v) c =
      normSq v • star (star (octConj v) q) c := by
  rw [star_octConj_star_right, star_smul_left]

end Ring

end DesertOctavian.V318
