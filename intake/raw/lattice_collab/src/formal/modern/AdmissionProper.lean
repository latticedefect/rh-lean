import CollisionExtraction

/-! A nonzero linear map cannot admit every actual field multiplier under the
weighted scalar-symmetry condition. The 64 algebraic recoveries below use only
`fieldMul`, `coordinateBasis`, and `weightedInner`; each is checked by Lean.
No rank computation, determinant, Python output, or count estimate is a premise. -/
namespace DesertOctavian.V160
open V133 V138

section Ring
variable {R : Type*} [CommRing R]

/-- A weighted scalar-diagonal defect of the actual basis-multiplied operator. -/
def basisDefect (F : (Fin 8 → R) → (Fin 8 → R)) (r i j : Fin 8) : R :=
  weightedInner (coordinateBasis i) (fieldMul (coordinateBasis r) (F (coordinateBasis j))) +
    weightedInner (fieldMul (coordinateBasis r) (F (coordinateBasis i))) (coordinateBasis j) -
    weightedInner (coordinateBasis i : Fin 8 → R) (coordinateBasis j) *
      (weightedInner (coordinateBasis 0) (fieldMul (coordinateBasis r) (F (coordinateBasis 0))) +
        weightedInner (fieldMul (coordinateBasis r) (F (coordinateBasis 0))) (coordinateBasis 0))

/-- Scalar symmetry forces each actual basis defect to vanish. -/
theorem basisDefect_eq_zero (F : (Fin 8 → R) → (Fin 8 → R)) (r : Fin 8)
    (hs : ScalarSymmetric (fun v => fieldMul (coordinateBasis r) (F v)))
    (i j : Fin 8) : basisDefect F r i j = 0 := by
  rcases hs with ⟨c,hc⟩
  have h00 := hc (coordinateBasis 0) (coordinateBasis 0)
  have hij := hc (coordinateBasis i) (coordinateBasis j)
  unfold basisDefect
  rw [add_comm (weightedInner (coordinateBasis i) _), hij,
    add_comm (weightedInner (coordinateBasis 0) _), h00]
  have he : weightedInner (coordinateBasis 0 : Fin 8 → R) (coordinateBasis 0) = 1 := by
    norm_num [weightedInner, coordinateBasis, Fin.ext_iff]
  rw [he]
  ring

end Ring

section Field
variable {K : Type*} [Field K]

private theorem defect_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 0 1 =
      (1 : K) * F (coordinateBasis 1) 0 +
      (2 : K) * F (coordinateBasis 0) 1 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 0 2 =
      (1 : K) * F (coordinateBasis 2) 0 +
      (3 : K) * F (coordinateBasis 0) 2 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 0 3 =
      (1 : K) * F (coordinateBasis 3) 0 +
      (6 : K) * F (coordinateBasis 0) 3 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 0 4 =
      (1 : K) * F (coordinateBasis 4) 0 +
      (1 : K) * F (coordinateBasis 0) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 0 5 =
      (1 : K) * F (coordinateBasis 5) 0 +
      (2 : K) * F (coordinateBasis 0) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 0 6 =
      (1 : K) * F (coordinateBasis 6) 0 +
      (3 : K) * F (coordinateBasis 0) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 0 7 =
      (1 : K) * F (coordinateBasis 7) 0 +
      (6 : K) * F (coordinateBasis 0) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_9 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 1 1 =
      (-4 : K) * F (coordinateBasis 0) 0 +
      (4 : K) * F (coordinateBasis 1) 1 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_10 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 1 2 =
      (2 : K) * F (coordinateBasis 2) 1 +
      (3 : K) * F (coordinateBasis 1) 2 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_11 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 1 3 =
      (2 : K) * F (coordinateBasis 3) 1 +
      (6 : K) * F (coordinateBasis 1) 3 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_12 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 1 4 =
      (2 : K) * F (coordinateBasis 4) 1 +
      (1 : K) * F (coordinateBasis 1) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_13 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 1 5 =
      (2 : K) * F (coordinateBasis 5) 1 +
      (2 : K) * F (coordinateBasis 1) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_14 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 1 6 =
      (2 : K) * F (coordinateBasis 6) 1 +
      (3 : K) * F (coordinateBasis 1) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_15 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 1 7 =
      (2 : K) * F (coordinateBasis 7) 1 +
      (6 : K) * F (coordinateBasis 1) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_18 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 2 2 =
      (-6 : K) * F (coordinateBasis 0) 0 +
      (6 : K) * F (coordinateBasis 2) 2 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_19 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 2 3 =
      (3 : K) * F (coordinateBasis 3) 2 +
      (6 : K) * F (coordinateBasis 2) 3 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_20 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 2 4 =
      (3 : K) * F (coordinateBasis 4) 2 +
      (1 : K) * F (coordinateBasis 2) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_21 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 2 5 =
      (3 : K) * F (coordinateBasis 5) 2 +
      (2 : K) * F (coordinateBasis 2) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_22 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 2 6 =
      (3 : K) * F (coordinateBasis 6) 2 +
      (3 : K) * F (coordinateBasis 2) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_23 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 2 7 =
      (3 : K) * F (coordinateBasis 7) 2 +
      (6 : K) * F (coordinateBasis 2) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_27 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 3 3 =
      (-12 : K) * F (coordinateBasis 0) 0 +
      (12 : K) * F (coordinateBasis 3) 3 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_28 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 3 4 =
      (6 : K) * F (coordinateBasis 4) 3 +
      (1 : K) * F (coordinateBasis 3) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_29 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 3 5 =
      (6 : K) * F (coordinateBasis 5) 3 +
      (2 : K) * F (coordinateBasis 3) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_30 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 3 6 =
      (6 : K) * F (coordinateBasis 6) 3 +
      (3 : K) * F (coordinateBasis 3) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_31 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 3 7 =
      (6 : K) * F (coordinateBasis 7) 3 +
      (6 : K) * F (coordinateBasis 3) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_36 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 4 4 =
      (-2 : K) * F (coordinateBasis 0) 0 +
      (2 : K) * F (coordinateBasis 4) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_37 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 4 5 =
      (1 : K) * F (coordinateBasis 5) 4 +
      (2 : K) * F (coordinateBasis 4) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_38 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 4 6 =
      (1 : K) * F (coordinateBasis 6) 4 +
      (3 : K) * F (coordinateBasis 4) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_39 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 4 7 =
      (1 : K) * F (coordinateBasis 7) 4 +
      (6 : K) * F (coordinateBasis 4) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_45 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 5 5 =
      (-4 : K) * F (coordinateBasis 0) 0 +
      (4 : K) * F (coordinateBasis 5) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_46 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 5 6 =
      (2 : K) * F (coordinateBasis 6) 5 +
      (3 : K) * F (coordinateBasis 5) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_47 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 5 7 =
      (2 : K) * F (coordinateBasis 7) 5 +
      (6 : K) * F (coordinateBasis 5) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_54 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 6 6 =
      (-6 : K) * F (coordinateBasis 0) 0 +
      (6 : K) * F (coordinateBasis 6) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_55 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 6 7 =
      (3 : K) * F (coordinateBasis 7) 6 +
      (6 : K) * F (coordinateBasis 6) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_63 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 0 7 7 =
      (-12 : K) * F (coordinateBasis 0) 0 +
      (12 : K) * F (coordinateBasis 7) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_65 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 0 1 =
      (2 : K) * F (coordinateBasis 0) 0 +
      (2 : K) * F (coordinateBasis 1) 1 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_66 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 0 2 =
      (2 : K) * F (coordinateBasis 2) 1 +
      (6 : K) * F (coordinateBasis 0) 3 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_67 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 0 3 =
      (2 : K) * F (coordinateBasis 3) 1 +
      (6 : K) * F (coordinateBasis 0) 2 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_68 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 0 4 =
      (2 : K) * F (coordinateBasis 4) 1 +
      (2 : K) * F (coordinateBasis 0) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_69 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 0 5 =
      (2 : K) * F (coordinateBasis 5) 1 +
      (2 : K) * F (coordinateBasis 0) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_70 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 0 6 =
      (2 : K) * F (coordinateBasis 6) 1 +
      (6 : K) * F (coordinateBasis 0) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_71 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 0 7 =
      (2 : K) * F (coordinateBasis 7) 1 +
      (6 : K) * F (coordinateBasis 0) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_73 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 1 1 =
      (4 : K) * F (coordinateBasis 1) 0 +
      (-8 : K) * F (coordinateBasis 0) 1 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_82 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 2 2 =
      (-12 : K) * F (coordinateBasis 0) 1 +
      (12 : K) * F (coordinateBasis 2) 3 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_84 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 2 4 =
      (6 : K) * F (coordinateBasis 4) 3 +
      (2 : K) * F (coordinateBasis 2) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_85 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 2 5 =
      (6 : K) * F (coordinateBasis 5) 3 +
      (2 : K) * F (coordinateBasis 2) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_86 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 2 6 =
      (6 : K) * F (coordinateBasis 6) 3 +
      (6 : K) * F (coordinateBasis 2) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_87 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 2 7 =
      (6 : K) * F (coordinateBasis 7) 3 +
      (6 : K) * F (coordinateBasis 2) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_100 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 4 4 =
      (-4 : K) * F (coordinateBasis 0) 1 +
      (4 : K) * F (coordinateBasis 4) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_102 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 4 6 =
      (2 : K) * F (coordinateBasis 6) 5 +
      (6 : K) * F (coordinateBasis 4) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_103 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 4 7 =
      (2 : K) * F (coordinateBasis 7) 5 +
      (6 : K) * F (coordinateBasis 4) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_118 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 1 6 6 =
      (-12 : K) * F (coordinateBasis 0) 1 +
      (12 : K) * F (coordinateBasis 6) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_129 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 0 1 =
      (3 : K) * F (coordinateBasis 1) 2 +
      (6 : K) * F (coordinateBasis 0) 3 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_132 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 0 4 =
      (3 : K) * F (coordinateBasis 4) 2 +
      (3 : K) * F (coordinateBasis 0) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_133 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 0 5 =
      (3 : K) * F (coordinateBasis 5) 2 +
      (6 : K) * F (coordinateBasis 0) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_134 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 0 6 =
      (3 : K) * F (coordinateBasis 6) 2 +
      (3 : K) * F (coordinateBasis 0) 4 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_135 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 0 7 =
      (3 : K) * F (coordinateBasis 7) 2 +
      (6 : K) * F (coordinateBasis 0) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_146 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 2 2 =
      (6 : K) * F (coordinateBasis 2) 0 +
      (-18 : K) * F (coordinateBasis 0) 2 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_164 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 4 4 =
      (-6 : K) * F (coordinateBasis 0) 2 +
      (6 : K) * F (coordinateBasis 4) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_165 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 2 4 5 =
      (3 : K) * F (coordinateBasis 5) 6 +
      (6 : K) * F (coordinateBasis 4) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_257 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 4 0 1 =
      (-1 : K) * F (coordinateBasis 1) 4 +
      (-2 : K) * F (coordinateBasis 0) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_258 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 4 0 2 =
      (-1 : K) * F (coordinateBasis 2) 4 +
      (-3 : K) * F (coordinateBasis 0) 6 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_259 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 4 0 3 =
      (-1 : K) * F (coordinateBasis 3) 4 +
      (-6 : K) * F (coordinateBasis 0) 7 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

private theorem defect_321 (F : (Fin 8 → K) → (Fin 8 → K)) :
    basisDefect F 5 0 1 =
      (-2 : K) * F (coordinateBasis 0) 4 +
      (-2 : K) * F (coordinateBasis 1) 5 := by
  dsimp [basisDefect, weightedInner, coordinateBasis, fieldMul]
  ring

variable [CharZero K]

private theorem recovery_0_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 0 =
      (-1/8 : K) * basisDefect F 0 1 1 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_65]
  ring

private theorem recovery_0_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 0 =
      (1/2 : K) * basisDefect F 0 0 1 +
      (1/8 : K) * basisDefect F 1 1 1 := by
  rw [defect_1, defect_73]
  ring

private theorem recovery_0_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 0 =
      (1/2 : K) * basisDefect F 0 0 2 +
      (1/12 : K) * basisDefect F 2 2 2 := by
  rw [defect_2, defect_146]
  ring

private theorem recovery_0_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 0 =
      (1 : K) * basisDefect F 0 0 3 +
      (1/2 : K) * basisDefect F 0 1 2 +
      (-1/2 : K) * basisDefect F 1 0 2 +
      (-1/2 : K) * basisDefect F 2 0 1 := by
  rw [defect_3, defect_10, defect_66, defect_129]
  ring

private theorem recovery_0_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 0 =
      (1 : K) * basisDefect F 0 0 4 +
      (1/4 : K) * basisDefect F 0 1 5 +
      (-1/4 : K) * basisDefect F 1 0 5 +
      (1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_4, defect_13, defect_69, defect_321]
  ring

private theorem recovery_0_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 0 =
      (1 : K) * basisDefect F 0 0 5 +
      (1/2 : K) * basisDefect F 0 1 4 +
      (-1/2 : K) * basisDefect F 1 0 4 +
      (1/2 : K) * basisDefect F 4 0 1 := by
  rw [defect_5, defect_12, defect_68, defect_257]
  ring

private theorem recovery_0_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 0 =
      (1 : K) * basisDefect F 0 0 6 +
      (1/2 : K) * basisDefect F 0 2 4 +
      (-1/2 : K) * basisDefect F 2 0 4 +
      (1/2 : K) * basisDefect F 4 0 2 := by
  rw [defect_6, defect_20, defect_132, defect_258]
  ring

private theorem recovery_0_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 0 =
      (1 : K) * basisDefect F 0 0 7 +
      (1/2 : K) * basisDefect F 0 2 5 +
      (1/2 : K) * basisDefect F 0 3 4 +
      (-1/2 : K) * basisDefect F 1 2 4 +
      (-1/2 : K) * basisDefect F 2 0 5 +
      (1/2 : K) * basisDefect F 4 0 3 := by
  rw [defect_7, defect_21, defect_28, defect_84, defect_133, defect_259]
  ring

private theorem recovery_1_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 1 =
      (1/4 : K) * basisDefect F 0 0 1 +
      (-1/16 : K) * basisDefect F 1 1 1 := by
  rw [defect_1, defect_73]
  ring

private theorem recovery_1_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 1 =
      (1/8 : K) * basisDefect F 0 1 1 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_65]
  ring

private theorem recovery_1_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 1 =
      (1/4 : K) * basisDefect F 0 1 2 +
      (1/4 : K) * basisDefect F 1 0 2 +
      (-1/4 : K) * basisDefect F 2 0 1 := by
  rw [defect_10, defect_66, defect_129]
  ring

private theorem recovery_1_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 1 =
      (-1/2 : K) * basisDefect F 0 0 2 +
      (1/2 : K) * basisDefect F 1 0 3 +
      (1/12 : K) * basisDefect F 2 2 2 := by
  rw [defect_2, defect_67, defect_146]
  ring

private theorem recovery_1_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 1 =
      (1/4 : K) * basisDefect F 0 1 4 +
      (1/4 : K) * basisDefect F 1 0 4 +
      (1/4 : K) * basisDefect F 4 0 1 := by
  rw [defect_12, defect_68, defect_257]
  ring

private theorem recovery_1_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 1 =
      (1/4 : K) * basisDefect F 0 1 5 +
      (1/4 : K) * basisDefect F 1 0 5 +
      (1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_13, defect_69, defect_321]
  ring

private theorem recovery_1_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 1 =
      (1/4 : K) * basisDefect F 0 2 5 +
      (1/4 : K) * basisDefect F 0 3 4 +
      (1/2 : K) * basisDefect F 1 0 6 +
      (-1/4 : K) * basisDefect F 1 2 4 +
      (-1/4 : K) * basisDefect F 2 0 5 +
      (1/4 : K) * basisDefect F 4 0 3 := by
  rw [defect_21, defect_28, defect_70, defect_84, defect_133, defect_259]
  ring

private theorem recovery_1_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 1 =
      (1/2 : K) * basisDefect F 0 2 4 +
      (1/2 : K) * basisDefect F 1 0 7 +
      (-1/2 : K) * basisDefect F 2 0 4 +
      (1/2 : K) * basisDefect F 4 0 2 := by
  rw [defect_20, defect_71, defect_132, defect_258]
  ring

private theorem recovery_2_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 2 =
      (1/6 : K) * basisDefect F 0 0 2 +
      (-1/36 : K) * basisDefect F 2 2 2 := by
  rw [defect_2, defect_146]
  ring

private theorem recovery_2_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 2 =
      (1/6 : K) * basisDefect F 0 1 2 +
      (-1/6 : K) * basisDefect F 1 0 2 +
      (1/6 : K) * basisDefect F 2 0 1 := by
  rw [defect_10, defect_66, defect_129]
  ring

private theorem recovery_2_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 2 =
      (-1/8 : K) * basisDefect F 0 1 1 +
      (1/6 : K) * basisDefect F 0 2 2 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_18, defect_65]
  ring

private theorem recovery_2_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 2 =
      (-1/2 : K) * basisDefect F 0 0 1 +
      (1/3 : K) * basisDefect F 0 2 3 +
      (1/8 : K) * basisDefect F 1 1 1 +
      (-1/6 : K) * basisDefect F 1 2 2 := by
  rw [defect_1, defect_19, defect_73, defect_82]
  ring

private theorem recovery_2_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 2 =
      (1/6 : K) * basisDefect F 0 2 4 +
      (1/6 : K) * basisDefect F 2 0 4 +
      (1/6 : K) * basisDefect F 4 0 2 := by
  rw [defect_20, defect_132, defect_258]
  ring

private theorem recovery_2_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 2 =
      (1/6 : K) * basisDefect F 0 2 5 +
      (1/6 : K) * basisDefect F 0 3 4 +
      (-1/6 : K) * basisDefect F 1 2 4 +
      (1/6 : K) * basisDefect F 2 0 5 +
      (1/6 : K) * basisDefect F 4 0 3 := by
  rw [defect_21, defect_28, defect_84, defect_133, defect_259]
  ring

private theorem recovery_2_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 2 =
      (1/4 : K) * basisDefect F 0 1 5 +
      (-1/4 : K) * basisDefect F 1 0 5 +
      (1/3 : K) * basisDefect F 2 0 6 +
      (1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_13, defect_69, defect_134, defect_321]
  ring

private theorem recovery_2_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 2 =
      (1/2 : K) * basisDefect F 0 1 4 +
      (-1/2 : K) * basisDefect F 1 0 4 +
      (1/3 : K) * basisDefect F 2 0 7 +
      (1/2 : K) * basisDefect F 4 0 1 := by
  rw [defect_12, defect_68, defect_135, defect_257]
  ring

private theorem recovery_3_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 3 =
      (-1/12 : K) * basisDefect F 0 1 2 +
      (1/12 : K) * basisDefect F 1 0 2 +
      (1/12 : K) * basisDefect F 2 0 1 := by
  rw [defect_10, defect_66, defect_129]
  ring

private theorem recovery_3_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 3 =
      (1/6 : K) * basisDefect F 0 0 2 +
      (1/6 : K) * basisDefect F 0 1 3 +
      (-1/6 : K) * basisDefect F 1 0 3 +
      (-1/36 : K) * basisDefect F 2 2 2 := by
  rw [defect_2, defect_11, defect_67, defect_146]
  ring

private theorem recovery_3_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 3 =
      (1/4 : K) * basisDefect F 0 0 1 +
      (-1/16 : K) * basisDefect F 1 1 1 +
      (1/12 : K) * basisDefect F 1 2 2 := by
  rw [defect_1, defect_73, defect_82]
  ring

private theorem recovery_3_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 3 =
      (-1/8 : K) * basisDefect F 0 1 1 +
      (1/12 : K) * basisDefect F 0 3 3 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_27, defect_65]
  ring

private theorem recovery_3_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 3 =
      (-1/12 : K) * basisDefect F 0 2 5 +
      (1/12 : K) * basisDefect F 0 3 4 +
      (1/12 : K) * basisDefect F 1 2 4 +
      (1/12 : K) * basisDefect F 2 0 5 +
      (1/12 : K) * basisDefect F 4 0 3 := by
  rw [defect_21, defect_28, defect_84, defect_133, defect_259]
  ring

private theorem recovery_3_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 3 =
      (-1/6 : K) * basisDefect F 0 2 4 +
      (1/6 : K) * basisDefect F 1 2 5 +
      (1/6 : K) * basisDefect F 2 0 4 +
      (1/6 : K) * basisDefect F 4 0 2 := by
  rw [defect_20, defect_85, defect_132, defect_258]
  ring

private theorem recovery_3_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 3 =
      (1/4 : K) * basisDefect F 0 1 4 +
      (-1/6 : K) * basisDefect F 0 2 7 +
      (-1/4 : K) * basisDefect F 1 0 4 +
      (1/6 : K) * basisDefect F 1 2 6 +
      (1/6 : K) * basisDefect F 2 0 7 +
      (1/4 : K) * basisDefect F 4 0 1 := by
  rw [defect_12, defect_23, defect_68, defect_86, defect_135, defect_257]
  ring

private theorem recovery_3_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 3 =
      (1/4 : K) * basisDefect F 0 1 5 +
      (-1/3 : K) * basisDefect F 0 2 6 +
      (-1/4 : K) * basisDefect F 1 0 5 +
      (1/6 : K) * basisDefect F 1 2 7 +
      (1/3 : K) * basisDefect F 2 0 6 +
      (1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_13, defect_22, defect_69, defect_87, defect_134, defect_321]
  ring

private theorem recovery_4_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 4 =
      (-1/4 : K) * basisDefect F 0 1 5 +
      (1/4 : K) * basisDefect F 1 0 5 +
      (-1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_13, defect_69, defect_321]
  ring

private theorem recovery_4_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 4 =
      (1/2 : K) * basisDefect F 0 1 4 +
      (-1/2 : K) * basisDefect F 1 0 4 +
      (-1/2 : K) * basisDefect F 4 0 1 := by
  rw [defect_12, defect_68, defect_257]
  ring

private theorem recovery_4_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 4 =
      (1/2 : K) * basisDefect F 0 2 4 +
      (-1/2 : K) * basisDefect F 2 0 4 +
      (-1/2 : K) * basisDefect F 4 0 2 := by
  rw [defect_20, defect_132, defect_258]
  ring

private theorem recovery_4_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 4 =
      (1/2 : K) * basisDefect F 0 2 5 +
      (1/2 : K) * basisDefect F 0 3 4 +
      (-1/2 : K) * basisDefect F 1 2 4 +
      (-1/2 : K) * basisDefect F 2 0 5 +
      (-1/2 : K) * basisDefect F 4 0 3 := by
  rw [defect_21, defect_28, defect_84, defect_133, defect_259]
  ring

private theorem recovery_4_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 4 =
      (-1/8 : K) * basisDefect F 0 1 1 +
      (1/2 : K) * basisDefect F 0 4 4 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_36, defect_65]
  ring

private theorem recovery_4_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 4 =
      (-1/2 : K) * basisDefect F 0 0 1 +
      (1 : K) * basisDefect F 0 4 5 +
      (1/8 : K) * basisDefect F 1 1 1 +
      (-1/2 : K) * basisDefect F 1 4 4 := by
  rw [defect_1, defect_37, defect_73, defect_100]
  ring

private theorem recovery_4_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 4 =
      (-1/2 : K) * basisDefect F 0 0 2 +
      (1 : K) * basisDefect F 0 4 6 +
      (1/12 : K) * basisDefect F 2 2 2 +
      (-1/2 : K) * basisDefect F 2 4 4 := by
  rw [defect_2, defect_38, defect_146, defect_164]
  ring

private theorem recovery_4_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 4 =
      (1 : K) * basisDefect F 0 4 7 +
      (1/2 : K) * basisDefect F 0 5 6 +
      (-1/2 : K) * basisDefect F 1 4 6 +
      (-1/2 : K) * basisDefect F 2 4 5 := by
  rw [defect_39, defect_46, defect_102, defect_165]
  ring

private theorem recovery_5_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 5 =
      (-1/4 : K) * basisDefect F 0 1 4 +
      (1/4 : K) * basisDefect F 1 0 4 +
      (-1/4 : K) * basisDefect F 4 0 1 := by
  rw [defect_12, defect_68, defect_257]
  ring

private theorem recovery_5_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 5 =
      (1/4 : K) * basisDefect F 0 1 5 +
      (-1/4 : K) * basisDefect F 1 0 5 +
      (-1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_13, defect_69, defect_321]
  ring

private theorem recovery_5_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 5 =
      (1/4 : K) * basisDefect F 0 2 5 +
      (-1/4 : K) * basisDefect F 0 3 4 +
      (1/4 : K) * basisDefect F 1 2 4 +
      (-1/4 : K) * basisDefect F 2 0 5 +
      (-1/4 : K) * basisDefect F 4 0 3 := by
  rw [defect_21, defect_28, defect_84, defect_133, defect_259]
  ring

private theorem recovery_5_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 5 =
      (1/2 : K) * basisDefect F 0 2 4 +
      (1/2 : K) * basisDefect F 0 3 5 +
      (-1/2 : K) * basisDefect F 1 2 5 +
      (-1/2 : K) * basisDefect F 2 0 4 +
      (-1/2 : K) * basisDefect F 4 0 2 := by
  rw [defect_20, defect_29, defect_85, defect_132, defect_258]
  ring

private theorem recovery_5_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 5 =
      (1/4 : K) * basisDefect F 0 0 1 +
      (-1/16 : K) * basisDefect F 1 1 1 +
      (1/4 : K) * basisDefect F 1 4 4 := by
  rw [defect_1, defect_73, defect_100]
  ring

private theorem recovery_5_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 5 =
      (-1/8 : K) * basisDefect F 0 1 1 +
      (1/4 : K) * basisDefect F 0 5 5 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_45, defect_65]
  ring

private theorem recovery_5_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 5 =
      (1/4 : K) * basisDefect F 0 5 6 +
      (1/4 : K) * basisDefect F 1 4 6 +
      (-1/4 : K) * basisDefect F 2 4 5 := by
  rw [defect_46, defect_102, defect_165]
  ring

private theorem recovery_5_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 5 =
      (-1/2 : K) * basisDefect F 0 0 2 +
      (1/2 : K) * basisDefect F 1 4 7 +
      (1/12 : K) * basisDefect F 2 2 2 +
      (-1/2 : K) * basisDefect F 2 4 4 := by
  rw [defect_2, defect_103, defect_146, defect_164]
  ring

private theorem recovery_6_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 6 =
      (-1/6 : K) * basisDefect F 0 2 4 +
      (1/6 : K) * basisDefect F 2 0 4 +
      (-1/6 : K) * basisDefect F 4 0 2 := by
  rw [defect_20, defect_132, defect_258]
  ring

private theorem recovery_6_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 6 =
      (1/3 : K) * basisDefect F 0 1 6 +
      (-1/6 : K) * basisDefect F 0 2 5 +
      (-1/6 : K) * basisDefect F 0 3 4 +
      (-1/3 : K) * basisDefect F 1 0 6 +
      (1/6 : K) * basisDefect F 1 2 4 +
      (1/6 : K) * basisDefect F 2 0 5 +
      (-1/6 : K) * basisDefect F 4 0 3 := by
  rw [defect_14, defect_21, defect_28, defect_70, defect_84, defect_133, defect_259]
  ring

private theorem recovery_6_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 6 =
      (-1/4 : K) * basisDefect F 0 1 5 +
      (1/3 : K) * basisDefect F 0 2 6 +
      (1/4 : K) * basisDefect F 1 0 5 +
      (-1/3 : K) * basisDefect F 2 0 6 +
      (-1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_13, defect_22, defect_69, defect_134, defect_321]
  ring

private theorem recovery_6_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 6 =
      (-1/2 : K) * basisDefect F 0 1 4 +
      (1/3 : K) * basisDefect F 0 2 7 +
      (1/3 : K) * basisDefect F 0 3 6 +
      (1/2 : K) * basisDefect F 1 0 4 +
      (-1/3 : K) * basisDefect F 1 2 6 +
      (-1/3 : K) * basisDefect F 2 0 7 +
      (-1/2 : K) * basisDefect F 4 0 1 := by
  rw [defect_12, defect_23, defect_30, defect_68, defect_86, defect_135, defect_257]
  ring

private theorem recovery_6_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 6 =
      (1/6 : K) * basisDefect F 0 0 2 +
      (-1/36 : K) * basisDefect F 2 2 2 +
      (1/6 : K) * basisDefect F 2 4 4 := by
  rw [defect_2, defect_146, defect_164]
  ring

private theorem recovery_6_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 6 =
      (1/6 : K) * basisDefect F 0 5 6 +
      (-1/6 : K) * basisDefect F 1 4 6 +
      (1/6 : K) * basisDefect F 2 4 5 := by
  rw [defect_46, defect_102, defect_165]
  ring

private theorem recovery_6_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 6 =
      (-1/8 : K) * basisDefect F 0 1 1 +
      (1/6 : K) * basisDefect F 0 6 6 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_54, defect_65]
  ring

private theorem recovery_6_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 6 =
      (-1/2 : K) * basisDefect F 0 0 1 +
      (1/3 : K) * basisDefect F 0 6 7 +
      (1/8 : K) * basisDefect F 1 1 1 +
      (-1/6 : K) * basisDefect F 1 6 6 := by
  rw [defect_1, defect_55, defect_73, defect_118]
  ring

private theorem recovery_7_0 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 0) 7 =
      (-1/12 : K) * basisDefect F 0 2 5 +
      (-1/12 : K) * basisDefect F 0 3 4 +
      (1/12 : K) * basisDefect F 1 2 4 +
      (1/12 : K) * basisDefect F 2 0 5 +
      (-1/12 : K) * basisDefect F 4 0 3 := by
  rw [defect_21, defect_28, defect_84, defect_133, defect_259]
  ring

private theorem recovery_7_1 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 1) 7 =
      (1/6 : K) * basisDefect F 0 1 7 +
      (-1/6 : K) * basisDefect F 0 2 4 +
      (-1/6 : K) * basisDefect F 1 0 7 +
      (1/6 : K) * basisDefect F 2 0 4 +
      (-1/6 : K) * basisDefect F 4 0 2 := by
  rw [defect_15, defect_20, defect_71, defect_132, defect_258]
  ring

private theorem recovery_7_2 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 2) 7 =
      (-1/4 : K) * basisDefect F 0 1 4 +
      (1/6 : K) * basisDefect F 0 2 7 +
      (1/4 : K) * basisDefect F 1 0 4 +
      (-1/6 : K) * basisDefect F 2 0 7 +
      (-1/4 : K) * basisDefect F 4 0 1 := by
  rw [defect_12, defect_23, defect_68, defect_135, defect_257]
  ring

private theorem recovery_7_3 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 3) 7 =
      (-1/4 : K) * basisDefect F 0 1 5 +
      (1/3 : K) * basisDefect F 0 2 6 +
      (1/6 : K) * basisDefect F 0 3 7 +
      (1/4 : K) * basisDefect F 1 0 5 +
      (-1/6 : K) * basisDefect F 1 2 7 +
      (-1/3 : K) * basisDefect F 2 0 6 +
      (-1/4 : K) * basisDefect F 5 0 1 := by
  rw [defect_13, defect_22, defect_31, defect_69, defect_87, defect_134, defect_321]
  ring

private theorem recovery_7_4 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 4) 7 =
      (-1/12 : K) * basisDefect F 0 5 6 +
      (1/12 : K) * basisDefect F 1 4 6 +
      (1/12 : K) * basisDefect F 2 4 5 := by
  rw [defect_46, defect_102, defect_165]
  ring

private theorem recovery_7_5 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 5) 7 =
      (1/6 : K) * basisDefect F 0 0 2 +
      (1/6 : K) * basisDefect F 0 5 7 +
      (-1/6 : K) * basisDefect F 1 4 7 +
      (-1/36 : K) * basisDefect F 2 2 2 +
      (1/6 : K) * basisDefect F 2 4 4 := by
  rw [defect_2, defect_47, defect_103, defect_146, defect_164]
  ring

private theorem recovery_7_6 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 6) 7 =
      (1/4 : K) * basisDefect F 0 0 1 +
      (-1/16 : K) * basisDefect F 1 1 1 +
      (1/12 : K) * basisDefect F 1 6 6 := by
  rw [defect_1, defect_73, defect_118]
  ring

private theorem recovery_7_7 (F : (Fin 8 → K) → (Fin 8 → K)) :
    F (coordinateBasis 7) 7 =
      (-1/8 : K) * basisDefect F 0 1 1 +
      (1/12 : K) * basisDefect F 0 7 7 +
      (1/4 : K) * basisDefect F 1 0 1 := by
  rw [defect_9, defect_63, defect_65]
  ring

/-- The actual eight basis multipliers detect every nonzero linear operator. -/
theorem eq_zero_of_basis_scalarSymmetric (F : (Fin 8 → K) →ₗ[K] (Fin 8 → K))
    (hs : ∀ r : Fin 8, ScalarSymmetric (fun v => fieldMul (coordinateBasis r) (F v))) :
    F = 0 := by
  have hd : ∀ r i j, basisDefect F r i j = 0 := fun r => basisDefect_eq_zero F r (hs r)
  have hz (j i : Fin 8) : F (coordinateBasis j) i = 0 := by
    fin_cases i <;> fin_cases j
    · simpa only [hd, mul_zero, add_zero] using recovery_0_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_0_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_0_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_0_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_0_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_0_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_0_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_0_7 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_1_7 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_2_7 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_3_7 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_4_7 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_5_7 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_6_7 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_0 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_1 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_2 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_3 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_4 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_5 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_6 (F : (Fin 8 → K) → (Fin 8 → K))
    · simpa only [hd, mul_zero, add_zero] using recovery_7_7 (F : (Fin 8 → K) → (Fin 8 → K))
  apply LinearMap.ext
  intro v
  have hv : v = ∑ j : Fin 8, v j • coordinateBasis j := by
    ext i
    simp [coordinateBasis]
  rw [hv, map_sum]
  simp only [map_smul]
  have hz' (j : Fin 8) : F (coordinateBasis j) = 0 := by
    funext i
    exact hz j i
  simp [hz']

/-- A nonzero linear map has a nonadmitted actual coordinate-basis multiplier. -/
theorem exists_basis_not_scalarSymmetric (F : (Fin 8 → K) →ₗ[K] (Fin 8 → K))
    (hF : F ≠ 0) :
    ∃ r : Fin 8, ¬ ScalarSymmetric (fun v => fieldMul (coordinateBasis r) (F v)) := by
  by_contra h
  push_neg at h
  exact hF (eq_zero_of_basis_scalarSymmetric F h)

end Field

section Ring
variable {R : Type*} [CommRing R]

private theorem fieldMul_smul_left (r : R) (a v : Fin 8 → R) :
    fieldMul (r • a) v = r • fieldMul a v := by
  funext i
  fin_cases i <;>
    simp only [fieldMul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private theorem fieldMul_smul_right (r : R) (a v : Fin 8 → R) :
    fieldMul a (r • v) = r • fieldMul a v := by
  funext i
  fin_cases i <;>
    simp only [fieldMul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

/-- The actual Galois map, packaged as a linear map without a label restriction. -/
def galoisLinear (e d k : Bool) : (Fin 8 → R) →ₗ[R] (Fin 8 → R) where
  toFun := V146.galoisMap e d k
  map_add' := by
    intro u v
    ext i
    fin_cases i <;> simp [V146.galoisMap] <;> ring
  map_smul' := by
    intro a v
    ext i
    fin_cases i <;> simp [V146.galoisMap] <;> ring

theorem galoisLinear_involutive (e d k : Bool) (v : Fin 8 → R) :
    galoisLinear e d k (galoisLinear e d k v) = v := by
  cases e <;> cases d <;> cases k <;>
    ext i <;> fin_cases i <;> simp [galoisLinear, V146.galoisMap, V146.galoisSign]

end Ring

section Field
variable {K : Type*} [Field K]

/-- Scalar symmetry is invariant under multiplication by a nonzero scalar. -/
theorem scalarSymmetric_smul_iff (r : K) (hr : r ≠ 0)
    (T : (Fin 8 → K) → (Fin 8 → K)) :
    ScalarSymmetric (fun v => r • T v) ↔ ScalarSymmetric T := by
  constructor
  · rintro ⟨c,hc⟩
    refine ⟨c/r,?_⟩
    intro v z
    have hh := hc v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add] at hh
    apply mul_left_cancel₀ hr
    rw [hh]
    field_simp
  · rintro ⟨c,hc⟩
    refine ⟨r*c,?_⟩
    intro v z
    rw [weightedInner_smul_left, weightedInner_smul_right, ← mul_add, hc]
    ring

/-- The actual Galois map after the inverse normalized outer. -/
def inverseOuterGalois (b : Fin 8 → K) (e d k : Bool) :
    (Fin 8 → K) →ₗ[K] (Fin 8 → K) :=
  (galoisLinear e d k).comp (-V151.normalizedOuterLinear b)

/-- Literal agreement with the V151 inverse-outer admission operator. -/
theorem admissionOperator_eq_fieldMul (b a v : Fin 8 → K) (e d k : Bool) :
    V151.admissionOperator b a e d k v = fieldMul a (inverseOuterGalois b e d k v) := by
  simp only [inverseOuterGalois, LinearMap.comp_apply, LinearMap.neg_apply,
    V151.normalizedOuterLinear_apply, ← neg_smul, map_smul, fieldMul_smul_right]
  rfl

/-- The existing normalized-outer inverse and the actual Galois involution
supply a left inverse; no outer-coordinate genericity is required. -/
theorem inverseOuterGalois_left_inverse (b : Fin 8 → K) (e d k : Bool)
    (hb : normSq b ≠ 0) (v : Fin 8 → K) :
    V151.normalizedOuterLinear b (galoisLinear e d k (inverseOuterGalois b e d k v)) = v := by
  change V151.normalizedOuterLinear b
    (galoisLinear e d k (galoisLinear e d k (-V151.normalizedOuterLinear b v))) = v
  rw [galoisLinear_involutive]
  exact LinearMap.congr_fun (V151.normalizedOuterLinear_inverse_right b hb) v

theorem inverseOuterGalois_ne_zero (b : Fin 8 → K) (e d k : Bool)
    (hb : normSq b ≠ 0) : inverseOuterGalois b e d k ≠ 0 := by
  intro hz
  have hi := inverseOuterGalois_left_inverse b e d k hb (coordinateBasis 0)
  rw [hz] at hi
  simp only [LinearMap.zero_apply, map_zero] at hi
  have h0 := congrFun hi 0
  simp [coordinateBasis] at h0

variable [CharZero K]

/-- For every nonisotropic outer and every one of the eight labels, an actual
basis multiplier fails the literal V151 admission predicate. -/
theorem exists_basis_not_admitted (b : Fin 8 → K) (e d k : Bool)
    (hb : normSq b ≠ 0) :
    ∃ r : Fin 8, ¬ ScalarSymmetric (V151.admissionOperator b (coordinateBasis r) e d k) := by
  obtain ⟨r,hr⟩ := exists_basis_not_scalarSymmetric (inverseOuterGalois b e d k)
    (inverseOuterGalois_ne_zero b e d k hb)
  refine ⟨r,?_⟩
  intro hs
  apply hr
  have he : V151.admissionOperator b (coordinateBasis r) e d k =
      fun v => fieldMul (coordinateBasis r) (inverseOuterGalois b e d k v) := by
    funext v
    exact admissionOperator_eq_fieldMul b (coordinateBasis r) v e d k
  rwa [he] at hs

end Field

/-- Every nonzero real outer is covered, with all eight Galois labels. -/
theorem real_exists_basis_not_admitted (b : VecR) (hb : b ≠ 0) (e d k : Bool) :
    ∃ r : Fin 8, ¬ ScalarSymmetric (V151.admissionOperator b (coordinateBasis r) e d k) :=
  exists_basis_not_admitted b e d k (ne_of_gt (normSq_pos b hb))

/-- The actual positive physical coordinate weights. -/
def basisWeight (r : Fin 8) : ℝ := ![1,2,3,6,1,2,3,6] r

theorem basisWeight_pos (r : Fin 8) : 0 < basisWeight r := by
  fin_cases r <;> norm_num [basisWeight]

/-- Each actual basis direction has a real full-field-unit normalization. -/
noncomputable def normalizedBasisUnit (r : Fin 8) : VecR :=
  (Real.sqrt (basisWeight r))⁻¹ • coordinateBasis r

private theorem fieldMul_scaled_basis_conj (s : ℝ) (r : Fin 8) :
    fieldMul (s • (coordinateBasis r : VecR)) (fieldConj (s • (coordinateBasis r : VecR))) =
      (s^2 * basisWeight r) • coordinateBasis 0 := by
  fin_cases r <;> ext i <;> fin_cases i <;>
    simp [fieldMul, fieldConj, coordinateBasis, basisWeight, Fin.ext_iff, Matrix.cons_val, Fin.reduceFinMk] <;> ring

theorem normalizedBasisUnit_fieldUnit (r : Fin 8) : FieldUnit (normalizedBasisUnit r) := by
  have hs : Real.sqrt (basisWeight r) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (basisWeight_pos r))
  have hsq := Real.sq_sqrt (le_of_lt (basisWeight_pos r))
  have hn : (Real.sqrt (basisWeight r))⁻¹ ^ 2 * basisWeight r = 1 := by
    calc
      _ = (Real.sqrt (basisWeight r))⁻¹ ^ 2 * (Real.sqrt (basisWeight r))^2 := by rw [hsq]
      _ = 1 := by field_simp
  unfold FieldUnit normalizedBasisUnit
  rw [fieldMul_scaled_basis_conj, hn, one_smul]
  ext i
  fin_cases i <;> simp [coordinateBasis]

/-- Nontriviality holds even on the actual real full-FieldUnit locus. -/
theorem exists_fieldUnit_not_scalarSymmetric (F : VecR →ₗ[ℝ] VecR) (hF : F ≠ 0) :
    ∃ a : VecR, FieldUnit a ∧ ¬ ScalarSymmetric (fun v => fieldMul a (F v)) := by
  obtain ⟨r,hr⟩ := exists_basis_not_scalarSymmetric F hF
  refine ⟨normalizedBasisUnit r, normalizedBasisUnit_fieldUnit r, ?_⟩
  intro hs
  apply hr
  have hn : (Real.sqrt (basisWeight r))⁻¹ ≠ 0 :=
    inv_ne_zero (ne_of_gt (Real.sqrt_pos.2 (basisWeight_pos r)))
  apply (scalarSymmetric_smul_iff _ hn _).mp
  simpa only [normalizedBasisUnit, fieldMul_smul_left] using hs

/-- Global actual admission is a proper restriction of the real full-FieldUnit
locus for every nonzero outer and every Galois label. -/
theorem real_exists_fieldUnit_not_admitted (b : VecR) (hb : b ≠ 0) (e d k : Bool) :
    ∃ a : VecR, FieldUnit a ∧ ¬ ScalarSymmetric (V151.admissionOperator b a e d k) := by
  obtain ⟨a,ha,hn⟩ := exists_fieldUnit_not_scalarSymmetric (inverseOuterGalois b e d k)
    (inverseOuterGalois_ne_zero b e d k (ne_of_gt (normSq_pos b hb)))
  refine ⟨a,ha,?_⟩
  intro hs
  apply hn
  have he : V151.admissionOperator b a e d k =
      fun v => fieldMul a (inverseOuterGalois b e d k v) := by
    funext v
    exact admissionOperator_eq_fieldMul b a v e d k
  rwa [he] at hs


section AdmissionSubmodule
variable {R : Type*} [CommRing R]

private theorem fieldMul_add_left (a b v : Fin 8 → R) :
    fieldMul (a+b) v = fieldMul a v+fieldMul b v := by
  funext i
  fin_cases i <;>
    simp only [fieldMul, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

private theorem weightedInner_add_left (x y z : Fin 8 → R) :
    weightedInner (x+y) z = weightedInner x z+weightedInner y z := by
  rw [weightedInner_comm, weightedInner_add_right,
    weightedInner_comm z x, weightedInner_comm z y]

/-- The actual scalar-symmetric field-multiplier admission submodule. -/
def admissionSubmodule (F : (Fin 8 → R) → (Fin 8 → R)) : Submodule R (Fin 8 → R) where
  carrier := {a | ScalarSymmetric (fun v => fieldMul a (F v))}
  zero_mem' := by
    refine ⟨0,?_⟩
    intro v z
    simp [fieldMul, weightedInner]
  add_mem' := by
    rintro a b ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c+d,?_⟩
    intro v z
    simp only [fieldMul_add_left, weightedInner_add_left, weightedInner_add_right]
    calc
      _ = (weightedInner (fieldMul a (F v)) z + weightedInner v (fieldMul a (F z))) +
          (weightedInner (fieldMul b (F v)) z + weightedInner v (fieldMul b (F z))) := by ring
      _ = (c+d) * weightedInner v z := by rw [hc,hd]; ring
  smul_mem' := by
    rintro r a ⟨c,hc⟩
    refine ⟨r*c,?_⟩
    intro v z
    simp only [fieldMul_smul_left, weightedInner_smul_left, weightedInner_smul_right]
    rw [← mul_add, hc]
    ring

theorem mem_admissionSubmodule_iff (F : (Fin 8 → R) → (Fin 8 → R)) (a : Fin 8 → R) :
    a ∈ admissionSubmodule F ↔ ScalarSymmetric (fun v => fieldMul a (F v)) := Iff.rfl

end AdmissionSubmodule

/-- Nonzero linear input gives a proper ambient admission submodule. -/
theorem admissionSubmodule_ne_top {K : Type*} [Field K] [CharZero K]
    (F : (Fin 8 → K) →ₗ[K] (Fin 8 → K)) (hF : F ≠ 0) :
    admissionSubmodule F ≠ ⊤ := by
  obtain ⟨r,hr⟩ := exists_basis_not_scalarSymmetric F hF
  intro ht
  apply hr
  change coordinateBasis r ∈ admissionSubmodule F
  rw [ht]
  trivial

/-- The proper submodule has exactly the literal actual admission predicate. -/
theorem mem_actual_admissionSubmodule_iff {K : Type*} [Field K]
    (b a : Fin 8 → K) (e d k : Bool) :
    a ∈ admissionSubmodule (inverseOuterGalois b e d k) ↔
      ScalarSymmetric (V151.admissionOperator b a e d k) := by
  rw [mem_admissionSubmodule_iff]
  have he : V151.admissionOperator b a e d k =
      fun v => fieldMul a (inverseOuterGalois b e d k v) := by
    funext v
    exact admissionOperator_eq_fieldMul b a v e d k
  rw [he]

/-- Properness holds globally for nonzero real outers, including every zero-coordinate stratum. -/
theorem real_admissionSubmodule_ne_top (b : VecR) (hb : b ≠ 0) (e d k : Bool) :
    admissionSubmodule (inverseOuterGalois b e d k) ≠ ⊤ :=
  admissionSubmodule_ne_top _
    (inverseOuterGalois_ne_zero b e d k (ne_of_gt (normSq_pos b hb)))

end DesertOctavian.V160
