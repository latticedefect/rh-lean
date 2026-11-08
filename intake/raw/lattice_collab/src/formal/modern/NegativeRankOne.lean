import NegativeAdmission
import BoundaryRankOne

namespace DesertOctavian.V148
open V133 V134 V138 V139 V146

variable {R : Type*} [CommRing R]

/-- The common admitted W/B4 outer boundary, retaining the delta sign. -/
def rankOuter (d : Bool) (c u w : R) : Fin 8 → R :=
  quaternion (if d then 0 else c) u (if d then c else 0) w

/-- First rank-one column; true selects W and false selects B4. -/
def rankP (k : Bool) (A B : R) : Fin 8 → R :=
  if k then ![0,A,0,0,0,B,0,0] else ![A,0,0,0,0,0,0,B]

/-- Second rank-one column in the original physical coordinates. -/
def rankR (k : Bool) (C F : R) : Fin 8 → R :=
  if k then ![0,0,0,C,0,0,F,0] else ![0,0,C,0,F,0,0,0]

/-- All signed rank-one labels, with no coordinate required to be nonzero. -/
def rankAlpha (d k : Bool) (A B C F : R) : Fin 8 → R :=
  if k then
    if d then negativeW (2*A*C) (-B*F) (2*B*C) (A*F)
    else negativeW (-2*B*C) (-A*F) (2*A*C) (-B*F)
  else
    if d then negativeB4 d (A*C) (-B*F) (A*F) (3*B*C)
    else negativeB4 d (-A*C) (B*F) (A*F) (3*B*C)

private theorem rankAlpha_operator_false_false_0 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 0 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 0 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_false_1 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 1 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 1 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_false_2 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 2 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 2 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_false_3 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 3 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 3 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_false_4 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 4 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 4 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_false_5 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 5 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 5 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_false_6 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 6 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 6 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_false_7 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false false (if false then 0 else c) (if false then c else 0)
      (rankAlpha false false A B C F) v 7 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 7 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_0 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 0 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 0 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_1 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 1 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 1 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_2 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 2 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 2 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_3 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 3 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 3 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_4 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 4 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 4 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_5 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 5 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 5 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_6 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 6 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 6 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_false_true_7 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator false true (if false then 0 else c) (if false then c else 0)
      (rankAlpha false true A B C F) v 7 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 7 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_0 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 0 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 0 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_1 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 1 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 1 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_2 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 2 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 2 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_3 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 3 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 3 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_4 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 4 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 4 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_5 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 5 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 5 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_6 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 6 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 6 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_false_7 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true false (if true then 0 else c) (if true then c else 0)
      (rankAlpha true false A B C F) v 7 =
      ((2*c) • star (rankP false A B) (star (octConj (rankR false C F)) v)) 7 := by
  simp [alphaOperator,rankAlpha,negativeB4,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_0 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 0 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 0 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_1 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 1 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 1 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_2 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 2 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 2 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_3 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 3 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 3 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_4 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 4 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 4 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_5 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 5 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 5 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_6 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 6 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 6 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

private theorem rankAlpha_operator_true_true_7 (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator true true (if true then 0 else c) (if true then c else 0)
      (rankAlpha true true A B C F) v 7 =
      ((2*c) • star (rankP true A B) (star (octConj (rankR true C F)) v)) 7 := by
  simp [alphaOperator,rankAlpha,negativeW,rankP,rankR,
    fieldMul,galoisMap,galoisSign,h,star,octConj]
  ring

/-- Literal polynomial product law, before balance, units, or positivity. -/
theorem rankAlpha_operator (d k : Bool) (c A B C F : R) (v : Fin 8 → R) :
    alphaOperator d k (if d then 0 else c) (if d then c else 0)
      (rankAlpha d k A B C F) v =
      (2*c) • star (rankP k A B) (star (octConj (rankR k C F)) v) := by
  funext n
  cases d <;> cases k <;> fin_cases n
  · exact rankAlpha_operator_false_false_0 c A B C F v
  · exact rankAlpha_operator_false_false_1 c A B C F v
  · exact rankAlpha_operator_false_false_2 c A B C F v
  · exact rankAlpha_operator_false_false_3 c A B C F v
  · exact rankAlpha_operator_false_false_4 c A B C F v
  · exact rankAlpha_operator_false_false_5 c A B C F v
  · exact rankAlpha_operator_false_false_6 c A B C F v
  · exact rankAlpha_operator_false_false_7 c A B C F v
  · exact rankAlpha_operator_false_true_0 c A B C F v
  · exact rankAlpha_operator_false_true_1 c A B C F v
  · exact rankAlpha_operator_false_true_2 c A B C F v
  · exact rankAlpha_operator_false_true_3 c A B C F v
  · exact rankAlpha_operator_false_true_4 c A B C F v
  · exact rankAlpha_operator_false_true_5 c A B C F v
  · exact rankAlpha_operator_false_true_6 c A B C F v
  · exact rankAlpha_operator_false_true_7 c A B C F v
  · exact rankAlpha_operator_true_false_0 c A B C F v
  · exact rankAlpha_operator_true_false_1 c A B C F v
  · exact rankAlpha_operator_true_false_2 c A B C F v
  · exact rankAlpha_operator_true_false_3 c A B C F v
  · exact rankAlpha_operator_true_false_4 c A B C F v
  · exact rankAlpha_operator_true_false_5 c A B C F v
  · exact rankAlpha_operator_true_false_6 c A B C F v
  · exact rankAlpha_operator_true_false_7 c A B C F v
  · exact rankAlpha_operator_true_true_0 c A B C F v
  · exact rankAlpha_operator_true_true_1 c A B C F v
  · exact rankAlpha_operator_true_true_2 c A B C F v
  · exact rankAlpha_operator_true_true_3 c A B C F v
  · exact rankAlpha_operator_true_true_4 c A B C F v
  · exact rankAlpha_operator_true_true_5 c A B C F v
  · exact rankAlpha_operator_true_true_6 c A B C F v
  · exact rankAlpha_operator_true_true_7 c A B C F v

theorem rankP_norm (k : Bool) (A B : R) :
    normSq (rankP k A B) = if k then 2*(A^2+B^2) else A^2+6*B^2 := by
  cases k <;> simp [rankP,normSq]
  ring

theorem rankR_norm (k : Bool) (C F : R) :
    normSq (rankR k C F) = if k then 3*(2*C^2+F^2) else 3*C^2+F^2 := by
  cases k <;> simp [rankR,normSq]
  ring

/-- Orthogonality in the physical weighted inner product is exact. -/
theorem rank_inner (k : Bool) (A B C F : R) :
    weightedInner (rankP k A B) (rankR k C F)=0 := by
  cases k <;> simp [weightedInner,rankP,rankR]

section Field
variable {K : Type*} [Field K] [CharZero K]

/-- All four pivot choices, including zero rows and columns, remain in the same field. -/
theorem negativeW_rank_labels (d : Bool) (x y z r : K) (hc : x*y+z*r=0) :
    ∃ A B C F : K, negativeW x y z r = rankAlpha d true A B C F := by
  cases d
  · have hd : (z/2)*(-r)=(-y)*(-x/2) := by linear_combination (-1/2:K)*hc
    obtain ⟨A,B,C,F,hz,hy,hx,hr⟩ := (matrix_rank_one_iff (z/2) (-y) (-x/2) (-r)).mp hd
    have hx' : x= -2*B*C := by linear_combination -2*hx
    have hy' : y= -A*F := by linear_combination -hy
    have hz' : z=2*A*C := by linear_combination 2*hz
    have hr' : r= -B*F := by linear_combination -hr
    exact ⟨A,B,C,F,by simp [rankAlpha,hx',hy',hz',hr']⟩
  · have hd : (x/2)*(-y)=r*(z/2) := by linear_combination (-1/2:K)*hc
    obtain ⟨A,B,C,F,hx,hr,hz,hy⟩ := (matrix_rank_one_iff (x/2) r (z/2) (-y)).mp hd
    have hx' : x=2*A*C := by linear_combination 2*hx
    have hy' : y= -B*F := by linear_combination -hy
    have hz' : z=2*B*C := by linear_combination 2*hz
    exact ⟨A,B,C,F,by simp [rankAlpha,hx',hy',hz',hr]⟩

/-- The B4 determinant equation likewise supplies all same-field labels. -/
theorem negativeB4_rank_labels (d : Bool) (x y z r : K) (hc : z*r+3*x*y=0) :
    ∃ A B C F : K, negativeB4 d x y z r = rankAlpha d false A B C F := by
  cases d
  · have hd : (-x)*y=z*(r/3) := by linear_combination (-1/3:K)*hc
    obtain ⟨A,B,C,F,hx,hz,hr,hy⟩ := (matrix_rank_one_iff (-x) z (r/3) y).mp hd
    have hx' : x= -A*C := by linear_combination -hx
    have hr' : r=3*B*C := by linear_combination 3*hr
    exact ⟨A,B,C,F,by simp [rankAlpha,hx',hy,hz,hr']⟩
  · have hd : x*(-y)=z*(r/3) := by linear_combination (-1/3:K)*hc
    obtain ⟨A,B,C,F,hx,hz,hr,hy⟩ := (matrix_rank_one_iff x z (r/3) (-y)).mp hd
    have hy' : y= -B*F := by linear_combination -hy
    have hr' : r=3*B*C := by linear_combination 3*hr
    exact ⟨A,B,C,F,by simp [rankAlpha,hx,hy',hz,hr']⟩

/-- Full field multiplication certifies the physical product norm of the factors. -/
theorem rankAlpha_field_product (d k : Bool) (A B C F : K) :
    fieldMul (rankAlpha d k A B C F) (fieldConj (rankAlpha d k A B C F)) =
      ![normSq (rankP k A B)*normSq (rankR k C F),0,0,0,0,0,0,0] := by
  cases d <;> cases k <;>
    simp only [rankAlpha,Bool.false_eq_true,ite_false,ite_true,
      negativeW_product,negativeB4_product,rankP_norm,rankR_norm]
  all_goals
    funext n
    fin_cases n <;> simp <;> ring

/-- Actual full-unit admission gives a rank-one product, with the original norm scale. -/
theorem negative_rank_actual_labels (d k : Bool) (c u w : K) (a : Fin 8 → K)
    (hb : c^2=2*(u^2+w^2)) (hU : u^2+w^2≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d k (rankOuter d c u w) a)) :
    ∃ A B C F : K, alphaCoordinates d k u w a=rankAlpha d k A B C F ∧
      normSq (rankP k A B)*normSq (rankR k C F)=c^2 := by
  have he : ∃ A B C F : K, alphaCoordinates d k u w a=rankAlpha d k A B C F := by
    cases k
    · obtain ⟨x,y,z,r,ha,_,hc⟩ := (negative_B4_actual_units_iff d c u w a hb hU).mp ⟨hu,hk⟩
      obtain ⟨A,B,C,F,he⟩ := negativeB4_rank_labels d x y z r hc
      exact ⟨A,B,C,F,ha.trans he⟩
    · obtain ⟨x,y,z,r,ha,_,hc⟩ := (negative_W_actual_units_iff d c u w a hb hU).mp ⟨hu,hk⟩
      obtain ⟨A,B,C,F,he⟩ := negativeW_rank_labels d x y z r hc
      exact ⟨A,B,C,F,ha.trans he⟩
  obtain ⟨A,B,C,F,ha⟩ := he
  refine ⟨A,B,C,F,ha,?_⟩
  have hp := (fieldUnit_iff_alpha d k u w a hU).mp hu
  rw [ha] at hp
  have hh := congrFun hp 0
  rw [rankAlpha_field_product] at hh
  simpa only [Matrix.cons_val_zero,← hb] using hh

/-- The normalized product is the literal original negative-epsilon operator. -/
theorem negative_rank_operator (d k : Bool) (c u w A B C F : K) (a v : Fin 8 → K)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d k u w a=rankAlpha d k A B C F) :
    negativeOperator d k (rankOuter d c u w) a v =
      c⁻¹ • star (rankP k A B) (star (octConj (rankR k C F)) v) := by
  have hb' : (if d then 0 else c)^2+(if d then c else 0)^2=2*(u^2+w^2) := by
    cases d <;> simpa using hb
  unfold negativeOperator rankOuter
  rw [rawNegativeOperator_balanced d k _ u _ w a v hb',ha,rankAlpha_operator,
    smul_smul,normSq_quaternion]
  have hn : (if d then 0 else c)^2+(if d then c else 0)^2+2*(u^2+w^2)=2*c^2 := by
    cases d <;> simp only [Bool.false_eq_true,ite_false,ite_true,zero_pow (by decide : 2≠0),
      zero_add,add_zero] <;> linear_combination -hb
  rw [hn]
  congr 1
  field_simp [hc]

/-- Rescaling only the output supplies equal physical norms in the original field. -/
theorem negative_rank_equal_factors (d k : Bool) (c u w A B C F : K) (a : Fin 8 → K)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (ha : alphaCoordinates d k u w a=rankAlpha d k A B C F)
    (hn : normSq (rankP k A B)*normSq (rankR k C F)=c^2) :
    let I := octConj (rankR k C F)
    let J := (normSq (rankR k C F)/c) • rankP k A B
    I≠0 ∧ normSq I≠0 ∧ normSq J=normSq I ∧
      ∀ v, (normSq I)⁻¹ • star J (star I v)=
        negativeOperator d k (rankOuter d c u w) a v := by
  dsimp only
  have hR : normSq (rankR k C F)≠0 := by
    intro hh
    rw [hh,mul_zero] at hn
    exact hc (sq_eq_zero_iff.mp hn.symm)
  have hI : normSq (octConj (rankR k C F))≠0 := by rwa [normSq_octConj]
  refine ⟨?_,hI,?_,?_⟩
  · intro hi
    apply hI
    rw [hi]
    simp [normSq]
  · rw [normSq_smul,normSq_octConj]
    field_simp [hc]
    linear_combination hn
  · intro v
    rw [normSq_octConj,star_smul_left,smul_smul,
      negative_rank_operator d k c u w A B C F a v hb hc ha]
    congr 1
    field_simp [hR,hc]

/-- Actual admitted rational W/B4 units have rational equal-positive-norm factors. -/
theorem negative_rank_rational_factors (d k : Bool) (c u w : ℚ) (a : Fin 8 → ℚ)
    (hb : c^2=2*(u^2+w^2)) (hc : c≠0)
    (hu : FieldUnit a) (hk : ScalarSymmetric (negativeOperator d k (rankOuter d c u w) a)) :
    ∃ I J : Fin 8 → ℚ, I≠0 ∧ 0<normSq I ∧ normSq J=normSq I ∧
      ∀ v, (normSq I)⁻¹ • star J (star I v)=
        negativeOperator d k (rankOuter d c u w) a v := by
  have hU : u^2+w^2≠0 := by
    intro hh
    rw [hh,mul_zero] at hb
    exact hc (sq_eq_zero_iff.mp hb)
  obtain ⟨A,B,C,F,ha,hn⟩ := negative_rank_actual_labels d k c u w a hb hU hu hk
  obtain ⟨hi,hnz,hj,hr⟩ := negative_rank_equal_factors d k c u w A B C F a hb hc ha hn
  refine ⟨octConj (rankR k C F),(normSq (rankR k C F)/c) • rankP k A B,hi,?_,hj,hr⟩
  have hnonneg : 0≤normSq (octConj (rankR k C F)) := by
    rw [normSq_octConj,rankR_norm]
    cases k <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> positivity
  exact lt_of_le_of_ne hnonneg (Ne.symm hnz)

end Field
end DesertOctavian.V148
