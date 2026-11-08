import RationalConic

/-! Explicit ordered factors for the actual supported identity operator.
The main identities are polynomial and retain every coordinate-zero stratum. -/
namespace DesertOctavian.V157
open V133 V134 V152 V156

section Ring
variable {R : Type*} [CommRing R]

def sliceAlpha (b : Fin 8 → R) : R := b 0^2+b 4^2-3*b 2^2

def sliceDelta (b : Fin 8 → R) : R := sliceAlpha b^2+12*b 2^2*b 4^2

def sliceBeta (b a : Fin 8 → R) : R := 2*b 2*b 4*a 0-sliceAlpha b*a 6

def sliceGamma (b a : Fin 8 → R) : R := sliceAlpha b*a 0+6*b 2*b 4*a 6

def sliceN (b a : Fin 8 → R) : R := sliceDelta b*(a 0^2+3*a 6^2)

/-- The explicit right factor, in the original physical coordinates. -/
def sliceF (b a : Fin 8 → R) : Fin 8 → R :=
  ![0,0,sliceBeta b a,0,sliceGamma b a,0,0,0]

/-- The explicit unnormalized left factor. -/
def sliceP (b a : Fin 8 → R) : Fin 8 → R :=
  ![-sliceN b a,0,-2*b 2*b 0*(a 0*sliceGamma b a+3*a 6*sliceBeta b a),0,
    6*b 2*b 0*(a 0*sliceBeta b a-a 6*sliceGamma b a),0,0,
    sliceDelta b*(a 1*a 6-a 7*a 0)]

theorem sliceF_zero (b a : Fin 8 → R) : sliceF b a 0=0 := rfl

theorem sliceP_zero (b a : Fin 8 → R) : sliceP b a 0= -sliceN b a := rfl

theorem sliceF_norm (b a : Fin 8 → R) : normSq (sliceF b a)=sliceN b a := by
  simp [normSq,sliceF,sliceBeta,sliceGamma,sliceN,sliceDelta,sliceAlpha]
  ring

/-- Exact determinant identity, without nonzero assumptions. -/
theorem sliceDelta_norm (b : Fin 8 → R) (hb : SliceOuter b) :
    sliceDelta b=normSq b^2-12*b 2^2*b 0^2 := by
  rw [slice_normSq b hb]
  simp only [sliceDelta,sliceAlpha]
  ring

private theorem slice_kernel_row_0 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 0=
      star (sliceP b a) v 0 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-2*(9*(b 2)^4*(v 1) + 18*(b 2)^3*(b 0)*(v 3) - 6*(b 2)^2*(b 0)^2*(v 1) + 12*(b 2)^2*(b 0)*(b 4)*(v 5) + 6*(b 2)^2*(b 4)^2*(v 1) - 6*(b 2)*(b 0)^3*(v 3) - 6*(b 2)*(b 0)*(b 4)^2*(v 3) + (b 0)^4*(v 1) + 2*(b 0)^2*(b 4)^2*(v 1) + (b 4)^4*(v 1)))*hc+(-12*(a 6)*(3*(b 2)^2*(v 5) - 6*(b 2)*(b 4)*(v 3) - (b 0)^2*(v 5) - (b 4)^2*(v 5)))*hu+
    (-12*(-18*(b 2)^2*(v 3)*(a 6) + 3*(b 2)^2*(v 5)*(a 0) - 6*(b 2)*(b 4)*(v 3)*(a 0) - 12*(b 2)*(b 4)*(v 5)*(a 6) + 6*(b 0)^2*(v 3)*(a 6) - (b 0)^2*(v 5)*(a 0) + 6*(b 4)^2*(v 3)*(a 6) - (b 4)^2*(v 5)*(a 0)))*hw

private theorem slice_kernel_row_1 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 1=
      star (sliceP b a) v 1 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-9*(b 2)^4*(v 0) - 18*(b 2)^3*(b 0)*(v 2) + 6*(b 2)^2*(b 0)^2*(v 0) - 12*(b 2)^2*(b 0)*(b 4)*(v 4) - 6*(b 2)^2*(b 4)^2*(v 0) + 6*(b 2)*(b 0)^3*(v 2) + 6*(b 2)*(b 0)*(b 4)^2*(v 2) - (b 0)^4*(v 0) - 2*(b 0)^2*(b 4)^2*(v 0) - (b 4)^4*(v 0))*hc+(-6*(a 6)*(3*(b 2)^2*(v 4) - 6*(b 2)*(b 4)*(v 2) - (b 0)^2*(v 4) - (b 4)^2*(v 4)))*hu+
    (-6*(-18*(b 2)^2*(v 2)*(a 6) + 3*(b 2)^2*(v 4)*(a 0) - 6*(b 2)*(b 4)*(v 2)*(a 0) - 12*(b 2)*(b 4)*(v 4)*(a 6) + 6*(b 0)^2*(v 2)*(a 6) - (b 0)^2*(v 4)*(a 0) + 6*(b 4)^2*(v 2)*(a 6) - (b 4)^2*(v 4)*(a 0)))*hw

private theorem slice_kernel_row_2 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 2=
      star (sliceP b a) v 2 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-2*(9*(b 2)^4*(v 3) - 6*(b 2)^3*(b 0)*(v 1) - 6*(b 2)^2*(b 0)^2*(v 3) - 12*(b 2)^2*(b 0)*(b 4)*(v 7) + 6*(b 2)^2*(b 4)^2*(v 3) + 2*(b 2)*(b 0)^3*(v 1) + 2*(b 2)*(b 0)*(b 4)^2*(v 1) + (b 0)^4*(v 3) + 2*(b 0)^2*(b 4)^2*(v 3) + (b 4)^4*(v 3)))*hc+(12*(a 6)*(3*(b 2)^2*(v 7) - 2*(b 2)*(b 4)*(v 1) - (b 0)^2*(v 7) - (b 4)^2*(v 7)))*hu+
    (12*(-6*(b 2)^2*(v 1)*(a 6) + 3*(b 2)^2*(v 7)*(a 0) - 2*(b 2)*(b 4)*(v 1)*(a 0) - 12*(b 2)*(b 4)*(v 7)*(a 6) + 2*(b 0)^2*(v 1)*(a 6) - (b 0)^2*(v 7)*(a 0) + 2*(b 4)^2*(v 1)*(a 6) - (b 4)^2*(v 7)*(a 0)))*hw

private theorem slice_kernel_row_3 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 3=
      star (sliceP b a) v 3 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-9*(b 2)^4*(v 2) + 6*(b 2)^3*(b 0)*(v 0) + 6*(b 2)^2*(b 0)^2*(v 2) + 12*(b 2)^2*(b 0)*(b 4)*(v 6) - 6*(b 2)^2*(b 4)^2*(v 2) - 2*(b 2)*(b 0)^3*(v 0) - 2*(b 2)*(b 0)*(b 4)^2*(v 0) - (b 0)^4*(v 2) - 2*(b 0)^2*(b 4)^2*(v 2) - (b 4)^4*(v 2))*hc+(6*(a 6)*(3*(b 2)^2*(v 6) - 2*(b 2)*(b 4)*(v 0) - (b 0)^2*(v 6) - (b 4)^2*(v 6)))*hu+
    (6*(-6*(b 2)^2*(v 0)*(a 6) + 3*(b 2)^2*(v 6)*(a 0) - 2*(b 2)*(b 4)*(v 0)*(a 0) - 12*(b 2)*(b 4)*(v 6)*(a 6) + 2*(b 0)^2*(v 0)*(a 6) - (b 0)^2*(v 6)*(a 0) + 2*(b 4)^2*(v 0)*(a 6) - (b 4)^2*(v 6)*(a 0)))*hw

private theorem slice_kernel_row_4 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 4=
      star (sliceP b a) v 4 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-2*(9*(b 2)^4*(v 5) + 18*(b 2)^3*(b 0)*(v 7) - 6*(b 2)^2*(b 0)^2*(v 5) - 12*(b 2)^2*(b 0)*(b 4)*(v 1) + 6*(b 2)^2*(b 4)^2*(v 5) - 6*(b 2)*(b 0)^3*(v 7) - 6*(b 2)*(b 0)*(b 4)^2*(v 7) + (b 0)^4*(v 5) + 2*(b 0)^2*(b 4)^2*(v 5) + (b 4)^4*(v 5)))*hc+(12*(a 6)*(3*(b 2)^2*(v 1) + 6*(b 2)*(b 4)*(v 7) - (b 0)^2*(v 1) - (b 4)^2*(v 1)))*hu+
    (12*(3*(b 2)^2*(v 1)*(a 0) + 18*(b 2)^2*(v 7)*(a 6) - 12*(b 2)*(b 4)*(v 1)*(a 6) + 6*(b 2)*(b 4)*(v 7)*(a 0) - (b 0)^2*(v 1)*(a 0) - 6*(b 0)^2*(v 7)*(a 6) - (b 4)^2*(v 1)*(a 0) - 6*(b 4)^2*(v 7)*(a 6)))*hw

private theorem slice_kernel_row_5 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 5=
      star (sliceP b a) v 5 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-9*(b 2)^4*(v 4) - 18*(b 2)^3*(b 0)*(v 6) + 6*(b 2)^2*(b 0)^2*(v 4) + 12*(b 2)^2*(b 0)*(b 4)*(v 0) - 6*(b 2)^2*(b 4)^2*(v 4) + 6*(b 2)*(b 0)^3*(v 6) + 6*(b 2)*(b 0)*(b 4)^2*(v 6) - (b 0)^4*(v 4) - 2*(b 0)^2*(b 4)^2*(v 4) - (b 4)^4*(v 4))*hc+(6*(a 6)*(3*(b 2)^2*(v 0) + 6*(b 2)*(b 4)*(v 6) - (b 0)^2*(v 0) - (b 4)^2*(v 0)))*hu+
    (6*(3*(b 2)^2*(v 0)*(a 0) + 18*(b 2)^2*(v 6)*(a 6) - 12*(b 2)*(b 4)*(v 0)*(a 6) + 6*(b 2)*(b 4)*(v 6)*(a 0) - (b 0)^2*(v 0)*(a 0) - 6*(b 0)^2*(v 6)*(a 6) - (b 4)^2*(v 0)*(a 0) - 6*(b 4)^2*(v 6)*(a 6)))*hw

private theorem slice_kernel_row_6 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 6=
      star (sliceP b a) v 6 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-2*(9*(b 2)^4*(v 7) - 6*(b 2)^3*(b 0)*(v 5) - 6*(b 2)^2*(b 0)^2*(v 7) + 12*(b 2)^2*(b 0)*(b 4)*(v 3) + 6*(b 2)^2*(b 4)^2*(v 7) + 2*(b 2)*(b 0)^3*(v 5) + 2*(b 2)*(b 0)*(b 4)^2*(v 5) + (b 0)^4*(v 7) + 2*(b 0)^2*(b 4)^2*(v 7) + (b 4)^4*(v 7)))*hc+(-12*(a 6)*(3*(b 2)^2*(v 3) + 2*(b 2)*(b 4)*(v 5) - (b 0)^2*(v 3) - (b 4)^2*(v 3)))*hu+
    (-12*(3*(b 2)^2*(v 3)*(a 0) + 6*(b 2)^2*(v 5)*(a 6) - 12*(b 2)*(b 4)*(v 3)*(a 6) + 2*(b 2)*(b 4)*(v 5)*(a 0) - (b 0)^2*(v 3)*(a 0) - 2*(b 0)^2*(v 5)*(a 6) - (b 4)^2*(v 3)*(a 0) - 2*(b 4)^2*(v 5)*(a 6)))*hw

private theorem slice_kernel_row_7 (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v) 7=
      star (sliceP b a) v 7 := by
  rcases hb with ⟨hb1,hb3,hb5,hb6,hb7⟩
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [rawIdentityOperator,outer,h,fieldMul,star,octConj,
    sliceF,sliceP,sliceN,sliceBeta,sliceGamma,sliceDelta,sliceAlpha,
    hb1,hb3,hb5,hb6,hb7,ha2,ha3,ha4,ha5]
  linear_combination (-9*(b 2)^4*(v 6) + 6*(b 2)^3*(b 0)*(v 4) + 6*(b 2)^2*(b 0)^2*(v 6) - 12*(b 2)^2*(b 0)*(b 4)*(v 2) - 6*(b 2)^2*(b 4)^2*(v 6) - 2*(b 2)*(b 0)^3*(v 4) - 2*(b 2)*(b 0)*(b 4)^2*(v 4) - (b 0)^4*(v 6) - 2*(b 0)^2*(b 4)^2*(v 6) - (b 4)^4*(v 6))*hc+(-6*(a 6)*(3*(b 2)^2*(v 2) + 2*(b 2)*(b 4)*(v 4) - (b 0)^2*(v 2) - (b 4)^2*(v 2)))*hu+
    (-6*(3*(b 2)^2*(v 2)*(a 0) + 6*(b 2)^2*(v 4)*(a 6) - 12*(b 2)*(b 4)*(v 2)*(a 6) + 2*(b 2)*(b 4)*(v 4)*(a 0) - (b 0)^2*(v 2)*(a 0) - 2*(b 0)^2*(v 4)*(a 6) - (b 4)^2*(v 2)*(a 0) - 2*(b 4)^2*(v 4)*(a 6)))*hw

/-- Actual operator factor equation, proved on every original vector. -/
theorem slice_kernel (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (star (octConj (sliceF b a)) v)=
      star (sliceP b a) v := by
  funext k
  fin_cases k
  · exact slice_kernel_row_0 b a v hb ha hc hu hw
  · exact slice_kernel_row_1 b a v hb ha hc hu hw
  · exact slice_kernel_row_2 b a v hb ha hc hu hw
  · exact slice_kernel_row_3 b a v hb ha hc hu hw
  · exact slice_kernel_row_4 b a v hb ha hc hu hw
  · exact slice_kernel_row_5 b a v hb ha hc hu hw
  · exact slice_kernel_row_6 b a v hb ha hc hu hw
  · exact slice_kernel_row_7 b a v hb ha hc hu hw

private theorem rawIdentity_smul (b a v : Fin 8 → R) (c : R) :
    rawIdentityOperator b a (c • v)=c • rawIdentityOperator b a v := by
  have hf (z : Fin 8 → R) : fieldMul a (c • z)=c • fieldMul a z := by
    funext k
    fin_cases k <;>
      simp only [fieldMul,Pi.smul_apply,smul_eq_mul,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
        Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> ring
  rw [rawIdentityOperator,outer_smul,hf]
  exact (smul_neg c (fieldMul a (outer b v))).symm

/-- The literal ordered octavian product, with no division or positivity premise. -/
theorem slice_product (b a v : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    star (sliceP b a) (star (sliceF b a) v)=
      sliceN b a • rawIdentityOperator b a v := by
  rw [← slice_kernel b a (star (sliceF b a) v) hb ha hc hu hw,
    star_octConj_left,sliceF_norm,rawIdentity_smul]

/-- The explicit left factor is the original raw operator at the conjugate right factor. -/
theorem sliceP_forced (b a : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    rawIdentityOperator b a (octConj (sliceF b a))=sliceP b a := by
  have he (z : Fin 8 → R) : star z (coordinateBasis 0)=z := by
    funext k
    fin_cases k <;> simp [star,coordinateBasis]
  simpa only [he] using slice_kernel b a (coordinateBasis 0) hb ha hc hu hw

private theorem pure_field_norm (a v : Fin 8 → R) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0) :
    normSq (fieldMul a v)=normSq a*normSq v := by
  rcases ha with ⟨ha2,ha3,ha4,ha5⟩
  simp [normSq,fieldMul,ha2,ha3,ha4,ha5]
  linear_combination 8*(v 0*v 1+3*v 2*v 3+v 4*v 5+3*v 6*v 7)*hc

/-- Norm of the actual raw operator before field-unit specialization. -/
theorem slice_raw_norm (b a v : Fin 8 → R) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0) :
    normSq (rawIdentityOperator b a v)=normSq b^2*normSq a*normSq v := by
  have hn (z : Fin 8 → R) : normSq (-z)=normSq z := by
    simpa using normSq_smul (-1:R) z
  rw [rawIdentityOperator,hn,pure_field_norm a _ ha hc,outer_norm]
  ring

/-- The raw left factor has the exact physical norm needed for normalization. -/
theorem sliceP_norm (b a : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    normSq (sliceP b a)=normSq b^2*sliceN b a*normSq a := by
  rw [← sliceP_forced b a hb ha hc hu hw,slice_raw_norm b a _ ha hc,
    normSq_octConj,sliceF_norm]
  ring

/-- Exact mixed inner product, retaining its sign. -/
theorem slice_mixed_inner (b a : Fin 8 → R) :
    weightedInner (sliceP b a) (octConj (sliceF b a))=
      6*b 2*b 0*a 6*sliceN b a := by
  simp [weightedInner,octConj,sliceP,sliceF,sliceN,sliceBeta,sliceGamma,
    sliceDelta,sliceAlpha]
  ring

/-- The Gram determinant of the actual ordered factors, before normalization. -/
theorem slice_gram (b a : Fin 8 → R)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0) :
    gram2 (sliceP b a) (octConj (sliceF b a))=
      sliceN b a^2*(normSq b^2*normSq a-36*b 2^2*b 0^2*a 6^2) := by
  rw [gram2,sliceP_norm b a hb ha hc hu hw,normSq_octConj,sliceF_norm,
    slice_mixed_inner]
  ring

/-- Positive-gap decomposition under the full norm equation; no coordinate is divided out. -/
theorem slice_gap (b a : Fin 8 → R) (hb : SliceOuter b)
    (ha : V155.PureSupport a) (hn : normSq a=1) :
    normSq b^2-36*b 2^2*b 0^2*a 6^2 =
      sliceDelta b+12*b 2^2*b 0^2*(a 0^2+2*a 1^2+6*a 7^2) := by
  rw [V155.pure_normSq a ha] at hn
  rw [sliceDelta_norm b hb]
  linear_combination -(12*b 2^2*b 0^2)*hn

end Ring

section OrderedField
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The determinant is positive whenever the designated outer coordinate is nonzero. -/
theorem sliceDelta_pos (b : Fin 8 → K) (ht : b 4≠0) : 0<sliceDelta b := by
  by_cases hr : b 2=0
  · have hα : 0<sliceAlpha b := by
      simp only [sliceAlpha,hr,zero_pow (by decide : 2≠0),mul_zero,sub_zero]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero ht)
    simpa [sliceDelta,hr] using sq_pos_of_pos hα
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hr)) (sq_pos_of_ne_zero ht))

/-- Positive factor norm, proved from the exact sum of squares. -/
theorem sliceN_pos (b a : Fin 8 → K) (ht : b 4≠0) (hx : a 0≠0) :
    0<sliceN b a := by
  exact mul_pos (sliceDelta_pos b ht)
    (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (mul_nonneg (by norm_num) (sq_nonneg _)))

/-- The two actual factor directions are independent for the admitted ordered data. -/
theorem slice_gram_pos (b a : Fin 8 → K)
    (hb : SliceOuter b) (ha : V155.PureSupport a)
    (hc : a 0*a 1+3*a 6*a 7=0)
    (hu : b 2*b 0*a 1=0) (hw : b 2*b 0*a 7=0)
    (ht : b 4≠0) (hx : a 0≠0) (hn : normSq a=1) :
    0<gram2 (sliceP b a) (octConj (sliceF b a)) := by
  rw [slice_gram b a hb ha hc hu hw,hn,mul_one,slice_gap b a hb ha hn]
  apply mul_pos (sq_pos_of_pos (sliceN_pos b a ht hx))
  exact add_pos_of_pos_of_nonneg (sliceDelta_pos b ht)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
      (add_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
        (mul_nonneg (by norm_num) (sq_nonneg _))))

end OrderedField
end DesertOctavian.V157
