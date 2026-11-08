import BoundaryCoordinates
import BoundaryRankOne

namespace DesertOctavian.V139
open V135 V138 V134

noncomputable def primitiveIn (A C B D : ℤ) (l k : ℝ) : VecR :=
  l • primitiveP A C + k • primitiveQ B D

noncomputable def primitiveSwap (A C B D : ℤ) (r l k : ℝ) : VecR :=
  primitiveIn A C B D (k/r) (-r*l)

theorem primitiveIn_norm (A C B D : ℤ) (l k : ℝ) :
    normSq (primitiveIn A C B D l k) =
      (pNorm A C : ℝ)*l^2+(qNorm B D : ℝ)*k^2 := by
  simp only [primitiveIn,primitiveP,primitiveQ,boundarySlice,normSq,pNorm,qNorm,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val]
  push_cast
  ring

theorem primitiveIn_lattice_iff (A C B D : ℤ)
    (hAC : Int.gcd A C = 1) (hBD : Int.gcd B D = 1) (l k : ℝ) :
    InOriginalLattice (primitiveIn A C B D l k) ↔ IsInteger l ∧ IsInteger k :=
  primitive_plane_lattice_iff A C B D hAC hBD l k

/-- The original nested operator induces a reciprocal swap on primitive
physical lattice axes; no arithmetic integrality is assumed here. -/
theorem primitive_represented_pair_iff (A C B D : ℤ) (c r : ℝ) (i j : VecR)
    (hu : c^2*(pNorm A C : ℝ)*(qNorm B D : ℝ)=1)
    (hr : r=c*(pNorm A C : ℝ)) (hr0 : r ≠ 0) (hi : i ≠ 0) :
    (∀ v, (normSq i)⁻¹ • star j (star i v) =
      c • star (primitiveP A C) (star (primitiveQ B D) v)) ↔
      ∃ l k : ℝ, i=primitiveIn A C B D l k ∧ j=primitiveSwap A C B D r l k := by
  have hP : planeP ((A:ℝ)/2) ((C:ℝ)-(A:ℝ)/2) = primitiveP A C := rfl
  have hQ : planeQ ((B:ℝ)/3) ((D:ℝ)-2*(B:ℝ)/3) = primitiveQ B D := rfl
  have hh : 2*c/2=c := by ring
  have hu' : (2*c/2)^2*normSq (planeP ((A:ℝ)/2) ((C:ℝ)-(A:ℝ)/2))*
      normSq (planeQ ((B:ℝ)/3) ((D:ℝ)-2*(B:ℝ)/3))=1 := by
    simpa only [hh,hP,hQ,primitiveP_norm,primitiveQ_norm] using hu
  have hIn (l k : ℝ) : planeIn ((A:ℝ)/2) ((C:ℝ)-(A:ℝ)/2)
      ((B:ℝ)/3) ((D:ℝ)-2*(B:ℝ)/3) l k=primitiveIn A C B D l k := rfl
  have hOut (l k : ℝ) : planeOut (2*c) ((A:ℝ)/2) ((C:ℝ)-(A:ℝ)/2)
      ((B:ℝ)/3) ((D:ℝ)-2*(B:ℝ)/3) l k=primitiveSwap A C B D r l k := by
    have hcoef : c*(k*(qNorm B D : ℝ))=k/r := by
      apply (eq_div_iff hr0).mpr
      rw [hr]
      linear_combination k*hu
    have hneg : -(c*(l*(pNorm A C : ℝ)))= -r*l := by rw [hr]; ring
    rw [planeOut,hh,hP,hQ,primitiveP_norm,primitiveQ_norm,
      smul_sub,smul_smul,smul_smul,hcoef]
    change (k/r) • primitiveP A C - (c*(l*(pNorm A C:ℝ))) • primitiveQ B D =
      (k/r) • primitiveP A C + (-r*l) • primitiveQ B D
    rw [sub_eq_add_neg,← neg_smul,hneg]
  have hp := plane_represented_pair_iff (2*c) ((A:ℝ)/2) ((C:ℝ)-(A:ℝ)/2)
    ((B:ℝ)/3) ((D:ℝ)-2*(B:ℝ)/3) i j hu' hi
  simpa only [planeOperator_apply,hh,hP,hQ,hIn,hOut] using hp

theorem primitiveSwap_norm (A C B D : ℤ) (r l k : ℝ)
    (hr : r^2*(qNorm B D : ℝ)=(pNorm A C : ℝ)) (hr0 : r ≠ 0) :
    normSq (primitiveSwap A C B D r l k) = normSq (primitiveIn A C B D l k) := by
  rw [primitiveSwap,primitiveIn_norm,primitiveIn_norm,← hr]
  field_simp
  ring

end DesertOctavian.V139
