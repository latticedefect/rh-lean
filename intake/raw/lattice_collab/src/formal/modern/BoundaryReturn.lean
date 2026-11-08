import BoundaryNormalization
import PrimitiveMesh

namespace DesertOctavian.V139
open V135 V138 V134

/-- A positive attained minimum over the complete original-lattice pair
return set of the specified operator. Input zero is excluded explicitly. -/
def IsReturnMinimum (T : VecR → VecR) (M : ℝ) : Prop :=
  0<M ∧
  (∃ i j : VecR, i≠0 ∧ InOriginalLattice i ∧ InOriginalLattice j ∧
    (∀ v, (normSq i)⁻¹ • star j (star i v)=T v) ∧ normSq i=M) ∧
  (∀ i j : VecR, i≠0 → InOriginalLattice i → InOriginalLattice j →
    (∀ v, (normSq i)⁻¹ • star j (star i v)=T v) → M≤normSq i)

/-- Being the attained minimum makes the coefficient intrinsic to the
operator and original lattice, independent of any pivot or axis normalization. -/
theorem return_minimum_unique (T : VecR → VecR) (M M' : ℝ)
    (h : IsReturnMinimum T M) (h' : IsReturnMinimum T M') : M=M' := by
  obtain ⟨_,⟨i,j,hi,hli,hlj,hrep,hn⟩,hb⟩ := h
  obtain ⟨_,⟨i',j',hi',hli',hlj',hrep',hn'⟩,hb'⟩ := h'
  apply le_antisymm
  · simpa only [hn'] using hb i' j' hi' hli' hlj' hrep'
  · simpa only [hn] using hb' i j hi hli hlj hrep

/-- Every rational admitted actual s=0 boundary operator has the complete
primitive lattice mesh, exact norm form and intrinsic attained minimum below.
The unit and scalar-adjoint premises concern the original actual operator;
primitive axes, factorization and rational admission are conclusions. -/
theorem actual_boundary_return_law (u t w : ℚ) (a : Fin 8 → ℚ)
    (hb : t^2=2*(u^2+w^2)) (hU : u^2+w^2≠0)
    (hs : ScalarSymmetric (normalizedConjugateOperator (quaternion 0 u t w) a))
    (ha : FieldUnit a) :
    ∃ A C B D N d : ℤ,
      Int.gcd A C=1 ∧ Int.gcd B D=1 ∧ Int.gcd N d=1 ∧ N≠0 ∧ 0<d ∧
      pNorm A C*d^2=qNorm B D*N^2 ∧
      (∀ i j : VecR, i≠0 →
        (((∀ v, (normSq i)⁻¹ • star j (star i v)=
          normalizedConjugateOperator (planeRatCast (quaternion 0 u t w))
            (planeRatCast a) v) ∧ InOriginalLattice i ∧ InOriginalLattice j) ↔
          ∃ m n : ℤ, i=primitiveIn A C B D ((d:ℝ)*m) ((N:ℝ)*n) ∧
            j=primitiveIn A C B D ((d:ℝ)*n) (-(N:ℝ)*m))) ∧
      (∀ m n : ℤ,
        normSq (primitiveIn A C B D ((d:ℝ)*m) ((N:ℝ)*n))=
          (Int.lcm (pNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2) ∧
        normSq (primitiveIn A C B D ((d:ℝ)*n) (-(N:ℝ)*m))=
          (Int.lcm (pNorm A C) (qNorm B D):ℝ)*((m:ℝ)^2+(n:ℝ)^2)) ∧
      IsReturnMinimum
        (normalizedConjugateOperator (planeRatCast (quaternion 0 u t w))
          (planeRatCast a)) (Int.lcm (pNorm A C) (qNorm B D):ℝ) := by
  obtain ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,c,hunit,hr,hop⟩ :=
    actual_boundary_primitive_normalization u t w a hb hU hs ha
  refine ⟨A,C,B,D,N,d,hAC,hBD,hcop,hN,hd,hbal,?_,?_,?_⟩
  · intro i j hi
    simpa only [hop] using primitive_lattice_return_iff A C B D N d c
      hAC hBD hN hd hcop hunit hr i j hi
  · intro m n
    exact ⟨primitive_mesh_norm A C B D N d m n hAC hBD hN hd hcop hbal,
      primitive_mesh_output_norm A C B D N d m n hAC hBD hN hd hcop hbal⟩
  · simpa only [IsReturnMinimum,hop] using primitive_return_minimum
      A C B D N d c hAC hBD hN hd hcop hbal hunit hr

end DesertOctavian.V139
