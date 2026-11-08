import EnvelopeCore
import Mathlib.Algebra.MvPolynomial.Funext

namespace DesertOctavian.V164

open MvPolynomial

/-- The literal original input/output coordinate indices. -/
abbrev PairCoord := Fin 8 ⊕ Fin 8

abbrev PairPolynomial := MvPolynomial PairCoord ℝ

def pairCoordinates (p : PairR) : PairCoord → ℝ := Sum.elim p.1 p.2

noncomputable def pairEval (p : PairR) : PairPolynomial →+* ℝ :=
  MvPolynomial.eval (pairCoordinates p)

noncomputable def inputSymbols : Fin 8 → PairPolynomial := fun r => X (Sum.inl r)

noncomputable def outputSymbols : Fin 8 → PairPolynomial := fun r => X (Sum.inr r)

@[simp] theorem pairEval_input (p : PairR) (r : Fin 8) :
    pairEval p (inputSymbols r) = p.1 r := by
  simp [pairEval, inputSymbols, pairCoordinates]

@[simp] theorem pairEval_output (p : PairR) (r : Fin 8) :
    pairEval p (outputSymbols r) = p.2 r := by
  simp [pairEval, outputSymbols, pairCoordinates]

@[simp] theorem pairEval_C (p : PairR) (r : ℝ) : pairEval p (C r) = r := by
  simp [pairEval]

/-- Original basis columns of the actual operator, polynomial in the pair only. -/
noncomputable def collisionColumnPolynomial (b : VecR) (r : Fin 8) :
    Fin 8 → PairPolynomial :=
  star outputSymbols (star inputSymbols
    (fun j => C (V151.normalizedOuterLinear b (V133.coordinateBasis r) j)))

theorem eval_collisionColumnPolynomial (b : VecR) (p : PairR) (r : Fin 8) :
    (fun j => pairEval p (collisionColumnPolynomial b r j)) =
      pairCollisionLinear b p (V133.coordinateBasis r) := by
  rw [pairCollisionLinear_apply]
  unfold collisionColumnPolynomial
  rw [← star_map, ← star_map]
  simp only [pairEval_output, pairEval_input, pairEval_C]

/-- Input variables are distinct from the original pair variables in the coefficients. -/
noncomputable def collisionInputPolynomial (b : VecR) :
    Fin 8 → MvPolynomial (Fin 8) PairPolynomial :=
  fun j => ∑ r : Fin 8, C (collisionColumnPolynomial b r j) * X r

theorem eval_collisionInputPolynomial (b : VecR) (p : PairR) (x : VecR) :
    (fun j => eval₂Hom (pairEval p) x (collisionInputPolynomial b j)) =
      pairCollisionLinear b p x := by
  have hx := congrArg (pairCollisionLinear b p) (V133.coordinate_expansion x)
  simp only [map_sum, map_smul] at hx
  rw [← hx]
  funext j
  simp only [collisionInputPolynomial, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X',
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [congrFun (eval_collisionColumnPolynomial b p r) j, mul_comm]

/-- One fixed-b polynomial, before any pair is chosen. -/
noncomputable def profilePolynomial (b : VecR) : MvPolynomial (Fin 8) PairPolynomial :=
  fieldNormPoly (collisionInputPolynomial b) - fieldNormPoly (fun r => X r)

theorem eval_profilePolynomial (b : VecR) (p : PairR) (x : VecR) :
    eval₂Hom (pairEval p) x (profilePolynomial b) =
      fieldNormPoly (pairCollisionLinear b p x) - fieldNormPoly x := by
  rw [profilePolynomial, map_sub, ← fieldNormPoly_map, ← fieldNormPoly_map]
  rw [eval_collisionInputPolynomial]
  simp only [eval₂Hom_X']

/-- Fixed support in the input exponents; its coefficients remain pair polynomials. -/
theorem profile_coefficients_iff (b : VecR) (p : PairR) :
    (∀ m ∈ (profilePolynomial b).support,
      pairEval p ((profilePolynomial b).coeff m) = 0) ↔
      ∀ x : VecR, fieldNormPoly (pairCollisionLinear b p x) = fieldNormPoly x := by
  have hmap :
      (∀ m ∈ (profilePolynomial b).support,
        pairEval p ((profilePolynomial b).coeff m) = 0) ↔
      MvPolynomial.map (pairEval p) (profilePolynomial b) = 0 := by
    constructor
    · intro h
      ext m
      rw [coeff_map, coeff_zero]
      by_cases hm : m ∈ (profilePolynomial b).support
      · exact h m hm
      · rw [notMem_support_iff.mp hm, map_zero]
    · intro h m _
      have hc := congrArg (coeff m) h
      simpa only [coeff_map, coeff_zero] using hc
  rw [hmap]
  constructor
  · intro h x
    have he := congrArg (MvPolynomial.eval x) h
    rw [eval_map] at he
    change eval₂Hom (pairEval p) x (profilePolynomial b) = 0 at he
    rw [eval_profilePolynomial] at he
    exact sub_eq_zero.mp he
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [eval_map]
    change eval₂Hom (pairEval p) x (profilePolynomial b) = 0
    rw [eval_profilePolynomial, h, sub_self]

noncomputable def inputNormPolynomial : PairPolynomial := normSq inputSymbols - 1

noncomputable def outputNormPolynomial : PairPolynomial := normSq outputSymbols - 1

theorem eval_inputNormPolynomial (p : PairR) :
    pairEval p inputNormPolynomial = normSq p.1 - 1 := by
  rw [inputNormPolynomial, map_sub, map_one, ← normSq_map]
  simp only [pairEval_input]

theorem eval_outputNormPolynomial (p : PairR) :
    pairEval p outputNormPolynomial = normSq p.2 - 1 := by
  rw [outputNormPolynomial, map_sub, map_one, ← normSq_map]
  simp only [pairEval_output]

/-- The unique multiplier, represented by its original-coordinate polynomials. -/
noncomputable def multiplierPolynomial (b : VecR) : Fin 8 → PairPolynomial :=
  collisionColumnPolynomial b 0

theorem eval_multiplierPolynomial (b : VecR) (p : PairR) :
    (fun j => pairEval p (multiplierPolynomial b j)) = forcedMultiplier b p :=
  eval_collisionColumnPolynomial b p 0

theorem eval_fieldConj (p : PairR) (a : Fin 8 → PairPolynomial) :
    (fun j => pairEval p (fieldConj a j)) =
      fieldConj (fun j => pairEval p (a j)) := by
  funext j
  fin_cases j <;> simp [fieldConj]

/-- Eight full field-unit equations, rather than the single norm equation. -/
noncomputable def unitEquationPolynomial (b : VecR) (j : Fin 8) : PairPolynomial :=
  fieldMul (multiplierPolynomial b) (fieldConj (multiplierPolynomial b)) j -
    C (V133.coordinateBasis (R := ℝ) 0 j)

theorem eval_unitEquationPolynomial (b : VecR) (p : PairR) (j : Fin 8) :
    pairEval p (unitEquationPolynomial b j) =
      fieldMul (forcedMultiplier b p) (fieldConj (forcedMultiplier b p)) j -
        V133.coordinateBasis 0 j := by
  unfold unitEquationPolynomial
  rw [map_sub, pairEval_C]
  have h := fieldMul_map (pairEval p) (multiplierPolynomial b)
    (fieldConj (multiplierPolynomial b))
  rw [eval_fieldConj, eval_multiplierPolynomial] at h
  rw [← congrFun h j]

theorem unit_equations_iff (b : VecR) (p : PairR) :
    (∀ j, pairEval p (unitEquationPolynomial b j) = 0) ↔
      V138.FieldUnit (forcedMultiplier b p) := by
  simp only [eval_unitEquationPolynomial, sub_eq_zero]
  rw [← funext_iff]
  change _ = V133.coordinateBasis 0 ↔ _
  have h0 : V133.coordinateBasis (R := ℝ) 0 = ![1,0,0,0,0,0,0,0] := by
    funext j
    fin_cases j <;> simp [V133.coordinateBasis]
  rw [h0]
  rfl

/-- All 64 scalar entries of the eight original basis-column equations. -/
noncomputable def columnEquationPolynomial (b : VecR) (e d k : Bool)
    (r j : Fin 8) : PairPolynomial :=
  collisionColumnPolynomial b r j - fieldMul (multiplierPolynomial b)
    (fun l => C (V146.galoisMap e d k (V133.coordinateBasis (R := ℝ) r) l)) j

theorem eval_columnEquationPolynomial (b : VecR) (p : PairR) (e d k : Bool)
    (r j : Fin 8) :
    pairEval p (columnEquationPolynomial b e d k r j) =
      pairCollisionLinear b p (V133.coordinateBasis r) j -
        fieldGaloisLinear (forcedMultiplier b p) e d k (V133.coordinateBasis r) j := by
  unfold columnEquationPolynomial
  rw [map_sub, congrFun (eval_collisionColumnPolynomial b p r) j]
  have h := fieldMul_map (pairEval p) (multiplierPolynomial b)
    (fun l => C (V146.galoisMap e d k (V133.coordinateBasis (R := ℝ) r) l))
  simp only [pairEval_C] at h
  rw [eval_multiplierPolynomial] at h
  rw [← congrFun h j]
  rfl

theorem column_equations_iff (b : VecR) (p : PairR) (e d k : Bool) :
    (∀ r j, pairEval p (columnEquationPolynomial b e d k r j) = 0) ↔
      ∀ r, pairCollisionLinear b p (V133.coordinateBasis r) =
        fieldGaloisLinear (forcedMultiplier b p) e d k (V133.coordinateBasis r) := by
  simp only [eval_columnEquationPolynomial, sub_eq_zero, funext_iff]

/-- A finite fixed family in the original sixteen variables, with no pair-dependent support. -/
noncomputable def branchEquationPolynomials (b : VecR) (e d k : Bool) :
    Finset PairPolynomial := by
  classical
  exact {inputNormPolynomial, outputNormPolynomial} ∪
    Finset.univ.image (unitEquationPolynomial b) ∪
    Finset.univ.image (fun r : Fin 8 × Fin 8 => columnEquationPolynomial b e d k r.1 r.2) ∪
    (profilePolynomial b).support.image (profilePolynomial b).coeff

/-- Each branch is exactly a fixed finite polynomial zero set in original pair coordinates. -/
theorem branchEnvelope_iff_polynomials (b : VecR) (p : PairR) (e d k : Bool) :
    p ∈ branchEnvelope b e d k ↔
      ∀ q ∈ branchEquationPolynomials b e d k, pairEval p q = 0 := by
  classical
  have hfinite :
      (∀ q ∈ branchEquationPolynomials b e d k, pairEval p q = 0) ↔
      (pairEval p inputNormPolynomial = 0 ∧ pairEval p outputNormPolynomial = 0) ∧
      (∀ j, pairEval p (unitEquationPolynomial b j) = 0) ∧
      (∀ r j, pairEval p (columnEquationPolynomial b e d k r j) = 0) ∧
      (∀ m ∈ (profilePolynomial b).support,
        pairEval p ((profilePolynomial b).coeff m) = 0) := by
    simp only [branchEquationPolynomials, Finset.forall_mem_union,
      Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Finset.forall_mem_image,
      Finset.mem_univ, forall_const, Prod.forall, and_assoc]
  rw [hfinite, eval_inputNormPolynomial, eval_outputNormPolynomial,
    sub_eq_zero, sub_eq_zero, unit_equations_iff, column_equations_iff,
    profile_coefficients_iff]
  change (_ ∧ _ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ _ ∧ _ ∧ _)
  exact and_assoc.symm

end DesertOctavian.V164
