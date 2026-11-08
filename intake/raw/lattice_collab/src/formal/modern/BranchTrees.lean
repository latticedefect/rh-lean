import QuadraticBranch

/-! Ordered, bracketed multiplicative trees and arbitrary indexed families.
Every tree and every leaf assignment is covered. A finite family is supplied
by the caller: this does not enumerate a complete arithmetic source. Its index
can retain signs, multiplicities, arithmetic labels and provenance. Readout is
pointwise before weighted summation; no average of quadratic states is used. -/
namespace DesertOctavian.V130

inductive BranchTree (κ : Type*) where
  | leaf (label : κ)
  | mul (left right : BranchTree κ)

def BranchTree.eval {κ : Type*} (v : κ → VecR) : BranchTree κ → VecR
  | .leaf a => v a
  | .mul a b => star (a.eval v) (b.eval v)

def BranchTree.evalState {κ : Type*} (P : κ → QuadraticState) :
    BranchTree κ → QuadraticState
  | .leaf a => P a
  | .mul a b => liftedStar (a.evalState P) (b.evalState P)

theorem BranchTree.evalState_eq {κ : Type*} (t : BranchTree κ) (v : κ → VecR) :
    t.evalState (fun a => quadraticState (v a)) = quadraticState (t.eval v) := by
  induction t with
  | leaf a => rfl
  | mul a b ha hb =>
      simp only [BranchTree.evalState, BranchTree.eval, ha, hb, quadraticState_star]

theorem BranchTree.stateInteger_eq {κ : Type*} (t : BranchTree κ) (v : κ → VecR) :
    stateInteger (t.evalState (fun a => quadraticState (v a))) =
      9 * fieldNormPoly (t.eval v) := by
  rw [t.evalState_eq, V130.stateInteger_eq]

theorem BranchTree.statePhase_eq {κ : Type*} (tree : BranchTree κ)
    (v : κ → VecR) (t : ℝ) :
    statePhase t (tree.evalState (fun a => quadraticState (v a))) =
      coordinatePhase t (tree.eval v) := by
  rw [tree.evalState_eq, V130.statePhase_eq]

/-- The leaf interface is precisely antipodal equivalence, not arbitrary scale. -/
theorem BranchTree.evalState_of_antipodal_leaves {κ : Type*}
    (t : BranchTree κ) (v w : κ → VecR) (h : ∀ a, w a = v a ∨ w a = -v a) :
    quadraticState (t.eval v) = quadraticState (t.eval w) := by
  have hp : (fun a => quadraticState (v a)) = (fun a => quadraticState (w a)) := by
    funext a
    exact (quadraticState_eq_iff (v a) (w a)).mpr (h a)
  rw [← t.evalState_eq v, ← t.evalState_eq w, hp]

theorem BranchTree.readout_of_antipodal_leaves {κ : Type*}
    (t : BranchTree κ) (v w : κ → VecR) (h : ∀ a, w a = v a ∨ w a = -v a)
    (f : ℝ → ℂ) :
    f (9 * fieldNormPoly (t.eval v)) = f (9 * fieldNormPoly (t.eval w)) := by
  rw [← V130.stateInteger_eq, ← V130.stateInteger_eq,
    t.evalState_of_antipodal_leaves v w h]

theorem indexed_branch_readout {ι κ : Type*} (trees : ι → BranchTree κ)
    (leaves : ι → κ → VecR) (f : ℝ → ℂ) (i : ι) :
    f (stateInteger ((trees i).evalState (fun a => quadraticState (leaves i a)))) =
      f (9 * fieldNormPoly ((trees i).eval (leaves i))) := by
  rw [BranchTree.stateInteger_eq]

/-- Weights may include signs and multiplicities and depend on external height,
cutoffs or arithmetic labels. No particular original-weight calibration follows. -/
theorem indexed_weighted_readout {ι κ : Type*} (s : Finset ι)
    (trees : ι → BranchTree κ) (leaves : ι → κ → VecR)
    (weight : ι → ℂ) (f : ℝ → ℂ) :
    (∑ i ∈ s, weight i *
      f (stateInteger ((trees i).evalState (fun a => quadraticState (leaves i a))))) =
    ∑ i ∈ s, weight i * f (9 * fieldNormPoly ((trees i).eval (leaves i))) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [indexed_branch_readout trees leaves f i]

theorem indexed_weighted_phase {ι κ : Type*} (s : Finset ι)
    (trees : ι → BranchTree κ) (leaves : ι → κ → VecR)
    (weight : ι → ℂ) (t : ℝ) :
    (∑ i ∈ s, weight i *
      statePhase t ((trees i).evalState (fun a => quadraticState (leaves i a)))) =
    ∑ i ∈ s, weight i * coordinatePhase t ((trees i).eval (leaves i)) := by
  apply Finset.sum_congr rfl
  intro i _
  rw [BranchTree.statePhase_eq]

theorem continuation_states_distinct :
    quadraticState (castZ V129.continuationU) ≠
      quadraticState (castZ V129.continuationV) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [quadraticState, castZ, V129.continuationU, V129.continuationV] at h00

/-- This state distinguishes the actual equal-modulus inputs and propagates
their two already-verified common-left integer outputs. -/
theorem continuation_lifted_outputs :
    V129.modulusState (castZ V129.continuationU) =
      V129.modulusState (castZ V129.continuationV) ∧
    stateInteger (liftedStar (quadraticState (castZ V129.continuationA))
      (quadraticState (castZ V129.continuationU))) = 112896 ∧
    stateInteger (liftedStar (quadraticState (castZ V129.continuationA))
      (quadraticState (castZ V129.continuationV))) = 1329408 := by
  refine ⟨V129.continuation_moduli.1.trans V129.continuation_moduli.2.1.symm, ?_, ?_⟩
  · rw [← quadraticState_star, stateInteger_eq, V129.continuation_star_physical.1]
    exact V129.continuation_actual_scaled_field_norms.2.2.1
  · rw [← quadraticState_star, stateInteger_eq, V129.continuation_star_physical.2]
    exact V129.continuation_actual_scaled_field_norms.2.2.2

/-- Equal endpoint states cannot in general support a common additive update. -/
theorem no_quadratic_add_reader :
    ¬ ∃ F : QuadraticState → QuadraticState → QuadraticState,
      ∀ x y : VecR, quadraticState (x + y) = F (quadraticState x) (quadraticState y) := by
  rintro ⟨F, hF⟩
  let e := coordinateBasis 0
  have hp := hF e e
  have hn := hF (-e) e
  rw [quadraticState_neg] at hn
  have h := hp.trans hn.symm
  have h00 := congrFun (congrFun h 0) 0
  norm_num [quadraticState, e, coordinateBasis] at h00

end DesertOctavian.V130
