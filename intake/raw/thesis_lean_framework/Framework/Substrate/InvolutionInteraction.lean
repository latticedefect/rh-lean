import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic

/-!
# Involution symmetry and nonlinear interaction derivatives

This file proves a structural part of Tom Blackburn's proposed involution mechanism:
averaging an action over an involution makes it invariant, and its derivative at a
fixed state vanishes in every opposite-parity direction. For an orthogonal
involution, the gradient consequently lies in the fixed sector.

The averaging is an explicit model construction, not a proof that the original
Brandt action already has this symmetry. No identification of an internal cell
reflection with a spectral involution, continuum limit, Kerr metric, or quantum
ghost removal is asserted here. All results concern arbitrary functions and
linear maps, rather than numerical attestations.

Companion: thesis_final/04_substrate/INVOLUTION_VERSUS_TIME_REVERSAL_2026-09-12.md.
Uses Mathlib's derivative chain rule, uniqueness of derivatives, and inner-product
preservation by linear isometries. See the adjacent axiom audit for exact scope.
-/

namespace Framework.Substrate.InvolutionInteraction

/-- Average a real action over a supplied transformation. -/
noncomputable def symmetrize {E : Type*} (K : E → E) (S : E → ℝ) (x : E) : ℝ :=
  (S x + S (K x)) / 2

/-- The constructed action has the required symmetry. -/
theorem symmetrize_invariant {E : Type*} (K : E → E)
    (hK : Function.Involutive K) (S : E → ℝ) (x : E) :
    symmetrize K S (K x) = symmetrize K S x := by
  simp only [symmetrize, hK x]
  ring

/-- Averaging is a projection on the space of actions. -/
theorem symmetrize_idempotent {E : Type*} (K : E → E)
    (hK : Function.Involutive K) (S : E → ℝ) :
    symmetrize K (symmetrize K S) = symmetrize K S := by
  funext x
  simp only [symmetrize, hK x]
  ring

/-- An already invariant action is unchanged. -/
theorem symmetrize_eq_of_invariant {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, S (K x) = S x) : symmetrize K S = S := by
  funext x
  simp only [symmetrize, hS x]
  ring

/-- Averaging preserves nonnegativity. -/
theorem symmetrize_nonneg {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, 0 ≤ S x) (x : E) : 0 ≤ symmetrize K S x := by
  exact div_nonneg (add_nonneg (hS x) (hS (K x))) (by norm_num)

/-- For a nonnegative action, a zero of its average is a zero of both terms. -/
theorem symmetrize_zero_iff {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, 0 ≤ S x) (x : E) :
    symmetrize K S x = 0 ↔ S x = 0 ∧ S (K x) = 0 := by
  unfold symmetrize
  constructor
  · intro h
    constructor <;> nlinarith [hS x, hS (K x)]
  · rintro ⟨h, h'⟩
    rw [h, h']
    norm_num

/-- If the original zero set is invariant, averaging preserves it exactly. -/
theorem symmetrize_same_zero_set {E : Type*} (K : E → E) (S : E → ℝ)
    (hS : ∀ x, 0 ≤ S x) (hZ : ∀ x, S x = 0 → S (K x) = 0) (x : E) :
    symmetrize K S x = 0 ↔ S x = 0 := by
  rw [symmetrize_zero_iff K S hS x]
  exact ⟨And.left, fun h => ⟨h, hZ x h⟩⟩

section Linear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The same action value along opposite directions follows from symmetry. -/
theorem curve_even (K : E →ₗ[ℝ] E) (S : E → ℝ)
    (hS : ∀ y, S (K y) = S y) (x v : E)
    (hx : K x = x) (hv : K v = -v) (t : ℝ) :
    S (x + (-t) • v) = S (x + t • v) := by
  have h := hS (x + t • v)
  simpa only [map_add, map_smul, hx, hv, smul_neg, neg_smul] using h

/-- A differentiable even real curve has zero derivative at the origin. -/
theorem even_hasDerivAt_eq_zero (f : ℝ → ℝ) (hf : ∀ t, f (-t) = f t)
    (d : ℝ) (hd : HasDerivAt f d 0) : d = 0 := by
  have hn : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id 0).neg
  have hd' : HasDerivAt f d (- (0 : ℝ)) := by simpa using hd
  have hc : HasDerivAt (fun t : ℝ => f (-t)) (-d) 0 := by
    simpa using hd'.comp 0 hn
  have heq : (fun t : ℝ => f (-t)) = f := funext hf
  rw [heq] at hc
  have hu := hd.unique hc
  linarith

/-- At an invariant state, the action derivative in every odd direction is zero.
This is a nonlinear result: no quadratic-action assumption is made. -/
theorem odd_direction_derivative_zero (K : E →ₗ[ℝ] E) (S : E → ℝ)
    (hS : ∀ y, S (K y) = S y) (x v : E)
    (hx : K x = x) (hv : K v = -v) (d : ℝ)
    (hd : HasDerivAt (fun t : ℝ => S (x + t • v)) d 0) : d = 0 := by
  exact even_hasDerivAt_eq_zero _ (curve_even K S hS x v hx hv) d hd

/-- The averaged action satisfies the nonlinear derivative theorem. -/
theorem symmetrize_odd_derivative_zero (K : E →ₗ[ℝ] E)
    (hK : Function.Involutive K) (S : E → ℝ) (x v : E)
    (hx : K x = x) (hv : K v = -v) (d : ℝ)
    (hd : HasDerivAt (fun t : ℝ => symmetrize K S (x + t • v)) d 0) : d = 0 := by
  exact odd_direction_derivative_zero K (symmetrize K S)
    (symmetrize_invariant K hK S) x v hx hv d hd

end Linear

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For an orthogonal involution, an invariant differentiable action's gradient
at a fixed state is fixed. `hg` is the directional characterization of a gradient.
This proves tangency of the gradient force, not existence/uniqueness of a flow. -/
theorem gradient_fixed (K : E ≃ₗᵢ[ℝ] E) (hK : Function.Involutive K)
    (S : E → ℝ) (hS : ∀ y, S (K y) = S y) (x g : E) (hx : K x = x)
    (hg : ∀ v, HasDerivAt (fun t : ℝ => S (x + t • v)) (inner ℝ g v) 0) :
    K g = g := by
  let w := g - K g
  have hw : K w = -w := by
    dsimp [w]
    rw [map_sub, hK g]
    abel
  have hgw : inner ℝ g w = 0 :=
    odd_direction_derivative_zero K.toLinearEquiv.toLinearMap S hS x w hx hw
      (inner ℝ g w) (hg w)
  have hKgw : inner ℝ (K g) w = 0 := by
    have h := K.inner_map_map g w
    rw [hw, inner_neg_right, hgw] at h
    linarith
  have hww : inner ℝ w w = 0 := by
    change inner ℝ (g - K g) w = 0
    rw [inner_sub_left, hgw, hKgw, sub_self]
  have hz : w = 0 := (inner_self_eq_zero.mp hww)
  exact (sub_eq_zero.mp hz).symm

/-- The symmetrized action has no odd component of its gradient at a fixed state. -/
theorem symmetrize_gradient_fixed (K : E ≃ₗᵢ[ℝ] E) (hK : Function.Involutive K)
    (S : E → ℝ) (x g : E) (hx : K x = x)
    (hg : ∀ v, HasDerivAt (fun t : ℝ => symmetrize K S (x + t • v))
      (inner ℝ g v) 0) : K g = g := by
  exact gradient_fixed K hK (symmetrize K S) (symmetrize_invariant K hK S) x g hx hg

end Gradient

/-- A reindexing that fixes a uniquely distinguished coordinate of one mode
cannot reverse a second mode that is nonzero at that coordinate. Applied to the
two golden Brandt modes, this distinguishes spectral parity from a mere vertex
permutation. The finite eigenvector data are checked separately in Sage. -/
theorem no_reindexing_of_opposite_parities {ι : Type*} (p m : ι → ℝ) (i : ι)
    (hp : ∀ j, p j = p i → j = i) (hm : m i ≠ 0) :
    ¬ ∃ π : ι → ι, (∀ j, p (π j) = p j) ∧ (∀ j, m (π j) = -m j) := by
  rintro ⟨π, hπp, hπm⟩
  have hi : π i = i := hp (π i) (hπp i)
  have heq : m i = -m i := by simpa only [hi] using hπm i
  apply hm
  linarith

end Framework.Substrate.InvolutionInteraction

#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_invariant
#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_idempotent
#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_eq_of_invariant
#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_nonneg
#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_zero_iff
#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_same_zero_set
#print axioms Framework.Substrate.InvolutionInteraction.curve_even
#print axioms Framework.Substrate.InvolutionInteraction.even_hasDerivAt_eq_zero
#print axioms Framework.Substrate.InvolutionInteraction.odd_direction_derivative_zero
#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_odd_derivative_zero
#print axioms Framework.Substrate.InvolutionInteraction.gradient_fixed
#print axioms Framework.Substrate.InvolutionInteraction.symmetrize_gradient_fixed
#print axioms Framework.Substrate.InvolutionInteraction.no_reindexing_of_opposite_parities
