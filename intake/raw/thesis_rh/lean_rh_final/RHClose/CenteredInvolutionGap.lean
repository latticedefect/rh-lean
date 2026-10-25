import RHClose.GoldenGamma2Parallelogram
import RHClose.PolyaWeightedIdentity

/-!
# Centered involution plaquette: exact finite gap

For translations `s,t`, center the basepoint at `-(s+t)/2`. An even
ground-state profile has equal values at opposite vertices, and an even
window has equal values at those vertices too. The actual Pólya conductances
have the form `c_s Φ(x)Φ(x+s)`, while their vertex density is
`w(x)Φ(x)`, with `w(x)=4cosh(x/2)`. The proof below keeps these as
separate positive masses `m₀,m₁`. In that restricted cell, the four-vertex
divergence square minus the two-path bend square is an explicit nonnegative
sum of squares, even with different tooth coefficients.

This does not prove the integrated all-basepoint inequality. Reflection
pairs a generic basepoint with another one; it does not center every
plaquette individually in the same integral.
-/

namespace RHClose.CenteredInvolutionGap

open RHClose.GoldenGamma2Parallelogram

/-- Opposite values agree on a plaquette centered at the involution fixed
point, for every even profile. The same statement can be used for the
Pólya kernel and for an even test window. -/
theorem centered_even_vertex_values (h : ℝ → ℝ)
    (heven : ∀ u, h (-u) = h u) (s t : ℝ) :
    let x := -(s + t) / 2
    h (x + s + t) = h x ∧ h (x + s) = h (x + t) := by
  dsimp
  constructor
  · have heq : -(s + t) / 2 + s + t = -(-(s + t) / 2) := by ring
    rw [heq, heven]
  · have heq : -(s + t) / 2 + s = -(-(s + t) / 2 + t) := by ring
    rw [heq, heven]

/-- The centered four window values therefore impose `A=B` and
`H=-2A` on the first and mixed differences used by the plaquette form. -/
theorem centered_even_window_differences (f : ℝ → ℝ)
    (heven : ∀ u, f (-u) = f u) (s t : ℝ) :
    let x := -(s + t) / 2
    (f (x + s) - f x = f (x + t) - f x) ∧
      (f (x + s + t) - f (x + s) - f (x + t) + f x =
        -2 * (f (x + s) - f x)) := by
  dsimp
  obtain ⟨houter, hinner⟩ := centered_even_vertex_values f heven s t
  constructor
  · rw [hinner]
  · rw [houter, hinner]
    ring

/-- With opposite Pólya-profile vertex values `a,b,b,a`, opposite
conductances `pab,pab,qab,qab`, opposite positive vertex densities
`m₀,m₁,m₁,m₀`, and even-window differences `A=B=z, H=-2z`,
the complete divergence exceeds the two-path bend by exactly two squares.
For the actual Pólya generator `m₀=w₀a` and `m₁=w₁b`, not `a²,b²`. -/
theorem centered_even_plaquette_gap
    (a b m₀ m₁ p q z : ℝ) (hm₀ : m₀ ≠ 0) (hm₁ : m₁ ≠ 0) :
    fourVertexDivergenceSquare
        (p * a * b) (p * a * b) (q * a * b) (q * a * b)
        m₀ m₁ m₁ m₀ z z (-2 * z) -
      twoPathBendSquare
        (p * a * b) (p * a * b) (q * a * b) (q * a * b)
        m₁ m₁ z z (-2 * z) =
      2 * (a * b) ^ 2 * z ^ 2 *
        ((p + q) ^ 2 / m₀ + (p - q) ^ 2 / m₁) := by
  unfold fourVertexDivergenceSquare twoPathBendSquare
  field_simp [hm₀, hm₁]
  ring

/-- The centered finite gap is nonnegative for the actual positive-density
shape, without requiring equal tooth coefficients. It is not the
all-window Pólya/Weil gap. -/
theorem centered_even_plaquette_nonneg
    (a b m₀ m₁ p q z : ℝ) (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) :
    twoPathBendSquare
        (p * a * b) (p * a * b) (q * a * b) (q * a * b)
        m₁ m₁ z z (-2 * z) ≤
      fourVertexDivergenceSquare
        (p * a * b) (p * a * b) (q * a * b) (q * a * b)
        m₀ m₁ m₁ m₀ z z (-2 * z) := by
  have hgap := centered_even_plaquette_gap a b m₀ m₁ p q z hm₀.ne' hm₁.ne'
  have hpos : 0 ≤ 2 * (a * b) ^ 2 * z ^ 2 *
      ((p + q) ^ 2 / m₀ + (p - q) ^ 2 / m₁) := by positivity
  linarith

/-- The actual Pólya density `m(u)=4cosh(u/2)Φ(u)` supplies positive
opposite-vertex masses in the centered cell. This instantiates the
two-mass gap without replacing the true density by `Φ²`. The evenness
identities above identify the omitted opposite vertices with these values. -/
theorem polya_centered_plaquette_nonneg (s t p q z : ℝ) :
    let x := -(s + t) / 2
    let a := RiemannHypothesis.PolyaKernel.Phi x
    let b := RiemannHypothesis.PolyaKernel.Phi (x + s)
    let m₀ := 4 * Real.cosh (x / 2) * a
    let m₁ := 4 * Real.cosh ((x + s) / 2) * b
    twoPathBendSquare
        (p * a * b) (p * a * b) (q * a * b) (q * a * b)
        m₁ m₁ z z (-2 * z) ≤
      fourVertexDivergenceSquare
        (p * a * b) (p * a * b) (q * a * b) (q * a * b)
        m₀ m₁ m₁ m₀ z z (-2 * z) := by
  dsimp
  apply centered_even_plaquette_nonneg
  · exact mul_pos
      (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.cosh_pos _))
      (RHClose.PolyaWeightedIdentity.polya_pos_everywhere _)
  · exact mul_pos
      (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.cosh_pos _))
      (RHClose.PolyaWeightedIdentity.polya_pos_everywhere _)

#print axioms centered_even_vertex_values
#print axioms centered_even_window_differences
#print axioms centered_even_plaquette_gap
#print axioms centered_even_plaquette_nonneg
#print axioms polya_centered_plaquette_nonneg

end RHClose.CenteredInvolutionGap
