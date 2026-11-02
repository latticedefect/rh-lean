import Mathlib

/-!
# Fixed points, multipliers and the holomorphic index

Basic vocabulary of one-dimensional complex dynamics, following
T. Kawahira, *The Riemann Hypothesis and Holomorphic Index in Complex Dynamics*,
Experimental Mathematics (2016), Sections 2 and 3.
-/

open scoped Topology

namespace Kawahira

/-- The **nu function** of `g`: `ν_g (z) = z - g z / (z * g' z)`.
Kawahira (2016), Section 3. -/
noncomputable def nu (g : ℂ → ℂ) (z : ℂ) : ℂ := z - g z / (z * deriv g z)

/-- The **Newton map** of `g`: `N_g (z) = z - g z / g' z`.
Kawahira (2016), Appendix A.1. -/
noncomputable def newton (g : ℂ → ℂ) (z : ℂ) : ℂ := z - g z / deriv g z

/-- `a` is an **attracting** fixed point of `f`: `f a = a` and the multiplier
`f' a` has modulus `< 1`. -/
def IsAttractingFixedPoint (f : ℂ → ℂ) (a : ℂ) : Prop := f a = a ∧ ‖deriv f a‖ < 1

/-- `a` is an **indifferent** fixed point of `f`: `f a = a` and the multiplier
`f' a` has modulus `= 1`. -/
def IsIndifferentFixedPoint (f : ℂ → ℂ) (a : ℂ) : Prop := f a = a ∧ ‖deriv f a‖ = 1

/-- `a` is a **repelling** fixed point of `f`: `f a = a` and the multiplier
`f' a` has modulus `> 1`. -/
def IsRepellingFixedPoint (f : ℂ → ℂ) (a : ℂ) : Prop := f a = a ∧ 1 < ‖deriv f a‖

/-- The **holomorphic index** (residue fixed point index) of `f` at `a`, computed on the
circle of radius `r` centred at `a`:
`ι(f, a) = (2πi)⁻¹ ∮_{|z - a| = r} dz / (z - f z)`.
Kawahira (2016), Section 2.3. -/
noncomputable def holomorphicIndex (f : ℂ → ℂ) (a : ℂ) (r : ℝ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ * ∮ z in C(a, r), (z - f z)⁻¹

end Kawahira
