import RH_ZeroDist

/-!
# The Euler product's integral converges under GRH

At `s = ½ + it`, `J(x) = ∫₂^x ψ₀(χ, u) u^{−s−1} (s/log u + 1/log² u) du`. Bounds on `ψ₀` alone cannot make this converge: the
integrand sits at `1/(u log u)`. Under GRH it converges through the zeros' oscillation. On the dyadic windows
`[X 2^j, X 2^{j+1}]` the outside tree's explicit formula at `T = X 2^j` writes `ψ₀` as `−Σ_{|γ| < T} u^ρ/ρ` plus an error
whose integral against the weight is summable. A zero, once present, stays in every later window. Its total contribution is
one oscillating integral from some `A ≥ X` on, at most `(4|s| + 4)/(|γ − t| log X)` (`RH.ZeroDist.dirichlet_integral_bound`).
Summed with `1/|ρ|` this is at most `C/log X` (`RH.ZeroDist.zsumR_recip_dist_le`). So `J` is Cauchy.
-/

set_option autoImplicit false

namespace RH.IntegralConv

open Filter Topology RH.ZeroDist

/-- The weight `u^{−s−1} (s/log u + 1/log² u)` at `s = ½ + it`, minus the derivative of `u^{−s}/log u`. -/
noncomputable def kw (t u : ℝ) : ℂ :=
  (u : ℂ) ^ (-(sPt t) - 1) * (sPt t / (Real.log u : ℂ) + 1 / (Real.log u : ℂ) ^ 2)

/-- The Euler product's integral `J(x) = ∫₂^x ψ₀(χ, u) k(u) du`. -/
noncomputable def Jint {q : ℕ} (χ : DirichletCharacter ℂ q) (t x : ℝ) : ℂ :=
  ∫ u in (2 : ℝ)..x, Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u * kw t u

/-- **The Euler product's integral converges under GRH**: for a primitive `χ` with GRH and `L(½ + it, χ) ≠ 0`, `J(x)` has a
limit. On the deep RH route: the integral part of the Euler product at `½ + it`, from GRH; what remains is the boundary term. -/
theorem Jint_tendsto {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hG : RH.ExplicitPull.GRHChi χ) (t : ℝ) (hz : DirichletCharacter.LFunction χ (sPt t) ≠ 0) :
    ∃ J : ℂ, Tendsto (Jint χ t) atTop (𝓝 J) := by
  sorry

end RH.IntegralConv
