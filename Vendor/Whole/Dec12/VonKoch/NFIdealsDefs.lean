-- MOVED from intake/raw/plans_2026-12-12/von_koch/NFIdealsDefs.lean@b75b7a677 (whole file, raw).
import Mathlib

/-!
# Definitions: ideal counts, the von Mangoldt function and `ψ` of a number field, the `lcm` of its ideals

For a number field `K` with ring of integers `𝓞_K`:
* `idealCount K n = #{I : N(I) = n}`, the coefficients of Mathlib's `NumberField.dedekindZeta`;
* `vonMangoldtK K n = Σ log N(P)` over the nonzero prime ideals `P` with `N(P)^k = n` for some `k ≥ 1`, and
  `psiK K x = Σ_{n ≤ x} vonMangoldtK K n`;
* `lcmIdeal K x`, the lcm (in a Dedekind domain, the infimum) of all nonzero ideals of norm `≤ x`.

`log_absNorm_lcmIdeal`: `log N(lcm_x) = ψ_K(x)`, the number-field form of `log lcm(1, …, N) = ψ(N)`: the `lcm` takes each
prime `P` to the largest power with `N(P)^k ≤ x`. `idealCount_mul_log`: `a(n) log n = Σ_{d ∣ n} Λ_K(d) a(n/d)`, unique
factorization of ideals as a Dirichlet convolution, i.e. `−ζ_K'/ζ_K = Σ Λ_K(n) n^{−s}`.
-/

set_option autoImplicit false

namespace RH.NFIdeals

open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The ideal counts `a(n) = #{I ⊆ 𝓞_K : N(I) = n}`: `ζ_K(s) = Σ a(n) n^{−s}` (`NumberField.dedekindZeta`). -/
noncomputable def idealCount (n : ℕ) : ℕ := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

/-- The von Mangoldt function of `K` on `ℕ`: `Λ_K(n) = Σ log N(P)` over the nonzero prime ideals `P` with
`N(P)^k = n` for some `k ≥ 1`. -/
noncomputable def vonMangoldtK (n : ℕ) : ℝ :=
  ∑ᶠ (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = n}),
    Real.log (Ideal.absNorm P.1)

/-- `ψ_K(x) = Σ_{n ≤ x} Λ_K(n)`. -/
noncomputable def psiK (x : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, vonMangoldtK K n

/-- The `lcm` of all nonzero ideals of norm `≤ x`: their infimum, which in the Dedekind domain `𝓞_K` is their least
common multiple. -/
noncomputable def lcmIdeal (x : ℝ) : Ideal (𝓞 K) :=
  sInf {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ x}

end RH.NFIdeals
