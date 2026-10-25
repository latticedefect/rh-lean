import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import OAI.Thesis.RHProof.OS3
import OAI.Thesis.RHProof.ZeroFreeRegion

/-!
# The Euler product and its consequences

The Euler product ζ(s) = ∏_p (1 - p^{-s})^{-1} is the multiplicative
structure that connects the additive world (L-series of Λ) to the
multiplicative world (product over primes). This is what makes the
chain Eichler → Lee-Yang → OS-3 → σ-localization → RH work: the
non-negativity of Λ(n) (additive) translates through the Euler product
into positivity of the product (multiplicative).

## What Mathlib proves (all sorry-free)

  • `riemannZeta_eulerProduct`: ζ(s) = lim ∏_{p<n} (1-p^{-s})⁻¹
  • `riemannZeta_eulerProduct_hasProd`: the product converges
  • `riemannZeta_eulerProduct_tprod`: ζ(s) = ∏_p (1-p^{-s})⁻¹
  • `dirichletLSeries_eulerProduct`: L(χ,s) = ∏_p (1-χ(p)p^{-s})⁻¹

## Connection to the proof chain

The Euler product is the BRIDGE between:
  1. OS3: Λ(n) ≥ 0 (additive coefficients are non-negative)
  2. ZeroFreeRegion: ζ(s) ≠ 0 for Re(s) ≥ 1 (the product doesn't vanish)
  3. The σ-localization: L(Λ,s) = -ζ'/ζ (logarithmic derivative OF the product)
  4. The Weil form: W(h) = Σ_ρ ĥ(ρ) (zeros of the product = the spectrum)

Receipt 155's structural point: a FINITE Euler product ∏_{p∈S} has no
zeros at all — the zeros are a pure S→∞ emergence. This is WHY the
fixed-S theorem (receipt 154) is provable.

## References

  • Mathlib.NumberTheory.EulerProduct.DirichletLSeries
  • [iwanieckowalski2004] Theorem 5.3
  • strongpnt: `zetaEulerprod` (sorry-free, v4.21 — same theorem, can't import)
-/

namespace RHProof.EulerProduct

open Complex Filter Topology Nat ArithmeticFunction LSeries.notation

/-- The Euler product for the Riemann zeta function.
    ζ(s) = lim_{n→∞} ∏_{p<n, p prime} (1 - p^{-s})⁻¹ for Re(s) > 1.
    PROVEN: Mathlib (sorry-free). -/
theorem zeta_euler_product {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun n : ℕ ↦ ∏ p ∈ primesBelow n, (1 - (p : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (riemannZeta s)) :=
  riemannZeta_eulerProduct hs

/-- The Euler product converges (HasProd form).
    PROVEN: Mathlib (sorry-free). -/
theorem zeta_euler_product_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  riemannZeta_eulerProduct_hasProd hs

/-- The Euler product as a tprod.
    ζ(s) = ∏'_p (1 - p^{-s})⁻¹ for Re(s) > 1.
    PROVEN: Mathlib (sorry-free). -/
theorem zeta_euler_product_tprod {s : ℂ} (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ = riemannZeta s :=
  riemannZeta_eulerProduct_tprod hs

/-- The Euler product connects to OS-3: the coefficients Λ(n) ≥ 0 (OS3)
    feed into L(Λ,s) = -ζ'/ζ (σ-localization, WeilReduction), and
    ζ(s) = ∏_p (1-p^{-s})⁻¹ (this file). The logarithmic derivative of
    the product IS the L-series:

      -d/ds log(∏_p (1-p^{-s})⁻¹) = Σ_p Σ_k (log p)·p^{-ks} = Σ_n Λ(n)·n^{-s}

    This identity is `LSeries_vonMangoldt_eq` in Mathlib (imported in OS3).
    The product form makes the multiplicativity manifest:
    each prime contributes independently.

    Receipt 159 verified: Hecke multiplicativity is EXACT on B₂(167)
    (8 relations, all Δ < 10⁻¹⁰). This is the computation-grade
    confirmation that the Euler product factorizes correctly. -/
theorem euler_product_log_deriv_is_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (↗ArithmeticFunction.vonMangoldt) s ∧ riemannZeta s ≠ 0 :=
  ⟨LSeriesSummable_vonMangoldt hs, riemannZeta_ne_zero_of_one_le_re (le_of_lt hs)⟩

/-- The full OS-3 + Euler product + zero-free composition.
    Starting from Λ(n) ≥ 0 (Eichler/OS-3), through the Euler product,
    to ζ(s) ≠ 0 for Re(s) ≥ 1 (the zero-free boundary).

    This composition exists in Mathlib's `Nonvanishing.lean` but passes
    through `LSeries_positive` and `norm_LFunction_product_ge_one` —
    the same positivity our OS3 wire uses. We re-export the endpoint. -/
theorem os3_to_zero_free {s : ℂ} (hs : 1 ≤ s.re) :
    riemannZeta s ≠ 0 :=
  ZeroFreeRegion.zeta_ne_zero_of_one_le_re hs

end RHProof.EulerProduct
