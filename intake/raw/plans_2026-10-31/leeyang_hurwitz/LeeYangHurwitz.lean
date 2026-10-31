import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit
import Theorems.Thm_RH_PhotonRenorm_heckePoly_ne_zero
import Theorems.Thm_RH_PhotonRenorm_heckePoly_differentiable

/-!
# The Hurwitz door fed with the Lee–Yang stages (2026-10-31; Tom: "do it in lean", "use the lsp brute force")

The stages are the inverse products of squeezed Hecke sites, `∏_{p<N} heckePoly(a_p, p, s)⁻¹` with `a_p² ≤ 4p`
(unit 7's Lee–Yang sites). Proved: every stage is nonzero and analytic on `Re s > 1/2` (from the sealed
`heckePoly_ne_zero`, `heckePoly_differentiable`). Left as hypotheses of the door: the limit `L`, its analyticity,
`L 2 ≠ 0`, `hLζ` (L vanishes where ζ does) and the convergence. Checked through the Lean LSP at the pin, pure trio.
Intake (not built).
-/

open Filter RH.PhotonRenorm

namespace RH.LeeYangHurwitz

/-- The Lee–Yang stages: inverse products of squeezed Hecke sites. -/
noncomputable def stage (a : ℕ → ℝ) (N : ℕ) (s : ℂ) : ℂ := ∏ p ∈ N.primesBelow, (heckePoly (a p) p s)⁻¹

theorem stage_ne_zero (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) (N : ℕ) {s : ℂ} (hs : 1 / 2 < s.re) :
    stage a N s ≠ 0 := by
  unfold stage
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hpp := Nat.prime_of_mem_primesBelow hp
  exact inv_ne_zero (heckePoly_ne_zero hpp.one_lt (ha p hpp) hs)

theorem stage_differentiableOn (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) (N : ℕ) :
    DifferentiableOn ℂ (stage a N) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  unfold stage
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hpp := Nat.prime_of_mem_primesBelow hp
  exact ((heckePoly_differentiable (a p) hpp.ne_zero) s).inv (heckePoly_ne_zero hpp.one_lt (ha p hpp) hs)

/-- **The Hurwitz door fed with the Lee–Yang stages.** -/
theorem riemannHypothesis_of_leeYang_stages (a : ℕ → ℝ) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn (stage a) L atTop {s : ℂ | 1 / 2 < s.re}) :
    RiemannHypothesis :=
  RH.Hurwitz.riemannHypothesis_of_zeroFree_limit L hL hL2 hLζ (stage a)
    (fun N => stage_differentiableOn a ha N) (fun N _ hs => stage_ne_zero a ha N hs) hconv

end RH.LeeYangHurwitz
