import Theorems.Thm_RH_DeepRH_zeta_pole_corrected_door
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Vendor.Whole.Nov20.AlpoClose

/-!
# DRHDoors: the deep Riemann hypothesis of the comparator challenge, wired to the record's Euler-product doors

Tom, 2026-11-21: "can we solve the deep rh", "like can we make that the challenge statement as well", "we have that",
"who the fuck care about predictions vs. lean proof", "we have euler product everywhere".

* `DeepRHZeta`: the record's deep RH for `ζ`, the pole-corrected Euler product
  `∏_{p<N} (1 − p^{−s}) · exp(∫₁ᴺ t^{−s}(1 − 1/t)/log t dt)` converging locally uniformly on `Re s > ½` (the hypothesis of the
  sealed `RH.DeepRH.zeta_pole_corrected_door`); the challenge's `DRH_zeta_for_comparator`, verbatim.
* `riemannHypothesis_of_deepRHZeta`: it gives Mathlib's `RiemannHypothesis` (the sealed door, then the sealed
  `RH.riemann_hypothesis_of_zeta_ne_zero`). Proved.
* `DeepRHChar`: the challenge's `DRH_for_comparator`, verbatim: for every non-principal `χ` and real `t` the partial Euler
  products `∏_{p ≤ x} (1 − χ(p) p^{−(½+it)})⁻¹` converge.
* `PrimeSeriesRight`, and the two named nodes of Conrad's argument: `primeSeriesRight_of_deepRHChar` (convergence of the
  products on the line gives the prime series `Σ_p χ(p) p^{−s}` locally uniformly convergent on `Re s > ½`) and
  `lFunction_ne_zero_of_primeSeriesRight` (that series gives `L(s, χ) ≠ 0` there: the character form of the record's
  `RH.DeepRH.zeta_ne_zero_of_primeSum`). Both `sorry`.
* `trivChar_ne_zero_of_deepRHZeta`: for the trivial character mod `N`, `L(s, 1) = ∏_{p ∣ N} (1 − p^{−s}) · ζ(s) ≠ 0` on
  `Re s > ½`, `s ≠ 1`, from `DeepRHZeta` (Mathlib's `LFunctionTrivChar_eq_mul_riemannZeta`). Proved.
* `everyCharacter_of_deepRH`: the two deep forms give the GRH root's statement `RH.AlpoClose.EveryCharacter`.

On the proof path: the challenge's deep forms as doors to the roots; open inputs the deep forms themselves (the `ζ` form is
equivalent to RH, von Koch), and the two nodes of the character form.
-/

set_option autoImplicit false
noncomputable section

namespace RH.DRHDoors

open Complex Filter Topology

/-- The record's deep RH for `ζ`: the pole-corrected partial Euler products converge locally uniformly on `Re s > ½`. -/
def DeepRHZeta : Prop :=
  ∃ g : ℂ → ℂ, TendstoLocallyUniformlyOn
    (fun (N : ℕ) (s : ℂ) => (∏ p ∈ N.primesBelow, (1 - (p : ℂ) ^ (-s))) *
      Complex.exp (∫ t in Set.Ioc (1 : ℝ) N, (t : ℂ) ^ (-s) * (((1 - t⁻¹) / Real.log t : ℝ) : ℂ)))
    g Filter.atTop {s : ℂ | 1 / 2 < s.re}

/-- **The record's deep RH for `ζ` gives RH**, through the sealed Euler-product door. -/
theorem riemannHypothesis_of_deepRHZeta (h : DeepRHZeta) : RiemannHypothesis := by
  obtain ⟨g, hg⟩ := h
  exact RH.riemann_hypothesis_of_zeta_ne_zero (RH.DeepRH.zeta_pole_corrected_door g hg)

/-- The challenge's deep RH for Dirichlet characters, on the critical line. -/
def DeepRHChar : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ ≠ 1 → ∀ t : ℝ,
    ∃ L : ℂ, Filter.Tendsto (fun x : ℕ => ∏ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)),
      (1 - χ (p : ZMod N) * (p : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) Filter.atTop (nhds L)

/-- The prime series of `χ` converges locally uniformly right of the critical line. -/
def PrimeSeriesRight (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∃ F : ℂ → ℂ, TendstoLocallyUniformlyOn
    (fun (x : ℕ) (s : ℂ) => ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), χ (p : ZMod N) * (p : ℂ) ^ (-s))
    F Filter.atTop {s : ℂ | 1 / 2 < s.re}

/-- **Node (Conrad's step).** Convergence of the partial Euler products at every point of the critical line gives the prime
series locally uniformly convergent on `Re s > ½`: take logarithms (the square terms `½ Σ χ(p)² p^{−2s}` converge on the line
off `s = ½` when `χ² = 1`, by the prime number theorem for `χ²` on `Re = 1`), then a Dirichlet series convergent at a point of
the line converges locally uniformly to its right. -/
theorem primeSeriesRight_of_deepRHChar (h : DeepRHChar) (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    PrimeSeriesRight N χ := sorry

/-- **Node (the character form of `RH.DeepRH.zeta_ne_zero_of_primeSum`).** If the prime series of a non-principal `χ`
converges locally uniformly on `Re s > ½`, then `L(s, χ) ≠ 0` there: `log L(s, χ)` is that series plus a series over prime
powers absolutely convergent on `Re s > ½`, on `Re s > 1` and so, by continuation, on the whole half plane. -/
theorem lFunction_ne_zero_of_primeSeriesRight (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (h : PrimeSeriesRight N χ) : ∀ s : ℂ, 1 / 2 < s.re → DirichletCharacter.LFunction χ s ≠ 0 := sorry

/-- An Euler factor `1 − p^{−s}` does not vanish for `Re s > 0`. -/
theorem one_sub_prime_cpow_ne_zero {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
  intro h
  have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s).re := Complex.norm_natCast_cpow_of_pos hp.pos (-s)
  have hlt : (p : ℝ) ^ (-s).re < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (by simp only [Complex.neg_re]; linarith)
  rw [h1, norm_one] at hn
  linarith

/-- **The trivial character from the deep `ζ` form.** On `Re s > ½`, `s ≠ 1`, `L(s, 1) = ∏_{p ∣ N} (1 − p^{−s}) · ζ(s) ≠ 0`. -/
theorem trivChar_ne_zero_of_deepRHZeta (h : DeepRHZeta) (N : ℕ) [NeZero N] (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s ≠ 0 := by
  obtain ⟨g, hg⟩ := h
  have hz : riemannZeta s ≠ 0 := RH.DeepRH.zeta_pole_corrected_door g hg s hs
  have := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs1
  simp only [DirichletCharacter.LFunctionTrivChar] at this
  rw [this]
  refine mul_ne_zero ?_ hz
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact one_sub_prime_cpow_ne_zero (Nat.prime_of_mem_primeFactors hp) (by linarith)

/-- **Door: the two deep forms give the GRH root's statement.** -/
theorem everyCharacter_of_deepRH (hz : DeepRHZeta) (hc : DeepRHChar) : RH.AlpoClose.EveryCharacter := by
  intro N _ χ s hs h1
  by_cases hχ : χ = 1
  · subst hχ
    exact trivChar_ne_zero_of_deepRHZeta hz N s hs (h1.resolve_left (not_not.mpr rfl))
  · exact lFunction_ne_zero_of_primeSeriesRight N χ hχ (primeSeriesRight_of_deepRHChar hc N χ hχ) s hs

end RH.DRHDoors
