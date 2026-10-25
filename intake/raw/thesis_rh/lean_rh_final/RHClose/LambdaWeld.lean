import RHClose.TransformGrowth
import RHClose.LambdaClass
import RHClose.CasimirHub

/-!
# RHClose.LambdaWeld — the classical de Bruijn–Newman constant, welded to the approximation class

Route 3 (the de Bruijn–Newman / heat-flow route). The tree had two constants: `DeBruijnNewman.Lambda`
(infimum of the times `t` at which `H_t` has only real zeros) and `LambdaClass.Lambda'` (the same over the
approximation class `RealRootedApprox`). `approxTimes_subset_realRootedTimes` was one inclusion. Today's
Laguerre–Pólya bridge (`TransformGrowth.realRootedApprox_of_mem_realRootedTimes`, on the general Hadamard
factorization) is the other. So:

* `realRootedTimes_eq_approxTimes`, **`lambda_eq_lambda'`** — one constant;
* **`rh_iff_lambda_nonpos`** — `RH ↔ Λ ≤ 0` for the classical `Λ`, nothing cited; `casimirFloor_iff_lambda` in the hub;
* `lambda_mem_realRootedTimes`, `mem_realRootedTimes_of_le` — the real-rooted times are exactly the ray
  `[Λ, ∞)`, and `H_Λ` itself has only real zeros;
* **`mem_realRootedTimes_of_zeros_in_strip`** — de Bruijn's Theorem 13 on actual zeros: zeros of `H_{t₀}` in
  `|Im| ≤ Δ` make `t₀ + Δ²/2` a real-rooted time (the strip class was needed before; the bridge removes it);
* **`lambda_le_of_zeros_near_line`** — if every nontrivial zero has `|Re ρ − ½| ≤ Δ`, then `Λ ≤ Δ²/2`;
  `exists_zero_off_line_of_lt_lambda` — `Δ²/2 < Λ` forces a zero with `|Re ρ − ½| > Δ`.

In Casimir coordinates (`CasimirHeat`): `2Λ ≤ ¼ − C` for every Casimir level `C` below all the zeros; the
de Bruijn–Newman constant is at most half the Casimir deficit of the worst zero. This proves nothing about
where the zeros are.

Stands on `RHClose/TransformGrowth.lean`, `RHClose/HadamardStripGeneral.lean`, `RHClose/LambdaClass.lean`,
`RHClose/CasimirHeat.lean`, `RHClose/CasimirHub.lean`, `RHClose/DeBruijnStrip.lean`. Search (five trees):
`Lambda'`, `lambda_eq`, `RealRootedTimes =` — no prior identification of the two sets (the one hit,
`LambdaClass.lean:86`, is a comment inside a proof).
-/

namespace RHClose.LambdaWeld

open Complex
open RHClose.DeBruijnNewman RHClose.LambdaClass RHClose.TransformGrowth RHClose.CasimirHeat
open RHClose.HadamardStripGeneral RHClose.DeBruijnStrip RHClose.StripApproxAlgebra
open RiemannHypothesis.LeeYangBridge

noncomputable section

/-- **The two de Bruijn–Newman sets coincide.** Real-rooted times are approximation times
(Laguerre–Pólya bridge, `TransformGrowth`), and conversely (`LambdaClass`). -/
theorem realRootedTimes_eq_approxTimes : RealRootedTimes = ApproxTimes :=
  Set.Subset.antisymm (fun _ ht => realRootedApprox_of_mem_realRootedTimes ht)
    approxTimes_subset_realRootedTimes

/-- **`Λ = Λ'`**: the classical de Bruijn–Newman constant is the approximation-class one. -/
theorem lambda_eq_lambda' : Lambda = Lambda' := by
  unfold Lambda Lambda'
  rw [realRootedTimes_eq_approxTimes]

/-- **`RH ↔ Λ ≤ 0`** for the classical constant, nothing cited. -/
theorem rh_iff_lambda_nonpos : RiemannHypothesis.RiemannHypothesis ↔ Lambda ≤ 0 := by
  rw [lambda_eq_lambda']; exact rh_iff_lambda'_nonpos

theorem casimirFloor_iff_lambda : RHClose.CasimirHub.CasimirFloor ↔ Lambda ≤ 0 := by
  rw [lambda_eq_lambda']; exact RHClose.CasimirHub.casimirFloor_iff_lambda'

/-- **The boundary time is itself real-rooted**: `H_Λ` has only real zeros. -/
theorem lambda_mem_realRootedTimes : Lambda ∈ RealRootedTimes := by
  rw [lambda_eq_lambda', realRootedTimes_eq_approxTimes]
  by_cases hbdd : BddBelow ApproxTimes
  · exact approxTimes_isClosed.csInf_mem ⟨(1 : ℝ) / 8, eighth_mem_approxTimes⟩ hbdd
  · unfold Lambda'
    rw [Real.sInf_of_not_bddBelow hbdd]
    obtain ⟨s, hsmem, hslt⟩ := not_bddBelow_iff.mp hbdd 0
    exact approxTimes_upward hslt.le hsmem

/-- The real-rooted times form the ray `[Λ, ∞)` (upward closed by `newmanMonotone_holds`). -/
theorem mem_realRootedTimes_of_le {t : ℝ} (h : Lambda ≤ t) : t ∈ RealRootedTimes := by
  have hm := lambda_mem_realRootedTimes
  rw [realRootedTimes_eq_approxTimes] at hm ⊢
  exact approxTimes_upward h hm

theorem lambda_le_of_mem {t : ℝ} (ht : t ∈ RealRootedTimes) (h0 : 0 ≤ t) : Lambda ≤ t := by
  unfold Lambda
  by_cases hb : BddBelow RealRootedTimes
  · exact csInf_le hb ht
  · rw [Real.sInf_of_not_bddBelow hb]; exact h0

/-- **de Bruijn's Theorem 13, on actual zeros.** If every zero of `H_{t₀}` lies in `|Im z| ≤ Δ`,
then every zero of `H_{t₀ + Δ²/2}` is real. -/
theorem mem_realRootedTimes_of_zeros_in_strip {t₀ Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ z : ℂ, H t₀ z = 0 → |z.im| ≤ Δ) : t₀ + Δ ^ 2 / 2 ∈ RealRootedTimes := by
  have hs : RHClose.WaveDoor.StripApprox Δ (H t₀) :=
    stripApprox_of_zeros_in_strip (E := growthH t₀) (fun s => H_conj t₀ s) hΔ h
  rw [realRootedTimes_eq_approxTimes]
  rcases hΔ.eq_or_lt with h0 | hpos
  · subst h0
    have := realRootedApprox_of_stripApprox_zero hs
    simpa using this
  · have := realRootedApprox_of_heat_to_floor hpos t₀ hs
    rw [stripCasimir_eq] at this
    show RHClose.LaguerrePolya.RealRootedApprox (H (t₀ + Δ ^ 2 / 2))
    convert this using 2
    ring

/-- **A zero-free strip bounds `Λ`.** If every nontrivial zero `ρ` has `|Re ρ − ½| ≤ Δ`, then
`Λ ≤ Δ²/2`. At `Δ = ½` this is `Λ ≤ ⅛`; at `Δ = 0` it is RH. -/
theorem lambda_le_of_zeros_near_line {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (h : ∀ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ → |ρ.re - 1 / 2| ≤ Δ) :
    Lambda ≤ Δ ^ 2 / 2 := by
  have hz : ∀ z : ℂ, H 0 z = 0 → |z.im| ≤ Δ := by
    intro z hz
    obtain ⟨c, hc0, hc⟩ := H_zero_eq_real_mul_XiLine
    rw [hc] at hz
    have hX : Xi_line z = 0 := (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hc0)
    have hnt := (RiemannHypothesis.Xi.xi_zero_iff _).mp hX
    have hb := h _ hnt
    have hre : (1 / 2 + z * I).re - 1 / 2 = -z.im := by simp
    rw [hre, abs_neg] at hb
    exact hb
  have hm := mem_realRootedTimes_of_zeros_in_strip hΔ hz
  rw [zero_add] at hm
  exact lambda_le_of_mem hm (by positivity)

/-- **A positive `Λ` puts zeros off the line**: if `Δ²/2 < Λ`, some nontrivial zero has
`|Re ρ − ½| > Δ`. -/
theorem exists_zero_off_line_of_lt_lambda {Δ : ℝ} (hΔ : 0 ≤ Δ) (hlt : Δ ^ 2 / 2 < Lambda) :
    ∃ ρ : ℂ, RiemannHypothesis.IsNontrivialZero ρ ∧ Δ < |ρ.re - 1 / 2| := by
  by_contra hcon
  push_neg at hcon
  linarith [lambda_le_of_zeros_near_line hΔ hcon]

end

end RHClose.LambdaWeld
