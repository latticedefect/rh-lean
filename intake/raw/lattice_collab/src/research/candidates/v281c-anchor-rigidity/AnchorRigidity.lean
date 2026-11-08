import Mathlib
import CoverInfeasibility
import WindowLPFindings

/-!
# V281C: unconditional single-anchor rigidity at ρ = 4

Combines two reviewed supplier units, imported unchanged (built from their committed,
hash-checked sources in this unit's build output):
- V281 (`CoverInfeasibility`, commit 543ab4f): `DesertTargetAudit.V281.CoverFeasible`,
  `cover_infeasible` (Theorem AR) and `small_patterns`;
- V282 (`WindowLPFindings`, commit ec3ed65): `DesertTargetAudit.V282.CoverFeasible`,
  `rigidity_of_infeasible` (anchor rigidity conditional on `hS`) and `pattern_bound`.

The two `CoverFeasible` definitions have the same body, so they agree (`coverFeasible_iff`).
`anchor_rigidity` discharges V282's hypothesis `hS` with V281's Theorem AR when
`a = ⌈y0/q⌉ ≥ 10` (with `4a − 4 ≤ b = ⌊N/q⌋` from `pattern_bound`); `anchor_rigidity_patterns`
covers every anchor `q < y0`: either rigidity, or `(a, b)` is one of the 13 feasible small
patterns (V281 `small_patterns`, with `a ≥ 2` from V282 `anchor_ab`, `b ≤ 4a` from
`pattern_bound`).

Scope: single anchor `q` with `N < q²`, `q < y0 = (N + 3) / 4`, `ρ = 4`. Off the RH critical
path: no bound on `P_I`, no S/I edge, `TwoWidthBound` open. Nothing about anchors `q ≤ √N` or
several anchors.
-/

namespace DesertTargetAudit.V281C

/-- The V281 and V282 copies of the single-anchor cover problem `S(a, b)` agree. -/
theorem coverFeasible_iff (a b : ℕ) : DesertTargetAudit.V281.CoverFeasible a b ↔ DesertTargetAudit.V282.CoverFeasible a b := Iff.rfl

/-- **Single-anchor rigidity at ρ = 4** for `a = ⌈y0/q⌉ ≥ 10` (unconditional). -/
theorem anchor_rigidity (N q : ℕ) (g : ℕ → ℝ) (hq : q.Prime) (hqN : N < q * q) (hqy : q < (N + 3) / 4) (ha : 10 ≤ ((N + 3) / 4 + q - 1) / q) (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hW : ∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m) (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n) : ∀ n, 1 ≤ n → n ≤ N → g n = ArithmeticFunction.vonMangoldt n := by
  have hb := (DesertTargetAudit.V282.pattern_bound N q hq.pos).1
  have hS : ¬ DesertTargetAudit.V282.CoverFeasible (((N + 3) / 4 + q - 1) / q) (N / q) :=
    fun h => DesertTargetAudit.V281.cover_infeasible _ _ ha hb ((coverFeasible_iff _ _).2 h)
  exact DesertTargetAudit.V282.rigidity_of_infeasible N q g hq hqN hqy hP hW hsupp hS

/-- **Single-anchor rigidity at ρ = 4, all anchors `q < y0`**: rigidity, or `(a, b)` is one of
the 13 feasible small patterns. -/
theorem anchor_rigidity_patterns (N q : ℕ) (g : ℕ → ℝ) (hq : q.Prime) (hqN : N < q * q) (hqy : q < (N + 3) / 4) (hP : ∀ n, 1 ≤ n → n ≤ N → 0 ≤ g n) (hW : ∀ m, (N + 3) / 4 ≤ m → m ≤ N → ∑ e ∈ Nat.divisors m, g e = Real.log m) (hsupp : ∀ n, 1 ≤ n → n ≤ N → ¬ q ∣ n → g n = ArithmeticFunction.vonMangoldt n) : (∀ n, 1 ≤ n → n ≤ N → g n = ArithmeticFunction.vonMangoldt n) ∨ ((((N + 3) / 4 + q - 1) / q, N / q) ∈ [(2,4),(2,5),(3,8),(3,9),(3,10),(3,11),(5,16),(5,17),(6,20),(9,32),(9,33),(9,34),(9,35)]) := by
  obtain ⟨ha2, -⟩ := DesertTargetAudit.V282.anchor_ab N q hq hqy
  obtain ⟨hlo, hhi⟩ := DesertTargetAudit.V282.pattern_bound N q hq.pos
  by_cases ha : 10 ≤ ((N + 3) / 4 + q - 1) / q
  · exact Or.inl (anchor_rigidity N q g hq hqN hqy ha hP hW hsupp)
  · have ha9 : ((N + 3) / 4 + q - 1) / q ≤ 9 := by
      generalize ((N + 3) / 4 + q - 1) / q = a at ha ⊢
      omega
    by_cases hF : DesertTargetAudit.V281.CoverFeasible (((N + 3) / 4 + q - 1) / q) (N / q)
    · exact Or.inr ((DesertTargetAudit.V281.small_patterns _ _ ha2 ha9 hlo hhi).1 hF)
    · exact Or.inl (DesertTargetAudit.V282.rigidity_of_infeasible N q g hq hqN hqy hP hW hsupp
        (fun h => hF ((coverFeasible_iff _ _).2 h)))

end DesertTargetAudit.V281C
