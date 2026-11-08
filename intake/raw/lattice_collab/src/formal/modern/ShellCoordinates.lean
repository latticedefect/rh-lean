import ShellEnvelope
import EnvelopePolynomial
import SignedCoefficient

/-! The complete ordered shell pairs in their literal stored integer coordinates.
The real realization is raw `castZ`, so the shell dilation is `12 * sqrt n`.
The matching subtype retains every ordered pair and the exact V158 predicate. -/
noncomputable section
namespace DesertOctavian.V169

open scoped BigOperators
open Classical

/-- Every ordered pair in the actual shell, without quotienting or representatives. -/
abbrev ShellPair (n : ℕ) := ShellIndex n × ShellIndex n

def rawShellPair (n : ℕ) (p : ShellPair n) : V164.PairR :=
  (castZ p.1.val, castZ p.2.val)

def integerShellCoordinates (n : ℕ) (p : ShellPair n) : V164.PairCoord → ℤ :=
  Sum.elim p.1.val p.2.val

theorem rawShellPair_coordinates (n : ℕ) (p : ShellPair n) (c : V164.PairCoord) :
    V164.pairCoordinates (rawShellPair n p) c = (integerShellCoordinates n p c : ℝ) := by
  cases c <;> rfl

theorem rawShellPair_injective (n : ℕ) : Function.Injective (rawShellPair n) := by
  intro p q h
  apply Prod.ext
  · apply Subtype.ext
    funext r
    exact Int.cast_injective (congrFun (congrArg Prod.fst h) r)
  · apply Subtype.ext
    funext r
    exact Int.cast_injective (congrFun (congrArg Prod.snd h) r)

/-- Every original raw coordinate obeys the literal V164 shell dilation bound. -/
theorem integerShellCoordinates_bound (n : ℕ) (hn : 1 ≤ n)
    (p : ShellPair n) (c : V164.PairCoord) :
    |(integerShellCoordinates n p c : ℝ)| ≤ 12 * Real.sqrt (n : ℝ) := by
  have hscale : 0 ≤ 12 * Real.sqrt (n : ℝ) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hbound (i : ShellIndex n) (r : Fin 8) :
      |(i.val r : ℝ)| ≤ 12 * Real.sqrt (n : ℝ) := by
    change |castZ i.val r| ≤ _
    rw [← V164.dilate_shellUnitVec n hn i]
    change |(12 * Real.sqrt (n : ℝ)) * V162.shellUnitVec n i r| ≤ _
    rw [abs_mul, abs_of_nonneg hscale]
    exact mul_le_of_le_one_right hscale (abs_le.mpr
      (V164.unit_coordinate_bounds _ (V162.shellUnitVec_norm n hn i) r))
  cases c with
  | inl r => exact hbound p.1 r
  | inr r => exact hbound p.2 r

/-- The exact V158 matching predicate on the full ordered shell-pair type. -/
abbrev MatchingPairs (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) :=
  {p : ShellPair n // V158.outerProfileMatch n hn m hm b p.1 p.2}

/-- The double indicator sum is precisely the cardinal of all matching pairs. -/
theorem outerCount_eq_card (n : ℕ) (hn : 1 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (b : ShellIndex m) :
    V158.outerCount n hn m hm b = (Fintype.card (MatchingPairs n hn m hm b) : ℝ) := by
  rw [V158.outerCount, ← Fintype.sum_prod_type (fun p : ShellPair n =>
    if V158.outerProfileMatch n hn m hm b p.1 p.2 then (1 : ℝ) else 0)]
  simp only [MatchingPairs, Fintype.card_subtype, Finset.sum_boole]

end DesertOctavian.V169
