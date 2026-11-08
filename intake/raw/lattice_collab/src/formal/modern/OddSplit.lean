import NormRepresentatives
import ShellFrame

/-! Disjoint concatenation of complete odd four-square levels into the literal
eight-square carrier. Every sign, ordering and zero coordinate is retained. -/
noncomputable section
namespace DesertOctavian.V174
open Classical
open scoped BigOperators

/-- The full dependent disjoint union; the split index is retained. -/
def OddSplit (n : ℕ) :=
  Σ k : Fin n, V173.FourSquareLevel (2 * k.val + 1) ×
    V173.FourSquareLevel (2 * (n - 1 - k.val) + 1)

theorem oddSplit_levels_add (n : ℕ) (k : Fin n) :
    (2 * k.val + 1) + (2 * (n - 1 - k.val) + 1) = 2 * n := by
  have hk := k.isLt
  omega

/-- Concatenation preserves both complete ordered signed four-tuples. -/
def oddSplitVector {n : ℕ} (x : OddSplit n) : VecZ :=
  ![x.2.1.val 0, x.2.1.val 1, x.2.1.val 2, x.2.1.val 3,
    x.2.2.val 0, x.2.2.val 1, x.2.2.val 2, x.2.2.val 3]

theorem oddSplitVector_norm {n : ℕ} (x : OddSplit n) :
    (∑ i : Fin 8, oddSplitVector x i ^ 2) = 2 * (n : ℤ) := by
  have hl := x.2.1.property
  have hr := x.2.2.property
  have hs : ((2 * x.1.val + 1 : ℕ) : ℤ) +
      ((2 * (n - 1 - x.1.val) + 1 : ℕ) : ℤ) = 2 * (n : ℤ) := by
    exact_mod_cast oddSplit_levels_add n x.1
  simp only [Fin.sum_univ_four] at hl hr
  simp [oddSplitVector, Fin.sum_univ_eight]
  linarith

/-- The first four coordinates determine the split by their squared norm;
after that both input tuples are recovered coordinate by coordinate. -/
theorem oddSplitVector_injective (n : ℕ) :
    Function.Injective (oddSplitVector (n := n)) := by
  rintro ⟨k, a, b⟩ ⟨l, c, d⟩ h
  have hac : a.val = c.val := by
    funext i
    fin_cases i
    all_goals
      first
      | exact congrFun h 0
      | exact congrFun h 1
      | exact congrFun h 2
      | exact congrFun h 3
  have hbd : b.val = d.val := by
    funext i
    fin_cases i
    all_goals
      first
      | exact congrFun h 4
      | exact congrFun h 5
      | exact congrFun h 6
      | exact congrFun h 7
  have hn : ((2 * k.val + 1 : ℕ) : ℤ) = ((2 * l.val + 1 : ℕ) : ℤ) := by
    rw [← a.property, ← c.property, hac]
  have hkn : 2 * k.val + 1 = 2 * l.val + 1 := by exact_mod_cast hn
  have hkl : k = l := Fin.ext (by omega)
  cases hkl
  have ha : a = c := Subtype.ext hac
  have hb : b = d := Subtype.ext hbd
  cases ha
  cases hb
  rfl

/-- An actual injection, with no quotient, overlap premise or multiplicity factor. -/
def oddSplitEmbedding (n : ℕ) : OddSplit n ↪ V171.EightSquareShell n where
  toFun x := ⟨oddSplitVector x, oddSplitVector_norm x⟩
  inj' := fun _ _ h => oddSplitVector_injective n (congrArg Subtype.val h)

instance oddSplit_finite (n : ℕ) : Finite (OddSplit n) := by
  unfold OddSplit
  infer_instance

/-- Exact finite cardinality of the full disjoint union of products. -/
theorem oddSplit_card (n : ℕ) :
    Nat.card (OddSplit n) = ∑ k : Fin n,
      V173.fourSquareCount (2 * k.val + 1) *
        V173.fourSquareCount (2 * (n - 1 - k.val) + 1) := by
  simp [OddSplit, Nat.card_sigma, Nat.card_prod, V173.fourSquareCount]

theorem oddSplit_card_le_eightSquareCount (n : ℕ) :
    Nat.card (OddSplit n) ≤ V171.eightSquareCount n := by
  have hc := Nat.card_le_card_of_injective (oddSplitEmbedding n)
    (oddSplitEmbedding n).injective
  simpa [V171.eightSquareCount, Nat.card_eq_fintype_card] using hc

/-- The V173 positive-odd lower count applies to each disjoint split, including
all repeated factors. The empty `Fin 0` sum handles the zero level directly. -/
theorem oddSplitSum_le_eightSquareCount (n : ℕ) :
    (∑ k : Fin n, (2 * k.val + 1) * (2 * (n - 1 - k.val) + 1)) ≤
      V171.eightSquareCount n := by
  calc
    _ ≤ ∑ k : Fin n, V173.fourSquareCount (2 * k.val + 1) *
        V173.fourSquareCount (2 * (n - 1 - k.val) + 1) := by
      apply Finset.sum_le_sum
      intro k _
      apply Nat.mul_le_mul
      · apply V173.odd_le_fourSquareCount
        · omega
        · exact ⟨k.val, by omega⟩
      · apply V173.odd_le_fourSquareCount
        · omega
        · exact ⟨n - 1 - k.val, by omega⟩
    _ = Nat.card (OddSplit n) := (oddSplit_card n).symm
    _ ≤ V171.eightSquareCount n := oddSplit_card_le_eightSquareCount n

end DesertOctavian.V174
