import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# PORT: names that openai/math's pin (Mathlib d13f23b7) has and this repository's (0df444a) lacks, for files outside the
module system (plain `import`), and kept apart from `OAI.PortShim` so the modules already built on that shim stay fresh

Each is stated as at their pin, with their proof when it compiles here; no lemma of our pin has the statement (`exact?`).
-/

open MeasureTheory InnerProductSpace RealInnerProductSpace

-- PORT: their `MeasureTheory.charFun_map_eq_charFun_map_inner_one` (Mathlib d13f23b7,
-- `MeasureTheory/Measure/CharacteristicFunction/Basic.lean:201`), statement and proof as there.
lemma MeasureTheory.charFun_map_eq_charFun_map_inner_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {Y : α → E}
    (hY : AEMeasurable Y μ) (t : E) :
    charFun (μ.map Y) t = charFun (μ.map (⟪Y ·, t⟫)) (1 : ℝ) := by
  rw [charFun_apply, charFun_apply_real, integral_map, integral_map]
  · simp
  all_goals fun_prop

-- PORT: their `Measurable.of_eval` (Mathlib d13f23b7, `MeasureTheory/MeasurableSpace/Constructions.lean:596`, the
-- 2026-08-20 rename of `measurable_pi_lambda`); ours is `measurable_pi_lambda` with `f` explicit.
@[fun_prop]
theorem Measurable.of_eval {δ α : Type*} {X : δ → Type*} [MeasurableSpace α] [∀ a, MeasurableSpace (X a)]
    {f : α → ∀ a, X a} (hf : ∀ a, Measurable fun c => f c a) : Measurable f :=
  measurable_pi_lambda f hf

-- PORT: their `Finset.sum_sq_eq_zero_iff` (Mathlib d13f23b7, `Algebra/Order/BigOperators/Ring/Finset.lean:92`, in the
-- `StrictOrderedRing` section), statement and proof as there; no lemma of our pin has the statement (`exact?`).
theorem Finset.sum_sq_eq_zero_iff {ι R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
    {f : ι → R} {s : Finset ι} : ∑ i ∈ s, f i ^ 2 = 0 ↔ ∀ i ∈ s, f i = 0 := by
  grind [sq_nonneg, Finset.sum_eq_zero_iff_of_nonneg, pow_eq_zero_iff]
