import Vendor.P2M.Definitions.Def_ConnesGreen_canonical_model
import Vendor.P2M.Definitions.Def_Zeta23_ExplicitFormula -- PORT: Zeta23.EF.gammaBracket is declared there (below, this file declared the same constant)
open Complex MeasureTheory ConnesRZ ConnesRZFrontier
open scoped BigOperators InnerProductSpace lp ENNReal Classical ComplexOrder Topology
noncomputable section
namespace WeilDefect
/-- Prime powers active under the compact-window support inequality log n < 2c. -/
def activePrimePowers (c : ℝ) : Set ℕ :=
  {n | IsPrimePow n ∧ Real.log (n : ℝ) < 2 * c}

/--
WD-T34 arithmetic core: for every fixed real support radius, only finitely many
natural prime powers satisfy the strict compact-window inequality log n < 2c.
-/
theorem wd_t34_active_prime_powers_finite (c : ℝ) :
    (activePrimePowers c).Finite := by
  obtain ⟨N : ℕ, hN⟩ := exists_nat_gt (Real.exp (2 * c))
  refine (Set.finite_Iio N).subset ?_
  intro n hn
  rcases hn with ⟨hnpp, hnlog⟩
  have hnNat : 0 < n := lt_of_lt_of_le Nat.zero_lt_two hnpp.two_le
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hnNat
  have hnexp : (n : ℝ) < Real.exp (2 * c) :=
    (Real.log_lt_iff_lt_exp hnpos).mp hnlog
  have hnNreal : (n : ℝ) < (N : ℝ) := lt_trans hnexp hN
  exact_mod_cast hnNreal


/-- Finite set of active prime powers at support radius c. -/
noncomputable def activePrimePowerFinset (c : ℝ) : Finset ℕ :=
  (wd_t34_active_prime_powers_finite c).toFinset

@[simp]
theorem mem_activePrimePowerFinset
    (c : ℝ) (n : ℕ) :
    n ∈ activePrimePowerFinset c ↔
      IsPrimePow n ∧ Real.log (n : ℝ) < 2 * c := by
  simp [activePrimePowerFinset, activePrimePowers]


end WeilDefect
namespace ConnesRZArithmetic
def explicitPrimeSummand (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (g (Real.log n) + g (-Real.log n))
end ConnesRZArithmetic
-- PORT: the definition `Zeta23.EF.gammaBracket (r : ℝ) : ℝ := (Complex.digamma (1 / 4 + I * r / 2)).re - Real.log Real.pi` is removed; the same constant (with `π` for `Real.pi`) is declared in Def_Zeta23_ExplicitFormula, which the importers of both modules import
namespace ConnesGreen
open WeilDefect
def activePrimeWeight (T : ℝ) : ℝ :=
  ∑ n ∈ activePrimePowerFinset T, ArithmeticFunction.vonMangoldt n / Real.sqrt n

def physicalTestEnergy (g : ℝ → ℂ) : ℝ :=
  (∫ x : ℝ, ‖iteratedDeriv 1 g x‖ ^ 2) + (1 / 4 : ℝ) * (∫ x : ℝ, ‖g x‖ ^ 2)
end ConnesGreen
