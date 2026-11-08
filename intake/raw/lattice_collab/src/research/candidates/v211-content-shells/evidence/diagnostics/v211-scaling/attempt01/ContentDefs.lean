import ShellFrame

namespace DesertOctavian.V211

/-- At least one original lattice coefficient is a unit at p. -/
def PPrimitive (p : ℕ) (c : VecZ) : Prop := ∃ k, ¬ (p : ℤ) ∣ c k

/-- Every allowable removed square power, including the residual norm-one layer. -/
abbrev ContentExponent (e : ℕ) := Fin (e / 2 + 1)

/-- The disjoint collection of primitive residual shells, with no quotient. -/
def ContentIndex (p e : ℕ) :=
  Σ r : ContentExponent e,
    {d : V171.CoefficientShell (p ^ (e - 2 * r.val)) // PPrimitive p d.val}

end DesertOctavian.V211
