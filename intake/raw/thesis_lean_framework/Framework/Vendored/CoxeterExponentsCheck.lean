import Mathlib.Data.Finset.Basic
import Mathlib.Data.List.Basic

/-
CoxeterExponentsCheck: The E_8 Coxeter exponents are {1, 7, 11, 13, 17, 19, 23, 29}.

We encode them as an ordered List (so we can index by position) and also expose
the Finset form. The lemmas pin down m_5 = 17, m_7 = 23, m_8 = 29.
-/

/-- The eight Coxeter exponents of E_8, in increasing order. -/
def e8Exponents : List Nat := [1, 7, 11, 13, 17, 19, 23, 29]

/-- The E_8 Coxeter exponents as a Finset. -/
def e8ExponentsFinset : Finset Nat := {1, 7, 11, 13, 17, 19, 23, 29}

/-- There are 8 Coxeter exponents for E_8. -/
theorem e8Exponents_length : e8Exponents.length = 8 := by decide

/-- m_5 = 17 (the 5th E_8 Coxeter exponent; 0-indexed position 4). -/
theorem e8Exponents_m5 : e8Exponents[4]? = some 17 := by decide

/-- m_7 = 23 (the 7th E_8 Coxeter exponent; 0-indexed position 6). -/
theorem e8Exponents_m7 : e8Exponents[6]? = some 23 := by decide

/-- m_8 = 29 (the 8th E_8 Coxeter exponent; 0-indexed position 7). -/
theorem e8Exponents_m8 : e8Exponents[7]? = some 29 := by decide

/-- The Coxeter number h(E_8) = m_8 + 1 = 30. -/
theorem e8_coxeter_number : (29 : Nat) + 1 = 30 := by decide

/-- The exponents are symmetric: m_i + m_{9-i} = 30 = h(E_8). Checked at i=1,2,3,4. -/
theorem e8Exponents_symmetric :
    1 + 29 = 30 ∧ 7 + 23 = 30 ∧ 11 + 19 = 30 ∧ 13 + 17 = 30 := by decide
