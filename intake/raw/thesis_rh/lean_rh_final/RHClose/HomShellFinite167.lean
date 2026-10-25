/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellFinite167Row0
import RHClose.September06HomShellFinite167Row1
import RHClose.September06HomShellFinite167Row2
import RHClose.September06HomShellFinite167Row3
import RHClose.September06HomShellFinite167Row4
import RHClose.September06HomShellFinite167Row5
import RHClose.September06HomShellFinite167Row6
import RHClose.September06HomShellFinite167Row7
import RHClose.September06HomShellFinite167Row8
import RHClose.September06HomShellFinite167Row9
import RHClose.September06HomShellFinite167Row10
import RHClose.September06HomShellFinite167Row11
import RHClose.September06HomShellFinite167Row12
import RHClose.September06HomShellFinite167Row13
import RHClose.September06HomShellFinite167Row14
import Mathlib.Tactic.FinCases

/-!
# Complete finite degree-two Hom shells at p = 167

The complete-shell proof is in `September06HomShellFinite167Core`; this module
assembles the independently kernel-checked cardinality rows.
-/

namespace RHClose.HomShellFinite167

open RHClose.HomShellData167

/--
The independently generated degree-two shell cardinalities recover the active
Brandt matrix with the Eichler target weight `2 w_j`.
-/
theorem homShell_card_eq_brandt :
    ∀ i j, ((homShell i j).card : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights j *
        ClassicalRH.BrandtData.B167 i j := by
  intro i
  fin_cases i
  exact certificate_homShell_card_eq_brandt_row_0
  exact certificate_homShell_card_eq_brandt_row_1
  exact certificate_homShell_card_eq_brandt_row_2
  exact certificate_homShell_card_eq_brandt_row_3
  exact certificate_homShell_card_eq_brandt_row_4
  exact certificate_homShell_card_eq_brandt_row_5
  exact certificate_homShell_card_eq_brandt_row_6
  exact certificate_homShell_card_eq_brandt_row_7
  exact certificate_homShell_card_eq_brandt_row_8
  exact certificate_homShell_card_eq_brandt_row_9
  exact certificate_homShell_card_eq_brandt_row_10
  exact certificate_homShell_card_eq_brandt_row_11
  exact certificate_homShell_card_eq_brandt_row_12
  exact certificate_homShell_card_eq_brandt_row_13
  exact certificate_homShell_card_eq_brandt_row_14

end RHClose.HomShellFinite167
