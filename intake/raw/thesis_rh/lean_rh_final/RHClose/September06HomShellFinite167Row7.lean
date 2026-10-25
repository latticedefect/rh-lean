/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellFinite167Row7Col0
import RHClose.September06HomShellFinite167Row7Col1
import RHClose.September06HomShellFinite167Row7Col2
import RHClose.September06HomShellFinite167Row7Col3
import RHClose.September06HomShellFinite167Row7Col4
import RHClose.September06HomShellFinite167Row7Col5
import RHClose.September06HomShellFinite167Row7Col6
import RHClose.September06HomShellFinite167Row7Col7
import RHClose.September06HomShellFinite167Row7Col8
import RHClose.September06HomShellFinite167Row7Col9
import RHClose.September06HomShellFinite167Row7Col10
import RHClose.September06HomShellFinite167Row7Col11
import RHClose.September06HomShellFinite167Row7Col12
import RHClose.September06HomShellFinite167Row7Col13
import RHClose.September06HomShellFinite167Row7Col14
import Mathlib.Tactic.FinCases

namespace RHClose.HomShellFinite167

open RHClose.HomShellData167

theorem certificate_homShell_card_eq_brandt_row_7 :
    ∀ j, ((homShell (7 : ClassIndex) j).card : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights j *
        ClassicalRH.BrandtData.B167 (7 : ClassIndex) j := by
  intro j
  fin_cases j
  exact certificate_homShell_card_eq_brandt_row_7_col_0
  exact certificate_homShell_card_eq_brandt_row_7_col_1
  exact certificate_homShell_card_eq_brandt_row_7_col_2
  exact certificate_homShell_card_eq_brandt_row_7_col_3
  exact certificate_homShell_card_eq_brandt_row_7_col_4
  exact certificate_homShell_card_eq_brandt_row_7_col_5
  exact certificate_homShell_card_eq_brandt_row_7_col_6
  exact certificate_homShell_card_eq_brandt_row_7_col_7
  exact certificate_homShell_card_eq_brandt_row_7_col_8
  exact certificate_homShell_card_eq_brandt_row_7_col_9
  exact certificate_homShell_card_eq_brandt_row_7_col_10
  exact certificate_homShell_card_eq_brandt_row_7_col_11
  exact certificate_homShell_card_eq_brandt_row_7_col_12
  exact certificate_homShell_card_eq_brandt_row_7_col_13
  exact certificate_homShell_card_eq_brandt_row_7_col_14

end RHClose.HomShellFinite167
