/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellFinite167Core

namespace RHClose.HomShellFinite167

open RHClose.HomShellData167

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem certificate_homShell_card_eq_brandt_row_10 :
    ∀ j, ((homShell (10 : ClassIndex) j).card : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights j *
        ClassicalRH.BrandtData.B167 (10 : ClassIndex) j :=
  of_decide_eq_true rfl

end RHClose.HomShellFinite167
