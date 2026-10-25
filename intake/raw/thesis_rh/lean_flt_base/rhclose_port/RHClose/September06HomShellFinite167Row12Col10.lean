import RHClose.September06HomShellFinite167Core

namespace RHClose.HomShellFinite167

open RHClose.HomShellData167

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem certificate_homShell_card_eq_brandt_row_12_col_10 :
    ((homShell (12 : ClassIndex) (10 : ClassIndex)).card : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights (10 : ClassIndex) *
        ClassicalRH.BrandtData.B167 (12 : ClassIndex) (10 : ClassIndex) :=
  of_decide_eq_true rfl

end RHClose.HomShellFinite167
