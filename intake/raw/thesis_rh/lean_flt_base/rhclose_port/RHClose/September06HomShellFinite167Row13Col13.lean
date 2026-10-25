import RHClose.September06HomShellFinite167Core

namespace RHClose.HomShellFinite167

open RHClose.HomShellData167

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem certificate_homShell_card_eq_brandt_row_13_col_13 :
    ((homShell (13 : ClassIndex) (13 : ClassIndex)).card : ℤ) =
      2 * ClassicalRH.BrandtData.eichlerWeights (13 : ClassIndex) *
        ClassicalRH.BrandtData.B167 (13 : ClassIndex) (13 : ClassIndex) :=
  of_decide_eq_true rfl

end RHClose.HomShellFinite167
