import Scan.plans_2026_10_31.golden_icosian.GoldenSplit
import Theorems.Thm_RH_Golden_chi5_two
import Theorems.Thm_RH_Golden_chi5_ne_one
import Vendor.Nov02.DLadderFour
example : type_of% GoldenIcosian.chi5_two := RH.Golden.chi5_two
example : GoldenIcosian.chi5 = RH.Golden.chi5 := rfl
example : type_of% @GoldenIcosian.two_ne_zero_zmod := @RH.DLadder.Four.two_ne_zero_zmod
