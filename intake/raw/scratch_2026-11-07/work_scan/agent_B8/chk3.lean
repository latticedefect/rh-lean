import Door3Gas
import Scan.plans_2026_11_01.doors.door3.Gas_scratch
import Vendor.Nov01.NoGoXi
open Lean Meta
set_option maxHeartbeats 400000

def chk (a b : Name) : MetaM Unit := do
  let env ← getEnv
  match env.find? a, env.find? b with
  | some ca, some cb =>
    try
      let ta ← instantiateTypeLevelParams ca.toConstantVal (← mkFreshLevelMVars ca.levelParams.length)
      let tb ← instantiateTypeLevelParams cb.toConstantVal (← mkFreshLevelMVars cb.levelParams.length)
      let r ← withDefault (isDefEq ta tb)
      IO.println s!"CHK\t{a}\t{b}\t{if r then "DEFEQ" else "NO"}"
    catch e => IO.println s!"CHK\t{a}\t{b}\tERR {(← e.toMessageData.toString).take 80}"
  | none, _ => IO.println s!"CHK\t{a}\t{b}\tNOA"
  | _, none => IO.println s!"CHK\t{a}\t{b}\tNOB"


run_meta do
  chk `gauge_law `RH.Door3Gas.gauge_law
  chk `gauge_law_sharp `RH.Door3Gas.gauge_law_sharp
  chk `isingWeight_nonneg_le_one `RH.Door3Gas.isingWeight_nonneg_le_one
  chk `isingZ_empty_term `RH.Door3Gas.isingZ_empty_term
  chk `no_scalar_gauge `RH.Door3Gas.no_scalar_gauge
  chk `norm_isingZ_sub_one_le `RH.Door3Gas.norm_isingZ_sub_one_le
  chk `one_le_isingZ_of_nonneg `RH.Door3Gas.one_le_isingZ_of_nonneg
  chk `primeFugacity_real `RH.Door3Gas.primeFugacity_real
  chk `primonZ_real_ray `RH.Door3Gas.primonZ_real_ray
  chk `primonZ_real_ray' `RH.Door3Gas.primonZ_real_ray'
  chk `prod_one_add_le_exp `RH.Door3Gas.prod_one_add_le_exp
  chk `strip_mem_of_ge `RH.Door3Gas.strip_mem_of_ge
  chk `sum_fug_le `RH.Door3Gas.sum_fug_le
  chk `sum_fug_le' `RH.Door3Gas.sum_fug_le'
  chk `summable_Kgas `RH.Door3Gas.summable_Kgas
  chk `xi_unbounded `RH.Door3Gas.xi_unbounded
  chk `RH.Door3Gas.factorial_div_pow_tendsto `RH.ConnectLeeYang.factorial_div_pow_tendsto
  chk `RH.Door3Gas.zeta_nat_real `RH.ConnectLeeYang.zeta_nat_real
  chk `RH.Door3Gas.xi_even_ge `RH.ConnectLeeYang.xi_even_ge
  chk `RH.Door3Gas.gammaR_nat `RH.ConnectLeeYang.gammaR_nat
