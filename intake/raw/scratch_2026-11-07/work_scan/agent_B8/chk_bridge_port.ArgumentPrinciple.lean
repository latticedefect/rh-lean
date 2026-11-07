import bridge_port.ArgumentPrinciple
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_add
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_add
import Theorems.Thm_RH_ArgumentPrinciple_exists_factor_of_finite_divisor
import Solutions.S_RH_ArgumentPrinciple_exists_factor_of_finite_divisor
import Solutions.S_RH_ArgumentPrinciple_openRect_eq
import Theorems.Thm_RH_ArgumentPrinciple_openRect_eq
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_of_isCompact
import Solutions.S_RH_ArgumentPrinciple_finite_zeros_of_isCompact
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire
import Solutions.S_RH_ArgumentPrinciple_openRect_subset_rect
import Theorems.Thm_RH_ArgumentPrinciple_openRect_subset_rect
import Solutions.S_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_inv_sub
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_inv_sub
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_const_mul
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_const_mul
import Theorems.Thm_RH_ArgumentPrinciple_left_mem_bdry
import Solutions.S_RH_ArgumentPrinciple_left_mem_bdry
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_congr
import Solutions.S_RH_ArgumentPrinciple_rectIntegral_congr
import Solutions.S_RH_ArgumentPrinciple_divisor_ne_zero_of_zero
import Theorems.Thm_RH_ArgumentPrinciple_divisor_ne_zero_of_zero
import Solutions.S_RH_ArgumentPrinciple_top_mem_bdry
import Theorems.Thm_RH_ArgumentPrinciple_top_mem_bdry
import Theorems.Thm_RH_ArgumentPrinciple_right_mem_bdry
import Solutions.S_RH_ArgumentPrinciple_right_mem_bdry
import Solutions.S_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Solutions.S_RH_ArgumentPrinciple_bot_mem_bdry
import Theorems.Thm_RH_ArgumentPrinciple_bot_mem_bdry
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
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_add `RH.ArgumentPrinciple.rectIntegral_add
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_add `P2MW.S_RH_ArgumentPrinciple_rectIntegral_add.solution
  chk `RH.Bridge.ArgumentPrinciple.exists_factor_of_finite_divisor `RH.ArgumentPrinciple.exists_factor_of_finite_divisor
  chk `RH.Bridge.ArgumentPrinciple.exists_factor_of_finite_divisor `P2MW.S_RH_ArgumentPrinciple_exists_factor_of_finite_divisor.solution
  chk `RH.Bridge.ArgumentPrinciple.openRect_eq `P2MW.S_RH_ArgumentPrinciple_openRect_eq.solution
  chk `RH.Bridge.ArgumentPrinciple.openRect_eq `RH.ArgumentPrinciple.openRect_eq
  chk `RH.Bridge.ArgumentPrinciple.finite_zeros_of_isCompact `RH.ArgumentPrinciple.finite_zeros_of_isCompact
  chk `RH.Bridge.ArgumentPrinciple.finite_zeros_of_isCompact `P2MW.S_RH_ArgumentPrinciple_finite_zeros_of_isCompact.solution
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_mul_inv_sub `RH.ArgumentPrinciple.rectIntegral_mul_inv_sub
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_mul_inv_sub `P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_inv_sub.solution
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire `P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire.solution
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire `RH.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire
  chk `RH.Bridge.ArgumentPrinciple.openRect_subset_rect `P2MW.S_RH_ArgumentPrinciple_openRect_subset_rect.solution
  chk `RH.Bridge.ArgumentPrinciple.openRect_subset_rect `RH.ArgumentPrinciple.openRect_subset_rect
  chk `RH.Bridge.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire `P2MW.S_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire.solution
  chk `RH.Bridge.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire `RH.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_inv_sub `P2MW.S_RH_ArgumentPrinciple_rectIntegral_inv_sub.solution
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_inv_sub `RH.ArgumentPrinciple.rectIntegral_inv_sub
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor `RH.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor `P2MW.S_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_of_factor.solution
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_const_mul `P2MW.S_RH_ArgumentPrinciple_rectIntegral_const_mul.solution
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_const_mul `RH.ArgumentPrinciple.rectIntegral_const_mul
  chk `RH.Bridge.ArgumentPrinciple.left_mem_bdry `RH.ArgumentPrinciple.left_mem_bdry
  chk `RH.Bridge.ArgumentPrinciple.left_mem_bdry `P2MW.S_RH_ArgumentPrinciple_left_mem_bdry.solution
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_congr `RH.ArgumentPrinciple.rectIntegral_congr
  chk `RH.Bridge.ArgumentPrinciple.rectIntegral_congr `P2MW.S_RH_ArgumentPrinciple_rectIntegral_congr.solution
  chk `RH.Bridge.ArgumentPrinciple.divisor_ne_zero_of_zero `P2MW.S_RH_ArgumentPrinciple_divisor_ne_zero_of_zero.solution
  chk `RH.Bridge.ArgumentPrinciple.divisor_ne_zero_of_zero `RH.ArgumentPrinciple.divisor_ne_zero_of_zero
  chk `RH.Bridge.ArgumentPrinciple.top_mem_bdry `P2MW.S_RH_ArgumentPrinciple_top_mem_bdry.solution
  chk `RH.Bridge.ArgumentPrinciple.top_mem_bdry `RH.ArgumentPrinciple.top_mem_bdry
  chk `RH.Bridge.ArgumentPrinciple.right_mem_bdry `RH.ArgumentPrinciple.right_mem_bdry
  chk `RH.Bridge.ArgumentPrinciple.right_mem_bdry `P2MW.S_RH_ArgumentPrinciple_right_mem_bdry.solution
  chk `RH.Bridge.ArgumentPrinciple.finite_zeros_rect `P2MW.S_RH_ArgumentPrinciple_finite_zeros_rect.solution
  chk `RH.Bridge.ArgumentPrinciple.finite_zeros_rect `RH.ArgumentPrinciple.finite_zeros_rect
  chk `RH.Bridge.ArgumentPrinciple.bot_mem_bdry `P2MW.S_RH_ArgumentPrinciple_bot_mem_bdry.solution
  chk `RH.Bridge.ArgumentPrinciple.bot_mem_bdry `RH.ArgumentPrinciple.bot_mem_bdry
