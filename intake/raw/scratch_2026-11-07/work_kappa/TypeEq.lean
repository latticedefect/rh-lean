import bridge_port.ArgumentPrinciple
import Definitions.Def_RH_ArgumentPrinciple_Rect
import Theorems.Thm_RH_ArgumentPrinciple_finite_zeros_rect
import Theorems.Thm_RH_ArgumentPrinciple_openRect_eq
import Theorems.Thm_RH_ArgumentPrinciple_two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire
import Theorems.Thm_RH_ArgumentPrinciple_rectIntegral_mul_logDeriv_entire
-- each: bridge_port statement = sealed statement, by `rfl` (definitional unfolding of rect/openRect/bdry/rectIntegral)
example : (type_of% @RH.Bridge.ArgumentPrinciple.finite_zeros_rect) = (type_of% @RH.ArgumentPrinciple.finite_zeros_rect) := rfl
example : (type_of% @RH.Bridge.ArgumentPrinciple.openRect_eq) = (type_of% @RH.ArgumentPrinciple.openRect_eq) := rfl
example : (type_of% @RH.Bridge.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire) = (type_of% @RH.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire) := rfl
example : (type_of% @RH.Bridge.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire) = (type_of% @RH.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire) := rfl
