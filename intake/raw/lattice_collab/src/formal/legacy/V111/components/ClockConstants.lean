import Mathlib

/- Exact constant arithmetic. The shell enumeration, window-integral formula
and modular operator estimate are separate reviewed inputs, not assumptions
hidden in these numerical equalities. -/
namespace DesertClockConstants

theorem mean_square_constant :
    (61478 : ℚ) / 362880 ^ 2 = 30739 / 65840947200 := by norm_num

theorem mean_constant : (2 : ℚ) / 362880 = 1 / 181440 := by norm_num

theorem window_constant :
    ((22912331525 : ℚ) / 9865003008) / 9949664 ≤
      (30739 / 65840947200) / 2 := by norm_num

theorem shell_bound_constant :
    ((347630559705698024 : ℚ) / 205146604097905) ^ 2 < 219 ^ 2 * 60 := by
  norm_num

end DesertClockConstants

#print axioms DesertClockConstants.mean_square_constant
#print axioms DesertClockConstants.mean_constant
#print axioms DesertClockConstants.window_constant
#print axioms DesertClockConstants.shell_bound_constant
