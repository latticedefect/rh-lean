import Plans.Nov07.RungMap
import Theorems.Thm_ne_of_xi_ne
open RH.Thesis RH.Thesis.Xi
example : @RH.RungRoute.sub_xiZero_ne_zero = @ne_of_xi_ne := rfl
example {s : ℂ} (hs : xi s ≠ 0) (u : XiZeros) : s - u.val ≠ 0 := ne_of_xi_ne hs u
