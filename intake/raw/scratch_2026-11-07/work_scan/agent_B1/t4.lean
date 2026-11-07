import Scan.plans_2026_11_03.fill.FillM8
import Theorems.Thm_RH_Thesis_Ramanujan167_brandt167_row_sum
open RH.Thesis.Ramanujan167 RH.Plans.FillM8
#eval (List.ofFn c167.mass)
#eval (List.ofFn (fun i : Fin 15 => mass167 i))
#eval (List.ofFn (fun i : Fin 15 => (List.ofFn (fun j : Fin 15 => c167.B i j))))
