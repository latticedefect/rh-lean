import Mathlib
import P2M.Util
import Vendor.P2M.Sol.S_WeilStepanov_weil_stepanov

namespace WeilStepanov

open Polynomial in
theorem weil_stepanov {F : Type*} [Field F] [Fintype F] (f : Polynomial F)
    (hqodd : Odd (Fintype.card F)) (hm : 1 ≤ f.natDegree) (hf0 : f.coeff 0 ≠ 0)
    (hns : ¬ ∃ g : (AlgebraicClosure F)[X],
      f.map (algebraMap F (AlgebraicClosure F)) = g ^ 2)
    (hq : 16 * f.natDegree ^ 2 ≤ Fintype.card F) :
    |(Nat.card {p : F × F // p.2 ^ 2 = f.eval p.1} : ℤ) - Fintype.card F|
      ≤ 8 * f.natDegree * (Nat.sqrt (Fintype.card F) + 1) := by p2m_exact_reverting @_root_.P2MW.S_WeilStepanov_weil_stepanov.solution

end WeilStepanov
