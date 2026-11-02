import Mathlib

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

set_option autoImplicit false

theorem Multiset.filter_ne_zero_eq_of_forall_prod_one_sub_pow_eq
    (s t : Multiset ℂ) (c : ℝ) (hc : 1 < c) (ht : ∀ z ∈ t, ‖z‖ = c)
    (h : ∀ n : ℕ, 0 < n →
      (s.map fun z => 1 - z ^ n).prod = (t.map fun z => 1 - z ^ n).prod) :
    s.filter (fun z => z ≠ 0) = t := by sorry
