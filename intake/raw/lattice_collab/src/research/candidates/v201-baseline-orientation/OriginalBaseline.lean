import BaselineComparison
import TransverseCertificate
import ScalarCertificate

namespace DesertOctavian.V201

/-- Rigorous one-sided finite-shell bounds orient the original baseline. -/
theorem actual_c_id_le_neg_five_div_168 : V159.c_id ≤ -(5/168 : ℝ) := by
  apply le_trans c_id_le_count_bound
  have h := congrArg₂ (fun a b : ℕ => (a : ℝ)/6720-(b : ℝ)/2160)
    scalarCount_three transverseCount_two
  exact le_of_eq (h.trans (by norm_num))

/-- The unchanged actual preserving-profile baseline is strictly negative. -/
theorem actual_c_id_neg : V159.c_id < 0 :=
  lt_of_le_of_lt actual_c_id_le_neg_five_div_168 (by norm_num)

end DesertOctavian.V201
