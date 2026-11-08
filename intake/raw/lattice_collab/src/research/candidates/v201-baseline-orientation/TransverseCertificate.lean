import CountEvaluation

namespace DesertOctavian.V201

/-- Exact kernel evaluation of the proved complete-shell filter recursion. -/
theorem transverseCount_two : transverseCount 2 = 252 := by
  rw [transverseCount_eval]
  decide +kernel

end DesertOctavian.V201
