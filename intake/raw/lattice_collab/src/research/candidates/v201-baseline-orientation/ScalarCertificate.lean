import CountEvaluation

namespace DesertOctavian.V201

/-- Exact kernel evaluation of the proved complete-shell filter recursion. -/
theorem scalarCount_three : scalarCount 3 = 584 := by
  rw [scalarCount_eval]
  decide +kernel

end DesertOctavian.V201
