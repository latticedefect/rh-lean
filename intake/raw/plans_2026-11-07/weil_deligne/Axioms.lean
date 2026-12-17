import Vendor.Whole.Nov07.WeilDeligne.RamanujanFromDeligne
import Vendor.Whole.Nov07.WeilDeligne.RankinFromDeligne
import Vendor.Whole.Nov07.WeilDeligne.RamanujanFromPointCount
import Vendor.Whole.Nov07.WeilDeligne.ESWeilFromWeilKummer

/-! Axiom check for the modules of `plans_2026-11-07/weil_deligne` moved into the tree on 2026-12-16 (`Vendor/Whole/Nov07/WeilDeligne/RamanujanFromDeligne.lean`, `Vendor/Whole/Nov07/WeilDeligne/RankinFromDeligne.lean`, `Vendor/Whole/Nov07/WeilDeligne/RamanujanFromPointCount.lean`, `Vendor/Whole/Nov07/WeilDeligne/ESWeilFromWeilKummer.lean`).
Expected on every line: `[propext, Classical.choice, Quot.sound]` or a subset. -/

#print axioms test_ramanujan_of_power_sum_positivity
#print axioms test_ramanujan_of_rankin
#print axioms RHIntake.PointCount.test_ramanujan_of_pointCount
#print axioms RHIntake.WeilKummer.sum_map_pow_eq
#print axioms RHIntake.WeilKummer.test_ramanujan_of_weil_kummer
