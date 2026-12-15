-- PORT: from the math.inc Sphere-Packing-Lean corpus, thesis copy `intake/raw/thesis_rh/lean_rh_final/SpherePacking/ForMathlib/ENNReal.lean`
-- (Lean v4.28.0 there, v4.33.1 / Mathlib 0df444a here). Tom, 2026-12-14: "copy it from sphere packing".
-- PORT: every `-- PORT:` line below marks a change from that file; nothing else differs.
-- PORT: `module` dropped (the tree's Vendor files are not on the module system)
import Mathlib.Data.ENNReal.Basic  -- PORT: was `public import Mathlib.Data.ENNReal.Basic`
import Mathlib.Data.ENNReal.Inv
import Mathlib.Algebra.GroupWithZero.Units.Basic

namespace SPPort  -- PORT: every name of this file is under `SPPort` (no clash with Mathlib or the tree)

/-!
# ENNReal

This file provides `ENNReal.div_div_div_cancel_left`.
-/

open ENNReal in  -- PORT: their namespace `ENNReal` is `SPPort.ENNReal` here; open the root one for the body
/-- Cancel a common numerator in a ratio of `ENNReal` divisions.

If `a` is nonzero and finite, and `c` is finite, then `(a / b) / (a / c) = c / b`.
-/
theorem ENNReal.div_div_div_cancel_left {a b c : ENNReal} (ha : a ≠ 0) (ha' : a ≠ ⊤)  -- PORT: dropped `public` (module visibility)
    (hc : c ≠ ⊤) :
    (a / b) / (a / c) = c / b := by
  by_cases hb : b = 0
  · simp [ha, hb, div_zero, top_div, div_eq_top, hc, ha']
    split_ifs with hct
    · simp [hct]
    · simp [eq_comm, div_eq_top, hct]
  · rw [← toReal_eq_toReal_iff', toReal_div, toReal_div, toReal_div, toReal_div]
    · rw [div_div_div_cancel_left']
      rw [ne_eq, toReal_eq_zero_iff, not_or]
      tauto
    · simp [*, ne_eq, div_eq_top]
    · simp [*, ne_eq, div_eq_top]

end SPPort  -- PORT: see the namespace line
