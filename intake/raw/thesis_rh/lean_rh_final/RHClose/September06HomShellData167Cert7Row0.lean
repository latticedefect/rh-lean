/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row0

namespace RHClose.HomShellData167

open Matrix

theorem certificate_coordinateBound_tight_row_0 :
    ∀ j k, 4 * scaledInverseRow0 j k k <
      167 * (coordinateBoundRow0 j k + 1) ^ 2 :=
  of_decide_eq_true rfl

end RHClose.HomShellData167
