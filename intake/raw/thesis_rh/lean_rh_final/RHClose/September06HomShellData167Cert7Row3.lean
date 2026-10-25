/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row3

namespace RHClose.HomShellData167

open Matrix

theorem certificate_coordinateBound_tight_row_3 :
    ∀ j k, 4 * scaledInverseRow3 j k k <
      167 * (coordinateBoundRow3 j k + 1) ^ 2 :=
  of_decide_eq_true rfl

end RHClose.HomShellData167
