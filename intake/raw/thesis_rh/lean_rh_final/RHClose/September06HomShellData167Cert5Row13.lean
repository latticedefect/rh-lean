/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row13

namespace RHClose.HomShellData167

open Matrix

theorem certificate_scaledInverse_diagonal_pos_row_13 :
    ∀ j k, 0 < scaledInverseRow13 j k k :=
  of_decide_eq_true rfl

end RHClose.HomShellData167
