/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row6

namespace RHClose.HomShellData167

open Matrix

theorem certificate_homBasis_det_ne_zero_row_6 :
    ∀ j, Matrix.det (homBasisRow6 j) ≠ 0 :=
  of_decide_eq_true rfl

end RHClose.HomShellData167
