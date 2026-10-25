/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row9

namespace RHClose.HomShellData167

open Matrix

theorem certificate_homBasis_det_ne_zero_row_9 :
    ∀ j, Matrix.det (homBasisRow9 j) ≠ 0 :=
  of_decide_eq_true rfl

end RHClose.HomShellData167
