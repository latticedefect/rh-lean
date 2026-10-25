/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.September06HomShellData167Row10

namespace RHClose.HomShellData167

open Matrix

theorem certificate_homBasis_det_ne_zero_row_10 :
    ∀ j, Matrix.det (homBasisRow10 j) ≠ 0 :=
  of_decide_eq_true rfl

end RHClose.HomShellData167
