-- GENERATED definitions from intake/raw/plans_2026-11-01/ricci_brandt/BrandtMatrix167.lean@ccc75e8 (whole file, as ported to the pin in ricci_brandt/NOTES.md) :: Framework.Brandt.B167
-- (intake copy intake/raw/plans_2026-11-01/ricci_brandt/BrandtMatrix167.lean; laid out at the pin as module Plans.Nov01.RicciBrandt.BrandtMatrix167 = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit23w2 (Stage 2 spans; namespaces `ClassicalRH` -> `RH.Thesis`, `RHClose` -> `RH.Thesis`, `RiemannHypothesis` -> `RH.Thesis`, `Framework` -> `RH.Thesis.Framework`, `RicciBrandt167` -> `RH.Thesis.RicciBrandt167`).
-- Do not edit; frozen at Gate A.
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.FunLike.Basic
import Mathlib.Data.FunLike.Equiv
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Set
import Mathlib.Tactic.SimpRw

namespace RH.Thesis.Framework.Brandt

section
open Matrix

/-- The explicit Brandt matrix $B_2(167)$ — the 2-isogeny adjacency matrix on the 15
    supersingular curves at level 167, `BrandtModule(167).hecke_matrix(2)`. Every entry
    is in $\{0,1,2,3\}$; every row sums to $q+1 = 3$ (3-regularity → photon eigenvalue). -/
def B167 : Matrix (Fin 15) (Fin 15) ℤ :=
  !![1,2,0,0,0,0,0,0,0,0,0,0,0,0,0;
     1,0,1,1,0,0,0,0,0,0,0,0,0,0,0;
     0,1,0,0,0,0,0,0,0,1,0,1,0,0,0;
     0,1,0,0,1,0,1,0,0,0,0,0,0,0,0;
     0,0,0,1,0,1,0,0,1,0,0,0,0,0,0;
     0,0,0,0,1,0,1,0,0,0,1,0,0,0,0;
     0,0,0,1,0,1,0,1,0,0,0,0,0,0,0;
     0,0,0,0,0,0,1,0,1,0,0,0,0,1,0;
     0,0,0,0,1,0,0,1,0,0,0,0,0,1,0;
     0,0,1,0,0,0,0,0,0,0,1,0,1,0,0;
     0,0,0,0,0,1,0,0,0,1,0,0,0,0,1;
     0,0,3,0,0,0,0,0,0,0,0,0,0,0,0;
     0,0,0,0,0,0,0,0,0,1,0,0,2,0,0;
     0,0,0,0,0,0,0,1,1,0,0,0,0,0,1;
     0,0,0,0,0,0,0,0,0,0,1,0,0,1,1]

end

end RH.Thesis.Framework.Brandt
