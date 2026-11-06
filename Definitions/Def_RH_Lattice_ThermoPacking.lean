-- GENERATED definitions from intake/raw/plans_2026-10-31/thermo_47/Packing.lean@029fda21 (whole file; commit 029fda21, finite shell counts) :: Thermo47.cube, Thermo47.nrm, Thermo47.ssum, Thermo47.inner, Thermo47.D3shell, Thermo47.cuboct, Thermo47.layer, Thermo47.sqbox, Thermo47.Nhex, Thermo47.A2shell, Thermo47.chi3, Thermo47.emul, Thermo47.econj, Thermo47.enorm, Thermo47.eunits, Thermo47.Nsq, Thermo47.Z3shell
-- (intake copy intake/raw/plans_2026-10-31/thermo_47/Packing.lean; laid out at the pin as module Plans.Oct31.ThermoPacking = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit40 (Stage 2 spans; namespaces `RH.Plans.GoldenDigamma` -> `RH.GoldenDigamma`, `RH.Plans.Hammer.WeilCohnElkies` -> `RH.Hammer.WeilCohnElkies`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Filter
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Range
import Mathlib.Data.Real.Basic
import Mathlib.Data.SProd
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

namespace Thermo47

section
open Real

/-- The cube `[-R, R]³`, built from `range` so that it computes. -/
def cube (R : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Finset.range (2 * R + 1)) ×ˢ (Finset.range (2 * R + 1)) ×ˢ (Finset.range (2 * R + 1))).image
    (fun x => ((x.1 : ℤ) - R, (x.2.1 : ℤ) - R, (x.2.2 : ℤ) - R))

end

end Thermo47

namespace Thermo47

section
open Real

def nrm (v : ℤ × ℤ × ℤ) : ℤ := v.1 ^ 2 + v.2.1 ^ 2 + v.2.2 ^ 2

end

end Thermo47

namespace Thermo47

section
open Real

def ssum (v : ℤ × ℤ × ℤ) : ℤ := v.1 + v.2.1 + v.2.2

end

end Thermo47

namespace Thermo47

section
open Real

def inner (v w : ℤ × ℤ × ℤ) : ℤ := v.1 * w.1 + v.2.1 * w.2.1 + v.2.2 * w.2.2

end

end Thermo47

namespace Thermo47

section
open Real

/-- Vectors of `D₃ = {v ∈ ℤ³ : Σ vᵢ even}` of squared norm `n` (searched in `[-3,3]³`, which holds every vector of norm ≤ 15). -/
def D3shell (n : ℤ) : Finset (ℤ × ℤ × ℤ) := (cube 3).filter (fun v => nrm v = n ∧ ssum v % 2 = 0)

end

end Thermo47

namespace Thermo47

section
open Real

/-- The 12 minimal vectors of `D₃` are exactly `±eᵢ ± eⱼ`, the vertices of the cuboctahedron. -/
def cuboct : Finset (ℤ × ℤ × ℤ) :=
  {(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
   (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)}

end

end Thermo47

namespace Thermo47

section
open Real

def layer (n s : ℤ) : Finset (ℤ × ℤ × ℤ) := (D3shell n).filter (fun v => ssum v = s)

end

end Thermo47

namespace Thermo47

section
open Real

def sqbox (R : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.range (2 * R + 1)) ×ˢ (Finset.range (2 * R + 1))).image (fun x => ((x.1 : ℤ) - R, (x.2 : ℤ) - R))

end

end Thermo47

namespace Thermo47

section
open Real

/-- The Eisenstein/hexagonal norm form (the receipt's `Q₁`). -/
def Nhex (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2

end

end Thermo47

namespace Thermo47

section
open Real

def A2shell (n : ℤ) : Finset (ℤ × ℤ) := (sqbox 4).filter (fun p => Nhex p = n)

end

end Thermo47

namespace Thermo47

section
open Real

/-- Dirichlet character mod 3. -/
def chi3 (d : ℕ) : ℤ := if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else -1

end

end Thermo47

namespace Thermo47

section
open Real

/-- Eisenstein integers `x + yω` (`ω² = −1 − ω`) as pairs. -/
def emul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)

end

end Thermo47

namespace Thermo47

section
open Real

def econj (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, -z.2)

end

end Thermo47

namespace Thermo47

section
open Real

def enorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

end

end Thermo47

namespace Thermo47

section
open Real

def eunits : Finset (ℤ × ℤ) := (sqbox 2).filter (fun z => enorm z = 1)

end

end Thermo47

namespace Thermo47

section
open Real

/-- The square lattice's kissing number is 4 (receipt `r_Q(1) = 4` for `t ≠ 1`), the hexagonal's is 6: the kissing number moves
(4 → 6) while the functional-equation centre of the Epstein zeta of any rank-2 lattice stays at `1/2`. -/
def Nsq (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + p.2 ^ 2

end

end Thermo47

namespace Thermo47

section
open Real

/-- The octahedron: the 6 vectors `±eᵢ` (norm 1 in `ℤ³`). Each doubled gives 12 points, the collapsed cuboctahedron. -/
def Z3shell (n : ℤ) : Finset (ℤ × ℤ × ℤ) := (cube 3).filter (fun v => nrm v = n)

end

end Thermo47
