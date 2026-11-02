-- GENERATED definitions from intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean@63c5216e (whole file except lines 642-685, the Band namespace's pasted copy of BandHM's definitions; commit 63c5216e, the certified archimedean-kernel enclosure) :: RH.ArchEnclosure.Exact.uQ, RH.ArchEnclosure.Exact.eTermQ, RH.ArchEnclosure.Exact.headQ, RH.ArchEnclosure.Exact.Q1q, RH.ArchEnclosure.Exact.Q2q, RH.ArchEnclosure.Exact.Q3q, RH.ArchEnclosure.Exact.Q4q, RH.ArchEnclosure.Exact.tailLoQ, RH.ArchEnclosure.Exact.tailHiQ, RH.ArchEnclosure.Exact.lowerQ, RH.ArchEnclosure.Exact.upperQ, RH.ArchEnclosure.Exact.loTab, RH.ArchEnclosure.Exact.hiTab
-- (intake copy intake/raw/plans_2026-11-02/arch_enclosure/ArchEnclosure.lean; laid out at the pin as module Plans.Nov02.ArchEnclosure = config preamble + lines 1-641, 686-854 of the copy with its recorded source patches).
-- Generator: scripts/pipeline/stubs_plan.py --units unit28 (Stage 2 spans; no namespace renames).
-- Do not edit; frozen at Gate A.
import Definitions.Def_RH_ArchEnclosure
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Finset.Range
import Mathlib.Data.Rat.Defs
import Mathlib.Order.Filter.Basic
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
import Mathlib.Topology.Defs.Filter

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def uQ : ℚ := (45 / 2) ^ 2

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def eTermQ (u v : ℚ) (n : ℕ) : ℚ :=
  ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + v) - ((n : ℚ) + 1 / 4) / (((n : ℚ) + 1 / 4) ^ 2 + u)

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def headQ (N : ℕ) (t : ℚ) : ℚ := ∑ n ∈ Finset.range N, eTermQ uQ ((t / 2) ^ 2) n

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def Q1q (s : ℚ) : ℚ := 1 / ((4 + s) * (5 + s))

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def Q2q (s : ℚ) : ℚ := 1 / ((3 + s) * (4 + s) * (5 + s) * (6 + s))

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def Q3q (s : ℚ) : ℚ := 1 / ((2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s))

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def Q4q (s : ℚ) : ℚ := 1 / ((1 + s) * (2 + s) * (3 + s) * (4 + s) * (5 + s) * (6 + s) * (7 + s) * (8 + s))

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def tailLoQ (s0 u v : ℚ) : ℚ :=
  (u - v) * (Q1q s0 / 2 - Q2q s0 / 4) - (u ^ 2 - v ^ 2) * (Q2q s0 / 4)
    + (u ^ 3 - v ^ 3) * (Q3q s0 / 6 - 14 * (Q4q s0 / 8)) - u ^ 4 * (Q4q s0 / 8)

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def tailHiQ (s0 u v : ℚ) : ℚ :=
  (u - v) * (Q1q s0 / 2 - Q2q s0 / 4 + 5 * (Q3q s0 / 6)) - (u ^ 2 - v ^ 2) * (Q2q s0 / 4 - 5 * (Q3q s0 / 6))
    + (u ^ 3 - v ^ 3) * (Q3q s0 / 6) + v ^ 4 * (Q4q s0 / 8)

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def lowerQ (t : ℚ) : ℚ := -headQ N0 t - tailHiQ ((N0 : ℚ) - 19 / 4) uQ ((t / 2) ^ 2)

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def upperQ (t : ℚ) : ℚ := -headQ N0 t - tailLoQ ((N0 : ℚ) - 19 / 4) uQ ((t / 2) ^ 2)

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def loTab : List ℚ :=
  [(-7340948264677 : ℚ) / 10 ^ 12, (-3993911038555 : ℚ) / 10 ^ 12, (-3130321936419 : ℚ) / 10 ^ 12, (-2713008905192 : ℚ) / 10 ^ 12, (-2422992166888 : ℚ) / 10 ^ 12, (-2198883063697 : ℚ) / 10 ^ 12, (-2016045581778 : ℚ) / 10 ^ 12, (-1861585174176 : ℚ) / 10 ^ 12, (-1727853206996 : ℚ) / 10 ^ 12, (-1609932856515 : ℚ) / 10 ^ 12, (-1504474218586 : ℚ) / 10 ^ 12, (-1409091491899 : ℚ) / 10 ^ 12, (-1322024966864 : ℚ) / 10 ^ 12, (-1241939358826 : ℚ) / 10 ^ 12, (-1167797357601 : ℚ) / 10 ^ 12, (-1098777040316 : ℚ) / 10 ^ 12, (-1034216061529 : ℚ) / 10 ^ 12, (-973572830585 : ℚ) / 10 ^ 12, (-916398824361 : ℚ) / 10 ^ 12, (-862318408857 : ℚ) / 10 ^ 12, (-811013850606 : ℚ) / 10 ^ 12, (-762213993912 : ℚ) / 10 ^ 12, (-715685577817 : ℚ) / 10 ^ 12, (-671226486979 : ℚ) / 10 ^ 12, (-628660441473 : ℚ) / 10 ^ 12, (-587832772341 : ℚ) / 10 ^ 12, (-548607026889 : ℚ) / 10 ^ 12, (-510862215508 : ℚ) / 10 ^ 12, (-474490559815 : ℚ) / 10 ^ 12, (-439395636383 : ℚ) / 10 ^ 12, (-405490835502 : ℚ) / 10 ^ 12, (-372698072889 : ℚ) / 10 ^ 12, (-340946706122 : ℚ) / 10 ^ 12, (-310172617947 : ℚ) / 10 ^ 12, (-280317436533 : ℚ) / 10 ^ 12, (-251327868838 : ℚ) / 10 ^ 12, (-223155127953 : ℚ) / 10 ^ 12, (-195754438950 : ℚ) / 10 ^ 12, (-169084610665 : ℚ) / 10 ^ 12, (-143107663142 : ℚ) / 10 ^ 12, (-117788502262 : ℚ) / 10 ^ 12, (-93094634571 : ℚ) / 10 ^ 12, (-68995916480 : ℚ) / 10 ^ 12, (-45464333004 : ℚ) / 10 ^ 12, (-22473801927 : ℚ) / 10 ^ 12, (-1 : ℚ) / 10 ^ 12]

end

end RH.ArchEnclosure.Exact

namespace RH.ArchEnclosure.Exact

section
open Filter Topology

def hiTab : List ℚ :=
  [(-7340948264676 : ℚ) / 10 ^ 12, (-3993911038553 : ℚ) / 10 ^ 12, (-3130321936418 : ℚ) / 10 ^ 12, (-2713008905190 : ℚ) / 10 ^ 12, (-2422992166886 : ℚ) / 10 ^ 12, (-2198883063696 : ℚ) / 10 ^ 12, (-2016045581777 : ℚ) / 10 ^ 12, (-1861585174174 : ℚ) / 10 ^ 12, (-1727853206995 : ℚ) / 10 ^ 12, (-1609932856514 : ℚ) / 10 ^ 12, (-1504474218585 : ℚ) / 10 ^ 12, (-1409091491898 : ℚ) / 10 ^ 12, (-1322024966863 : ℚ) / 10 ^ 12, (-1241939358824 : ℚ) / 10 ^ 12, (-1167797357599 : ℚ) / 10 ^ 12, (-1098777040314 : ℚ) / 10 ^ 12, (-1034216061528 : ℚ) / 10 ^ 12, (-973572830583 : ℚ) / 10 ^ 12, (-916398824360 : ℚ) / 10 ^ 12, (-862318408856 : ℚ) / 10 ^ 12, (-811013850605 : ℚ) / 10 ^ 12, (-762213993911 : ℚ) / 10 ^ 12, (-715685577816 : ℚ) / 10 ^ 12, (-671226486978 : ℚ) / 10 ^ 12, (-628660441472 : ℚ) / 10 ^ 12, (-587832772340 : ℚ) / 10 ^ 12, (-548607026887 : ℚ) / 10 ^ 12, (-510862215507 : ℚ) / 10 ^ 12, (-474490559814 : ℚ) / 10 ^ 12, (-439395636382 : ℚ) / 10 ^ 12, (-405490835501 : ℚ) / 10 ^ 12, (-372698072888 : ℚ) / 10 ^ 12, (-340946706121 : ℚ) / 10 ^ 12, (-310172617946 : ℚ) / 10 ^ 12, (-280317436531 : ℚ) / 10 ^ 12, (-251327868837 : ℚ) / 10 ^ 12, (-223155127952 : ℚ) / 10 ^ 12, (-195754438949 : ℚ) / 10 ^ 12, (-169084610664 : ℚ) / 10 ^ 12, (-143107663141 : ℚ) / 10 ^ 12, (-117788502261 : ℚ) / 10 ^ 12, (-93094634570 : ℚ) / 10 ^ 12, (-68995916479 : ℚ) / 10 ^ 12, (-45464333003 : ℚ) / 10 ^ 12, (-22473801926 : ℚ) / 10 ^ 12, (1 : ℚ) / 10 ^ 12]

end

end RH.ArchEnclosure.Exact
