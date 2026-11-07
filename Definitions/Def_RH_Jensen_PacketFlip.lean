-- GENERATED definitions from intake/raw/plans_2026-11-05/hammer/PacketFlip.lean@a3f53b2a (whole file; commit a3f53b2a, Riemann's packet identity under the flip) :: RH.Plans.Hammer.PacketFlip.packet
-- (intake copy intake/raw/plans_2026-11-05/hammer/PacketFlip.lean; laid out at the pin as module Plans.Nov05.PacketFlip = config preamble + the copy).
-- Generator: scripts/pipeline/stubs_plan.py --units unit38 (Stage 2 spans; namespaces `RH.Plans.Hammer` -> `RH.Hammer`, `RH.Plans.DoorDeBruijn` -> `RH.DoorDeBruijn`).
-- Do not edit; frozen at Gate A.
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Init
import Mathlib.Data.Real.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.NumberTheory.LSeries.HurwitzZetaEven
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
import Mathlib.Topology.Instances.AddCircle.Real

namespace RH.Hammer.PacketFlip

section
open HurwitzZeta

noncomputable def packet (u : ℝ) : ℝ := (evenKernel 0 (u ^ 2) - 1) / 2

end

end RH.Hammer.PacketFlip
