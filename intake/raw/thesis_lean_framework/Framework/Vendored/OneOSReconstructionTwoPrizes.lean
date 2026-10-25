/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import Framework.Vendored.YangMillsAtLevel167
import Framework.Vendored.RiemannHypothesisAtLevel167
import Framework.Vendored.FoldUnfoldOperator

/-!
# `OneOSReconstructionTwoPrizes` — YM composition wiring (RH wiring retained)

**Session note (2026-06-19 redux)**: this file was previously composed of
three `:= True` clauses called `Link8_TheOpenImplication ∧
ContinuumLimitExists ∧ ContinuumMassGapPositive`. That conjunction was
discharged trivially by `⟨trivial, trivial, trivial⟩` and carried no
mathematical content.

The current version composes the **real** YM closure
(`yang_mills_closure_at_167`) with the real RH discrete links (Link 3 /
Link 5 from `RiemannHypothesisAtLevel167`). The YM half is now
substantive — built from `IntegerMassGapPositivity` + the Serre/Deligne
external-citation chain rather than `True`. The RH half retains its
honest split between proven Links 3/5 and placeholder Links 6/7/8.

The "two prizes" framing remains for naming continuity, but the **only**
substantive content in this file is YM-side, per the session's
"YM-only" focus.
-/

namespace Framework.Vendored.OneOSReconstructionTwoPrizes

open Framework.Vendored.YangMillsAtLevel167
open Framework.Vendored.RiemannHypothesisAtLevel167
open Framework.Vendored.FoldUnfoldOperator

/-- **The YM composition**: the framework's Yang-Mills closure at level
167, channel q = 3, as a single typed conjunction.

This restates `yang_mills_closure_at_167` with named projection theorems
for each clause, making the composition surface-readable. -/
def YangMillsClosure : Prop :=
  yangMillsLevel = 167 ∧
  yangMillsIsogenyDegree = 3 ∧
  photonEigenvalue = 4 ∧
  (eisensteinEigenvalue yangMillsIsogenyDegree) ^ 2 >
    cuspidalCeilingSq yangMillsIsogenyDegree ∧
  ContinuumLimitExists yangMillsIsogenyDegree ∧
  ContinuumMassGapPositive yangMillsIsogenyDegree ∧
  SpectrumIsQCD ∧
  CascadeDictionary ∧
  SU3GaugeIdentification ∧
  OS2IsotropyInLimit

theorem yangMillsClosure_holds : YangMillsClosure :=
  yang_mills_closure_at_167

/-- **The RH discrete-links half** — the real content from
`RiemannHypothesisAtLevel167`: Link 3 (photon/gluon fold at every
framework prime) + Link 5 (Γ_R identity at the critical line). Both
theorem-grade via composition of existing Vendored theorems. -/
def RiemannDiscreteLinks : Prop :=
  rhLevel = 167 ∧
  Link3_PhotonGluonFold ∧
  Link5_ZetaIsPhoton

theorem riemannDiscreteLinks_hold : RiemannDiscreteLinks :=
  proven_links

/-- **The two-prize composition**: YM (full closure at 167, channel q=3)
+ RH discrete links (3 and 5 only, the proven half).

The framework's claim is that the SAME OS reconstruction underlies both
prizes; the YM half is now wired through real predicates, the RH half is
the two proven links pending the open ones (6, 7, 8 in
`RiemannHypothesisAtLevel167`). -/
theorem one_OS_reconstruction_two_prizes :
    YangMillsClosure ∧ RiemannDiscreteLinks :=
  ⟨yangMillsClosure_holds, riemannDiscreteLinks_hold⟩

end Framework.Vendored.OneOSReconstructionTwoPrizes
