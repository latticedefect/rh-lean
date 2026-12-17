import Vendor.Whole.Dec14.ShellDoor.ShellDoor
import Vendor.Whole.Dec15.ShellInertia.ShellInertia
import Vendor.Whole.Dec15.FamilyNodes.TwistStitch
import Vendor.Whole.Dec16.DedekindLine.DedekindLine

/-! Checks of what was reported on 2026-12-17 from other sessions' commits, read off the Lean: the statements, their
axioms, and one non-vacuity instance of the shell door. Run with `lake env lean`; output in `check.out`. -/

open RH.GluedGenus RH.RhoDelta RH.ShellDoor

#check @RH.ShellInertia.shellInertia_three
#check @RH.FamilyNodes.twists_of_agree5040
#check @RH.FamilyNodes.conj_of_agree5040_shells
#check @RH.DedekindLine.alpoge_erh

#print axioms RH.ShellInertia.shellInertia_two
#print axioms RH.ShellInertia.shellInertia_three
#print axioms RH.ShellInertia.shellInertia_five
#print axioms RH.ShellInertia.shellInertia_seven
#print axioms RH.ShellInertia.twist_eq_of_shells
#print axioms RH.FamilyNodes.twists_of_agree5040
#print axioms RH.FamilyNodes.conj_of_agree5040_shells
#print axioms RH.FamilyNodes.deligneDeltaShells_iff_mend
#print axioms RH.DedekindLine.alpoge_erh

/-- Non-vacuity: with `ρ` the trivial 1-dimensional representation (unramified at 3 by `rfl`), the shell door says the
sign of `ℚ(√-3)` itself is ramified at 3, a true and nontrivial fact: it needs an inertia element at 3 that moves `√-3`.
The statement is the type of the term, shown by `#check` below. -/
theorem sign_three_ramified (ℓ : ℕ) [Fact ℓ.Prime] :
    type_of% (RH.ShellInertia.tear_ramified_at_three (n := 1) (ℓ := ℓ) one_pos 1 (fun _ _ => rfl)) :=
  RH.ShellInertia.tear_ramified_at_three (n := 1) (ℓ := ℓ) one_pos 1 (fun _ _ => rfl)

#check @sign_three_ramified
#print axioms sign_three_ramified
