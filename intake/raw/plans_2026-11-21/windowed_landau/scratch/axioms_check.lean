import Skeleton
open RH.AlpoSkeleton
/-- `EveryCharacter` from N4s alone through the skeleton's doors (N3 now proved): the only open input left on the path. -/
theorem everyCharacter_of_stepanov (h : ∀ ψ : PChar, StepanovOnWindows ψ) : RH.AlpoClose.EveryCharacter :=
  imprimitive (zeroFreeAll_of_windows formB_strip_cyc (windowBound_of_stepanov h))
#print axioms everyCharacter_of_stepanov
#print axioms formB_strip_cyc
#print axioms zeroFreeAll_of_windows
#print axioms everyCharacter
#print axioms riemannHypothesis
