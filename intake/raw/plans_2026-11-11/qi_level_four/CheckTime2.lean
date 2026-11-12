import CheckComp
open RH.QiCheck
example : (cosSin (100 : ℚ)).1.1 < 1 := by
  decide +kernel
