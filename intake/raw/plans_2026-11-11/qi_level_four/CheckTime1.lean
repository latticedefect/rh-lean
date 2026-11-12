import CheckComp
open RH.QiCheck
example : (List.range 8).all (fun i => checkPiece ((10 : ℚ) + (i : ℚ) / 8, (10 : ℚ) + ((i : ℚ) + 1) / 8)) = true := by
  decide +kernel
