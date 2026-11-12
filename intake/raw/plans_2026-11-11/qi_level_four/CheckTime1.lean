import CheckComp
open RH.QiCheck
example : checkPiece ((15 / 128 : ℚ), (1 / 8 : ℚ)) = true := by
  decide +kernel
example : checkPiece ((159 / 8 : ℚ), (20 : ℚ)) = true := by
  decide +kernel
