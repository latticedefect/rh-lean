-- Timing probe (not part of the proof): the kernel decides one level-5 piece, the tightest of the schedule
-- ([0.15234375, 0.15625], step 1/256), and a piece of the last region.
import CheckComp5

open RH.QiCheck5

example : checkPiece5 (39 / 256, 40 / 256) = true := by decide +kernel
example : checkPiece5 (24, 24 + 1 / 8) = true := by decide +kernel
