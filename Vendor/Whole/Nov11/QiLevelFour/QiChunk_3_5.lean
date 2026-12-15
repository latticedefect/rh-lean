-- MOVED from intake/raw/plans_2026-11-11/qi_level_four/chunks/QiChunk_3_5.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. Pieces 20 … 23 of region 3 (`[10 + i·1 / 8, 10 + (i+1)·1 / 8]`), checked by the kernel.
import Vendor.Nov11.CheckComp
namespace RH.QiCheck.Chunks
theorem r3_c5 : (List.range 4).all (fun k => RH.QiCheck.checkPiece
    ((10 : ℚ) + (((4 * 5 + k : ℕ)) : ℚ) * (1 / 8 : ℚ), (10 : ℚ) + (((4 * 5 + k + 1 : ℕ)) : ℚ) * (1 / 8 : ℚ))) = true := by
  decide +kernel
end RH.QiCheck.Chunks
