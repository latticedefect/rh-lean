-- MOVED from intake/raw/plans_2026-11-11/qi_level_four/chunks/QiChunk_2_9.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. Pieces 36 … 39 of region 2 (`[4 + i·1 / 16, 4 + (i+1)·1 / 16]`), checked by the kernel.
import Vendor.Nov11.CheckComp
namespace RH.QiCheck.Chunks
theorem r2_c9 : (List.range 4).all (fun k => RH.QiCheck.checkPiece
    ((4 : ℚ) + (((4 * 9 + k : ℕ)) : ℚ) * (1 / 16 : ℚ), (4 : ℚ) + (((4 * 9 + k + 1 : ℕ)) : ℚ) * (1 / 16 : ℚ))) = true := by
  decide +kernel
end RH.QiCheck.Chunks
