-- MOVED from intake/raw/plans_2026-11-11/qi_level_four/chunks/QiChunk_1_20.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. Pieces 80 … 83 of region 1 (`[1 + i·1 / 64, 1 + (i+1)·1 / 64]`), checked by the kernel.
import Vendor.Nov11.CheckComp
namespace RH.QiCheck.Chunks
theorem r1_c20 : (List.range 4).all (fun k => RH.QiCheck.checkPiece
    ((1 : ℚ) + (((4 * 20 + k : ℕ)) : ℚ) * (1 / 64 : ℚ), (1 : ℚ) + (((4 * 20 + k + 1 : ℕ)) : ℚ) * (1 / 64 : ℚ))) = true := by
  decide +kernel
end RH.QiCheck.Chunks
