-- MOVED from intake/raw/plans_2026-11-11/qi_level_four/chunks/QiChunk_0_18.lean@b75b7a677 (whole file, raw).
-- rh-lean's own. Pieces 72 … 75 of region 0 (`[0 + i·1 / 128, 0 + (i+1)·1 / 128]`), checked by the kernel.
import Vendor.Nov11.CheckComp
namespace RH.QiCheck.Chunks
theorem r0_c18 : (List.range 4).all (fun k => RH.QiCheck.checkPiece
    ((0 : ℚ) + (((4 * 18 + k : ℕ)) : ℚ) * (1 / 128 : ℚ), (0 : ℚ) + (((4 * 18 + k + 1 : ℕ)) : ℚ) * (1 / 128 : ℚ))) = true := by
  decide +kernel
end RH.QiCheck.Chunks
