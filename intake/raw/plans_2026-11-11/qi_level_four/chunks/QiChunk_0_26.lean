-- rh-lean's own. Pieces 104 … 107 of region 0 (`[0 + i·1 / 128, 0 + (i+1)·1 / 128]`), checked by the kernel.
import CheckComp
namespace RH.QiCheck.Chunks
theorem r0_c26 : (List.range 4).all (fun k => RH.QiCheck.checkPiece
    ((0 : ℚ) + (((4 * 26 + k : ℕ)) : ℚ) * (1 / 128 : ℚ), (0 : ℚ) + (((4 * 26 + k + 1 : ℕ)) : ℚ) * (1 / 128 : ℚ))) = true := by
  decide +kernel
end RH.QiCheck.Chunks
