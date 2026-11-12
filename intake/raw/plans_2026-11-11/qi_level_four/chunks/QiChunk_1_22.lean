-- rh-lean's own. Pieces 88 … 91 of region 1 (`[1 + i·1 / 64, 1 + (i+1)·1 / 64]`), checked by the kernel.
import CheckComp
namespace RH.QiCheck.Chunks
theorem r1_c22 : (List.range 4).all (fun k => RH.QiCheck.checkPiece
    ((1 : ℚ) + (((4 * 22 + k : ℕ)) : ℚ) * (1 / 64 : ℚ), (1 : ℚ) + (((4 * 22 + k + 1 : ℕ)) : ℚ) * (1 / 64 : ℚ))) = true := by
  decide +kernel
end RH.QiCheck.Chunks
