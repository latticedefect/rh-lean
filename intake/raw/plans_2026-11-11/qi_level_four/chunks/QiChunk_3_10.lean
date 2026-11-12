-- rh-lean's own. Pieces 40 … 43 of region 3 (`[10 + i·1 / 8, 10 + (i+1)·1 / 8]`), checked by the kernel.
import CheckComp
namespace RH.QiCheck.Chunks
theorem r3_c10 : (List.range 4).all (fun k => RH.QiCheck.checkPiece
    ((10 : ℚ) + (((4 * 10 + k : ℕ)) : ℚ) * (1 / 8 : ℚ), (10 : ℚ) + (((4 * 10 + k + 1 : ℕ)) : ℚ) * (1 / 8 : ℚ))) = true := by
  decide +kernel
end RH.QiCheck.Chunks
