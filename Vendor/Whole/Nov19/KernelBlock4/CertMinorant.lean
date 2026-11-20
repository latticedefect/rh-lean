-- VENDORED from intake/raw/plans_2026-11-19/block4_kernel/KernelBlock4/CertMinorant.lean@f154a590d (whole file, sealed as it is; source sha256 fa083ea195fa806ca41b5be177b821917b11ff461ac5d0057caa6ecd05eb82eb): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Vendor.Whole.Nov19.KernelBlock4.CertData
import Vendor.Whole.Nov19.KernelBlock4.Moments
import Vendor.Whole.Nov19.KernelBlock4.MinorantData

/-!
# CertMinorant — the moments and the sup bound of the level-4 minorant, checked by the kernel

`CertTest.cert_ok` checks the certificate's tables against the moments `CertData.mu` and the bound `CertData.sup`. For the
minorant `ℓ = evalList minorantGlob minorantPieces` those are `Moments.momentsQ` at `S = 639` and `Moments.supQ`, and its pieces
are good (`Moments.GoodPieces`); the kernel checks the three here, so `Moments` turns them into the facts
`Cert.block_psd_of_data` asks of `ℓ`.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace RH.LevelFour.KernelBlock.CertReal

open RH.LevelFour.KernelBlock RH.LevelFour.KernelBlock.CertData

theorem good : GoodPieces minorantPieces := goodPieces_of_check (by decide +kernel)

theorem mu_eq : momentsQ minorantGlob minorantPieces 639 = mu := by decide +kernel

theorem sup_eq : supQ minorantGlob minorantPieces = sup := by decide +kernel

end RH.LevelFour.KernelBlock.CertReal
