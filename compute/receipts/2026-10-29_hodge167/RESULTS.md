VERDICT: POS — at level 167 the sheet swap W = T₁₆₇ is an Eichler-self-adjoint involution whose odd part is exactly the golden kernel ker(T₂² + T₂ − 1), and the twisted form xᵀ G W x is −12·I on it (two negative directions, one golden line per real embedding of ℚ(√5)); positive on the even part.

Tom, 2026-10-29: "no you should put it into lean and test it its cleaner", "should be math not calculations", "run it in lean yes".
Exact data from Sage (`log.txt`): W eigenvalues (x + 1)²(x − 1)¹³; golden kernel = W's −1 eigenspace; the 2×2 block of
G6·W on (v₁, v₂) is diag(−12, −12). Kernel-checked facts: `Certificates/Cert_hodge167.lean` (W² = 1, G6·W and G6·T₂ symmetric,
(T₂² + T₂ − 1)v = 0 and W v = −v for v₁, v₂, the block −12·I). The general mechanism (the sheet split, even positive, odd
negative, the twist = N(φ) = −1, one negative line per sheet) is `RH_Sheets_*` (plan dag/plans/2026-10-29_sheets.md).
