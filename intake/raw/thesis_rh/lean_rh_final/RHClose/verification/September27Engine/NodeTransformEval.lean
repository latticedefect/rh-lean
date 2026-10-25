import RHClose.NodeTransform

/-!
Diagnostic (2026-09-27): the node pipeline at `u = P/2^64` for `u ≈ 49.3, 1.5, 17.25`, `i ∈ {0, 10, 44}`,
`p = 160`, `q = 192`, `J = 90`. Values are `(gVal, gErr)`; `gVal/2^160` is compared with `2(−1)^i j_{2i}(u)` in
`node_transform_check.sage`.
-/

open RHClose.NodeTransform

def sRowT (q i J : ℕ) : List ℤ := (List.range J).map (sTab q i)

#eval [909424482833880894668, 27670116110564327424, 318206335271489765376].map fun P =>
  [0, 10, 44].map fun i =>
    (gVal 192 (tList 160 P (2 ^ 64) 90) (sRowT 192 i 90), gErr 192 i (tList 160 P (2 ^ 64) 90) (sRowT 192 i 90))
