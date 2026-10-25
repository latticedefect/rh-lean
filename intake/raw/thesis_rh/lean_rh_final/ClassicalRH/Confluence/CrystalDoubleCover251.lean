/-
# CrystalDoubleCover251 — the cycle double cover at the golden-shelf prime

The second per-level instance of the double-cover certificate (sibling of
`CrystalDoubleCover` at 167), demonstrating the pattern is tower-portable:
p = 251, H = 22, the mult-2 golden prime (receipt 130's generation
ladder). One bridge removed (the pendant class 21); the 21-vertex,
32-edge bridgeless block's cover re-derived and verified by Sage receipt
202b (`sage/_out/202b_cdc_certificate_feed_251.json` — all checks pass;
weights {2, 3, 1×20}, mass 125/6 = (251−1)/12). Literals transcribed
from the receipt.

REGISTERED MISS, kept (ledger 2026-07-10 continued 4): P-202d predicted
χ = 2 (201's census draw); THIS draw gives F = 12, χ = 21 − 32 + 12 = 1.
The Euler count is a property of the constructed cover, draw-dependent
(the 167 seed study's F ∈ {8,9} already showed this); the certificate
attests this artifact.

Kernel facts (all by decide on the literals): cover_is_double ·
faces_even_degree (circuit form) · euler_count (= 1 for this cover) ·
cycles_bound_mod_two. Background lane; no root-socket claim.
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

namespace ClassicalRH.Confluence.CrystalDoubleCover251

/-- The 251 block's 32 edges (with multiplicity), receipt 202b. -/
def blockEdges : Fin 32 → ℕ × ℕ :=
  ![(0, 1), (0, 1), (1, 2), (1, 5), (2, 3), (2, 6), (3, 4), (3, 7),
    (4, 7), (4, 14), (5, 6), (5, 7), (6, 8), (8, 9), (8, 12), (9, 10),
    (9, 13), (10, 11), (10, 18), (11, 13), (11, 20), (12, 19), (12, 19),
    (13, 17), (14, 15), (14, 15), (14, 15), (14, 16), (16, 17), (16, 18),
    (17, 18), (19, 20)]

/-- The twelve faces of the constructed cover (edge indices), receipt 202b. -/
def faces : List (List (Fin 32)) :=
  [[0, 1], [0, 1],
   [2, 3, 4, 6, 8, 11],
   [2, 3, 5, 10],
   [4, 5, 7, 8, 9, 12, 14, 19, 20, 22, 23, 27, 28, 31],
   [6, 7, 9, 10, 11, 12, 13, 16, 17, 18, 19, 24, 25, 27, 29],
   [13, 14, 15, 17, 20, 21, 31],
   [15, 16, 18, 23, 30],
   [21, 22], [24, 26], [25, 26],
   [28, 29, 30]]

/-- Degree of vertex `v` in face `f` (endpoint count). -/
def faceDeg (f : List (Fin 32)) (v : ℕ) : ℕ :=
  (f.map blockEdges).foldl
    (fun acc p => acc + (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0)) 0

/-- Every block edge lies on exactly two faces — the double cover at 251. -/
theorem cover_is_double : ∀ e : Fin 32, (faces.map (fun f => f.count e)).sum = 2 := by
  decide

/-- Every face is a closed circuit: every vertex has even degree on it. -/
theorem faces_even_degree :
    ∀ f ∈ faces, ∀ v ∈ List.range 21, faceDeg f v % 2 = 0 := by
  decide

/-- The Euler count of THIS cover: V − E + F = 21 − 32 + 12 = 1
(draw-dependent; the registered χ = 2 prediction missed, kept). -/
theorem euler_count : (21 : ℤ) - 32 + 12 = 1 := by decide

/-- The mod-2 bounding relation at 251: the twelve faces sum to zero in
(ZMod 2)³² — the cover is a 2-boundary at the golden-shelf prime too. -/
theorem cycles_bound_mod_two :
    ∀ e : Fin 32, ((faces.map (fun f => f.count e)).sum : ZMod 2) = 0 := by
  decide

end ClassicalRH.Confluence.CrystalDoubleCover251
