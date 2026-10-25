/-
# CrystalDoubleCover — the cycle double cover of B₂(167)'s bridgeless block

The Cycle Double Cover theorem (accepted external input, ledger 2026-07-10)
guarantees a family of closed cycles covering every edge of a bridgeless
graph exactly twice. This module attests the CONSTRUCTED instance on the
crystal: the 14-vertex bridgeless block of B₂(167) (vertex 12 and its
bridge removed; convention max(B_ij, B_ji), Ch5 receipts 14/16), with the
nine faces re-derived and verified by Sage receipt 202
(`sage/_out/202_cdc_certificate_feed.json` — all checks pass, face multiset
matches Ch5 receipt 16 exactly). Literals transcribed from the receipt.

Kernel facts (all by decide on the literals):
* `cover_is_double`   — every one of the 21 block edges lies on exactly two
  faces: the {P, P̄} pairing of the closed-orbit face, materialized.
* `faces_even_degree` — every face is a closed circuit (every vertex of
  even degree on it). STATEMENT CORRECTION vs the ledger-fixed draft
  ("2-regular"): face 1 (the 11-edge circuit) revisits one vertex
  (degree 4), so circuit form — not vertex-simple cycle form — is what is
  true of the artifact; recorded in the ledger seal.
* `euler_count`       — V − E + F = 14 − 21 + 9 = 2 (the sphere count;
  modal across seeds per receipt 201, a cover fact not an embedding fact —
  the block is non-planar).
* `cycles_bound_mod_two` — the sum of the nine face indicator vectors is
  zero in (ZMod 2)²¹: the mod-2 bounding relation, the theorem-grade half
  of the Ward-as-geometry reading (orientation claims fenced by P-201e).

Background lane: no root-socket claim. Loops of the block (at vertices 0
and 14) are covered by doubled 1-cycles, outside this 21-edge certificate
(Ch5 §5.1.7's convention note).
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic

namespace ClassicalRH.Confluence.CrystalDoubleCover

/-- The bridgeless block's 21 edges (with multiplicity), receipt 202. -/
def blockEdges : Fin 21 → ℕ × ℕ :=
  ![(0, 1), (0, 1), (1, 2), (1, 3), (2, 9), (2, 11), (2, 11), (2, 11),
    (3, 4), (3, 6), (4, 5), (4, 8), (5, 6), (5, 10), (6, 7), (7, 8),
    (7, 13), (8, 13), (9, 10), (10, 14), (13, 14)]

/-- The nine faces of the constructed cover (edge indices), receipt 202. -/
def faces : List (List (Fin 21)) :=
  [[0, 1], [0, 1],
   [2, 3, 4, 5, 7, 9, 14, 16, 18, 19, 20],
   [2, 3, 4, 8, 11, 12, 13, 14, 15, 18],
   [5, 6], [6, 7],
   [8, 9, 10, 12],
   [10, 11, 13, 17, 19, 20],
   [15, 16, 17]]

/-- Degree of vertex `v` in face `f` (endpoint count). -/
def faceDeg (f : List (Fin 21)) (v : ℕ) : ℕ :=
  (f.map blockEdges).foldl
    (fun acc p => acc + (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0)) 0

/-- Every block edge lies on exactly two faces — the double cover. -/
theorem cover_is_double : ∀ e : Fin 21, (faces.map (fun f => f.count e)).sum = 2 := by
  decide

/-- Every face is a closed circuit: every vertex has even degree on it. -/
theorem faces_even_degree :
    ∀ f ∈ faces, ∀ v ∈ List.range 15, faceDeg f v % 2 = 0 := by
  decide

/-- The Euler count of the cover: V − E + F = 14 − 21 + 9 = 2. -/
theorem euler_count : (14 : ℤ) - 21 + 9 = 2 := by decide

/-- The mod-2 bounding relation: the nine faces sum to zero in (ZMod 2)²¹
— the cover is a 2-boundary, the kernel half of Ward-as-geometry. -/
theorem cycles_bound_mod_two :
    ∀ e : Fin 21, ((faces.map (fun f => f.count e)).sum : ZMod 2) = 0 := by
  decide

end ClassicalRH.Confluence.CrystalDoubleCover
