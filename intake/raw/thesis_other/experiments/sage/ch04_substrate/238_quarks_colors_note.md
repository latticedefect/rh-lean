# Note 238: Quarks, colors, and the (5,5,2) chromatic split

**Date**: 2026-06-21 (late session)
**Status**: Active investigation — chase in progress

## Finding

The 12-vertex core from Ricci flow surgery on B₂(167) is 3-chromatic.
The 3-coloring is NOT uniform: color classes are (5, 5, 2), not (4, 4, 4).

- Color 0: vertices {1, 4, 6, 9, 13} (size 5)
- Color 1: vertices {2, 3, 5, 7, 14} (size 5)
- Color 2: vertices {8, 10} (size 2)

Two "fat" color channels and one "thin" one.

## Orbit-b localization

The meson spectrum (orbit-b eigenvectors) splits by surgery:
- IR modes (core > 70%): λ = −2.549, −2.430, −1.189, +0.466 — heavy, confined
- UV modes (shed > 50%): λ = −0.068, +1.559, +2.412 — light, near photon

## Chiral block

The 4 chiral vertices {0, 1, 2, 11} split 2+2 across surgery:
- Shed: {0, 11} (the pendants)
- Core: {1, 2} (degree-2 boundary vertices)

## UPDATE: The (4,4,4) partition EXISTS

612 total proper 3-colorings, of which 144 (= 24 × 6) achieve (4,4,4).
The (5,5,2) from the canonical coloring is one valid partition; the (4,4,4)
is another. The core supports BOTH — 24 distinct equal-partition colorings.

One (4,4,4) partition (the Miller planes):

| Plane | Vertices | Reading |
|---|---|---|
| P0 (red) | {1, 4, 7, 10} | σ₁ = 4 vertices |
| P1 (green) | {2, 3, 5, 13} | σ₁ = 4 vertices |
| P2 (blue) | {6, 8, 9, 14} | σ₁ = 4 vertices |

Inter-plane edges: P0↔P1 = 6 = Z_B, P0↔P2 = 5 = S, P1↔P2 = 5 = S.
Total: 6 + 5 + 5 = 16 = σ₁² = 2·rank(E₈).

The coupling asymmetry (6, 5, 5) has ratio 6/5 = Z_B/S — the Kerr
horizon shadow ratio (§4.1.4). One color pair is more strongly coupled
(the backbone pair); the other two are symmetric at the hypotenuse level.

Shannon reading: three color channels with bandwidths (6, 5, 5).
Channel capacity is proportional to coupling. The strongly-coupled
pair (P0↔P1) can exchange more information — it's the "gluon-rich"
channel. The total bandwidth σ₁² = 16 is the square of the Brandt trace.

## Orbit-b on the planes

Each orbit-b eigenvector preferentially localizes on one plane:
- λ = −1.189 → P0 (37%) — a "red" mode
- λ = −1.326 → P1 (37%) — a "green" mode
- λ = −0.068 → P2 (26%) — a "blue" mode

The quarks are the orbit-b eigenvectors projected onto Miller planes.
Color assignment comes from the geometry, not a label.

## To chase (updated)

- The 24 distinct (4,4,4) colorings: do they form a group? Is it S₄?
  (24 = 4! = |S₄|, which would make the colorings the permutation group
  on σ₁ = 4 objects)
- The (6, 5, 5) asymmetry: does it map to the gluon self-coupling?
- Do the orbit-b modes on each plane give the quark mass ratios?
- Shannon entropy of the (6/16, 5/16, 5/16) coupling distribution
- The Bekenstein vertex (14) sits on P2 (blue) — the thin color in (5,5,2)
  but on P2 in (4,4,4). Does its plane assignment matter for entropy?
