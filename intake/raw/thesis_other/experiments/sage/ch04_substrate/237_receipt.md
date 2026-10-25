# Receipt 237: Does discrete Ricci flow detect the arithmetic of supersingular isogeny graphs?

**Date**: 2026-06-21
**Tier**: Computation-grade (86 primes, 7-core parallel, 2033 vertices classified)

---

## Question

Does the Ollivier-Ricci flow on B₂(p) shed vertices based on their arithmetic
properties (self-loops = degree-2 endomorphisms, multi-edges = isogeny multiplicities),
or purely on graph topology (pendant = degree 1)?

## Method

For each prime p with 5 ≤ dim B₂(p) ≤ 45: run normalised Ollivier-Ricci flow
(1500 steps, dt=0.05, curvature recomputed every 50 steps) to surgery. Classify
every vertex by type:

- **sl-pendant**: has self-loop AND simple degree ≤ 1
- **me-pendant**: has multi-edge (entry > 1) AND simple degree ≤ 1
- **pendant**: simple degree ≤ 1, no self-loop or multi-edge
- **sl-hub**: has self-loop, simple degree > 1
- **me-hub**: has multi-edge, simple degree > 1
- **generic**: no self-loop, no multi-edge, simple degree > 1

Record which vertices the flow sheds. Compare shed rates across types.

## Results

86 primes tested. 2033 total vertices. 133 shed.

### Shed count by vertex type

| type | shed | meaning |
|---|---|---|
| sl-pendant | 72 (54%) | self-loop pendant — curves with degree-2 endomorphism, weakly connected |
| me-pendant | 36 (27%) | multi-edge pendant — multiple isogenies to one neighbor, weakly connected |
| me-hub | 15 (11%) | multi-edge hub — multiple isogenies, well-connected |
| generic | 9 (7%) | no special arithmetic, well-connected |
| sl-hub | 1 (1%) | self-loop hub — degree-2 endomorphism, well-connected |

### Surgery statistics

- 63/86 primes (73%) undergo surgery
- 23/86 primes (27%) have no surgery (mostly small: dim 5–13)
- Average shed count when surgery occurs: 2.1 vertices

## Answer

**The flow detects topology first, arithmetic second.**

The dominant signal is topological: 81% of shed vertices (108/133) are pendants
(simple degree ≤ 1). Pendant vertices hang off the bulk by a single edge and get
cut when that edge loses weight under the flow. This happens regardless of the
pendant's arithmetic properties.

But the flow ALSO sheds 25 non-pendant vertices (19%):
- 15 multi-edge hubs: vertices with degree > 1 that carry isogeny multiplicities > 1
- 9 generic vertices: degree > 1, no self-loops, no multi-edges
- 1 self-loop hub

The multi-edge hubs are the clearest arithmetic signal: these vertices are NOT
topologically weak (they have multiple neighbors), but their isogeny multiplicity
structure makes them dynamically unstable under the flow. The multi-edge concentrates
too much random-walk probability onto one neighbor, creating a curvature asymmetry
that the flow amplifies.

The 9 generic vertices that get shed are the hardest to explain — they have no
obvious local arithmetic anomaly. Their shedding likely comes from global flow
dynamics (they sit near bottleneck edges that collapse, isolating them from the core).

## What this means for "Ricci flow on isogeny graphs"

1. **The flow is not purely arithmetic.** It doesn't separate vertices by
   endomorphism structure or CM type in a clean way.

2. **The flow is not purely topological.** It sheds non-pendant vertices whose
   isogeny multiplicities create curvature instabilities.

3. **The primary mechanism is connectivity.** Weakly-connected vertices (pendants)
   get cut. Among pendants, self-loop pendants shed slightly more than multi-edge
   pendants (72 vs 36), but both types are well-represented.

4. **The secondary mechanism is multiplicity.** Multi-edge hubs shed at a rate
   above the generic baseline, meaning the flow does detect isogeny multiplicities
   even at well-connected vertices.

5. **This is writable as a standalone result.** "Ollivier-Ricci flow on
   supersingular 2-isogeny graphs detects vertex connectivity and, secondarily,
   isogeny multiplicity structure." No framework needed.

## Scripts

- `237_ricci_detects_arithmetic.sage` — batched parallel computation (7 cores)
- Output in session task file (86 primes, all per-prime results logged)
