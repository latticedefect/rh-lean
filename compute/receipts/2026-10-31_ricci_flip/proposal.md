# ricci_flip — proposal (written before any computation of this experiment; 2026-10-31)

Tom, 2026-10-31: "the involution is the mechnism of energy trasnfer", "yes and connected to 111 crystal and e8 theory".
Registered as H94 in the same commit. Computation before this file: one API probe at p = 167 only
(`SupersingularModule(167).hecke_matrix(2)` is isomorphic to `BrandtModule(167).hecke_matrix(2)` as an edge-labelled
digraph, not to its transpose; the module's basis is the supersingular j-invariants in F_{p²}). No flow was run.

## Method
At the 28 strict golden primes ≤ 3600 (thesis receipt 154), run the `ricci_sign` flow (same code, same choices) on
T = `SupersingularModule(p).hecke_matrix(2)`, vertices labelled by j. Gate: at every level T must be isomorphic to the
Brandt B₂(p) as an edge-labelled digraph (then the flow is the same up to relabelling), and the surgery invariants must
equal `ricci_sign`'s (dead-edge count, component sizes, golden core mass within 1e−6). A level failing the gate is
reported and excluded. Flip: F(j) = j^p; fixed = j ∈ F_p.

## Predictions
- C0 (control, a theorem: the flow commutes with graph automorphisms): the dead-edge set and the shed set are
  F-invariant at every level. A failure is a bug, not a result.
- Q1 (H94): at every level with surgery, every shed vertex is a fixed point of the flip (j ∈ F_p).
  POSITIVE: shed ⊆ fixed at all levels with surgery. NEGATIVE: the fixed share among shed vertices is not above the fixed
  share among all vertices (pooled over levels). MIXED otherwise.
- Recorded, no verdict: each shed vertex typed as j = 0 (hexagonal, (111)), j = 1728 (square, (100)), other j ∈ F_p, or a
  swapped pair {j, j^p}; the golden pair's mass on fixed vs swapped vertices by ε; the trapped mass by type.

## Budget
Sage 10.9, 14 processes, cap 90 min.
