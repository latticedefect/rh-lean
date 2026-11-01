# ricci_levels — proposal (written before any computation of this experiment; 2026-10-31, 21:47 EDT)

Tom, 2026-10-31: "I think it does" (that Ricci flow on the supersingular isogeny graphs carries the arithmetic), "it would
be in the thesis", "run it". The thesis ran the flow at 167 (receipts 236h/236i: 15 = 12 + 3, the golden pair entirely on
the 12-vertex core, the shed {0, 11, 12} with the two CM vertices j = 1728, j = 0) and across 86 primes for the shed type
(receipt 237: 81 % of shed vertices are pendants, "topology first, arithmetic second"). Its open threads (236 receipt):
"Surgery on the cascade primes: does the flow always produce a Z_A-core?"; the golden sector on the core at other levels was
never recorded. This run measures that.

The only computation before this file: one API probe, `BrandtModule(167).monodromy_weights()` = (2, 1, …, 1, 3, 1, 1, 1)
(vertex 0 weight 2 = j 1728, vertex 11 weight 3 = j 0), to confirm the call exists. No flow was run.

## Method (the thesis's flow, unchanged)
`thesis_final/experiments/sage/ch04_substrate/236h_ricci_flow_fixed_point.sage` and `236i_surgery_decomposition.sage`
(new-physics, read end to end 2026-10-31), reimplemented with the same choices, looped over levels:
- graph: B = `BrandtModule(p).hecke_matrix(2)`; simple graph on B[i,j] > 0 (i ≠ j); distances on that fixed graph;
- Ollivier curvature (α = 0, the walk μ_i(k) = W[i,k]/deg_i including the self-loop W[i,i]) by the W₁ LP (GLPK);
- normalised flow dw/dt = −κw on the edges, factor max(1e−6, 1 − dt·κ), rescale all of W to keep the edge total;
  dt = 0.05, κ recomputed every 50 steps, at most 2000 steps, stop when max |Δw/w| < 1e−8 between recomputes;
- surgery: an edge is dead if its final weight < 1e−4 × (edge total / number of edges); the run also records the
  largest dead and smallest live weight so the cut is visibly threshold-free (or not); components of the cut graph;
  core = the largest component, shed = every other vertex;
- 167 is included as the reproduction check: the thesis's dead edges (0,1), (2,11), (7,8), (9,12) and 15 = 12 + 1 + 1 + 1.

## Levels
Golden levels (the newform orbit with T₂ charpoly x² + x − 1; `phi_spiral` receipt): 23, 67, 107, 167, 191, 199.
Controls for P2: every other prime 11 ≤ p ≤ 311 with dim B₂(p) ≥ 5.

## Predictions (Tom's claim, made checkable)
- P1 (golden on the core). At each golden level where surgery happens, the golden pair V = ker(B² + B − I) has
  ≥ 0.99 of its squared mass (orthonormal basis of V, summed) on the core, AND more core mass than the median of the
  other cusp eigenvectors (the baseline: a core holding most vertices holds most of every vector).
- P2 (the shed is arithmetic). Over all levels with surgery: every CM vertex (monodromy weight 2 or 3, i.e.
  j = 1728 or j = 0) is shed, and the shed is enriched in CM vertices relative to their share of all vertices.
  Reported with the pendant split (simple degree ≤ 1), so topology and arithmetic are separated as in 237.
- P3 (photon fixed point). z → Perron(B_CC + B_CS (zI − B_SS)⁻¹ B_SC) converges to q + 1 = 3. CONTROL ONLY:
  det(zI − B) = det(zI − B_SS)·det(zI − B_eff(z)), so 3 is a fixed point for ANY partition with 3 ∉ spec(B_SS);
  it is computed to confirm the code and the identity, and does not count as evidence either way.
- P4 (record only, no verdict): core size at each level (is it 12 anywhere but 167?), number of dead edges,
  curvature values at the start and at the end, steps to convergence.

## What refutes it
- P1 NEG: at some golden level with surgery the golden core mass is < 0.9, or ≤ the median of the other cusp vectors.
  P1 POS: ≥ 0.99 and above the median at every golden level with surgery. Otherwise MIXED. Golden levels with no surgery
  are reported and do not count for or against.
- P2 NEG: CM vertices are shed at or below their vertex share (no enrichment), or most CM vertices stay in the core.
  P2 POS: every CM vertex shed at every level with surgery. Otherwise MIXED.
- Overall VERDICT: positive if P1 and P2 POS; negative if P1 NEG; mixed otherwise.

## Budget
Sage 10.9 (`/usr/local/bin/sage`), 15 cores, parallel over levels. Cap 60 min wall; any level past 15 min is dropped and
named in RUN.md.
