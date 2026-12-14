# vertex_walks — 2026-12-14

Tom, 2026-12-14: "put it all in the tree"; for this module, "Yes, build them" (the closed walks at a vertex of a
Brandt graph, `new-physics/fresh_start` notes 67–70, item 3 of `intake/raw/plans_2026-12-14/fresh_start_dig/LOOKED_AT.md`).

The Lean is `Vendor/Whole/Dec14/VertexWalks/VertexWalks.lean` (`RH.VertexWalks`). This run checks its statements
numerically against Sage's Brandt modules and re-derives the reader's numbers (`walks.py`, `checks2.py` §4). Before this
run, the reader's own `walks.py` was run once (same Sage) and a plain-Python check of the ballot identity on the tree's
`B167` and `B₂(83)` was made while writing the Lean; both agreed with what is proposed below. Earlier receipts touching
`B₂(167)` traces: `2026-12-14_gap_survival` (the trace ladder, `Tr p₆ = 144`).

## Proposal (written before the run)
- QUESTION: (1) Is `heckeMat 2 B j` (the recursion `T·T_{2^j} = T_{2^{j+1}} + 2T_{2^{j−1}}` from `B = B(2)`) Sage's
  `BrandtModule(p).hecke_matrix(2^j)` for `j ≤ 9` at p = 83, 167, 197, 263, 349, as whole matrices? Are the tree's
  `B167` and `Cert83.brandt` Sage's `hecke_matrix(2)`? (2) Does `Bᵏ = Σ_j m(k, j) 2^{(k−j)/2} T_{2^j}` hold as whole
  matrices for `k ≤ 12` at all five levels? (3) At vertex 0 of each level: `(T_{2^j})₀₀` for `j ≤ 9`, `(Bᵏ)₀₀` for
  `k ≤ 9`, the first `k` where `(Bᵏ)₀₀` leaves the universal `1, 1, 3, 5, 15, 29, 87, 181, 543`, and the class number.
  (4) At 167, in the mass-symmetrised basis: the vertex-0 weight of the photon, the total matter weight, the largest
  matter `|λ|`, and `|(Bᵏ)₀₀ − 3ᵏ·3/83|` against `(80/83)(2√2)ᵏ` for `k ≤ 60`; `(Bᵏ)₀₀/3ᵏ` at large `k` against `3/83`
  and the notes' `1/15`. (5) `checks2.py` §4: `Tr T_{2^k}` on `M₂(Γ₀(167))` for `k ≤ 6` against `Tr heckeMat 2 B167 k`.
- HYPOTHESIS: (1) yes at all five levels, and the tree's matrices are Sage's. (2) yes. (3) class numbers 8, 15, 17, 23,
  29; every level universal through `k = 4` (so `(B⁴)₀₀ = 15` at all five); departures at k = 5 (83), 6 (167), 5 (197),
  8 (263), 6 (349). (4) photon weight `3/83` (to 1e−12), matter weight `80/83`, matter `|λ| ≤ 2√2`, bound holds at every
  `k ≤ 60`, and `(Bᵏ)₀₀/3ᵏ → 3/83`, not `1/15`. (5) `Tr = 15, 4, 20, 18, 38, 60, 144` both ways.
- REFUTES: any of (1)–(5) failing. Stop (a Lean statement contradicted): (2) fails for any `k`; at 167 `(T_{2^j})₀₀` for
  `j ≤ 9` is not `1, 1, 1, 1, 1, 1, 5, 9, 13, 33`, or `(Bᵏ)₀₀` for `k ≤ 9` not `1, 1, 3, 5, 15, 29, 91, 189, 611, 1341`;
  at 83 `(T_{2^j})₀₀` for `j ≤ 5` not `1, 1, 1, 1, 1, 5`; the photon weight differs from `3/83` beyond 1e−12; the bound
  fails at some `k`.
- NODES: (none)

## Run
- command: `sage -python compute/sage/vertex_walks/vertex_walks.py > compute/receipts/2026-12-14_vertex_walks/log.txt`
- python: Sage's Python 3.14.3 with numpy 2.4.4 (SageMath 10.9, 2026-05-04)
- machine: Darwin arm64
- repo commit: 71835e58f597a7168d4f9256bfff887d9d308e3c (script, Lean module and this file uncommitted at the run)
- parameters: levels p = 83, 167, 197, 263, 349 (`BrandtModule(p)`, Sage's class ordering, vertex 0 its first class);
  `heckeMat` compared for `j ≤ 9`, the ballot identity for `k ≤ 12`, both as whole integer matrices; the tree's `B167`
  and `Cert83.brandt` read from `Definitions/Def_RH_Thesis_Framework_Brandt.lean` and `Definitions/Def_RH_Thesis_Cert83.lean`;
  the spectral part in double precision (`numpy.linalg.eigh` on `S = M^{1/2} B M^{−1/2}`, `M = diag(mass167)`), the
  bound for `k ≤ 60` in exact rationals against a 300-bit `(80/83)(2√2)ᵏ`; `ModularForms(Gamma0(167), 2)` for (5)
- wall time: 0.6 s (4.8 s with Sage start-up)
- log: log.txt; one run
