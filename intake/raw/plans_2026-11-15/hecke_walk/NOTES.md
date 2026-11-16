# hecke_walk: the walk B₂(167) on the 15 curves, in Lean

rh-lean's own (2026-11-15). The viewer's Geometry page draws the Hecke step at level 167 as a walk
(`dag/viewer/geometry.html#yb-s`: a walker's cloud settling on the even state; two walkers that come home or swap
homes). Three statements on those drawings were the page's own linear algebra. Tom: "so you just made it up?",
then "Yes, prove them". This folder proves them from frozen statements.

## What is proved (`HeckeWalk.lean`, namespace `RH.YMDictionary.Walk`)

General, for a square matrix `B` reversible for weights `m` (`Rev m B`: `m i * B i j = m j * B j i`):

- `trace_pow_sq`, `trace_pow_two_mul`: `(Tr Aᵏ)² = Σ Aᵏ(a,a) Aᵏ(b,b)` and `Tr A²ᵏ = Σ Aᵏ(a,b) Aᵏ(b,a)`.
- `Rev.pow`: every power of `B` is reversible for the same weights.
- `home_ge_swap`: positive weights give `B²ᵏ(a,b) · B²ᵏ(b,a) ≤ B²ᵏ(a,a) · B²ᵏ(b,b)` (the Gram form of `B²ᵏ` in the
  weights and Cauchy–Schwarz), over any linearly ordered commutative ring.
- `rowSum_pow`, `pairing_symm`, `cusp_mulVec`, `contract_pow`: with row sums `c` and a one-step bound `K` on vectors
  mass-orthogonal to the constants, `t` steps are bounded by `Kᵗ` and keep the vector mass-orthogonal.
- `cloud_forgets`: starting on `s`, the chances `Bᵗ(s,j)/cᵗ` are within `(K/c²)ᵗ (M/m s − 1)` of the even state
  `m j / M` in the squared distance `Σ (q j − π j)² / π j`.

At level 167 (`brandt167`, `mass167`, and their real copies `B167`, `m167`):

| Statement | What it says | Frozen statements used |
|---|---|---|
| `home_count167`, `swap_count167` | the two counts: `(Tr Bᵏ)²` and `Tr B²ᵏ` | none (identities) |
| `home_ge_swap167` | at `2k` steps, a swap is at most as likely as both coming home, for every pair of homes | `brandt167_selfAdjoint` |
| `form167` | one step multiplies the weighted square of a mass-orthogonal vector by at most 8 | `ramanujan167_form_nonneg`, `brandt167_selfAdjoint` |
| `contract167` | `t` steps: at most `8ᵗ` | the above, `brandt167_row_sum` |
| `cloud_forgets167` | the cloud's squared distance from the even state is at most `(8/9)ᵗ (83/m167 s − 1)` | the above, `mass167_sum` |

The page's readout is the distance itself, so its rate is `2√2/3 = √(8/9)` a step.

## What it does not say

- Nothing about `ζ`. This is one finite level and one Hecke prime. The open input of the row "Yang–Mills positivity"
  in `dag/STATE.md` is unchanged.
- `form167` is Ramanujan at 2 as a bound on the step. It needs no spectral theorem: the sealed form
  `83 · M (8 − B²) ≥ 0` off the photon already is that bound once `B` is moved across the pairing.
- No rate better than `8/9` is claimed; the matrix's own second eigenvalue is not in Lean.

## How it was checked

- Lean MCP (`lean_diagnostic_messages`) on the file: no errors, no warnings.
- `lean_verify` on `cloud_forgets167`, `home_ge_swap167`, `home_count167`, `swap_count167`: axioms
  `propext`, `Classical.choice`, `Quot.sound`; the source scan found nothing.
- From the repository root, against the repository's own build (the file imports the frozen `Theorems.Thm_…`
  modules, so they must be built):
  `lake env lean intake/raw/plans_2026-11-15/hecke_walk/HeckeWalk.lean > intake/raw/plans_2026-11-15/hecke_walk/HeckeWalk.out`
- Before the proof, the same three statements were checked numerically on the sealed matrix in the page: the counts and
  `home_ge_swap` exactly in integers for `n = 2 … 512`, the cloud's bound in floating point for 15 starts and 33 steps.

Intake only: not built by `lake build`, not in the DAG, not in `dag/intake_graph.jsonl`. No door applies these results
to `RiemannHypothesis` (`dag/backlog.tsv`: `no route`), so the file is not sealed.
