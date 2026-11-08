# V228 product blindness (author record)

Evidence level: `lean_candidate`. Independent nonauthor review is pending; this
author record is not acceptance. Structural only: moves no RH node, supplies no
signed bound, growing-height statement or RH implication.

Author build `.build/v228-author-01/BUILD_RESULT.json` (PASS): 12 fresh targets
(the 10-module formal/modern import closure OriginalOctavians24, OctavianTypes,
ClockAlgebra, OperatorLaw, MetricCoordinates, ClockGeometry, OctavianLattice,
PhysicalLifts, LatticeIntegral, LatticeClosure, then ProductBlindness, Audit) in
the offline image `sha256:615d1fbc...`, network none, default limits, against the
251 hash-verified modules of `.build/source-rebuild-final-2026-10-31`. The 10
rebuilt closure objects and logs are byte-identical to that upstream build. All 11
INPUTS.json pins match. ProductBlindness.log is empty (no warnings). The
defining-module audit covers all 101 constants of module ProductBlindness; each
depends only on a subset of propext, Classical.choice, Quot.sound.

## Statements (namespace DesertOctavian.V228)

`polar u v := normSq (u + v) - normSq u - normSq v`; `e0 := ![1,0,0,0,0,0,0,0]`.

- (1) `carry_blindness` (every CommRing R, all a b w):
  `polar (star a (star b w)) w = polar (star (star a b) w) w` and
  `polar (star (star a b) w) w = 2 * (star a b) 0 * normSq w`.
  Route: adjoint `polar (a x) y = polar x (ā y)` (from `V133.weightedInner_star`),
  polarized `normSq_star` in the left factor, `star x e0 = x`, `star e0 w = w`.
- (2) `unitList : List VecZ`, 240 literal coefficient vectors `c` in the original
  `octB`/`latticeVec` coordinates (the octavian `physicalVec (latticeVec c)`), in
  lexicographic order. `unitList_length = 240`, `unitList_nodup`.
- (2c) `mem_unitList_iff : c ∈ unitList ↔ latticeN c = 1` (completeness, done):
  `latticeN_expand` writes `144 latticeN c` as `Σ w_i k_i²`, `k = latticeVec c`
  triangular in `c`; `mem_candidates` bounds each `c_i` given `c_<i`;
  `candidates_filter` (kernel) filters the 4457-element box to `unitList`.
  `shell_one_eq : shell 1 = (unitList.map latticeVec).toFinset`,
  `shell_one_card : (shell 1).card = 240`.
- (2a) `starZ_latticeVec : starZ (latticeVec c) (latticeVec d) = 12 • latticeVec
  (latticeProduct c d)` (scale-12 coordinates; `latticeProduct` is the
  LatticeClosure supplier with `physical_latticeProduct`). `unit_left_perm`,
  `unit_right_perm`: for `c ∈ unitList`, `unitList.map (latticeProduct c)` and
  `unitList.map (latticeProduct · c)` are `List.Perm` of `unitList`;
  `unit_conj_perm` for `conjCoefficients`.
- (2b) `degree8_certificate`: `Σ_{r,s,t ∈ unitList} polarC r (conjCoefficients
  (latticeProduct s t))^8 = 35942400` (integer, `polarC c d = latticeN (c+d) -
  latticeN c - latticeN d`); `degree8_certificate_phys` the same in ℝ with
  `polar (P r) (octConj (star (P s) (P t)))`, `P = physicalVec ∘ latticeVec`;
  `degree8_certificate_shell` the same as a triple Finset sum over `shell 1`
  with `physicalVec k`. Normalization: `polar` of two physical units lies in
  `{-2,…,2}`; no rescaling of 35942400 is needed. Intermediate:
  `sum_polar_row : Σ_u polarC r u^8 = 624` for each unit `r`,
  `degree8_pair_sum = 149760 = 240·624`.

## Deviation from the packet route

The packet route evaluates the 57600-term pair sum by kernel computation. This
proof instead reduces each row to the identity row by the isometry
`polarC (r a) (r b) = latticeN r · polarC a b` and `unit_left_perm`, so only the
240-term sum `sum_polar_oneC = 624` is computed by the kernel. The proved
statements are unchanged. Kernel computations use `decide +kernel` (kernel
reduction, no native code).

## Reuse

Unchanged suppliers: `latticeProduct`, `physical_latticeProduct` (LatticeClosure),
`V133.weightedInner_star`, `V133.normSq_add`, `V133.weightedInner_smul_right`
(OperatorLaw), `normSq_star`, `star_octConj_left`, `normSq_octConj`,
`star_intCast`, `star_smul_left/right` (ClockAlgebra), `latticeN_eval`,
`latticeVec_conj`, `mem_shell`, `physicalVec_norm`. New helpers duplicated
locally: `star_add_left` (private or namespaced versions exist in LatticeClosure,
Defect, QuadraticBranch) and the right cancellation `star_star_octConj_right`.
