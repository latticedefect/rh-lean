# V303: finite unequal-split representation

Status: accepted at its stated finite scope. Both fresh 34-module builds, the 246-constant axiom audit, independent mathematical review and publication projection review pass. RH remains open.

For a finitely supported real kernel k, the unit constructs coefficients on all positive pairs a,b with a+b≤L. Their floor-carry rows reconstruct k(d) for every positive integer d, including 1, even columns and columns beyond support. The hypotheses are explicit: L≥4, even L for the published endpoint, k(1)=0, zero total, and zero extension outside 1,…,L−1.

The Euclidean prefix construction gives the stronger internal cost bound 24 L TV(k). The public theorem `universal_unequal_split_representation_bound` retains the previously agreed bound 12(2+4/log 2)L TV(k). The proof uses exact finite divisor inversion and centered dilations, not an estimate for Möbius cancellation.

`actual_unequal_split_representation_variation_bound` applies to the literal V298 zero-extended projected kernel at integer x≥256 and width 2 or 4. It keeps both boundary jumps and bounds the representation cost by 12(2+4/log 2)w(3J0+2M0)√x. This is a square-root bound, not the all-real, all-epsilon subpower bound `ProjectedTwoWidthBound`. No RH node is closed.

The eight source modules follow the construction: definitions, prefix representation algebra, divisor dictionary, actual-kernel variation, Euclidean induction, centered dilations, general variation reconstruction, and final assembly. `UnequalSplitAudit.lean` checks the exact target types and inventories all owned compiled constants, including private/generated declarations.

Authors: Codex (definitions, actual-kernel hookup, variation reconstruction and assembly), Claude (divisor dictionary and centered dilations), and Antigravity (prefix algebra and Euclidean induction), using separate bounded workers. Independent reviewer: `/root/v303_acceptance_review`.

See [reproduction](REPRODUCE.md), [source provenance](SOURCE_PROVENANCE.json), the [author audit](evidence/AUTHOR_AUDIT.json), and the final review in `review/`. Historical development paths/hashes and native runtime paths are provenance, not required checkout locations. Compiled objects and dependency caches are intentionally omitted from publication.
