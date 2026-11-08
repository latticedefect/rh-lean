# Next: apply the count law to the exact complementary signed source

This handoff activates after V169's independent reviewed release. Recover
canonical state and exact source statements; preserve old releases/branch.
Do not repeat the now-proved rank/derivative/cover/box/ordered-count arguments.

V169 proves: for every m>=1 and fixed b:ShellIndex m with not
V159.preservingProfile m hm b, exists C>=0 before every n>=1 such that the
unchanged V158.outerCount n hn m hm b <= C*n². The actual constant comes from
the original-coordinate cover, with physicalVec b.1 and raw12sqrt(n) preserved.
No arbitrary-varying-outer uniformity or denominator estimate follows.

Read V158.SignedCoefficient and V159.ProfileBaseline exact source definitions.
The complementary numerator in e_n is
  (1/shellCard 3) * sum_(b:S3) [nonpreserving b] outerCount_b(n)
  - (1/shellCard 2) * sum_(b:S2) [nonpreserving b] outerCount_b(n).
These are two specific finite complete outer shells, with both signs and full
multiplicity. After checking relevant saved finite-family/sum and residual
suppliers, aggregate the fixed-outer constants on THESE shells. Prove a single
constant K>=0 before all n>=1 bounding the absolute numerator by K*n², and
apply it to the existing e_n with its EXACT denominator
  shellCard n * collisionNormalization n.
Use known positivity; do not silently delete either factor or claim decay.
The intended first residual inequality is
  abs(e_n n hn) <= K*n² / (shellCard n * collisionNormalization n).
This is not an independent signed reader bound.

Then inspect the historical exact shell/collision-count evidence for an actual
universal lower bound on that denominator before choosing a new proof task.
Reuse the already proved V115 CollisionNormalization.lean theorem
DesertOctavian.collisionNormalization_two_le (n>=1). V159/NEXT_TARGET.md
records this supplier and warns that V115 ShellGrowth is a quartic UPPER bound;
it does not prove the proposed shellCard n>=240*n³ lower bound.
Do not infer growth from numerical data or reuse an inapplicable lattice count.
A useful lower law must retain the actual shell lattice and normalization,
cover every n>=1 including prime powers, and be fully Lean formalized. Only
then can decay/original-weight summation be assessed. No particular denominator
exponent or signed estimate has been assumed by V169.

Keep baseline value/sign/nonzero certification and actual-height remainder
separate. Preserve all prime powers, weights/taper/cuts/height, physical scale,
literal factor order, both signs and multiplicities. The three RH duties remain
open: uniform H-G transfer, independent signed every-height control, exact
moving-height implication to Mathlib RH. Calculations guide discovery only;
completion requires default-limit Lean, permitted transitive axioms, clean
reproducible builds and fresh independent review. Update minimal map/graph and
canonical state before yielding/compaction. No successor or job is launched here.
