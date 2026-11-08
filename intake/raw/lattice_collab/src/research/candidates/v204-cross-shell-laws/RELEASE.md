# Accepted V204 actual norm-ratio-five cross-shell family

**Lean verified with independent intended-object review.** V204 proves the actual two-parameter family X=(-3t,0,0,0,0,0,s,t), Y=(-3s,0,0,0,0,0,-5t,s). For all real s,t, their norms are N=3*(s^2+5*t^2) and 5*N; the four original quadratic forms after literal octavian multiplication transform by (5,-5,5,-5), and fieldNormPoly transforms by 625. The exact mechanism is star(Y,v)=fieldMul(a,tau(star(X,v))), where a=sqrt(2)+i*sqrt(3) has norm 5 and all three cm forms zero, and tau flips original coordinates 1,3,5,7; fieldMul and star remain distinct operations. For (s,t)!=(0,0), the full normalized profiles agree on every real input and their original sphereClock values agree at every real height on the entire sphere; when s*t!=0 their common profile is nonidentity. Integer parameters have explicit original lattice coefficients and physical k/12 lifts. At s=t=1, actual ShellIndex 18 and ShellIndex 90 members have equal profiles on the entire ClockSphere and equal original sphereClock at every real height, including profile zeros; at sphereOne both profiles are 49/81, proving nonidentity. Their rational norm ratio is 5, and for d in {1,2,3,6} and every rational r, 5!=d*r^2. This refutes the restricted-squareclass conjecture at this explicit actual witness. It proves no distinct-prime or coprime shell collision, full-shell gate law, independent signed bound or RH implication. V200 transfer, V201 negativity, V202 polynomial noncollapse, V203 shell ratio/phase lock and actual height remain proved. EF necessity/parity deductions and coprime first-moment or clock-obstruction screens retain their external/paper status.

The proof uses universal original-coordinate identities, the actual lattice
coefficient and physical-lift maps, and literal V158 shell maps. The 18/90
witness has the same full profile on the sphere at every real height; its
value 49/81 at sphereOne excludes identity. The rational-squareclass theorem
is explicit. External symbolic matrices and empirical shell screens are not
premises of these Lean statements.

[CrossShellFamily.lean](CrossShellFamily.lean), [CrossShellWitness.lean](CrossShellWitness.lean).
[Independent review](review/REVIEW.md), [validation](review/VALIDATION.json),
[complete axiom audit](evidence/Audit.log).
All 3 fresh source/object/log triples match; 251 baseline module
identities match. All 75 defining-module constants
(49 public, 0 private,
26 generated) pass complete standard-axiom audits at default
limits, including generated constants. No empirical premise occurs.

Actual height, V200 original uniform transfer, V201 negative baseline,
V202 polynomial noncollapse and V203 shell ratio/phase lock remain proved.
The collision uses norms 18 and 90; it makes no distinct-prime/coprime or
complete-shell weighted claim. The independent signed mixed-reader lower
bound, signed H/G upper control and exact moving-height RH implication stay
separate and open. EF necessity and valuation parity remain paper deductions;
first-moment factorization and clock-obstruction screens remain external/paper.

Frozen author/discovery artifacts retain author-stage history; RELEASE/current STATE record
acceptance. No successor is launched by integration.

After a fresh baseline build, reproduce with:

```sh
python3 research/candidates/v204-cross-shell-laws/check.py --output .build/v204-native
```

In shared motu, check the driver before recovery and every write. Immutable
pins remain enforced; NEXT_TASK is historical navigation. Focused commit and
verified normal push precede any further proof unit.
