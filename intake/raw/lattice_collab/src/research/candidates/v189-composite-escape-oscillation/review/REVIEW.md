# Independent V189 review

**PASS at the stated ambient amplitude and derivative scope.** Reviewer
`/root/v189_review` did not author or modify the frozen proof. The reviewed
source is `CompositeEscapeOscillation.lean`, SHA-256
`d7972ca8940d0ae77141ff9fcbca6ce1f3833c7e1af1c3203ddbc160b9ee9abf`.
`VALIDATION.json` records the author freeze, exact declarations, comparisons,
supplier identities and permitted transitive axioms.

The definitions at source lines 14 and 44 independently give
`a_rs=(v_r*E_s-v_s*E_r)/2` and `B_rs=a_rs*exp(+I*t*actual_phi)`.
Every ordered `r,s:Fin 8`, including the diagonal, is quantified. There is
no second cutoff, changed phase, distinct-index premise or empirical input.
The unchanged E, P, Q and C are V188, V180 and V181 objects, respectively;
C has orientation `P*dQ-Q*dP` and the actual phase is `(log Q-log P)/8`.

The coefficient is globally smooth for every real epsilon. B is globally
smooth for every epsilon>0 and real t, including zero and negative t.
Neighborhood vanishing at C=0 comes from V188; V185 supplies profile-zero
implies C=0. The derivative-zero conclusions are equalities of the full real
continuous linear maps. No differentiability of the phase at a profile zero
is asserted. The product rule at line 88 uses V181's actual `HasFDerivAt`
and precisely `(8*P*Q)^-1 • innerSL C`, with only explicit P,Q nonzero.
It includes regular stationary C=0 and holds for every real epsilon.

All eight sphere endpoints retain every positive shell and use the original
P=`sphereFieldNorm(returnMap(outerMap y))` and Q=`sphereFieldNorm y`.
The integrand identity also includes profile zeros. Independent inspection
of physicalVec, V180, ShellProfile, CollisionCore and Shared confirms k/12,
both appearances of b, both inverse norms, and literal R_j after R_i after
A_b. These are ambient function/derivative restrictions at y.val.

Fresh offline Lean 4.28.0 validation passes all 14 targets at default limits.
Every source/object/log triple matches the author, and all 251 available
upstream identities are hash-verified. Complete defining-module selection
covers 21 public, zero private and three generated constants, irrespective
of namespace. All 24 transitive axiom sets are permitted; no admissions,
custom axioms, native shortcuts or raised limits occur. Independent compiled
inspection checks all 24 types and 15 exact suppliers. Full logs and the
unabridged reviewer build record are retained here.

No corrections or missing suppliers remain at this scope. No nonmatch or AE
premise is used. Frame sums, manifold derivatives, IBP, cost, decay and signed
height/reader estimates remain outside this result. The actual-height
connection is already proved and is preserved. Uniform transfer, independent
signed control and exact RH implication remain three separate open duties.
Root owns integration and the focused commit/push; no successor was started.
