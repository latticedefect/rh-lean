# V175 next target: the full mixed-reader decomposition

After the independent V175 release, the literal coefficient-gate identity and
uniform original-weight arithmetic correction are supplied. Do not repeat
V158/V159's coefficient split or V174/V175's growth, decay and summation.
Read analysis/root/FULL_READER_LOOKUP.json and its exact hashed sources.

Define actual correlations from V158 JointHistory, originalMap, insertedMap,
and returnMap using the existing sphereClock and probability sphereMeasure:

    J(n,h,i,j,t) = integral conj(g_t(originalMap h y))
                          * g_t(returnMap n i j (insertedMap h y)) dμ(y).

Keep both signs, complete S₂/S₃ histories and all ordered i,j in S_n. Preserve
literal map composition, unitI insertion and the physical k/12 conventions.
Let D=r₂*r₃*r_n*L_n, with exactly ONE inverse return-shell cardinality, and
chi_n(t)=exp(I*(-t*log n)). Define F_n as chi_n/D times the complete signed
correlation sum. Independently define etaHat_n as 1/D times the same sum
restricted to the complement of the literal fullProfileMatch predicate.
Do not define etaHat by subtracting the identity being proved.

First prove actual integrability and matched-profile correlation=1, using
the phase's norm-one/measurability laws and probability measure. Then prove
for every n≥1 and real t:

    F_n(t)=chi_n(t)*((V158.signedHistoryCoefficient n):Complex+etaHat_n(t)).

Define U and etaGate by taking the real part of their original gateWeight
sums over Finset.Icc 2 floor_nat(X). Preserve every prime power and dependent
positive-index proof; show any zero totalization is outside the support.
Prove, for all real X,t,

    U(X,t)=V175.coefficientGate(X,t)+etaGate(X,t)
          =c_id*originalMangoldtGate(X,t)+residualGate(X,t)+etaGate(X,t).

V175 bounds only residualGate. This is an identity target, not an off-profile
height estimate or an independent reader bound. A finite complementary sum
is not automatically atom-free; do not identify a_n as the whole zero-frequency
atom without a separate nonidentical-profile level-set proof.

The direct phase definition uses the existing total Real.log convention. If
claiming equivalence with a literal physical norm-ratio return, prove the
transformed-input almost-everywhere nonzero/phase transport and exact order;
NaturalReturn.physicalEndpoint_phase_ae cannot silently change its input.
The paper t=0 obstruction is scoped to this reader, not all future readers
or large-height estimates. Do not repeat finite calibration scans.

Keep c_id symbolic until its value/sign is separately proved. If negative,
upper control of G requires lower control of U plus the correctly oriented
error estimate. Actual height remains; uniform H−G transfer, independent
signed control and exact moving-height implication to RH stay distinct.
Require intended-object Lean, default-limit fresh builds, standard transitive
axioms and independent nonauthor review. Preserve branch/ and frozen releases;
update minimal map, dependency graph and durable coordinator handoff.
