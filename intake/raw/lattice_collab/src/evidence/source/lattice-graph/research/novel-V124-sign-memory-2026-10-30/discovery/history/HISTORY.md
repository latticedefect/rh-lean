# V124: transport memory, local response and complete-shell compensation

2026-10-30. **Paper arguments and exact external arithmetic only.** No new
Lean proof, completed signed estimate, full inserted-source calculation or
RH claim is made here. Root owns the complete-class enumeration. This worker
owns only this directory and independently recomputed its 32 retained paths.

## First useful result: equal endpoint operators, unequal interior insertion

Use the actual `star`, physical octavian lattice and normalized left maps
`R_u=L_u/sqrt(normSq u)`. Coordinates below are in the original field basis.
Set

    a=1+i, a'=1-i, b=sqrt2+i, c=sqrt2-i, e=sqrt2-1,
    h=L_i, y=1+sqrt2+sqrt3, y*=weigh(y/sqrt6).

Their norms are respectively 2,2,3,3,3,1,6; thus y* is an actual
`ClockSphere` point. The literal original multiplication table gives **map
identities**, not merely equality of their values at y:

    L_b L_a = L_a' L_e,       L_c L_a' = L_a L_e.       (1)

The normalization on both sides is sqrt6. For each epsilon,eta in {+1,-1},
form the following **16 indexed histories**, retaining duplicates:

| Sign | First applied lift | Second applied lift | Four sign choices |
|---|---|---|---|
| + | epsilon*a | eta*b | epsilon,eta independently |
| + | epsilon*a' | eta*c | epsilon,eta independently |
| - | epsilon*e | eta*a' | epsilon,eta independently |
| - | epsilon*e | eta*a | epsilon,eta independently |

For each sign choice, pair the first positive row with the first negative
row and the second positive row with the second negative row. Equation (1)
identifies each pair's full ordered map, since both gain epsilon*eta.
Consequently their **signed measure on endpoint transformations is zero**.
In particular, for every test function f, input z and common exterior maps
A,B of the appropriate types,

    sum_histories sign(history) f(A W_history B z) = 0. (2)

This holds before selecting a field clock or height. It is stronger than a
sum of matrices being zero: each individual endpoint map has equal positive
and negative multiplicity. A sum of matrices alone would not imply (2) for
nonlinear f. It is also stronger than cancellation only after grouping equal
field-norm profiles.

Now insert the **same actual unit lift h between the two recorded factors**.
It is not a common exterior composition. At y*, exact arithmetic gives

    Q(R_b h R_a y*)   = Q(R_c h R_a' y*) = 961/6561,
    Q(R_a' h R_e y*)  = Q(R_a h R_e y*)  = 49/81.      (3)

Here Q is the actual sphere field norm. Every independent sign choice has
the same value because Q is homogeneous of even degree8. Thus the inserted
16-history signed value histogram has mass +8 at 961/6561 and -8 at 49/81.
In particular,

    sum_histories sign(history) Q(W_inserted y*)
        = -24064/6561 != 0.                            (4)

The unnormalized images needed for (3) are particularly small:

    b*(i*(a*y))    = [ 1,-2,-1, 1, 1,-2, 1,-1],
    c*(i*(a'*y))   = [-1, 2, 1,-1, 1,-2, 1,-1],
    a'*(i*(e*y))   = [-3, 0,-1,-1,-3, 0, 1, 1],
    a*(i*(e*y))    = [ 3, 0, 1, 1,-3, 0, 1, 1].

The normalized actual output is each displayed vector divided by6: one
sqrt6 comes from the two shell lifts and one from the input. This removes
radicals from the final field-norm computation.

This is the bounded memory witness: the complete endpoint map is sufficient
for all exterior continuations but is insufficient for interior insertion.
No dynamics transforms the zero endpoint operator into a nonzero operator;
the insertion acts on the retained factorization and defines a different
operator. Equations (1)--(4) are a concrete proposed Lean theorem, with no
assumed noncommutation, missing signed estimate or class-completeness premise.

### Exact intended-object suppliers

In the physical `octB/12` basis, integral coefficient witnesses are:

| Element | Eight integral lattice coefficients |
|---|---|
| a | [2,0,0,0,1,0,-1,0] |
| a' | [2,0,0,0,-1,0,-1,0] |
| b | [0,4,0,-6,1,26,16,15] |
| c | [0,4,0,-6,-1,26,16,15] |
| e | [-2,4,0,-6,0,26,17,15] |
| i | [0,0,0,0,1,0,0,0] |
| y | [2,4,6,18,-3,-70,-45,-41] |

Use V115 `ClockAlgebra.lean` (`star`, `fieldNormPoly`, scaling),
`OctavianLattice.lean` (`latticeVec`, `IsOctavian`, `mem_shell`,
`fourSquareLift_*`), `PhysicalLifts.lean`, `ClockGeometry.lean` and
`SphereMeasure.lean` (actual sphere, `sphereFieldNorm`, `sphereClock`).
V123 `MixedProfile.lean` already supplies a,b and their physical-model
conventions; its integrality/filter remains valid. Signs stay inside their
original complete shells. No enumeration is needed to prove membership or
the finite16-history identities. A formal theorem about this explicit list
does **not** prove that it exhausts a class in the complete source.

Suggested smallest Lean bundle: define these actual vectors and finite
indexed histories; prove membership/norms and the two universal map
identities (1); deduce (2) for common sphere contexts; prove the four actual
sphere evaluations (3), and then the literal nonzero signed field-norm sum
(4). An exponential or L2 conclusion can follow separately; it is not needed
for the memory witness.

## Connection to root's complete source count and actual weights

Root's `../counts/certified-counts.json` reports that the first V123 excluded
profile has exactly these8 positive and8 negative histories among the two
complete (2,3) orders. It supplies a complete external search followed by
full polynomial equality checks. That exhaustiveness is **exact external**,
not Lean. Independently reading all32 retained records, this worker rebuilt
every raw8x8 matrix directly from original `Octavians24.lean`: each of the
two selected classes has four distinct raw matrices, each with2 positive and
2 negative histories. The common physical matrix scale is1/(144*sqrt6).
`check_history.json` retains all matching histories and every inserted value.

The second target's16 histories also cancel as an endpoint measure. After
the same interior h insertion their **value histogram at y*** cancels; no
global inserted-profile or operator cancellation is claimed for that target.
The combined32-history value response at y* therefore equals (4).

The original probability normalization is1/(r2*r3)=1/(2160*6720) per path.
Each selected class has positive mass and negative mass1/1814400, and zero
net mass. Under square-root shell normalization each sign has mass
8/sqrt(r2*r3). The norm-n return's path coefficient remains1/(r_n L_n);
the off-diagonal source/return denominator is r2*r3*r_n*L_n. Zero endpoint
measure remains zero after any of these common rescalings and for every
actual height and target shell, including each prime power.

For reference only, the exact V115 convention is

    sphereClock(t)(z)=exp(-i*t*log(Q(z))/8).

Thus the inserted16-history probability-normalized pointwise response is

    [exp(-i*t*log(961/6561)/8)
       -exp(-i*t*log(49/81)/8)] /1814400.               (5)

This is a paper consequence of (3) and the definition, not a Lean result.
It vanishes at t=0 and at a discrete set of heights, so it is **not** an
every-height signed gain. The selected subfamily need not survive the
remaining complete-shell source. A future comparison still retains

    w_n(X)=Lambda(n)/sqrt(n)*(1-log(n)/log(X)),
    c_n(t,X)=w_n(X)*cos(t*log(n)),  2<=n<=floor(X).

Neither these weights nor the actual clock may be replaced by the positive
field-norm response. No full-source calibration, signed bound, uniform
transfer or RH implication follows.

### Complete-shell compensation: this insertion preserves the full source

The complete-source diagnosis is decisive. V112
`operators/OPERATORS.md` §§1,3 already proves on paper the Moufang identity
`L_u L_x L_u=L_((u*x)*u)` and complete-shell triality intertwining; its final
section already records finite-clock-stabilizer invariance of commutators.
For the present pure unit i, H=L_i has H^-1=-H. Consequently

    H L_x H^-1 = L_J(x),  J(x)=-(i*x)*i.               (6a)

J maps the physical lattice bijectively to itself, preserves norm, and
permutes every complete shell: unit multiplication, its inverse and sign
all preserve the order and norm. Summing (6a) therefore shows that H's
pullback commutes with **every complete** P_n. The field clock is H-invariant
by V114's exact `i_preserves_fieldNorm` identity. Hence, for every m,n,t,

    P_m V_H P_n g_t = P_m P_n g_t.                     (6b)

The corresponding complete inserted commutator equals the original Cg_t.
Thus the local response (3)--(5) is exactly compensated by the complement;
this insertion supplies no new full-source reader. This is a specialization
of prior symmetry, **not a newly discovered universal law**. The script
checks all64 bilinear basis instances of (6a) from the original table.
Root separately checked identical positive and negative point histograms
over its full cached source before and after insertion. That computation
is evidence for the same exact mechanism, not the universal proof.

Root's subsequent `../counts/surviving-class.json` also supplies one
actually imbalanced complete cached profile, with20 forward and4 reverse
paths (6383-term full polynomial equality certified). Its net probability
mass is1/907200 and its original Q value at y* is1/1296. After interior h
insertion its20 positive paths give1/1296 and its4 negative paths give
15649/104976. This is a concrete surviving-mass and history-splitting
example, separate from the two canceled V123 profiles. It is exact external
evidence; the inserted histogram is at y* only, not a global classification.
This worker independently recomputed all24 shell norms and original/inserted
point values; root owns the profile equality and completeness checks.
Equation (6b) still applies to the complete source, so redistribution among
classes cannot be claimed as an improvement of its signed reader.

## Which state supports which continuation

The old V114 counterexample is a regression, not a new discovery. For
profile p_W=Q composed with W, equality p_W=p_V is preserved under common
**right** composition W B,V B. It can fail under common **left** composition
A W,A V. V114's h=L_i preserves Q, but R h R^-1 does not for
R=L_(sqrt2+i)/sqrt3. At u=R^-1(y/sqrt6), this check gives
Q(Ru)=4/81 and Q(Rhu)=84100/531441. V114 already proves the nonnormality
and its actual-height response.

Writing V_W f=f composed with W makes the distinction literal:

    sum c_W V_(W B) g = V_B (sum c_W V_W g),
    sum c_W V_(A W) g = (sum c_W V_W)(V_A g).

A zero function stays zero in the first equation. An operator invisible on
one input can respond to a different input in the second. For the selected
V123 histories, the **whole endpoint signed operator is zero**, so neither
equation can revive it. Interior insertion instead requires the factors.

For a finite collection C of intended left continuations, a sufficient
state is the joint profile tuple `(Q composed with A W)_(A in C)` together
with separate positive/negative masses and all arithmetic labels used by
future weights. If D contains every A T with A in C, then the D-state
determines the C-state after the left step T. This is just substitution,
and gives a precise finite-horizon criterion without assuming a quotient
is stable. Insertion at an internal cut requires the joint pair of prefix
and suffix maps, or their actual ordered history, as (1)--(4) demonstrate.

For any retained finite population with nonnegative masses p_j,n_j, let
P_E,N_E be their sums in a state class E. Its net total variation and hidden
cancellation mass are

    V = sum_E |P_E-N_E|,
    H = sum_E min(P_E,N_E),
    V = sum_j(p_j+n_j)-2H.                             (6)

Refining the state can only decrease H and increase V; the increase of V
is exactly twice the loss of H. Proof: each parent is the disjoint union
of its children, and triangle inequality gives the monotonicity. This is
an exact bookkeeping law, not an upper bound for the gate. New weights
must be incorporated into p_j,n_j *before* aggregation, or retained as
labels on which the weights factor. Scalar net mass alone loses (6).

## Root levels: the exact joint16/24 state is level48

The requested levels2,4,8,16,24 label root degree; they are not time steps.
The refinement graph contains2→4→8→16 and8→24. There is no16→24
refinement. V120 already proves lower/upper digits and exact kernel
factorization for d→d*e. Counting dimension1/d and the critical branch
real part1/(2d) remain different, as do its kernel clock t/d and inner clock t.

A useful additional paper identity for the **literal V120 `ResidueFiber`**
is the following. Fix a finite set D of primes, N natural, a:D→Fin16,
b:D→Fin24, and arbitrary complex weights B(n). For positive n, the joint
fiber is empty unless a_p mod8=b_p mod8 for every p in D. If compatible,
there is exactly one c:D→Fin48 with c mod16=a and c mod24=b, and

    ResidueFiber16(a,n) and ResidueFiber24(b,n)
      iff ResidueFiber48(c,n).                        (7)

Outside D both divisibilities are equivalent to48 dividing the exponent.
Inside D write a=l+8alpha, b=l+8beta; explicitly

    c=l+8*((3alpha+4beta) mod6).

This solves both congruences and uniqueness follows because lcm(16,24)=48.
Thus (7), V120 `partial_root_fiber_sum`, and no approximation give

    sum_(1<=n<=N, both fibers) B(n)
      = sum_(m>=1, m^48<=N/q_c) B(q_c*m^48).           (8)

Every original coefficient, including the Mangoldt/taper/height coefficient
above, may be substituted unchanged. If D omits primes<=N, this is the
specified joint admissible subfamily, not the whole gate. Distinct level
cuts N16 and N24 must use their intersection/minimum; the convention N_d=M^d
does not give one common cutoff. No coefficient sign is preserved merely
by changing root degree.

Separate16 and24 marginals do not determine their joint48 state. A small
explicit test on actual prime powers uses signed unit masses

    +delta_(2^48) -delta_(2^80) -delta_(2^72) +delta_(2^56),
    D={2}, N=2^80.

Its signed marginals at2,4,8,16,24 all vanish; at48 its four coefficients
are +1,-1,-1,+1 at residues0,32,24,8. The joint total variation is4 while
the marginal total variation is0. These **synthetic unit weights** test
information loss, not the original weighted gate. The16-history transport
example above is the actual source-population counterpart. Merely refining
the common total norm6 of those histories cannot split their cancellation;
insertion or weighting must use a factor-dependent label explicitly.

## Evidence, duplication and next action

`python3 discovery/history/check_history.py` from the V124 directory
recomputes the original-table identities, all32 retained endpoint matrices,
all32 inserted field values, all38416/24 residue pairs (48 compatible),
and the prime-power marginal test. It writes only this directory's JSON.
The saved output records source and input hashes. It does not repeat root's
29,030,400-path enumeration or certify the retained classes are complete.

Focused duplicate searches covered V110--V123 Lean/Python/reports for
profile cancellation, history, sufficient states, stabilizers, joint root
fibers and16/24 compatibility. V114 already owns nonnormality/nontraciality;
V120 already owns arbitrary multiplicative refinement. No earlier local
copy of the explicit interior16-history witness or joint16/24 intersection
was found. The latter is structural and is not a signed-control advance.

The immediate concrete handoff is a fresh formalizer for (1)--(4), with
independent review and a reproducible Lean/axiom audit. Independently test
any different full-source insertion against the complete-shell symmetry
before treating a selected subfamily's response as useful calibration.
The tested h insertion already has the compensation diagnosis (6b).
No build or long computation
is running. All three RH obligations remain open.
