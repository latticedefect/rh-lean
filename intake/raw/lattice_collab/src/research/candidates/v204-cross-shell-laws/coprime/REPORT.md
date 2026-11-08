# V204 conditional coprime defect: an exact first moment and clock obstruction

Status: **exact external finite certificates and paper deductions**. No Lean
target, independent review, mathematical promotion, signed-height estimate or RH
claim. All jobs are stopped. The bounded check covers four full fixed-product
fibers, then all 135 relevant coefficient residues for covariance only. It does
not evaluate the complete 14,515,200-pair clock sum.

The useful positive statement is the conditional first-moment formula below.
The decisive limitation is that its projection at purely imaginary products
does not extend to the actual natural-clock averaging operator: both inverse
symmetry and idempotence fail on an explicit actual sphere input.

## Actual objects and the complete fibers

Coordinates are `(1,sqrt2,sqrt3,sqrt6,i,i*sqrt2,i*sqrt3,i*sqrt6)` with
`D=diag(1,2,3,6,1,2,3,6)`. Use the unchanged actual star, original octB/12
lattice O, complete shells S2,S3, and `R_a(y)=a star y/sqrt(N(a))`.
For a literal c in O with N(c)=6, define

    F_c = {(a,b) in S2 x S3 : b star a=c},
    J_(b,a) = R_c^(-1) R_b R_a
            = L_bar(c) L_b L_a / 6.

The alternative-algebra inverse property gives the unique possible second
factor `b=c star bar(a)/2`. Thus all 2160 a are tested, retaining every accepted
ordered pair, including antipodes. The actual word is `R_c J_(b,a)`, with no
reassociation. Each J is orthogonal and fixes 1; by associativity of the
two-generated subalgebra containing a and c, it also fixes c. The latter is
a paper algebraic deduction, not a new Lean proof.

The four c, written as stored vectors 12c, are

    (0,0,0,12,0,0,0,0), (-24,12,0,0,0,0,0,0),
    (12,12,12,0,0,0,0,0), (-6,-3,-10,-3,18,3,6,1).

Each complete fiber contains 240 pairs and 120 distinct J, each twice.
All four J measures fail inverse symmetry. Their actual-clock distributions
and exact factor lists are retained in `exact_fibers.json`, not replaced by
one representative. The 240 multiplicity is **prior V107 factorization
evidence**, not claimed as a new discovery here.

## Why 135 residues suffice for every norm-six product

Write c in the original integral octB/12 basis and reduce its eight integer
coefficients modulo 2. The order is closed under star and octavian conjugation.
Consequently replacing c by c+2h changes `c star bar(a)/2` by the lattice
element `h star bar(a)`, so the accepted subset of S2 depends only on the
coefficient residue of c.

The original basis has integral norm and integral polar form `2<.,.>`.
Hence norm parity depends only on the coefficient residue. Of all 256 residues,
136 have even norm and 120 have odd norm. A norm-six c has a nonzero residue:
otherwise c=2h would give the impossible integer norm N(h)=3/2. Therefore
exactly the 135 nonzero even-norm residue cases cover every actual norm-six c.
The arbitrary residue representatives need not themselves have norm six;
only their factor-admission subset is used. For an actual norm-six c, norm
multiplicativity then puts each admitted b in S3.

The script checks all 135 cases against all 2160 actual a. In every case,

    |F_c|=240,
    sum_(a in F_c) (12a)_i (12a)_j = (8640/d_i) delta_ij,
    E_(F_c)[a_i a_j] = (1/(4d_i)) delta_ij.             (1)

Every raw covariance matrix and every admitted S2 cache index is saved. This
is degree-two evidence only; no degree-four/six check was made.

The certificate additionally checks all 64 original-basis product pairs for
lattice closure, all eight basis conjugates, integral norm/polar coefficients,
and equality of old/current original basis and all 64 old/current star entries.
Complete S2/S3 coverage uses membership, distinctness and the already accepted
cardinalities 2160/6720 (V201 `shell_card_two`, `shell_card_three`). It is not a
fresh kernel verification of the cache or the residue certificate.

## The universal first-moment paper law

More generally, if a complete norm-m right-factor fiber has covariance
`E[a_i a_j]=m/(8d_i) delta_ij`, the actual star table gives, for every c,y,

    (1/8) sum_i d_i^(-1) (c star bar(e_i)) star (e_i star y)
       = s y + y_0 v - <v,y> 1,                        (2)

where `s=Re(c)`, `v=Im(c)`, and the inner product has weights D. All 512
coefficients of this bilinear identity were checked exactly against the actual
table. Equation (2) is a polynomial identity, not a sampled height statement.

Insert `b=c star bar(a)/m` and (1). With n=N(c),

    E_F[L_b L_a] = s I + v e0^T - e0 (Dv)^T,
    E_F[J] = (1/n) L_bar(c) (s I + v e0^T - e0 (Dv)^T). (3)

Let Pi_c be the D-orthogonal projection onto span{1,c}. For nonreal c,
`L_c Pi_c = s Pi_c + v e0^T - e0(Dv)^T` and `L_bar(c)L_c=nI` yield

    E_F[J] = Pi_c + (s/n) L_bar(c)(I-Pi_c).             (4)

The transverse block has norm `|s|/sqrt(n)`. In particular, for purely
imaginary c, the mean matrix equals Pi_c. For norm-six c the residue covariance
certificate supplies the needed hypothesis, at the stated external/paper
evidence level. This is a statement about linear coordinate observables, not
about the full clock or the signed insertion.

## Actual-clock failure at the projection case

Take `c=sqrt6` and the literal sphere input

    y=(1+sqrt2+sqrt3)/sqrt6.

Use the unchanged Q=`fieldNormPoly` and
`g_t(z)=exp(-i*t*log(Q(z))/8)`, retaining total real log at zero. Here all tested
profile values are positive. The complete forward J distribution has 86
distinct Q values. Its full distribution equals the complete word-profile
distribution at this input, checked exactly. Their mean Q is

    E Q(Jy)=4974511/18895680,
    Q(R_c y)=Q(y)=4/81.

More decisively, the complete inverse-J distribution has the atom
`116497/8503056` with multiplicity 2, absent from the forward distribution.
Thus the conditional averaging and its adjoint disagree even when tested on
this actual natural-clock family, as functions of real height. No inference
from arbitrary polynomial noncommutation is needed.

Let `E_c f(y)=240^(-1) sum_F f(Jy)`. The two-step `E_c^2` distribution has the
atom

    4379017/76527504,

absent from the entire one-step distribution. A recorded pair of J factors
producing it has these original stored coordinates:

    a0_12=(0,-6,8,0,0,0,0,-2), b0_12=(0,-12,-6,0,-6,0,0,0),
    a1_12=(0,0,8,0,0,0,0,4),   b1_12=(0,-12,0,0,12,0,0,0).

Each satisfies b star a=c. Their two independent antipodal duplicates give
at least 4/240^2 positive mass at the new atom. Distinct positive Q values
give distinct real log frequencies; finite-exponential uniqueness therefore
implies `E_c^2 g_t(y) != E_c g_t(y)` as an all-height identity. It need not
fail at every height (at t=0 both equal 1). This is a paper consequence of the
exact certificate, not a kernel-verified natural-clock theorem.

This case isolates the trap: `E[J]^2=E[J]` while `E_c^2` is not E_c on the
actual clock. Neither projector replacement nor inverse symmetrization is a
valid universal conditional simplification. Other tested products also fail
clock idempotence at recorded inputs, but the single pure-imaginary case is
already decisive.

## Order, carrier, prior work, and the next useful theorem

Under `P_R f=f composed R`, the full conditional word is exactly

    (1/240) sum_F P_(R_b R_a) = E_c P_(R_c),            (5)

because `P_J P_Rc=P_(Rc J)`. This order must be retained. On summing products,
the factor multiplicities stay in the sum. The original carrier obeys
`carrier(2,t)*carrier(3,t)=carrier(6,t)`; the defect correction must carry
that phase too. None of these formulas moves K across a return or replaces
the original mixed-reader `D_n` by this auxiliary 2x3 word. Its literal
`<g_t,K D_n g_t>`, one inverse return cardinality, all original history signs,
Mangoldt weights, prime powers, taper, floor and real height remain unchanged.

The bounded duplicate check preserves V107's 240-factor count/triality
classes, V109 associator-descent obstruction, V110 shell commutator and
backtrack normalization, and V202 prime-square polynomial/clock defects.
Those do not supply (1)-(4), nor the explicit conditional projector failure
here, in the inspected sources. No claim of literature novelty is made.

The first useful optional Lean endpoint is the **complete actual norm-six
conditional covariance (1), followed by (3)/(4)**, with the original-basis
residue reduction and complete-shell coverage proved. It is bounded and
non-circular, but only a low-degree law. The first missing ingredient for a
signed-height application remains an independently useful bound or identity
for the full conditional clock defect with its actual carrier and K order.
The false symmetry/projection laws cannot supply that ingredient. Root has
selected the separate sibling 18/90 family for this unit's formalization;
this endpoint is not assigned or running.

Reproduce from the motu root after the mandatory driver check:

    python3 -B .rh-worktrees/lattice-collab/research/candidates/v204-cross-shell-laws/coprime/exact_fibers.py --save

The final successful log is `.build/v204-coprime/exact_fibers-final.log` in the
lattice-collab worktree. The initial diagnostic and second run are retained:
the initial diagnostic caught a missing factor12 in the raw matrix check
`L_(12c) Jnum = 864*wordnum`; correcting that check did not alter J, its
denominator10368, or any mathematical source. The final certificate passes.
Integer matrices are explicitly bounded below int64 capacity; Q and rational
arithmetic use unbounded Python integers. No GPU or approximate arithmetic is
an authority. No live job remains.
