# V132 complete joint-profile coefficient test

2026-10-30. **Paper reduction plus complete exact external finite counts; no
Lean rejection or signed-bound theorem. Independent review pending.**

The V131 fixed constant calibration fails its necessary 2/4 test:

\[
a_2=-5963/117600,\qquad
a_4=-543373/11095560,\qquad
a_4-a_2=384721/221911200\ne0.
\]

Both coefficients are nonzero. This rejects only the proposed exact condition
`a_n=κ≠0` for every prime power in V131 `screen/SCREEN.md` (7), at the stated
paper/external scope. It does not reject a baseline plus a controlled
arithmetic correction, other joint readers, or the retained indexed state.

## Exact candidate and lookup reduction

Preserve every history `(ε,x,z)` in `{+,-}×S₂×S₃`, both endpoints and their
literal order, every ordered `i,j∈S_n`, and the original coefficient
`sign(ε)/(r₂ r₃ r_n L_n)`. With `H=R_unitI`, let
`A_b=R_b H R_b⁻¹`. Cancelling the common inner rotation in the **whole
profile equality**, followed by the invertible outer rotation, gives

\[
a_n={1\over r_n L_n}
\left({1\over r_3}\sum_{b\in S_3}C_n(b)
      -{1\over r_2}\sum_{b\in S_2}C_n(b)\right),
\quad C_n(b)=\sum_{i,j\in S_n}1_{Q R_j R_i A_b=Q}.
\]

No sphere integration is needed for this count reduction. Composition is
right-to-left throughout; there is no octavian reassociation. The decisive
lookup identity is

\[
 Q R_j R_i A_b=Q
 \iff Q R_j=Q A_b^{-1}R_{\bar i}.
\]

It follows by precomposition with `(R_i A_b)⁻¹`. In particular the order on
the right is **A_b⁻¹ before R_bar(i)**. The alternative comparison of
`Q R_i A_b` with `Q R_bar(j)` would not follow. Since `H²=-I`, also
`A_b²=-I`; evenness of Q gives `Q A_b⁻¹=Q A_b`. Thus group outer factors
by their full profiles `C_b=Q A_b`, and for each group and each antipodal
i-representative look up the full profile `C_b R_bar(i)` in the complete
shell-j profile table. Multiply back both the outer multiplicity and the
i-antipode count; the j table stores its full multiplicities.

V124 `unitI_intertwines` additionally gives
`Q A_b=Q R_unitJ(b) R_bar(b)`. This preserves the literal operator order;
it supplies no equality between the shell-2 and shell-3 averages. The
preprocessing actually constructs `L_(12b) H L_(12bar(b))/(144m)` directly.

## Complete polynomial criterion and exact arithmetic

Use the three rational quadratic matrices `H₂,H₃,H₆` for `cm2,cm3,cm6`
from V114 `collisions/COLLISIONS.md` §1. Its argument extends from single
left multipliers to any rational maps with the same positive q-similitude
factor: divide both maps by the common square root, then factor Q into four
distinct positive rank-two real quadratic forms. Each is irreducible over
ℝ and has the same maximum 4 on q=1. Unique factorization matches the
factors without a proportionality ambiguity. Matching one factor and using
the rational independence of `1,√2,√3,√6` gives exactly

    B_U=ε B_V, C_U=δ C_V, D_U=εδ D_V,   ε,δ∈{±1}.

The converse permutes those four factors. This extension is a **paper
argument**, not an existing Lean theorem. The rational maps used here are
`L_(12j)` and `A_b L_(12bar(i))`, each with q-similitude factor `144n`;
their normalized degree-eight profiles are the desired ones.

Every key compares all 108 upper-triangular integer/rational entries after
the unique signs of the first nonzero B and C entries are fixed. No sampled
values or digest-only equality are accepted. Pullbacks whose reduced
denominator does not divide every coefficient cannot match an integral
shell-j form. NumPy int64 arithmetic is exact here: the displayed bound
`64 max|L|² max|F|` on any final accumulator is 31,850,496 for n=2 and
71,663,616 for n=4, far below overflow. Intermediate first products have
smaller bounds. Direct norm-matrix checks and `A_b²=-I` are also performed.

The original S₂/S₃ cache is checked for distinctness, original lattice
membership and exact norms. Its sizes 2160 and 6720 match the previously
used E8 shell formula. S₄ is generated from 1,166,400 products of the 1080
antipodal S₂ representatives: each product is exactly integral at scale12;
after restoring antipodes there are 17520 distinct original-lattice
norm-four outputs. **Completeness uses the existing paper E8 count**
`r₄=240(1+8+64)=17520`, just as the prior cache certificate does. This is
not a new Lean completeness proof. All source/cache hashes are saved.

## Counts and normalization

| return n | r_n | r_n L_n | outer-S₂ matched triples | outer-S₃ matched triples |
|---:|---:|---:|---:|---:|
| 2 | 2160 | 4480 | 1,281,024 | 2,458,880 |
| 4 | 17520 | 35224 | 9,933,312 | 19,311,680 |

The complete shell-profile counts give `L₂=56/27` and `L₄=4403/2190`.
For n=4 there are 8752 classes: 8749 of multiplicity2, two of multiplicity4,
and one of multiplicity14. The a_n values above use the **single**
`1/(r_n L_n)`, and outer probabilities `1/r₃` and `1/r₂`.

There are 858 distinct outer profiles for S₂ and 3087 for S₃. Preprocessing
took about 0.3s. After a 20-group benchmark, the complete a₂ computation
used 4,260,600 pullbacks and 8.3s including setup. S₄ generation took 1.06s;
the complete a₄ computation used 34,558,200 pullbacks and 49.84s. These are
new grouped two-index lookup computations, not a replay of the old complete
29-million-history scan. No three-shell Cartesian enumeration was used.

## A retained nonzero baseline and the open quantitative input

Exactly 280 S₂ factors and 548 S₃ factors have `C_b=Q`, verified by all
108 entries, not merely by their denominators. For each such b and every
positive return shell n, invertibility of A_b gives

    Q R_j R_i A_b=Q iff Q R_j R_i=Q.

Inverse closure of S_n identifies the latter ordered-pair count with the
original `r_n L_n`. Therefore the identity-outer contribution is independent
of n, and the paper split is

\[
a_n=c_{id}+e_n,\qquad
c_{id}=548/6720-280/2160=-727/15120\ne0,
\]

where e_n uses exactly the remaining outer factors and the same source
weights. The saved counts give

\[
e_2=-2777/1058400,\qquad e_4=-59257/66573360.
\]

The corresponding remaining triple counts are (26624,3840) for n=2 and
(70592,8928) for n=4, listed in (outer2,outer3) order. Two values establish
no decay, summability, prime-power law, sign law or uniform bound for e_n.

A narrow structural input, **open and not inferred from these two counts**,
would be `C_n(C) ≤ K_C n²` for each of the finitely many fixed nonidentity
outer profiles C and every needed prime power n, where
`C_n(C)=Σ_(i,j∈S_n) 1_[Q R_j=C R_bar(i)]`. Together with the original
shell-size lower bound `r_n≥240n³` and `L_n≥2`, this would give
`|e_n|≤K/n`. Then its original-weight coefficient correction is absolutely
bounded uniformly in X,t by `K Σ_(n≥2) Λ(n)/n^(3/2)`, since the original
taper lies in [0,1]. This is a sufficient additional arithmetic input,
not a proved count bound or a change of weights. The remaining profile
measure still requires its own actual-height estimate.

The complete future requirement would control the original-weight correction
`Re Σ w_X(n) exp(-it log n) [e_n + η̂_n(t)]` at every intended height/cutoff,
together with an independent bound on the unchanged joint reader. The
nonzero baseline alone supplies neither. V128 `reader/REPORT.md` concerns
orthogonal centering of a fixed-offset clock window: its preserving paths
cancel individually and its coefficient becomes zero. This split performs
no such centering and does not inherit that zero-coefficient conclusion.
Nor does it evade V128's independent-bound requirement. V131's zero-total-
mass/all-height obstruction and all three RH obligations remain intact.

## Lean boundary, reproducibility, and handoff

The first useful Lean target, if this evidence is promoted, is an
**actual-object coefficient/count bridge**: define the complete signed
coefficient from `ShellIndex`, `sphereFieldNorm`, `shellRotation`, and V124
`unitISphere`; prove the inner-index elimination and the literal collision
equivalence `Q R_j R_i A_b=Q ↔ Q R_j=Q A_b⁻¹ R_bar(i)`, retaining all
normalizations. Then establish the rational full-quadratic-form criterion
and kernel-check complete shell/profile certificates. A conditional theorem
assuming these computed rational values would not certify the actual
coefficient or complete this finite rejection. No Lean proof was attempted.

Reproduce from this directory with:

    python3 count_coefficient.py
    python3 generate_shell4.py
    python3 count_coefficient_n4.py
    python3 summarize.py

`coefficient_n2.json` stores every outer canonical profile, all outer indices
and complete per-group pair counts. `coefficient_n4.json` checks/references
that same group order and records its counts. `shell4_certificate.json`
records exact membership/size checks; `identity_decomposition.json` records
the rational split. Execution times may differ on replay; mathematics and
source/group data must agree. `FREEZE.json` pins the final artifacts and
inspected source boundaries.

Focused duplicate search covered V110–V131 profile, conjugacy, joint-reader
and unit-compensation sources, especially V114 collisions, V124 compensation,
V128 joint/reader reports and V131 screen/NEXT_TARGET. The criterion and
unit symmetry are reused; the reported 2/4 coefficient counts are the new
bounded evidence. No global novelty claim is made. Initial canonical
recovery passed 18 manifests/786 unchanged files. No original/frozen source,
other owner's files or coordinator state was edited. **No live jobs or
successor task.** Root owns independent review, packet and release updates.
