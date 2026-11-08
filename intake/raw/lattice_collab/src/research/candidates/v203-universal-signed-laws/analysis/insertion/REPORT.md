# V203 actual insertion/return commutator screen

2026-11-01. **Exact external integer/rational certificate plus paper deduction.**
No Lean theorem, clock-specific commutator conclusion, signed-height estimate,
or RH implication is promoted. All jobs are complete.

The actual insertion operator K fails to commute with the full ordered norm-two
return on an explicit degree-eight polynomial invariant under every actual unit
rotation. A finite shell-moment identity supplies the structured relation

    [K,D_2] = (L_1/(4 L_2)) [K,D_1]

on degree-eight homogeneous polynomial restrictions. This ratio is positive.
The nonzero obstruction therefore applies at n=2, not only at the auxiliary
unit shell. It does not decide the expectation on the actual complex clock.

## Objects and normalization

Use the physical k/12 vectors, the weighted norm inner product with diagonal
d=(1,2,3,6,1,2,3,6), and the unchanged probability sphere. Write

    U_a f = f composed with R_a,
    S_n = sum_(a in complete shell n) U_a,
    E = S_1,  r_1=240,  M=E/240,
    D_n = S_n^2/(r_n L_n),  L_n=collisionNormalization(n),
    H=unitISphere,  A_b=R_b H R_b^-1,
    T_m f = (1/r_m) sum_(b in complete shell m) f composed with A_b,
    K=T_3-T_2.

This agrees with B_n=S_n/sqrt(r_n) and D_n=B_n^2/L_n in the V202 operator
report. Pullback order remains U_a U_b f=f composed with R_b composed with R_a.
Every ordered return pair is retained in S_n^2. There is one inverse return
cardinality, not a probability normalization by r_n^2. No octavian reassociation
is used.

## A complete root moment detects loss of invariance

Define the actual homogeneous degree-eight polynomial

    F(y)=sum_(u in complete shell 1) <physical(u),y>_norm^8.

Every unit rotation permutes the complete root shell and preserves the norm
inner product. Reindexing gives U_u F=F for every unit u, including H. Thus
E F=240 F and D_1 F=(240/L_1)F. This is a full-source moment, not a selected
representative or empirical average.

Take the physical vectors y=Y/12 and v=V/12, where

    Y=(-6,-9,-8,3,12,-3,6,-1),      normSq(y)=5,
    V=(6,-3,4,1,0,-3,-2,-1),       normSq(v)=1,
    12*(v star y)=(0,-9,-4,-1,0,9,8,-5).

The complete rational accumulation gives

    (K F)(y)       = -805/144,
    (K F)(R_v y)   = 4045/432,
    difference    = 1615/108.

For the actual sphere point y_s=y/sqrt(5), homogeneity gives

    (K F)(R_v y_s) - (K F)(y_s) = 323/13500 != 0.       (1)

Each value includes all 2160 shell-two outers, all 6720 shell-three outers,
and all 240 root-moment terms. The modular replay independently computes
residues 51595 before sphere scaling and 59328 afterward, modulo 65537.
The final certificate uses arbitrary-precision integer eighth powers and
exact fractions, so nonzero does not rest on a numerical tolerance.

Earlier exploratory points e0 and its unit image gave equal values; a pure
imaginary unit also gave equality at the generic point. Those equalities
were not treated as universal evidence. The displayed nonzero-scalar unit
supplies the decisive full-average failure.

## Why this forces a full ordered commutator

Let h=K F. Unit inverse closure makes M self-adjoint on sphere L2. Every U_u
is unitary. For every h, the complete finite-average variance identity is

    ||h||^2-||M h||^2
      = (1/(2*240^2)) sum_(u,v in shell1) ||U_u h-U_v h||^2.

The shell contains the identity. Equation (1), continuity and full support of
sphere measure make the term comparing the displayed unit with the identity
strictly positive. Hence

    <K F,[K,D_1]F>
      = (240/L_1) (||K F||^2-||M K F||^2) > 0,         (2)

where [K,D]=KD-DK and L_1>0 is already proved for the original normalization.
In particular [K,D_1]F is nonzero. This argument replaces the 240^2 ordered
return scan with an exact complete moment and a finite-sum identity. It does
not replace D_1 by a smaller selected return population.

## Exact finite moment relation and the norm-two return

The diagnostic checks every one of the 6435 multi-indices alpha of total
degree eight. In the original stored coordinates it verifies over integers

    sum_(x in S2) x^alpha +24 sum_(u in S1) u^alpha
      =40320*12^8 * sphereMoment(alpha).                (3)

The right side is zero if some exponent is odd. Otherwise

    sphereMoment(alpha)
      = product_j (alpha_j-1)!!
        / (8*10*12*14 * product_j d_j^(alpha_j/2)).

Every entry is integral after the displayed scaling; no modular-form theorem
or interpolation premise is needed for this bounded identity. Converting
the norm-two shell by 1/sqrt(2), (3) gives for every homogeneous degree-eight
polynomial restricted to the sphere

    S_2 = -(3/2)E +2520 Pi,                            (4)

where Pi f is the constant sphere mean. To pass from moments at e0 to the
operator identity, apply (3) to x -> f(x star y); right multiplication by a
sphere point y preserves norm and sphere measure. This uses norm composition,
not associativity.

Since E Pi=Pi E=240 Pi, squaring (4) gives

    S_2^2=(9/4) E^2+4536000 Pi,
    D_2=(L_1/(4 L_2)) D_1+(2100/L_2) Pi.               (5)

Each outer rotation preserves sphere measure, so K Pi=Pi K=0. Therefore

    [K,D_2]=(L_1/(4 L_2))[K,D_1]                       (6)

throughout this degree-eight space. Together with (2) and L_2>0, this proves
on paper that [K,D_2]F is nonzero, with its ordered-pair normalization intact.
The scalar shell relation is familiar harmonic-moment structure; its use to
transport this actual insertion obstruction is the new decision here.

## Exactness, cost and historical reconciliation

`check_invariant_moment.py` reads the immutable cached shells through the
existing V110 source parser and V202 operator reader. It checks:

- all 64 original/current Lean multiplication coefficients agree;
- membership, norm, distinctness and accepted complete cardinalities
  240/2160/6720 for the three shells;
- every one of the 240 unit matrices permutes all 240 roots;
- root inverse closure and the identity/unitI entries;
- A_b^2=-Id and weighted orthogonality for all 8880 actual outers;
- all 6435 integer tensor identities, exact rational values and modular replay.

Completeness is external here: checked membership/distinctness is compared
with accepted full-shell cardinalities, not a fresh Lean enumeration.
Source hashes and arithmetic bounds are saved in `exact_invariant_moment.json`.
Matrix and dot-product intermediates are bounded int64; eighth powers in the
rational calculation use Python integers. The complete final replay took
about 0.6 seconds locally. No full return-pair or triple-history scan ran.

The source reads covered V202 `analysis/operator/REPORT.md`, V110 `REPORT.md`
and `clock-transport/ANGULAR.md`, V112 `operators/OPERATORS.md`, the current
`UnitCompensation.lean`, and exact `HistoryMaps` definitions. Targeted searches
of later reports/Lean/Python found no prior actual K,D_n result of this scope.
V110 ordinary-shell commutation below degree32 and its degree32 obstruction
are different operators. V112's all-degree twisted equivariance and central
unit square are reused; this result does not challenge them. K is an average
of conjugated insertions, so it need not preserve the unit-invariant space.
Existing UnitCompensation insertion is also preserved.

## Scope and first meaningful Lean target

The first useful intended-object endpoint would be: the literal full original
operators satisfy [K,D_2]F != 0 for the defined unit-invariant F, using (1),
the complete finite moment certificate (3), and the full-sum variance identity.
The natural first arithmetic supplier is exactly (1), with physical k/12,
the original shell index sets and the actual sphere witness. A finite tensor
certificate or symmetry compression should replace brute Lean expansion;
external cache bytes alone cannot be admitted as a theorem premise.
No Lean authoring is started or selected by this worker.

This excludes a universal operator-commutation shortcut even on H-fixed
degree-eight polynomials. It does not establish a nonzero actual-clock
commutator expectation: F is real, and its own diagonal expectation
<F,[K,D_n]F> is zero. The source clock g_t=exp(-it log Q/8), including total-log
zeros, is a distinct complex family. No law for that family is inferred from
this polynomial witness. The independent signed height bound and exact
growing-height RH implication remain open.

Reproduce from the motu root with `python3 -B` on the diagnostic; `--save`
regenerates only its JSON after the exact driver check. Runtime packet records
completed bounded discovery. No live jobs or successor task remain.
