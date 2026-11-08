# V109 energy audit: the generated energy need not be torsion

Status: **proved counterexample**, with an **exact finite-domain audit** of the
cached V108 input lists. This corrects a classification bug and tests the
specific conjecture left by V108; it does not claim a new arithmetic symbol
or an implication for RH.

## Target and kill criterion

Question: if energy-free octavian lifts of primes are multiplied with the
octonion product, is the output energy always a half-period in the unit-log
torus? The target is killed by one exact output whose energy is not
2-torsion. A stronger obstruction, below, gives an output of infinite order.

The existing `emergent_energy.py` computed correct *numerical category
counts*, but then applied `round(2*c) % 2` to **every** output, including its
own generic outputs. Its histogram of eight half-period classes therefore
was not a classification. The tiny residual from fitting a log vector to
the three unit-log columns also gives no arithmetic evidence: those
columns span the entire three-dimensional zero-sum real space.

## Definitions and verified basis

Write K = Q(i,√2,√3), F = Q(√2,√3), and let c_F be ordinary complex
conjugation, not octonion conjugation. For nonzero w in K set z=w c_F(w).
The four positive real values z_j give

    η(w)_j = log(z_j) − (1/4)∑_k log(z_k).

Take u=(1+√2, (√2+√6)/2, 1−ζ₂₄) and Λ the lattice spanned by η(u_i).
The exact positive units b_i=u_i c_F(u_i) are

    b₁=3+2√2,   b₂=2+√3,   b₃=2−(√2+√6)/2.

All have F-norm 1. `energy_unit_basis.gp` independently reruns PARI's
unit calculation, including `bnfcertify=1`. In PARI 2.17.3 the three u_i
have free-unit exponent columns

    [ 0  1  0 ]
    [-1  0  1 ]
    [-1  0  0 ],

of determinant −1, so they are a full unit basis modulo the 24 roots of
unity. The result does not rely on assuming V108's basis is saturated.

This is the **primal** torus H/Λ. A lock or energy character belongs to
the dual torus; no identification of these two tori is being asserted.

## Exact criterion and certificates

If η(w)=∑c_iη(u_i), then 2c=k∈Z³ if and only if

    z² = r ∏ᵢ b_i^(k_i),       r = √N_F/Q(z) ∈ Q_{>0}.               (1)

Proof: equality of centered logarithms means the four embedding ratios
are the same positive constant. That ratio is an element of F fixed by
all its embeddings, hence rational. Taking the F-norm fixes its value
as r. The converse follows by taking real logarithms.

Consequently, either of the following proves that η(w) is not 2-torsion:

1. N_F/Q(z) is not a square in Q.
2. It is a square, but z²/r is not an algebraic integer. Every product
   of the b_i and their inverses is an algebraic unit.

`energy_audit.py` uses numerical coordinates only to propose k. It then
verifies (1) in Fraction arithmetic. Every generic output in this finite
test has one of the two exact obstructions above. There are no
unresolved subgroup-membership cases. Integrality is tested by the
four-conjugate characteristic polynomial, whose coefficients must all be
integers for an integral element of F. Thus the counts below are exact,
not tolerance-based classifications.

All 115 distinct positive identities (z,k,r) are retained in
`energy_audit.json`. For example, z=6−2√6 satisfies

    z²=12 b₁ b₂ b₃²,

so its class is (1,1,0) in (½Λ)/Λ. The JSON gives a cached norm-2,
norm-3 input pair producing this z.

## An infinite-order output from primes 2 and 5

Take

    x=(√2+i√6)/2,                  x c_F(x)=2,
    y=√3−i√2,                     y c_F(y)=5.

Both are present in the cached energy-free lists. The project's exact
octonion multiplication table gives

    w=x⋆y=√3−√6/2 + i(−1+3√2/2),
    N_oct(w)=10,
    z=w c_F(w)=10−6√2,
    N_K/Q(w)=N_F/Q(z)=784.

Let g flip √2 and fix √3. Then

    z/g(z)=(43−30√2)/7,
    Tr_F/Q(z/g(z))=172/7.

This ratio is not an algebraic integer. If η(w) had finite order, some
positive n would give nη(w)∈Λ, implying that (z/g(z))^n is an algebraic
unit. The ratio would then be integral: it solves the monic equation
T^n−(z/g(z))^n over the ring of algebraic integers, and integrality is
transitive. The nonintegral rational trace contradicts this. Therefore
η(w) has **infinite order** in H/Λ, not merely order different from two.

In the 12-scaled coordinate order
(1,√2,√3,√6,i,i√2,i√3,i√6), the exact witness is

    x: [0,6,0,0,0,0,0,6]
    y: [0,0,12,0,0,-12,0,0]
    w: [0,0,12,-6,-12,18,0,0].

The script checks all these identities and the input memberships.

## Exhaustive cached-domain counts

The energy-free inputs have sizes 48 for norm 2, 96 for norm 3, and
192 for norm 5. Their extraction is independently rechecked exactly
against the corresponding existing cached shells. The audit enumerates
all ordered pairs in the five specified Cartesian products, including
repeated and reversed inputs when the two primes agree. It does not
establish completeness of the source shell-generation algorithm.

| Norms | Ordered pairs | Zero torus class | Order exactly 2 | Not 2-torsion | η exactly zero |
|---|---:|---:|---:|---:|---:|
| 2,3 | 4,608 | 2,032 | 608 | 1,968 | 1,184 |
| 2,5 | 9,216 | 2,496 | 480 | 6,240 | 1,728 |
| 3,5 | 18,432 | 3,104 | 720 | 14,608 | 2,544 |
| 3,3 | 9,216 | 2,992 | 1,760 | 4,464 | 2,256 |
| 5,5 | 36,864 | 3,888 | 592 | 32,384 | 3,520 |

Zero torus class means integer unit coordinates; η itself can still be
nonzero. The final column tests z=ab exactly and distinguishes those cases.
The generic column is not asserted to consist entirely of infinite-order
points; only the explicit witness above has been proved infinite order.

The proper half-period counts by parity vector 2c mod 2 are:

| Norms | (0,1,0) | (1,0,0) | (1,1,0) |
|---|---:|---:|---:|
| 2,3 | 0 | 0 | 608 |
| 2,5 | 0 | 0 | 480 |
| 3,5 | 64 | 64 | 592 |
| 3,3 | 64 | 240 | 1,456 |
| 5,5 | 64 | 112 | 416 |

All four classes with third parity 1 have zero count. This note records
that finite observation; `REPORT.md` and `REFEREE.md` now give an independent
relative-norm proof that the restriction holds for every nonzero field
element whose energy class is 2-torsion. In particular, V108's apparent occupancy of all
eight classes was an artifact of rounding generic points.

For the ordinary field product, energy-free closure is automatic and
exact in the ambient field K: (xy)c_F(xy)=(xc_F(x))(yc_F(y))=ab.
This does not assert closure of the fractional ideal O under field
multiplication; field products may leave the octavian lattice. The counterexample identifies
precisely where that statement fails for the octonion product.

## Reproduction and preserved outputs

From `lattice-graph/` run:

```sh
python3 research/novel-V109-continuation-2026-10-29/energy_audit.py
gp -q -f research/novel-V109-continuation-2026-10-29/energy_unit_basis.gp
```

The Python computation reads the old JSON and NPZ inputs without
modifying them. It reconstructs the multiplication rule, checks the
positive octonion norm of every output, and saves the domain hash,
counts, exact identities, algebraic obstructions, numeric diagnostic
residuals, and witness in `energy_audit.json`. Captured console outputs
are `energy_audit.txt` and `energy_unit_basis.txt`.
