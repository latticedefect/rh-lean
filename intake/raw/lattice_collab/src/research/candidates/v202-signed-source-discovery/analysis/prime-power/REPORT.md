# V202 prime-power composition: exact external obstruction

Status: exact rational discovery and paper deductions, not Lean verified or
independently reviewed. No shell-pair enumeration, numerical height sample,
new Lean source, or change to the signed-gate obligation.

## Actual objects and duplicate screen

Use the unchanged `ClockAlgebra.star`, `normSq`, `fieldNormPoly`, `leftRotate`,
and actual physical lattice `octB/12`. Define `S_n` as its entire norm-n shell,
`R_c(v)=c⋆v/sqrt(n)`, `T_n f=∑_(c∈S_n) f∘R_c`, and `P_n=T_n/|S_n|`.
The order in the two-step source is `b⋆(a⋆v)`, for every ordered a,b∈S_2.
The actual gate's return normalization is one inverse shell cardinality,
not the probability factor `1/|S_2|²`; all conclusions below survive either
positive normalization. This does not replace the signed JointHistory source.

Bounded prior checks included modern HistoryMaps/MixedShell/ClockAlgebra,
V109 ASSOCIATOR.md and its exact script, V110 norm-transfer/NOTE.md and shell
moments, V111 kernel/KERNEL.md, V112 REPORT/operators, and the V105 commutator
script. V109 already refutes descent of the associator to prime norms or
null classes. V110 supplies the exact conjugate return and warns that fixed
depth does not reach actual height. V111's modular Hecke matrix is explicitly
not the octavian shell operator. V112's all-degree shell symmetry and growing
carrier do not give the recurrence tested here. No matching p=2 versus p²
clock-atom obstruction was found in this bounded screen. Neutralizing an
energy profile alone is not claimed new.

## A rational witness, and its exact two-dimensional family

Coordinates use `(1,√2,√3,√6,i,i√2,i√3,i√6)` with the actual octavian star.
Take a=√2 and b=1+i. Both are actual norm-two lattice elements; their
original integer basis coefficients are respectively

    (0,4,0,-6,0,26,16,15), (2,0,0,0,1,0,-1,0).

For every real r,s, put v=(r,0,0,s,0,0,0,0). Direct actual-table expansion gives

    R_b(R_a(v)) = (0,r/2,s,0,0,r/2,-s,0),
    R_(b⋆a)(v) = (0,r/2,s,0,0,r/2, s,0),
    b⋆a = √2+i√2,       normSq(b⋆a)=4.

Both outputs have normSq `r²+6s²`. The first has all three cm coordinates
zero; the second has `(cm2,cm3,cm6)=(0,0,2rs)`. Consequently

    Q(R_b R_a v) = (r²+6s²)^4,
    Q(R_(b⋆a) v) = (r²−6s²)^4 = Q(v).

On the complete ellipse r²+6s²=1, the nested clock is exactly one, while the
fused clock retains the original profile. These are exact polynomial laws,
not truncated angular or small-height expansions. The single factor b also
neutralizes this ellipse, so that fact alone supplies no new recurrence.

Select the rational sphere point y=(-5+2√6)/7. Then Q(nested)=1 and
Q(fused)=7^(-8). With the original `coordinatePhase(t,v)=exp(-it log Q(v)/8)`,
the two clocks are respectively 1 and exp(it log 7). The normalized additive
associator is exactly `(0,0,0,0,0,0,-4/7,0)`.

The unique effective right-division factor of norm four is

    w = (b⋆(a⋆y))⋆octConj(y)
      = √2 + (i√2+40i√3)/49.

It satisfies w⋆y=b⋆(a⋆y), but its original lattice coordinates are
`(0,4,0,-6,0,1276/49,824/49,736/49)`. Thus this output is absent from the
support of the single norm-four shell action. No reassociation is assumed.

## A degree-22 nonnegative separator, with no shell scan needed

Let D_0 be the first original integer-frame coordinate, extended linearly
to real physical vectors. Here D_0(c)=4c_5. Define

    ell(z)=D_0(2*(z⋆octConj(y))),
    F(z)=product_(k=-5,...,5) (ell(z)-k)^2.

For every c∈S_4, inverse right division gives ell(R_c y)=D_0(c), an integer;
`∑D_i(c)^2=8 normSq(c)=32` bounds it in [-5,5]. Hence T_4 F(y)=0.
For c∈S_1 the effective factor is 2c∈S_4, so T_1 F(y)=0 too, and F(y)=0.
For the selected nested pair, ell=4/49 and F>0; every other ordered pair
contributes a nonnegative number. Therefore

    T_2² F(y)>0,       T_4 F(y)=T_1 F(y)=F(y)=0.

No identity `T_2²=A*T_4+B*T_1+C*Id` on all functions is possible, for any
fixed real or complex coefficients. The same conclusion holds for positive
normalizations. The polynomial degree is not asserted minimal. This argument
retains all ordered pairs and their multiplicities without enumerating them.

## The natural-clock average also has a surviving defect

`exact_probe.py --shell4` reconstructs the complete actual shells via the
existing integer-frame formulas and checks the *direct* fieldNorm polynomial
at each image of y. Shells 1,2,4 have 240,2160,17520 members respectively.
Their counts of profile 1 are 0,4,0. Their counts of profile 0 are all zero.
The last check matters because the original `Real.log 0=0` convention would
otherwise also create zero frequency. Identity Q(y)=7^(-8) is neither 0 nor 1.
This is exact external finite evidence, not a Lean completeness theorem.

Every natural clock here is a finite exponential `exp(i*t*omega)` with real
omega. The selected pair and its four independent antipodal choices give
at least four zero-frequency terms in the full T_2² source, all with positive
weights. No zero-frequency term occurs in T_4, T_1, or identity at y.
Linear independence of finitely many distinct real exponentials therefore
rules out the displayed recurrence even when tested only on the actual
natural clock for every real height t. Equivalently, the Cesaro zero-frequency
coefficient is at least 4 on the left and zero on the right. Its probability
normalized lower bound is 4/2160²; with one inverse return cardinality it is
4/2160. These are frequency coefficients, not pointwise signed lower bounds.

More directly, preserve the *actual* product multiplicities M(c):

    sum_(a,b∈S_2) g_t(R_b R_a y)
       − sum_(a,b∈S_2) g_t(R_(b⋆a) y).

Closure puts every b⋆a in S_4. The fused sum has no zero-frequency atom,
regardless of M(c); the nested sum has one. Hence the averaged associator
defect is not identically zero in t. This does not require uniform product
multiplicities. It does not show nonzero defect at every t (at t=0 it is zero),
bound it in t, or rule out a recurrence retaining an explicit defect or
additional shell/operator states. A recurrence containing T_2 itself requires
another test, because T_2 already has a zero-frequency atom here.

## A compact supplier to seek before finite formalization

Set u=-5+2√6, E=cm6(c), and

    A=c0²+2c1²−3c2²−6c3²−c4²+2c5²−3c6²+6c7².

Actual-table expansion gives `cm6(c⋆u)=E−20A`. The original basis gives
`12A∈Z` and `6E∈Z`. Weighted Cauchy gives `|E|≤normSq(c)/sqrt(6)`.
For normSq(c)≤4 this is strictly less than 5/3. If cm6(c⋆u)=0 and A≠0,
then |E|=20|A|≥20/12=5/3, a contradiction. Thus A=E=0 universally at
these norms. This reduction uses the actual lattice and a finite norm bound.

The exact finite screen leaves 4 norm-one and 44 norm-four candidates after
cm6(c⋆u)=0. Adding cm2(c⋆u)=0 leaves exactly four in each shell:

    c=(0, epsilon*sqrt(n)/2, 0, delta*sqrt(n)/6,
         0,0,-delta*sqrt(n)/3,0),   epsilon,delta∈{−1,1}, n∈{1,4}.

For them cm3(c⋆u)=epsilon*delta*n/3, never zero. A compact classification
proof of this last reduction would replace the large shell certificate.
The stronger guess `balanced(c⋆u) ⇒ 7 | normSq(c)` is false: c=1+i is an
actual norm-two counterexample. No norm-divisibility law is claimed.

The first useful missing Lean law is the low-norm scalar reduction above,
followed by the four-vector classification and either direct Q≠0,1 evidence
or a proved maximum-equality characterization. The polynomial separator can
be formalized independently from the small witness, right inverse, and
existing integer-frame integrality/norm law. Finite-exponential uniqueness
then bridges exact atom separation to an all-height nonidentity.

## Reproduction, limits, and handoff

From the workspace root (after the required driver check):

    PYTHONDONTWRITEBYTECODE=1 python3 .rh-worktrees/lattice-collab/research/candidates/v202-signed-source-discovery/analysis/prime-power/exact_probe.py --shell4

`results.json` records exact coordinates, source hashes, polynomial value,
complete single-shell counts, and the remaining four-vector cases. All
scripts are standard-library and read the current Lean star/octB/frame sources.
The bounded scans cover 19,920 single-shell inputs, not 2160² ordered pairs.

All claims here remain external/paper pending intended-object Lean proof and
independent review. The shell index n, real external height t, and physical
fieldNorm integer readout are distinct: the integer 7 seen in a phase is not
a newly inserted prime gate index. No Mangoldt weight, cutoff, taper, signed
source, or original normalization was changed. The signed mixedGate lower
bound and exact RH implication remain open. No live job remains.
