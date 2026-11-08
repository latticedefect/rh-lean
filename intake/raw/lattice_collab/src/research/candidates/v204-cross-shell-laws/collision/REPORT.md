# V204 collision assessment: actual nonidentity norm-ratio five family

Evidence: exact external symbolic certificate and paper deductions only. No new
Lean source, build, axiom audit, independent proof review or claim promotion.
Root supplied the successful semilinear candidate; this worker checked its
actual-table closure, lattice realization, full profile and bounded family.

## Selected new result

Use the original ordered PB basis `(1,√2,√3,√6,i,i√2,i√3,i√6)`, literal
octavian `star`, `normSq=q` and `fieldNormPoly=F`. For real parameters s,t let

    x(s,t) = −3t + s i√3 + t i√6,
    y(s,t) = −3s − 5t i√3 + s i√6,
    N = 3(s²+5t²).

Then q(x)=N and q(y)=5N. For EVERY original-coordinate input v, the exact
quadratic-form identities are

    q(y⋆v)   =  5 q(x⋆v),
    cm2(y⋆v) = −5 cm2(x⋆v),
    cm3(y⋆v) =  5 cm3(x⋆v),
    cm6(y⋆v) = −5 cm6(x⋆v).

Consequently `F(y⋆v)=625 F(x⋆v)`. Whenever `(s,t)≠(0,0)`, the actual
normalized profiles `Q_x(v)=F(x⋆v)/q(x)^4` and `Q_y(v)` agree on all real
inputs, and hence on the actual ClockSphere. This retains full polynomial
profiles, not sample equality or equality only at the clock curve.

The coefficient identity behind it is

    L_y = A L_x,   A=M_(√2+i√3) τ,

where M is ORDINARY field multiplication and τ flips √2 alone. The two
products remain distinct. The 64×8 closure matrix for `A L_x=L_(Ax)` has
kernel `span{e6,−3e0+e7}`. Two explicit null vectors and an exact 6×6 minor
with determinant 36864 certify the kernel. The certificate also checks
`AᵀDA=5D` and `AᵀH_j A=5ε_j H_j` for signs `(−1,+1,−1)`, directly using
the three actual cm quadratic forms. No converse classification theorem is
required for this construction.

For integer s,t, the original lattice coefficient vectors are exactly

    c_x = (−6t,0,0,0,0,0,s+3t,t),
    c_y = (−6s,0,0,0,0,0,3s−5t,s).

The literal original `octB` matrix gives `latticeVec(c_x)=12x` and
`latticeVec(c_y)=12y`; q is the PHYSICAL norm. Thus these are actual members
of the complete physical shells with norms N and 5N whenever the integer
parameters are nonzero as a pair. All lattice coefficients, including signs,
are retained; there is no external shell-count premise.

At input 1,

    F(x) = (N²−72s²t²)²,
    N²−36s²t² = 9((s²+3t²)²+16t⁴).

If st≠0, then `−N² < N²−72s²t² < N²`, so `Q_x(1)<1=Q_1(1)`. The
colliding profile is therefore nonidentity. In particular s=t=1 gives

    x = (−3,0,0,0,0,0,1,1),      q(x)=18,
    y = (−3,0,0,0,0,0,−5,1),     q(y)=90,
    c_x=(−6,0,0,0,0,0,4,1),      c_y=(−6,0,0,0,0,0,−2,1),
    Q_x(1)=Q_y(1)=49/81.

Thus the nonidentity collision graph contains an actual 18-to-90 edge with
norm ratio 5, outside the rational squareclasses `{1,2,3,6}`. This resolves
the explicitly open stronger assertion in V114 `COLLISIONS.md` lines134–137
negatively, at present at exact external/paper level. It does not show a
collision between distinct prime shells or between coprime shell norms.
Both norms in this family share N; no carrier-weighted signed bound follows.

## Old necessary law, its combined arithmetic consequence and its limits

V114 `COLLISIONS.md` lines68–96 and its independent source review already
give the energy-free relative multiplier for a normalized-profile collision.
V110 `norm-transfer/NOTE.md` lines193–199 already gives even p-adic valuation
of every energy-free rational norm at primes p≡23 (mod24). Neither is new.

A short actual-coordinate derivation fixes order and physical scale. For
physical x in shell m and y in shell n with positive m,n, evaluate the common
sphere profile at `bar_oct(x)/√m`. The x image is `√m * 1`, and therefore
the normalized y image forces

    u=y⋆bar_oct(x),   q(u)=mn,   F(u)=(mn)^4.

Equality in the four nonnegative embedding-modulus AM–GM inequality forces
all four embedding moduli equal mn. The invertible four-character linear
transform then gives `cm2(u)=cm3(u)=cm6(u)=0`. This is field CM-energy zero,
not octavian conjugation zero. Actual lattice closure follows from existing
`DesertOctavian.physical_star_closed` in LatticeClosure and octavian conjugate closure. With
stored integer inputs k=12x,l=12y, the raw product `U=star l (octConj k)`
is `144u`; forgetting that scale gives the wrong norm.

Combining the two prior PAPER laws gives a universal PAPER consequence:

    v_p(m) ≡ v_p(n) (mod 2)  for every prime p≡23 (mod24).

Hence the collision graph splits according to the parity vector of these
valuations. For example a shell with odd v23 cannot collide with one with
even v23. This does not forbid the new ratio5 family. No inspected Lean
supplier proves this combined parity law. It gives zero off-block profile
matches, not signed cancellation among the retained weighted shell terms.

EF necessity has no converse: x=1 in actual shell1 and y=1+i in actual
shell2 have `u=y`, `q(u)=2`, and all cm coordinates zero, but the legal
unit-sphere input v=(1+i√3)/2 has `Q_x(v)=1`, `Q_y(v)=1/16`. Original
lattice coefficients for x,y,v are respectively `(2,0,0,0,0,0,−1,0)`,
`(2,0,0,0,1,0,−1,0)`, `(1,0,0,0,0,0,0,0)`. These use already available
V123/ProfileWitness vectors; the counterexample replay is exact external.

## Smallest selected intended-object Lean unit

Root selected the universal two-parameter family and actual shell18/shell90
nonidentity endpoint, after the coordinator's bounded duplicate check. Prove
the four universal transport formulas by `ring` over the original generic
`star`, then obtain `fieldNormPoly` multiplier625 and normalized equality.
Prove physical lattice coefficient identities for integer s,t, norm formulas,
and nonidentity for real st≠0; finish with explicit actual `ShellIndex 18`
and `ShellIndex 90` witnesses and full `ClockSphere` profile equality.
Include the explicit rational squareclass exclusion: for each
`d∈{1,2,3,6}`, there is no rational r with `5=d*r²`. This arithmetic
endpoint makes the squareclass refutation part of the Lean target.

Existing exact suppliers: `ClockAlgebra` definitions, `normSq_star`,
`normSq_octConj`, `fieldNormPoly_leftRotate`, `star_smul_left/right`;
`OctavianLattice.latticeVec_apply`, `mem_shell`; `PhysicalLifts` physical
norm/rotation bridge; `V158.shellMap_physical` in HistoryMaps; `ClockMaximum`
`sphereOne` and its field norm. There is no missing substantive mathematical
hypothesis for this direct family proof. The semilinear-kernel classification
and its external matrix certificate need not become premises.

If the separate universal EF/parity bridge is later selected, missing Lean
suppliers are the sharp AM–GM equality-to-cm-zero lemma, the unequal-shell
normalized-profile evaluation bridge, and the prime23mod24 rational-norm
valuation theorem. `clockCollision` is unnormalized same-shell equality and
must NOT be used as a cross-shell predicate. Existing V150/V151 isometry
results assume equal norms and do not supply the unequal-norm arithmetic law.
A coordinate proof of parity can split √2,√3 modulo p, use −1 nonsquare to
force every numerator coordinate divisible by p, then descend; those residue
and valuation steps still require proof. No abstract-number-field premise is
silently supplied by `ClockAlgebra`.

## Reproduction and checkpoint

From `/Volumes/data/Projects/motu`, first run the exact driver guard:

    python3 plugins/desert-rh-claude/scripts/driver.py check --host codex

Then run `exact_certificate.py` in this directory. It prints the full exact
certificate to stdout and writes no source file. Portable saved output is
`exact_certificate.json` in this same candidate directory, byte-identical to:
`.rh-worktrees/lattice-collab/.build/v204-collision/exact_certificate.json`.
The script compares BOTH original multiplication tables with modern
`ClockAlgebra`; hashes and the corrected exact minor are in the output.
The retained diagnostic list records an exploratory nonsquare determinant
request and an auxiliary strictness-decomposition typo caught by assertion;
the final full replay passes.

Canonical resume passed 90 manifests / 7,545 unchanged files. Read-only skill
continuity recovery reported stale runtime snapshot/schema/listing bounds,
with `evidence_drift=[]`; root was notified, and no root-owned metadata was
rewritten. All jobs complete; no background job, scan, Lean author or successor
was started. Next action belongs to root: save a fresh formalizer packet for
the selected family/actual-witness unit, then independent intended-object
build and axiom review. Signed control and exact RH implication remain open.
