# Independent V135 review

Reviewer: `/root/v135_reviewer`, 2026-10-30. The reviewer authored none of the
candidate mathematics and changed only this review directory.

**PASS at the stated Lean scope.** The independently frozen build, semantics,
declaration inventory, axiom audit, objects and dependencies all pass. The
broader paper argument and exact external certificate pass separately at
their stated evidence levels. No proof corrections were required.

## Exact Lean scope

`InOriginalLattice` is the actual image of integer `latticeVec` coefficients
under `physicalVec`, including the physical factor 1/12. The exact
`quaternion_lattice_iff` says `(s,u,0,0,t,w,0,0)` belongs iff `s,t,2u,u+w`
are integers. The necessity proof uses all eight original coordinate
equations. The sufficiency proof supplies actual `fourSquareCoefficients`;
there is no abstract lattice or finite-membership oracle.

With `b=(s,u,0,0,t,w,0,0)`, balance `s²+t²=2(u²+w²)`, and `x²+y²=1`, the
generic-ring numerator identity yields the exact forced swap

    i=(λt, μ(ux−wy), 0,0, λs, μ(uy+wx), 0,0),
    j=(μt, λ(ux−wy), 0,0, −μs, λ(uy+wx), 0,0).

Here `j=B(conj i)` for `B=M_(x+yh) A_b`, where
`A_b(v)=b⋆(h⋆(conj b⋆v))/q(b)`. The minus sign in the h-coordinate is
essential and agrees with this operator convention. `represented_iff_inFactor`
exhausts the complete V134 represented plane, under `b≠0`, `i≠0`, balance
and the real unit circle. It does not claim an exhaustive full-profile
collision classification. `swap_operator` retains literal `j⋆(i⋆v)/q(i)`;
`swap_profile` composes it with `A_b` and uses the proved `B A_b=−M_a`
profile-preservation identity. No inverse sign convention is substituted.

The primitive arithmetic theorem quantifies over integer `s,u,t,P,Q,D` and
arbitrary real `λ,μ`, with `gcd(s,t)=1`, `D>0`, `P²+Q²=D²`, and
`gcd(P,Q)=1`. It proves simultaneous original-lattice membership iff each
parameter is an integer multiple of `D/gcd(D,u)`. The arithmetic iff itself
does not need balance or `u≠0`; those restrictions belong to its intended
balanced represented application. Thus its generality is benign rather than
a hidden missing hypothesis. All signs and the four circle endpoints remain
admissible; there is no division by P, Q, s or t. Lean's integer gcd is
nonnegative and is strictly positive here because `D>0`.

The arithmetic proof uses integer Bezout coefficients to recover scalars from
coprime products. Primitive Pythagorean parity proves
`gcd(2P,P+Q)=1`, exactly matching the half-integral lattice slice. A second
Bezout/divisibility argument proves the necessary and sufficient denominator
mesh. The latter is not merely a sufficient common dilation.

Under balance the mesh family has actual physical norm

    q(i)=2*(u*D/gcd(D,u))²*(a²+b²),  a,b∈Z.

`swap_norm` separately gives `q(j)=q(i)`. The even-shell theorem starts with
an actual member of `shell n`, obtains its original coefficients, applies the
paired lattice iff, and uses `physicalVec_norm_shell` to identify this norm
with n. Consequently `primitive_return_no_odd_shell` excludes original
odd-n shell returns in this precise three-coordinate family. It never uses
or identifies the scaled field-norm integer J. This exclusion is not valid
for the unrestricted four-coordinate family, which has the norm-one witness.

The generic ring numerator/norm calculations include degenerate parameters.
The normalized representation and profile theorems explicitly exclude zero
outer/input vectors. No positivity, hidden quantitative estimate, real-height
restriction or averaging premise is added. The retained arithmetic labels do
not identify equal outputs or cancel external positive/negative histories.

## Separate paper argument and exact external evidence

The full `discovery/DISCOVERY.md` argument was independently read. Its inverse
basis formula gives the same four-coordinate integrality criterion. For the
three-coordinate slice, setting `w=0` makes `s,t,u` integers. A nonzero balanced
outer has `d=gcd(s,t)>0`; from `d² | 2u²`, prime valuations give `d | u`,
including prime 2 because `2v₂(d)≤1+2v₂(u)` implies `v₂(d)≤v₂(u)`.

The two individual membership conditions reduce to
`λd, μu/D` integral for the input and `μd, λu/D` integral for the output.
Let `U=|u|/d`, `δ=gcd(D,U)`. Coprime cancellation gives the simultaneous mesh
`D/(dδ)`. This proves the paper norm spectrum
`2*lcm(D,U)²*(a²+b²)`, and its positive minimum, since the two plane generators
are nonzero with disjoint supports. The valuation formulas follow immediately.
The return index is the determinant ratio against the rectangular input-only
lattice: `(D/δ)*(U/δ)`. Joint primitivity follows by dividing both actual
coefficient vectors by a common integer r: the exact mesh and uniqueness of
plane parameters then force r to divide both a and b. This does not assert
individual primitivity of each factor.

For the general original-lattice four-coordinate outer, write `A=2u`, `C=2w`,
integers of the same parity. With
`K=AP−CQ`, `H=((P+Q)A+(P−Q)C)/2`, the four integrality constraints for either
parameter are its product with `(Ds,Dt,K,H)/D`. Integer Bezout therefore
proves the paper mesh `D/G`, `G=gcd(Ds,Dt,K,H)>0`. Balance and nonzero b
ensure s,t do not both vanish, so the content is positive. In coordinates
`(A,u+w)`, the K,H transformation has determinant D²; local invertibility
away from primes dividing D proves the stated local content law. The
orientation dependence at primes dividing D is permitted and witnessed.

`paper_check.py` first ran the frozen author's replay without write flags,
then independently parsed the immutable original `octB`, `starZ` and `fieldZ`
tables. Exact rational inversion verifies the physical basis. Polynomial
reduction verifies all eight swap coordinates and the norm law. All twelve
selected three-coordinate pairs, their original integer coefficients, signs,
four endpoints and nonreturn examples were reconstructed, as were both
four-coordinate boundary pairs and their literal 8×8 ordered operators.
Those boundary pairs attain norms 1 and 625. Their **minimality follows from
the paper G-content argument**, not from the finite certificate. No shell
scan, sampled equality or numerical tolerance was used. All recorded inputs
remain unchanged. See `paper_check.json` and `paper-replay.log`.

The nonprimitive reduction, lcm/valuation presentation, return index, joint
primitivity, general four-coordinate G-content theorem and boundary minima
remain **paper_argument**. The symbolic/table calculation and selected
witnesses remain **exact_external**; they are not Lean premises.

## Build and dependency evidence

Root explicitly froze `AUTHOR_FREEZE.json` at SHA256
`fb43bb5bf116fa738e554336998b724295051dd70196b8e4078d9ce89ef9bac7`.
The independent `run_build.py` run compiled LatticeSlice, Swap, Arithmetic,
Inventory and Audit in the fresh `build-fresh.38t0xw_s` directory using the
frozen `check.sh`. It exited 0 with no warnings or errors, with network disabled
and default Lean limits. The image is
`sha256:615d1fbcfd63347082d3d1c7bf03baf7d4cd9b752afdcf707ca03fab3a00bcea`;
the actual toolchain reports Lean 4.28.0 and mathlib revision
`8f9d9cff6bd728b17a24e163c9402775d9e6a365`. All 63 captured inputs remained
unchanged before, during and after the build. An initial sandbox attempt
failed to access Docker before Lean ran; its evidence is preserved under
`sandbox-attempt-*`. The authorized retry is the successful build above.

Independent source enumeration matches all 27 public and 8 private
declarations. The environment inventory additionally identifies 17 generated
declarations, giving 52 mathematical constants, and the separate audit covers
25 named upstream suppliers. Together these give 77 distinct named audits
(112 printed audit lines with intentional overlap between the two audit
modules). Every axiom set is contained in `{propext, Classical.choice,
Quot.sound}` and matches the author output. There are no missing or unexpected
names. Inventory/Audit implementation auxiliaries are instrumentation and
are excluded from the mathematical inventory; their source was also inspected.
No admissions, custom unproved axioms, native shortcuts or raised proof limits
occur. All five fresh `.olean` files are byte-identical to the frozen author
objects. `verify_review.py` reproducibly checks the exact coverage, hashes,
objects and review artifacts; `REVIEW_VALIDATION.json` records the results.

The candidate's full local import closure comprises fourteen preserved
source/object modules. The physical lattice suppliers are matched to V127
release evidence; the V133/V134 algebraic suppliers are matched to preserved
V134 release/review evidence. Standard mathlib is pinned by the build image.
Unchanged releases are reused without rewriting or unnecessary recompilation.
All fourteen source/object pairs independently match their designated release
hashes; their local imports form a closed accounted-for dependency set.

## Limits of this result

No other rational conic, irrational-circle arithmetic classification,
general profile-to-semilinear converse, other exceptional component,
complete-shell counting/reindexing or original weighted calibration is
established. The original prime powers, taper, cuts and actual height are
not replaced or estimated. Uniform transfer, independent signed control and
the exact RH implication remain separate open obligations.
