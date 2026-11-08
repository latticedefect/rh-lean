# Next: kernel-check the residue and frame route to scalar integrality

Target(P) is still open in Lean. The candidate proof is now explicit in
[structure/NOTE](structure/NOTE.md), with small exact certificates. Reuse
V125 denominator/pairing and V126 outer-factor/congruence proofs; do not
repeat them or the29million-path scan.

For every actual x∈S₂,z∈S₃ and either normalized ordered profile F, prove

    (∀v∈O, ∃k∈ℤ, 9F(v)=k) ⇒ ∃p∈ℤ, (x⋆z)₀=p.

The scalar is octavian coordinate0, not an embedding real part. In original
lattice coefficients the trace equals coefficient0 of the product.

## First bounded formalization

Create new sources outside this frozen run. Reuse V123's `latticeProduct`,
`physical_latticeProduct` and `physical_basis_star` in `LatticeClosure.lean`.
Prove only the modulo 2/3 representations and congruence bridges needed for
the kernel predicates, using the existing latticeN,Q,C,E polynomials. The
stored integer table in `structure/residue2.json` is a guide, not a premise.

Benchmark a kernel proof of the standalone norm-three residue restriction
under default limits. For c∈(ZMod3)^8 with N(c)=0 and Q,C,E of c⋆b_j zero for
all eight actual basis inputs, the seven possible classes are

    0, ±e6, ±e7, ±(e3−e5+e6−e7).

A weaker sufficient endpoint is: at least five coordinates of D(c) vanish
modulo3, where D=2 C_frame c and C_frame is the explicit matrix in V125.
Use kernel-checked finite cases split into bounded private lemmas if needed,
or a stronger algebraic certificate. No native_decide, custom axiom, raised
limits or unproved list completeness. Do not redo the failed attempt using
only constant-multiplier quadratic certificates: it found only c2².

In parallel, a fresh worker can formalize explicit frame identities/parity
and the sum-of-squares bound. These paths have independent ownership.

## Remaining assembly, with exact evidence

1. Connect `latticeFieldInteger_dvd_1296` and `fieldNormPoly_two_rotations`
   to the all-input mixed premise. Outputs have norm6N(v), so Q,C,E vanish
   modulo6. Outer extraction supplies the corresponding single-factor tests.
2. Modulo2, prove the standalone norm-two residue is0 or e7. Seven degree1
   Boolean polynomial certificates are in `residue2.json`; direct256-case
   checking is another option. Actual norm2 excludes the zero class.
3. Establish the explicit frame D=2C_frame c: integer coordinates all have
   parity c1, ΣD²=8N, and reconstruction. The norm-two residue implies common
   even frame parity; Σd²=4 then gives exactly one d_j=±2 and all others0.
   This yields the16signed axes without importing E8 covolume or shell caches.
4. Prove the eight transported modulo3 restrictions for each fixed axis a:
   N(z)=0 and Q,C,E of a⋆(z⋆b_j) zero imply at least five coordinates of D(z)
   zero modulo3. `transport3.json` records all eight small predicates.
5. Prove the mixed modulo2 trace identity: if x≠0 mod2, N(x)=0,N(z)=1 and
   mixed Q,C,E basis outputs vanish, coefficient0(x⋆z)=coefficient1(z),
   in either order. `input-tests/mixed_mod2.json` has120passing nonzero-x
   pairs per order. This finite statement still requires a kernel proof.
6. Five odd multiples of3 have square sum≥45; norm3 givesΣD²=24. Thus the
   relevant norm-three factor has even c1. Forward order uses its standalone
   mod3 restriction; reverse order first classifies the norm-two outer factor
   and then uses the transported restriction. Apply the mixed trace identity.

The residue checks depend only on actual polynomial arithmetic. The all-input
2-adic condition alone has64odd-trace residue counterexamples per order;
keep prime3 and the norm restriction. Preserve both orders and every actual
lattice quantifier. Full finite-sum reindexing(T) and literal calibration
normalization follow only after(P), and are separate Lean obligations.

## Release discipline

Use fresh bounded agents, intended-object proofs, clean reproducible builds,
full named transitive axiom audits and independent review. Update the minimal
map and coordinator state at the next meaningful checkpoint. Original weights,
prime powers, taper, cutoff and actual height remain required for RH; the
uniform transfer, independent signed inequality and exact RH implication
are not closed by this fixed-source classification.
