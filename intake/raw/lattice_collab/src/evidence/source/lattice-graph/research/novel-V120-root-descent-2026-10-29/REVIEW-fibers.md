# Independent review: actual partial root fibers

Reviewer: root; author: `/root/desert_norm_transfer`.
Reviewed `RootFibers.lean` at SHA256
`aa20967e40e16c2cbe1895305b5f25897a11cfdcd43db11a754d00253c2b7ce8`.

The kernel is the actual integer product over the finite set D, not a
surrogate polynomial variable. The primality premise is explicit. The
factorization lemmas prove each specified exponent and zero exponents outside
D, so the kernel is positive and different residue vectors have different
kernels. The forward fiber proof divides the actual integer by this kernel,
then reconstructs a d-th power from its divisible prime exponents. Positivity
and d>0 are used in reconstruction and uniqueness. The reverse direction uses
the actual factorization of a product and power.

`partial_root_fiber` preserves both integer bounds. The extra `m<=N` on its
right is redundant but proved, not assumed: q>=1, d>=1 and m>=1 imply
m<=q*m^d<=N. The division cutoff m^d<=N/q is exact natural-number division;
no equality of rounded complementary cutoff products is asserted. Empty D,
d=1 and N=0 are included by the statements.

`partial_root_fiber_sum` permits arbitrary complex coefficients, and hence
does not delete weights when reindexing. The cpow specialization uses positive
real natural-number bases; its branch of complex logarithm is justified by
the existing nonnegative-real product and natural-power identities. The
family expansion partitions actual integers by their exponent residues and
proves that the existing `lamN` character is constant on each fiber.

`partial_root_family_scaled` makes the inner exponent literally -s. At
s=1/2+it, `residueKernel_critical_clock` exposes the kernel size
q^(-1/(2d)) and phase exp(-i(t/d)log q); the inner sum remains at height t.
This proves the actual height/cut link at all positive root degrees.

No quantitative signed estimate follows from these identities. In particular,
for a general proper D the partial family includes only integers whose
outside-D exponents are divisible by d. This is not automatically the full
Mangoldt/taper gate. The arbitrary-weight reindexing theorem is available
when that exact relationship is investigated.

No semantic defect found. Final certification additionally requires the
fresh integrated build and named transitive axiom audit recorded in
`VALIDATION.json`; the author's local build alone is not the release evidence.
