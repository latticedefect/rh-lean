# Independent review: actual unequal cuts

Root reviewed `discovery/AsymmetricCut.lean`, frozen SHA256
`971a116ec0e83e8b07b93de0c33a732f3dce6063a90fac5d27261128e7709cb7`.
Semantic review passes; the central fresh build supplies compilation and
transitive axiom evidence.

The rectangular pair set retains both positive integer cuts, product k^d
and both outside-D divisibility conditions. Its first-factor color is the
unchanged V120 object. The swap exchanges A and B and conjugates the color;
averaging the two orientations yields its exact real part. The proof does
not assume an unsymmetrized rectangular coefficient is real.

For raw short cut A=2 the first factor is exactly 1 or 2. With k>0, d>0,
2 in D and B>=k^d, the corresponding second factors are k^d and, when k is
even, k^d/2. The latter changes only the retained prime-2 valuation, so all
outside-D valuations remain divisible by d. No full-prime coverage of D is
needed. The two pairs are distinct, and the second exists exactly when 2
divides k. This proves the actual symmetrized coefficient 1+c*1_(2|k),
where c is the real part of the degree-d root.

The clock theorem invokes the already proved perfect-power pair identity
on every member of the actual rectangle. It preserves k^(-s), hence the
original height. It does not claim a full unequal-family character expansion.
That additional identity is outside this release's statements.

The external experiment enumerates divisors and uses exact rational
cyclotomic arithmetic before computing floating weighted absolute sizes.
Its compared arrays use full prime coverage for the enumerated frequencies;
the stronger arbitrary-D short-cut statement is established by Lean above.
Root inspected the enumeration, symmetrization and negative-logarithmic
convolution recurrence and reran the bounded experiment, reproducing its
saved JSON byte-for-byte. The exact short-cut checks keep all powers and all
composite frequencies. Weighted decimal diagnostics remain numerical
discovery, not universal estimates or signs of a height-dependent sum.

The experiment does not establish the full correction theorem: the actual
finite projection, uniqueness, support reduction and original-weight bound
are separately proved in the release's Lean chain. Neither increasing
asymmetry nor obtaining a bounded comparison estimates the remaining gate.
