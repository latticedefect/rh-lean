# Independent review: actual central-cut coefficient

Reviewer: root; author: `/root/desert_signed_discovery`.
Reviewed the final `discovery/CutCoefficients.lean` including
`rootCutCoefficient_clock`.

`rootCutPairs` consists of actual ordered positive natural-number pairs
a,b<=N whose product is k^d, with the exact outside-D exponent divisibility
condition on both factors. No floor or continuous radius replaces either
cut. The coefficient sums a unit root color computed from the actual
factorization of its first factor. The set is closed under swapping the two
factors, and swapping is an involutive bijection.

The multiplicativity of `rootColor` uses nonzero factors; positivity of pair
members supplies that premise. The color of k^d is one when d>0. Norm one
then identifies the second color with the conjugate of the first. The finite
sum bijection proves conjugation invariance and hence zero imaginary part.
This is universal in D,d>0,N,k, including empty pair sets. D need not be
prime-only for this finite-color theorem, since nonprime valuation entries
vanish. No positivity or sign estimate for the real coefficient is inferred.

`rootCutPair_cpow` combines two nonnegative-real natural-number bases and
uses the already validated natural-power cpow theorem. It proves the exact
restored exponent -s, including the totalized zero-base cases handled by
those imported theorems. `rootCutCoefficient_clock` applies this pointwise
on the actual finite pair set. At s=1/2+it the restored height is t.

These statements do not identify the full shifted-family correlation with
the sum of coefficients; that reindexing remains paper-level. They do not
identify these coefficients with Mangoldt weights. The root-owned
unshifted square-average theorem is a separate proved identity.

Read the integer cyclotomic implementation and independently reran its 640
divisor-versus-fiber comparisons; the JSON matched exactly. This replay is
external evidence only. The report's prime-window and logarithmic-derivative
claims retain their paper/external labels. Prime-power sign reversal and
composite leakage prevent an inference from negative prime examples to a
signed bound with all original weights.

No semantic defect found in the Lean statements. Release evidence is the
central fresh build and named standard-axiom audit, not the numerical or
external integer examples.
