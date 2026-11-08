# Independent review of the actual upper prime band

Reviewed on 2026-10-29 against frozen `discovery/UpperPrimeBand.lean`, SHA256 `80ac1438802ac220fb1f523453cb853c4c29d8190f9d1cdb0b122cf6a000e0b2`.

**Semantic result: pass for all seven theorem statements.** The author reports clean default-limit compilation with exit 0 and no warnings. Root is adding this source to the fresh central build and complete named transitive axiom audit. This independent source review is not a substitute for that release evidence.

## Exact coefficient theorem

`upperPrimeBand_pairs` concerns the unchanged V120 `rootCutPairs`. If `p` is prime, `p∈D`, and `p^m<=N<p^(m+1)`, any retained factorization `a*b=p^(2m)` has `a=p^e` and `b=p^f`. Primality is indispensable to this divisor classification. Both cuts imply `e,f<=m`; equality of the product gives `e+f=2m`, hence `e=f=m`. Conversely `(p^m,p^m)` meets both cuts, and its outside-D valuations vanish because its only prime divisor belongs to D. Other members of D need not be prime. The pair-set theorem validly includes `m=0`.

`rootColor_prime_power` evaluates the actual factorization product, with no surrogate coefficient sequence. `rootOf_even_half` uses `m>0` to evaluate `exp(2πi/(2m))^m=-1`. Their composition in `upperPrimeBand_coefficient` proves the exact complex equality `rootCutCoefficient D (2*m) N p=-1`. This last theorem correctly excludes `m=0`.

The hypotheses require no claim about how many primes occupy the band. They also imply no pointwise sign for `-p^(-1/2) cos(t log p)`.

## Mixing scope

`upperPrimeBand_combination` permits a finite collection of positive depths, level-specific cutoffs, and arbitrary complex coefficients whose sum is one. Its conclusion is exactly `sum_i c_i*a_i(p)=-1` when **every** level satisfies the displayed band conditions for that same prime. Normalization is essential; this does not rule out arbitrary combinations whose coefficient sum differs from one.

For levels 2,4,8,16,24 the corresponding depths are 1,2,4,8,12. A single common raw cutoff N cannot satisfy the depth-1 and depth-12 bands simultaneously: it would require `p^12<=N<p^2`. The meaningful comparison uses level-specific cuts, such as `N_d=M^d`. On paper those five cuts share the region `M^(24/13)<p<=M²` for primes in D. The Lean endpoint retains exact natural power inequalities; it does not prove this real-power reformulation, prime existence, or prime density.

## Escape and depth quantifiers

`upperPrimeBand_escape` is the contrapositive of the coefficient theorem: conditional on `p^m<=N`, a coefficient different from -1 requires `p^(m+1)<=N`. It is a necessary condition only. Admitting an additional pair does not itself prove its net color contribution changes the coefficient, nor that any desired bound follows.

`upperPrimeBand_depth_constraint` has explicit premises `m>0`, `M>0`, prime `p∈D`, `c>0`, `c*M²<=p`, the lower cutoff inequality, and an actual coefficient different from -1. The exact escape inequality and logarithm monotonicity give

`(m+1)(log c + 2 log M) <= (m+1) log p <= 2m log M`,

hence exactly the stated `2 log M <= (m+1) log(1/c)`. The proof is valid and contains no statistical input or hidden existence premise. It proves neither that the coefficient changes nor that a selected prime exists.

The source uses a lower fraction, not an exact ratio: one fixed `c` can therefore describe a whole interval of possible primes as M varies. The theorem is uniform for every prime satisfying its interval, cutoff, and coefficient-change premises, but does not assert such a prime or a coefficient change exists. Dividing by `log(1/c)` requires the additional condition `c<1`; the divided bound and reparameterization using `M²=(log t)^a` remain paper consequences, not separate Lean endpoints. None of these depth conditions is necessary for every possible correction mechanism, signed inequality, or RH proof.

## Derivative and RH boundary

These seven theorems prove coefficient identities and necessary conditions. They do not prove a derivative or logarithmic-derivative identification. The three operations must remain distinct: for a finite Dirichlet polynomial C with coefficient `a(p)=-1`, the ordinary derivative C′ has prime coefficient `+log p`, while -C′ has `-log p`. If its constant coefficient is one, the **formal negative logarithmic derivative** -C′/C also has prime coefficient `a(p)log p=-log p`, opposite the original positive Mangoldt prime coefficient. This formal identification is a separate paper calculation at this checkpoint; an analytic quotient additionally requires a nonzero denominator on its stated domain.

The coefficient constraint does not control the height-dependent cosine sum, the contributions of other prime powers and composites, or the original taper. The independent finite matrix experiment remains external exact evidence and is not one of the seven Lean theorems reviewed here. No original-weight signed desert inequality or RH implication is supplied by this prime-band module.
