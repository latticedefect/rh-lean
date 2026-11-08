# V291 core E/D acceptance scope

This candidate formalizes only endpoints 1–3 of the original intended statement (SHA-256 830e2141428b2d580a6b47f8e9a3dc104d9c8228a1ad05c522ae273856ffeb12), retained verbatim in evidence/ORIGINAL_INTENDED_STATEMENT.md. P/C/F remain outside scope.

The four objects are endpointCoeff, windowN, lowerPrimes and primeDeficit. Their exact original definitions apply with one explicit syntax correction: the primeDeficit summand is `(Real.log p - g p)` inside both finite sums. This corrects summation grouping; it changes no mathematical specification. The reviewer independently elaborates definition equalities and exact intended endpoint propositions, with their own complete harness axiom audit.

Required endpoints:
1. Nonnegativity, zero off the block, and exact endpointMass = sum(endpointCoeff * g), without a factor two. The candidate proves these for all real block parameters, stronger than the original x>=2,w>1 requirement.
2. For every real x>=128 and every nonprime n in blk(x,2), the strong lower bound 1/(256*sqrt(2)*minFac(n)*sqrt(x)); also 1/(512*x). For every nonprime n in blk(x,4), 1/(1024*x). All proper prime powers and real endpoints remain.
3. For every real x>=128, N=ceil(4*x)-1, original nonnegative/log box on 1..N, literal divisor rows on (N+1)/2..N, and endpointMass g (2*x) 2 <= localizationR (2*x) 2, the joint deficit is <= 1024*(1-1/sqrt(2))*((log(4*x))^2+3*log(4*x)). The joint deficit is primeDeficit x g + card(lowerPrimes x)*(log(2)-g(2)); the common offset MUST remain. The intermediate bound <=1024*sqrt(x)*endpointMass g (2*x) 2 requires only box and divisor rows.

Exact-scope review must check the four distinct divisors of 2p, the row endpoints for real x, g(1)=0, minFac(2p)=2, the injection of lower primes into the upper block, and every positivity restriction used by the mass comparison. Original V287/V288 definitions and proofs are unchanged suppliers, freshly rebuilt by the author and independently rebuilt for review.

Author evidence is a candidate, not acceptance. Independent default-limit source-matched compilation, complete transitive axioms for all 95 owned constants (including module-owned generated declarations), and a nonauthor intended-object review remain required. The typed harness is supplementary and cannot replace these gates or the unchanged repository verifier.

No absolute signed prime bound, LP optimum, converse, TwoWidthBound, node S, node I or RH is concluded. Actual-height transfer is unchanged. No fixed finite experiment replaces a universal argument.
