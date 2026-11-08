# V291 P/F acceptance scope

Only endpoint P and additional target F of original specification830e2141 are in
this unit. The original specification is copied verbatim in evidence/. Core E/D
is already accepted and unchanged. C and the independent absolute signed estimate
remain outside this unit. All hypotheses and constants below are literal.

Use exact V282.blk/kW/deltaW/detBlk, V287.blk (definitionally the same), V288
endpointMass/localizationR, and accepted V291.windowN/lowerPrimes/primeDeficit.
The new primeObjective is the finite prime restriction of V282.deltaW; the
compositeObjective is its complete nonprime complement. All proper prime powers
and real half-open endpoints remain, with no alternate kernel.

For every real x>=128, w=2 or4, g:Nat->Real, N=ceil(4x)-1, assume the original
0<=g(n)<=log(n) box on 1..N and literal W divisor rows on (N+1)/2..N.
Assume J_B: endpointMass g (2*x) 2<=localizationR (2*x) 2.

P, primeObjective_distance:
abs(primeObjective x w g - primeObjective x w vonMangoldt)
 <=7168*(1-1/sqrt(2))*((log(4*x))^2+3*log(4*x))/sqrt(x).

F, full_determinant_distance, additionally assumes
J_U: endpointMass g x 4<=localizationR x 4, and concludes
abs(V282.deltaW x w g - V282.detBlk x w)
 <=7168*(1-1/sqrt(2))*((log(4*x))^2+3*log(4*x))/sqrt(x)
   +14336*(3*(log(4*x))^2+7*log(4*x)).

Check the actual kernel envelope <=7/sqrt(x), upper-prime W pinning, use of the
common-offset deficit only after proving its sign from the box, the complete
prime/composite partition, and actual Mangoldt endpoint feasibility from accepted
V288. F's J_U must remain explicit; no actual signed bound is a premise or conclusion.
The candidate has no mathematical surface changes from the original37003b03 draft;
only lint/status-comment repairs. Independent typed definition/endpoint checks,
default-limit fresh build, full module-owned transitive axiom audit and nonauthor
source review are required. Author evidence is not independent acceptance.
