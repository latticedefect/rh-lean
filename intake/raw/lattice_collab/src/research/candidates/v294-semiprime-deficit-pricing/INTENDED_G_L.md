# V294 intended finite semiprime graph and signed low-prime pricing

Author development target. Paper reviewed, NOT a completed Lean claim. Only G/L
from graph-r2 are authorized. Coordinator targeted duplication: core D covers q=2;
the all-small-prime sum and arbitrary signed pricing are additional scope.

Namespace DesertTargetAudit.V294, import accepted EndpointBounds (thus E and V288).
Keep the original V287.blk, V288.endpointMass/localizationR, V291.windowN and exact
natural W endpoints unchanged. Define the following intended objects literally:

    smallPrimes x := (Finset.Icc 2 (Nat.floor (Real.sqrt x))).filter Nat.Prime
    partners x q := (Finset.Icc 2 (V291.windowN x)).filter
      (fun r => Nat.Prime r AND q*r in V287.blk (2*x) 2)
    deficit g p := Real.log (p:Real) - g p
    graphDeficit x g := sum q in smallPrimes x,
      (((partners x q).card:Real)*deficit g q +
        sum r in partners x q, deficit g r)/(q:Real)
    graphBudget x := 512*(1-1/Real.sqrt 2)*
      ((Real.log (4*x))^2+3*Real.log (4*x))

The finite interval bound in partners loses no actual edge: all q>=2 and
q*r<4*x imply r<=windowN x. Prove the exact real-interval equivalence if used.
All definitions may be noncomputable where ceilings/sqrt require it.

Shared hypotheses: x:Real with256<=x; g:Nat->Real;
  hg0: forall n,1<=n -> n<=windowN x -> 0<=g n;
  hgB: forall n,1<=n -> n<=windowN x -> g n<=Real.log n;
  hW: forall m,(windowN x+1)/2<=m -> m<=windowN x ->
      sum d in Nat.divisors m,g d=Real.log m.
Natural division in hW is literal.

G1: graphDeficit x g <=512*Real.sqrt x*V288.endpointMass g (2*x) 2.
G2: additionally hJB: V288.endpointMass g (2*x) 2 <= V288.localizationR (2*x) 2,
    conclude graphDeficit x g <=graphBudget x.

L: shared hypotheses and hJB, arbitrary u:Nat->Real, M:Real, hM:0<=M, and
    hPrice: forall p in smallPrimes x,
       (p:Real)*max(-u p)0 <=M*((partners x p).card:Real),
    conclude
       sum p in smallPrimes x,u p*g p <=
       sum p in smallPrimes x,u p*Real.log p + M*graphBudget x.
No positive-degree assumption is allowed. This is a signed pricing theorem,
not an affordable-M theorem and not a bound on its signed logarithmic main sum.

Proof mechanism: q<=sqrt(x), qr>=2*x implies r>=2sqrt(x)>q; q,r are distinct
primes. Four divisors and g1=0 give g(qr)=deficit g q+deficit g r. minFac(qr)=q;
accepted E at base2x gives coefficient>=1/(512*q*sqrt(x)). The multiplication
map on these pairs is injective because minFac recovers q. Nonnegative endpoint
mass extends the image sum without double counting. G2 uses the existing exact
scaled localization formula. For L use -u*delta<=max(-u,0)*delta and drop only
nonnegative partner-deficit terms. No statistics or new arithmetic supplier.

EXCLUDED: full-certificate D, cascade R/419J, prime-density B1-B5, new experiments,
LP optimum, converse, independent absolute signed bound, TwoWidthBound/S/I/RH.
All proper prime powers remain in the underlying endpoint mass as nonnegative
unused terms; no assertion that the graph exhausts that mass.

Acceptance later requires fresh independent typed intended-object checks, native
rebuild of all actual project imports, complete module-owned/transitive axioms
exactly once per constant, no custom axioms/sorry/admit/native_decide/raised limits.
Compile and repair in development before final freeze. This packet alone permits
source/plan work; root must admit the concrete shared-wrapper launch plan first.
