# V294 additive symmetric graph scope

Additional intended endpoints, paper-review PASS7d52f28f. Keep the successful
SemiprimePricing.lean c6561a91964e8b54ada16b74af629d7751d2f18449e851922f6f9b6e9a81bb4c
and all prior author-checkpoint43pins immutable. Implement a separate
SymmetricPricing.lean importing SemiprimePricing. Namespace DesertTargetAudit.V294.
One eventual combined independent acceptance review covers G/L and SG/SL.

Define literally
    symmetricDeficit (x:Real) (P:Finset Nat) (g:Nat->Real) :=
      sum p in P, (((partners x p).card:Real)*deficit g p +
         sum r in partners x p,deficit g r)/(p:Real).
Reuse existing partners,deficit,graphBudget, originalV291.windowN,V287.blk,V288mass.
No orientation restriction or exclusion of square partners may be added.

Hypotheses shared by SG1/SG2/SL:
 x>=256; P:Finset Nat;
 hP: forall p in P, Nat.Prime p AND p<=V291.windowN x;
 g:Nat->Real, original hg0,hgB,hW EXACTLY as INTENDED_G_L.md.

SG1: symmetricDeficit x P g <=1024*sqrt(x)*endpointMass g (2*x) 2.
SG2: with hJB: endpointMass g (2*x) 2<=localizationR (2*x) 2,
     symmetricDeficit x P g<=2*graphBudget x.
SL: with hJB, arbitrary u:Nat->Real,M:Real,hM:0<=M and
 hPrice:forall p in P,(p:Real)*max(-u p)0<=M*((partners x p).card:Real),
 sum p in P,u p*g p<=sum p in P,u p*log(p)+2*M*graphBudget x.
Zero-degree vertices remain permitted; no density hypothesis.

Proof: group orderedprimepairs by product. Distinct primes have at most2
orientations, each edge contribution <=512sqrt(x)*endpointCoeff*g(product).
For squares the three divisors yield g(p^2)=log p+deficit g p, and the box
0<=g p implies2*deficit g p<=g(p^2). Thus squares are covered too. All product
fibres have cardinal<=2. Apply nonnegative mass identity and scaledlocalization.
SL uses the same termwise signed argument as L. No arbitraryP vertex may lie
outside the original box; hP explicitly supplies its bound.

EXCLUDE the Q/density/cascade specialization, full-certificate D, signed radial
main bound, LP optima, TwoWidthBound/S/I/RH. Review target includes exact square
handling and both orientations; one fresh combined audit covers BOTH source
modules, exactly one record per ownedconstant, canonical declaration key.
