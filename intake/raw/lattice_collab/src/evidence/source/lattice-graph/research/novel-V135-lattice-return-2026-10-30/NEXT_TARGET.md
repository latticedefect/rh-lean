# Next target: orientation-sensitive return in the full balanced component

Reuse V135's actual parameter exchange and exact quaternion-lattice slice,
plus its primitive three-coordinate return law. Do not rederive the mesh law,
rerun selected examples, or extend its odd-shell exclusion to four coordinates.

The full balanced original-lattice factor has s,t∈Z, A=2u∈Z, C=2w∈Z,
A and C of the same parity, and 2(s²+t²)=A²+C². For a primitive integer
circle label (P,Q,D), D>0, P²+Q²=D², gcd(P,Q)=1, the saved paper criterion is

    K=AP−CQ,  H=((P+Q)A+(P−Q)C)/2,
    G=gcd(Ds,Dt,K,H),  λ,μ∈(D/G)Z.

Read the exact source/paper proof before using it. It has not been promoted to
Lean. Its numerator map on (A,u+w) has determinant D², so primes outside D
cannot create new primitive content. At primes dividing D, orientation can
change cancellation. The same actual factor with circle labels (3,±4,5)
already has exact returned witnesses at norms 1 and 625; their claimed minima
are paper consequences, not finite-certificate conclusions.

Seek and prove a useful prime-power/content law explaining which orientations
absorb a denominator, including the prime2 lattice parity and zero-coordinate
cases. First screen local existing results and the saved full content argument.
Formalize the actual four-coordinate lattice-return bridge as needed, then
prove the additional orientation law over the original coefficients. A gcd
restatement or another table of witnesses alone is insufficient discovery.
Keep rational circle labels explicit, both branches and external history signs
retained, and distinguish signed-history signs from circle conjugation.

The other rational conics, full-profile converse and other exceptional
components remain separate coverage gaps. Count bounds need original factors,
norms, multiplicities, every prime power and original weights restored. Uniform
actual-height transfer, an independent signed inequality and the exact RH
implication remain three distinct open obligations. No successor is started
by saving this handoff.
