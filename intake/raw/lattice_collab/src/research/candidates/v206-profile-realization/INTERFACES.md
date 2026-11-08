# V206 selected proof contract

Selected target: actual_mpm_primitive_coprime_obstruction, namespace DesertOctavian.V206.
For p:Nat prime and odd, e:Nat, n=p^e>=5, x:ShellIndex n, y:ShellIndex m with m>=1 and Nat.Coprime n m, and original coefficient witness c:VecZ with latticeVec c=x.1 and exists i, not (p:Int) divides c i, the actual scaled CM transport linkedTransport (physicalVec x.1) (physicalVec y.1) n m false true forces x into one of (0,7),(3,6),(1,5),(2,4). No y primitivity. No identity-profile corollary without a proved supplier. Other signs, small norms2/3,2-powers, imprimitive classes and signed/RH duties remain separate.

Root owns MPMLattice.lean, CoprimeObstruction.lean, checks/audits and release. Arithmetic author owns PrimePowerBlock.lean. Algebra author owns MPMCoordinates.lean. All source under this candidate; frozen V205 sources are read-only.

## PrimePowerBlock API

Use imports ClockAlgebra (standard infrastructure) and namespace DesertOctavian.V206. Define
`blockZero (z : Fin 4 → Z) := (z 0=0 ∧ z 1=0) ∨ (z 2=0 ∧ z 3=0)`
`crossDiv (n:Nat) (z:Fin 4→Z) := (n:Z) ∣ z0*z2 ∧ (n:Z) ∣ z0*z3 ∧ (n:Z) ∣ z1*z2 ∧ (n:Z) ∣ z1*z3`.
Prove `primePower_block_zero (p e : Nat) (hp:p.Prime) (hn:5<=p^e) (z:Fin4→Z) (hunit:exists i, not (p:Z) ∣ z i) (hcross:crossDiv (p^e) z) (hsq:forall i, (z i)^2<=4*(p^e:Nat)) : blockZero z` (cast RHS to Int explicitly). Oddness not needed for this generic lemma. Helpful cancellation lemma for gcd(n,m)=1 and n*integer= -m*product may also be proved. No assumed factorization or native decision.

## MPMCoordinates API

Import CrossShellSupport (frozen V205, compiled fresh by new checker). Namespace DesertOctavian.V206; noncomputable section.
`inA (x:VecR) := x 1=0 ∧ x 2=0 ∧ x 4=0 ∧ x 5=0`
`inB (x:VecR) := x 0=0 ∧ x 3=0 ∧ x 6=0 ∧ x 7=0`
`diagA x : Fin4→R := ![2*x0,2*x7,2*x6+4*x3,2*x6-2*x3]`
`diagB x : Fin4→R := ![2*x1+2*x5,2*x1-2*x5,3*x2+x4,x4-x2]`.
Use existing V205.linkedTransport x y a b false true; all scale hypotheses a,b>0 and `a*normSq y=b*normSq x` available. Endpoint root sets a=n,b=m and qx=n,qy=m. Obtain inA x∨inB x (and y) using V205 support theorem, no new assumed support.
Prove norm identities under inA/B: 4*normSq x = d0^2+6*d1^2+d2^2+2*d3^2 (A), and d0^2+d1^2+d2^2+3*d3^2 (B).
Prove AB and BA impossible for positive norms/scales with the scaled norm and linked transport hypotheses. For same cut A or B, prove all four diagonal cross identities a*(diag y i)*(diag y j) = -b*(diag x i)*(diag x j) for (i,j)=(0,2),(0,3),(1,2),(1,3). Bundle as conjunction or indexed theorem with root-confirmed API; send exact declarations early.
No full partner parameterization or positive-fiber theorem selected. Use explicit star/CM polynomial identities; external RREF only guides proofs. Preserve default limits.

## Lattice data for root

A physical x=(a,0,0,b,0,0,c,d) has original coefficients (2a,0,0,6b,0,-24b,-a-16b+c,-15b+d). Hence with original coefficients c:VecZ and supportA, diagA has integral coordinates (c0,5*c3+2*c7,c0+6*c3+2*c6,c0+5*c3+2*c6). If odd prime p divides all four, it divides all original c (use support forcing c1,c2,c4=0,c5=-4c3, then cancellation of2).
B physical x=(0,a,b,0,c,d,0,0) has integer coordinates (r,s,h,k)=(a+d,a-d,2b,c-b), coefficients J(r,s,h,k) listed in partners/PARTNERS.md and exact integer left inverse in CERTIFICATE.json. diagB=(2r,2s,2h+k,k). Integrality and p-content follow without any normalization/rationality premise. Same-cut y supplies its integral diag vector, no primitivity needed.

Paper partners/PARTNERS.md and exact CERTIFICATE.json are guides, never Lean premises. All proof claims await source-matched build, complete defining-module audit and fresh independent review; commit/push before successor.
