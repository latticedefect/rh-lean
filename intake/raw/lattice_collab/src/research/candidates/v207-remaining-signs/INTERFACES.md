# V207 selected pmm original-lattice endpoint

Namespace `DesertOctavian.V207`; do not change frozen V205/V206.
Root endpoint: p:Nat prime, p!=2,p!=3, n=p^e>=5, m>=1 and Nat.Coprime n m;
actual i:ShellIndex n,j:ShellIndex m; c:VecZ with latticeVec c=i.1 and
exists k, not (p:Int)|c k; full V205.linkedTransport physicali physicalj n m
true false. Conclusion `V206.knownPlane (physicalVec i.1)` only.

## PMMCoordinates author

Import `CrossShellSupport`. Define:

```
inA x := x1=0 /\ x3=0 /\ x5=0 /\ x6=0
inB x := x0=0 /\ x2=0 /\ x4=0 /\ x7=0
splitA x := ![x0,3*x7,3*x2+x4,x4-3*x2]
splitB x := ![2*x1+2*x5,2*x1-2*x5,2*x6+4*x3,2*x6-2*x3]
```

APIs analogous to V206, with a b:Real and actual linkedTransport true false:

- `pmm_support x y a b (ha:0<a) (hb:0<b) h` returns
  `(inA x ∨ inB x) ∧ (inA y ∨ inB y)`.
- `norm_splitA x hx`: `3*normSq x=3*z0²+2*z1²+z2²+z2*z3+z3²`.
- `norm_splitB x hx`: `4*normSq x=z0²+z1²+z2²+2*z3²`.
- `pmm_not_AB` and BA, arguments x y a b ha hb hxpos hx hy h; conclusion False.
  Use actual cm2 entry(0,1) = +q on A, -q on B; no scaled norm premise needed.
- `pmm_cross_splitA/B x y a b hx hy h`: conjunction in order02,03,12,13
  of `a*split y i*split y j = -b*split x i*split x j`.

Full actual CM equations/certificate in cm/ by completed discovery worker;
no external result is a Lean premise. Reuse accepted V205 entry formulas.

## PMMLattice author

Import PMMCoordinates and PrimePowerBlock. Own lattice definitions and proofs.
Root certificate lattice/CERTIFICATE.json gives formulas, not proof premises.

```
latticeSplitA c := ![-10*c2-c6,28*c2+3*c7,c2+c4,c4]
latticeSplitB c := ![4*c3+c5,c1-4*c3-c5,c1+6*c3+2*c6,
                    6*c3-c5+2*c6+2*c7]
recoverA z := ![6*z0,0,3*(z2-z3),12*(z2-z3),3*z3,
                -48*(z2-z3),-3*z0-30*(z2-z3),z1-28*(z2-z3)]
recoverB z := ![0,2*z0+2*z1,0,2*(z2-z3)-3*(z0+z1),0,
                14*z0+12*z1-8*z2+8*z3,8*z0+8*z1-5*z2+6*z3,
                8*z0+7*z1-5*z2+5*z3]
```

- `latticeSplitA/B_physical c hx`: `splitA/B (physicalVec (latticeVec c)) = fun i => (latticeSplitA/B c i:Real)`.
- `three_coefficients_A c hx i`: `3*c i = recoverA (latticeSplitA c) i`.
- `two_coefficients_B c hx i`: `2*c i = recoverB (latticeSplitB c) i`.
- `recoverA/B_dvd p z (hz:∀i,p∣z i) : ∀i,p∣recoverA/B z i`.
- `latticeSplitA_prime_unit p hp (hp3:p!=3) c hx hc` and B with hp2:p!=2,
  conclude exists i, not(p:Int)|latticeSplitA/B c i.
Use V206.prime_dvd_of_dvd_two_mul for B, prove analog at3 for A.

## Root

PMMCoprime imports PMMLattice and V206 CoprimeObstruction. Reuse V206
primePower_block_zero and crossDiv_of_real_scaled_products. Prove coordinate
square bounds, block-zero to existing knownPlane, and actual endpoint. Own
combined checker/Audit/release/map. Each author keeps failed sources/logs,
default limits, permitted standard axioms; source freezes before review.
