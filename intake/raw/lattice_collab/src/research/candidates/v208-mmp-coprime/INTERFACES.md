# V208 selected mmp original-lattice endpoint

Namespace `DesertOctavian.V208`; do not change frozen V205/V206.
Root endpoint: p:Nat prime, p!=2,p!=3, n=p^e>=5, m>=1 and Nat.Coprime n m;
actual i:ShellIndex n,j:ShellIndex m; c:VecZ with latticeVec c=i.1 and
exists k, not (p:Int)|c k; full V205.linkedTransport physicali physicalj n m
false false. Conclusion `V206.knownPlane (physicalVec i.1)` only.

## MMPCoordinates author

Import `CrossShellSupport`. Define:

```
inA x := x2=0 /\ x3=0 /\ x4=0 /\ x6=0
inB x := x0=0 /\ x1=0 /\ x5=0 /\ x7=0
splitA x := ![x0,2*x7,2*x1+2*x5,2*x1-2*x5]
splitB x := ![3*x2+x4,x4-3*x2,2*x6+4*x3,2*x6-2*x3]
```

APIs analogous to V206, with a b:Real and actual linkedTransport false false:

- `mmp_support x y a b (ha:0<a) (hb:0<b) h` returns
  `(inA x ∨ inB x) ∧ (inA y ∨ inB y)`.
- `norm_splitA x hx`: `4*normSq x=4*z0²+6*z1²+z2²+z3²`.
- `norm_splitB x hx`: `12*normSq x=4*(z0²+z0*z1+z1²)+3*z2²+6*z3²`.
- `mmp_not_AB` and BA, arguments x y a b ha hb hxpos hx hy h; conclusion False.
  Use actual cm6 entry(0,3) = +q on A, -q on B; no scaled norm premise needed.
- `mmp_cross_splitA/B x y a b hx hy h`: conjunction in order02,03,12,13
  of `a*split y i*split y j = -b*split x i*split x j`.

Full actual CM equations/certificate in cm/ by completed discovery worker;
no external result is a Lean premise. Reuse accepted V205 entry formulas.

## MMPLattice author

Import MMPCoordinates and PrimePowerBlock. Own lattice definitions and proofs.
Root certificate lattice/CERTIFICATE.json gives formulas, not proof premises.

```
latticeSplitA c := ![4*c1-c6,-c1-c5+2*c7,-6*c1+c5,7*c1-c5]
latticeSplitB c := ![c2+c4,c4,-4*c2+6*c3+2*c6,5*c3+2*c6]
recoverA z := ![4*z0,2*z2+2*z3,0,-3*z2-3*z3,0,14*z2+12*z3,
                -2*z0+8*z2+8*z3,z1+8*z2+7*z3]
recoverB z := ![0,0,6*(z0-z1),24*(z0-z1)+6*(z2-z3),6*z1,
                -96*(z0-z1)-24*(z2-z3),-60*(z0-z1)-15*z2+18*z3,
                -56*(z0-z1)-15*(z2-z3)]
```

- `latticeSplitA/B_physical c hx`: `splitA/B (physicalVec (latticeVec c)) = fun i => (latticeSplitA/B c i:Real)`.
- `two_coefficients_A c hx i`: `2*c i = recoverA (latticeSplitA c) i`.
- `six_coefficients_B c hx i`: `6*c i = recoverB (latticeSplitB c) i`.
- `recoverA/B_dvd p z (hz:∀i,p∣z i) : ∀i,p∣recoverA/B z i`.
- `latticeSplitA_prime_unit p hp (hp2:p!=2) c hx hc` and
  `latticeSplitB_prime_unit p hp (hp2:p!=2) (hp3:p!=3) c hx hc`,
  conclude exists i, not(p:Int)|latticeSplitA/B c i.
Use V206.prime_dvd_of_dvd_two_mul for A; prove cancellation of6 for B.

## Root

MMPCoprime imports MMPLattice and V206 CoprimeObstruction. Reuse V206
primePower_block_zero and crossDiv_of_real_scaled_products. Prove coordinate
square bounds, block-zero to existing knownPlane, and actual endpoint. Own
combined checker/Audit/release/map. Each author keeps failed sources/logs,
default limits, permitted standard axioms; source freezes before review.

CM suppliers: cm6(0,3) equals +q on A and −q on B; cm2 A entries(0,0),(0,4),(0,7),(0,3) reduce to 2x0x1,2x0x5,−12x1x7,12x5x7. B entries(0,0),(0,5),(0,6),(0,3) reduce to6x2x3,6x2x6,6x3x4,−6x4x6. All these cm2 formulas exist in V205; only cm6 norm-sign entry is new.
