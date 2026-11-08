# V232 — octavian carry sharp bound (structural, no RH node)

**Status:** independently Lean verified at its stated scope. Structural only; it moves no RH node and supplies no signed bound. Namespace `DesertOctavian.V232`, module `CarryBound`, reusing V231 assoc/mmul/A/Phi/polar/e0 and V228 unitList. Words are lists of digits; PR is the right-nested product (a_1 outermost, the primary convention; PR [] = idM is a convention used by no endpoint), PL the left-nested product, tau := -Phi, ct the conjugate-transpose, J w = reverse (map octConj w); Zvec, DeltaL and DeltaR match V230 sgcore.py exactly (B = polar, N = B/2).

- Identities over every CommRing: `tau_eq_DeltaL_sub_DeltaR` (tau M = DeltaL M

- DeltaR M for every M); `DeltaR_mmul_A`, `DeltaR_A`, `DeltaR_PR` (DeltaR (PR w) = 1 for every word); `schur` (normSq al * DeltaL M = normSq (Zvec M)); `tau_PR_three` (length 3 is the V231 carry).

- Universal bound over the reals: `tau_PR_ge_neg_one`: for every word w with PR w 0 0 != 0, -1 <= tau (PR w); `tau_PR_eq_neg_one_iff`: equality iff Zvec (PR w) = 0; `one_add_tau_PR`: 1 + tau = normSq Z / normSq al. Integer form on original octavians: `tau_octavian`, `tauC_ge_neg_one`.

- Sharpness: `tau_w114 = -1` (the V230 s8 'tiefree' digits, normSq al = 114, Zvec = 0, DeltaL 0, DeltaR 1) and `tau_w64 = -1` ('lexmin'); `carry_bound_sharp`. `w114_strict_root_witness`: the Gauss-map chain x_k = x_{k-1}^-1

- a_k of w114 is [lam/114, W1/38, W2/13, W3/4, 0] and every nonzero node satisfies B(x,u) < 1 for all 240 units in unitList. This is a strict root-inequality witness only; the lemma that the E8 Voronoi cell is cut out by the 240 root inequalities is not proved, so no tie-free-cusp claim is made. The w64 chain has ties; only tau = -1 is proved for it.

- J-transport: `ct_mmul`, `ct_A`, `PL_eq_ct_PR_J` (PL w = ct (PR (J w))), `PL_00` (normSq of al agrees), `tau_PL` (tau (PL w) = -tau (PR (J w))), `tau_PL_le_one` and `tau_PL_eq_one_iff` (tau (PL w) <= 1 when al != 0, equality iff Zvec (PR (J w)) = 0). 1 + tau = N(Z)/N(al) is a structural norm, not the signed reader (sum w tau = sum w (tau+1)

- sum w). Minimality of 64/114 and the saturation classification are not addressed (V233). The original star, normSq, octConj, octB, latticeVec, physicalVec, latticeN, latticeProduct, V228 and V231 definitions are unchanged. The audit covers 264 defining-module constants with standard axioms only at default limits; decide +kernel only on closed integer goals, no native_decide. Suppliers V224/V228/V231 enter the author build as hash-verified committed objects; the independent reviewer recompiled all three and all 12 author targets byte-identically. No signed G/H bound, growing-height statement or RH implication follows.
