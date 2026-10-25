# Fold, Ward, and clipping operator audit — 2026-09-06

This is a read-only source and receipt audit. No Lean, MCP, build, or numerical process was run for it. The words *sheet swap*, *Wick rotation*, *golden fold*, and *Ricci flow* name several different objects in the current tree; equations below should not be transferred between them without an explicit map.

## The operators that actually exist

| object | exact source | proved content | limitation |
|---|---|---|---|
| Level-167 Fricke sheet swap `W` | `ClassicalRH/Confluence/GoldenCycleWitness.lean:48`, theorems at 78, 86, 90, 93 | `W²=I`, `WB=BW`; for `v1=e4-e6`, `v2=e7-e8`, `(B²+B-I)vi=0` and `W vi=-vi` | On `span(v1,v2)`, `W=-I`. It therefore preserves both distinct golden eigenspaces; it does **not** exchange the roots `1/phi` and `-phi`. |
| Generic Brandt-system sheet swap | `ClassicalRH/Confluence/TowerSystem.lean:34-52`, `photon_eigen` at 57, `fricke_preserves_photon_eigenspace` at 67 | bundles Eichler relation, `W²=I`, `WB=BW`, and Ward rows `B 1=3 1`; proves `B(W1)=3(W1)` | The generic theorem does not prove `W1=1`; that needs level data. |
| Brandt time evolution | `RHClose/BrandtUnitary.lean:79` (`U(t)=exp(-itS)`), 274 (`UB(t)=exp(-itB)`), `Wc_commute_UB` at 287, `U_eq_conj_UB` at 320 | `Wc UB(t)=UB(t) Wc`; `U(t)=Dh^-1 UB(t) Dh` | `U(t)` is time evolution, not the sheet swap. No theorem currently states `Wc Dh=Dh Wc`, hence direct `Wc U(t)=U(t) Wc` is not exported. It is a finite consequence expected from the equal weights on the swapped pairs. |
| Golden companion block | `ClassicalRH/Confluence/LucasSpine.lean:36` | `C=[[0,1],[1,-1]]`, with `tr(C²)=3`, `tr(C³)=-4`, `tr(C⁴)=7`, etc. | The trace identities do not supply an operator exchanging the two eigenvalues. |
| Scalar golden quarter-turn | `ClassicalRH/Confluence/GoldenSpiralQuarterTurn.lean:34`, theorems at 37, 43, 49, 55 | `G=phi*i`, `norm G=phi`, `arg G=pi/2`, `G²=-phi²`, `G⁴=phi⁴` | This is one complex scalar. Its header explicitly leaves CPT, shell, and prime-spiral readings at identification tier. It is not a two-dimensional Brandt operator. |
| Lattice golden operators | `RiemannHypothesis/GoldenTerminiLeech.lean:112-119,130-145` | In dimensions 8 and 24: order-five integral isometries; `theta=A⁴+A`; `theta²+theta=I`; Gram symmetry; the d24 Gram is welded to the corpus Leech generator | These do not define Galois conjugation and are not connected to the 15-class Brandt `W` or `B`. |
| Ihara reciprocal/Wick algebra | `ClassicalRH/WickFunctionalEquation.lean:35-47`; also `ClassicalRH/Confluence/WindingFace.lean:162-175` | `P(u)=u²q P(1/(qu))`; the reciprocal map sends roots to roots and transforms norms by `1/(q norm u)` | `orbit_a_Z_symmetric` at 73-76 is only commutativity of two summands. `riemann_hypothesis_from_wick` at 127 depends on the explicit axiom `weil_positivity_implies_rh` at 111; it is not an unconditional bridge from the finite fold to zeta RH. |
| Linear clip operator | `RiemannHypothesis/RicciClip.lean` | `flowIter_tendsto_kernelProjection` at 163 under `abs(1-dt*g i)<1` on nonzero modes; energy antitone at 309 under `0<=dt*g i<=2`. At 167, `M=3D-BD` (345), Ward gives `M photon=0` (384), `M` is PSD (400), its kernel is exactly the photon line (547), and `flow_clips_to_photon_167` (652) gives convergence to a scalar photon. | This is the linear iteration `x -> x-dt Hx`. It is not the nonlinear Ollivier edge-weight flow and performs no vertex shedding. |
| Nonlinear Ricci surgery | receipts `94_ricci_shed_all_primes.txt:198-205`, `123_exact_surgery_all_primes.txt:78-83` | At 167 both procedures give core size 12 and shed set `{0,11,12}`; receipt 123 gives exact-map `kappa*=-0.217613`. | This is saved computation, not a Lean theorem. Receipt 123 says receipt 94 differs at 16/76 other primes. |
| Ward identities | `RHClose/WidthWard.lean:69-82`, 115-118, 132-136; `RHClose/WardPositivity.lean:54-112,204-208` | Row sums of the explicit Hecke matrices equal `sigma_1(m)`; the photon L-series is `zeta(s)zeta(s-1)` for `Re(s)>2`; symmetric/nonnegative row bounds imply `C I-B` PSD, with an Eichler-weighted version. | These are row-sum/eigenvector and quadratic-form identities. Their interpretation as a gravitational diffeomorphism Ward identity is not formalized. |
| Mirror-split obstruction | `RiemannHypothesis/MirrorSplit.lean:44-91`; level-167 instance `ClassicalRH/Confluence/CrystalMirrorSplit.lean:52-80` | Independent mirror legs produce a negative vector; coincident legs give a square; the exponential legs coincide exactly at `sigma=1/2`. The explicit golden `v1,v2` are independent and instantiate the negative split. | The crystal file says no map to the continuous Weil form is supplied. This is an obstruction/collapse criterion, not an inside/outside cancellation theorem. |

There are also fifteen unrelated matrices named `U0` through `U14` in `ClassicalRH/Confluence/FrickeWitness.lean`. They are 4 by 4 integral change-of-basis witnesses satisfying `Ui^T Di Ui=Gi` and `det Ui=1`; they are not the global sheet swap. Likewise `RHClose.BrandtUnitary.U` is evolution, not Fricke `W`.

## What composes now

The exact 167 data imply a short missing finite chain. `W` swaps only `(4,6)` and `(7,8)`. The Eichler weights are 1 on these four indices and the exceptional weights occur at fixed indices 0 and 11 (`TowerSystem.lean:73-76`; `WardPositivity.eichlerWeights_ne_one_iff`, lines 253-254). Hence `W` commutes with `D`. Together with `WB=BW`, this implies

`W (3D-BD) = (3D-BD) W`.

After casting, the same equality makes `W` commute with `H167`, every linear step `I-dt H167`, every `flowIter`, `Dh`, and therefore the symmetrized unitary `U(t)`. These consequences are not presently named in the searched Lean sources. They connect existing definitions without a physical identification.

Ward gives the complementary parity statement. The photon is `D^-1 1`, so it is `W`-even because the weights are constant on the two swapped pairs. The golden plane is `W`-odd by `fricke_parity`. Thus its photon projection is zero. Under the step-window hypothesis of `flow_clips_to_photon_167`, every vector in the golden plane should converge to zero, while the photon is fixed. This is a precise finite inside/outside cancellation statement for the **linear** clip only.

The nonlinear receipt has a related but different pattern. Receipt 96 (`96_two_boundary_conditions_coincide.txt:1-27`) finds both golden modes zero on cells `{0,11,12,14}` and `kappa(e)w(e)->0` on four dead edges; the exact 167 shed set is `{0,11,12}`. Hence there is overlap, not equality: cell 14 is a golden zero but is kept, and dead edge `(7,8)` joins the Fricke-swapped golden cells which are also kept. This does not establish that nonlinear shedding intertwines with `W`.

## The genuinely different radial mirror

No searched pre-existing active or older Lean source states the centered anti-commutation on the compressed golden block. `WedgeIdentity` proves scalar identities, `WickMagicGap` proves `phi²-2=phi^-1`, and `GoldenSpiralQuarterTurn` proves scalar complex multiplication. During this audit root added the finite coordinate adapter `RHClose/verification/September06GoldenMirrorPrototype.lean` (final source SHA-256 `40c681835d2e6c55e90ca7e055cadbaf20dcf5e8ed6e3cd4fa504a3218074557`). Its eight theorems at lines 28-54 now certify the following relations. The final guarded MCP receipt is `September06GoldenMirrorPrototypeFinal.safe-mcp.json`; diagnostics were complete and `squared_conjugates_sum` reported only the standard three axioms.

In the ordered basis `(v1,v2)`, direct reading of the literal Brandt matrix gives

`M = B|gold = [[0,-1],[-1,-1]]`.

For the integral quarter-turn `R=[[0,-1],[1,0]]`, one has

`R²=-I`, `R M R^T=-I-M=-M^-1`,

and therefore

`R M² R^T=(M²)^-1`, `M² + R M² R^T=3I`.

The last equality is the operator-level form of the already formalized scalar identity `phi²+phi^-2=3` (`WedgeIdentity.phi_sq_add_inv_sq`) and agrees with `LucasSpine.trace_C2=3`, but it is stronger than either scalar/trace statement. It supplies an exact fold-to-Ward coefficient `3`; it does not identify that coefficient with a physical photon or prove an RH inequality. On the clip generator restricted to the golden plane, `Hg=3I-M`, the same relation gives `R Hg R^T=7I-Hg`, so the radial mirror complements rather than commutes with the clip spectrum.

This `R` is the operator that exchanges the reciprocal golden eigenvalues. The Fricke sheet swap `W=-I` on the same plane commutes with both `M` and `R`. Consequently the words “sheet swap” and “Galois/radial mirror” cannot denote the same linear map there.

## Receipt conflicts and scope corrections

1. The current `138_golden_block_fricke_parity.json` has `P-138a all golden blocks in Fricke -1 eigenspace: false`: the golden block is `W=+I` at primes 23, 67, and 199, and `W=-I` at 107, 167, 191, 251, 383, 461, 499. The level-167 Lean theorem is exact, but the tower-wide slogan is false as stated.
2. Chapter 4 lines 1536-1544 report sheet-swap invariance for the 50-step shed sets at all 76 levels. Its later correction around lines 5759-5765 states that exact surgery changes 16 levels and the invariance qualifier remains provisional at those levels. Level 167 is unchanged. Receipt 123's exact list and receipt 94 agree at 167.
3. `ClipLaw.lean:72-84` records a corrected normalization: the Eichler mass is `166/12=83/6`, not the earlier `166/24`; the exact photon fractions are `3/83` and `2/83`. These are weighted projection fractions, not the vertex retention ratio `12/15`.
4. Chapter 4's black-mirror, Wick/Galois, Ward-as-diffeomorphism, and gravity readings are explicitly interpretation-grade in several nearby paragraphs. The finite equations above do not turn those readings into operator identifications.

## One testable composite theorem

A bounded next theorem beyond the now-checked two-dimensional prototype should package the actual 167 relations rather than add a physical label:

`foldWardClip167`: after casting `W` to the real 15-dimensional carrier,

1. `W D167R=D167R W`, `W M167R=M167R W`, and `W photonVec=photonVec`;
2. `W` commutes with `flowMap dt H167` and `flowIter dt H167 N`;
3. under the existing spectral step-window hypothesis, if `W x=-x`, then `flowIter dt H167 N x -> 0`.

The explicit `v1,v2` then give two immediate corollaries. The checked prototype already supplies the companion certificates `R M R^T=-I-M` and `M²+R M²R^T=3I`. Together these say: Fricke parity is conserved and clipped away from the Ward photon, while the distinct radial mirror exchanges inflation/deflation inside that odd sector. They do not claim that the nonlinear Ollivier surgery, a Kerr horizon, or the zeta zero operator is this composite.
