# Mirror and angle audit: Chapter 4 substrate

Date: 2026-09-06  
Scope: source-level, read-only audit. No Lean, MCP, Sage, or numerical process was run for this note.

## Short verdict

There is no single proved operation in the current sources that simultaneously is the golden fold, Wick rotation, Fricke sheet swap, BKL boundary reflection, and black-hole CPT mirror. These are distinct maps on distinct spaces:

| name used in the chapter | actual map/object | exact content | status and limitation |
|---|---|---|---|
| golden/Galois mirror | `sqrt 5 ↦ -sqrt 5`, hence `phi ↦ -1/phi` | exchanges the two roots `1 ∓ 1/sqrt 5` of `y²-2y+4/5`; it also exchanges the golden eigenvalues `1/phi` and `-phi` | exact field conjugation; no root permutation or spacetime reflection is constructed |
| Fricke sheet swap | `tau ↦ -1/(N tau)` on the modular curve | exchanges cusps `0` and `infinity`; fixed points are the relevant CM locus in the chapter | standard projective modular action; the current Lean file defines its matrix but does not prove the stated cusp/fixed-locus facts |
| Atkin--Lehner/Brandt sign | the literal level-167 permutation matrix `W`, with `±1` sectors | `W²=I`, `WB=BW`, and two explicit golden vectors have `Wv=-v`; the saved computation gives full dimensions `13+2` | the four displayed finite identities are kernel-proved in the active RH project; the full dimension statement is separate |
| BKL boundary reflection | parity under `tau ↦ -conj(tau)` and its modular wall images | odd/Dirichlet modes vanish on the fixed boundary | a boundary parity condition; at level `N>1` parity and Fricke sign are separate labels |
| black-hole “mirror” | two CPT-related exterior spacetimes glued at a horizon | the physical black-mirror proposal described in §4.5.6 | physical model/identification; no theorem identifies this spacetime CPT map with `W_167` |
| golden spiral step | multiplication by `G=phi i` | `|G|=phi`, `arg G=pi/2`, `G²=-phi²`, `G⁴=phi⁴` | exact complex algebra; **not an involution**, because its powers retain radial scaling |

Thus the closest literal answers to “what is the mirror?” are: CPT reflection/gluing for the black-hole model, Fricke for the arithmetic two-sheet cover, and Galois conjugation for the golden two-block data. Their proposed identification is interpretive, not an established equivalence.

## Golden fold and the two shells

The chapter constructs `M=C^6+C^{-6}` and obtains eigenvalues `1/phi` and `-phi`, both roots of `x²+x-1`; the associated projector is `P=(M+phi I)/sqrt 5` ([Chapter 4, lines 703–731](../../../../04_substrate/chapter.md#L703)). For every E8 root, the two orthogonal block norms satisfy

```
y_parallel + y_perp = 2,
y_parallel y_perp = 4/5,
{y_parallel,y_perp} = {1-1/sqrt 5, 1+1/sqrt 5}.
```

The chapter correctly calls the complementary value the Galois conjugate under `sqrt 5 ↦ -sqrt 5` ([lines 733–763](../../../../04_substrate/chapter.md#L733)). This is conjugation of algebraic values. The inspected sources do not exhibit a permutation of the 240 roots that realizes that conjugation, nor a Euclidean reflection exchanging two embedded root sets.

The later explicit `R` calculation gives two 120-point raw projected shells with squared norms `4` and `4phi²`, while orthogonal normalization gives `1∓1/sqrt 5` ([lines 4540–4567](../../../../04_substrate/chapter.md#L4540)). “Reciprocal radius” is therefore imprecise: the raw squared-radius ratio is `phi²`, and Galois sends `phi` to `-1/phi`; it is not a proved geometric map `r ↦ 1/r` between the displayed raw shells.

There are two distinct two-state constructions ([lines 4569–4584](../../../../04_substrate/chapter.md#L4569)):

1. the parallel/perpendicular blocks of one root, whose normalized block probabilities are `(1∓1/sqrt 5)/2`; coherence of an independent shell label does not follow;
2. normalized indicator vectors of the two disjoint 120-root classes in `C^240`, which are orthogonal by disjoint support.

For root adjacency `alpha·beta=1`, the partition is equitable with quotient

```
A_eff = [[32,24],[24,32]] = 32 I + 24 sigma_x.
```

Its eigenstates have equal shell populations and lie on the Bloch equator ([lines 4586–4604 and 4671–4677](../../../../04_substrate/chapter.md#L4586)). The two shells have matching inner-product distributions, called a “combinatorial mirror” in the chapter ([lines 4159–4163](../../../../04_substrate/chapter.md#L4159)); that equality of distributions does not itself supply a canonical shell-exchange operator.

The older Lean files are narrower than the prose. `Framework/Cascade/E8H4GoldenFold.lean` proves the shared Coxeter count, exponent inclusion, and the integer congruences `m ↦ 7m mod 30` ([lines 51–70](../../../../lean/Framework/Cascade/E8H4GoldenFold.lean#L51)). `Framework/Cascade/ElserSloaneShells.lean` proves arithmetic about the older list `[24,24,144,24,24]` ([lines 104–129](../../../../lean/Framework/Cascade/ElserSloaneShells.lean#L104)). Neither file proves the explicit 120/120 projector partition or a Galois action on roots.

## The different angles

These quantities should remain separate:

| quantity | defining equation | meaning |
|---|---|---|
| geometric magic angle | `cos² theta_m = 1/3`, so `theta_m=arccos(1/sqrt 3)` | angle between an individual coordinate spin axis and `[111]` |
| Bloch polar angle | `n=(sin theta cos chi, sin theta sin chi, cos theta)` | coordinate of a qubit state after choosing a shell basis and phase frame |
| spinor half-angle | amplitudes `cos(theta/2)` and `exp(i chi) sin(theta/2)` | Hilbert-space coefficients, not direction cosines |
| golden spiral angle | `2pi/phi² = 137.508… degrees` | logarithmic-spiral angular step associated with golden self-similarity |
| Wick/golden-fold angle | `tan theta_W = phi` | the golden inter-shell parameter used in `WickMagicGap` |
| Satake angle | `lambda=2 sqrt(q) cos theta` | spectral parametrization; real precisely under the Ramanujan bound |
| sphere-packing magic function | `g(x)=gRadial(||x||²)` | radial Schwartz auxiliary function in `R^8`, not an angle or preferred direction |
| Jacobi/Pólya theta kernel | `K(u)=2 exp(u/2) psi(exp(2u))` | one-dimensional log-scale kernel tied to Jacobi theta, not the sphere-packing `g` |

The exact coordinate geometry is formalized in `SpinAxisTimeGeometry.lean`: `e1+e2+e3=[111]`, `cos²(e1,[111])=1/3`, and the projected colour directions have pairwise cosine `-1/2` ([lines 93–160](../../../../lean/Framework/Substrate/SpinAxisTimeGeometry.lean#L93)). The same file explicitly marks `[111] is time` and `mu4 is proper time` as identification-grade ([lines 67–72](../../../../lean/Framework/Substrate/SpinAxisTimeGeometry.lean#L67)); the 8D `mu4` orthogonality is retained only in its docstring ([lines 162–170](../../../../lean/Framework/Substrate/SpinAxisTimeGeometry.lean#L162)).

For the shell spinor, choosing computational `z` and an `x,y` phase frame makes `[111]/sqrt 3` correspond to

```
theta = arccos(1/sqrt 3),  chi = pi/4,
|psi_111> = sqrt((1+1/sqrt 3)/2)|0>
          + exp(i pi/4)sqrt((1-1/sqrt 3)/2)|1>.
```

The chapter explicitly distinguishes its probabilities from `1/3,2/3` and leaves open whether a physical shell operator selects this axis ([lines 4626–4655](../../../../04_substrate/chapter.md#L4626)). A Hermitian two-shell Hamiltonian selects the magic polar angle only if `2|c|²=(a-d)²`; the actual adjacency quotient has `a=d` and does not pass this test ([lines 4656–4679](../../../../04_substrate/chapter.md#L4656)).

`ClassicalRH/WickMagicGap.lean` likewise states that the magic parameter has `tan² theta=2` in `Q(sqrt 2)`, whereas the Wick parameter has `tan theta_W=phi` in `Q(sqrt 5)`; its theorem is the algebraic identity `phi²-2=phi^-1` ([lines 4–35](../../ClassicalRH/WickMagicGap.lean#L4)).

The radial sphere-packing theorem is exactly `g_apply_eq_gRadial_norm_sq` ([`Defs.lean`, lines 33–39](../../SpherePacking/Dim8/MagicFunction/g/CohnElkies/Defs.lean#L33)). It cannot select `[111]` by itself. The theta bridge instead identifies the corpus's `Theta_3` with Jacobi theta and proves `Theta_3(it)=1+2 psi(t)` ([`ThetaBridge.lean`, lines 53–69](../ThetaBridge.lean#L53)); `PolyaCasimir.lean` defines the log kernel and proves `K''-K/4=4 Phi` ([lines 42–54 and 104–121](../PolyaCasimir.lean#L42)). These are different functions with different domains.

The golden angle also is not exactly `alpha^-1`. Chapter 4 records the earlier degree comparison as retracted numerology, then retains a structural `phi`-self-similar projection with `360 degrees/phi²=137.508 degrees`, leaving the `0.47 degree` offset interpretive ([lines 3078–3097](../../../../04_substrate/chapter.md#L3078)). `JitterbugTwist.lean` preserves the retraction and formalizes only dimensionless cosine-squared and integer identities ([lines 28–44](../../../../lean/Framework/Substrate/JitterbugTwist.lean#L28)).

## Spiral, Wick rotation, sheet swap, and CPT

`GoldenSpiralQuarterTurn.lean` defines `G=phi i` and proves its norm, argument, square, and fourth power ([lines 32–66](../../ClassicalRH/Confluence/GoldenSpiralQuarterTurn.lean#L32)). Its own scope statement says the readings `G²=CPT` and “prime spirals” remain identification-tier ([lines 19–23](../../ClassicalRH/Confluence/GoldenSpiralQuarterTurn.lean#L19)). Because `G²=-phi²` rather than `-1`, the full `G` includes dilation and is not a mirror involution. Only its normalized phase supplies the familiar quarter-turn/half-turn.

The chapter separately records two things previously called Wick rotation: golden Galois conjugation and the time-cell automorphism `eta ↦ i eta`; an exact support computation says they act on disjoint cells and are “not one involution” ([lines 1400–1414](../../../../04_substrate/chapter.md#L1400)). This directly blocks collapsing Wick rotation, golden sheet exchange, and the Brandt sheet swap into one proved map.

The modular reciprocal map is more literal: `tau ↦ -1/(167 tau)` exchanges the two cusps ([lines 1219–1229](../../../../04_substrate/chapter.md#L1219)). `FrickeDressing.lean` currently defines the matrix `[[0,-1],[N,0]]` in `GL(2,R)` ([lines 181–188](../../ClassicalRH/Confluence/FrickeDressing.lean#L181)). As a raw matrix it squares to `-N I`; its Möbius/projective action squares to the identity. This distinction matters when calling the matrix itself an involution.

At level 1, Maass parity and functional-equation sign can be aligned, but Chapter 4 explicitly says that at level `N>1`, parity and Fricke are independent and the Brandt module carries only the Fricke label ([lines 1120–1139](../../../../04_substrate/chapter.md#L1120)). Thus the BKL boundary mirror is not automatically the level-167 sheet swap.

The black-mirror passage identifies `W_167` with a CPT reflection joining two exterior copies at a horizon ([lines 5003–5033](../../../../04_substrate/chapter.md#L5003)). Two different formal sources must be distinguished. The older `Framework/Brandt/CrossLevelAtkinLehner.lean` proves only the cross-level table's integer consistency and labels; it explicitly leaves `U_p²=I` and the eigenspaces to the cited computation ([lines 24–49 and 74–100](../../../../lean/Framework/Brandt/CrossLevelAtkinLehner.lean#L24)). The active RH source `ClassicalRH/Confluence/GoldenCycleWitness.lean`, however, defines literal 15 by 15 matrices `B,W`, with `W` fixing eleven coordinates and swapping `{4,6}` and `{7,8}`, and proves

```
W*W = I,   W*B = B*W,
W*v1 = -v1,   W*v2 = -v2,
(B²+B-I)*v1 = (B²+B-I)*v2 = 0.
```

See its matrix/vector definitions and `golden_relation`, `fricke_parity`, `fricke_involution`, and `fricke_commutes` ([lines 29–93](../../ClassicalRH/Confluence/GoldenCycleWitness.lean#L29)). The first four requests in `RHClose/verification/September06MirrorFold.safe-mcp.json` record fresh guarded MCP checks on 2026-09-06. This is a genuine finite kernel-level mirror: the two displayed golden odd vectors are antisymmetric differences across the two transpositions. It does not by itself prove that the entire `-1` eigenspace has dimension exactly two; that full `13+2` statement still uses the separate eigenspace computation or an added rank argument. It also does not identify this finite permutation with spacetime CPT. Consequently “black holes are a mirror” describes the external CPT model, while `W_167 is that mirror` remains the framework's proposed dictionary between two now separately concrete involutions.

## Ward, Ricci, and “points toward gravity”

The current Ward statement is finite row-sum conservation. `RHClose.WidthWard.ward_line_width` packages `sum_j B_m(i,j)=sigma_1(m)` for the explicitly constructed Hecke matrices ([lines 50–82](../WidthWard.lean#L50)). The chapter's equivalence with a diffeomorphism Ward identity and perfect-square quantum gravity is explicitly an identification ([Chapter 4, lines 5260–5278](../../../../04_substrate/chapter.md#L5260)).

Likewise, the chapter's Ricci data are discrete Ollivier-curvature and flow computations on a Brandt graph, with later text correcting a claimed spectral-gap-to-Li--Yau implication ([lines 5705–5762](../../../../04_substrate/chapter.md#L5705)). `Framework/YangMills/RicciFlowMassGap.lean` proves explicit spanning-tree edge checks and Perron vectors; its theorem named `mass_gap_from_connectivity` only packages those finite premises and does not contain a Perron--Frobenius spectral-gap conclusion ([lines 40–83 and 124–156](../../../../lean/Framework/YangMills/RicciFlowMassGap.lean#L40)).

Finally, `AngleFamilies.golden_meetFreq_two` proves the algebraic value `meetFreq(-1,2)=7`, and the source calls `7` the framework's gravity frequency ([lines 108–116](../AngleFamilies.lean#L108)). That does not make `[111]`, the magic angle, a theta kernel, or a sphere-packing radial function into a gravitational vector or field. “Points toward gravity” is therefore a possible framework interpretation of several labels, with no inspected theorem constructing the claimed gravitational dynamics.

## Clean reusable dictionary

The least ambiguous combined statement is:

1. Galois conjugation exchanges the exact golden block invariants.
2. Fricke gives the reciprocal modular sheet exchange projectively.
3. CPT gluing is the black-hole mirror model proposed externally.
4. The magic angle fixes a direction cosine relative to `[111]`; the Bloch state needs a chosen basis, detuning, and phase reference.
5. Ricci flow and Ward conservation are separate graph/operator structures. Any identification of them with gravity or the CPT mirror needs an explicit intertwiner and compatible dynamics.

No inspected source supplies that final intertwiner.
