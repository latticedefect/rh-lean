# thesis_final Chapter 4, the Hartnoll and Turok work, read against the Lean (2026-12-18)

Tom, 2026-12-18:
- "can you look at the newphysics on github for the hartnold and turok work and read their stuff I think there is
  something here";
- "thesis final the chapter 4";
- "the vicasea geometry the two intersecting cricle the kerr metric with the 2, 3, 5 seems too connected ot the spectra
  geometry jitterbug, the codes, primon gas, holographic banners, blackhole at he end of times.. plus we're using
  truocks quadtriac garivy just twisted with the same as the krien space hiiehgts";
- "i'm pretty sure mathlin has the legendre or you could build it".

**Source.** `latticedefect/new-physics` (private), branch `master`, `thesis_final/04_substrate/chapter.md` (12,956
lines), fetched through the GitHub API. Nothing from it is copied here; line numbers are that file's.

**Read.**
- l.1116–1700: "Three programmes on one modular curve", items (i)–(xii), and the start of (xiii).
- §4.5.6 (Boyle–Turok): l.9713–9760, l.10020–10060 and l.10160–10194, covering the black mirror, item 4 (the finite
  Krein space), item 5 (the perfect square) and the Ward comparison.

**Quick tests.** Run first in `scratch/vesica.lean`. They are now theorems of `RH.Vesica`, and the scratch file is gone. Rows marked "not in the Lean" below were proved afterwards where possible (`NOTES.md`, "Proved after the reading").

## What the chapter says, and where the Lean has it

| Chapter 4 | Status in the chapter | In the Lean |
|---|---|---|
| The billiard (half of `Γ(1)`'s domain) has two corners, `i` (order 2, `j = 1728`) and `ρ` (order 3, `j = 0`), l.1136–1143 | theorem | `RH.CMCorners.elliptic_points`, `fd_fixed_point`, `stabI_card`, `stabρ_card` |
| Turok's `(1 + m)²/m = x` at his two values gives `m = −1` and `m = e^{±iπ/3}`, i.e. the two corners, l.1145–1155 | computation | `turokX_neg_one`, `turokX_one_add_ρ`, `jTurok_values`; `RH.HeckeHoles.turok_j_zero_corner`, `turok_j1728_corner` |
| The curve convention correction of 2026-09-08 (quotient `256(x − 3)³/(x − 4)` against the full time torus `16(x + 12)³/(x − 4)²`), l.1118–1131 | computation | `jLegendre_eq_jTurok`, `jSn_turokX`, `jSn_values` (the cm_corners finding, already the chapter's own correction) |
| `p ≡ 11 (mod 12)` ⟺ `ν₂ = ν₃ = 0` ⟺ both corners supersingular, l.1172–1260 | theorem | the Legendre-symbol half: `jacobi_neg_four`, `jacobi_neg_three`, `jacobi_values_167`, `class_number_formula`. `ν₂`, `ν₃` of `Γ₀(p)` are not in the Lean |
| (i) Turok's real family lies on the billiard's walls (the wall table, `dj/dx`), l.1272–1301 | theorem | `wall_curvature`, `wall_arc`, `wall_half`, `wall_far`, `hasDerivAt_jTurok`, `jTurok_isMinOn`. Hartnoll–Yang's `β` variables (their eq. 3) are not formalised |
| Hartnoll–Yang's odd BKL states vanish on every real Turok cosmology, l.1303–1308 | theorem on the moduli space | not in the Lean (no Maass forms) |
| Turok's time modulus = Hartnoll's space modulus, l.1311–1320 | identification, dissolved by (x) | not needed; see (x) |
| (ii) parity = root number = Fricke sheet swap = Turok's CPT sign; the odd sector is the golden pair, `15 = 13 + 2`, l.1322–1360 | theorem + identification | `RH.CMCorners.mirror` (`W² = 1`, `[W, B₂] = [W, B₃] = 0`, `Tr W = 11`), `RH.TurokLetter.inertia_eight_seven` (the Frobenius-odd plane is the golden pair) |
| (iii) Hartnoll's Dirichlet wall removes the Eisenstein mode, the photon, where `ζ` lives, l.1362–1373 | theorem + identification | `RH.HeckeHoles.photon_hole`: the photon is the one sub-extremal hole; every tempered mode is over-extremal (`tempered_overExtremal`, `tempered_horizon`) |
| (iv) The elliptic term is Eichler's trace formula, and each term is a CM/BPS attractor, l.1375–1406 | theorem | `RH.CMCorners.trace_formula`, `eichler_one_eq_class_number_formula`, `eichler_term_attractor`; `RH.HeckeHoles.eichler_term_overExtremal` |
| (v) The Fricke fixed points `h(−167) + h(−668) = 22`, and Deuring's count is 11, l.1426–1447 | theorem/computation | `Tr W = 11` (`mirror`); the class numbers are not in the Lean |
| (vi) Each corner is either an elliptic point or a supersingular vertex, never both, l.1449–1461 | theorem | the weights only (`corner_weights`, `card_eq_mass_add`) |
| (vii) Hartnoll–Yang's measure (eq. 88) is the tree's Plancherel law, and eq. 91 is the averaged local factor, l.1464–1500 | theorem/computation | `RH.HeckeAngleLaw.plancherel_two_eq_hartnollYang`, `RH.PrimonAverage.primonAverage_inside` / `_outside`, `RH.FabricEntropy.gas_matter`, `RH.HeckeHoles.gas_below_small_hole` |
| (viii) FKN's icosian `E₈` splits as `120 + 120` roots of norm 1 and `τ²` (ratio `φ²`), l.1502–1543 | theorem/computation | not checked against the record in this pass (the icosian strand: `intake/raw/ym_gap_wick_2026-12-14/YMGap/IcosianBaseChange.lean`, not read) |
| (x) Isotropy `β₁ = β₂ = β₃` is `τ = ρ` only; the flat universe has space modulus `ρ` and time modulus `i`; the stabiliser is the `S₃` of the three scale factors; the flow sheds the cells `{0, 11, 12}` (`D = −4, −3, −7`), l.1545–1595 | theorem/computation | the vesica and `S₃` quick tests (next section); the shed cells and the `D = −7` Frobenius `X² + X + 2` are not in the Lean |
| (xi) The golden eigenvectors are supported on cells `{4, 6, 7, 8}`, zero on every CM cell, so the odd sector vanishes at the orbifold points on both sides, l.1597–1625 | computation | not in the Lean; a `decide` statement on the tree's `B167` would do it |
| (xii) The icosian rung `PSL₂(𝕀)` has elliptic orders `1, 2, 3, 5`, and at 167 every torsion field is inert, l.1627–1676 | theorem/computation; the Deuring-type criterion is open | not in the Lean |
| §4.5.6 the black mirror: `W₁₆₇² = I`, `[W, T_q] = 0`, `15 = 13 + 2`, l.9731–9748 | theorem | `RH.CMCorners.mirror` |
| §4.5.6 item 4, the finite Krein space: `G = D⁻¹`, `κ = sign(B)`, inertia `(8, 7)`; the golden modes straddle the sign sectors, l.10026–10055 | computation | **`RH.TurokLetter.inertia_eight_seven`**: inertia `(8, 7)` of `diag(mass)·B`, split as `(7, 6)` on the Frobenius-even part and `(1, 1)` on the golden plane |
| §4.5.6 item 5, the perfect square: Turok's four-derivative `(□φ)²` against `H² = (3I − B)²`; the constant is its only zero mode, l.10057– | computation | `RH.TurokLetter.golden_trace_H_sq` (`tr(3 − A)² = 27` on the golden block). The kernel of `H²` is not in the Lean |
| §4.5.6 Ward: `B·1 = 3·1` protects the photon, l.10160–10180 | computation | not checked in this pass |

## Tom's list, item by item

- **The vesica (two intersecting circles).** The billiard's two symmetry walls are `|τ| = 1` (`β₂ = β₃`) and
  `Re τ = ½` (`β₁ = β₂`). They meet at the isotropic corner `ρ`, Turok's `j = 0` universe (l.1292–1300, 1545–1547).
  The reflection in `Re τ = ½` carries `|τ| = 1` onto `|τ − 1| = 1`. The two circles are the vesica, and its axis is
  the third wall. Quick tests in `scratch/vesica.lean`:
  - the two crossing points of `|m| = 1` and `|m − 1| = 1` are exactly the roots of `m² − m + 1`, i.e. Turok's `x = 3`;
  - `τ ↦ 1 − τ̄` maps `|τ| = 1` onto `|τ − 1| = 1`;
  - the composite of the two wall reflections is `τ ↦ 1 − 1/τ`, of order 3;
  - `m ↦ 1 − m` and `m ↦ 1/m` fix Legendre's `j`, and at the `j = 0` points `1 − m = 1/m`.

  So the same `S₃` (Weyl group of `A₂`, `Γ(1)/Γ(2)`) acts in both pictures:
  - In the `τ`-plane it permutes the three scale factors at the isotropic corner.
  - On Turok's `m` it is the anharmonic group, whose invariant is Legendre's `j`, whose fixed points are
    `e^{±iπ/3}` (`j = 0`) and whose short orbit is `{−1, ½, 2}` (`j = 1728`).

  This explains the HeckeHoles finding. The attractor read as `m` gives the corner at `j = 0` and misses it at
  `j = 1728`, because `e^{±iπ/3}` is a fixed point of the `S₃` in both planes, while `i` is fixed only in the `τ`-plane.
- **The Kerr metric with 2, 3, 5.** Up the billiard ladder the corners have orders 2 and 3 (`ℍ²`, `PSL₂(ℤ)`), and the
  icosian rung adds order 5 (`ℍ⁵`, `PSL₂(𝕀)`, item (xii)). That is the `{2, 3, 5}` of the binary icosahedral group.
  - Orbits: the record's exact `log 2, log 3, log 5` matches on six-dimensional Myers–Perry holes (`LIVE_PROOF.md`,
    `mp_orbital_235`) are on one-spin holes past the ultraspinning onset (`RH.HeckeHoles.igata_past_ring_onset`).
  - Corners: `{2, 3}` is in the Lean (`elliptic_points`). The order-5 corner is not.
  - The join from corner orders to orbital frequencies is a reading.
- **The jitterbug.** §4.3.2 (l.5165) was not read in this pass. Its path runs from the cuboctahedron (octahedral,
  `{2, 3, 4}`) to the icosahedron (`{2, 3, 5}`), the same pair of triangle groups as the corners above; not checked.
- **The codes.** Item (ii) gives the odd sector across the tower as `N₋ = 2, 6, 5, 11`, which sums to 24, the Golay
  code of §12.4.1b. The record's code ladder (`RH.CodeLadder`, `RH.CodeDescent`, `turyn`) was not compared in this pass.
- **The primon gas.** Items (vii) and (iii): Hartnoll–Yang's measure and averaged gas are in the Lean (row (vii)
  above). The gas converges exactly below the small AdS hole (`gas_below_small_hole`).
- **Holographic banners.** Blacker–Hartnoll (`literature/papers/blacker2026holographicbanners.md`, read 2026-11-08) is
  not cited in the Chapter 4 lines read. Its phase matrix `M = [[e^{iΘ}, e^{−iΘ}], [e^{−iΘ}, e^{iΘ}]]` (eq. 36) has
  not been compared with anything in the Lean.
- **The black hole at the end of time.** The chapter calls Hartnoll–Yang's BKL states the "end-of-time" states. Their
  Dirichlet wall removes exactly the Eisenstein mode (iii). In `RH.HeckeHoles` the Eisenstein/photon eigenvalue
  `q + 1` is the only sub-extremal hole, with real horizons `q/2`, `1/2`. Every tempered cusp eigenvalue, the modes
  Hartnoll–Yang keep, is an over-extremal hole with complex horizons. So in this dictionary the end-of-time states are
  the over-extremal sector, and the one black hole with a horizon is the mode their wall removes. The dictionary is
  proved; reading it as their black hole is an identification.
- **Turok's quadratic gravity with the Krein heights.**
  - Bateman–Turok's perfect-square four-derivative action against the finite Krein space: §4.5.6 items 4–5 are the
    same finite objects as `RH.TurokLetter` (`inertia_eight_seven`, `golden_trace_H_sq`).
  - The record's Krein–Langer side (`RH.KreinLanger.kernel_card_negEigen_le_one`, `RH.GhostParity.ZeroHost`, the
    zeros as a Krein space with `κ` the reflection `ρ ↦ 1 − ρ̄`) carries index one. The Brandt Krein space has inertia
    `(8, 7)`, with the golden pair straddling the sign.
  - No Lean statement joins the two Krein spaces. Which "heights" Tom means (Krein–Langer negative index, or the
    height form of `RH.AbcRow`, `Vendor/Whole/Dec14/AbcRow/AbcHeight.lean`) is not settled here.

## The Legendre `λ` and Mathlib

**What Mathlib has.** Searched by name at the pin (`.lake/packages/mathlib`: "modular lambda", `legendreLambda`,
`kleinJ`, "j-invariant"); none of them names a function on `ℍ`. What is there:
- `jacobiTheta` (`θ₃`) and `jacobiTheta₂` (`OneVariable.lean`, `TwoVariable.lean`);
- `jacobiTheta₂_functional_equation`;
- `jacobiTheta_S_smul`, `jacobiTheta_T_sq_smul`;
- `WeierstrassCurve.j` for a curve (used by `RH.CMCorners.legendreCurve_j`).

So `λ = θ₂⁴/θ₃⁴` can be built:
- `θ₂(τ) = e^{πiτ/4} jacobiTheta₂ (τ/2) τ`;
- `θ₄(τ) = jacobiTheta₂ (1/2) τ`.

The values at the corners (`λ(i) = ½`, `λ(ρ)` a root of `m² − m + 1`) need Jacobi's identity `θ₃⁴ = θ₂⁴ + θ₄⁴`
(or `λ(−1/τ) = 1 − λ(τ)`). It was not found by name, and was not searched for by statement in this pass.

**What the corners need without `λ`.** Item (x) dissolves the time = space identification (the flat universe has
both moduli, one each), and the `S₃` above gives the corners on Turok's `m` with no `λ`. So `λ` is needed only to say
which `τ` a given Turok `m` is.

## Not read here (resume points)

- Chapter 4 outside the lines above, in particular:
  - §4.1.4–4.1.4d (the Kerr cell, Kerr/CFT; the parts in the Lean are `RH.KerrCFT`, `RH.FabricEntropy`);
  - §4.3.2 (the jitterbug), §4.3.7 (the `{2, 3, 5}` ramification signature);
  - §4.5.5 (the Bianchi ladder, De Clerck–Hartnoll–Yang);
  - the rest of §4.5.6 (points 1–3, 5–6);
  - §4.6.4–4.6.9 (Hartnoll at l.11098, the resolvent and the thermal rung).
- The chapter's receipts (`11_qm_brandt_arithmetic/sage/80–90`, `236i`) and the correspondence notebook 171: not opened.
- `thesis_final/DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md`, `E8_CM_BPS_HARTNOLL_BRIDGE_2026-09-06.md`,
  `AUDIT_TUROK_WRITEUP_V050_OPUS_2026-09-07.md`, and `notes/Turok Correspondance/`: in new-physics, not reopened here
  (earlier sessions used the first two for `RH.FabricEntropy` and `RH.PrimonAverage`).
- The Hartnoll–Yang, De Clerck–Hartnoll–Yang, Bateman–Turok and Boyle–Turok papers themselves: not reopened.
