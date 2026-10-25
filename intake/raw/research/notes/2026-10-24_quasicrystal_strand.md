# The quasicrystal / pentagonal strand, read (2026-10-24 late)

Reader: an Opus agent, read-only, over `thesis_final/` (Tom's own text first; external papers flagged). Paths relative to
`thesis_final/`.

## Headline
**Two different quasicrystals in the thesis, never joined.** (A) The geometric one (Ch4, letters, Lean): the Elser–Sloane
cut-and-project `E₈ → H₄ ⊕ φH₄` with the icosian unit `M_φ`. (B) The arithmetic one (`14_number_theory/README.md`,
`proof_comma_uniformity.md`): the "comma" / "prime quasicrystal", the set of S-unit log lags `L(v) = Σ aᵢ log pᵢ ∈ (0, U]`,
a 1-D cut-and-project set from `ℤ^k`. All RH-side quasicrystal statements are about (B), or are readings. Tom's own text
never states Dyson's quasicrystal conjecture, Meyer sets, or a pure-point reading of ζ's zeros ("Meyer" only as a reference
in the Boyle–Mygdalas copy; Dyson's Fourier-quasicrystal classification only in the external `ckmrv2019.md`). No passage links
the quasicrystal to the Deuring window or the Fricke dual.

## 1. (A) The geometric object: proved / computed
Ch4 §4.5.1 (l.7306–7335): "A cut-and-project set selects lattice points whose perpendicular images lie in a specified
acceptance window. The perpendicular space is not itself that window." Two maps kept apart: R (4×8 golden, l.7382; two
shells 120 + 120) and `S_∥ = [I₄ | φI₄]` (24+24+144+24+24); "geometric or dynamical equivalence is not established".
`RRᵀ = (5+√5)I₄`, shells at squared radius 4 and 4φ² [theorem/computation; Sage 32, receipts 190, 196]. The fold is an
eigenspace splitting `M = C⁶ + C⁻⁶`, `charpoly(M) = (x² + x − 1)⁴`, "not a choice of projection" (l.852–912) [exact].
Injectivity on lattice vectors [theorem], "determines a norm, not the full perpendicular vector or an acceptance window".
Weyl witness `w = s_{β₁}s_{β₂}s_{β₃}` (l.4020–4055). **`M_φ = φP∥ + φ̄P⊥`** (l.7866–7884, receipt 65 (iii); `_out/65_…txt`):
rational, preserves E₈, `M_φ² = M_φ + I`, charpoly `(x² − x − 1)⁴`, S0 → S1 bijective, S1 → 120 norm-4 vectors outside the
root system, `|Rβ|² = 6√5 + 14` [theorem, exact in ℚ(√5)]; receipt 65 (i)–(ii): `Θ_{E₈} = E₄`, purely Eisenstein, real
Satake pairs; zero Brandt entries at 167 equal any E₈ shell count. **The window:** the chapter still says "The thesis does
not yet specify the window and neighbour rule" (l.6549, 11656); `review_checks_2026-10-02/elser_voronoi_window_certificate_audit.md`
defines `W_Vor = R_⊥(Vor(E₈))` (720 vertices), exact ℚ(√5) certificates (120 accepted root neighbours at the origin, 58 at
r₀), nonzero local moment defects, "This audit does not make that physical selection"; `review_checks_2026-10-04/
H4_VARIATIONAL_METRIC_AND_SPINOR_CARRIER.md`: window preserved by all 14,400 elements of H₄; 121-site star with
`H_eff = (12000 + 4440√5)I₆` [computation]. **Involution mirror** (`E8_H4_INVOLUTION_MIRROR_2026-09-19.md`; receipts 214:
39/39, 215: 54/54): `ρ₁ = s₂s₅, ρ₂ = s₄s₆, ρ₃ = s₃s₇, ρ₄ = s₁s₈` root-preserving involutions, parity (3,1); `Q = ρ₁ρ₂` of
order five (72°, 144°); mirror-distance ratio φ² "a conditional energy choice"; the first three mirrors are quaternion
anti-automorphisms fixing the local Euler factor and Hartnoll phase; the fourth "does not implement a complete Galois place
exchange or quadratic-twist phase"; "No induced action on the Brandt directed orbits, Hartnoll chemical potentials, or
Heegner points." Receipt 35 does not separate the two shells' symmetries (identical 3D angular data). Readings [I]:
"Gravity IS the cross-shell coupling" (4/7, 3/7 counts), the Wick dictionary, "Higher dimensions = the perpendicular space
φH₄ … quasicrystal phasons" (§4.5.3). **Withdrawn since the Sept-06 snapshot** (`RHClose/verification/September06Chapter4.
before-bloch-addendum.md`): "the perpendicular φH₄ is the acceptance window" → "not itself that window"; "The two shells
ARE the quasicrystal … Penrose inflation" → "not by themselves the infinite quasicrystal"; "FCC packing is forced
quasicrystalline" → "a separate proposed realization"; "the Salem number IS the per-color golden fold" → degree obstruction;
the triangular→pentagonal spectral jitterbug at 167 → **retracted** (Ch5 §5.4.4b l.2224–2228: "Golden levels 191 and 199
both have dimension 17 … the proposed universal switch … is false").

## 2. Links to ζ, L, RH, the explicit formula, Brandt
**(B) the comma quasicrystal** (`14_number_theory/README.md`, `proof_comma_uniformity.md`): commas `v ∈ ℤ^k` with lag in
`(0, U]`, `U = 1/2`, Liouville sign; Theorem 1 (Beatty reduction) exact (receipt 154-A). Slogan [identification]: "the
commas are the quasicrystal's tuning errors … **RH = the prime quasicrystal has perfect long-range order**"; the door is
"Franel–Landau (1924): Farey discrepancy ⟺ RH [identification pending exact bookkeeping; source to pull]" (l.4129–4131,
4447–4453, 5195–5198). Receipt 084 (N = 1104): low-frequency band at or below the Poisson floor, "SUB-RANDOM" ("Consistency,
never evidence"). Receipt 119f (exact, 113,780 lags): gap spectrum {1, 2, 3}; KS 0.52%; rigidity: every translation an exact
period or anti-period for `U < log p₂/2` (14/14); "an antiferromagnetic quasicrystal, deterministic everywhere, periodic
never". Proof status: `|S| = 2` polylog bound PROVEN (Ostrowski + Baker); fixed-S bound `O(C(S)(log H)^{k−1})` theorem by
composition; **"RH ⟺ the true constant C(S) = exp(o(k))" OPEN**; Link-7 soundness VERIFIED (155); BRS route RULED OUT
(l.9588: "the window FAILS the BRS condition", Grepstad–Lev / Haynes–Koivusalo); "D(H) ↔ R_mix … OPEN, identification-grade
— earlier 'bridged via 102' RETRACTED". Readings: "α and RH are one theorem" (l.9332), "The quasicrystal is rigid BECAUSE
the L-function is multiplicative. TIER: identification-grade" (l.10480).
**Weil explicit formula:** Ch14 §14.10.3 (l.813–845): `G_∥ ≻ 0` under the golden cut [computation, receipt 129] but "do
not alone identify G_∥ with the Weil kernel"; "Nor does a real cut-and-project map turn Θ_{E₈} = E₄ into the quasimodular
E₂"; `open:elser-sloane-positivity-to-rh`. §14.10.4: Boyle–Mygdalas `λ₀^ℤ` an archimedean-Frobenius *analogy*. **proof.md
H-261 (l.25357–25392): the comb teeth at `log n` are "an INCOMMENSURATE (quasicrystal) subset of w-space"; the pentagonal-
frustration prediction FALSIFIED: "the knife does not feel the rank — pentagonal frustration … is not there."**
**Brandt:** orbit-a `{1/φ, −φ}` called "the quasicrystal-inflation channel" [I] (Ch5 l.1039); the fold's restricted Coxeter
traces equal `1/φ, −φ` but this "does not identify the Coxeter evolution with Brandt hopping"; a static Hecke-equivariant
reduction 15 → 8 → 4 ruled out (receipts 181–182); W₁₆₇'s −1 sector = the golden pair = "quasicrystal inflation" mirror [I];
README census readings (l.11411–11424, 11619–11621) predate and are superseded by the Ch5 retraction. `Classical RH from
Wick Rotation and Ricci Flow …md` §4.2: "r_fold = r_c/φ … maps the critical circle strictly inside itself" — a radius
rescaling adding nothing to the Ihara nonvanishing it cites.

## 3. Supplies / needs (Tom's words)
Supplies: `4_writeup_for_turok.md` l.1763–1769 ("the fold runs each cell from its cubic core … through the hexagonal √−3
shell … out to the golden √5 icosahedral edge … the golden pair on our side is where the non-crystallographic symmetry lives
without being a lattice symmetry — which is why it carries the matter and the root number −1"); README l.7660–7666 ("golden
= the crystallographic SELECTION … 5-fold forbidden periodic → quasicrystal; 6-fold hexagon tiles the plane, can't tile 3D
→ golden forced … TOM'S CASCADE: triangles(3) → hexagons(6) → TWIST into the golden spiral(5, φ)"); `8_letter_to_send.md`
§7 ("an approach without ordinary periodic compactification … My initial hypothesis was that Kerr–Newman black holes
self-assembled into the quasicrystal that creates our dimensions. I could not establish that picture"); `RHClose/
Interlacing.lean` docstring quoting Tom 2026-09-04: "quasicrystal that embeds into each other … nesting forces INTERLACING".
Needs: "The cut-and-project rule specifies a pattern, not its dynamics: a phason action … still have to be supplied";
the window and neighbour rule, the global action limit, a Brandt map and time selection (Ch4 l.11656–11660); the Hermitian
door's "converges to Ξ"; comma side: S-uniformity, `C(S) = exp(o(k))`; the gap note's §4 table has no quasicrystal row and
"Quintic is worse".

## 4. Lean
None formalizes the quasicrystal (no window, model set, `M_φ`, shells, nested tower); all wording is in docstrings.
`Cascade/ElserSloaneShells.lean` (integer `decide`; its docstring still calls φH₄ the window and the 24-shells "600-cell
vertex sets" — impossible, 120 vertices; lists a non-existent `Substrate/QuasicrystalAcceptanceWindow.lean`);
`Cascade/E8H4GoldenFold.lean`; `Cascade/ElserSloanePositivity.lean` (~20 `by sage` identities);
`OrbitPolynomials/OrbitAPolynomial.lean`; `RHClose/Interlacing.lean` (`cauchy_interlacing`, generic); `RHClose/SpectralDoor`
(conditional door); `RHClose/GoldenLadder.lean` ("Nothing new is proved about the analysis here");
`ClassicalRH/GeometricRH.lean` (rests on `axiom geometric_prime_sieve`; the quasicrystal plays no logical role);
`RiemannHypothesis/GoldenAlgebra.lean` (irrationality of 2cos(2π/5)).

## External (flagged)
Boyle–Steinhardt (Coxeter pairs / Ammann / Penrose) and Boyle–Dickens–Flicker (conformal quasicrystals): full transcripts,
no annotations; `3_synthesis_connections.md` l.433: "NO counterpart in the thesis … never cited in a chapter". Boyle–Mygdalas
2026: Tom uses `II₉,₁ = E₈ ⊕ II₁,₁`, the Salem/φ^{1/3} degree obstruction, the Lehmer polynomial (notebook 04); open
questions Q5, Q15, Q19. Baake–Gähler coincidence-site ζ: external, unused.
