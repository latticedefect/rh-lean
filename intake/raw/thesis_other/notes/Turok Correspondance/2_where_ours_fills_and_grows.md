# Part 2 — Where ours fills and grows, keyed to their questions Q1–Q17

*Drafted 2026-09-03. Keyed to `1_digest_their_work.md` §15. Sources on our side (all with the thesis's own
tiers): Ch4 §4.5.6 (read whole 2026-09-03), `11_qm_brandt_arithmetic/turok_convergence_synthesis.md`
(read whole 2026-09-03), `turok_send/email.md` v12.8, `turok_send/results_inventory.md`, `turok_send/writeup.md`,
`Refs/_inbox/2608.12210_READ.md` (both readings), `15_self_energy_synthesis/paper/status.md`. Every row names
the thesis section and the Sage receipt; nothing here is new computation — that is Part 3 / the notebooks.*

**Legend.** FILLS = answers a question they pose. GROWS = extends an object they define. PARALLEL = same
shape on our object, no claim beyond that. Tiers: **T** theorem (cited, composed), **C** computation (exact on
the matrix/roots, receipt named), **I** identification (a reading, labelled). **O** = open, named.

**Register rules that bind every row** (from `turok_send/README.md`): κ = sign(S) is charge conjugation Ω ↔ Υ in
their host, not CPT — the CPT reading of W is ours and says so; never "the SM Lagrangian is derived"; no α⁻¹
digits, no "48 observables", no RH; the YM continuum limit is OPEN; no "hence n_s ≈ 1"; depth postdictions
(φ^{−214}, m_Pl) last and labelled; never "167 is proved unique over all primes"; no proximity language.

---

## Q1 — the Big-Bang-surface analogue of gapless boundary modes at a mass-sign flip (Annals 2022 §VI)

| their statement | ours | verdict | tier |
|---|---|---|---|
| The fermion mass flips sign across the bang (μ odd); across a *spatial* topological boundary such a flip carries gapless modes; "what is the analogous statement for the Big Bang surface?" | On `B₂(167)` the CPT-odd sector is exactly the golden pair `{1/φ, −φ}` (root number −1), and it **straddles the Krein sign**: `1/φ` positive-norm, `−φ` negative-norm; the Galois/Wick map `√5 → −√5` **swaps** them (§4.5.6 pt 4; §4.5.2c; Sage 45, 53). The mode that is *gapless* is the constant vector: exact zero mode of `H = 3I − B` and of `H²`, protected by the row-sum identity at every vertex and every level, and closing at every Hecke transition (Euler–Noether, Ch7 §7.7.1h3). | PARALLEL → candidate answer: the "surface" is the golden 2-plane; the mass-sign flip is the sign straddle; the gapless mode is the photon | C for the straddle, the zero mode and the transition identity; **I** for "this is the analogue at the bang" |

*What we cannot claim:* that the finite object models a spacelike boundary; the identification of the golden
plane with the mirror surface is a reading (§4.5.6, "the mirror surface … is the golden sector itself").

## Q2 — a fully quantum U Ū picture (2018, 2022)

| their statement | ours | verdict | tier |
|---|---|---|---|
| Convert the semiclassical universe/anti-universe pair into a quantum statement "as Feynman did with Stueckelberg." | A finite quantum model in which both halves are carried: `S = D^{−1/2}BD^{1/2}`, energy form of inertia (8,7), `U(t) = e^{−iSt}` **Hilbert-unitary and Krein-unitary at once**, `[U, J] = 0` with `J = sign(S)`, block-diagonal — the negative sector is never excited from physical data (§11.2.5–11.2.6; Sage 21–23; synthesis §1, §3). The mirror `W` commutes with every `T_q` (Eichler). | PARALLEL: a finite Krein quantum mechanics with the pair built in | C |

## Q3 — a quantum free-boundary condition; its null form at the mirror; nonlinear selection (2026a)

| their statement | ours | verdict | tier |
|---|---|---|---|
| `Kⁱ_j μ_t → 0` excludes Kasner/BKL and admits conformally regular data; the black mirror passes; the quantum version needs operator ordering. | The Ramanujan gap `Δ(q) = (√q − 1)² > 0` at every frequency (Deligne + JL) is read as the arithmetic analogue: the graph's dynamics cannot reach a BKL-type regime (§4.5.6 pt 2). Non-collapse certificate: every `T_q ≥ 0` (Eichler) ⇒ the Ising model with coupling `T_q` is ferromagnetic ⇒ all partition-function zeros on `|z| = 1` (Lee–Yang), 30/30 at every `q ∈ {2,3,5,7}` (email §2b; Ch15 receipts). The Hecke-profile Schwarzschild reading puts a horizon at `q = 13` (§4.6.9). | PARALLEL | T for the gap and Lee–Yang; C for the zeros and the profile; **I** for the free-boundary parallel and the horizon |

## Q4 — a path integral over Z₂-symmetric configurations; are all analytic saddles time-symmetric? (2021, 2022b)

| their statement | ours | verdict | tier |
|---|---|---|---|
| The wavefunction of the universe as a path integral restricted to configurations symmetric under the sheet swap. | The graph's path integral is explicit: `Z(u)⁻¹ = (1 − u)(1 − 2u)∏_f(1 − a_f(2)u + 2u²)` (Bass–Hashimoto), `= ∏_f L₂(f,s)⁻¹` (Eichler + JL), = Hartnoll–Yang's BKL primon gas = the Kazakov–Migdal lattice-gauge partition function `log Z = Σ N_{B_k}u^k/k` (Matsuura–Ohta) — Theorem 1.6.K, a composition of cited theorems verified to 40 digits (§5.5.5). Because `[W, T_q] = 0`, **every mode has a definite Z₂ sign** and the partition function factors over `W = ±1`: at 167 the `W = −1` factor is exactly the golden pair (root number −1, `L(f,1) = 0`); at 107 too; at the lepton levels there is no golden block (§5.3.7, §5.5.7; Sage 45, 49). | GROWS: a finite path integral on which the Z₂ acts by theorem and the odd sector is one L-function factor | T for the composition and Eichler; C for the splits; **I** for reading `W` as their sheet swap |

## Q5 — do massless fields carry a boundary condition at the dS boundary, quantising comoving wavenumbers? (2021)

| their statement | ours | verdict | tier |
|---|---|---|---|
| Massless fields are analytic at dS ∞ and might obey a b.c. there. | The massless mode is singled out algebraically: at every Hecke transition `q₁ → q₂` the transition Laplacian has Eisenstein eigenvalue exactly `(q₂ − q₁) − [(q₂+1) − (q₁+1)] = 0`, while every cuspidal eigenvalue is nonzero on the explicit matrices (Ch7 §7.7.1h3; Sage in Ch7 tree). The only "wavenumbers" the massless mode sees are the primes `q`. | PARALLEL (weak) | C; **I** for any b.c. reading |

## Q6 — why 36? (2021b: "no conclusive answer"; 2025)

| their statement | ours | verdict | tier |
|---|---|---|---|
| `n'₀ = 36` from three linear conditions; numerologies 48 − 12 and 6 × 6. | Three arithmetic homes on one object, all exact: (a) **`36 = 42 − 6`**: `BrandtModule(167, 2)` has dimension 42 with `T₂`-spectrum `1 + 28 + 13`, the 13 orientation modes at `λ = ±1` splitting `(6, 7)`; 42 minus the six `λ = +1` modes (§5.5.6, Ch5 read whole 08-30); (b) **`Σ(N₊ − N₋) = 11 + 5 + 13 + 7 = 36`** over the four levels 167/197/263/349 — the `U_p` eigenspace dimensions `(13,2),(11,6),(18,5),(18,11)` (§5.5.7; Sage 49; notebook §9b); (c) **`6² = 36`**: the cubic walk count `N_{B₃} = 18 = 3·6` factors colour × kinematic, and the BCJ square of the kinematic factor is 36 (§11.6.8f). Their `6 × 6` is our `Z_B²`; their `48 − 12` is our `3 × 16 − 12` (three shed vertices × 16 roots per curve, minus the 12-core). The full BTV point: `(12, 48, 36, 0) = (Z_A, σ₁Z_A, n_cZ_A, 0)`; the nullspace ray `(1 : 4 : 0 : 3) = (1 : σ₁ : 0 : n_c)` — **now confirmed against the paper's own coefficients** (2110.06258 eqs. 13, 16a, 16b; 2509.09346 eqs. 12, 17), no longer slide-sourced; `1 : 4 : 6 = 1 : σ₁ : Z_B` (one site, four mutual nearest neighbours, six plaquettes); their `β_{1/G}` coefficient `n_{1/2} − 4n₁ + n'₀ = 36` again (§12.1.4; Sage 45). | **FILLS (partial):** three exact places the integer lives, on an object not built for it; "why" in their sense (a derivation from a principle) remains a reading | C for (a), (b), (c) and the nullspace; **I** for the homes being the *reason* |

*Pre-check status:* the §12.4.1 "(+6, −2)" W-split of `Tr B` is **not** used (the run gives `tr(WB) = 6 ⇒ (5, −1)`;
that route is dropped); the 36 stands on §5.5.6 and §5.5.7.

## Q7 — can the Higgs be emergent/composite; the weak scale by dimensional transmutation? (2021b, 2025)

| their statement | ours | verdict | tier |
|---|---|---|---|
| `n₀ = 0` forces a composite Higgs; hope: an asymptotically free four-derivative coupling goes strong and sets the weak scale like Λ_QCD. | `n₀ = 0` from the other side: the Higgs is the **radial mode of the closure Landau functional** `F(δ) = −(a/2)|δ|² + (b/4)|δ|⁴`, the photon its Goldstone, the vev the cuboctahedral jitterbug saddle (§5.5.8, §4.3.3, §10.2.1); the mechanism is the convergence of the coupling iteration off the symmetric saddle (`β ↦ 137 + Tr[B(βI − B)⁻¹]`, contraction `K = 1/5808`, Lean) — a fixed point that exists *because of the gap* (email §2b). Numbers: `m_H = 133 m_p` at tree (`133 = 144 − 11 = dim E₇`), base-12 digits `[6,−1,−5,−2,−1,4,−3,3]` → `133.490 → 125.250 GeV`; `v/m_p = 2α⁻¹ − 12 + 7/20 − 121/(149·247) → 246.22 GeV`; `λ_H = 0.1294`; **falsifier:** a second scalar at `m_H√(7/12) = 95.7 GeV` (Ch7 §7.2.12; Ch10 §10.6.5; `attachment_3`). Their "weak scale like Λ_QCD" has a finite twin: the strong coupling is the fixed point of the *same* map with `T₃`, `α_s = 1/√72` (Ch9 §9.3.7 line 774); the value `β* = 9.97` is receipt 240 (cited in `lean/Framework/YangMills/StrongResolventContraction.lean:109`), not Ch9 prose. | GROWS | C for the numbers and the contraction; **I** for the mechanism match |

## Q8 — dynamical spacetime beyond a fixed conformal class; the k⁴ vacuum running (2021b, 2025)

| their statement | ours | verdict | tier |
|---|---|---|---|
| Their results are on a fixed background; "including dynamical spacetime is essential." | The geometry moves: Ollivier–Ricci curvature on the 19 edges takes exactly `{−2/3, −1/3, 0, +1/3}` with multiplicities `(5,4,6,4)`; the normalised flow `dw/dt = −κw` with surgery gives **`15 = 12 + 3`** (core det 21, golden pair survives, trace `1 + 3`); the mean curvature changes sign exactly once across all `q ≤ 167`, at `q = 7`; the gap **grows** under surgery (×1.84 at q = 2, ×1.20 at q = 3) (§4.6.6–4.6.7; Ch11 §11.6.7; Sage 236j; notebook §5–5b). The spectral action's Seeley–DeWitt coefficients are the walk counts `a₀, a₂, a₄, a₆ = 15, 20, 38, 144` (§10.1.4b). Honest limit (Ch11 §11.6.8c–d): GR "to the level of the Einstein–Hilbert action and its Lorentzian geometry"; field equations global (`r = 0.99` gap–curvature) but local `r = −0.26`; **the gravitational continuum limit is open.** On the vacuum term: `Ω_Λ = 13/19` (0.07σ Planck, 1.78σ DESI+CMB); `u_Λ` and `G` are depth postdictions held lowest (611 ppm open). | GROWS | C for the flow facts; **I** for "the flow is gravity"; **O** continuum |

## Q9 — is n_s a constant scaling dimension; higher orders; boundary effects at the bang (2023)

| their statement | ours | verdict | tier |
|---|---|---|---|
| `n_s − 1 = 2β_α/α = −7α₃/π = −0.042` with `7 = 11 − (2/3)·6`; assumed constant across 30 decades. | Two things, kept apart. (i) **The flatness identity:** the Elser–Sloane fold `R` (`RRᵀ = (5+√5)I₄`, entries the units of ℤ[φ]) puts the 240 roots on two shells `{4, 4φ²}`; the Wick rotation *is* the Galois map `√5 → −√5` (`|R̄r|² = σ(|Rr|²)` on all 240); **`|Rr|²·|R̄r|² = Norm = 16` exactly on every root** (§4.5.6 pt 5; Sage 51–53; `attachment_2`). Neither shell is flat; the Galois-invariant observable is. **One named premise, not proved:** that the rotated roots are the dim-0 momentum modes. (ii) **The number:** `n_s = 27/28 = 0.9643` — `27 = |det B₂(167)|` = the golden sector's `(□φ)²` energy `Σ(3−λ)²`, `28 = dim SO(8) = σ₁·b`; `1 − n_s = 1/(σ₁ b)` (Ch12 §12.5.1 lines 1691–1705, tier [computation], and §12.1.4 lines 549–556, tier [identification]; 12_cosmology_gravity/sage/22_turok_dim0_ns_and_golay.sage; Lean SpectralIndex.lean; notebook §10b) against Planck `0.9649 ± 0.0042` (0.15σ) and their `0.958`. Their `7` is `β₀(n_f = 6) = 11 − 4`; ours is `b = 7 = 11 − 4` too (Ch9 §9.2.4: the cap 11 minus the four blocked) — the same integer by two formulas, `7α₃/π = 0.042` vs `1/28 = 0.036`. | GROWS: a competing closed form in their register, both inside Planck's error | T for the norm identity; C for 27/28; **I** for the dim-0 label (README: never "hence n_s ≈ 1") and for the 7 = 7 |

## Q10 — the ensemble behind S_g; the negative gravitational temperature; black holes (2022a, 2022c)

| their statement | ours | verdict | tier |
|---|---|---|---|
| `S_g ∼ S_r S_Λ^{1/4}` by counting; the microscopic ensemble is open; `T_g < 0` for our universe; extend to BHs. | Counting the way they do (one maximally-mixed bit per `W = −1` mode): the `W = −1` dimensions at the four levels are `2, 6, 5, 11`, **`Σ N₋ = 24`** — and these are the genera `g(X₀⁺(p))` (Ch5 §5.3.7 lines 1534–1536: the `W_p = +1` eigenspace is the cotangent space of `X₀⁺(p)`, Atkin–Lehner 1970, Ligozat 1977), so 24 is `Σ g(X₀⁺(p))`, a theorem-grade integer with an entropy reading; the 24 bits carry the Golay `[24, 12, 8]` code (built from `[I | J − A_icos]`, 4096 words, min weight 8; notebook §9c) (§12.4.1b lines 1397–1436; sage/22_turok_dim0_ns_and_golay.sage). The zero-entropy sector gives the budget `Ω_Λ = N₊/(15 + 4) = 13/19`, matter `6/19`, split `16/3`. Bekenstein `1/4` = the trace fraction the flow's core keeps (§12.4.1; I). Thermal stability: `Z(τ) = Tr e^{−Bτ} > 0` (all eigenvalues real). The entropy correction at the physical coupling, `ln Z(α) − ln 15 = 0.032`, equals the resolvent correction to 137 (writeup; I). Black holes: the Hecke-profile reading, §4.6.9. On `T_g < 0`: no claim. | GROWS | T for Ligozat; C for the counts and the code; **I** for "one bit per mirror mode", Bekenstein, the 0.032 |

## Q11 — THE ASK: other examples of a *gravitational* Ward identity protecting a structural property of a flat-space theory (2026c §5)

Their three conditions (READ note, both readings): (1) the protecting identity is of gravitational origin; (2) it
protects a structural property of a flat-space theory containing no gravity; (3) it holds under the flow, to
all orders, as a relation among renormalisation constants.

| candidate | the identity | what it protects | (1) | (2) | (3) | tier |
|---|---|---|---|---|---|---|
| **A. Perelman–Münch entropy** | `dW/dτ = 2τ∫|Ric + ∇²f − g/2τ|² … ≥ 0`: the diffeomorphism-invariant monotonicity of the Einstein–Hilbert-plus-dilaton action (Perelman's `F` is the string low-energy action); by Friedan the Ricci flow is the one-loop RG of a sigma model. On the matrix: Münch's `W(t) = tI + N` monotone from all 15 vertices and at 18 primes via **Deligne ⇒ Ramanujan ⇒ Li–Yau ⇒ Münch**, each link a theorem (chain sentence Ch4 §4.6.6 lines 3888–3891; equivalence χ ≥ 0 ⇔ dW/dt ≤ 0 ⇔ Münch at Ch15 §15.10.10c lines 2211–2214; 07_mass_spectrum/sage/67, 69, 70; experiments/sage/ch04_substrate/236g; notebook §5b). | the flat gauge theory's **mass gap** (photon at 0, everything else above `(√q − 1)²`) along the *entire* flow — through surgery `15 = 12 + 3`, at every `q`; the gap grows (×1.20 at q = 3); no breathers | ✓ (a gravity action's own identity; the spectral action `Tr f(H/Λ)` with `a₂ = 20` is EH on the Chamseddine–Connes assignment) | ✓ | ✓ non-perturbatively (for all `t`), **not** as Z-factors | T links; C matrix facts; I only for "the flow is the model's gravity" and "SU(3) is colour" — neither needed |
| **B. The row-sum Ward identity** `B₂(167)·1 = 3·1` | walk-number conservation = **shift symmetry** (their §2.1/§4 symmetry) | (i) the photon massless *by identity* (zero mode of `H` and `H²`, at every Hecke transition — Euler–Noether); (ii) `H ⪰ 0` by Gershgorin — the positivity the Krein quantisation rests on; (iii) **one coupling**: `[T_q, T_{q'}] = 0` (Eichler) so every structure — Krein form, Hilbert form, evolution, parity, the four force scales — is a function of one operator; "nothing independent to renormalise" is the discrete content of `Z_σ = Z₁ = Z₂` (§4.5.6 Ward paragraph; §11.6.8 Pillar 1; §5.1.5; Sage 46 §5) | ✗ arithmetic, not gravitational (the `[111]` compression-axis reading is I) | ✓ | ✗ a fixed identity, not a flow relation | C; I for (iii)'s "one coupling" and the [111] reading. **Free adoption:** their §4 (shift symmetry ⇒ Euclidean IR finiteness to all orders) is a second consequence of a symmetry we hold at theorem grade |
| **C. The BPS attractor** (FKS 1995; Moore 1998) | near-horizon symmetry enhancement drives the moduli to charge-fixed, arithmetic values under the radial flow, independent of initial data | the flat coupling: `α⁻¹`'s Banach iteration read as that flow, the saddle as the attractor point; Moore makes the effective-action coefficients arithmetic (§4.1.9; §6.1.1; §10.1.2; §12.1.3) | ✓ published gravitational mechanism | ✓ | ✓ in the attractor's terms | T for FKS/Moore and the Banach fixed point (Lean); **I** for "Banach = attractor" — condition (1) rests on this |
| **D. Gram determinants** (their `Z₁ = 1` lead) | their non-renormalisation comes from the cubic vertex being a Gram determinant | our operator is **Gram-built at three levels**: the monodromy pairing `([i],[j]) = w_iδ_ij` is the Petersson Gram matrix of the module (Sugiyama); every entry is a shell count of a positive-definite Hom-lattice Gram form, `B_n(167)_{ij} = r_{ij}(n)/(2w_j)`, 225/225 at six `n`, all class determinants `167²`; the `E₈` root Gram has spectrum `{60 × 8, 0 × 232}` (§1b of email v12.8; Ch3 §3.3.3; Ch5 §5.2.3, §5.5.5; Ch8 §8.3.6; Ch16 scripts 68–70). Our Gram determinants never vanish — the opposite regime to theirs. | — | — | — | C; **O**: whether the walk-count cubic `N_{B₃} = 18` has a Gram-determinant form is unchecked |

**Verdict: FILLS (partial).** Candidate A meets all three conditions in the parent/child sense they describe
on p. 21 (the identity lives in the gravitational parent and is invisible from the flat child) and holds
non-perturbatively; none of A–C is a relation among renormalisation constants under perturbative RG, and the
letter must say so. The August second scoring stands: A is the closest structural match; B is the same
*shift* symmetry they already use, not a new gravitational example; C and the `[111]` reading rest on
identifications. The item to put in front of them is A, with the Perelman identity written out.

## Q12 — positivity beyond tree level; the non-perturbative mass gap and ⟨(∂φ)²⟩; the lattice continuum limit (2026b, 2026c)

| their statement | ours | verdict | tier |
|---|---|---|---|
| PS has positive Euclidean action ⇒ lattice; expected: a mass gap "generated in a manner similar to QCD" and a vev of `(∂φ)²`; the continuum limit is the goal. | **The gap is a theorem at every coupling:** `Δ(q) = (√q − 1)² > 0`, level-independent (Deligne + JL), golden-irrationality form in Lean; 1192/1192 + 140 receipts; boundary-only sieve 298/298 (`status.md`). Reflection positivity **by construction** tower-wide (`|S_q| = S_q·J_q ⪰ 0`, 140/140); correlations converge to the tree kernel at a measured `p^{−0.93}` (Murty–Sinha's `p^{−0.90}`); Chatterjee's uniform-gap hypothesis measured 140/140 with the `ℤ/3` centre; `H₁ = ℤ⁸` of the isogeny 2-complex at (167, 3). Non-triviality: glueballs `8, 11, 12, 7 × Λ_QCD` (≤ 0.5σ), `α_s = 1/√72` (0.05σ), **string tension** `σ = 4Λ²` registered (`√σ` 425–434 vs 440 ± 20; `m₀₊₊/√σ = 4.000` vs 3.87 ± 0.12). Their positive-action lattice ↔ our Eichler-positive `T_q` with Lee–Yang zeros on the circle. **Not done:** the constructive continuum limit — composing the per-level measures into an OS measure on ℝ⁴ — "the same challenge the Millennium problem was designed to test" (`status.md`, Ch15 §8). | **FILLS** (a lattice with a theorem-grade gap at every coupling) / **O** (the continuum step, which is also theirs) | T gap; C receipts and rates; **O** continuum; I for SU(3) = colour and ℝ⁴ = the fold |

## Q13 — derive Z₁ = 1 from Galileon symmetry; the transcendental suppression; four-derivative tensor fields (2026c)

| their statement | ours | verdict | tier |
|---|---|---|---|
| The cubic Gram determinant gives `Z₁ = 1`; extend shift symmetry to tensor fields and look for RG-invariant trajectories. | See Q11-D for the Gram structure (three levels, non-vanishing). The four-derivative operator on the graph is **`H² = (3I − B)²`**: unique zero mode the photon; sector energies two-derivative `{0, 7, 34}` (`Tr H = 41`) and four-derivative `{0, 27, 134}` (`Tr H² = 161`), the golden sector's `27 = |det B|` (§4.5.6 pt 5; Sage 46, 47); `[W, H²] = 0`; across `q = 2, 3, 5, 7` the golden two-derivative energies are `{7, 9, 14, 21}` (clean) while the four-derivative ones are clean only at `q = 2, 5` — registered, not forced. The Stelle coefficient `a₄ = 38 = 27 + 11` on the Chamseddine–Connes assignment (§11.6.8c). | PARALLEL; one **O** lead (the Gram form of `N_{B₃}`) | C; I for the spectral-action labels |

## Q14 — gauged and O(N,N) versions; cosmology with shift-non-invariant terms allowed by ghost parity (2026b)

| their statement | ours | verdict | tier |
|---|---|---|---|
| The O(1,1) host's `Ω ↔ Υ` is the ghost parity; gauged and O(N,N) generalisations to come. | Their `Ω ↔ Υ` has an arithmetic face on the golden plane: the Galois automorphism `√5 → −√5` exchanges the labels of the physical and ghost golden modes *in the rational (charge-like) basis*, while `κ = sign(S)` itself stays diagonal in the norm basis — as in their `(T, X)` variables (email §4; 2607 READ). Gauging: the four Hecke operators `T₂, T₃, T₅, T₇` commute (Eichler) and are, by Eichler, the inner automorphisms of the order — in Connes' language the gauge transformations — so the four forces are four commuting gauge transformations of one algebra (§5.1.3; §10.1.4b). | PARALLEL | T Eichler; C; I for "Connes' gauge transformations" |

*Thesis fix flagged (not for the letter):* §4.5.6 pt 4's last clause calls the Galois swap "Turok's hidden ghost
parity κ on this pair"; κ is `sign(S)`, the swap is `Ω ↔ Υ` in the rational basis. Tom's fix.

## Q15 — the dynamical black mirror; the blow-up of the mirror singularity; propagators; information off the horizon (2024)

| their statement | ours | verdict | tier |
|---|---|---|---|
| The mirror is the fixed-point-free involutive isometry commuting with all continuous isometries; two eigenvalues swap with simple zeros; two-sided action 0; charge without charge; sub-extremal `m > m_extr`. | The thesis's master identification (§4.5.6): **`W₁₆₇` IS the mirror** — `W² = I` (Lean `CrossLevelAtkinLehner`), `[W, T_q] = 0` for every Hecke operator (Eichler: the Hecke algebra is commutative — the same "commutes with all continuous isometries" shape), `15 = 13 + 2` with the sign convention stated once (`U_p = ε = −w_p`); `tr W_p = ` Deuring's count of `𝔽_p`-rational supersingular curves `= (h(−p) + h(−4p))/2`, `{3, 2, 6, 11, 5, 13, 7}` at the seven levels, `tr W₁₆₇ = 11` (Sage 49; 70 levels, three residue branches). Their **eigenvalue swap across the horizon** has the shape of the Galois swap `1/φ ↔ −φ` across the Krein sign (I). The Hecke profile `g₀₀ = 1 − Δ(q)/Δ(13)` reads as Schwarzschild with the horizon at `q = 13` and the Krein index by level (§4.6.9; I). | GROWS (identification): a 15×15 integer matrix carrying an involution with their mirror's algebraic properties | T for Eichler and Deuring; C for the traces and splits; **I** for "W is the mirror" and the profile |

*A point of difference to raise, not hide:* their black mirror assumes **sub-extremality** (`m > m_extr`, two
real roots); our cell is **extremal** (`T_H = 0`, `a = M`), which is where the BPS attractor (Q11-C) enters. Ask
them how the mirror construction behaves at extremality.

## Q16 — hyperbolic non-crystallographic subgroups of Lorentzian lattices; graph properties; the seesaw (2026d)

| their statement | ours | verdict | tier |
|---|---|---|---|
| Inflation factors are units of the real subfield of the Coxeter polynomial; `E₈ → H₄` by folding; Lehmer's number from `II₉,₁`; the irrational `R^{3,1}` in `T^{9,1}`. | Our fold is theirs: the Elser–Sloane `E₈ → H₄ ⊕ φH₄` with `R` conformal (`RRᵀ = (5+√5)I₄`), entries the units of ℤ[φ] because `E₈` is the icosian ring; the golden ratio is the inflation unit; the **conjugate fold** `R̄` (Galois image, `ΠΠᵀ = (5−√5)I₄`) is the Moxness `H₄`-folding block of Schmidt–Irwin–Urakhchina 2026, reproduced independently; the two-shell structure and the field norm (Q9) (§4.5.2b–c; Sage 51–56). Their Salem `λ₀ = 1.17628` sits 0.20% from `φ^{1/3}` (§4.5.4) — noted, **not built on**. On `II₉,₁ = E₈ ⊕ II₁,₁` and the irrational slice: cited as the Lorentzian version of the fold (email §9a); no claim about which of their four inequivalent `R^{3,1}` splittings is ours. | PARALLEL | T for the fold identities; C; I for the Salem match |

## Q17 — the physics of the KD-Majorana pairing; chiral lattice fermions (2025b)

| their statement | ours | verdict | tier |
|---|---|---|---|
| Two sheets related by `i ↔ −i`; `Ψ^c = Ψ` pairs a particle on one sheet with its antiparticle on the other; four KD fields per generation (Pati–Salam). | The `W = ±1` split as the two sheets; the Fricke pairing `ε = −W` on the newforms as the reality condition — root number `+1` (orbit-b, matter) vs `−1` (orbit-a, the chirality carrier) (§4.5.6 pt 3; I). The fermion kinetic term is explicit on the graph: Wilson–Dirac on the four chiral vertices `{0, 1, 2, 11}` (the `j = 0` and `j = 1728` curves, both supersingular iff `p ≡ 11 mod 12`), `Cl(1,3)` from the two `2×2` blocks (`det = −q`, `−n_c`), Wilson parameter `r = 3`, critical hopping `1/24`, light cone at `10⁻⁶` (§10.3.3; Lean/Physlib); `240 = 15 × 16`, one SO(10) half-spinor per curve (§4.1.8b). Their "four KD fields per generation" ↔ our `SU(4)` adjoint `15 → 1 + 14` under `U(3)` (§5.2.4; I). | PARALLEL / GROWS (I) | C for the Wilson–Dirac construction and 240 = 15 × 16; **I** for the pairing match |

---

## What is settled from the papers today, and what is still owed on our side

- **Settled:** the BTV/anomaly nullspace ray `(1 : 4 : 0 : 3)` is eqs. (13), (16a), (16b) of 2110.06258 and (12),
  (17) of 2509.09346 — to be recomputed by a script from those printed coefficients (notebook, new cell).
- **Dropped:** the §12.4.1 "(+6, −2)" route to 36 (contradicted by the run; §5.5.6/§5.5.7 carry the 36).
- **Stated once:** the `W`-sign convention (`U_p = ε = −w_p`; §4.5.6 convention note reconciles §5.3.7 and §12.1.3b).
- **Not cited:** §4.5.6 pt 4's Galois-as-κ clause; `writeup.md`'s "Bell's inequality is a theorem about the
  graph" (softened form only: the two 2√2's are one spectral diameter seen twice, a reading).
- **Open leads named for them:** the Gram form of `N_{B₃} = 18` (Q11-D); extremal vs sub-extremal mirror (Q15);
  the same integer 7 in `n_s − 1` by two formulas (Q9).

## Receipts the notebooks must carry for every number above
The four-force table (`Tr T_q`, `Tr T_q²`, orbit-a factor, `|Δ_q|`, `cos²θ_q`); inertia (8,7), `κ² = I`, `tr κ = 1`;
`W² = I`, `[W, B] = 0`, `tr W = 11`, the `13 + 2` split and the golden pair as `W = −1`; `H·1 = 0`, `dim ker H² = 1`,
`[W, H²] = 0`, sector energies; the Ollivier curvatures, the flow, `15 = 12 + 3`, core det 21, gap ×1.84/×1.20;
Münch `W(t)` monotone 15/15; the four levels → `N₋ = 2, 6, 5, 11` (24) and `N₊ − N₋` (36) via class numbers +
Riemann–Hurwitz; Golay `[24,12,8]`; the fold `R`, shells, field norm 16; `27/28`; the BTV nullspace from the
paper's coefficients; `13/19`; `m_H = 133 m_p`, the 95.7 GeV scalar; `α_s = 1/√72`. All already in
`one_object.ipynb` v4 except the BTV-from-paper cell — to be added.


---

## Pre-check status (updated 2026-09-03, after the whole-section reads and notebooks 01–05)

1. BTV nullspace ray `(1:4:0:3)` — **DONE**: notebook 01 from the papers' printed coefficients (2110.06258 eqs.
   13, 16a, 16b; BTV eq. 12). Rows using it may cite `notebooks/01_btv_nullspace_from_papers.sage`.
2. §12.4.1 "(+6, −2)" W-split — **RESOLVED, row dropped**: notebook 05 gives `(+5, −1)` at 167 (golden pair sums to
   −1); the thesis's `6, 5, 6, 13` are `tr(W_p T₂)`. Thesis-fix flags 3–5 in `6_thesis_fix_flags.md`. The N±
   counts (24 / 60 / 36) stand.
3. W-sign convention — **RESOLVED by reading** (Ch5 §5.5.7 + §5.5.5): `U_p = hecke_matrix(p)` = root number ε;
   Fricke/Atkin–Lehner `w_p = −U_p`. Golden pair: `ε = −1`, `w_p = +1`. Letter says "root number −1", never a
   bare "W = −1". Synthesis §13.10.
4. §4.5.6 pt 4 κ clause — **not cited** (flag 1). Two-involutions note added to synthesis §1.
5. Tsirelson "theorem" — **kept at identification** in anything sent (synthesis §13.11 item 5).

---

# Part 2b — the questions of theirs that had no row, and Chapter 13 in the rows that did

*Added 2026-09-04, after re-reading all fifteen READ notes in `1_their_work/` whole and reading
`13_engagements_open_conclusions/chapter.md` (4805 lines) and `14_number_theory/chapter.md` (1353 lines) whole.
Part 2 above keyed seventeen questions off the digest's §15 summary list; the READ notes carry about fifty-five
individually numbered ones, and roughly a dozen had no row at all. Those are Q18–Q25 here. The second half of this
part folds Chapter 13's content into the Q1–Q17 rows that were written before it was read. Numbers cited to
notebook 39 unless stated.*

## Q18 — the origin of the three generations, and strong CP without an axion (Q-2018-5, Q-08930-6, and 2110.06258's forced `n_{1/2} = 4n₁`)

| their statement | ours | verdict | tier |
|---|---|---|---|
| The quark-sector `Z₂` is anomalous under QCD; "a deeper understanding of these symmetries will likely require new insights into the origin of the three generations" (2018). Their own answer, from the other end: the three anomaly conditions force `n_{1/2} = 4n₁ = 48 = 3 × 16` — "precisely four times as many Weyl fermions, i.e. three standard model generations" (2021b). Strong CP is solved by the anti-linear `CT` swapping L ↔ R across the bang, which forces hermitian Yukawas and forbids `θGG̃` (2022b). | Three generations arrive by a different route and land on the same exceptional chain. The class number of the quaternion order at each level minus the vacuum's, `ΔH = H(p) − H(167)`, is `2, 8, 14` at `197, 263, 349` — an arithmetic progression of step `Z_B = 6` whose terms are the orbit-b trace, `rank E₈` and `dim G₂`; the Brandt traces at the four levels are `4, 1, 2, 3`; the determinants `−27, 156, 57, 48` with `det/3 = −9, 52, 19, 16` **[C]** (notebook 39). The three gaps sit in the chain `G₂ ⊂ Spin(7) ⊂ Spin(8)`, dimensions `14, 21, 28`; a fourth generation would need `ΔH = 20 = dim Spin(8) − rank Spin(8)`, i.e. breaking the whole rotation algebra with nothing left **[I]**. Ch13 §13.1.33 records this as one of three independent locks on the number three (the others being the trace ladder `1, 2, 3` capped by the vacuum's `4`, and the seven readings of 48). On strong CP our route is geometric, not cosmological: `θ_QCD = 0` exactly by the `O_h` inversion symmetry of the cell, so **no axion** — the same experimental prediction as yours, from a different symmetry **[I; the prediction is registered in Ch13 §13.5]**. | **FILLS (a second route)** for three generations; **PARALLEL** with the same falsifier for strong CP | C for the gaps, traces and determinants; I for the symmetry-breaking-layer reading and for `θ = 0` |

*What we do not claim:* that `ΔH = 20` is impossible, only that it exhausts the chain; and the `O_h` route to
`θ = 0` is an identification, not a derivation of the measure.

## Q19 — does the Standard Model stay valid to the Planck scale; the Higgs quartic running negative (Q-2018-4, Q-08930-5)

| their statement | ours | verdict | tier |
|---|---|---|---|
| "Whether the SM (+ ν masses) stays valid to the Planck scale; Higgs quartic λ running negative; the most economical possibility, of no new physics, may be viable" (2018). | On the operator the question has a one-integer answer. The quartic of the effective action at the coupling's own fixed point, `F''''(β*) = 6 Σ_i λ_i/(β* − λ_i)⁴`, splits by the sign of the eigenvalue: the eight positive modes give `+2.57 × 10⁻⁷`, the seven negative ones `−1.64 × 10⁻⁷`, total `+9.32 × 10⁻⁸ > 0` **[C]** (notebook 39). The potential is bounded below because eight outweigh seven — `rank E₈ > b` — so on this object the vacuum is stable all the way up by an integer inequality, with no new field added **[I for the stability reading]**. Their "no new physics may be viable" and our `8 > 7` are the same shape of answer. | GROWS | C for the split; I for the reading |

*Correction owed to our own text (flag 33):* Ch12 §12.1.3 calls the ratio of the two contributions "`≈ −φ`". It is
`−1.570` (or `−0.637` inverted) against `−1.618` (or `−0.618`) — 3% off either way. The sign statement is exact and
load-bearing; the golden-ratio reading is not, and is not used here.

## Q20 — quantum propagators in the mirror spacetime; how information leaks off the horizon (Q-09558-3)

| their statement | ours | verdict | tier |
|---|---|---|---|
| The mirror has no interior; "information is confined to the horizon (classically) or leaks off it (quantumly) until evaporation"; propagators in the mirror spacetime are named as future work (fn 4). | The finite object answers the information question by construction rather than by mechanism. `B₂(167)` has a real spectrum (Hecke, a theorem) and is self-adjoint in the Eichler mass-weighted form (weights `|Aut|/2 = 2, 1, …, 3`; symmetry defect `4 × 10⁻¹⁶`), so `U(t) = e^{iH²t}` with `H = 3I − B` is unitary to `10⁻¹⁵` at `t = 0.5, 3, 25` **[C]** (notebook 39). A finite-dimensional unitary evolution cannot lose information; there is no interior to hide it in and no trace to take. And at extremality the Hawking temperature is exactly zero, so the cells do not evaporate — the fifteen curves are permanent **[T for `T_H = 0`; I for the microstate reading]** (Ch13 §13.1.31). As for propagators: the closed-geodesic sum is the Ihara zeta, `ζ(u)⁻¹ = det(I − uB + 2u²I)`, degree 30 factoring `1 + 1 + 4 + 24` **[C]**. | GROWS (the question dissolves on a finite object rather than being answered) | C; I for "the cells are the microstates" |

## Q21 — graph-theoretic properties of spacetime quasicrystals; which problems they simplify (Q-07769-2)

| their statement | ours | verdict | tier |
|---|---|---|---|
| Latham asks what graph-theoretic properties spacetime quasicrystals have, and which problems they make tractable (he cites Ammann–Beenker Hamiltonian cycles and NP-hardness). | Our object *is* the graph, and the invariants are all computed: 15 vertices, 19 edges, 3-regular by the row sums, girth 3, diameter 5, connected, three self-loops carrying the trace `4`; normalised-Laplacian gap `0.1202`; adjacency gap to the Ramanujan ceiling `0.361` against the floor `(√2 − 1)² = 0.172`; Ihara zeta inverse of degree 30 with factor degrees `1, 1, 4, 24`; non-backtracking closed-walk counts `4, 20, 18, 38, 60, 144` **[C]** (notebook 39). What it makes tractable is the point of the whole note: the partition function is a determinant, the spectrum is bounded by a theorem, and the walk counts are integers. If a Lorentzian quasicrystal has a natural finite quotient, that quotient is the object to compute on. | **FILLS (in kind)**: an explicit worked example of the question | C |

## Q22 — the principle behind two Euclidean descriptions, and the sign of `N` (Q-07279-3)

| their statement | ours | verdict | tier |
|---|---|---|---|
| "Our Lorentzian ensemble uses two different Euclidean descriptions: one for the radiation and one for gravity … far from equilibrium, with the radiation temperature totally distinct from the Hawking temperature"; and the orientation `N < 0` for the cases of interest. They call the principle behind the two an open question. | On the graph there are also two descriptions, and they come from one random walk. Ollivier's curvature is the Wasserstein contraction of `P = B/3` per step; the heat generator is `L = I − P`. The geometry freezes at `ε → 2/3` and the heat spreads at `λ₁ = 0.120`, ratio `5.45` at 167, above one at every level that sheds anything **[T for the asymptotic rate; C for the values]** (§7c, notebooks 32–34). Two clocks, one operator, adiabatically separated — the same structure as your radiation-versus-gravity split, with the separation measured rather than posited. | PARALLEL, and a candidate principle: the two descriptions are two rates of one Markov process | T/C as marked; I for the identification with their split |

## Q23 — the meaning of the negative gravitational temperature (Q-01142-2)

| their statement | ours | verdict | tier |
|---|---|---|---|
| `T_g < 0` for universes like ours (Onsager/Ramsey negative temperature in systems with finitely many states); "may be an important clue about how our macroscopic universe was born, as well as the microscopic ensemble that describes it." | Your own parenthesis names the condition — finitely many states — and that is what the object is: fifteen. The sector that would carry a negative temperature is explicit: the seven negative-Krein modes never condense, `1/(1 + q|λ|) < 1` for every `q > 0`, while the eight positive ones have poles **[T for the inequality; C for the split]** (§4b, notebook 35). We do not compute a `T_g` and make no claim about its sign; what we offer is the finite ensemble your sentence asks for, with the never-condensing half identified. | PARALLEL; **O** on our side (no `T_g` computed) | T/C as marked |

## Q24 — boundary conditions for higher-spin fields at the bang (Q-06204-1)

| their statement | ours | verdict | tier |
|---|---|---|---|
| "Higher-spin fields' b.c.s at the bang are left to future work; the ± option persists as in AdS." Their 2022b paper does the spin-`(m/2, n/2)` case and finds Majorana-type consistent only for spacelike normals. | We have nothing at the level of spin representations; the object's sectors are labelled by root number and Krein sign, not by spin. The honest statement is that our two involutions give a `2 × 2` table of signs, and the golden pair is the only place both act — which is a statement about a two-dimensional sector, not about a spin-`j` field. **Named as not answered.** | **O** | — |

## Q25 — chiral gauge theory on the lattice from Kähler–Dirac fermions (Q-11548-2)

| their statement | ours | verdict | tier |
|---|---|---|---|
| Boyle–Deng: KD fermions discretise on any cell complex without doublers; the companion paper (Boyle–Vaibhav) is on chiral gauge theory on the lattice. | Our fermion kinetic term is a lattice Dirac operator on the same kind of object: Wilson–Dirac on the four chiral vertices `{0, 1, 2, 11}` with Wilson parameter `r = n_c = 3`, doublers lifted, critical hopping `κ_c = 1/(2Z_A) = 1/24`, and the light cone recovered to `10⁻⁶` in the continuum limit (Ch10 §10.3.3) **[C]**. Where KD avoids doublers by using polyforms, we lift them with a Wilson term whose parameter is the colour count. Two lattice fermion constructions on cell complexes, with different doubler cures — worth comparing directly. | PARALLEL, and a concrete comparison to propose | C for the construction; I for the comparison |

---

## Chapter 13 in the rows that were written before it was read

- **Q6 (why 36).** Add: the golden pair's power sums are the signed Lucas numbers, `(1/φ)^k + (−φ)^k = (−1)^k L_k`,
  and `L₂ … L₈ = 3, 4, 7, 11, 18, 29, 47` are the colour count, the trace, the frustration, the matter prime, the
  `E₇` Coxeter number, the largest `E₈` exponent and the thermal depth **[T for the identity; I for the names]**
  (Ch13 §13.1.30; notebook 36). And the `F₄` web's second foothold: `214 = 240 − 26`, all `E₈` roots minus the
  26-dimensional matter core, which is also `2n_e` **[C]** (Ch13 §13.2.1).
- **Q10 (the ensemble behind `S_g`).** Add the trace-formula localisation (Ch13 §13.1.16): at level 167 the
  Selberg trace formula's elliptic term vanishes identically, because `Γ₀(p)` has no elliptic points exactly when
  `p ≡ 11 (mod 12)` — the same congruence that makes both CM cells supersingular — and the identity and hyperbolic
  terms are manifestly positive, leaving the parabolic term as the only sign-indefinite piece **[T for `ν₂ = ν₃ = 0`;
  C for the values]** (notebook 38). Three of four pieces of the geometric side are settled by the level's own
  congruence.
- **Q15 (the black mirror).** Add: at extremality `T_H = 0` exactly, so the cells are thermally dead and the
  fifteen curves permanent — which is the sharpest form of the difference already flagged in that row (their
  mirror assumes sub-extremality) **[T]** (Ch13 §13.1.31).
- **Q16 (Lorentzian lattices).** Add the 26-dimensional home (Ch13 §13.1.34): `II₂₅,₁ = Λ₂₄ ⊕ II₁,₁`, whose
  fundamental roots are the Leech lattice by Conway's theorem — which Latham's own footnote 7 cites — and whose
  Weyl vector is null, `ρ² = Σ_{k≤24} k² − 70² = 0`, with the time component `70 = q·S·b` **[T]**. The cascade's
  spin-axis sequence `15, 11, 7, 3, 1` at `d = 32, 24, 16, 8, 4` steps by `σ₁` three times then `q` **[C]**.
- **The honest-status section owes one item from Ch13 §13.6.3.** Against the Erdős–Kac baseline for the number of
  distinct prime factors, the framework's walk counts — the integers that carry the physics — are arithmetically
  **generic** (mean σ-distance ≈ 0.5, indistinguishable from random integers of their size), while the only
  exceptional set is the fifteen Monster primes, which are Ogg-forced by a theorem. A fishing expedition through a
  dense small-integer vocabulary would leave prime-rich walk counts as its fingerprint, and it does not. This is
  the check a skeptical reader should ask for, and it belongs in the letter's honest section rather than buried.

## The questions of theirs we have nothing on — named, so the sweep is complete

Counting the numbered questions in the fifteen READ notes, these are the ones with no counterpart on our side.
They are listed here so that "keyed to their questions" means all of them, and so the letter can say plainly where
we are silent rather than leaving the reader to notice.

| their question | why we are silent |
|---|---|
| Q-2018-2 / Q-08930-3 — how the flat, radiation-dominated background itself arises | we start from a finite operator, not from a cosmological solution; there is no `a(η)` on our side (§9 of the letter says so) |
| Q-2018-3 — a fuller singularity treatment with the trace anomaly and quantum back-reaction, via complex classical solutions | no complex saddles on a finite integer matrix; the trace anomaly enters only through the heat-kernel coefficients |
| Q-06204-5 — gravitational backreaction beyond the near-bang and near-dS regimes (the Lamé equation) | nothing |
| Q-01142-3 — the absence of a thermodynamic reading for `λ < 0` | nothing |
| Q-01142-4 — the matter density `μ/a³` untrusted near the bang; the contour restriction | nothing |
| Q-00344-2 — higher orders in the couplings for `n_s` | our tilt is a rational, not a perturbative series; there is no higher order to go to, which is a difference, not an answer |
| Q-00344-3 — boundary effects at the bang on the dimension-zero correlators (the Herzog boundary-CFT work) | nothing; this is the piece of their programme closest to a place we might have something, and we do not |
| Q-00344-5 — fluctuations possibly strongly coupled near the bang | nothing |
| Q-18128-3 — whether the free-boundary condition selects conformal regularity beyond linear order | nothing |
| Q-18128-4 — matter whose variation produces boundary terms; the stiff case `w = 1` | nothing |
| Q-12210-3 — the mechanism of the transcendental suppression of pure-`λ₄` contributions | nothing; the loop coefficients are not to be mined for integer matches (the register rule) |
| Q-12210-5 — on-shell IR finiteness by a KLN-type extension plus unitarity | nothing |
| Q-07769-3 — the seesaw beyond the cartoon; stabilising the irrational slice | nothing |
| Q-06204-1 — higher-spin boundary conditions at the bang | see Q24: our sectors are labelled by root number and Krein sign, not by spin |

Thirteen of about fifty-five. The letter should carry the shape of this table in one sentence, not the table.

## Q16 and Q6, extended by the 26-dimensional rung (2026-09-04, notebooks 40, 41)

- **Q16 (Lorentzian lattices), added.** `II₂₅,₁ = Λ₂₄ ⊕ II₁,₁` sits one hyperbolic plane above the Leech crystal,
  rank `26 = 2Z_A + q`; its Weyl vector `ρ = (0, 1, …, 24 | 70)` is **null**, `Σ_{k≤24}k² = 4900 = 70²`, with
  `70 = q·S·b`, and the Weyl group's generating reflections in norm-`(−2)` vectors are isometries, so `ρ² = 0` is
  preserved by the whole group **[T; exhibited on 400 constructed reflections]**. This is a masslessness statement
  about a lattice with no dynamics in it, and it is the natural home of the row-sum protection we have at the
  bottom of the cascade **[I]**. Latham's footnote 7 already cites the Conway result the rung stands on.
- **The smooth/rough cascade (new; bears on Q16 and on their "why is there matter at all" register).** Splitting
  each rung's theta into Eisenstein and cuspidal parts: `dim S_4 = dim S_8 = 0` at `d = 8, 16`; `dim S_12 = 1` (`Δ`)
  at `d = 24`; `dim S_16 = 1` (`E₄Δ`) at `d = 32`; fourteen at the level-167 weight-2 bottom **[T]**. Matter at the
  two ends, pure vacuum in the middle, and no split at all in the 26-dimensional vapour above. Equal-spin axis
  counts `⌊(d−1)/2⌋ = 12, 11, 7, 3, 1` at `d = 26, 24, 16, 8, 4` **[C]**.
- **Q6 (why 36), added.** The `ζ`-value ladder: `ζ(−n)⁻¹ = −12, 120, −252, 240, −132` at `n = 1, 3, 5, 7, 9`, every
  one an integer and `240 = |Φ(E₈)|` at `n = 7`; the sequence breaks at `n = 11` through the irregularity prime 691
  and at `n = 15` through 3617 — **the same two primes that appear as the denominators of the Leech and Barnes–Wall
  theta ratios**, `65520/691` and `16320/3617` **[T, Euler–Bernoulli]** (notebook 40). And the walk-count dictionary:
  `N_{B6}/|Φ(E₈)| = 144/240 = 3/5 = n_c/S`, unique to `k = 6`, so `α⁻¹ = 240·(n_c/S) − b = 137`, with `3/5` the
  inverse of the `SU(5)` hypercharge normalisation and `sin²θ_W^{GUT} = 3/8` **[C]**.
- **A caution attached to this section.** Ch13 §13.1.10's five-shell projection claim failed a clean
  recomputation (flag 34); the correct Coxeter-plane projection gives two shells of 120 at ratio `φ`. Nothing from
  §13.1 should be used in the letter without its own notebook.

## Four more of theirs answered (2026-09-04, notebook 42) — and the Hartnoll bridge stated as a bridge

- **Q-2018-2 / Q-08930-3 — how the flat, radiation-dominated background arises.** Moved out of the silence table.
  Flatness here is an integer cancellation, not a limit: the twelve FCC nearest-neighbour directions satisfy
  `Σ n̂ᵢ ⊗ n̂ᵢ = σ₁ I₃ = 4I₃` exactly (off-diagonal identically zero), the coordination-forced frame weight is
  `d/Z_A = 3/12`, and `d·σ₁/Z_A = 1` is what makes the interval Minkowski **[C for the identity; I for the metric]**.
  Their answer is thermodynamic (the most probable universe at fixed entropy is flat); ours is arithmetic. Both are
  answers to the same question, and they are not in conflict — worth saying so in the letter.
- **Q-12210-5 / Q-00096-1 — on-shell IR finiteness and positivity beyond tree level.** Also moved. Our self-energy
  is the resolvent, a finite sum over fifteen real poles in `[−2.549, 3]`, exactly `0.0318750654…` at the fixed
  point, sector split `+0.0224 / −0.0071 / +0.0166` **[C]**. No integral, no collinear region, no divergence:
  the difficulty is a property of the continuum, not of the theory. The associated positivity is Deligne's — the
  cuspidal modes decay as `(√2/3)^k` relative to the photon and never reach it **[T]**.
- **Q-01142-3 — no thermodynamic reading for `λ < 0`.** Also moved. `Ω_Λ = N₊/(H + σ₁) = 13/19 = 0.6842` against
  Planck `0.6889 ± 0.0056` is a ratio of two mode counts, so a negative `Λ` has no representation at all; the sign
  is fixed by what the quantity is **[C for the arithmetic; I for the reading]**.
- **The Hartnoll → us → Turok bridge (Ch13 §13.1.24, recomputed).** Blacker–Hartnoll's interior/exterior phase
  matrix has eigenvalues `2cos Θ` and `2i sin Θ`. Setting the real one to the golden pair gives `Θ = 72°` and
  `144°` **exactly** — `2cos 72° = 1/φ`, `2cos 144° = −φ`, with `72° = 360°/S` and `S = 5` the ramified prime of
  the golden field **[T]**. On our side that pair is the entire root-number-odd sector, which is the sector Turok's
  sheet swap acts on. Hartnoll's gluing matrix, our golden sector and Turok's odd sheet are three descriptions of
  one two-dimensional space; whether the two-dimensionalities coincide is question 26 of the letter. **This is the
  shape the whole Hartnoll engagement should take in anything sent: not "his matrix is my matrix", but a bridge
  that runs from his continuum object through ours to Turok's mirror.**

The silence table above therefore loses three rows; ten remain, and the letter's honest section now names them
as ten rather than a dozen.

## Q-12210-5 / Q-00096-1 sharpened by the flow (2026-09-04, notebook 43)

The first pass answered "on-shell IR finiteness" by saying there is no continuum to diverge in. Ch4 §4.6.7 gives a
better answer: **the Ricci flow performs the infrared/ultraviolet separation geometrically**, so the question can be
asked and answered on the object rather than dissolved.

- Split the self-energy `Tr[B(βI − B)⁻¹]` by vertex at `β* = 137` into the flow's core and shed: **29.4% core,
  70.6% shed** **[C]**, reproducing §4.6.7's stated 29/71. The geometric (infrared) part is the smaller one; the
  correction lives mostly on the vertices the flow strips. The per-vertex diagonal is dominated by the three
  self-loop vertices, and two of the three are shed.
- After the surgery the core and shed blocks are **disconnected** (the three bridging edges `(1,0), (2,11), (9,12)`
  carry weight below `10⁻⁶` of the maximum, notebook 34), so the infrared and ultraviolet parts of the self-energy
  cannot mix at any order. There is no soft region to regulate because the scales are already separated.
- The coupling reads the same way: `α⁻¹ = 144 − 7` with `144` a full-graph walk count (the shed carries 18 of it)
  and `7` computable from the core alone, since `T² + T − 1` divides the core characteristic polynomial **[C]**.
- The KLN-shaped object exists and is integral: `N_{B_k} = 4, 20, 18, 38, 60, 144` counts all closed
  non-backtracking geodesics of length `k`, and `Σ N_{B_k}u^k/k` converges inside `|u| = 1/√2` because the spectrum
  is bounded **[T]**.
- The massless mode survives the separation: constant on the flat graph, Perron on the curved core, still strictly
  positive, eigenvalue `2.9005` **[T for Perron–Frobenius]**.

## Five more off the silence table (2026-09-04, notebook 44) — six remain

- **Q-00344-3 (Herzog: boundary effects at the bang on the dimension-zero correlators) — ANSWERED, and it is the
  best of this batch.** The flow gives the object a boundary: the surgery cuts three edges and the core is no longer
  regular, with vertices `1, 2, 9` at degree two. Does the dimension-zero sector feel it? No: `T² + T − 1` divides
  the characteristic polynomial of the core as well as of the full graph, so the four-derivative sector keeps *the
  same two eigenvalues* and its energy `Σ(q+1−λ)² = 27` is identical on both **[C]**. The massless mode does feel
  it, `3 → 2.9005` **[C]**. Boundary-insensitive dimension-zero sector, boundary-sensitive photon — checkable or
  refutable in their continuum boundary-CFT setting, and addressed to a co-author on the thread.
- **Q-2018-3 (the trace anomaly at the singularity) — half answered.** Their `a`, `c` and vacuum-energy brackets all
  vanish at `(0, 48, 12, 36)`; the same expansion on our side has coefficients `15, 20, 38, 144` which do not, being
  the vacuum operator's rather than the matter loops' **[C]**, with Chamseddine–Connes coefficients
  `C² = n_cZ_B = 18`, `R*R* = β₀ = 11`, normalisation `h(E₈) = 30` **[C]**. The other half — back-reaction through
  complex classical solutions — stays silent.
- **Q-00344-2 (higher orders in the tilt) — answered as a difference.** `n_s = 27/28` is an exact rational,
  numerator the golden sector's four-derivative energy (`= |det B|`), denominator `σ₁b = dim SO(8)` **[C]**. Not the
  first term of a series, so there is no higher order. That is a difference from their perturbative `−7α₃/π`, not an
  improvement on it.
- **Q-01142-4 (the contour and the untrusted matter density) — answered.** Our saddle is at `137` and the nearest of
  the fifteen poles at `3`, distance `134`, with the map contracting at `1/5808` **[C]**. A rational function with
  fifteen known real poles has nowhere for a contour ambiguity to live.
- **Q-07769-3 (the seesaw) — half answered, honestly.** Their volume argument closes at `n = 6` extra dimensions;
  our cascade projects out exactly `Z_B = 6` modes between `d = 32` and the rank-26 Lorentzian lattice **[C]**. But
  the relation itself does not reproduce at the usual conventions: `√(M_vac M_Pl) ≈ 2.37` TeV against
  `M_EW ≈ 246` GeV, a factor of `9.6` **[C]**. The coincidence of the six is recorded; the seesaw is not claimed.

**Six now remain silent:** back-reaction through complex saddles (Q-2018-3, second half); backreaction beyond the
near-bang and near-dS regimes (Q-06204-5); conformal regularity beyond linear order (Q-18128-3); matter with
boundary terms and the stiff case (Q-18128-4); the transcendental suppression (Q-12210-3); higher-spin boundary
conditions at the bang (Q-06204-1).

## Four corrections to Part 2b (2026-09-04, notebook 45) — Tom's pointers

1. **The seesaw was NOT "not reproduced"; I had missed Ch4 §4.5.4.** The thesis states it: at `n = 6` extra
   dimensions — precisely the `II₉,₁` compactification — Boyle–Mygdalas's volume seesaw reduces exactly to
   `M_EW² ≈ M_vac M_Pl`, and the framework's `G/α = φ^{−214} × 137` and that seesaw are **two parameterisations of
   the same hierarchy**, one from the lattice side (compression over shear) and one from the embedding side
   **[I]**. My factor-of-ten "check" was evaluating *their* relation at *my* conventions, which is not the claim.
   The row is corrected. Related and also in §4.5.4: the Salem number **is** the per-colour golden fold,
   `λ₀ = 1.17628` against `φ^{1/n_c} = 1.17399` (0.20%), `λ₀³` against `φ` (0.6%) — the Euclidean fold inflates by a
   full golden step, the Lorentzian one by a third of it, because three colour channels partition each step **[I]**.
2. **"There are no higher orders in the tilt" was wrong.** The coupling is a three-term series of exactly the shape
   they would expect: backbone `137`, resolvent `+0.0318750654…`, digits `+0.0041330993…`, iterating to
   `137.035999084000` **[C]**. The tilt `27/28` is a **backbone only**; neither correction has been computed for it.
   The honest answer is "the higher orders are the same two structures, not yet run" **[open]**, not "there are none".
3. **The trace anomaly Tom meant is in Ch16, and it is the quasimodular one.** `E₂`'s `S`-transform anomaly
   coefficient is exactly `12 = Z_A` **[T; verified to `10⁻⁵⁷`]**, and Ch16 records the `S`-transform coefficients of
   Viazovska's `φ₀` as `(12, 36) = (Z_A, n_cZ_A)` — two of BTV's four integers — while the same `(12, 48, 36)`
   coincides with the surgery counts (12 core; `3 × 16 = 48` shed roots; `36 = n_cZ_A`) **[C for the counts; I for
   the identification]**. Both sides call these numbers anomaly-cancellation content.
4. **Their contour worry names our confined sector.** The core's Miller tripartition is three independent 4-sets
   with inter-plane edges `6, 5, 5 = σ₁²` **[C]**, and the wild sector's eigenvectors localise on them — the quark
   modes, one colour each: one-dimensional line defects on two-dimensional planes in a three-dimensional core, with
   no component along the time axis **[I]**. The matter density they cannot trust near the bang is the density of
   exactly the dimensionally collapsed, confined modes. And the six they need is, here, the six flexing square faces
   of the cuboctahedron — three axes taken twice — against the eight rigid triangles whose normals are the eight
   octants **[C; Euler checks]**. The jitterbug is the motion of those six, and its collapse `12 → 6 → 2 → 0` is the
   BKL sequence their free boundary excludes.

## Q-00344-2 attempted, not just described (2026-09-04, notebook 46)

Their question is higher orders in `n_s`. Having corrected "there are none" to "they are the Banach structures,
not yet run", the structures were then run.

- **Transcription (assumed, not derived):** `(1 − n_s)⁻¹ = 28 + Tr[B(βI − B)⁻¹] + δ`, self-consistent, mirroring
  `α⁻¹ = 137 + resolvent + digits`.
- **Criteria registered before the run:** the correction must be positive (backbone `0.964286` sits below Planck's
  `0.9649`) and much smaller than the `0.0042` error, else the transcription is wrong.
- **Result:** resolvent at the backbone `0.208654…`, fixed point `28.2066291825`, `n_s = 0.9645473`. Right sign,
  `42.6%` of the gap, `0.146σ → 0.084σ` **[C]**.
- **Against it, recorded in the same breath:** the shift is `2.6 × 10⁻⁴`, unmeasurable, so nothing here is a
  prediction; and closing to Planck's central value would need a third term of relative size `1.0 × 10⁻²` against
  the coupling's `3.0 × 10⁻⁵` — 300× larger in proportion — which reads as the transcription being incomplete
  **[open]**.

The letter carries the attempt and the verdict together. This is the honest shape for an item like this: the
structure carries over and gets the sign right; it does not close; no claim is made that it does.
