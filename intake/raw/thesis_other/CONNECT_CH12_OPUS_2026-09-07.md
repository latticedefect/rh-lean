# CONNECT_CH12 — where the 2026-09-06 chemical/height/bits thread touches Chapter 12

*Opus agent, 2026-09-07. Chapter 12 `12_cosmology_gravity/chapter.md` read whole (2006 lines). Eight new
receipts, `12_cosmology_gravity/sage/23`–`30`, hypotheses written into each header before its run. Nothing
in the chapter, the notes or the write-ups was edited; every correction below is proposed, not applied.*

---

## (0) What was read, with line ranges

**The thread, in the prescribed order.**

| file | lines | what |
|---|---|---|
| `THE_PICTURE_2026-09-06.md` | 1–343 (whole) | §1 the object; §2 the variable and its two axes — *there is no temperature*; §3 the photon at cost-per-flip = entropy-per-flip; §4 the scale of the ladder = the height; §5 the rungs = twists; §6 the fermionic determinant; §7 the sentence; §8 what "done" means; §9a what fell (the flip-orbit reading restored for the lepton determinant; the Ricci-tangent attribution; the theta-height normalisation); §9b what the five chapter reports added |
| `07_mass_spectrum/chapter.md` | 789–1510 | §7.3.1 the golden ladder (incl. the trace-form correction and the two-place heights), §7.3.1b Links 1–14, §7.3.1c the Banach equation in the gas's variables, §7.3.2 the depths |
| `04_substrate/chapter.md` | 4545–4890 | §4.5.2d two-shell states, the real/imaginary chemical-potential dictionary, the Gibbs bias as a regulator, the extremal-Kerr "temperature" caveat; §4.5.3 |
| `04_substrate/chapter.md` | 5759–6500 | §4.6.5 the mode gas is a blackbody + the 2026-09-06 occupation insertion; §4.6.6 Ricci flow, surgery, Bekenstein from the trace split; §4.6.7 Lemmas A/B/L, Theorems C–H, P, the shed law, the cycle-rank criterion, κ* |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | 1–106 (whole, incl. addendum) | the equation, the potential, the chemical conversion, the Ricci response, the wording note ("s is not a temperature") |
| `cell_action_lepton_audit.md` | 1–302 (whole, incl. the Ch10 addendum) | the seven missing items, the Grassmann representation, the Berezin measure, the Wilson-fermion reading |
| `CONNECT_CH04_OPUS_2026-09-06.md` | 115–200 (B1, B2), 329–370 (C(c)), 497–522 (C(g)), 650–692 (E) | the two Ricci tangents; the column-vs-row heat kernel; the Gibbs bias/regulators; the mode gas = the lepton correction; the strongest connection |
| `CHECK_CHEMICAL_HEIGHTS_OPUS_2026-09-06.md` | 271–365 (C-i…C-v), 547–698 (F.1–F.6) | the Ward = Eisenstein identity; the boson/fermion duality; the modular-degree factor κ = deg φ/2 and the choice-free theta-height |
| `02_background_sm_precision/chapter.md` | 911–1030 | chemical potentials and fugacity; the conformal primon gas top-down; the two routes meet at `B_2(167)` |
| receipts (output files, whole) | — | `11_qm/_out/137`, `143`, `170`; `07/_out/77`, `77b`; `04/_out/63`, `67`; and, for the numbers I stand on, `11_qm/_out/92`, `124`, `126`, `162`; `12/_out/20`, `21` |

**Chapter 12, read whole**, `12_cosmology_gravity/chapter.md` 1–2006. Section map with line ranges:

| lines | section |
|---|---|
| 11–37 | 12.0 The question |
| 38–61 | 12.1.1 The top-down cascade |
| 62–238 | 12.1.2 Why gravity is weak — the depth hierarchy (η_B, k_B, the thermal rung −L₈ = −47, the mirror span 214 − 47 = 167) |
| 239–390 | 12.1.3 The factor of 2: three derivations (AHH, Witten c = 24/12, Moore attractor; the "48 three ways"; the attractor-selected discrete sector) |
| 391–554 | 12.1.3b The factor of 2 is the time mirror — Atkin–Lehner as time reversal (the N₊/N₋ tables, Σ N₋ = 24, Σ(N₊ − N₋) = 36, Σ tr(W T₂) = 30) |
| 555–666 | 12.1.4 The gravitational fixed point — BTV 2025 |
| 667–838 | 12.1.5 What gravity IS — the Krein structure of the primon gas |
| 839–924 | 12.1.6 The cosmological bounce — the 7⁻ frustration as ECKS torsion |
| 925–984 | 12.1.7 One Krein sector — the through-line |
| 985–1087 | 12.2 The elastic dual (12.2.1 two moduli; 12.2.2 equivalence principle; 12.2.3 shear/compression; 12.2.4 light deflection) |
| 1088–1271 | 12.3 The cosmological constant (Ω_Λ = 13/19, u_Λ, the 44.5-dex reading, DESI, the entropy-partition budget) |
| 1272–1466 | 12.4.1 Bekenstein 1/4 = 1/σ₁ |
| 1467–1535 | 12.4.1b Gravitational entropy as time-mirror entropy — 24 bits = dim Leech |
| 1536–1621 | 12.4.1c Bekenstein IS the cascade fold count — 1 bit per fold |
| 1622–1639 | 12.4.2 η/s = 1/(4π) |
| 1640–1873 | 12.5.1 Dark matter, neutrinos, Hubble tension (sterile roots, η_B, n_s, BFT) |
| 1874–1907 | 12.6 Forward connection |
| 1908–1929 | 12.7 Summary |
| 1930–2006 | 12.8 Open problems |

---

## (A) The map

Relation column: **ALREADY STATED** / **CONSISTENT** / **CONTRADICTS** / **EXTENDS**.

| # | thread item | Chapter 12 location | quoted sentence | relation | one sentence why | receipt |
|---|---|---|---|---|---|---|
| A1 | bits per fold (Bekenstein 1 bit/fold) vs depth in bits *s* / cost per flip −log u | `12_cosmology_gravity/chapter.md:1569` | "Bekenstein $1/\sigma_1 = 1/4$ is the Boltzmann counting entropy $\log_2(2^{\sigma_1}) = \sigma_1 = 4$ bits, reciprocated per Planck area" | **EXTENDS** | the fold bit is an *address digit* in base 2; the gas's *s* counts in units of log q, and at q = 2 the photon's s = 1 means u = 1/3, not u = 1/2 — the two "ones" are different currencies, and the chapter's own "Boltzmann not Shannon" gets an exact form: σ₁ = 4 bits strictly exceeds the largest Shannon entropy any measure on the 15 cells can carry, log₂15 = 3.906890595608519 bits | 28 (H4, H7) |
| A2 | the flip-cost coordinate x_q(s) = q^s + q^{1−s}, photon at s = 1, u = 1/(q+1) (Ch4 receipt 62 block (2)) | `:1587–1596` §12.4.1c's table "$1/(S+1)$ = the entropy per Planck area at that rung's dimension" | "| $d = 8$ | 8 | $3 = n_c$ | $1/4 = 1/\sigma_1$ | **Bekenstein** |… | $d = 24$ | 24 | $11 = \beta_0$ | $1/12 = 1/Z_A$ | **Connes $\xi_0$** |" | **EXTENDS** | 1/(S_d+1) at S_d = 3, 7, 11 is *identically* the photon's flip cost u = 1/(q+1) of the coordinate at the Hecke place q = S_d, i.e. §4.6.6's Ollivier curvature quantum: Bekenstein 1/4 is the q = 3 (strong) place, 1/8 the q = 7 (gravity) place, 1/12 the q = 11 (β₀) place — not the q = 2 place of B₂(p), where the quantum is 1/3 | 23 (H2) |
| A3 | 47 = L₈ = tr(B⁸|odd) = the trace-form height of rung 4 | `:149–164` | "the *thermal* scales sit one rung *below* the electron, at depth $-L_8 = -47$" | **CONSISTENT** (numbers) + **EXTENDS** (roles) | L₈ = 47 = Tr(φ⁸) = tr(B²ⁿ|odd) verified n = 1..7; but 47 enters η_B as an *exponent* (a depth), while as a *height value* its rung is n = 4 — the trace height **of** rung 47 is L₉₄ = 44140595050111976643 | 24 (H1, H2) |
| A4 | the height is the **trace** form Tr(w x²), not the norm form Tr(w x x̄) (receipt 137 (2)) | `:168` | "the Néron–Tate-type form $\operatorname{Tr}(w\,x\bar x)$ at $w = 1$ (Chapter 7 §7.3.1)" | **CONTRADICTS** | Tr(w x x̄) = N(x)·Tr(w) = (−1)ⁿ Tr(w) at x = φⁿ — it is ±2 at w = 1, never L_{2n}; Chapter 7 §7.3.1 was corrected on 2026-09-06 and Chapter 12 still carries the withdrawn form | 24 (H1) |
| A5 | one-place square φ^{−2n} vs two-place height h₁φ^{2n} + h₂φ^{−2n} | `:62–77` §12.1.2 | "$\alpha_G \propto \varphi^{-214} = (1/\varphi)^{2 n_e}, \qquad \alpha \propto \varphi^{-107}$" | **EXTENDS** | the depth doubling **is** the height's square: mass/mₑ = φⁿ is a single embedding, mass² ↔ h₁φ^{2n} is the matter-place component of the trace form, and gravity couples to mass², so gravity's depth is the height's exponent; the Galois place's φ^{−2n} is the mirror ladder | 25 (H5) |
| A6 | the section-(F) normalisation ambiguity (κ = deg φ/2; the A_f transport factor unverified) | `:62–238`, `:1088–1271` — everywhere α_G, m_Pl, u_Λ appear | "$\alpha_G = \varphi^{-214}\cdot\frac{S^2}{\dim J_3(\mathbb{O})}$" | **CONSISTENT** (immune) | every Chapter 12 coupling is a squared mass *ratio*, so h₁ cancels identically: α_G computes to 1.750738293276880e−45 from all three normalisations of h₁ — no Chapter 12 number depends on thread §F | 25 (H4) |
| A7 | the Krein structure of the primon gas vs the occupation-sign identity (receipt 162) | `:667–838` §12.1.5 | "the 8 positive eigenvalues span the 'particle' sector, the 7 negative eigenvalues span the 'antiparticle/ghost' sector" | **EXTENDS** | on the whole lepton domain u < 1/3 the Bose–Einstein occupation N_a = uλ_a/(1 − uλ_a) has sign(N_a) = sign(λ_a) at all four levels (verified at u = α, 1/x_μ, 1/x_τ), so the Krein-negative sector *is* the negative-occupation sector, and the lepton mass correction is a signed cancellation: +0.0918144634035170 against −0.0804545627751988 at the muon | 27 (H2, extra) |
| A8 | the index across the tower — (8,7), (9,8), (11,12), (15,14) | `:706–714` table; `:759` bullet 2; `:1382` | "The Krein index $n_+ - n_- = 1$ IS the number of time dimensions" (`:759`, unqualified) | **CONTRADICTS** (as stated at `:759`, `:963`) | the chapter's own table 50 lines earlier gives index −1 at 263; the "8 − 7 = 1 time dimension" and the (rank E₈, b) = (8,7) reading are level-167 statements — at 197, 263, 349 the never-condensing counts are 8, 12, 14 | 27 (H1, H6) |
| A9 | the resolvent numbers of §12.1.5 | `:830–836` | "the 8 positive modes contribute $Z_+ - 8 = +0.105$ … they contribute $Z_- - 7 = -0.073$" | **CONSISTENT** | recomputed from the exact charpoly at q = α: Z₊ − 8 = 0.104991795342, Z₋ − 7 = −0.0731258106918, δZ = 0.031865984649873, photon share 70.2381 % | 27 (H3–H5) |
| A10 | the photon condenses where cost per flip = entropy per flip (log 3, the Perron point) | `:851–856` §12.1.6 | "the *first* pole — the onset of condensation — is the photon, $\lambda = 3$, at $q = 1/3 = 1/(q_{\text{phys}}+1)$" | **ALREADY STATED** | this is the thread's §3 in Chapter 12's own words; the row sums are exactly 3 so the topological entropy per flip is log 3 = 1.098612288668110 nats = 1.584962500721156 bits | 28 (H1) |
| A11 | the two Z's — resolvent trace vs product | `:849–851` (product) against `:830` and `:1525` (sum) | "The Hartnoll–Yang primon-gas partition function is $Z(q) = \prod_\lambda 1/(1 - q\lambda)$" | **EXTENDS** | the sum and the product are one object and its logarithmic derivative: Z_res(q) − H = q d/dq log Z_lin(q), verified to 1e−89 at five couplings — and that derivative *is* the lepton mass equation's correction term (receipt 04/67) | 30 (H1) |
| A12 | "there is no temperature" — the cell is extremal, T_H = 0 | `:209` | "a primon flip *is* a unit of energy (Chapter 4); temperature is the flip rate" | **CONTRADICTS** | the thread replaces this with: the exact variable is the **cost per flip**, −log u = n log φ, and the depth in bits s; Ch4 §4.5.2d already carries the caveat, Chapter 12 does not | (terminology; 23, 28) |
| A13 | the Frolov–Thorne parameter is a chemical potential, not a bath | `:298–300` | "its own Kerr/CFT charge per rotation plane is $c_i = \tfrac45 J_i$ with Frolov–Thorne temperature $3\sqrt5/(2\pi)$" | **CONSISTENT**, caveat missing | the arithmetic reproduces (c_i/J_i = 4/5 = σ₁/S = the surgery yield 12/15; c_i = 12 at J_i = 15); the extremal/no-bath caveat of Ch4 §4.5.2d is not carried here, and the thread's registered negative (no Kerr/CFT relation to the lepton depths) is independently re-confirmed | 30 (H3, H4) |
| A14 | §12.4.1b's "partition function … entropy ln Z" | `:1524–1533` | "The partition function of the primon gas at the vacuum coupling $q = \alpha \approx 1/137$ is $Z(q) = 15.032$… The entropy is $\ln Z(\alpha) = 2.710$" | **CONTRADICTS** the naming | 15.032 is Z_res, the resolvent *trace*, which §12.1.5's own 2026-09-04 precision note already says is not a partition function; log Z_lin(α) = 0.030525296479873, not 2.710 | 30 (H2) |
| A15 | Λ: the flow's fixed point κ* = −0.2176131078… (Theorem H, AdS sign) | `:1088–1271` §12.3 | "$\Omega_\Lambda = \frac{13}{19} \approx 0.684$" and "$u_\Lambda = 5.228\times10^{-10}$ J/m³" — both **positive** | **CONTRADICTS in sign**, different objects | the framework's one *computed* cosmological constant is Theorem H's Λ = κ* < 0 on the 12-core; §12.3's Λ is positive; the two are never brought face to face in Chapter 12, and receipt 126 states in terms that "the continuum Λ is not determined by this" | 26 (H1) |
| A16 | the regulators log φ and log(2+√3) (Ch4 §4.5.2d, receipt 63) | §12.3, §12.4.1c | — | **CONSISTENT**, no relation | no algebraic relation joins κ* to Ω_Λ = 13/19, 1/σ₁, log φ or log(2+√3): algdep heights grow from 4.4×10⁴ to 3.1×10⁷ with precision, exactly as the control euler_γ's do | 26 (H4) |
| A17 | Bekenstein 1/σ₁ from the Ricci trace split | `:1310–1340` §12.4.1 route table; §4.6.6 | "$\frac{1}{\sigma_1} = \frac{\operatorname{Tr}(\text{core})}{\operatorname{Tr}(\text{full})} = \frac{1}{4}$" | **CONSISTENT** | diag(B₂(167)) = [1,0,…,0,2,0,1], core {1..10,13,14} carries 1, shed {0,11,12} carries 3 | 28 (H6) |
| A18 | the cascade fold count 15 = 1+2+4+8 = 2^σ₁ − 1 vs the flip-orbit counts π_d | `:1546–1560` | "$1 + 2 + 4 + 8 = 15 = H(167) = 2^{\sigma_1} - 1$" | **CONSISTENT** + a clean negative | π₁ = tr B = σ₁ = 4 exactly (Bowen–Lanford at d = 1); no other π_d is 15 or a cascade shell; and 2^{tr B} − 1 = H holds at 167 alone among the four levels (197: 1 vs 17; 263: 3 vs 23; 349: 7 vs 29) | 23 (H5, H6) |
| A19 | time reversal = Atkin–Lehner = the sheet swap whose odd sector carries the golden pair | `:391–554` §12.1.3b | "**The orbit-a golden pair $\{1/\varphi, -\varphi\}$ is EXACTLY the $W = -1$ sector.**" | **EXTENDS** | verified: charpoly of T₂ on the W = −1 sector is exactly T² + T − 1, W² = I and [W,B] = 0 at all four levels, the photon is W = +1 everywhere; and by Ch7 Link 1 those two eigenvalues are the two *real places* of one a₂ ∈ ℤ[φ] — so the time mirror and the place swap are one involution, and the height's mirror ladder h₂φ^{−2n} is the W = −1 image of the mass ladder h₁φ^{2n} | 29 (H1, H3, H5) |
| A20 | the tower counts feeding §12.3 and §12.4.1b | `:437–447`, `:1478–1490` | "$\sum_p N_-(p) \cdot \ln 2 = 24 \ln 2 = 24$ bits" | **CONSISTENT** | (N₊, N₋) = (13,2), (11,6), (18,5), (18,11); Σ N₊ = 60, Σ N₋ = 24, Σ(N₊−N₋) = 36, Tr(T₂|W=±1) = (5,−1), (3,−2), (4,−2), (8,−5) summing to 20 and −10, Σ tr(W T₂) = 30 — every number in §12.1.3b, §12.3, §12.4.1 reproduces | 29 |
| A21 | the η_B prefactor | `:1717–1721` §12.5.1 | "$\eta_B = \Big[\sigma_1 + \tfrac{n_c}{4Z_A}\Big]\varphi^{-47} = \Big[4 + \tfrac{3}{48}\Big]\varphi^{-47}$" | **EXTENDS** | 65/16 = S·N₊/σ₁² = 5·13/2⁴ exactly, so the prefactor carries the same N₊ = 13 that gives Ω_Λ = 13/19 and dim(F₄)_fund = 26 = 2N₊ — a second reading of the same rational | 24 (H5) |
| A22 | the freeze-out at half the thermal depth | `:1748–1755` §12.5.1 | "the freeze-out *temperature* sits at depth $L_8/2 = 23.5$… The depth $23.5$ is half-integer ($47$ is odd), so this is an *[identification]*, not an integer identity" | **EXTENDS** | in the two-place language the half-rung is *forced and admissible*: the matter-place component h₁φ^{2n} admits any **real** depth (Ch7 Link 4 — the muon sits at 11.0795, the tau at 16.9447), so 23.5 is the one-place value whose square is η_B, and the obstruction is not integrality but that φ^{−47} is not the height of any *lattice* rung (47 odd, N(φ^{−47}) = −1) | 24 (H3, H4) |
| A23 | the α equation at c = 1, z = 137 + Tr[B(zI−B)^{−1}] | §12.1.2, §12.4.1 (144 = 4×36), §12.3 | "$\alpha^{-1}_{\text{backbone}} = N_{B_6} - |\Delta_{\text{orbit-a}}| = 144 - 7 = 137$" (Ch4 §4.6.7, quoted into Ch12's frame) | **CONSISTENT** | the saddle recomputed at 400 bits from the exact charpoly: z* = 137.03186702672552044813747760255, 122 + H(167) = 137 exactly, log₂ z* = 7.0983676235101 bits; no relation joins it to κ* or 13/19 | 25 (H6, H7) |
| A24 | η/s = 1/(4π) | `:1622–1639` §12.4.2 | "the IR fixed point is the KSS-saturated value, not a discrete ratio of Brandt counts" | **no contact** | the thread has no η/s object; recorded so the absence is on the record | — |
| A25 | dark matter / neutrinos | `:1640–1873` §12.5.1 | "$\frac{\Omega_{\text{DM}}}{\Omega_b} = \frac{16}{3}$" | **CONSISTENT**, no contact | the budget closes exactly at 361 = 19² ({247, 96, 18}); the thread touches this only through N₊ = 13 (A20) | 29 (H6) |

---

## (B) Contradictions and errors, each with the exact corrected sentence (additive)

### B1 — §12.1.2 uses the **norm form** where the trace form is meant (`chapter.md:167–168`)

**What is there.** "The Lucas number is now a named object on the golden surface: $L_{2n} = \operatorname{Tr}(\varphi^{2n})$ is the *trace-form* height of the $n$-th rung of the lepton ladder, the Néron–Tate-type form $\operatorname{Tr}(w\,x\bar x)$ at $w = 1$ (Chapter 7 §7.3.1)…"

**The error.** The parenthetical names the **norm** form. $\operatorname{Tr}(w\,x\bar x) = N(x)\operatorname{Tr}(w)$; at $x = \varphi^n$, $N(\varphi^n) = (-1)^n$, so the norm form gives $\pm\operatorname{Tr}(w)$ — at $w = 1$ it is $\pm 2$ for every $n$, never $L_{2n}$. Chapter 7 §7.3.1 and Link 3/3b were corrected on 2026-09-06 (receipt `11_qm_brandt_arithmetic/sage/137` block (2)) to the **trace** form $\hat h(xP) = \operatorname{Tr}(w\,x^2) = \sigma_1(w)\sigma_1(x)^2 + \sigma_2(w)\sigma_2(x)^2$; Chapter 12 still carries the withdrawn form, and the sentence's *own* first clause ($L_{2n} = \operatorname{Tr}(\varphi^{2n})$) is the corrected one, so the sentence contradicts itself. Verified in receipt 24 (H1): $\operatorname{tr}(B^{2n}|_{\rm odd}) = L_{2n} = \operatorname{Tr}(w x^2)|_{w=1,x=\varphi^n}$ agree for $n = 1..7$ (3, 7, 18, 47, 123, 322, 843).

**Corrected sentence proposed** (replacing the clause, additively):

> **The two readings, sharpened by the heights (2026-09-05; receipts 103, 113; notation corrected 2026-09-07, receipt `12_cosmology_gravity/sage/24`).** The Lucas number is now a named object on the golden surface: $L_{2n} = \operatorname{Tr}(\varphi^{2n})$ is the *trace-form* height of the $n$-th rung of the lepton ladder, the Néron–Tate form $\hat h(xP) = \operatorname{Tr}_{\mathbb{Q}(\sqrt5)/\mathbb{Q}}(w\,x^2) = \sigma_1(w)\sigma_1(x)^2 + \sigma_2(w)\sigma_2(x)^2$ at $w = 1$ — each place squaring its *own* embedding (Chapter 7 §7.3.1; the norm form $\operatorname{Tr}(w\,x\bar x) = N(x)\operatorname{Tr}(w)$ gives $\pm\operatorname{Tr}(w)$ at $x = \varphi^n$ and is not a height) — i.e. the sum of the matter-place and antimatter-place components, $\varphi^{2n} + \varphi^{-2n}$.

### B2 — §12.2.1's $G/\alpha$ equation contradicts §12.1.2's own $\alpha_G$ by $27/25$ (`chapter.md:999`)

**What is there.** "$$\frac{G}{\alpha} = \varphi^{-214} \cdot 137 \label{eq:G-over-alpha-12}$$"

**The error.** §12.1.2 forces $\alpha_G = \varphi^{-214}\cdot 25/27$. Then $\alpha_G/\alpha = \varphi^{-214}(25/27)\,\alpha^{-1} = 2.399141713674043\times10^{-43}$, while $\varphi^{-214}\cdot137 = 2.590392378732471\times10^{-43}$: a ratio of $1.079716285189985 = (27/25)(137/137.035999206)$, a **7.97 %** discrepancy. Two chapter equations for the same ratio differ by the prefactor §12.1.2 says is forced. (Receipt 25, H3.)

**Corrected sentence proposed** (additive, appended to the display's paragraph):

> *(Prefactor, 2026-09-07; receipt `12_cosmology_gravity/sage/25`, block H3.)* Written with the prefactor §12.1.2 forces, the stiffness ratio is $\alpha_G/\alpha = \varphi^{-214}\,(S^2/n_c^3)\,\alpha^{-1} = 2.399141713674\times10^{-43}$; the display above quotes the *backbone* integer $137$ and drops $S^2/n_c^3 = 25/27$, so the two chapter expressions differ by $(27/25)(137/\alpha^{-1}) = 1.0797$. The reading — one lattice, two elastic responses, related by a golden-power stiffness ratio at the backbone integer — is unchanged; the number to quote is the first. *[computation]*

### B3 — §12.1.2 calls a framework quantity a temperature (`chapter.md:209`)

**What is there.** "The substrate's quanta are extremal Kerr primons, and a primon flip *is* a unit of energy (Chapter 4); temperature is the flip rate."

**The error.** The cell is extremal: its Hawking temperature is exactly zero (§4.1.9) and there is no bath anywhere in the framework. The 2026-09-06 thread fixes the vocabulary: the exact variable is the **cost per flip**, $-\log u = n\log\varphi$, and its base-2 form the **depth in bits** $s$, with $t = 2^{-s}$, $u = t/(1+2t^2)$, $x = \varphi^n = 2^s + 2^{1-s}$. Ch4 §4.5.2d already carries the caveat verbatim; Chapter 12 does not.

**Corrected sentence proposed** (additive, replacing the clause after the semicolon):

> The substrate's quanta are extremal Kerr primons, and a primon flip *is* a unit of energy (Chapter 4); what plays the role of a temperature here is the **cost per flip**, $-\log u = n\log\varphi$, equivalently the depth in bits $s$ at the place $q$ through $x_q(s) = q^s + q^{1-s}$ — the cell is extremal, its Hawking temperature is exactly zero (§4.1.9), and no bath exists in the framework (Chapter 4 §4.5.2d; `THE_PICTURE_2026-09-06.md` §2). The thermal exponent therefore measures the **IR equilibrium of the conformal primon gas** at that cost per flip…

### B4 — the Krein index is stated unqualified where the chapter's own table gives $-1$ at 263 (`chapter.md:759`, and `:963`)

**What is there.** `:759` — "2. The Krein index $n_+ - n_- = 1$ IS the number of time dimensions — the Lorentzian signature emerges from the eigenvalue count." `:963` — "The single emergent time direction is the residue $8 - 7 = 1$ (§12.1.5)."

**The error.** `:706–714` already tabulates index $+1, +1, -1, +1$ at $167, 197, 263, 349$, and receipt 27 (H1, H6) reconfirms $(8,7), (9,8), (11,12), (15,14)$ from the exact characteristic polynomials. The assembly bullet and the through-line sentence generalise a level-167 statement; the never-condensing count is 8, 12, 14 at the three lepton levels, so "$(8^+, 7^-) = (\operatorname{rank}E_8, b)$" and "$8-7=1$" do not transport.

**Corrected sentence proposed** (additive, at `:759` and echoed at `:963`):

> 2. The Krein index $n_+ - n_- = 1$ IS the number of time dimensions at the **vacuum level** — the Lorentzian signature emerges from the eigenvalue count of $B_2(167)$. *(Scope, 2026-09-07; receipt `12_cosmology_gravity/sage/27`.)* The index is $+1$ at $167, 197, 349$ and $-1$ at $263$ (the table above), and the negative-mode count is $7, 8, 12, 14$ up the tower, so the identification $(8^+, 7^-) = (\operatorname{rank}E_8,\, b)$ and the residue $8 - 7 = 1$ are statements about the vacuum level; what transports is the *sign law* — on the whole lepton domain $u < 1/3$ the Bose–Einstein occupation obeys $\operatorname{sign}N_a = \operatorname{sign}\lambda_a$ at every level, so the Krein-negative sector is the negative-occupation sector everywhere (receipt `11_qm_brandt_arithmetic/sage/162`).

### B5 — §12.4.1b calls the resolvent trace a partition function and its log an entropy (`chapter.md:1524–1533`)

**What is there.** "The partition function of the primon gas at the vacuum coupling $q = \alpha \approx 1/137$ is $Z(q) = 15.032$ (Sage-verified). The entropy is $\ln Z(\alpha) = 2.710$, compared to $\ln H(167) = \ln 15 = 2.708$ at $q = 0$."

**The error.** $15.032$ is $Z_{\rm res}(q) = \sum_\lambda 1/(1-q\lambda) = \operatorname{Tr}(I-qB)^{-1}$ — the resolvent trace. §12.1.5's own 2026-09-04 precision note (`:816–830`) already states, for the same object, that it "is **not** Hartnoll-Yang's partition function"; the correction was not carried into §12.4.1b. The product $Z_{\rm lin}(q) = \prod_\lambda(1-q\lambda)^{-1} = 1/\det(I-qB)$ *is* a partition function (the walk generating function, the thread's $Z_{\rm lin}$), and $\log Z_{\rm lin}(\alpha) = 0.030525296479873$, not 2.710. The two are related by one exact identity (receipt 30, H1): $Z_{\rm res}(q) - H = q\,\partial_q\log Z_{\rm lin}(q)$, verified to $10^{-89}$ at five couplings.

**Corrected sentence proposed** (additive, appended to that paragraph):

> *(Which $Z$, 2026-09-07; receipt `12_cosmology_gravity/sage/30`, blocks H1–H2.)* The $15.032$ here is the **resolvent trace** $Z_{\rm res}(q) = \operatorname{Tr}(I-qB)^{-1} = \sum_\lambda(1-q\lambda)^{-1}$, the object §12.1.5's precision note names; $\ln Z_{\rm res}(\alpha) = 2.7101723467341$ against $\ln 15 = 2.7080502011022$. The **product** $Z_{\rm lin}(q) = \prod_\lambda(1-q\lambda)^{-1} = 1/\det(I-qB)$ that §12.1.6 writes is the level's walk generating function, with $\log Z_{\rm lin}(\alpha) = 0.030525296479873$, and the two are one object and its logarithmic derivative: $Z_{\rm res}(q) - H = q\,\partial_q\log Z_{\rm lin}(q)$, exactly (verified to $10^{-89}$ at $q = \alpha, 1/137, 1/10$ and at both lepton roots). That derivative is the total Bose–Einstein occupation of §4.6.5 and the correction term of the lepton mass fixed point (Chapter 7 §7.3.1c; receipt `04_substrate/sage/67`). So $\delta Z = 0.0318659846$ is an *occupation*, not an entropy, and it is the same occupation the muon and tau equations evaluate at their own cost per flip. *[theorem for the identity; computation for the values]*

### B6 — §12.3 does not meet Chapter 4 Theorem H's Λ (`chapter.md:1088–1271`)

**What is there.** §12.3 gives $\Omega_\Lambda = 13/19$ and $u_\Lambda = 5.228\times10^{-10}$ J/m³, both positive, and reads the $10^{-120}$ problem as a compression depth; it never mentions the one Λ the framework actually computes.

**The gap.** Ch4 §4.6.7 Theorem H: the normalised Ollivier–Ricci flow's fixed point is a discrete Einstein weighting with a single constant curvature $\Lambda = \kappa^* = -0.217613107814716235233196101520432217246489979$ — **negative**, the AdS sign. Receipt 26 (H1) records the sign clash and the scopes; receipt 126 already says "the continuum Λ is *not* determined by this". Receipt 26 (H4) adds: no algebraic relation joins $\kappa^*$ to $13/19$, $1/\sigma_1$, $\log\varphi$ or $\log(2+\sqrt3)$ within $\kappa^*$'s 45 known digits — heights grow $4.4\times10^4 \to 3.1\times10^7$ with precision, matching the euler-γ control.

**Sentence proposed** (additive, a new paragraph at the end of §12.3): see (D3).

### B7 — the Frolov–Thorne parameter is quoted without the extremal caveat (`chapter.md:298–300`)

**What is there.** "…its own Kerr/CFT charge per rotation plane is $c_i = \tfrac45 J_i$ with Frolov–Thorne temperature $3\sqrt5/(2\pi)$ — Chapter 4 §4.1.4, receipt 114".

**The gap.** Ch4 §4.5.2d states it plainly: "the cell is extremal, its Hawking temperature is exactly zero (§4.1.9), and the Frolov–Thorne $T_i$ of §4.1.4d is a near-horizon Boltzmann parameter, not a bath." Chapter 12 quotes the number without it. Receipt 30 (H3) also re-confirms, by an independent route, the thread's registered negative: $2\pi T_i = 3\sqrt5 = 6.708203932499369$ against $s_\mu - 1 = 6.6918035953880$ (a 0.245 % near-miss) and $1/T_i = 0.9366419641387635$ against $2\log\varphi = 0.96242365011921$ (a 2.68 % near-miss); neither difference is algebraic of small height at degree ≤ 4.

**Corrected sentence proposed** (additive, inside the existing parenthesis):

> …and its own Kerr/CFT charge per rotation plane is $c_i = \tfrac45 J_i$ with Frolov–Thorne parameter $2\pi T_i = n_c\sqrt S = 3\sqrt5$ — a near-horizon Boltzmann parameter of the extremal throat, **not** a bath temperature: the cell's Hawking temperature is exactly zero (§4.1.9, Ch4 §4.5.2d) — Chapter 4 §4.1.4, receipt 114.

---

## (C) The tests

Every hypothesis was written into the receipt header before its run. Receipts: `12_cosmology_gravity/sage/23`–`30`, outputs in `12_cosmology_gravity/sage/_out/*.{txt,json}`. Spectra throughout come from `charpoly().roots(AA)` — exact algebraic numbers coerced into `RealField(220)`–`RealField(400)` — never from iterating on double-precision eigenvalues.

### (a) Bits per fold vs bits per flip — receipt 23

**Hypotheses (before the run).** H1 the change-of-variables identity $s + \log_2(1+2^{1-2s}) = n\log\varphi/\log 2$ holds at both roots. H2 §12.4.1c's per-rung coefficient $1/(S_d+1)$ equals the photon's flip cost $1/(q+1)$ at $q = S_d$ — predicted exact. H3 the muon's and tau's excess over $\log 3$ is not a framework number — predicted NO RELATION. H4 $s_\tau - s_\mu = 4.0719$ is not $\sigma_1$ and $n_\tau - n_\mu = 5.865$ is not $Z_B$ — predicted near-misses. H5 $\pi_1 = \sigma_1$ and no $\pi_d$ is 15 or a cascade shell. H6 $2^{\operatorname{tr}B} - 1 = H$ at 167 alone.

**Numbers.**
- H1: muon $n^* = 11.079525650466535666$, $x = 206.768282708467180$, $s = 7.6918035953881752078$, $n\log\varphi/\log2 = 7.6918710896993976337$, identity residual $3.93\times10^{-90}$; tau $n^* = 16.944701601623344511$, $s = 11.763721827173525627$, bits $= 11.763722065810776602$, residual $7.85\times10^{-90}$. **HOLDS.**
- H2: $d=8$, $S=3$: $1/(S+1) = 1/4$, $x_q(1) = q+1 = 4$, $u = 0.250000000000$ — equal. $d=16$, $S=7$: $1/8 = 0.125$ — equal. $d=24$, $S=11$: $1/12 = 0.0833333333333$ — equal. Entropy per flip $\log_2(q+1)$ at those places: 2, 3, 3.58496250072 bits; Deligne edges 1.79248125036, 2.40367746103, 2.72971580932. At the isogeny graph's own place $q = 2$ the photon's flip cost is $1/3$, **not** $1/4$. **HOLDS**, and it is new: Bekenstein's 1/4 is the $q = 3$ place.
- H3: muon excess over $\log 3$ = 4.23298647039 nats = 6.10690858898 bits; tau 7.05537849414 nats = 10.1787595651 bits. algdep degree ≤ 4 at 120 and 400 bits: heights $1.5\times10^7 \to 1.3\times10^{24}$ (muon), $3.6\times10^7 \to 1.6\times10^{24}$ (tau), polynomials differ; control $\pi/e$ behaves identically. **NO RELATION FOUND.**
- H4: $s_\tau - s_\mu = 4.07191823178535$ (excess 0.0719 over $\sigma_1$); $n_\tau - n_\mu = 5.86517595115681$ (deficit 0.1348 from $Z_B$); bits$_\mu$ + bits$_\tau$ = 19.4555931555102 (against 19 = $H+\sigma_1$, and 4.544 short of 24). **HOLDS as near-misses; none exact.**
- H5: $\operatorname{tr}(B^k)$, $k\le13$ = 4, 50, 34, 278, 284, 1844, 2440, 13342, 21454, 101710, 190513, 804644, 1697726; $\pi_d$ = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881; $\pi_1 = 4 = \sigma_1$; no $\pi_d = 15$; the only cascade shell among them is the 4 of $\pi_1$ itself. **HOLDS.**
- H6: 167: $H = 15$, $\operatorname{tr}B = 4$, $2^4-1 = 15$ ✓; 197: 17 vs 1; 263: 23 vs 3; 349: 29 vs 7. **HOLDS at 167 alone.**

**Verdict: HOLDS (H1, H2, H4, H5, H6); NO RELATION FOUND (H3).** *[theorem for H1, H2, H5's $\pi_1$; computation for the rest]*

### (b) η_B and the trace height — receipt 24

**Hypotheses.** H1 $L_8 = 47 = \operatorname{Tr}(\varphi^8) = \operatorname{tr}(B^8|_{\rm odd})$ = the trace-form height of rung 4. H2 the 47 of $\eta_B$ is a **depth**, not a height value. H3 $\varphi^{-47}$ is not the height of a lattice rung (47 odd). H4 the height reading forces the half-rung $-23.5$, which is §12.5.1's freeze-out depth. H5 $65/16 = S N_+/\sigma_1^2$. H6 the numbers.

**Numbers.**
- H1: $W = T_{167}$ has $W^2 = I$, $[W,B] = 0$, odd projector of rank 2; $\operatorname{tr}(B^{2n}|_{\rm odd}) = L_{2n} = \operatorname{Tr}(w x^2)|_{w=1}$ = 3, 7, 18, 47, 123, 322, 843 for $n=1..7$, all three columns equal. **HOLDS.**
- H2: the rung whose trace height is 47 is $n = 4$; the trace height *of* rung 47 is $L_{94} = 44140595050111976643$, a factor $9.39\times10^{17}$ larger. The chapter's derivation uses 47 as a **depth** (an RG/φ-shell count, one fold per unit); the height reading supplies the integer's second role. **HOLDS** — the two roles are distinct, and reading one as the other is identification-grade.
- H3 (**a draft error of mine, corrected in the receipt before it reached this report**): a first draft claimed $\operatorname{Tr}(\varphi^{-47})$ is irrational. It is not — the field trace of any element of $\mathbb{Z}[\varphi]$ is rational, and $\operatorname{Tr}(\varphi^{-47}) = \varphi^{-47} - \varphi^{47} = -L_{47} = -6643838879$ exactly. The correct statement, verified: the **height form** is $x\mapsto\operatorname{Tr}(w x^2)$, whose values at $w=1$ on $x = \varphi^n$ are the **even-index** Lucas numbers; 47 is odd, so $\varphi^{-47} = \varphi^{2n}$ only at $n = -23.5$, not a lattice rung, and $N(\varphi^{-47}) = -1$. (The nearby irrational is $\sqrt5F_{47} = \varphi^{47}+\varphi^{-47} = 6.643838879000000000301031\times10^9$, which agrees with $L_{47}$ to nineteen digits — the trap that produced the draft error; the two differ by $2\varphi^{-47} = 3.01\times10^{-10}$.) **HOLDS in the corrected form.**
- H4: $\sqrt{65/16} = 2.01556443707464$; $\sqrt{\eta_B} = (\sqrt{65}/4)\varphi^{-23.5} = 2.47278946110144\times10^{-5}$. §12.5.1's own half-depth 23.5 is the one-place value whose square is $\eta_B$; real depths are admitted at the matter place (Ch7 Link 4: the muon at 11.0795, the tau at 16.9447). **HOLDS.**
- H5: $4 + 3/48 = 65/16 = 5\cdot13/16 = S\,N_+/\sigma_1^2$, exact. **HOLDS.**
- H6: $\varphi^{-47} = 1.505153900045384\times10^{-10}$; $\eta_B = 6.11468771893\times10^{-10}$ ($-0.0868$ % from Planck's $6.12\times10^{-10}$); bare $\sigma_1\varphi^{-47} = 6.02061560018\times10^{-10}$ ($-1.62$ %); $k_B = 8.59618188674\times10^{-5}$ eV/K ($-0.2455$ % from CODATA). **HOLDS.**
- Extra: $47\log\varphi = 22.6169557778$ nats $= 32.6293699406$ bits; gravity's $214\log\varphi = 148.567769517$ bits; $167\log\varphi = 115.938399576$ bits (the mirror span in the flip-cost currency).

**Verdict: HOLDS throughout, with the roles of 47 separated.** The chapter's derivation of $\eta_B$ uses 47 as a **depth**; the height reading of §12.1.2 is a second role for the same integer, identification-grade. *[theorem for the trace-form algebra; computation for the values]*

### (c) G/α = φ^{−214}·137 and the one-place square — receipt 25

**Hypotheses.** H1 $\alpha_G$ to ~0.06 %. H2 $m_{\rm Pl}$ to ~0.03 %. H3 §12.2.1's equation differs from §12.1.2's by 27/25 — predicted a contradiction. H4 $h_1$ cancels — predicted exact. H5 the depth doubling is the height's square. H6 the α saddle. H7 no relation among 137.036, κ*, 13/19, the regulators.

**Numbers.**
- H1: $\varphi^{-214} = 1.890797356739030\times10^{-45}$; framework $\alpha_G = 1.750738293276880\times10^{-45}$; measured $Gm_e^2/\hbar c = 1.751809395094895\times10^{-45}$ (CODATA 2018); offset $-0.0611426$ %. **HOLDS.**
- H2: CODATA $m_{\rm Pl} = 1.22089012821\times10^{19}$ GeV; $m_e\varphi^{107}\sqrt{27/25} = 1.22126354310\times10^{19}$ GeV; offset $+0.0305855$ %. The Planck mass's exact rung is $n_{\rm Pl} = 107.0793303712041$, and $\tfrac12\log_\varphi(27/25) = 0.079965867$ — the prefactor **is** the residual 0.0799 of a rung. **HOLDS.**
- H3: $\alpha_G/\alpha = 2.399141713674043\times10^{-43}$ vs $\varphi^{-214}\cdot137 = 2.590392378732471\times10^{-43}$; ratio $1.079716285189985 = (27/25)(137/137.035999206)$; discrepancy 7.97 %. **CONTRADICTS** — see B2.
- H4: with $h_1 \in \{0.176895449810,\ 0.088447724905,\ 0.353790899621\}$ (the three normalisations of thread §F), $\alpha_G = [h_1\varphi^0]/[h_1\varphi^{214}]\cdot(25/27) = 1.750738293276880\times10^{-45}$ identically in all three. The two-place height at $n = 107$: matter place $h_1\varphi^{214} = 9.355600650673816\times10^{43}$, Galois place $h_2\varphi^{-214} = 2.668438717346181\times10^{-46}$, their ratio $2.85\times10^{-90}$ — the matter place carries the full height to 90 digits. **HOLDS.**
- H5: $2n_e = 214$ is the height exponent $2n$ at $n = n_e$; $\log_\varphi(m_{\rm Pl}/m_e)^2 = 214.1586607424081$. **HOLDS as an identity of the forms.**
- H6: bare-122 saddle $z^* = 137.03186702672552044813747760255$ (400 bits, exact charpoly); $z^* = 137 + \operatorname{Tr}[B(z^*I-B)^{-1}]$ verified to the last printed digit; $122 + H(167) = 137$; $\log_2 z^* = 7.0983676235101$ bits; offset from CODATA $-30.15$ ppm. **HOLDS** (reproduces Ch10's value).
- H7: algdep degree ≤ 6 at 120 and 360 bits on $z^*$, $\log_2 z^*$ and on κ*-derived quantities — polynomials differ at the two precisions in every case, control euler-γ identical. **NO RELATION FOUND.** (κ*'s own tests are redone at its true precision in receipt 26; the 360-bit run here exceeds κ*'s 45 known digits and is not evidence either way.)

**Verdict: HOLDS (H1, H2, H4, H5, H6); CONTRADICTS (H3); NO RELATION FOUND (H7).**

### (d) The cosmological constant — receipt 26

**Hypotheses.** H1 §12.3's Λ is positive, Theorem H's is negative, and they are different objects. H2 $u_\Lambda$ reproduces. H3 the $\varphi^{-213}$ alternative reproduces. H4 no relation for κ*. H5 the 44.5-dex identity. H6 the tower's Einstein constants.

**Numbers.**
- H1: $\Omega_\Lambda = 13/19 = 0.684210526316 > 0$; $\kappa^* = -0.217613107814716235233196101520 < 0$. Signs opposite. Scope: κ* is a curvature of the 12-vertex **core** of $B_2(167)$ under the edge-weight flow; $\Omega_\Lambda$ is the 3+1 vacuum-energy fraction; receipt 126 says in terms that the continuum Λ is not determined by the flow. **HOLDS — recorded as a gap, not as a defeat of either statement.**
- H2: $a = \hbar c\pi/m_p = 0.660704927496$ fm, $m_p/\pi = 298.661281592$ MeV, $u_\Lambda = 5.22829900673\times10^{-10}$ J/m³, offset $-0.4323$ % from Planck's $5.251\times10^{-10}$. **HOLDS.**
- H3: $\varphi^{-213}$ reading gives $5.07573929774\times10^{-10}$ J/m³, offset $-3.338$ %. **HOLDS.**
- H4: algdep degree ≤ 6 at 100 and 140 bits (inside κ*'s 45 digits) on κ*, κ*+13/19, κ*·19/13, κ*/log φ, κ*/log(2+√3), 4κ*, 1/κ*, exp(κ*): every polynomial changes between the two precisions, heights $5\times10^3 \to 2\times10^5$–$10^6$; controls euler-γ/7 and ζ(3)/5 behave identically. lindep against [1, log φ, log(2+√3), log 2, log 3]: coefficient height $4.4\times10^4$ at 100 bits → $3.1\times10^7$ at 140 bits, residual $2.3\times10^{-26} \to 9.6\times10^{-36}$; the euler-γ control gives $6.3\times10^4 \to 3.5\times10^7$. **NO RELATION FOUND.** *(A first draft of this lindep used a basis containing 1, 13/19 and 1/4 together — three rationally dependent entries — and returned a residual-zero "relation" not involving κ* at all. Corrected in the receipt before any verdict was drawn.)*
- H5: $214\log_{10}\varphi = 44.7233550135$, $\log_{10}(5/3) = 0.221848749616$, difference $44.5015062639$ orders. **HOLDS.**
- H6: κ*(107) $= -0.125000$ (exactly $-1/8$ at the 6 digits recorded), κ*(167) $= -0.217613$, κ*(197) $= -0.314247$ (vs $-\pi/10 = -0.3141592654$, a $8.8\times10^{-5}$ near-miss), κ*(263) $= -0.379160$, κ*(349) $= -0.412224$, κ*(383) $= -0.408248$ (vs $-1/\sqrt6 = -0.40824829$, agreeing to $2.9\times10^{-7}$), κ*(397) $= -0.500000$. **Observations at 6-digit resolution; no law.**

**Verdict: HOLDS (H1, H2, H3, H5); NO RELATION FOUND (H4); observations only (H6).**

### (e) The Krein structure vs the occupation-sign identity — receipt 27

**Hypotheses.** H1 the inertia/index/product table. H2 sign N_a = sign λ_a on the lepton domain at all four levels. H3–H5 §12.1.5's and §12.4.1b's resolvent numbers. H6 whether the 8/7 count transports. H7 §12.1.6's seven-mode table.

**Numbers.**
- H1: $(n_+, n_-, n_0)$ = (8,7,0), (9,8,0), (11,12,0), (15,14,0) at 167, 197, 263, 349; indices $+1,+1,-1,+1$; products 56, 72, 132, 210; sum **470** = $2\cdot5\cdot47$ exactly. **HOLDS** — the chapter's tables at `:706` and `:1370` reproduce, thermal prime included.
- H2: at $u \in \{\alpha,\ 1/x_\mu,\ 1/x_\tau\}$ and $p \in \{167,197,263,349\}$ — twelve cases — every factor $1-u\lambda_a > 0$ and $\operatorname{sign}N_a = \operatorname{sign}\lambda_a$ for every mode. Mechanism: $N_a = u\lambda_a/(1-u\lambda_a)$ with $u>0$ and $1-u\lambda_a>0$ for $u<1/3$ — a two-line theorem. **HOLDS.**
- H3–H5: $Z_{\rm res}(\alpha) = 15.031865984650$; $\delta Z = 0.031865984649873$; $\ln Z = 2.71017234673$ vs $\ln 15 = 2.70805020110$; $Z_+ - 8 = 0.104991795342$ (chapter +0.105); $Z_- - 7 = -0.0731258106918$ (chapter −0.073); photon occupation $3\alpha/(1-3\alpha) = 0.0223820467469$, share of $\delta Z$ = **70.2381 %** (chapter "70 %"); at $u = 1/137$ exactly, $\delta Z = 0.0318750654043814$ (receipt 04/67's number). **All four HOLD.**
- H6: condensing/never-condensing counts 8/7, 9/8, 11/12, 15/14 — $b = 7$ only at 167, $\operatorname{rank}E_8 = 8$ only at 167. **HOLDS** — the through-line is level-167-scoped (see B4).
- H7: the seven negatives $-2.54892, -2.43035, -1.61803, -1.32632, -1.18929, -0.977398, -0.0682496$; $1/(1+q|\lambda|)$ at $q = 1/3$ = 0.5406, 0.5525, 0.6496, 0.6934, 0.7161, 0.7543, 0.9778 — all below 1; $-\varphi$ is among them. **HOLDS.**
- Extra (new): at the muon root the gas term splits by Krein sign as $+0.0918144634035170$ (11 modes) against $-0.0804545627751988$ (12 modes), ratio 1.14119647459, difference $\times c$ = $0.002621515529611899 = n^*-b-\delta$; at the tau, $+0.00677041042003282$ against $-0.00590029301414696$, ratio 1.14747020255, giving $0.0006242146607442105$. **The lepton mass correction is a Krein-signed cancellation** — the positive-signature modes push the depth up, the ghost modes pull it down, and the residue is the mass's precision digits.

**Verdict: HOLDS throughout; the chapter's "one Krein sector" through-line survives as a level-167 statement, and gains a tower-wide replacement (the sign law) that does transport.**

### (f) Bekenstein as entropy per fold vs entropy per flip — receipt 28

**Hypotheses.** H1 topological entropy per flip $=\log 3$. H2 $\pi \propto 1/w$ is stationary and equals $(3,6,\dots,6,2,6,6,6)/83$. H3 the measure-theoretic entropy rate is strictly below $\log 3$. H4 $H(\pi) < \log_2 15 < \sigma_1$. H5 $H(4/7,3/7) = 0.985$ bits. H6 the trace split. H7 the two currencies do not meet.

**Numbers.**
- H1: all row sums of $B_2(167)$ equal 3; topological entropy per flip $=\log 3 = 1.098612288668110$ nats $= 1.584962500721156$ bits. **HOLDS.**
- H2: the Brandt weights recovered from "$B\operatorname{diag}(w)$ symmetric" are $w = [2,1,\dots,1,3,1,1,1]$; $\pi = (3,6,6,6,6,6,6,6,6,6,6,2,6,6,6)/83$ exactly, and $\pi P = \pi$ verified in $\mathbb{Q}$. **HOLDS** (receipt 04/64's measure, independently rebuilt).
- H3: entropy rate $h = \sum_i\pi_i H(P_{i\cdot}) = 1.022032678298280$ nats $= 1.474481476607393$ bits; deficit from $\log 3$ is $0.0765796103698$ nats $= 0.110481024114$ bits. The deficit comes from the three vertices whose rows are not uniform over three distinct targets: vertex 0 ([(0,1),(1,2)]), vertex 11 ([(2,3)]), vertex 12 ([(9,1),(12,2)]). **HOLDS** — "the graph's entropy per flip $\log 3$" is the **topological** entropy (the Perron point where the photon sits); the walk's own entropy rate is strictly smaller, and the two must not be conflated.
- H4: $H(\pi) = 2.678607236388013$ nats $= 3.864413376426278$ bits; $\log_2 15 = 3.906890595608519$ bits; $\sigma_1 = 4$ bits. Ordering $H(\pi) < \log_2 15 < \sigma_1$ verified; gaps $0.0931094043915$ and $0.135586623574$ bits. **HOLDS** — this is the exact form of §12.4.1c's "Boltzmann, not Shannon": the address size strictly exceeds the largest Shannon entropy any measure on the 15 cells can carry.
- H5: $H(4/7,3/7) = 0.98522813603425$ bits. **HOLDS.**
- H6: diag $=[1,0,\dots,0,2,0,1]$; $\operatorname{Tr}(\text{core}) = 1$, $\operatorname{Tr}(\text{shed}) = 3$, ratio $1/4$. **HOLDS.**
- H7: $\log 2 = 0.6931471805599453$ nats (one fold bit) vs $\log 3 = 1.098612288668110$ nats (the photon's flip cost); $\log_2 3 = 1.584962500721156$ irrational. The photon's depth parameter is $s = 1$ at **every** place, which is the numeral 1 of "one bit per fold" in a different unit. **NO RELATION** — recorded so the two "ones" are not conflated.

**Verdict: HOLDS (H1–H6); NO RELATION FOUND (H7), recorded deliberately.**

### (g) Extra 1 — the time-mirror counts that the energy budget rests on — receipt 29

**Hypotheses.** H1 $W^2 = I$, $[W,B] = 0$. H2 the $(N_+,N_-)$ table and its sums. H3 the $W=-1$ sector is the golden pair; the photon is $W=+1$ everywhere. H4 the trace splits. H5 the time mirror is the place swap. H6 the budget arithmetic.

**Numbers.** $W^2 = I$ and $[W,B]=0$ at all four levels. $(N_+,N_-)$ = (13,2), (11,6), (18,5), (18,11); $\sum N_+ = 60$, $\sum N_- = 24$; per-level $N_+-N_-$ = 11, 5, 13, 7 summing to **36**; $\operatorname{Tr}(T_2|_{W=+1})$ = 5, 3, 4, 8 (sum 20), $\operatorname{Tr}(T_2|_{W=-1})$ = −1, −2, −2, −5 (sum −10), each pair summing to $\sigma_1(p)$; $\operatorname{tr}(WT_2)$ = 6, 5, 6, 13, sum **30**. The charpoly of $T_2$ on the $W=-1$ sector at 167 is exactly $x^2+x-1$, roots $1/\varphi = 0.618033988749895$ and $-\varphi = -1.61803398874989$; the $W=+1$ sector has degree 13 and $(T-3)$ divides it; $B\mathbf1 = 3\mathbf1$ and $W\mathbf1 = +\mathbf1$ at all four levels. Budget: $13/19 + 96/361 + 18/361 = 1$ exactly, numerators $\{247, 96, 18\}$, $\Omega_{\rm DM}/\Omega_b = 16/3$.

**Verdict: HOLDS — every count in §12.1.3b, §12.3 and §12.4.1 reproduces from the matrices.** And the reading that extends: by Ch7 Link 1 the two $W=-1$ eigenvalues are the two **real places** of one Hecke eigenvalue $a_2\in\mathbb{Z}[\varphi]$, so the Atkin–Lehner time mirror and the swap of the two real places of $\mathbb{Q}(\sqrt5)$ are one involution, and the height's mirror ladder $h_2\varphi^{-2n}$ is the $W=-1$ image of the mass ladder $h_1\varphi^{2n}$. *[theorem for the algebra; identification for the reading]*

### (g) Extra 2 — the two partition functions and the Kerr/CFT parameter — receipt 30

**Hypotheses.** H1 $Z_{\rm res}-H = q\partial_q\log Z_{\rm lin}$. H2 which log is §12.4.1b's 2.710. H3 the Frolov–Thorne parameter against the depths. H4 the Kerr/CFT closed forms.

**Numbers.**
- H1: at $q = \alpha$, $1/137$, $1/10$, $1/x_\mu$, $1/x_\tau$ the identity holds with residuals $8.1\times10^{-90}$, $1.4\times10^{-89}$, $1.5\times10^{-90}$, $8.3\times10^{-91}$, $2.8\times10^{-90}$. $Z_{\rm lin}$ at those points: 1.0309959702877, 1.0310046033188, 1.9527016234263, 1.0201313562415, 1.0011530736855. **HOLDS.**
- H2: $\log Z_{\rm res}(\alpha) = 2.7101723467341$ (the chapter's 2.710); $\log Z_{\rm lin}(\alpha) = 0.030525296479873$; they differ by 2.67964705025. **CONTRADICTS the naming** — see B5.
- H3: $2\pi T_i = 3\sqrt5 = 6.708203932499369$, $T_i = 1.067643815125766$, $1/T_i = 0.9366419641387635$; $s_\mu - 1 = 6.6918035953880$ (difference $+0.016400337$, ratio 1.00245080969); $2\log\varphi = 0.96242365011921$ (difference $-0.025781686$, ratio 0.973211707778). algdep degree ≤ 4 on both differences: heights $2.7\times10^5 \to 2.2\times10^{11}$ and $2.3\times10^5 \to 1.6\times10^{11}$, polynomials differ. **NO RELATION FOUND** — an independent re-confirmation of the thread's registered negative.
- H4: $c_i = Z_AJ_i/(n_cS)$ gives $c_i/J_i = 4/5 = \sigma_1/S = 12/15$ (the surgery yield) at every $J_i$; $c_i = 12$ at $J_i = 15$; $S_{\rm BH} = 2\pi J_i/\sqrt5$ = 2.80992589242, 14.0496294621, 42.1488883862 at $J_i$ = 1, 5, 15. **HOLDS as arithmetic**; $J_i = 15$ stays identification-grade.

---

## (D) Proposed insertions (exact text, NOT applied)

### D1 — into §12.4.1c, immediately after the $1/(S+1)$ table (after line 1596)

> **The per-rung coefficient is the photon's flip cost (2026-09-07; receipt `12_cosmology_gravity/sage/23`, block H2).** In the flip-cost coordinate of Chapter 7 §7.3.1c, $x_q(s) = q^s + q^{1-s}$ with hopping strength $u = 1/x_q$, the photon sits at $s = 1$, where $x_q(1) = q+1$ is the Perron eigenvalue and the graph degree, so $u_\gamma = 1/(q+1)$ — which is also the Ollivier curvature quantum of the $(q+1)$-regular graph (Chapter 4 §4.6.6, receipt `04_substrate/sage/62` block (2)). The table's coefficient $1/(S_d+1)$ is that number at the Hecke place $q = S_d$: $1/4$ at $q = n_c = 3$, $1/8$ at $q = b = 7$, $1/12$ at $q = \beta_0 = 11$, exactly. So the entropy per Planck area at each cascade rung is the *photon's cost per flip at that rung's place*, and the entropy per flip there is $\log_2(q+1) = 2$, $3$, $3.585$ bits with Deligne edge $\log_2(2\sqrt q) = 1.792$, $2.404$, $2.730$ bits. One consequence to state plainly: the Bekenstein $1/4$ is the coefficient at the **strong** place $q = 3$, not at the electromagnetic place $q = 2$ of $B_2(p)$ itself, where the photon's flip cost is $1/3$. *[theorem for the identity of the two formulae; identification for reading $S_d$ as a Hecke place]*

### D2 — into §12.4.1c, after "Bekenstein is Boltzmann, not Shannon" (after line 1580)

> **How far the address size exceeds any Shannon entropy (2026-09-07; receipt `12_cosmology_gravity/sage/28`, blocks H1, H3, H4).** The statement can be made quantitative on the vacuum graph itself. The topological entropy per flip is $\log 3 = 1.584962500721156$ bits (every row sum is 3), and that is where the photon sits: its cost per flip equals the graph's entropy per flip. The walk's *measure-theoretic* entropy rate, taken against the reversible stationary measure $\pi \propto 1/w = (3,6,\ldots,6,2,6,6,6)/83$ of §4.6.6's precision note, is strictly smaller, $1.022032678298280$ nats $= 1.474481476607393$ bits — a deficit of $0.110481024114$ bits carried entirely by the three vertices whose rows are not uniform over three distinct targets ($0$, $11$, $12$: the two automorphism cells and the $j=1728$ cell). And the Shannon entropy of $\pi$ itself is $3.864413376426278$ bits, below the uniform maximum $\log_2 H(167) = 3.906890595608519$ bits, which is in turn below the Boltzmann address size $\sigma_1 = 4$ bits. So $H(\pi) < \log_2 15 < \sigma_1$: **the fold address is one tenth of a bit larger than the largest Shannon entropy any measure on the fifteen cells can carry**, which is the precise sense in which the Bekenstein coefficient counts addresses rather than measuring a distribution. *[computation]*

### D3 — into §12.3, as a new paragraph at the end of the section (after line 1271)

> **The one Λ the framework computes has the other sign, and it is a different object (2026-09-07; receipt `12_cosmology_gravity/sage/26`, block H1).** Chapter 4 §4.6.7 Theorem H proves that the fixed points of the normalised Ollivier–Ricci flow are exactly the constant-curvature ("Einstein") weightings — the discrete form of $\mathrm{Ric} = \Lambda g$ — and computes the vacuum cell's: $\Lambda = \kappa^* = -0.217613107814716235233196101520432217246489979$, negative, the anti-de Sitter sign of the near-horizon throat the attractor flow ends on, with $-0.3142$, $-0.3792$, $-0.4122$ at $197$, $263$, $349$ and no law across the tower (receipt `11_qm_brandt_arithmetic/sage/126`). That Λ is a curvature of the twelve-vertex **core** of $B_2(167)$ — the cell's internal geometry — and receipt 126 states in terms that it does not determine a continuum Λ; the $\Omega_\Lambda = 13/19$ and $u_\Lambda > 0$ of this section are the 3+1 vacuum energy. The two are not in competition and they are not the same quantity, and the framework does not presently derive the second from the first. No algebraic relation joins $\kappa^*$ to $13/19$, to $1/\sigma_1$, or to the regulators $\log\varphi$ and $\log(2+\sqrt3)$: within $\kappa^*$'s forty-five known digits, `algdep` at degree $\le 6$ and `lindep` against $[1, \log\varphi, \log(2+\sqrt3), \log 2, \log 3]$ return coefficient heights that grow from $4.4\times10^4$ to $3.1\times10^7$ as the precision doubles, exactly as the Euler–Mascheroni control does. Recorded as the sharpest open item this section has: the framework computes one cosmological constant, it is negative, and it belongs to the cell rather than to the universe. *[theorem for "fixed point $\Leftrightarrow$ Einstein"; computation for $\kappa^*$ and for the negative]*

### D4 — into §12.1.2, appended to the "two readings, sharpened by the heights" paragraph (after line 179)

> *Which role the 47 plays (2026-09-07; receipt `12_cosmology_gravity/sage/24`).* Two roles for one integer, and they should not be run together. As a **height value**, $47 = L_8 = \operatorname{Tr}(\varphi^8) = \operatorname{tr}(B_2(167)^8|_{\text{odd}})$ is the trace-form height of rung $n = 4$; the trace height *of* rung 47 would be $L_{94} = 44140595050111976643$. As a **depth**, the $-47$ in $\eta_B = (65/16)\varphi^{-47}$ is an exponent — an RG/$\varphi$-shell count, one fold per unit — and that is the role this section's derivation uses. In the two-place language the exponent must be even to be a lattice rung's height ($\hat h(\varphi^nP) = h_1\varphi^{2n} + h_2\varphi^{-2n}$), and 47 is odd with $N(\varphi^{-47}) = -1$: so $\varphi^{-47}$ is the matter-place component $h_1\varphi^{2n}$ at the **real** depth $n = -23.5$, which Chapter 7 §7.3.1b Link 4 admits (the muon and tau themselves sit at $11.0795$ and $16.9447$). That is exactly the half-depth §12.5.1 already assigns to the freeze-out temperature $T_f = \sqrt{\eta_B}\,M_{\rm Pl}$: the temperature is the one-place ladder value $\varphi^{-23.5}$ and the asymmetry is its square, so the half-integrality is not an obstruction but the signature of a height. One more reading of the prefactor: $65/16 = \sigma_1 + n_c/(\sigma_1 Z_A) = S\,N_+/\sigma_1^2 = 5\cdot13/2^4$, carrying the same $N_+ = 13$ as $\Omega_\Lambda = 13/19$ and $\dim(F_4)_{\rm fund} = 26 = 2N_+$. *[theorem for the trace-form algebra; computation for the values; identification for the two roles]*

### D5 — into §12.1.5, appended to the two-way Krein/Atkin–Lehner block (after line 738)

> **The Krein sign is the occupation sign, and that does transport (2026-09-07; receipts `11_qm_brandt_arithmetic/sage/162` and `12_cosmology_gravity/sage/27`).** On the whole lepton domain $u < 1/3$ every factor $1 - u\lambda_a$ of $\det(I - uB)$ is positive, so the Bose–Einstein occupation $N_a = u\lambda_a/(1 - u\lambda_a)$ of §4.6.5 carries the sign of its eigenvalue: $\operatorname{sign}N_a = \operatorname{sign}\lambda_a$, checked at $u = \alpha$, $1/x_\mu$ and $1/x_\tau$ at all four levels. The Krein-negative sector *is* the negative-occupation sector — the ghost modes are the modes whose occupation is negative — and unlike the counts $(8,7)$ this statement holds at every level. It has a number attached: at the muon root the total occupation splits as $+0.0918144634035170$ over eleven positive modes against $-0.0804545627751988$ over twelve negative ones, and the difference, times $c = 3/13$, is the $0.002621515529611899$ that carries the muon mass beyond its base; at the tau, $+0.00677041042003282$ against $-0.00590029301414696$, giving $0.0006242146607442105$. So the lepton mass correction is a Krein-signed cancellation between the particle and ghost sectors, and what survives it is the mass's precision. *[theorem for the sign law; computation for the four numbers]*

### D6 — into §12.1.6, after the display of $Z(q) = \prod_\lambda 1/(1-q\lambda)$ (after line 851)

> *(The two $Z$'s, 2026-09-07; receipt `12_cosmology_gravity/sage/30`, block H1.)* Two functions of $q$ appear in this chapter under one symbol, and one exact identity relates them. The **product** written here, $Z_{\rm lin}(q) = \prod_\lambda(1-q\lambda)^{-1} = 1/\det(I - qB)$, is the level's walk generating function — the object whose logarithm is the determinant term of the lepton potential (Chapter 7 §7.3.1c) and, at $q = \varphi^{-n}$ with $t = 2^{-s}$, the level's local partition function at the Hecke place 2 up to a Jacobian (receipt `11_qm_brandt_arithmetic/sage/143` (iii)). The **sum** used in §12.1.5 and §12.4.1b, $Z_{\rm res}(q) = \sum_\lambda(1-q\lambda)^{-1} = \operatorname{Tr}(I - qB)^{-1}$, is its logarithmic derivative: $$Z_{\rm res}(q) - H \;=\; q\,\frac{d}{dq}\log Z_{\rm lin}(q) \;=\; \sum_a \frac{q\lambda_a}{1-q\lambda_a} \;=\; \sum_a n_a,$$ verified to $10^{-89}$ at $q = \alpha$, $1/137$, $1/10$ and at both lepton roots. Both have their pole at the photon, $q = 1/3$: for the product it is the vanishing of the Ward/Eisenstein factor $1 - 3q$, for the sum it is the divergence of the photon's occupation $3q/(1-3q)$. The never-condense property of the seven negative modes is a statement about either. *[theorem for the identity; computation for the values]*

### D7 — into §12.8, as a new open problem

> - **Open Problem (new, 2026-09-07): the sign of the framework's computed Λ.** The only cosmological constant the framework computes from first principles is the Einstein constant of the Ricci flow's fixed point, $\Lambda = \kappa^* = -0.2176131078\ldots$ on the vacuum cell's twelve-vertex core (Chapter 4 §4.6.7 Theorem H) — negative, the AdS sign, with no closed form and no $p\to\infty$ limit (receipts 124, 126). The observed cosmological constant is positive, and §12.3 reaches it by a different route entirely (the Atkin–Lehner entropy partition $13/19$ and the compression depth $\varphi^{-214}$). Whether the near-horizon AdS constant of the cell and the de Sitter constant of the universe are related — by the cascade, by a holographic inversion, or not at all — is open, and no relation was found numerically between $\kappa^*$ and $13/19$, $1/\sigma_1$, $\log\varphi$ or $\log(2+\sqrt3)$ (receipt `12_cosmology_gravity/sage/26`).

### D8 — into §12.2.1, after the corrected $G/\alpha$ display (with B2)

> **The factor of two is the height's square (2026-09-07; receipt `12_cosmology_gravity/sage/25`, blocks H4, H5).** In the arithmetic of Chapter 7 §7.3.1b the mass ratio and the coupling are two different objects on one line: $m/m_e = \varphi^n$ is a single real embedding of a unit of $\mathbb{Z}[\varphi]$, while the Néron–Tate height of the corresponding point is the **trace form** $\hat h(\varphi^nP) = h_1\varphi^{2n} + h_2\varphi^{-2n}$, each place squaring its own embedding, with mass² the matter-place component $h_1\varphi^{2n}$. Gravity couples to mass squared, so its depth is the *height's* exponent: $2n_e = 214$ is $2n$ at $n = n_e$, and the Galois place's $\varphi^{-2n}$ is the mirror ladder — which is the Atkin–Lehner $W = -1$ image, since the $W = -1$ sector at 167 is exactly the golden pair, i.e. the two real places of one Hecke eigenvalue (§12.1.3b; receipt `12_cosmology_gravity/sage/29`). The double copy's factor of two, the time mirror of §12.1.3b, and the square in the height form are therefore one operation, $x \mapsto x^2$ on $\mathbb{Z}[\varphi]$, read at the two places. Two consequences worth stating. The Planck mass sits at the exact rung $n_{\rm Pl} = \log_\varphi(m_{\rm Pl}/m_e) = 107.0793303712041$, and the prefactor accounts for it: $\tfrac12\log_\varphi(27/25) = 0.079965867$. And because every coupling in this chapter is a squared mass *ratio*, the place-scale $h_1$ cancels identically — $\alpha_G = [h_1\varphi^{0}]/[h_1\varphi^{214}]\cdot(25/27) = 1.750738293276880\times10^{-45}$ from all three normalisations of $h_1$ under discussion — so none of Chapter 12's numbers depends on the unresolved Gross–Zagier transport factor for $A_f$ (Chapter 7 §7.3.1b Link 3b). *[theorem for the algebra; computation for the numbers; identification for the physical reading]*

---

## (E) The single strongest connection

**The factor of two that makes gravity weak is the square in the height form, and the mirror it doubles through is the same involution as the Atkin–Lehner time mirror.**

Chapter 12's central claim — "gravity is weak because it sits at twice the depth of EM", $\alpha_G \propto \varphi^{-2n_e}$, $n_e = 107$ — is carried by a factor of 2 for which the chapter offers four *external* readings (AHH rapidity doubling, Witten's $c = 24/12$, Moore's attractor, BDL electric–magnetic duality) and one *internal* one (§12.1.3b: the round trip through the Atkin–Lehner time mirror $W$). The 2026-09-06 thread supplies a sixth, and it is internal, exact, and already proved:

$$m/m_e = \varphi^{n} \ \text{(one real embedding)}, \qquad \hat h(\varphi^nP) = \underbrace{h_1\varphi^{2n}}_{\text{matter place}} + \underbrace{h_2\varphi^{-2n}}_{\text{Galois place}} \ \text{(the trace form } \operatorname{Tr}(w\,x^2)).$$

Mass is a ladder value at one place; mass **squared** is the height; gravity couples to mass squared; so gravity's depth is the height's exponent, $2n$, and $214 = 2\times107$ is that exponent at $n = n_e$. The mirror the doubling passes through is not a metaphor: the Galois place's component is $\varphi^{-2n}$, the conjugation $\sqrt5\to-\sqrt5$ is the swap of the two real places of $\mathbb{Q}(\sqrt5)$, and the $W = -1$ sector of $B_2(167)$ is **exactly** the golden pair — verified here as the statement that the characteristic polynomial of $T_2$ restricted to the $W = -1$ sector is precisely $T^2 + T - 1$, with $W^2 = I$, $[W,T_2] = 0$, and the photon at $W = +1$ at all four levels (receipt 29, blocks H1/H3/H5). By Chapter 7 Link 1 the two eigenvalues of that sector are the two real embeddings of one Hecke eigenvalue $a_2 \in \mathbb{Z}[\varphi]$. So §12.1.3b's time mirror and the place swap of the height are one involution, and "gravity is EM reflected through $W$" acquires an exact arithmetic form: the height is the trace over the two places, and the depth doubling is the square inside it.

Two things fall out that matter for the chapter. First, the Planck mass's exact rung is $n_{\rm Pl} = 107.0793303712041$ and the prefactor $\sqrt{27/25}$ is precisely that residual, $\tfrac12\log_\varphi(27/25) = 0.079965867$ — the "0.03 % postdiction" is a rung and a fraction of a rung, not a fit. Second, and this settles an exposure the thread opened elsewhere: every Chapter 12 coupling is a squared mass **ratio**, so the absolute place-scale $h_1$ cancels identically. Computed from all three candidate normalisations of $h_1$ (receipt 104's $\kappa = 1$; the choice-free theta-height $h_1/2$; the modular-degree transport $2h_1$), $\alpha_G$ returns the same $1.750738293276880\times10^{-45}$ to sixty digits. The unresolved Gross–Zagier transport factor for $A_f$ — thread section (F)'s one genuinely open normalisation — **cannot touch any number in this chapter**.

**Receipt:** `12_cosmology_gravity/sage/25_gravity_depth_and_the_two_place_height.sage`, blocks H2, H4, H5, output `_out/25_gravity_depth_and_the_two_place_height.{txt,json}`, with the involution half in `29_time_mirror_counts_and_the_energy_budget.sage` blocks H1/H3/H5.

**Tier: theorem-grade** for the algebra — the trace form and its two place-components (Chapter 7 Link 3), the exactness of $2n_e = 214$ as the height exponent, $W^2 = I$, $[W,T_2] = 0$, and the charpoly $T^2+T-1$ of the $W=-1$ sector; **computation-grade** for $n_{\rm Pl} = 107.0793303712041$, the $h_1$-cancellation across three normalisations, and $\alpha_G$ to sixty digits; **identification-grade** for the physical sentence — that the double copy's factor of two *is* the square in the height, and that the mirror it doubles through is the antimatter place.

The runner-up, and the cleaner of the two as a piece of bookkeeping: §12.1.5's resolvent trace and §12.1.6's product are one object and its logarithmic derivative, $Z_{\rm res}(q) - H = q\,\partial_q\log Z_{\rm lin}(q)$ (residuals $\sim10^{-90}$), and that derivative is the total Bose–Einstein occupation which is the lepton mass equation's correction term — so §12.1.5's $\delta Z = 0.0318659846$, §12.4.1b's "gravitational entropy correction", Chapter 6's $\alpha$ vacuum shift, and the muon's $0.002621515529611899$ are four evaluations of one function at four costs per flip, ordered $u_\tau < u_\mu < \alpha < 1/3$ below the photon's condensation. Receipt `30`, block H1. *[theorem for the identity; computation for the values]*

---

## Receipt list

| receipt | what it tests | verdict |
|---|---|---|
| `12_cosmology_gravity/sage/23_bits_per_fold_vs_bits_per_flip.sage` | (a) the two currencies; the per-rung coefficient as the photon's flip cost; the excesses; the flip-orbit counts; $2^{\sigma_1}-1 = H$ | HOLDS ×5, NO RELATION ×1 |
| `24_eta_B_and_the_trace_height.sage` | (b) $L_8$ as a height vs 47 as a depth; the odd exponent; the half-rung; $65/16 = SN_+/\sigma_1^2$; the numbers | HOLDS ×6 (one draft error self-corrected) |
| `25_gravity_depth_and_the_two_place_height.sage` | (c) $\alpha_G$, $m_{\rm Pl}$, the $27/25$ discrepancy in §12.2.1, the $h_1$ cancellation, the height exponent, the α saddle | HOLDS ×5, CONTRADICTS ×1, NO RELATION ×1 |
| `26_lambda_versus_the_flow_fixed_point.sage` | (d) the two Λ's and their signs; $u_\Lambda$; the 44.5 dex; κ* integer relations; the tower of Einstein constants | HOLDS ×4, NO RELATION ×1, observations ×1 |
| `27_krein_is_the_occupation_sign.sage` | (e) the inertia table; sign $N_a$ = sign $\lambda_a$; the resolvent numbers; whether (8,7) transports; the seven-mode table; the Krein split of the gas term | HOLDS ×7 |
| `28_bekenstein_fold_versus_flip_entropy.sage` | (f) topological vs measure-theoretic entropy per flip; $\pi \propto 1/w$; $H(\pi) < \log_2 15 < \sigma_1$; $H(4/7,3/7)$; the trace split; the two currencies | HOLDS ×6, NO RELATION ×1 |
| `29_time_mirror_counts_and_the_energy_budget.sage` | (g) the Atkin–Lehner counts and traces underpinning §12.3 and §12.4.1b; the $W=-1$ sector as the golden pair / place swap; the budget | HOLDS ×6 |
| `30_two_partition_functions_and_the_kerr_cft_parameter.sage` | (g) $Z_{\rm res} - H = q\partial_q\log Z_{\rm lin}$; which log is 2.710; Frolov–Thorne vs the depths; the Kerr/CFT closed forms | HOLDS ×2, CONTRADICTS the naming ×1, NO RELATION ×1 |

Outputs: `12_cosmology_gravity/sage/_out/2{3,4,5,6,7,8,9}_*.{txt,json}` and `30_*.{txt,json}`.

**Precision note.** Every Brandt spectrum here is `charpoly().roots(AA)` — exact algebraic numbers — coerced into `RealField(220)`–`RealField(400)`; the lepton fixed points are iterated on the exact rational characteristic polynomial, not on double-precision eigenvalues. $\kappa^*$ is quoted from receipt 124 at its 45 known digits and every integer-relation test on it is run inside that precision, with a control at the same precision.

**Two negatives were re-checked by a second method before they entered this report**, per the rule: (i) the claim that the field trace of $\varphi^{-47}$ is irrational was **wrong** in my first draft — it is $-L_{47} = -6643838879$, an integer; the corrected statement (that 47 being odd makes $\varphi^{-47}$ not the height of a lattice rung) is what stands, and the trap — $\sqrt5F_{47}$ and $L_{47}$ agreeing to nineteen digits — is recorded in the receipt. (ii) The first κ* `lindep` used a basis containing three rationally dependent entries and returned a spurious zero-residual relation; rerun with the rationals collapsed into a single entry, κ*'s coefficient heights track the Euler–Mascheroni control exactly.
