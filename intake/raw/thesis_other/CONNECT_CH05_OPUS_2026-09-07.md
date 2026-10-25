# Chapter 5 against the 2026-09-06 chemical-potential / heights / lepton-Banach thread — connection audit

Date: 2026-09-07. Agent: Opus, Chapter 5 (`05_brandt_hamiltonian/chapter.md`, 3332 lines).
Nothing in this file has been applied to any chapter, note or write-up. No chapter was edited. No commit.
Nothing under `16_riemann_hypothesis/` was built or run; one file there was **read only** (the header of
`RHClose/HeckeLOperator.lean`, lines 1–70), because Mandate C(a) names it.

**Terminology, per Tom's steer of 2026-09-06.** The parameter `s` is **not** a temperature in this
framework: the cell is extremal Kerr, Hawking temperature exactly zero, and there is no bath anywhere.
`s` is the **depth in bits** at the place 2; `−log u = n log φ` is the **cost per flip**. The word
"temperature" appears below only inside quotations of Hartnoll–Yang or of existing thesis text.

**Precision.** Every spectrum below is computed from the **exact integer characteristic polynomial**
(`charpoly()`, `charpoly().roots(AA)`, or exact rational resolvents `Z_p(x) − H = −H + x·cp′(x)/cp(x)`),
never by iterating on double-precision eigenvalues. Fixed points are found by bisection on that exact
data at 300–400 bits; the period computation of §(F) is at 200 bits with 42 509 exact PARI coefficients.

---

## (0) What I read, with line ranges

**The thread, in the order the mandate prescribes.**

| source | lines | note |
|---|---|---|
| `THE_PICTURE_2026-09-06.md` | 1–344 (whole) | §§1–8, §9a (what fell), §9b (what the chapter checks added), §10 |
| `07_mass_spectrum/chapter.md` | 789–1507 | §7.3.1 (golden ladder) through the opening of §7.3.2; Links 1–14, §7.3.1b, §7.3.1c whole |
| `04_substrate/chapter.md` | 4545–4889 | §4.5.2d whole (incl. the 2026-09-06 chemical-potential paragraph at 4768–4841 and the regulator paragraph 4843–4869) through the start of §4.5.3 |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | 1–107 (whole, incl. the 2026-09-06 addendum) | |
| `cell_action_lepton_audit.md` | 1–303 (whole, incl. the Chapter 10 addendum) | |
| `CHECK_CHEMICAL_HEIGHTS_OPUS_2026-09-06.md` | 271–400 (§C incl. C-iii), 547–724 (§F whole and the verdict counts) | 61 hold / 0 wrong / 7 unverified |
| `CONNECT_CH10_OPUS_2026-09-06.md` | 105–146 (B1), 276–400 (C1, C2), 664–710 (E + receipts) | |
| `CONNECT_CH11_OPUS_2026-09-06.md` | 1–60 (the main-session correction at the top + the read list), 518–600 (C(f)), 730–776 (E + receipts) | |
| `02_background_sm_precision/chapter.md` | 911–1049 | §chemical-potentials, §conformal-primon-gas, §two-routes |
| `11_qm_brandt_arithmetic/sage/_out/137_chemical_potentials_and_heights.txt` | whole (41 lines) | |
| `11_qm_brandt_arithmetic/sage/_out/137a_twisted_root_numbers.txt` | whole (36 lines) | |
| `11_qm_brandt_arithmetic/sage/_out/143_tie_together_local_global.txt` | whole | |
| `11_qm_brandt_arithmetic/sage/_out/170_euler_product_over_prime_flip_orbits.txt` | whole | |
| `11_qm_brandt_arithmetic/sage/170_…​.sage` | whole (the script) | |
| `07_mass_spectrum/sage/_out/77_banach_variable_is_the_hecke_temperature.txt` | whole | |
| `07_mass_spectrum/sage/_out/86_golden_points_are_critical_line_temperatures.txt` | 1–60 | blocks (1)–(4b) |
| `10_sm_lagrangian/sage/14_two_nonbacktracking_counts.sage` + `_out/…txt` | header + both count tables | |
| `11_qm_brandt_arithmetic/sage/104a_gross_zagier_ingredients_167.gp`, `_out/104_gp_raw.txt` | whole | the Petersson matrix and the twisted central values I re-use in §(F) |
| `16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean` | 1–70, **read only** | the header's statement of the operator: `L(s) = Σ T_n n^{−s} = ∏_p (I − T_p p^{−s} + p^{1−2s} I)^{−1}` |

**My chapter, whole**, `05_brandt_hamiltonian/chapter.md`, 3332 lines, in ten passes:
1–400, 400–859, 859–1279, 1279–1608, 1608–1907, 1907–2266, 2266–2575, 2575–2872, 2872–3171, 3171–3333.
Section map from `grep -n "^#"`: §5.0 (11), §5.1 (93) with §5.1.1 (95) … §5.1.7 (314); §5.2 (397) with
§5.2.1 (399), §5.2.2 (451), §5.2.3 (474), §5.2.4 (558), §5.2.4b (728), §5.2.5 (806); §5.3 (859) with
§5.3.1 (861), §5.3.2 (886), §5.3.3 (922), §5.3.4 (1021), §5.3.5 (1057), §5.3.6 (1106), §5.3.6b (1274),
§5.3.6c (1532), §5.3.7 (1592), §5.3.8 (1669), §5.3.9 (1758), §5.3.10 (1825); §5.4 (1902) with §5.4.1
(1904), §5.4.2 (1918), §5.4.2b (2058), §5.4.3 (2089), §5.4.4 (2125), §5.4.4b (2138), §5.4.5 (2235),
§5.4.6 (2355); §5.5 (2407) with §5.5.1 (2409) … §5.5.5 (2561), §5.5.6 (2756), §5.5.7 (2818), §5.5.8
(2858), §5.5.9 (2982), §5.5.10 (3039); §5.6 (3149) with §5.6.1 (3155) … §5.6.6 (3252); §5.7 (3276);
§5.8 (3310).

**Also read** (for the specific questions the mandate poses): `11_qm_brandt_arithmetic/chapter.md`
486–545 and §11.4.3 (587–640, the two orbit-a ℤ₂'s and the C-conjugation), and `06_alpha/chapter.md`
676–745 (the vacuum digit vector `c = [1,−2,16,−8,−97,113,35,−26]`, `det A = −768`).

**Rebuild-rule search performed before writing any script** (mathematical names, not project names):
`Ihara`, `Bass-Hashimoto`, `prime cycle`, `Bowen`, `Euler product`, `period`, `period_lattice`,
`Manin`, `ModularSymbols`, `Satake`, `Petersson`, `mfpetersson`, `lfuntwist` across
`05_brandt_hamiltonian/sage`, `11_qm_brandt_arithmetic/sage`, `07_mass_spectrum/sage`,
`06_alpha/sage`, `10_sm_lagrangian/sage`, `04_substrate/sage`, `experiments/sage`. The corpus files
this dispatch stands on and extends are named in each receipt header:
`11_qm/170` (the directed Euler product), `10_sm/14` (the two non-backtracking counts),
`05/03f` (the walk-order decomposition), `05/04a` (the six conditions), `05/03e` (the tower),
`05/05` (Hamiltonian + Ihara), `05/07` + `05/12` (the Hashimoto phase and velocity angle),
`07/86` (the golden points on the critical line), `11_qm/143` (the local/global tie-together),
`11_qm/104a` (the Gross–Zagier ingredients at 167). Nothing here was built from scratch that one of
those already contains.

---

## (A) The map — every place in Chapter 5 the thread touches

Relation codes: **AS** = already stated in the chapter · **CO** = consistent, nothing to change ·
**CX** = contradicts (see §B) · **EX** = extends (new content, see §C/§D).

| # | Chapter 5 place | quoted sentence | thread object | rel. | one sentence why |
|---|---|---|---|---|---|
| A1 | `05:260–268` §5.1.4 | "$B[0,1] = 2 \neq 1 = B[1,0]$ … The matrix is *not* symmetric … these directed-edge asymmetries are the matrix-level shadow of the Wilson-Dirac chiral vertices" | the directed flip multigraph of THE_PICTURE §9a / receipt `11_qm/170` | **EX** | this asymmetry is exactly why the flip graph is *directed*, which is what makes the Bowen–Lanford Euler product hold for the **linear** determinant and fail for the Bass pencil (receipt 28 (3), 34 (d)). |
| A2 | `05:272–290` §5.1.5 | "every **row** sum equals 3 … the all-ones vector is the right eigenvector (the photon mode $\lambda = 3$)" | the Ward factor $1-3u$ of the lepton kernel; the Perron point $u = 1/3$, $s = 1$ | **AS/EX** | the row-sum-3 property *is* the Ward eigenvalue $1-3u$; the thread adds that its zero at $u=1/3$ is the photon's Ihara pole and the Wilson critical hopping (receipt 33 (1),(2)). |
| A3 | `05:314–336` §5.1.7 | "15 vertices, 19 support edges, **22 edges with multiplicity** … Loops at vertices $\{0,12,14\}$ with weights $\{1,2,1\}$, total $\sigma_1 = 4$" | $|E| - |V| = 15/2$, the Bass prefactor exponent | **CO (convention)** | §5.1.7 counts with the $\max(B_{ij},B_{ji})$ convention (22); the Bass formula needs $(q+1)|V|/2 = 45/2$, so $r-1 = 15/2$ — both are recorded, they are different conventions (receipt 33 (3), 34 (d)). |
| A4 | `05:861–884` §5.3.1 | "$\operatorname{charpoly}(B_2(167)) = (T-3)(T^2+T-1)Q_b(T)$" | the sector factorisation of $\det(I-uB)$ | **AS/EX** | the same split in the fugacity variable is $\det(I-vB) = (1-3v)(1+v-v^2)\,v^{12}Q_b(1/v)$, verified exactly over $\mathbb{Q}[v]$ (receipt 28 (1)); the middle factor $1+v-v^2$ equals 1 at $v=1$, the electron anchor. |
| A5 | `05:886–920` §5.3.2 | "The Eisenstein eigenvalue $\lambda = 3$ is the **Perron** eigenvalue … sets the 'speed of light on the cell graph'" | THE_PICTURE §3: "cost per flip equals entropy per flip" | **EX** | $Z_{\rm lin} = 1/\det(I-uB)$ diverges exactly at $u = 1/3$ (the smallest root, exact), so §5.3.2's Perron statement *is* the photon's masslessness in the gas variables (receipt 30, 33 (2)). |
| A6 | `05:922–1019` §5.3.3 | "$A_f$ is a simple abelian surface with real multiplication by the maximal order" ; "$A_f(\mathbb{Q})/\text{tors} \cong \mathbb{Z}[\varphi]\cdot P$" | Links 1–4, 12 (ii); the golden gas | **AS** | the chapter already carries the whole arithmetic home, including the 2026-09-07 Link 3b normalisation caveat at line 966 and the Heegner rungs at line 987. |
| A7 | `05:958–961` §5.3.3 | "the complex period matrix of $A_f$ is not computed here, so nothing numerical is claimed about where on the surface it sits. *[open]*" | thread check C-ii / D-1: $\Omega_{A_f}$ | **EX — this open item is now closed** | receipts 31, 32, 32a compute the period lattice and the real period: $\Omega_{A_f} = 7.33267199028673986000288212067$ (§F below). |
| A8 | `05:987` §5.3.3 | "the two real-place heights $0.1769$ and $0.1411$ at the common rung" | Link 1's place labelling ($\sigma_1: a_2 \mapsto -\varphi$ = matter) | **CO (naming absent)** | Chapter 5 does not name which place is which; PARI's embedding 1 has $a_2 = -1.618\ldots = -\varphi$ and carries $h_1 = 0.1769$ (receipt 32a, and receipt `11_qm/104`'s raw output), so Chapter 7 §7.3.1b Link 1 and Chapter 5 are consistent — Chapter 5 is simply silent, see D3. |
| A9 | `05:1008–1010` §5.3.3 | "it is **not** dihedral: it has no CM — `has_cm()` is false, and only one $a_p$ vanishes for $p < 300$" | — | **CO, and it is right** | re-verified: `has_cm()` False for both newforms at 167, and the only $p < 300$ with $a_p(f_6) = 0$ is $p = 11 = \beta_0$ (probe, this dispatch). This contradicts §5.3.6 line 1248 — see B2. |
| A10 | `05:1274–1530` §5.3.6b | "$\cos^2\theta_q = \operatorname{Tr}^2/(4q)$ … EM $1/8$, YM $1/12$, weak $1/5$, gravity $25/28$" | the Satake angle as the resonance phase; THE_PICTURE §2's electron-anchor row | **EX — the strongest connection in this chapter** | the four values re-derived from the matrices $B_q(167)$ exactly, and the **EM row is the electron anchor**: $\theta_{EM} = \arccos(1/(2\sqrt2)) = \tau_e\log 2$ with $\tau_e = 1.744837513313081981$ (receipt 29). |
| A11 | `05:1532–1590` §5.3.6c | "The mass IS the angular displacement from the photon on the Ramanujan circle … $\gamma = \sec\theta$; EM $\gamma = \sqrt8 = 2\sqrt2$, the Ramanujan bound" | the anchor's $x = 1$ inside the Deligne disc; $2\sqrt2$ = the Deligne edge at $s = 1/2$ | **EX** | the anchor's Lorentz factor $\sec\theta_e$ is *exactly* $2\sqrt2$, the Deligne edge and the minimum of $x = 2^s + 2^{1-s}$ — §5.3.6c's EM row and THE_PICTURE §2's anchor row are one row (receipt 29 (2)). |
| A12 | `05:1592–1667` §5.3.7 | "$\dim(\text{orbit-a})_p = g(X_0^+(p))$ … $2, 6, 5, 11$ ; $\dim(\text{orbit-b})_p$ $12, 10, 17, 17$" | the tower in the gas variables | **CO** | the census reproduces every entry through the Atkin–Lehner split $(N_+, N_-) = (13,2), (11,6), (18,5), (18,11)$ (receipt 30 (1)), with $N_- = \dim(\text{orbit-a})$ at all four levels. |
| A13 | `05:1669–1756` §5.3.8 | "$\sigma_k = \operatorname{Tr}(B_2(167)^k)$ … $4, 50, 34, 278, 284, 1844$" ; the tower table | THE_PICTURE §9a's prime directed flip-orbit counts $\pi_d$ | **EX** | $\operatorname{tr}(B^k) = \sum_{d\mid k} d\,\pi_d$ exactly at all four levels, so §5.3.8's walk counts *are* the flip-orbit counts summed over divisors (receipt 28 (3),(4)); but $\pi_d \neq N_{B_k}$ and the two families have different exponential growth, 3 vs 2 (receipts 28 (5), 34 (a)). |
| A14 | `05:1758–1823` §5.3.9 | "the orbit-a sequence is **level-independent** — a universal arithmetic invariant of $T^2 + T - 1$" | the level-independence of the golden phase | **CO/EX** | the same level-independence holds for the Hashimoto phase: at all 8 primes $11 \le p < 400$ carrying $T^2+T-1$ the 2-dimensional golden block has trace $-1$, hence $\cos^2\theta = 1/8$ at every one (receipt 29 (4)). |
| A15 | `05:2001–2030` §5.4.2 Condition 6 | "$N_{B_6}(B_2(167)) = 144 = Z_A^2$ … **This is the discriminator.** Among genus-14 primes $\{167,173,181\}$, only $167$ has $N_{B_6} = 144$" | — | **EX** | the census extends the discriminator from the three-prime shortlist to **all 74 primes $11 \le p < 400$**: $N_{B_6} = 144$ at $p = 167$ alone; $163 \to 117$, $173 \to 159$, $181 \to 141$, exactly the chapter's table (receipt 30 (2)). |
| A16 | `05:2138–2233` §5.4.4b | "the golden eigenvalue … appears as an exact $T_2$ eigenvalue at a sequence of primes" ; "$a_{47} = 7 = b$" | golden closure as $\det(I - B - B^2) = 0$ | **CO/EX** | the golden-closure census over 74 primes gives exactly 8 levels — $23, 67, 107, 167, 191, 199, 251, 383$ — and $\det(I-B-B^2) = 0$ at exactly the same 8, with $251$ carrying the golden factor **squared** (a 4-dimensional golden eigenspace, $(T^2+T-1)^2$), which the chapter's cascade table does not record (receipts 29 (4), 30 (2)). |
| A17 | `05:2235–2353` §5.4.5 | "the FCC point counts select $E_{197}$, and $E_{197}$'s point counts select $\{167,197,263,349\}$" — CLAUDE.md: "Ch5 §5.4.5's curve route IS the principle" | the lepton Banach equation at the particle's own level | **EX** | with $b$, $c$ and the digits fixed, running the muon equation at **every** level $11 \le p < 400$ reproduces the PDG muon mass at $p = 263$ **alone** — the runner-up is $241.7\sigma$ away (receipt 30 (3)); the tau's PDG bar is too loose to discriminate (20 levels within $1\sigma$). |
| A18 | `05:2409–2438` §5.5.1 | "$H = 3I - B_2(167)$ … $H \ge 0$ … the vacuum of $H$ is the photon mode" | the Wilson-fermion kernel $K = (1-3u)I + uL$, $L = 3I - B$ | **EX** | §5.5.1's Hamiltonian *is* the Wilson kernel's hopping matrix: $I - uB = (1-3u)I + u(3I-B)$ exactly at $167, 197, 263, 349$, critical hopping $\kappa_c = 1/\lambda_{\rm Perron} = 1/3$ at all four (receipt 33 (1)). |
| A19 | `05:2439–2477` §5.5.2 | "$|\lambda_{\rm cuspidal}| \le 2\sqrt q = 2\sqrt2$ … the top cuspidal eigenvalue is $\approx 2.639$" | the Deligne edge $x = 2\sqrt2$ at $s = 1/2$; the tree parameter | **EX** | $2\sqrt2$ is the minimum of $x = 2^s + 2^{1-s}$, attained at the centre $s = 1/2$; the whole 167 spectrum in that coordinate is 14 points on $\operatorname{Re}s = 1/2$ plus the photon at $s = 1$; $\max|a_f(2)| = 2.639326679491493$ (receipt 33 (3),(4)). |
| A20 | `05:2531–2559` §5.5.4 | "**Energy = the cells flipping.** Each $\pm1$ flip is one quantum of action" | THE_PICTURE §2: "there is no temperature … every quantity is a logarithm of a count" | **CO, with a wording note** | §5.5.4 is already in flip-count language and needs no correction; the thread's caveat (extremal cell, zero Hawking temperature) belongs beside it — D6. |
| A21 | `05:2637–2649` §5.5.5 | "$Z_G(u)^{-1} = (1-u^2)^{r-1}\det(I - Bu + qu^2 I)$" then "$Z_I^{B_2(167)}(u)^{-1} = (1-u)(1-2u)\prod_f(1 - a_f(2)u + 2u^2)$" | THE_PICTURE §9a; receipts `11_qm/163`, `170` | **CX** | at 167 the prefactor exponent is $r-1 = |E|-|V| = 15/2$, not an integer, so the displayed equation is the **determinant** factorisation, not $Z_I(u)^{-1}$ — see B1. |
| A22 | `05:2651–2662` §5.5.5 | "Theorem 1.6.K … $Z_I^{B_2(167)} = \prod_f L(f,s)$, with each cuspidal factor the local Hecke Euler factor at $q = 2$" | the two local objects at $q=2$ | **CO/EX** | the pencil $\det(I-uB+2u^2I)$ *is* the local factor of $\sum_n T_n n^{-s}$ (the object of `HeckeLOperator.lean`'s header); the **linear** determinant $1/\det(I-uB)$ — the lepton's Grassmann determinant — is the local factor of $\sum_k B^k 2^{-ks}$, i.e. of the L-series of the Frobenius **trace**, with the Verschiebung $p\,u^2$ dropped (receipt 28 (2)). |
| A23 | `05:2727–2735` §5.5.5 | "all 14 cuspidal poles lie on $|u| = 1/\sqrt2$, equivalently $\operatorname{Re}(s) = 1/2$" | the critical line | **CO** | verified: the pencil divides exactly by $(1-u)(1-2u)$ with quotient of degree 28, and each quadratic $1 - au + 2u^2$ has root product $1/2$ with $a^2 < 8$, so both roots have $|u| = 1/\sqrt2$ (receipt 33 (3)). |
| A24 | `05:2818–2856` §5.5.7 | "$N_+ = 13 = F_7$, $N_- = 2$ at 167; $(11,6)$, $(18,5)$, $(18,11)$" | the Krein index across the tower (CONNECT_CH11 B1) | **CO — and they are two different splits** | the census reproduces all four rows exactly; the Atkin–Lehner split $(13,2)$ at 167 is **not** the Krein eigenvalue-sign split $(8,7)$ of Ch11 §11.2.5 — receipt 33 (6) prints both; the Krein signature across the tower is $(8,7)$, $(9,8)$, $(11,12)$, $(15,14)$, i.e. index $+1, +1, -1, +1$. |
| A25 | `05:2982–3037` §5.5.9 | "the condition $|u| = 1/\sqrt2$ is equivalent to $\operatorname{Re}(s) = 1/2$ — the **critical line**" | the Ramanujan circle as the critical line (CONNECT_CH10 C5) | **CO** | identical statement; §5.5.9 already carries it, reached from the $E_8$ velocity spectrum rather than from the Bass roots. |
| A26 | `05:3155–3171` §5.6.1 | "$\alpha^{-1} = 137 + \operatorname{Tr}[B(\beta I - B)^{-1}]\big|_{\beta = \alpha^{-1}} + \delta$" | Chapter 10's $\Gamma_{\rm eff}$ saddle = the lepton equation at $c = 1$ | **AS/EX** | §5.6.1's equation **is** the Chapter 10 saddle: $122 + H(167) = 137$, and the saddle at 400 bits from Chapter 5's own formula is $137.03186702672552044813747760255$ (shift 122) and $137.03599908399999785001934596268$ (shift $122+\delta$), reproducing THE_PICTURE §9a exactly (receipt 33 (5)). |
| A27 | `05:3190–3194` §5.6.2 | "$m = m_e\cdot\varphi^n$ with $n \in \{0, 144/13, 305/18\}$" | §7.3.1c's fixed point; $m_\ell^2 = h_1\varphi^{2n^*}$ | **EX** | the depths are now over-determined: with $b,c,\delta$ fixed, the muon depth $n^* = 11.0795256504665357$ and the mass $105.6583755000000$ MeV come out at level 263 alone (receipt 30 (3)). |
| A28 | `05:1116–1176` §5.3.6 | "the golden fold IS the Wick rotation of the $E_8$ lattice" | Link 1's "the two places are C"; §11.4.3 | **CO** | the Galois involution $\sqrt5\to-\sqrt5$ is the same map in both readings; no new content from this dispatch. |
| A29 | `05:2058–2087` §5.4.2b | "the golden orbit-a factor $T^2+T-1$ ($\sqrt5$) is supported on **exactly those 4 wild strings**" | the two real places of $f_6$ | **CO** | consistent; the four wild strings are the two Frobenius-conjugate pairs, the coefficient field is real quadratic, and the places index embeddings not points (Link 11 says the same). |
| A30 | `05:2355–2403` §5.4.6 | "$(5\mid167) = -1$ … the golden geodesic is **absent** from $X_0(167)$" | — | **CO** | untouched by the thread; recorded so the map is complete. |

---

## (B) Contradictions and errors, each with the exact corrected sentence

All corrections below are **additive**: the existing wording stays, the corrected sentence is added
beside it. Nothing has been applied.

### B1 — §5.5.5, `05:2643–2644`: eq. `(eq:ihara-keystone)` drops the Bass prefactor, and at 167 that prefactor has a non-integer exponent

The chapter states the Bass–Hashimoto formula correctly at line 2641,
$Z_G(u)^{-1} = (1-u^2)^{r-1}\det(I - Bu + qu^2I)$, and then writes at 2643

> $$Z_I^{B_2(167)}(u)^{-1} = (1-u)(1-2u)\prod_{f\in\mathcal{F}}(1 - a_f(2)u + 2u^2)$$

with no prefactor. At level 167 the flip multigraph is **directed**: the out-degree sum is 45 (odd),
$|E| = 45/2$, and $r - 1 = |E| - |V| = 15/2$ — not an integer, so $(1-u^2)^{15/2}$ is not a polynomial
and the graph does not exist as an undirected multigraph (receipt 33 (3); second method, receipt 34 (d):
the Brandt-symmetrised $A = B\operatorname{diag}(w)$ has non-constant row sums $\{3,4,5\}$ and the odd
diagonal entry $A_{14,14} = 1$). Möbius inversion of $1/\det(I-uB+2u^2I)$ gives
$\pi_d = 4, -7, 2, 2, 4, 12, 20, 20, 68, 86, 139, 378$ — $\pi_2 = -7$ is negative, so the pencil has no
prime-cycle Euler product (receipt 33 (3), matching `11_qm/163`, `170`).

**Corrected sentence (proposed, not applied)** — to be inserted immediately after the display at 2644:

> *Read as a determinant identity, not as a cycle count (2026-09-07; receipts `05_brandt_hamiltonian/sage/33`,
> `11_qm_brandt_arithmetic/sage/163`, `170`).* The display above is exactly the **sector factorisation of
> the Bass–Hashimoto determinant**, $\det(I - B_2(167)u + 2u^2I) = (1-u)(1-2u)\prod_{f}(1 - a_f(2)u + 2u^2)$,
> verified over $\mathbb{Q}[u]$ (division by $(1-u)(1-2u)$ leaves remainder $0$ and a quotient of degree
> $28 = 2\times 14$). It is **not** $Z_I(u)^{-1}$: the Bass prefactor $(1-u^2)^{r-1}$ has
> $r - 1 = |E| - |V| = 15/2$ at level 167, because the 2-isogeny flip structure here is a *directed*
> multigraph (out-degree sum $45$, odd; the Brandt-symmetrised matrix has row sums $\{3,4,5\}$ and an odd
> diagonal entry), so no undirected multigraph with these data exists and Bass–Hashimoto's cycle
> enumeration does not apply to the pencil — Möbius inversion returns $\pi_2 = -7$. What *does* carry a
> prime-orbit Euler product at 167 is the **linear** determinant, the lepton kernel's Grassmann
> determinant: $1/\det(I - uB_2(p)) = \prod_{d\ge1}(1-u^d)^{-\pi_d}$ with $\pi_d$ the number of prime
> **directed** flip-orbits of length $d$, nonnegative integers $4, 23, 10, 57, 56, 294, 348, \ldots$ at
> $167$ (and $1, 26, 4, 55, 30, \ldots$ at $197$; $2, 35, 8, 77, 46, \ldots$ at $263$; $3, 43, 6, 97, 42, \ldots$
> at $349$), by Bowen–Lanford for any nonnegative integer matrix — brute-force confirmed for $d \le 6$ at
> all four levels and as a power series to $O(u^{21})$. Theorem 1.6.K's content — the factorisation through
> the fourteen cuspidal newforms — is untouched; only the identification of the left-hand side with the
> cycle-product $Z_I(u)$ needs the prefactor, and at 167 that prefactor is not a polynomial. *[theorem for
> the determinant identity and for Bowen–Lanford; computation for the counts]*

### B2 — §5.3.6, `05:1248–1249`: "the golden orbit-a, being the **dihedral** weight-2 newform at this level" contradicts §5.3.3, `05:1008`

§5.3.3 says explicitly "(it is **not** dihedral: it has no CM — `has_cm()` is false, and only one $a_p$
vanishes for $p < 300$ …; $\mathbb{Q}(\sqrt5)$ here is the *coefficient* field, i.e. real multiplication,
not a CM field)". §5.3.6 then calls the same form "the **dihedral** weight-2 newform at this level
(§5.3.3)". Both cannot stand. Re-verified this dispatch: `Newforms(Gamma0(167),2)` returns
`has_cm() = False` for both the degree-2 and the degree-12 orbit, and the only prime $p < 300$ with
$a_p(f_6) = 0$ is $p = 11 = \beta_0$ (a single vanishing, against the density $\tfrac12$ a CM form shows).
§5.3.3 is right; §5.3.6's word is wrong.

**Corrected sentence (proposed, not applied)** — replacing the clause at 1248–1249:

> while the golden orbit-a, being the **small-degree exception** at this level (§5.3.3), is the recognised
> small-field exception to the Maeda-generic pattern. *Not dihedral (2026-09-07):* $f_6$ has no CM
> (`has_cm()` false at both orbits) and only one $a_p$ vanishes below 300 ($p = 11 = \beta_0$), so the small
> coefficient field $\mathbb{Q}(\sqrt5)$ is **real multiplication on $A_f$**, not dihedral induction; what
> forces a small orbit here is the Atkin–Lehner splitting of $S_2(\Gamma_0(167))$ into the two eigenspaces
> $(2, 12)$ (§5.4.2), not a Hecke character of a quadratic field. The smooth/rough dichotomy stands; its
> cause on the smooth side is RM, not dihedrality.

### B3 — §5.3.3, `05:958–961`: the declared-open period matrix is now computed

> "And the complex period matrix of $A_f$ is not computed here, so nothing numerical is claimed about where
> on the surface it sits. *[open]*"

This is now answered (receipts 31, 32, 32a; §F below). The additive sentence is D1.

### B4 — §5.3.3's height paragraph *does* carry the Link 3b caveat — no correction needed

The mandate asks whether §5.3.3's height paragraph carries the normalisation caveat of Link 3b. It does:
line 966 already reads "*Absolute scale, 2026-09-07: these carry the Gross–Zagier normalisation of Chapter 7
§7.3.1b Link 3b — on elliptic curves the constant is $\deg\varphi/2$, the choice-free theta-heights in
$J_0(167)$ are half these, and the factor for $A_f$ is open; every ratio is exact.*" **HOLDS as written.**
What this dispatch adds is a *constraint* that ties the open factor to $|Ш|$ and the index — D2.

### B5 — the place labelling is consistent, but Chapter 5 never names it

§5.3.3 (line 987) gives the two heights $0.1769$ and $0.1411$ without saying which real place is which;
Chapter 7 §7.3.1b Link 1 fixes $\sigma_1: a_2 \mapsto -\varphi$ as the matter place, and §11.4.3 identifies
the Galois involution as $\mathcal{C}$ without labelling either eigenvalue. Verified this dispatch: PARI's
embedding 1 at level 167 has $a_2 = -1.618033988749894848\ldots = -\varphi$ and is the one carrying
$h_1 = 0.176895449810$ (receipt 32a; and `11_qm/_out/104_gp_raw.txt`). **No contradiction**; the fix is a
one-clause addition, D3.

### B6 — a dangling cross-reference, `05:2271`

> "an independent third route (the vacuum-resonance recursion, the $E_{197}$-free vacuum-resonance
> derivation of **§5.4.7**) reaches the same tower yet again"

There is no §5.4.7 in the chapter (`grep -n "^#"` ends §5.4 at §5.4.6, line 2355). Either the subsection
was never written or it was renumbered. **Proposed:** replace "§5.4.7" with "§5.4.6" if the geodesic
selection rule is meant, or mark the reference as pending; I have not guessed which.

### B7 — §5.4.3's disclaimer can now be narrowed (not an error)

> "That every prime can be enumeratively ruled out (we have not surveyed all primes; the controlled A/B
> against 163, plus the cavity-lock discriminator among genus-14 primes $\{167,173,181\}$, is the
> framework's evidence)."

The census of receipt 30 surveys all 74 primes $11 \le p < 400$ and finds $N_{B_6} = 144$ at 167 alone.
The disclaimer stays true for all primes; the additive strengthening is D4.

---

## (C) Sage tests — hypothesis stated before the run, receipt, numbers, verdict

Every hypothesis below was written into the receipt header before the run. Every negative verdict was
re-checked by a second method in receipt 34.

### C1 (Mandate C(a)) — Theorem 1.6.K in the directed form, and the prime flip-orbit counts

**Receipt** `05_brandt_hamiltonian/sage/28_theorem_16K_directed_euler_product.sage`,
output `_out/28_….{txt,json}`. Extends `11_qm/170`, `10_sm/14`, `05/03f`.

**Hypotheses.** H1 $\det(I-vB) = (1-3v)(1+v-v^2)v^{12}Q_b(1/v)$ exactly — predict HOLDS.
H2 $(I-uB)^{-1} = \sum_k B^k u^k$ and the pencil $= v^H\operatorname{charpoly}((1+2v^2)/v)$ — predict HOLDS.
H3 $\operatorname{tr}(B^k) = \sum_{d\mid k} d\,\pi_d$ with $\pi_d \in \mathbb{Z}_{\ge0}$ at all four levels
— predict HOLDS. H4 no term-by-term integer relation between $\pi_d$ and $N_{B_k}$ — predict NO RELATION.
H5 a hadron or tower integer among the $\pi_d$ or their partial sums beyond the base rate — predict NO.

**Numbers.**

* H1: `True`. $\det(I-vB) = 1 - 4v - 17v^2 + 78v^3 + 99v^4 - 578v^5 - 212v^6 + 2066v^7 + 10v^8 - 3778v^9
  + 550v^{10} + 3351v^{11} - 710v^{12} - 1113v^{13} + 324v^{14} + 27v^{15}$.
* H2: `True` for both. Linear degree 15 $= H$; pencil degree 30 $= 2H$; pencil $/(1-v)(1-2v)$ has
  remainder $0$ and quotient degree 28.
  **Which L-object each is:** the pencil is the local factor at 2 of
  $\sum_n T_n n^{-s} = \prod_p (I - T_p p^{-s} + p^{1-2s}I)^{-1}$ — the object of
  `RHClose/HeckeLOperator.lean`'s header, the operator *with Frobenius put back*. The linear determinant
  is the local factor at 2 of $\sum_k B^k 2^{-ks} = (I - 2^{-s}B)^{-1}$ — the L-series of the Frobenius
  **trace**, the pencil with the Verschiebung $p\,u^2$ ($\pi\pi^\dagger = p$) removed; it is what
  $e^{-iB_2t}$ exponentiates, and it is the lepton kernel's Grassmann determinant.
* H3: `True` at all four levels, three independent ways — Möbius inversion of $\operatorname{tr}(B^k)$;
  Möbius inversion of $\operatorname{tr}(E^k)$ for the $45\times45$ (resp. $51, 69, 87$) **labelled-edge**
  matrix, which agrees with $\operatorname{tr}(B^k)$ term by term; and brute-force enumeration of
  primitive closed labelled-edge walks up to rotation for $d \le 6$, matching at all four levels.

  | level | $H$ | labelled edges | $\pi_d$, $d = 1\ldots12$ |
  |---|---|---|---|
  | 167 | 15 | 45 | 4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881 |
  | 197 | 17 | 51 | 1, 26, 4, 55, 30, 269, 220, 1416, 1668, 8717, 13036, 58062 |
  | 263 | 23 | 69 | 2, 35, 8, 77, 46, 374, 290, 1925, 1998, 11328, 14698, 71507 |
  | 349 | 29 | 87 | 3, 43, 6, 97, 42, 479, 310, 2472, 2356, 14573, 18216, 91621 |

  and $\prod_d (1-u^d)^{-\pi_d} \cdot \det(I-uB) = 1$ to $O(u^{21})$ at all four. Reconstruction
  $\operatorname{tr}(B^k) = \sum_{d\mid k} d\pi_d$: `True` at all four levels for $k \le 12$.
  Note $\pi_1 = \sigma_1 = \operatorname{tr}(B)$ identically.
* H4: **NO RELATION.** Side by side at 167:

  | $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
  |---|---|---|---|---|---|---|---|---|---|---|---|---|
  | $\pi_d$ | 4 | 23 | 10 | 57 | 56 | 294 | 348 | 1633 | 2380 | 10138 | 17319 | 66881 |
  | $N_{B_k} = \operatorname{Tr}p_k(B)$ | 4 | 20 | 18 | 38 | 60 | 144 | 264 | 446 | 1150 | 1762 | 3833 | 8136 |
  | Ihara $N_k$ | 4 | 5 | 10 | 13 | 24 | 83 | 144 | 173 | 622 | 885 | 1533 | 4627 |

  They agree at $k=1$ ($=\sigma_1 = 4$) and $\pi_3 = N_3(\text{Ihara}) = 10$, and nowhere else.
  **The one exact link is the change of variable** $u = t/(1+2t^2)$:
  $\det(I-uB)\big|_{u = t/(1+2t^2)} = \det(I - tB + 2t^2I)/(1+2t^2)^H$, verified as a power-series
  identity. *Second method (receipt 34 (a)):* the growth rates differ —
  $1/\det(I-uB)$ has its smallest pole at $u = 1/3$ so $\pi_d \sim 3^d/d$
  ($\pi_d^{1/d} = 2.5241, 2.5410, 2.5604, 2.5804, 2.6000, 2.6187, 2.6362$ at $d = 12,14,\ldots,24$,
  climbing towards 3), while $\operatorname{Tr}[(I-tB+2t^2I)^{-1}]$ has its smallest pole at $t = 1/2$ so
  $N_{B_k} \sim 2^k$ ($N_{B_k}^{1/k} = 2.1177, 2.1044, 2.0890, 2.0785, 2.0705, 2.0640, 2.0586$), and the
  Ihara counts likewise $\to 2$ ($1.9984, 1.9996, 2.0000, 2.0000, 2.0000$). A relation
  $\pi_d = aN_{B_d} + bN_d + c$ fitted on $d = 1,2,3$ gives $(a,b,c) = (54/41, -85/41, 288/41)$ and fails
  from $d = 4$ with residuals $1102/41, 808/41, 11045/41, \ldots$ growing like $3^d$.
* H5: **NO — at the base rate.** All eleven named hadron/tower integers are **absent** from both the
  $\pi_d$ ($d \le 20$) and their partial sums at 167: $\sigma_3 = 34$, $\sigma_2 = 50$, $Z$ boson $97$,
  Higgs $133$, $\alpha^{-1} = 137$, $N_{B_6} = 144$, $E_8$ roots $240$, $N_{B_7} = 264$, pion $273$,
  $\sigma_4 = 278$, proton $1836$. Named hits among the twenty $\pi_d$: **4** ($4 = \sigma_1$,
  $23 = H(263)$, $10 = \operatorname{mod\,deg}E_{197}$, $56 = \operatorname{rank}E_8\cdot b$); among the
  twenty partial sums: 4 ($4, 27, 37, 94$). Expected under a uniform null over $[1,\pi_d]$ with the same
  118-element named set: **4.257**. *Second method (receipt 34 (b)):* a 2000-draw simulation gives mean
  4.283 and $P(\text{sim} \ge \text{observed}) = 0.750$; and the same lookup at the other three levels
  gives 3, 2, 4 hits. **Verdict: clean negative, recorded so it is not re-tried.**

**Verdict C1: H1, H2, H3 HOLD (theorem-grade, exact over $\mathbb{Q}$); H4 NO RELATION (clean negative,
two methods); H5 NO (clean negative, two methods).**

### C2 (Mandate C(b)) — the selection principle, tested at all 74 primes

**Receipt** `05_brandt_hamiltonian/sage/30_level_selection_census.sage`, output `_out/30_….{txt,json}`.
Extends `05/04a`, `05/03e`, `05/05`, `07/86`, `11_qm/143`.

**The CLAUDE.md warning, verbatim, carried in the receipt header:** *"lepton-level selection (Ch5 §5.4.5's
curve route IS the principle; the flow adds none — don't fit rules to four points)."* Nothing below fits a
rule to four points: every named quantity is evaluated at all 74 primes $11 \le p < 400$ and the number of
primes sharing each property is reported.

**Hypotheses.** H1 $Z_p(1) - H$ is a unit fraction at exactly 2 primes (23, 197) — predict HOLDS.
H2 golden closure at $\sim8$ of 74 — predict $\sim8$. H3 no named quantity picks out exactly
$\{167,197,263,349\}$ — predict HOLDS. H4 the muon equation at every level reproduces the PDG mass at
$p = 263$ alone — predict HOLDS. H5 the same for the tau — predict WEAKER. H6 $N_{B_6} = 144$ at 167 alone
among all 74 — predict HOLDS. H7 the Krein signature is $(8,7)$ at 167, $(11,12)$ at 263, $(15,14)$ at 349
— predict HOLDS.

**Numbers — how many primes share each property (the full 74-row table is in the receipt):**

| property | # primes | primes |
|---|---|---|
| $p \equiv 11 \pmod{12}$ (both special curves supersingular) | 19 | 11, 23, 47, 59, 71, 83, 107, 131, **167**, 179, 191, 227, 239, 251, … |
| golden closure $(T^2+T-1) \mid \operatorname{charpoly}$ | **8** | 23, 67, 107, **167**, 191, 199, 251, 383 |
| golden closure with multiplicity $\ge 2$ | 1 | 251 |
| $\det(I-B) = 0$ | 11 | 73, 89, 109, 113, 139, 227, 233, 277, 307, 347, 359 |
| $Z_p(1) - H$ a unit fraction | **2** | 23, **197** |
| genus $= 14$ | 3 | **167**, 173, 181 |
| $N_{B_6} = 144$ | **1** | **167** |
| $N_{B_6}$ a perfect square | 2 | **167**, 367 |
| Atkin–Lehner index $N_+ - N_- = +11$ | 4 | **167**, 269, 271, 389 |
| $N_+ = 18 = h(E_7)$ | 6 | 239, 251, **263**, **349**, 373, 397 |
| $\sigma_1 = 4$ | 10 | 31, 47, 103, **167**, 199, 223, 271, 311, 367, 383 |
| $\det(I - B - B^2) = 0$ | 8 | 23, 67, 107, **167**, 191, 199, 251, 383 |
| $11 \mid \det(I-B-B^2)$ | **74 (all)** | every prime — the photon's golden defect $\beta_0 = 11$ |
| Krein signature $(\#\lambda>0, \#\lambda<0) = (8,7)$ | 3 | **167**, 173, 181 |
| Krein index $+1$ | 29 | 13, 19, 23, 29, 31, 61, 71, 79, 103, 109, 127, 131, 151, 163, … |
| Krein index $-1$ | 11 | 53, 113, 149, 191, 227, 239, **263**, 271, 277, 347, 389 |

Verdicts: **H1 HOLDS** (exactly 23 and 197, reproducing receipt `07/86`'s "2 of 63" — my count is over 63
primes with $\det(I-B)\neq0$ out of 74). **H2 HOLDS** (8). **H3 HOLDS**: no property in the list has prime
set exactly $\{167,197,263,349\}$ — the closest is $N_+ = 18$, which the muon and tau share with four other
primes. **H6 HOLDS** — and this is a strengthening of Theorem 1.6.L Condition 6: $N_{B_6}$ at
$163, 167, 173, 181$ is $117, 144, 159, 141$, reproducing the chapter's own table, and 144 occurs at **no
other prime below 400**. **H7 HOLDS** and extends: the Krein signature across the tower is
$(8,7)$, $(9,8)$, $(11,12)$, $(15,14)$ at $167, 197, 263, 349$ — index $+1, +1, -1, +1$, matching the
CONNECT_CH11 correction ("the Krein index is $+1, -1, +1$ at 167, 263, 349") and supplying the missing
electron row.

**The sharpest result of this receipt — H4.** With $b = 144/13$, $c = 3/13$ and the digits
$[0,-1,-22,35,9,-85,-53,116]$ (so $\delta = -1.89419861531555607\times10^{-5}$) held **fixed**, the fixed
point $n = b + \delta + c\,[Z_p(\varphi^n) - H]$ was solved by bisection on the exact rational resolvent
$Z_p - H = -H + x\,cp'(x)/cp(x)$ at 300 bits, at **every** level $11 \le p < 400$:

| $p$ | $n^*$ | mass, MeV | deviation / PDG $\sigma$ |
|---|---|---|---|
| **263** | 11.0795256504665357 | 105.6583755000000 | $-2.0841844\times10^{-13}$ |
| 239 | 11.0795147148565814 | 105.6578194906575 | $-241.74319$ |
| 257 | 11.0795145589403994 | 105.6578115632879 | $-245.18987$ |
| 241 | 11.0794717438350665 | 105.6556347035599 | $-1191.6506$ |
| 313 | 11.0795903353954132 | 105.6616643955727 | $+1429.9546$ |
| 191 | 11.0794500230441120 | 105.6545303647869 | $-1671.7979$ |

Levels within $1\sigma$: **$\{263\}$**. Within $3\sigma$: **$\{263\}$**. PDG muon
$105.6583755 \pm 0.0000023$ MeV. **The level is over-determined by the mass**: given $(b, c, \delta)$, the
occupation term $c[Z_p - H]$ discriminates the level at the $10^{-13}\sigma$ level, and no other prime
below 400 comes within 240 PDG bars.

**H5 — WEAKER, as predicted.** With $b = 305/18$, $c = 33/46$, digits $[0,-21,-34,-49,89,-103,-116,86]$
($\delta = -3.67057481844143758\times10^{-4}$), level 349 gives $n^* = 16.9447016016233445$ and
$1776.860000000000$ MeV, deviation $2.59\times10^{-16}\sigma$; but the PDG tau bar is $0.12$ MeV
($6.8\times10^{-5}$ relative) and **20 levels** lie within $1\sigma$ (349, 307, 283, 293, 269, 251, 397,
227, 229, 173, 181, 157, 131, 139, 101, 83, 59, 61, 13, 19) and 68 within $3\sigma$. So the tau mass
does not select its level at present experimental precision; the muon does.

**What this does and does not say.** It does **not** derive $263$: $b$, $c$ and $\delta$ are inputs
attached to that level in §7.3.1c, and the mandate's warning stands. What it establishes is a
consistency statement of real strength: the equation's third term is not decorative — it moves the mass by
$\sim10^{-3}$ relative, so the pair (equation, PDG mass) picks the level uniquely out of 74 candidates.
Tier: **computation**, conditional on the chapter's $b, c, \delta$.

### C3 (Mandate C(c)) — §5.3.6c, the velocity angle IS the Hashimoto phase IS the electron anchor's chemical potential

**Receipt** `05_brandt_hamiltonian/sage/29_electron_anchor_is_the_hashimoto_phase.sage`,
output `_out/29_….{txt,json}`. Extends `05/07`, `05/12`.

**Hypotheses.** H1 $\cos^2\theta_q = \operatorname{Tr}(a_q)^2/(4q) = 1/8, 1/12, 1/5, 25/28$ from the
matrices — predict HOLDS. H2 the anchor $x = 1$ has $\cos^2(\tau_e\log2) = 1/8$ — predict HOLDS.
H3 $\tau_e\log2$ **equals** the $q=2$ orbit-a Hashimoto phase exactly — predict HOLDS. H4 the mechanism is
$x_e = 1 = -\operatorname{Tr}(a_2)$, so H3 holds at every golden-$\varphi$ level — predict HOLDS.
H5 eigenvalue-level $\cos^2 = \lambda^2/(4q)$ is rational only for the photon — predict HOLDS.
H6 the eigenvalue-level Satake angles equal the orbit-trace phase — predict NO.

**Numbers.**

* H1 **HOLDS**, from the restriction of $B_q(167)$ to the orbit-a eigenspace (the kernel of
  $Q_a(B_2)$, an invariant subspace since the $T_q$ commute):

  | $q$ | orbit-a block charpoly | $\operatorname{Tr}(a_q)$ | $\cos^2\theta$ | $\sin^2\theta$ | $\Delta$ |
  |---|---|---|---|---|---|
  | 2 | $x^2+x-1$ | $-1$ | $1/8$ | $7/8$ | $-7$ |
  | 3 | $x^2+x-1$ | $-1$ | $1/12$ | $11/12$ | $-11$ |
  | 5 | $x^2+2x+1$ | $-2$ | $1/5$ | $4/5$ | $-16$ |
  | 7 | $x^2+5x+5$ | $-5$ | $25/28$ | $3/28$ | $-3$ |

  matching §5.3.6b's table exactly.
* H2, H3 **HOLD, exactly.** At 400 bits:
  $\theta_{EM} = \arccos\bigl(1/(2\sqrt2)\bigr) = 1.209429202888188813642133$ rad
  $= 69.29518894536457033076^\circ$; $\tau_e = \theta_{EM}/\log2 = 1.744837513313081981185072$, which is
  receipt `07/77`'s and `07/86`'s $\tau = 1.744837513313$ at $x = 1$; $2\sqrt2\cos(\tau_e\log2) = 1$ to
  400 bits; $\cos^2(\tau_e\log2) = 0.125000000000000000000000 = 1/8$ exactly.
  **And $\sec\theta_{EM} = 2.828427124746190097603377 = 2\sqrt2$** — §5.3.6c's EM-row Lorentz factor is
  exactly the Deligne edge, which is the *minimum* of the thread's coordinate $x = 2^s + 2^{1-s}$ at
  $s = \tfrac12$. So §5.3.6b's and §5.3.6c's EM row and THE_PICTURE §2's "electron anchor" row are the
  **same row**: $\cos^2\theta_e = 1/8 = 1/\operatorname{rank}(E_8) = 1/(2\sigma_1)$,
  $\gamma_e = 2\sqrt2$, $\theta_e = 69.295189^\circ$.
* H4 **HOLDS.** The mechanism is that two independently-defined quantities are both 1: the electron's
  ladder variable $x_e = m_e/m_e = 1$, and $-\operatorname{Tr}(a_2(f_6)) = -(1/\varphi + (-\varphi)) = 1$,
  the negative of the golden polynomial's trace. Since the trace is a property of $T^2+T-1$ alone, the
  coincidence is **level-independent**: of the 74 primes $11 \le p < 400$, exactly 8 carry the golden
  factor — $23, 67, 107, 167, 191, 199, 251, 383$ — and every one whose golden eigenspace is
  2-dimensional has block trace $-1$, hence $\cos^2\theta = 1/8$ and $\theta = \theta_{EM}$. (At $p = 251$
  the golden eigenspace is 4-dimensional with block charpoly $x^4+2x^3-x^2-2x+1 = (x^2+x-1)^2$; the trace
  is $-2$ there and the two-dimensional statement does not apply.)
* H5 **HOLDS, with one addition.** Rational eigenvalue-level $\cos^2 = \lambda^2/8$ requires
  $\lambda^2 \in \mathbb{Q}$. Charpoly factor degrees: 167 $[1,2,12]$, 197 $[1,1,5,10]$, 263 $[1,5,17]$,
  349 $[1,11,17]$. The only rational eigenvalues are the photon $\lambda = 3$ at every level
  ($\cos^2 = 9/8 > 1$, outside the band), **and at the electron level 197 a second one, $\lambda = -2$,
  giving $\cos^2 = 1/2$, i.e. $\theta/\pi = 3/4$ exactly** — the one rational Satake phase in the tower,
  and exactly the case $a_p = \pm2$ at $p=2$ that receipt `06/19` proves is one of the only rational-phase
  possibilities. So the framework fractions $1/8, 1/12, 1/5, 25/28$ are properties of the **orbit trace**
  (a rational number) and not of any single Satake angle.
* H6 **NO**, as predicted. The two eigenvalue-level angles at $p=2$ are
  $\theta_1 = 1.35051105294014944$ ($\theta_1/\pi = 0.429881019551330266$, $\cos^2 = 0.0477457514$) and
  $\theta_2 = 2.17981324555568901$ ($\theta_2/\pi = 0.693856106094750717$, $\cos^2 = 0.3272542486$) —
  receipt `11_qm/137`'s two chemical potentials — while the orbit-trace phase is
  $1.20942920288818881$. Neither equals it. The exact relation is
  $\cos\theta_{EM} = -(\cos\theta_1 + \cos\theta_2) = -\operatorname{Tr}(a_2)/(2\sqrt2)$, verified to
  $2^{-350}$. *Second method (receipt 34 (c)):* algebraically, the orbit phase can coincide with an
  eigenvalue phase only if one of $\cos\theta_1, \cos\theta_2$ vanishes, i.e. $a_p = 0$; here
  $|\cos\theta_1 - \cos\theta_{EM}| = 0.13504538$ and $|\cos\theta_2 - \cos\theta_{EM}| = 0.92561479$.
  **This distinction must be carried in the chapter** — see D5.

**Verdict C3: H1–H5 HOLD; H6 NO (clean negative). The identity $\tau_e\log2 = \theta_{EM}$ is
theorem-grade (both sides are $\arccos(1/(2\sqrt2))$); the reading "the electron anchor is the golden
orbit's velocity angle" is identification-grade.**

### C4 (Mandate C(e), extra) — the remaining Chapter 5 touch points, exact

**Receipt** `05_brandt_hamiltonian/sage/33_chapter5_touch_points.sage`, output `_out/33_….{txt,json}`.

1. **§5.5.1's Hamiltonian is the Wilson kernel's Laplacian.** $I - uB = (1-3u)I + u(3I-B)$ over
   $\mathbb{Q}[u]$ — `True` at $167, 197, 263, 349$; row sums of $B$ are all 3, of $H_0 = 3I-B$ all 0;
   $\operatorname{charpoly}(3) = 0$ at all four, so the critical hopping is $\kappa_c = 1/\lambda_{\max} = 1/3$
   at every level. *[theorem]*
2. **§5.5.5's Eisenstein factor is the lepton kernel's Ward factor.** With $u = t/(1+2t^2)$,
   $1 - 3u = (1-t)(1-2t)/(1+2t^2)$ identically in $\mathbb{Q}(t)$ — so the factor $(1-u)(1-2u)$ standing in
   front of the cuspidal product in eq. `(eq:ihara-keystone)` *is* the Ward factor of the mass equation,
   divided by the Jacobian; its only zeros are $t=1$ ($s=0$) and $t=1/2$ ($s=1$), the photon's two Ihara
   poles. *[theorem]* (This is thread check C-iii, landed in Chapter 5's own variables.)
3. **The Bass prefactor and the Ramanujan circle.** Out-degree sum 45, $|E| = 45/2$, $r-1 = 15/2$;
   $\det(I-uB+2u^2I) = (1-u)(1-2u)\times[\text{degree }28]$ with remainder 0; the 28 roots have
   $|u| \in [0.707106781185137, 0.707106781188645]$ against $1/\sqrt2 = 0.707106781186547$ (a
   double-precision root-finder artefact; the exact statement is that each factor $1-au+2u^2$ has root
   product $\tfrac12$ and $a^2 < 8$); $\max|a_f(2)| = 2.639326679491493 < 2\sqrt2 = 2.828427124746190$.
   Möbius exponents of the pencil: $4, -7, 2, 2, 4, 12, 20, 20, 68, 86, 139, 378$ — **not** nonnegative;
   of the linear determinant: $4, 23, 10, 57, 56, 294, 348, \ldots$ — nonnegative integers.
4. **The whole 167 spectrum in the tree coordinate** $\lambda = 2^s + 2^{1-s}$: fourteen cuspidal
   eigenvalues on $\operatorname{Re}s = \tfrac12$ with
   $\tau = 0.530533939054863965, 0.793193516029641054, 1.23104103573682931, 1.39611635683130461,
   1.42373430482308323, 1.94837559874248592, 2.02724835985769800, 2.30099549611942349, 2.77521795256905398,
   2.89226725449446705, 2.97031872180134494, 3.14480575942726879, 3.75766222026967397, 3.88557493371643395$,
   and the photon at $s = 1$ exactly. The golden pair sits at $\tau = 1.94837559874248592$ and
   $3.14480575942726879$, i.e. at $\theta_2 = 1.350511052940$ and $2.179813245556$ — receipt `07/86`
   block (3) and receipt `11_qm/137` block (1), reproduced from Chapter 5's charpoly.
5. **§5.6.1's $\alpha$ equation is Chapter 10's $\Gamma_{\rm eff}$ saddle.** $122 + H(167) = 137$; with the
   Chapter 6 vacuum digits $c = [1,-2,16,-8,-97,113,35,-26]$, $\delta = 0.004133099319359345727533016$;
   the saddle of $z = (122+H) + \operatorname{Tr}[B(zI-B)^{-1}]$ at 400 bits is
   $137.03186702672552044813747760255$ (shift 122) and $137.03599908399999785001934596268$
   (shift $122+\delta$), reproducing THE_PICTURE §9a's exact-polynomial values digit for digit from
   Chapter 5's own §5.6.1 formula; the occupation at the saddle is $0.031867026725520448137$.
6. **Two different splits at 167.** Atkin–Lehner $U_{167}$: $(N_+, N_-) = (13, 2)$, $\operatorname{Tr}U = 11$
   (§5.5.7). Krein eigenvalue-sign split of $B$: $(\#\lambda>0, \#\lambda<0) = (8,7)$ (Ch11 §11.2.5).
   These are different partitions of the 15 cells and must not be conflated.

### C5 — the negatives, re-checked by a second method

**Receipt** `05_brandt_hamiltonian/sage/34_second_method_checks.sage`, output `_out/34_….{txt,json}`.
(a) the $\pi_d$/$N_{B_k}$ negative — growth rates $3$ vs $2$, plus a three-point fit that fails from $d=4$;
(b) the framework-integer negative — the lookup repeated at all four levels (hits 4, 3, 2, 4) and the base
rate re-derived by a 2000-draw simulation (mean 4.283, $P(\ge\text{observed}) = 0.750$);
(c) the angle negative — the algebraic reason and the explicit gaps $0.135$ and $0.926$ in $\cos$;
(d) the pencil negative — the structural obstruction (odd degree sum 45, non-constant symmetrised row sums
$\{3,4,5\}$, odd diagonal entry), independent of the Möbius computation.

---

## (D) Proposed insertions — exact text, tiers, and where. NOT applied.

### D1 — §5.3.3, replacing nothing, appended after line 961 (the "*[open]*" on the period matrix)

> **The period lattice and the real period of $A_f$ (2026-09-07; receipts
> `05_brandt_hamiltonian/sage/31_real_period_of_the_golden_surface.sage`, `32_period_at_200_bits.sage`,
> `32a_bsd_ratio_vs_period.gp`).** The open item above is settled. Sage 10.7 cannot do it —
> `Newform.period` fails on a degree-2 coefficient field and `ModularAbelianVariety` exposes no period map
> — but Cremona's series (Algorithms II.2.10.3, the one Sage's own `Newform.period` runs) works verbatim
> once the coefficients are embedded at each real place first:
> $$P_{f^\sigma}(M) \;=\; \sum_{n\ge1}\frac{a_n^\sigma}{n}\Bigl[(\varepsilon-1)\mu_N^n
> + \mu_{dN}^{\,n}\bigl(\mu_d^{\,nb} - \varepsilon\,\mu_d^{\,nc}\bigr)\Bigr],
> \qquad M = \begin{pmatrix}a&b\\cN&d\end{pmatrix}\in\Gamma_0(N),$$
> $\mu_N = e^{-2\pi/\sqrt N}$, $\mu_{dN} = e^{-2\pi/(d\sqrt N)}$, $\mu_d = e^{2\pi i/d}$, $\varepsilon$ the
> Fricke eigenvalue ($\varepsilon = -a_{167} = +1$ here). With the 42 509 coefficients that 200-bit
> precision demands (PARI `mfcoefs`, 27 s) and the 30 generators of $\Gamma_0(167)$ (largest $|d| = 142$),
> the map $\gamma \mapsto (P_{f_6^{\sigma_1}}(\gamma), P_{f_6^{\sigma_2}}(\gamma))$ generates a rank-4
> lattice $\Lambda \subset \mathbb{C}^2$ — the period lattice of the optimal quotient $A_f$ — of covolume
> $105.895129428408934197651662551$, stable under complex conjugation, with
> $\operatorname{rank}\Lambda^+ = \operatorname{rank}\Lambda^- = 2$ and component group
> $\ker(1+c)/\operatorname{im}(1-c)$ of order $c_\infty = 1$. In the basis of eigen-differentials
> $(2\pi i f_6^{\sigma_1}dz,\ 2\pi i f_6^{\sigma_2}dz)$,
> $\operatorname{covol}(\Lambda^+) = 16.3963530269898279565753688051$. The integral differential lattice is
> not that basis but the inverse different $\mathfrak{d}^{-1}f_6 = (1/\sqrt5)\mathbb{Z}[\varphi]f_6$ — the
> forms $\sum_n \operatorname{Tr}(\lambda a_n)q^n$ are integral exactly for $\lambda \in \mathfrak{d}^{-1}$,
> verified to $10^{-60}$ for $n \le 200$ — and the change of basis has determinant $-1/\sqrt5$ exactly.
> Hence
> $$\boxed{\ \Omega_{A_f} \;=\; \frac{\operatorname{covol}(\Lambda^+)}{\sqrt5}
> \;=\; 7.33267199028673986000288212067\ }$$
> The pipeline was calibrated first: on $37a1$, $43a1$, $53a1$ and $197a1$ the reimplemented series
> reproduces Sage's `Newform.period` to $10^{-28}$, and the lattice generated by the $\Gamma_0(N)$
> generators equals `E.period_lattice()` with ratio $1.000000000000000000$ on all four — including
> $197a1$, of modular degree 10. *[theorem for the series and the different; computation for the numbers,
> 200 bits]*

### D2 — §5.3.3, immediately after D1 (the consequence for Link 3b, Link 12 (ii) and thread check F5)

> **What the period decides (2026-09-07; receipt `05_brandt_hamiltonian/sage/32a_bsd_ratio_vs_period.gp`).**
> Chapter 7 §7.3.1b Link 3b records the number
> $L'(f_6^{\sigma_1},1)L'(f_6^{\sigma_2},1)/\operatorname{Reg} = 7.3326719902867$ in receipt 104's
> normalisation and says "the real period of $A_f$ is what would decompose it". It is that number.
> Recomputing the ratio at 40 digits directly from PARI's Petersson matrix and twisted central values —
> where $L'$ cancels, leaving
> $R(D) = (8\pi^2)^2[\Gamma(1):\Gamma_0(167)]^2\langle f^{\sigma_1},f^{\sigma_1}\rangle
> \langle f^{\sigma_2},f^{\sigma_2}\rangle/\bigl(5|D|\,L(f^{\sigma_1}\!\otimes\chi_D,1)
> L(f^{\sigma_2}\!\otimes\chi_D,1)\bigr)$ — gives
> $$R = 7.332671990286739860002882120671586539937$$
> **identically at every unit-rung Heegner discriminant** $D = -15, -20, -23, -35, -39, -40, -43$ (as it
> must, since $\operatorname{Reg}$ scales by $N(c)^2 = 1$ on unit multiples), and
> $R - \Omega_{A_f} = -4.53\times10^{-45}$, $R/\Omega_{A_f} = 1.000000000000000000000000000000000000000$.
> The two numbers are reached by disjoint routes: $\Omega$ from 42 509 Fourier coefficients integrated
> over a basis of the homology, $R$ from Petersson norms and twisted central values. Birch–Swinnerton-Dyer for $A_f$,
> with the Tamagawa number $c_{167} = 1$ and $|A_f(\mathbb{Q})_{\rm tors}| = 1$ both proved in Sage (thread
> check B4), then reads
> $$\kappa^2\,|\text{Ш}(A_f)| \;=\; \bigl[\mathbb{Z}[\varphi]P : \mathbb{Z}[\varphi]y_K\bigr]^2$$
> where $\kappa$ is the Gross–Zagier normalisation factor of thread check §F (receipt 104's numbers are
> $\kappa = 1$; the choice-free theta-height in $J_0(167)$ is $\kappa = \tfrac12$; the elliptic law
> transported by the modular degree 4 is $\kappa = 2$). The three open unknowns of Link 12 (ii), thread
> check D-1/D-3 and F5 are therefore reduced to **one Diophantine equation**, and its economical solution
> is $\kappa = 1$, $|\text{Ш}| = 1$, index $= 1$ — receipt 104's heights as they stand, trivial Ш, and
> $y_{K_{-20}}$ a generator of the $\mathbb{Z}[\varphi]$-line. Conditional on BSD for $A_f$ and on the
> Manin constant of $A_f$ being 1. *[theorem for the BSD bookkeeping and the reduction; computation, 40
> digits, for $R$ and $\Omega$; identification for reading the economical solution as the true one]*

### D3 — §5.3.3, one clause appended to line 987 (naming the places)

> *(Places named, 2026-09-07.)* Place $\sigma_1$ is the embedding $a_2 \mapsto -\varphi$ — the **matter
> place** of Chapter 7 §7.3.1b Link 1, whose height component is $h_1 = 0.176895449810$ — and $\sigma_2$
> is $a_2 \mapsto 1/\varphi$, the Galois place, $h_2 = 0.141127694506$; this is PARI's embedding order at
> level 167 and the order receipts 104, 137 and 137a use throughout.

### D4 — §5.4.2, appended after the Condition 6 discriminator table (line 2024)

> **The discriminator, extended past the shortlist (2026-09-07; receipt
> `05_brandt_hamiltonian/sage/30_level_selection_census.sage`).** The cavity lock is not only a
> discriminator inside the genus-14 shortlist. Across **all 74 primes $11 \le p < 400$**,
> $N_{B_6}(B_2(p)) = 144$ holds at $p = 167$ **alone** (the neighbours are $163 \to 117$, $173 \to 159$,
> $181 \to 141$, as the table above records; the only other perfect square in the census is
> $N_{B_6}(367) = 361 = 19^2$). For comparison, in the same census $p \equiv 11 \pmod{12}$ holds at 19
> primes, golden closure at 8 ($23, 67, 107, 167, 191, 199, 251, 383$), genus 14 at 3, $\sigma_1 = 4$ at
> 10, $Z_p(1)-H$ a unit fraction at 2 ($23$ and $197$), and no named property in the census has prime set
> exactly the tower $\{167, 197, 263, 349\}$. *[computation]*

### D5 — §5.3.6c, appended after the $\cos^2\theta_q$ table (line 1554)

> **The EM row is the electron anchor (2026-09-07; receipt
> `05_brandt_hamiltonian/sage/29_electron_anchor_is_the_hashimoto_phase.sage`).** In Chapter 7 §7.3.1c the
> lepton ladder variable is $x = m/m_e = 2^s + 2^{1-s}$, and inside the Deligne disc
> $x = 2\sqrt2\cos(\tau\log2)$ puts each mode on the critical line at the resonance phase
> $\theta = \tau\log 2$. The electron anchor is $x = 1$. Its phase is
> $\theta_e = \arccos\bigl(1/(2\sqrt2)\bigr) = 1.209429202888188813642133$,
> $\tau_e = 1.744837513313081981185072$, $\cos^2\theta_e = 1/8$ — **which is the EM row of the table
> above**, because $x_e = 1$ and $-\operatorname{Tr}(a_2(f_6)) = -(1/\varphi - \varphi) = 1$ are the same
> number, and the Hashimoto phase is $\arccos(-\operatorname{Tr}(a_q)/(2\sqrt q))$. So the EM row's Lorentz
> factor $\gamma = \sec\theta = 2\sqrt2$ is exactly the Deligne edge, the minimum of $x = 2^s + 2^{1-s}$ at
> the centre $s = \tfrac12$: the electron sits, in this coordinate, at the golden orbit's own velocity
> angle. Because $\operatorname{Tr}(a_2) = -1$ is a property of $T^2+T-1$ and of nothing else, the
> coincidence is level-independent — it holds at all 8 primes below 400 carrying the golden factor
> ($23, 67, 107, 167, 191, 199, 251, 383$; at $251$ the golden eigenspace is 4-dimensional and the
> statement is about the 2-dimensional case). **A distinction that must travel with the table:** the
> $\cos^2$ of this table is the phase of the *orbit trace*, a rational number, while the thread's Satake
> angles $\theta_2 = 1.350511052940$ and $2.179813245556$ (receipt `11_qm/137`) are the phases of the two
> *eigenvalues* separately. They are different angles, related by
> $\cos\theta_{\rm orbit} = -(\cos\theta_1 + \cos\theta_2)$; the orbit phase coincides with an eigenvalue
> phase only when $a_p = 0$. At the eigenvalue level the only rational $\cos^2 = \lambda^2/(4q)$ in the
> whole tower are the photon $\lambda = q+1$ at every level and, at the electron level 197 alone,
> $\lambda = -2$ with $\cos^2 = 1/2$, $\theta/\pi = 3/4$. *[theorem for the angles; computation for the
> census; identification for the velocity reading]*

### D6 — §5.5.4, appended after "Photon is free." (line 2552)

> *Wording (2026-09-06 steer).* The cell is extremal Kerr: its Hawking temperature is exactly zero
> (Chapter 4 §4.1.9) and there is no bath anywhere in the framework. Where a later chapter writes a
> "temperature" for this operator it means the reciprocal of a **cost per flip**: $u = \varphi^{-n}$ is the
> hopping strength at depth $n$, $-\log u = n\log\varphi$ is that depth in golden folds, and $t = 2^{-s}$
> is the same depth in bits at the place 2, with $s = 1$ the photon ($u = 1/3$, where the cost per flip
> equals the graph's own entropy per flip $\log 3$) and $s > 1$ the leptons ($u < 1/3$). §5.5.4's
> "energy = the cells flipping" is that statement already; every quantity in the chain is a logarithm of a
> count.

### D7 — §5.5.1, appended after the four bullets (line 2432)

> **$H$ is the Wilson fermion's Laplacian (2026-09-07; receipt `05_brandt_hamiltonian/sage/33`, and
> `CONNECT_CH10_OPUS_2026-09-06.md` C2).** The lepton mass kernel of Chapter 7 §7.3.1c is
> $K = I - uB_2(p)$ with hopping $u = \varphi^{-n} = m_e/m$, and $K = (1-3u)I + uH$ **exactly** with this
> section's $H = 3I - B$, over $\mathbb{Q}[u]$ at $167, 197, 263, 349$. So $H$ is the hopping Laplacian of
> a Wilson fermion on the isogeny graph; the critical hopping is
> $\kappa_c = 1/\lambda_{\rm Perron} = 1/3$ at every level (the photon eigenvalue of §5.3.2, exact:
> $\operatorname{charpoly}(3) = 0$), the Ward factor $1 - 3u = 1 - \kappa/\kappa_c$ vanishes there, and the
> Wilson bare mass $a\,m_W = \tfrac12(x-3)$ vanishes exactly at the photon $x = 3$. The muon and tau sit at
> $\kappa/\kappa_c = 0.0145090$ and $0.00086276$. *[theorem for the identity and $\kappa_c$; computation
> for the values; identification for the Wilson reading]*

### D8 — §5.3.8, appended after the walk-count list (line 1690)

> **The walk counts are sums of prime flip-orbit counts (2026-09-07; receipts
> `05_brandt_hamiltonian/sage/28`, `11_qm_brandt_arithmetic/sage/170`).** Because $B_2(p)$ is a
> nonnegative integer matrix, Bowen–Lanford gives
> $1/\det(I - uB_2(p)) = \prod_{d\ge1}(1-u^d)^{-\pi_d}$ with $\pi_d$ the number of prime **directed**
> flip-orbits of length $d$, and therefore
> $$\sigma_k \;=\; \operatorname{tr}(B_2(p)^k) \;=\; \sum_{d\mid k} d\,\pi_d .$$
> At 167 the $\pi_d$ are $4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881$ for
> $d = 1,\ldots,12$ (Möbius inversion, the $45\times45$ labelled-edge matrix, and brute-force enumeration
> up to $d = 6$ all agree), so $\sigma_1 = \pi_1 = 4$, $\sigma_2 = \pi_1 + 2\pi_2 = 4 + 46 = 50$,
> $\sigma_3 = \pi_1 + 3\pi_3 = 4 + 30 = 34$, $\sigma_4 = \pi_1 + 2\pi_2 + 4\pi_4 = 50 + 228 = 278$. The
> non-backtracking counts $N_{B_k}$ are a *different* family: they belong to the Bass pencil, grow like
> $2^k$ where the $\pi_d$ grow like $3^d/d$, and the only exact link between the two is the change of
> variable $u = t/(1+2t^2)$ under which $\det(I-uB) = \det(I-tB+2t^2I)/(1+2t^2)^H$. **Clean negative,
> recorded so it is not re-tried:** none of $34, 50, 97, 133, 137, 144, 240, 264, 273, 278, 1836$ occurs
> among the $\pi_d$ ($d \le 20$) or their partial sums, and the number of framework-named integers that do
> occur (4) is exactly the base rate (expected 4.257; simulation mean 4.283, $P = 0.75$). *[theorem for
> Bowen–Lanford and the divisor sum; computation for the counts and the census]*

### D9 — §5.4.5, appended after the tower-selection paragraph (line 2272)

> **The muon mass over-determines its level (2026-09-07; receipt
> `05_brandt_hamiltonian/sage/30_level_selection_census.sage`).** The curve route selects the tower from
> arithmetic. There is a second, independent over-determination, in the direction of the measured mass.
> Holding Chapter 7 §7.3.1c's inputs fixed — $b = 144/13$, $c = 3/13$, digits
> $[0,-1,-22,35,9,-85,-53,116]$ — and solving the fixed point
> $n = b + \delta + c\,[Z_p(\varphi^n) - H(p)]$ at **every** prime $11 \le p < 400$ on the exact rational
> resolvent $Z_p - H = -H + x\,cp'(x)/cp(x)$, the level $p = 263$ reproduces the PDG muon mass
> $105.6583755 \pm 0.0000023$ MeV to $2.1\times10^{-13}$ of one PDG bar, and **no other level in the census
> comes within 240 bars** (the nearest are $239$ at $-241.7\sigma$ and $257$ at $-245.2\sigma$). The gas
> term is worth $2.6\times10^{-3}$ in $n$, i.e. $1.3\times10^{-3}$ in the mass, and the measurement is
> $2.2\times10^{-8}$ — which is why the level is fixed. The tau does not discriminate at present
> precision: with $b = 305/18$, $c = 33/46$, its PDG bar of $0.12$ MeV admits 20 of the 74 levels within
> $1\sigma$ (level 349 itself at $2.6\times10^{-16}\sigma$). This is a consistency statement, not a
> derivation of $263$: $b$, $c$ and the digits are inputs attached to that level. *[computation,
> conditional on those inputs]*

### D10 — §5.5.5, the B1 correction, verbatim in §B above

### D11 — §5.3.6, the B2 correction, verbatim in §B above

---

## (E) The single strongest connection

**§5.3.3's declared-open item — "the complex period matrix of $A_f$ is not computed here" — is closed, and
the number that comes out is the number Chapter 7 §7.3.1b Link 3b could not name: the real period of the
golden surface is $\Omega_{A_f} = 7.33267199028673986000288212067$, equal to the Link 3b BSD ratio
$L'(f_6^{\sigma_1},1)L'(f_6^{\sigma_2},1)/\operatorname{Reg}$ to 40 digits.**

The two sides are reached by disjoint routes from the same form — one a period integral over homology,
the other a Petersson norm together with twisted special values. The period side: 42 509 exact PARI Fourier coefficients of
$f_6$ embedded at the two real places, Cremona's period series run over the 30 generators of
$\Gamma_0(167)$ at 200 bits, giving a rank-4 conjugation-stable lattice $\Lambda\subset\mathbb{C}^2$ with
$c_\infty = 1$ and $\operatorname{covol}(\Lambda^+) = 16.3963530269898279565753688051$ in the
eigen-differential basis, divided by $\sqrt5$ — the determinant of the change of basis to the integral
differential lattice $\mathfrak{d}^{-1}f_6$, the inverse different of $\mathbb{Q}(\sqrt5)$, verified by
the integrality of $\operatorname{Tr}(a_n/\sqrt5)$ and $\operatorname{Tr}(\varphi a_n/\sqrt5)$ to
$10^{-60}$. The L-side: PARI's Petersson matrix and twisted central values at seven Heegner discriminants,
giving $R = 7.332671990286739860002882120671586539937$ identically at every one of them. Difference
$R - \Omega = -4.53\times10^{-45}$; quotient $1.000000000000000000000000000000000000000$.

The consequence is the equation
$$\kappa^2\,|\text{Ш}(A_f)| \;=\; \bigl[\mathbb{Z}[\varphi]P : \mathbb{Z}[\varphi]y_K\bigr]^2 ,$$
which collapses three separately-open items — thread check F5 (the height normalisation factor for $A_f$),
D-1 (the real period), D-3 (Ш) and Link 12 (ii) (the index of $y_K$) — into one Diophantine relation whose
economical solution is $\kappa = 1$, $|\text{Ш}| = 1$, index $=1$.

**Tier.** *Theorem-grade* for the period series (Cremona II.2.10.3, the algorithm Sage's own
`Newform.period` implements), for the inverse-different basis change ($|\det| = 1/\sqrt5$, exact algebra),
and for the BSD bookkeeping that turns the equality into $\kappa^2|\text{Ш}| = \text{index}^2$.
*Computation-grade*, 200 bits and 40 digits, for $\Omega$ and $R$, with the whole pipeline calibrated
against Sage's `period_lattice()` on four elliptic curves of prime conductor (ratio exactly
$1.000000000000000000$ at modular degrees 2, 2, 2 and 10) and against Sage's `Newform.period` to
$10^{-28}$. *Identification-grade* for reading the economical solution as the true one, and conditional in
any case on BSD for $A_f$ and on the Manin constant of $A_f$ being 1.

Receipts: `05_brandt_hamiltonian/sage/31_real_period_of_the_golden_surface.sage`,
`32_period_at_200_bits.sage`, `32a_bsd_ratio_vs_period.gp`; outputs `_out/31_….txt`, `_out/32_….txt`,
`_out/32a_….txt`, plus `_out/32_omega.gp`.

**The runner-up**, on a different axis: **§5.3.6b/§5.3.6c's EM row is the electron anchor.**
$\theta_{EM} = \arccos(1/(2\sqrt2)) = \tau_e\log2$ exactly, $\cos^2 = 1/8$, $\gamma = 2\sqrt2$ = the
Deligne edge, level-independent across the 8 golden-$\varphi$ primes below 400 because the mechanism is
$x_e = 1 = -\operatorname{Tr}(a_2(f_6))$. Tier: theorem for the equality of the two angles, computation for
the census, identification for "the electron sits at the golden orbit's velocity angle". Receipt
`05_brandt_hamiltonian/sage/29`.

---

## (F) The period attempt — what was obtained, what was not, and why

**What Sage cannot do, confirmed.** `Newform.period(M)` raises
`TypeError: unsupported operand parent(s) for *: 'Number Field in a0 with defining polynomial x^2 + x - 1'
and 'Real Field with 60 bits'` — its final sum multiplies the number-field coefficients by real quantities.
`ModularAbelianVariety` exposes `lattice()`, `homology()`, `lseries()`, `modular_degree()`,
`rational_torsion_subgroup()`, `tamagawa_number()` and no period map. Both confirmed (thread check C-ii
found the same).

**What was obtained.**

1. **The algorithm, reimplemented and calibrated.** Sage's `Newform.period` source is Cremona
   II.2.10.3; the only obstruction is the coefficient arithmetic, so the fix is to embed
   $a_n \in \mathbb{Z}[\varphi]$ at each real place first. Calibration on four elliptic curves of prime
   conductor:

   | curve | $N$ | $\varepsilon(W_N)$ | $a_N$ | mod. deg. | #gens | $T$ | $\max|$mine $-$ Sage$|$ | covol(mine) | covol(`period_lattice`) | ratio |
   |---|---|---|---|---|---|---|---|---|---|---|
   | 37a1 | 37 | $+1$ | $-1$ | 2 | 9 | 2137 | $3.84\times10^{-28}$ | 7.33813274078957674 | 7.33813274078957674 | 1.000000000000000000 |
   | 43a1 | 43 | $+1$ | $-1$ | 2 | 9 | 2760 | $3.39\times10^{-28}$ | 7.45482141768454280 | 7.45482141768454280 | 1.000000000000000000 |
   | 53a1 | 53 | $+1$ | $-1$ | 2 | 11 | 3152 | $1.04\times10^{-28}$ | 7.22173606485792426 | 7.22173606485792426 | 1.000000000000000000 |
   | 197a1 | 197 | $+1$ | $-1$ | 10 | 35 | 30169 | $8.84\times10^{-28}$ | 4.52919670868851846 | 4.52919670868851846 | 1.000000000000000000 |

   The ratio is 1 even at modular degree 10, so the lattice generated by $P_f$ over the $\Gamma_0(N)$
   generators is the full period lattice of the optimal curve, not a sublattice.

2. **The golden surface.** $N = 167$, 30 generators, largest $|d| = 142$, $\varepsilon = -a_{167} = +1$,
   $T = 42\,509$ terms at 200 bits (21 456 at 96 bits in receipt 31; the two agree to 28 digits).
   The 30 period pairs are printed in the receipts; ten of them vanish (generators whose homology
   class is trivial), and the rest span a rank-4 lattice:

   | quantity | value |
   |---|---|
   | $\operatorname{covol}(\Lambda)$ in $\mathbb{R}^4$ | 105.895129428408934197651662551 |
   | conjugation matrix $C$ on the basis | $[0,0,-1,0;\ -1,-1,1,-1;\ -1,0,0,0;\ 0,0,0,1]$, $C^2 = I$ |
   | $\operatorname{rank}\Lambda^+ / \Lambda^-$ | 2 / 2 |
   | $\operatorname{covol}(\Lambda^+)$, eigen-differential basis | 16.3963530269898279565753688051 |
   | $c_\infty = |\ker(1+C)/\operatorname{im}(1-C)|$ | 1 |
   | change of basis to $\mathfrak{d}^{-1}f_6$ | $\det = -1/\sqrt5 = -0.4472135954999579392818347$ |
   | **$\Omega_{A_f}$** | **7.33267199028673986000288212067** |

3. **The independent confirmation.** $R(D) = 7.332671990286739860002882120671586539937$ at
   $D = -15, -20, -23, -35, -39, -40, -43$ (all seven identical, as required since $\operatorname{Reg}$
   scales by $N(c)^2 = 1$ on unit multiples), $R - \Omega = -4.53\times10^{-45}$.
   Also printed there, at 40 digits: $L'(f_6^{\sigma_1},1) = 0.8196422835773049284393067787652249674145$,
   $L'(f_6^{\sigma_2},1) = 1.116700773063323278019122923398012893234$, product
   $0.9152951717061640550440780345082201993069$;
   $\operatorname{Reg} = 5h_1h_2 = 0.1248242350017311999489445009211729898140$ at every unit rung; and the
   per-place heights $h_1, h_2$ at $D = -15$ ($0.06756804937\ldots, 0.36947710097\ldots$),
   $D = -20,-23,-35,-39$ ($0.17689544981\ldots, 0.14112769450\ldots$), $D = -43$
   ($0.46311830005\ldots, 0.05390598254\ldots$) — reproducing receipt 104's table to 40 digits, including
   the $\varphi^{\pm2}$ rung structure.

**What was not obtained, and why.**

* **$|\text{Ш}(A_f)|$ and the index separately.** The computation delivers the *product relation*
  $\kappa^2|\text{Ш}| = \text{index}^2$, not the individual factors. Separating them needs either a
  Kolyvagin bound on Ш made explicit at this level, or an independent determination of $\kappa$ for a
  two-dimensional modular abelian variety with a non-principal induced polarisation (thread check F5's
  open item, unchanged in kind).
* **$|A_f^\vee(\mathbb{Q})_{\rm tors}|$.** Still not exposed by Sage; assumed 1 above, as in thread check
  B4. If it is not 1 the right-hand side of the relation acquires that factor.
* **The Manin constant of $A_f$.** For elliptic curves of prime conductor it is 1 (and the calibration
  confirms the consequence numerically); for $A_f$ it is conjectural. If it is $c \neq 1$ then
  $\Omega_{A_f}$ above is $c$ times the true Néron period and the relation becomes
  $c\,\kappa^2|\text{Ш}| = \text{index}^2$.
* **Subvariety versus quotient.** $\Omega$ here is the period of the optimal **quotient**
  $A_f = J_0(167)/I_fJ_0(167)$ — the object the modular parametrisation and the standard BSD statement
  use. Sage's `167a` is the abelian **subvariety**; the two are isogenous and their BSD data differ by
  compensating factors. This is the same ambiguity thread check F5 names, and it is what $\kappa$ absorbs.
* **The point $P$ itself.** Not constructed; only the index relation is obtained. §5.3.3's other open
  clause ("the point $P$ itself is not constructed") stands.

**Runtime and load.** Receipt 31: 15.1 s total (calibration included). Receipt 32: 32.3 s (26.8 s of which
is `mfcoefs(42509)`). Receipt 32a: under a minute in PARI at 40 digits. Checkpoints were appended to
`_out/31_….jsonl` and `_out/32_….jsonl` at every stage. No run exceeded two minutes; `@parallel` was not
needed.

---

## Receipts written by this dispatch (all new; nothing outside `05_brandt_hamiltonian/sage/` and this file was created or modified)

| receipt | output | what it establishes |
|---|---|---|
| `05_brandt_hamiltonian/sage/28_theorem_16K_directed_euler_product.sage` | `_out/28_….{txt,json}` | the sector factorisation of $\det(I-vB)$; the two local objects at $q=2$ (linear = Frobenius trace, pencil = Frobenius); $\pi_d$ three ways at four levels; $\operatorname{tr}(B^k) = \sum_{d\mid k}d\pi_d$; $\pi_d$ vs $N_{B_k}$ vs Ihara; the framework-integer census with base rate |
| `05_brandt_hamiltonian/sage/29_electron_anchor_is_the_hashimoto_phase.sage` | `_out/29_….{txt,json}` | $\cos^2\theta_q = 1/8, 1/12, 1/5, 25/28$ from the matrices; $\tau_e\log2 = \theta_{EM}$ exactly; $\sec\theta_e = 2\sqrt2$; the 8 golden-$\varphi$ levels all with trace $-1$; the rational-$\cos^2$ census; the two angles distinguished |
| `05_brandt_hamiltonian/sage/30_level_selection_census.sage` | `_out/30_….{txt,json}` | the 74-prime census (17 columns); 16 named-property counts; $N_{B_6}=144$ unique; the Krein signature across the tower; the muon and tau Banach equations solved at every level |
| `05_brandt_hamiltonian/sage/31_real_period_of_the_golden_surface.sage` | `_out/31_….{txt,json,jsonl}` | the period series reimplemented and calibrated on 37a1, 43a1, 53a1, 197a1; the golden surface's period lattice at 96 bits; $c_\infty$; the first value of $\Omega$ |
| `05_brandt_hamiltonian/sage/32_period_at_200_bits.sage` | `_out/32_….{txt,json,jsonl}`, `_out/32_omega.gp` | $\Omega$ at 200 bits; the integral differential lattice $\mathfrak{d}^{-1}f_6$ and its $-1/\sqrt5$ basis change |
| `05_brandt_hamiltonian/sage/32a_bsd_ratio_vs_period.gp` | `_out/32a_….txt` | $R(D)$ at 40 digits at seven Heegner $D$; $R = \Omega$ to $4.5\times10^{-45}$; the BSD relation $\kappa^2|\text{Ш}| = \text{index}^2$ |
| `05_brandt_hamiltonian/sage/33_chapter5_touch_points.sage` | `_out/33_….{txt,json}` | $I-uB = (1-3u)I+uH$; the Ward = Eisenstein identity; the Bass prefactor $15/2$ and the 28 Ramanujan-circle roots; the whole spectrum in $s$; the $\alpha$ saddle at 400 bits from §5.6.1; the two splits |
| `05_brandt_hamiltonian/sage/34_second_method_checks.sage` | `_out/34_….{txt,json}` | second methods for all four negative verdicts |

**Verdict counts.** Section (A): 30 map entries — 1 ALREADY STATED, 3 ALREADY STATED/EXTENDS,
11 CONSISTENT, 3 CONSISTENT/EXTENDS, 1 CONTRADICTS, 11 EXTENDS. Section (B): 2 genuine errors with
corrected sentences (B1, B2), 1 closed open item (B3), 1 checked-and-holds (B4), 1 consistent-but-unnamed
(B5), 1 dangling cross-reference (B6), 1 additive strengthening (B7). Section (C): **35 hypotheses
registered before their runs — 0 falsified**; 4 are clean negatives (receipt 28 H4 and H5, 29 H6, 33 H3b),
each re-checked by a second method in receipt 34; 1 was registered UNKNOWN (31 H4) and resolved to a
definite value; the remaining 30 hold as predicted. Section (D): 11 proposed insertions, none applied.
