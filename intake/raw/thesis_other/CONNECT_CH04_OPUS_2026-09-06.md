# CONNECT_CH04 — where the 2026-09-06 chemical/height/Banach thread touches Chapter 4

Date: 2026-09-06. Chapter: `04_substrate/chapter.md` (7166 lines).
Receipts written by this dispatch: `04_substrate/sage/61`–`67` with `_out/*.txt` and `_out/*.json`.
Nothing in any chapter, note or write-up was edited. Nothing was committed. Nothing under
`16_riemann_hypothesis/` was run or written (two verification JSONs there were named in the
coordinator's addendum as READ-only and were not needed — the shell data was rebuilt from
`04_substrate/sage/33` and `42`'s own convention instead, and is recomputed exactly in receipt 65).

A note on vocabulary, per the 2026-09-06 steer: the coordinate `s` is **not** a temperature here.
The cell is extremal Kerr, its Hawking temperature is exactly zero (§4.1.9, "the cells do not
evaporate"), and there is no bath. `s` is read throughout as **depth in bits / cost per flip**,
`-\log u = n\log\varphi` at the place 2. "Temperature" appears below only inside quotations of
Hartnoll–Yang or of Lu–Mei–Pope's Frolov–Thorne parameter, and is marked as such.

---

## (0) What was read, with line ranges

**The thread, in full.**

| source | range | note |
|---|---|---|
| `07_mass_spectrum/chapter.md` | 779–1391 | §7.3.1 through the start of §7.3.2: Links 1–14, §7.3.1b, §7.3.1c, all tables |
| `04_substrate/chapter.md` | 4531–4819 | §4.5.2d whole, including today's paragraph at 4754–4802 |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | whole (7197 bytes) | |
| `cell_action_lepton_audit.md` | whole (12329 bytes) | |
| `02_background_sm_precision/chapter.md` | 911–1050 | the three named sections |
| `11_qm_brandt_arithmetic/sage/_out/137_chemical_potentials_and_heights.txt` | whole, 41 lines | |
| `11_qm_brandt_arithmetic/sage/_out/137a_twisted_root_numbers.txt` | whole, 36 lines | |
| `07_mass_spectrum/sage/_out/77_banach_variable_is_the_hecke_temperature.txt` | whole, 12 lines | |
| `experiments/sage/_out/cell_action_lepton_audit_check.txt` | whole, 14 lines | |
| `experiments/sage/_out/lepton_banach_chemical_ricci.json` | both `rows` in full, all 119 `checks` | |

**Chapter 4, whole, 1–7166**, in these passes (every line of the file was read; the ranges overlap
by design at the seams): 1–310, 310–700, 700–1100, 1100–1300, 1300–1600, 1600–1870, 1861–1905,
1900–2100, 2100–2470, 2470–2700, 2700–2960, 2960–3410, 3410–3690, 3686–3736, 3730–3990, 3990–4200,
4200–4535, 4531–4819, 4819–5060, 5060–5350, 5344–5386, 5380–5700, 5700–5960, 5946–5995, 5990–6200,
6196–6232, 6225–6440, 6440–6690, 6686–6735, 6730–7000, 7000–7166.

Nothing on the must-not-skip list was skipped: §4.1.2 (116–200), §4.1.4 (513–564), §4.1.4c (564–654),
§4.1.4d (1861–2225), §4.3.4 (3180–3219), §4.5.2b (3684–4144), §4.5.2c (4144–4531), §4.5.2d (4531–4819),
§4.5.3 (4819–4831), §4.5.6 (5053–5344), §4.6 whole (5344–6818) including §4.6.3 (5539–5638),
§4.6.6 (5755–5946), §4.6.7 (5946–6586) with Lemmas A/B/L, Theorems C/F/G/H/P and the direction note,
§4.6.8, §4.6.9, and the seam items (i)–(xix) at 932–1793.

**Existing Sage corpus searched before writing anything** (rebuild rule): `04_substrate/sage/`
(01–60 listed; 15, 21, 22, 23, 24, 26, 28, 32, 33, 35, 36, 42, 44–53 inspected),
`11_qm_brandt_arithmetic/sage/` (114–137a; **124 read in full** — it is the flow whose exact update
rule receipt 61 stands on; 121–135b headings read), `experiments/sage/ch04_substrate/`
(236–241 listed; **236g read in full** — it is the W-entropy receipt 64 stands on),
`experiments/sage/lepton_banach_chemical_ricci.sage` (**the `curvature_tangent` function read in
full** — it is the tangent receipt 61 stands on), `07_mass_spectrum/sage/07`, `77`.
The corpus files this dispatch's work stands on, named: `11_qm_brandt_arithmetic/sage/124_exact_kappa_star_algebraic.sage`
(the exact flow map), `experiments/sage/lepton_banach_chemical_ricci.sage` (the Banach tangent),
`experiments/sage/ch04_substrate/236g_munch_W_entropy.sage` (the W-entropy convention),
`04_substrate/sage/33_shell_structure_per_node.sage` and `42_e8_even_norms_sign_change.sage`
(the Elser–Sloane matrix and the two-shell convention).

---

## (A) The map

Every place in Chapter 4 the thread touches. `file:line` is `04_substrate/chapter.md`.

| # | line | the chapter's sentence (quoted) | relation | why |
|---|---|---|---|---|
| A1 | 4754–4778 | "In the arithmetic normalisation (centre $s=1$) the local factor of a weight-2 $L$-function at $p$ is $[(1-\alpha_p p^{-s})(1-\beta_p p^{-s})]^{-1}$, and each Satake parameter is one boson mode of energy $\log p$ with chemical potential $\mu = \log\alpha_p/s$"; the two-row sector table; "the Deligne bound *is* the statement that the massive modes' chemical potentials are imaginary" | **ALREADY STATED** | This paragraph is the thread's own Chapter 4 home; Link 13 cites it by name. |
| A2 | 4771–4774 | "A real chemical potential belongs to the photon sector alone, and at $s=1$ its two modes sit at $\mu = \log p = \varepsilon_p$ — the Bose–Einstein threshold … and at $\mu = 0$, Julia's neutral gas." | **EXTENDS** | Receipt 62 (3) shows these two points are exactly the two zeros of the Ward/Eisenstein factor $(1-t)(1-2t) = 1-3u$ at the place 2, i.e. $s=1$ and $s=0$, exchanged by $s\to 1-s$ with fixed point $s=\tfrac12$ where $x = 2\sqrt2$. |
| A3 | 4779–4795 | "$p_0/p_1 = 2+\sqrt3 = \cot\frac{\pi}{12}$ … $2+\sqrt3$ is the fundamental unit of $\mathbb{Q}(\sqrt3)$: the bias the Gibbs model needs, $\log(2+\sqrt3) = 1.316957896924817$, is the regulator" | **EXTENDS** | Receipt 63 (2) gives the closed form the chapter leaves as a decimal, and (3) puts this direction into a one-parameter family in which the cell's own extremality direction is the $\mathbb{Q}(\sqrt5)$ member. |
| A4 | 4791–4793 | "The lepton ladder's rung is the corresponding quantity for $\mathbb{Q}(\sqrt5)$: $\log\varphi$ per rung in mass, $2\log\varphi$ per rung in height" | **EXTENDS** | Receipt 63 (2): the Bloch direction with $\cos\theta = 1/\sqrt5 = r_0/a$ (§4.1.2) has Gibbs odds exactly $\varphi^2$ and bias exactly $2\log\varphi$ — the height rung is a Gibbs bias of a named direction of the cell, not only an analogy. |
| A5 | 4796–4802 | "Dirichlet's class number formula makes the residue of a number field's zeta function … the class number times the regulator … Birch–Swinnerton-Dyer makes the leading coefficient of $L(A_f,s)$ at its central zero the period times the Néron–Tate regulator" | **ALREADY STATED** | The pairing Links 3b and 13 rest on. |
| A6 | 4725–4753 | "the reverse relative entropy $\mathcal{R}(f) = -\sum_i \pi_i\log f_i$ … $\frac{d\mathcal R}{dt} = -\frac12\sum_{i,j}c_{ij}\frac{(f_i-f_j)^2}{f_if_j} \le 0$ … the Ricci-flow and UV/IR entropy interpretations in §4.6 can be tested against these formulas once their evolving measure and generator are fixed." | **EXTENDS** | Receipt 64 fixes the generator and the measure and does the test: $\pi \propto 1/w_i$ exactly, $c_{ij}=c_{ji}$ exactly, and the dissipation identity holds exactly in $\mathbb{Q}$ at five random densities. |
| A7 | 425–433 | "The Hartnoll-Yang primon gas grows through the cascade … the golden sector contributes zero at $s=1$ (rank 1, forced vanishing — these are the MATTER modes)" | **CONSISTENT** | Link 13(ii): "at the centre $s = 1$ … the golden factor has its simple zero"; and Link 14: the root number is $(D/167)$. Note the precision item B4 below on "rank 1". |
| A8 | **5710–5731** | "$Z_p(q) = \sum_i \frac{1}{1-q\lambda_i}$ … $n_i = \frac{q\lambda_i}{1-q\lambda_i} = \frac{1}{e^{\varepsilon_i}-1}$, $\varepsilon_i = -\ln(q\lambda_i)$ … $Z_p$ diverges as $q\to 1/3$, a Bose-Einstein **condensation onto the photon**" | **ALREADY STATED, in a different letter** | Receipt 67: the chapter's $q$ **is** the thread's $u = 1/x$, and $Z_p(x) - H = \sum_a n_a$ exactly. §4.6.5's occupation numbers are the summands of the lepton mass equation; the condensation point $q = 1/3$ is the Ward zero $1-3u = 0$. This is the strongest connection found — see (E). |
| A9 | 5496–5502 | "the **resolvent** $\operatorname{Tr}[B(\beta I - B)^{-1}] = \sum_k\sigma_k/\beta^k$ … at $\beta = 137$ both sides equal $0.031875065404$ to machine precision — the $\alpha$ partition shift" | **EXTENDS** | Receipt 67 reproduces $0.031875065404381$ at $u = 1/137$ as $\sum_a n_a$, the total occupation of §4.6.5's gas: the $\alpha$ correction and the lepton correction are one function at two values of $u$. |
| A10 | 6942–6980 (§4.7.2) | "Running the Banach resolvent $\beta\mapsto 137 + \operatorname{Tr}[B_2(p)(\beta I - B_2(p))^{-1}]$ at EVERY prime … the particle levels sit below the Dirac envelope" | **CONSISTENT** | Same functional as §7.3.1c's $Z_p - H$; §4.7.2 evaluates it in $\beta$ at fixed $\beta$, §7.3.1c evaluates it self-consistently at $\beta = \varphi^{n}$. |
| A11 | 5310–5328 | "The framework's Ward identity is the **row-sum conservation** $B_2(167)\mathbf1 = 3\mathbf1$ … (i) it **protects the photon** … (ii) … forces $H = 3I-B_2\succeq0$ … (iii) it **IS time**" | **EXTENDS** | The audit note's $K\mathbf1 = (1-3u)\mathbf1$ is the determinant face of exactly this row sum; receipt 62 (3) shows $1-3u$ is the reciprocal $p=2$ local factor of $\zeta(s)\zeta(s-1)$, i.e. the photon's own Euler factor. |
| A12 | 1422 | "the stationary measure of $P = B/3$ is $1/w$, putting mass $\tfrac12$ and $\tfrac13$ — that is, $2/\lvert\mathrm{Aut}\rvert$ — on the corners" | **CONSISTENT** | Receipt 64 (1): $\pi = (3,6,6,6,6,6,6,6,6,6,6,2,6,6,6)/83$, i.e. $\propto 1/w$ with $w=(2,1,\dots,1,3,1,1,1)$; and the chain is reversible, $c_{ij}=c_{ji}$. |
| A13 | 5755–5790 (§4.6.6) | "the curvature step $1/(q+1)$ is generic to any $(q+1)$-regular graph — the $1/3$ on $B_2(167)$ follows from $q = 2$ … Each force's curvature quantum is the reciprocal of its Hecke degree" | **EXTENDS** | Receipt 62 (2): at every force frequency $q$, $x_q(1) = q+1$ and $u = 1/x_q(1) = 1/(q+1)$ — the Ollivier curvature quantum **is** the value of the flip cost $u$ at the photon's depth $s = 1$. |
| A14 | 6015–6022 (Theorem C) | "the curvatures of the 19 edges … are, exactly: $+\tfrac13$ on $(0,1),(7,8),(7,13),(8,13)$; $0$ on $(2,11),(3,4),(3,6),(4,5),(5,6),(9,12)$; $-\tfrac13$ on $(4,8),(6,7),(10,14),(13,14)$; $-\tfrac23$ on $(1,2),(1,3),(2,9),(5,10),(9,10)$" | **CONSISTENT** | Receipt 61 reproduces all nineteen exactly with its own PPL transport code, edge for edge. |
| A15 | 6205–6212 (Theorem P) | "at $167, 197, 263, 349$ the weighted mean curvature starts at exactly $-3/20, -5/18, -26/99, -13/42$" | **CONSISTENT + EXTENDS** | Receipt 61 reproduces all four; and they are framework fractions: $-n_c/(\sigma_1 S)$, $-S/h(E_7)$, $-2N_+/(n_c^2\beta_0)$, $-N_+/(n_c\dim G_2)$. |
| A16 | 5946–5990 (§4.6.7 attractor) | "$\dot T_{ij}$ … is the surgery an attractor flow in FKS's sense" and the whole exact-map apparatus of receipts 121–124 | **CONTRADICTS, in a precise and repairable sense** | Receipt 61: the Banach note's tangent and the flow's tangent are **different matrices**, $V - \dot W = \operatorname{diag}(\text{local}_i - \bar\kappa_w)\,B$ exactly. See B1. |
| A17 | 1900–1912 (§4.1.4d) | "$T_i = \frac{3\sqrt5}{2\pi}$, $c_i = \tfrac45 J_i$, $S_{\rm BH} = \frac{2\pi}{\sqrt5}J_i$" and the three closed forms | **CONSISTENT** | Receipt 62 (1) recomputes the whole $d = 4\ldots16$ table from $(r_0/a)$ and reproduces $c=12J$ at $d=4$, $c=6J$ at $d=5$, and the cell's row. |
| A18 | 2216–2218 | "$e^{-m/T_i} = e^{-2\pi m/(3\sqrt5)} = (0.3919)^m$; $1/T_i = 0.9366$ is not $2\log\varphi = 0.9624$. Recorded as a negative against the golden ladder" | **ALREADY STATED (negative), re-verified** | Receipt 62 H2 and receipt 66 (3): difference $-0.025781686$; and $2\log\varphi$ is not algebraic (Baker), so no algebraic identity exists. |
| A19 | 129–146 (§4.1.2) | "$\frac{r_+}{a} = \frac{1}{\sqrt{d-3}} = \frac1{\sqrt5}$ … **Only at $d = 8$ is the extremality ratio the golden $1/\sqrt5$**" | **EXTENDS** | Receipt 63: $\cos\theta = 1/\sqrt5$ is the unique Bloch direction with $p_0p_1 = \cos^2\theta$, its Gibbs odds are $\varphi^2$, its bias is the height rung $2\log\varphi$, and $\sin^2\theta = 4/5 = c_i/J_i$. |
| A20 | 2185–2190 | "The minimal solution $J_i = S = 5$ gives $D = -20$, $h(-20) = 2$ — the discriminant of the Heegner point $y_{-20}$ that generates the golden ladder (Chapter 7 §7.3.1)" | **ALREADY STATED** | $D=-20$ is exactly the thread's rung-0 discriminant: receipt 137 block (5) gives $\sqrt{\lvert D\rvert}L = 11.040519369260 / 4.185758824756$ there. |
| A21 | 1697–1706 (item xviii) | "the CM cosmologies of this subsection, which are the cells, are the zeros of the chirality sector's half-integral form, and the CM points that generate its rational group … are its units" | **ALREADY STATED** | The Chapter 4 home of Links 8–10 and 14. |
| A22 | 1657–1695 (item xvii) | "Their ramified primes are $2, 3, 7, 5$ — the framework's electromagnetic, strong, gravitational and weak Hecke frequencies … the electromagnetic frequency is the prime at which the flat universe's time torus has its one degree-2 endomorphism" | **EXTENDS** | The whole Banach construction of §7.3.1c lives at the **one place 2**, which is this ring's ramified prime; and its symmetry $s\to1-s$ has the same order 2 as the time corner's automorphism $\eta\mapsto i\eta$. |
| A23 | 1645–1656 (item xvi) | "the $\mathbb{Z}/12 = \mathbb{Z}/4\times\mathbb{Z}/3$ DFT that defines the constraint matrix $A$ … is the character group of $SL_2(\mathbb{Z})^{\rm ab}$" | **CONSISTENT** | §4.5.2d ties $\cot(\pi/12)$ to this $\mathbb{Z}/12$; receipt 63 (3) shows the [111] direction is the $n = Z_A = 12$ member of the Chebyshev family and the golden-extremality direction the $n = S = 5$ member. |
| A24 | 1710–1745 (item xix) | "the two-place height of Chapter 7 §7.3.1, $h_1\varphi^{2n}+h_2\varphi^{-2n}$ exchanged by the Galois flip … the physical mass the matter-place term" | **ALREADY STATED** | Links 3, 3b, 4. |
| A25 | 3403–3418 (§4.4.1) | "$E_8$ and $E_8\times E_8$ are **rootful** … while the Leech lattice is the **unique rootless Niemeier** … roots = shear/EM are an 8D-rung phenomenon" | **EXTENDS** | Receipt 65 (i): $\Theta_{E_8}=E_4$ is **purely Eisenstein** (all Satake pairs $(p^3,1)$, both chemical potentials real); $\Theta_{\Lambda_{24}} = E_{12} - \frac{65520}{691}\Delta$, the cusp coefficient being exactly minus the $E_{12}$ $q$-coefficient — the cusp form is spent on rootlessness. |
| A26 | 5060–5150 (§4.5.6 pt 5) and 4444–4470 | "the perfect-square operator is $H^2$" / the two Viazovska packings and $\dim S_{12}=1$ as "the first cuspidal freedom in the theta series" | **EXTENDS** | Receipt 65 (i): $\dim S_4 = \dim S_8 = 0$, $\dim S_{12} = 1$, so the cuspidal (imaginary-chemical-potential, massive) sector of a lattice theta series first exists at $d = 24$. |
| A27 | 700–1000 (the golden operator) | "$M := C^6 + C^{-6}$ … $M^2 + M - I = 0$ … $\operatorname{charpoly}(M) = (x^2+x-1)^4$" | **EXTENDS** | Receipt 65 (iii): the icosian multiplication-by-$\varphi$ operator $M_\varphi = \varphi P_\parallel + \bar\varphi P_\perp$ is rational, integral on $E_8$, satisfies $M_\varphi^2 = M_\varphi + I$ with $\operatorname{charpoly}(-M_\varphi) = (x^2+x-1)^4$, and maps $S_0$ **bijectively onto** $S_1$ while sending $S_1$ to norm-4 vectors outside the root system. |
| A28 | 4589–4600 (§4.5.2d) | "for every root, 32 neighbours in its own shell and 24 in the other … $A_{\rm shell} = 32I_2 + 24\sigma_x$" | **CONSISTENT** | Unchanged by anything here; receipt 65 (iii) uses the same 120+120 partition and reproduces it exactly in $\mathbb{Q}(\sqrt5)$. |
| A29 | 4690–4700 (§4.5.2d) | "$S(\rho_{\rm diag}) \simeq 0.5157067365$ nats" | **EXTENDS** | Receipt 63 (2): $S_{[111]} = \tfrac12\log Z_B - \frac{1}{2\sqrt{n_c}}\operatorname{Reg}\mathbb{Q}(\sqrt3)$, exact to 60 digits. |
| A30 | 5566–5570 (§4.6.3) | "an attractive defect … traps a localized bound state **iff $V > V_c = (q-1)/\sqrt q$, $=1/\sqrt2$ at the flip $q=2$**" | **CONSISTENT** | The same $\sqrt2$ as the thread's $r = \sqrt2\,t$ and the Deligne edge $x(\tfrac12) = 2\sqrt2$. |
| A31 | 3180–3219 (§4.3.4) | "**Light is what closes; mass is what doesn't.**" | **CONSISTENT + EXTENDS** | In the flip-cost coordinate: the photon is $u = 1/3$, where the Ward factor vanishes and the occupation diverges; a lepton is $u < 1/3$, where it is finite. Receipt 67 (H3, H4). |
| A32 | 4938–4945 | "$\lvert u\rvert = 1/\sqrt q$ — our Ramanujan circle — is their critical line $\mathrm{Re}(s) = 1/2$" | **ALREADY STATED** | The thread's "electron at $s = \tfrac12 + 1.7448i$" is this statement in the $x$ coordinate; receipt 62 (4) reproduces $\tau = 1.744837513313$ and $\cos^2(\tau\log2) = 1/8$. |
| A33 | 3294–3295 | "the Ramanujan circle $\lvert u\rvert = 1/\sqrt q \Leftrightarrow \operatorname{Re}(s) = \tfrac12$" | **ALREADY STATED** | Same. |
| A34 | 1288–1290 | "their averaged conformal primon gas — the Witten index of a fermionic gas with degeneracy $\tfrac{p-1}{2}$ — is, in the large-level limit, the cuspidal Ihara determinant of the Brandt graph per mode" | **CONSISTENT** | The audit note's Grassmann representation gives $\det(I-uS)$ with the Möbius/Witten sign; Chapter 4 already carries the fermionic face of the same determinant. |
| A35 | 2195–2199 | "A $c=12$ chiral theory reproducing the cell's entropy exactly at $J_i = 15$ therefore sits at half-integer weight — a fermionic (Neveu–Schwarz) sector, not a bosonic one" | **CONSISTENT** | The audit note reaches the same sign requirement from the other side: a commuting Gaussian gives $+\tfrac12\operatorname{Tr}\log K$, a Grassmann multiplet gives $-\operatorname{Tr}\log K$. |
| A36 | 6318–6332 | "$\alpha^{-1}_{\rm backbone} = N_{B_6} - \lvert\Delta_{\rm orbit\text-a}\rvert$ … The resolvent trace at $\beta^* = 137$ splits 29% core / 71% shed" | **CONSISTENT** | The same resolvent as A9; the split is a decomposition of $\sum_a n_a$ over cells. |
| A37 | 6374–6380 | "The 12-core submatrix's resolvent $\operatorname{Tr}[(zI-B_{\rm core})^{-1}] = 1$ has its saddle at $z^*\approx12.31\approx Z_A$" | **CONSISTENT** | A second evaluation point of the same functional, on the core. |
| A38 | 6255–6270 (Theorem H) | "$\Lambda = \kappa^* = -0.217613107814716235233196101520432217246489979\ldots$ … it is not a framework constant and no closed form is claimed" | **CONSISTENT** | Receipt 62 (4): $\kappa^*/\log\varphi$, $\kappa^*/\log(2+\sqrt3)$ and $\kappa^*\cdot2\pi T_i$ all return NO RELATION at degree $\le6$ against a calibrated scale (receipt 66). |
| A39 | 5764–5790 (§4.6.6, W-entropy) | "The Münch W-functional $W(t) = tI(t)+N(t)$ … is **monotone non-increasing** on $B_2(167)$, verified from all 15 starting vertices" and the 2026-09-05 precision note | **CONTRADICTS, in a precise and repairable sense** | Receipt 64 (3): in receipt 236g's own convention the vector $u$ is a column of $e^{-tL}$ and is **not** a probability density — its mass runs $0.926\to0.543$. See B2. |
| A40 | 4779–4783 | "The Gibbs bias … is real, so in this dictionary it is not a Satake datum. It is the logarithm of a unit." | **EXTENDS** | Receipt 63 (3): the Gibbs bias is $2\log(2\cos(\pi/n))$ exactly when $\cot(\theta/2) = 2\cos(\pi/n)$, i.e. the odds is the Beraha number $B_n$; the two directions the chapter uses are $n = Z_A$ and $n = S$. |

---

## (B) Contradictions, errors and precisions, with the corrected sentence proposed

Nothing below deletes or softens a route. Every item is an additive correction.

### B1 — The Ricci tangent of the Banach note is **not** the tangent of §4.6.7's flow

**Where.** `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` ("the initial normalized Ollivier Ricci
tangent … $\dot T_{ij} = B_{ij}[\sum_k P_{ik}\kappa_{ik} - \kappa_{ij}]$"), repeated verbatim in
`07_mass_spectrum/chapter.md` §7.3.1c, against `04_substrate/chapter.md` §4.6.6–§4.6.7 and the exact
map of `11_qm_brandt_arithmetic/sage/124`.

**What is the same.** The curvature itself. Both use $\mu_i = B[i,:]/3$ (self-loop mass included),
unweighted graph distance, exact transport; receipt 61 reproduces §4.6.7 Theorem C's nineteen
curvatures at 167 edge for edge, and Theorem P's $\bar\kappa_w = -3/20$, $-5/18$, $-26/99$, $-13/42$.

**What differs.** The subtracted trace. The flow of §4.6.6/§4.6.7 normalises **globally**
(total edge weight fixed, $s = 1/(1-\delta\bar\kappa_w)$, Theorem P), so its tangent at the Brandt
weights is $\dot W_{ij} = B_{ij}(\bar\kappa_w - \kappa_{ij})$. The note normalises **per vertex**
(row sums fixed, the Ward condition), so its tangent is $V_{ij} = B_{ij}(\mathrm{local}_i - \kappa_{ij})$
with $\mathrm{local}_i = \sum_j P_{ij}\kappa_{ij}$. Receipt 61 proves the exact relation at all four
levels:

$$V - \dot W \;=\; \operatorname{diag}\bigl(\mathrm{local}_i - \bar\kappa_w\bigr)\cdot B ,$$

and it is nonzero: $\mathrm{local}_i$ is not constant at any of $167, 197, 263, 349$
($\mathrm{local}$ at 167 runs $2/9, -1/3, -4/9, -2/9, -1/9, -2/9, -1/9, 1/9, 1/9, -4/9, -5/9, 0, 0, 1/9, -2/9$).
$V$ has zero row sums and changes the total edge weight by $-1/3$ (167), $-1/9$ (197), $-13/9$ (263), $-1$ (349);
$\dot W$ preserves total edge weight and has row sums
$(-67/60, 11/20, 53/60, 13/60, -7/60, 13/60, -7/60, -47/60, -47/60, 53/60, 73/60, -9/20, -9/20, -47/60, 13/60)$ at 167.

**What it costs numerically.** The susceptibility the note reports is specific to the Ward-normalised
tangent. With the flow's own tangent the same implicit-derivative formula gives

| per unit flow parameter $\rho$ | muon (263) | tau (349) |
|---|---|---|
| $d\log m/d\rho$, Ward tangent $V$ (the note) | $-8.2549908236691\times10^{-6}$ | $-2.2055432447652\times10^{-5}$ |
| $d\log m/d\rho$, flow tangent $\dot W$ | $-2.9027161063948\times10^{-4}$ | $-9.2248582011052\times10^{-5}$ |
| ratio | $35.163165755097$ | $4.1825787016420$ |

**Corrected sentence proposed** (for §7.3.1c and for the note; nothing in Chapter 4 is wrong, but
Chapter 4 §4.6.7 is where the flow is defined, so the sentence belongs in both places):

> The deformation tested is the initial **Ward-normalised** Ollivier–Ricci tangent at the particle's
> own level, $\dot T_{ij} = B_{ij}[\sum_k P_{ik}\kappa_{ik} - \kappa_{ij}]$, whose row sums vanish so
> that the constant eigenmode at $3$ is preserved. This is **not** the tangent of the normalised flow
> of Chapter 4 §4.6.6–§4.6.7, which fixes the total edge weight rather than the row sums: at the
> Brandt weights the two differ by $\operatorname{diag}(\mathrm{local}_i - \bar\kappa_w)\,B$ exactly
> (receipt `04_substrate/sage/61`), and the flow's own tangent gives
> $d\log m/d\rho = -2.90\times10^{-4}$ at the muon and $-9.22\times10^{-5}$ at the tau, larger by
> $35.16$ and $4.18$. The Ward-normalised tangent is the one that preserves the photon; the flow's is
> the one that preserves the total weight; which of the two a joint geometry–field theory selects is
> the open item `cell_action_lepton_audit.md` already names ("the unmodified edge-weight Ricci update
> splits row sums; Ward preservation requires the separately normalised construction"). *[theorem for
> the identity; computation for the two susceptibilities]*

### B2 — The W-entropy receipt's heat kernel is applied on the side that is not a probability density

**Where.** `04_substrate/chapter.md`:5764–5790, "The Münch W-functional $W(t) = t\,I(t)+N(t)$ (where
$I$ is the Fisher information and $N$ the Nash entropy of the heat kernel $u(t) = e^{-tL}\delta_{v_0}$)
is **monotone non-increasing** on $B_2(167)$", standing on
`experiments/sage/ch04_substrate/236g_munch_W_entropy.sage`, which sets `u = K[:, v0]`.

**The fact.** $L = I - P$ with $P = B/3$ row-stochastic, so $e^{-tL}$ is **row**-stochastic. The
column sums of $B_2(167)$ are $\{1,2,3,4,5\}$, not all $3$ (receipt 64 (1)), so a column of $e^{-tL}$
is not a probability vector: receipt 64 (3) measures $\sum_v u_v = 0.926, 0.869, 0.788, 0.705,
0.642, 0.592, 0.556, 0.543$ at $t = 0.25,\dots,32$. The monotonicity result itself survives —
$W_{\rm col}(t)$ is non-increasing in the run — but $N = \sum u\log u$ on a vector of drifting mass
is not the Nash entropy of a density, and the "$dW/dt\le0$" reading carries a mass-loss term.

**What the probability convention gives instead, and it is stronger.** With $p(t) = \delta_{v_0}e^{-tL}$
(the row), $\sum_i p_i = 1$ exactly at every $t$; the chain is reversible with $\pi\propto1/w_i$; and
the reverse relative entropy $\mathcal R = -\sum\pi_i\log f_i$, $f = p/\pi$, satisfies §4.5.2d's
dissipation identity **exactly** — receipt 64 (2) verifies it in $\mathbb{Q}$ at five random
densities, e.g. $d\mathcal R/dt = -326993/339885$ both ways. $\mathcal R(t)$ and $D(p\|\pi)$ are both
monotone (receipt 64 (3)).

**Corrected sentence proposed** (additive, to follow the existing 2026-09-05 precision note at 5779):

> *Precision (2026-09-06; receipt `04_substrate/sage/64`).* Receipt 236g takes $u(t)$ to be a **column**
> of $e^{-tL}$. Since $P = B/3$ is row-stochastic and the column sums of $B_2(167)$ are $\{1,2,3,4,5\}$,
> that vector is not a probability density: its mass falls from $0.926$ at $t = 0.25$ to $0.543$ at
> $t = 32$. The measured monotonicity of $W$ stands as a computation, but $N = \sum u\log u$ is then
> not a Nash entropy of a density. In the probability convention $p(t) = \delta_{v_0}e^{-tL}$ the chain
> is reversible with $\pi_i \propto 1/w_i$ — exactly the $2/\lvert\mathrm{Aut}\rvert$ measure of item
> (xi), $\pi = (3,6,\ldots,6,2,6,6,6)/83$ — the conductances $c_{ij} = \pi_iP_{ij}$ are symmetric, and
> §4.5.2d's dissipation identity $d\mathcal R/dt = -\tfrac12\sum c_{ij}(f_i-f_j)^2/(f_if_j)$ holds
> **exactly in $\mathbb{Q}$**. On this object the second law is an identity, not a measurement.
> *[theorem for the dissipation identity; computation for the mass drift and the monotonicity]*

### B3 — "Temperature" in §4.5.2d and §4.6.5 needs the extremal-Kerr caveat

**Where.** 4708–4716 ("let $\beta$ and $\mu$ be the real inverse temperature and chemical potential…
At finite temperature, the nondegenerate Gibbs density matrix is mixed"), and §4.6.5's Wien reading
at 5735–5740 ("the flip *rate* sets the temperature ($q = e^{-s}$ plays the role of $e^{-1/T}$)").

**The precision.** The cell's Hawking temperature is exactly zero at extremality (§4.1.9, "the cells
are thermally dead: zero temperature, zero luminosity, infinite lifetime"), and Lu–Mei–Pope's $T_i$
is the Frolov–Thorne parameter of the near-horizon Boltzmann factor, not a bath temperature (§4.1.4d
already says it "is finite at extremality where the Hawking temperature vanishes"). In the
Banach/Ihara coordinate the natural reading of $s$ is a **cost per flip**: $u = 1/x = \varphi^{-n}$,
so $-\log u = n\log\varphi$ is the depth of the level in units of the golden fold, and $t = 2^{-s}$
makes $s$ that depth measured in bits at the place $2$.

**Corrected sentence proposed** (additive, after Eq. \eqref{eq:two-shell-gibbs-ratio}'s paragraph):

> A caveat that belongs with every use of the word: the cell is extremal, its Hawking temperature is
> exactly zero (§4.1.9), and the Frolov–Thorne $T_i$ of §4.1.4d is a near-horizon Boltzmann parameter,
> not a bath. Where a "temperature" appears in this dictionary it is the reciprocal of a **cost per
> flip**: $u = \varphi^{-n}$ is the hopping strength at depth $n$, $-\log u = n\log\varphi$ is that
> depth in golden folds, and $t = 2^{-s}$ is the same depth in bits at the place $2$, with $s = 1$ the
> photon ($u = 1/3$) and $s > 1$ the leptons ($u < 1/3$). *[the identification is of variables, not of
> a thermodynamic state]*

### B4 — "rank 1" at 429 reads against Link 2's "rank two"

**Where.** 425–433: "the golden sector contributes zero at $s=1$ (rank 1, forced vanishing)".

**The precision.** Link 2 of §7.3.1b gives $\operatorname{rank}A_f(\mathbb{Q}) = 2$ over $\mathbb{Z}$,
which is rank one over $\mathbb{Z}[\varphi]$, and the order of vanishing of $L(f_6^{\sigma},s)$ at
$s = 1$ is one **at each of the two real places**. Both readings are correct; a reader moving between
the two paragraphs meets "1" and "2" for the same object.

**Corrected sentence proposed:**

> …the golden sector contributes zero at $s=1$ — the central zero is simple at each of the two real
> places, so the analytic rank is $1$ per place and $\operatorname{rank}A_f(\mathbb{Q}) = 2$ over
> $\mathbb{Z}$, i.e. rank one over $\mathbb{Z}[\varphi]$ (Chapter 7 §7.3.1b, Link 2) — these are the
> MATTER modes, the trapped states…

### B5 — my own bug, recorded so the negatives can be trusted

The first pass of receipts 62 and 63 called PARI's `algdep` on a **string-padded** real
(`pari(R(val).str(digits=34))`), which pads with zeros beyond digit 34 at 40-digit working precision
and destroys genuine relations: the control $\sqrt2+\sqrt3$ was reported as having no degree-4
relation. Every algdep verdict was recomputed with Sage's `algdep(v, d)` on a `RealField(200)`
element and calibrated in receipt 66: $\varphi$, $2+\sqrt3$, $\sqrt2+\sqrt3$ and $2^{1/5}$ are all
found with $\max\lvert c\rvert \le 10$; $\pi$, $\log2$, $e/3$, $\pi/7+\sqrt2$ and
$\log3/\log2+1/\pi$ give best degree-6 fits with $\max\lvert c\rvert\sim10^8$. Every NO RELATION line
below sits at $\max\lvert c\rvert\sim10^8$, i.e. on the noise scale.

---

## (C) The tests

Protocol for each: hypothesis stated first (it is in the receipt's own docstring, written before the
run), then the receipt, then the numbers, then the verdict. Every negative is re-checked by a second
method (receipt 66).

### C(a) — Is the Banach note's Ricci tangent the first step of the §4.6.7 flow?

**Hypothesis (before running).** The note's $\dot T_{ij} = B_{ij}[\sum_k P_{ik}\kappa_{ik}-\kappa_{ij}]$
and the $\delta\to0$ tangent of §4.6.7's exact map are the same matrix at the Brandt weights, at
$167$, $263$ and $349$.

**Receipt.** `04_substrate/sage/61_flow_tangent_vs_banach_tangent.sage`, outputs
`_out/61_flow_tangent_vs_banach_tangent.{txt,json}`. Own PPL transport, own graph distances, own
implementation of both normalisations. Levels $167, 197, 263, 349$.

**Numbers.**
- Curvatures at 167, exact: $+1/3$ on $(0,1),(7,8),(7,13),(8,13)$; $0$ on $(2,11),(3,4),(3,6),(4,5),(5,6),(9,12)$;
  $-1/3$ on $(4,8),(6,7),(10,14),(13,14)$; $-2/3$ on $(1,2),(1,3),(2,9),(5,10),(9,10)$ — identical to Theorem C.
- $\bar\kappa_w = -3/20$ (167), $-5/18$ (197), $-26/99$ (263), $-13/42$ (349) — identical to Theorem P;
  as framework fractions $-n_c/(\sigma_1S)$, $-S/h(E_7)$, $-2N_+/(n_c^2\beta_0)$, $-N_+/(n_c\dim G_2)$.
- $\mathrm{local}_i$ is non-constant at all four levels; `local_i == kbar for all i: False` everywhere.
- $V\mathbf1 = 0$ at all four levels; $\dot W\mathbf1 \ne 0$ at all four.
- $\sum_{i<j}\dot W_{ij} = 0$ at all four; $\sum_{i<j}V_{ij} = -1/3, -1/9, -13/9, -1$.
- $V - \dot W = \operatorname{diag}(\mathrm{local}-\bar\kappa_w)B$: **True** at all four levels.
- $\lVert V-\dot W\rVert_1 = 527/60$ (167), $49/6$ (197), $551/33$ (263), $605/42$ (349).
- Susceptibilities: see the table in B1.
- Curvature spectra: 349 carries **no** positively curved edge ($\kappa\in\{-2/3,-1/3,0\}$), unlike 167, 197, 263.

**Verdict. WRONG as stated (they are not the same object), with the exact repair in hand.** The
curvature input is identical; the normalisation is not. *[theorem for the difference identity, exact
in $\mathbb{Q}$; computation for the two susceptibilities]*

### C(b) — Kerr/CFT of the cell against the flip-cost coordinate

**Hypotheses (before running).** H1: $2\pi T_i = 3\sqrt5$ equals $s_\mu - 1$. H2: $1/T_i$ equals
$2\log\varphi$. H3: $s_\mu$, $s_\tau$, $s_\tau-s_\mu$, $s_\tau/s_\mu$, $s_\mu-2\pi T_i$ are algebraic
of degree $\le6$ with coefficients below $10^4$. H4: $2\pi/\sqrt5$ is a simple ratio of
$\log\varphi$, $\log(2+\sqrt3)$, $\log2$.

**Receipt.** `04_substrate/sage/62_kerr_cft_temperature_vs_gas.sage`, outputs
`_out/62_kerr_cft_temperature_vs_gas.{txt,json}`; controls in `66`.

**Numbers.**
- The $d = 4\ldots16$ Kerr/CFT table recomputed: $c/J = 12, 6, 2, 2, \mathbf{4/5}, 1, 3/7, 3/5, 4/15,
  2/5, 2/11, 2/7, 12/91$; $c=12J$ at $d=4$ and $c=6J$ at $d=5$ reproduce the calibration.
  Cell: $(r_0/a)^2 = 1/5$, $2\pi T_i = 6.70820393249937 = 3\sqrt5$, $c_i/J_i = 4/5$,
  $S_{\rm BH}/J_i = 2.80992589241629 = 2\pi/\sqrt5$.
- Flip-cost coordinate at every force frequency: $x_q(1) = q+1$ and $u = 1/(q+1)$ for
  $q = 2,3,5,7,11,13$, against the Ollivier curvature quantum $1/(q+1)$ — **equal at all six**.
  $x_q(s) = x_q(1-s)$ identically; $x_q'(1/2) = 0$; $x_q(1/2) = 2\sqrt q$.
- Depths: photon $x=3$, $s=1$; muon $x = 206.7682827084672$, $s = 7.691803595388175$; tau
  $x = 3477.228275323682$, $s = 11.76372182717353$; electron $x=1$, $s = \tfrac12 + 1.744837513313082\,i$
  with $\cos^2(\tau\log2) = 0.125$ — all reproducing receipt 77 independently.
- H1: $3\sqrt5 = 6.70820393249937$ vs $s_\mu-1 = 6.69180359538818$; difference $0.016400337$, ratio
  $1.002450809692397$. **Not equal.**
- H2: $1/T_i = 0.936641964138764$ vs $2\log\varphi = 0.962423650119207$; difference $-0.025781686$.
  **Not equal.**
- H3, H4: every line NO RELATION, best degree 6, $\max\lvert c\rvert$ between $1.6\times10^8$ and
  $5.2\times10^8$ — the calibrated noise scale.
- Also NO RELATION: $\kappa^*/\log\varphi$, $\kappa^*/\log(2+\sqrt3)$, $\kappa^*\cdot2\pi T_i$.

**Second method for the negatives.** Receipt 66 (1) calibrates the same call on four algebraic
controls (found, $\max\lvert c\rvert\le10$) and five non-algebraic ones (not found, $\max\lvert
c\rvert\sim10^8$). Receipt 66 (3) recomputes $s_\mu$ from receipt 77's $x$ independently (agreement
$1.75\times10^{-13}$, the printed precision of 77) and notes that $2\pi T_i = 3\sqrt5$ is algebraic of
degree 2 while $2\log\varphi$ is not algebraic at all by Baker's theorem, so no algebraic identity
between them can exist.

**Verdict.** H1 **WRONG**. H2 **WRONG** (re-confirming the chapter's own recorded negative at 2216).
H3, H4 **NO RELATION FOUND**. The one **exact positive** in this block: $u$ at the photon's depth
equals the Ollivier curvature quantum $1/(q+1)$ at every force frequency, and
$2\pi T_i = n_s\sqrt S = x_\gamma\sqrt S$ with $x_\gamma = 3 = n_s = q+1$ the photon's own coordinate.
*[computation for the table; theorem for $x_q(1) = q+1 = 1/u$; identification for reading the two
threes as one]*

### C(c) — The Gibbs bias, the regulators, and Chapter 4's entropy numbers

**Hypotheses (before running).** The chapter's $[111]$ dephased entropy $0.5157067365$ has an exact
closed form in the regulator of $\mathbb{Q}(\sqrt3)$; the same construction at another named direction
of the cell produces the regulator of $\mathbb{Q}(\sqrt5)$; and the entropy numbers of Chapter 4
(Bekenstein $\sigma_1 = 4$ bits, the fold count $15 = 1+2+4+8$, the Cardy entropy $2\pi/\sqrt5$) either
fall on exact identities or do not.

**Receipt.** `04_substrate/sage/63_gibbs_bias_regulators_and_entropy.sage`, outputs
`_out/63_gibbs_bias_regulators_and_entropy.{txt,json}`.

**Numbers (all exact in $\overline{\mathbb{Q}}$ or verified to 60 digits).**
- The closed form $S(c) = -\tfrac12\log(p_0p_1) - \tfrac c2\log(p_0/p_1)$ holds symbolically.
- $[111]$, $c = 1/\sqrt3$: odds $= 2+\sqrt3$ (minpoly $x^2-4x+1$) $= \cot(\pi/12)$; $p_0p_1 = 1/6 = 1/Z_B$;
  $\sin^2\theta = 2/3 = \cos^2([111],[110])$; $\cot(\theta/2) = 1.93185165257813657 = 2\cos(\pi/12)$
  (minpoly $x^4-4x^2+1$); bias $= 1.31695789692481671$; $S = 0.515706736463554327$ nats;
  $\theta = 54.73561032^\circ$.
- **Golden extremality, $c = 1/\sqrt5 = r_0/a$**: odds $= \varphi^2$ (minpoly $x^2-3x+1$);
  $p_0p_1 = 1/5 = 1/S = (r_0/a)^2$; $\sin^2\theta = 4/5 = \sigma_1/S = c_i/J_i$;
  $\cot(\theta/2) = \varphi$ exactly (minpoly $x^2-x-1$); bias $= 0.962423650119206895 = 2\log\varphi$
  — the height rung; $S = 0.589514485735048168$ nats; $\theta = 63.43494882^\circ$.
- Exact closed forms, verified to 60 digits (difference $0.00000$):
  $$S_{[111]} = \tfrac12\log Z_B - \tfrac{1}{2\sqrt{n_c}}\operatorname{Reg}\mathbb{Q}(\sqrt3), \qquad
    S_{\rm golden} = \tfrac12\log S - \tfrac{1}{\sqrt S}\operatorname{Reg}\mathbb{Q}(\sqrt5).$$
- The Chebyshev/Beraha family: $\cot(\theta/2) = 2\cos(\pi/n)$ gives odds $B_n = 4\cos^2(\pi/n)$ and
  $\cos\theta = (B_n-1)/(B_n+1)$; $n = 4$ gives $\cos\theta = 1/3$ (the tetrahedral angle) with bias
  $\log2$; $n = S = 5$ gives $1/\sqrt5$; $n = Z_A = 12$ gives $1/\sqrt3$.
- $c = 1/\sqrt5$ is the **unique** direction with $p_0p_1 = \cos^2\theta$ (solve $(1-c^2)/4 = c^2$).
- Negatives: $S_{[111]}$, $S_{\rm golden}$, $S_{[111]}/\log2$, $S_{\rm golden}/\log\varphi$,
  $e^{S_{[111]}}$, $e^{S_{\rm golden}}$, $2\pi/(\sqrt5\cdot4\log2)$, $2\pi/(\sqrt5 S_{[111]})$ — all
  NO RELATION at degree $\le6$, $\max\lvert c\rvert$ between $1.1\times10^8$ and $1.7\times10^{10}$.
- Recorded, not claimed: $2\pi/\sqrt5 = 2.809925892416291$ nats against $\sigma_1\log2 = 2.772588722$
  (ratio $1.01346653756$ — the chapter's own recorded negative at 2218), and
  $(2\pi/\sqrt5)/S_{[111]} = 5.44868952398$ against the confinement number $\varepsilon/\lambda_1 = 5.4$
  of §4.6.7 (whose inputs $\varepsilon = 0.653$, $\lambda_1 = 0.120$ carry three significant figures, so
  the comparison has no discriminating power; no relation is claimed and none was found).

**Verdict. HOLDS** for the two closed forms, the Beraha family, and the uniqueness of $1/\sqrt5$;
**NO RELATION FOUND** for every comparison against the Bekenstein bits, the fold count, and the Cardy
entropy. *[theorem for the algebraic identities; computation for the 60-digit checks]*

### C(d) — The Ward factor, its zeros, and the seam corners

**Hypothesis (before running).** The Eisenstein/Ward factor $(1-t)(1-2t)$ in $t = 2^{-s}$ vanishes at
points with a name in the seam.

**Receipt.** `04_substrate/sage/62`, block (3); `67`, block (H3).

**Numbers.**
- $(1-t)(1-2t) = 2t^2-3t+1$, and $(1-3u)(1+2t^2) = (1-t)(1-2t)$ identically with $u = t/(1+2t^2)$ — so
  the Ward eigenvalue $1-3u$ of the audit note and the Eisenstein factor of the Ihara determinant are
  the same polynomial up to the Jacobian.
- $1 - 3u$ with $u = 1/(2^s+2^{1-s})$ vanishes at $s = 0$ and $s = 1$, to 59 digits.
- $[(1-t)(1-2t)]^{-1}$ is **exactly** the $p = 2$ local Euler factor of $\zeta(s)\zeta(s-1) = L(E_2,s)$,
  whose Satake pair is $(\alpha,\beta) = (p,1) = (2,1)$: the Ward factor is the photon's own Euler
  factor at the electromagnetic frequency.
- Its two zeros are the two Bose–Einstein thresholds of §4.5.2d's Eisenstein row: $s = 1$ carries
  $\mu = \log2 = \varepsilon_2$ (occupation diverging), $s = 0$ carries $\mu = 0$, Julia's neutral mode
  (occupation diverging as $s\to0$). They are exchanged by $s\to1-s$; the fixed point $s = \tfrac12$
  is where $x$ attains its minimum $2\sqrt2 = 2.82842712474619$, the Deligne edge.
- The seam corners: the involution $s\to1-s$ has order 2, matching the **time** corner $\tau = i$
  (order-2 stabiliser $S$, cell 0, $j = 1728$, ring $\mathbb{Z}[i]$, ramified prime $2$ = the very
  place the Banach equation lives at, item (xvii)). The **space** corner $\tau = \rho$ has order 3 and
  has no counterpart in the $s$-coordinate at the place 2; its natural home is the place 3, where
  $x_3(1) = 4 = q+1$ and the curvature quantum is $1/4 = 1/\sigma_1$.

**Verdict. HOLDS.** The Ward factor's zeros are exactly the photon pair's two Bose–Einstein
thresholds, and they are the $s\to1-s$ orbit whose fixed point is the Deligne edge. The corner reading
is **partial**: the order-2 corner matches the involution and the place; the order-3 corner does not
appear at the place 2 and is recorded as such. *[theorem for the Euler-factor identity and the zeros;
identification for the corner reading]*

### C(e) — The reverse relative entropy on the level-167 graph

**Hypothesis (before running).** With $c_{ij} = \pi_iP_{ij}$ for the stationary $\pi$ of $P = B/3$,
§4.5.2d's dissipation formula holds on $B_2(167)$, and $\mathcal R(t)$ can be compared with the
$N$, $I$, $W$ that the flow's receipts actually compute.

**Receipt.** `04_substrate/sage/64_reverse_relative_entropy_on_167.sage`, outputs
`_out/64_reverse_relative_entropy_on_167.{txt,json}`, standing on
`experiments/sage/ch04_substrate/236g_munch_W_entropy.sage`.

**Numbers.**
- $\pi = (3,6,6,6,6,6,6,6,6,6,6,2,6,6,6)/83$, i.e. $\pi\propto1/w$ with $w = (2,1,\dots,1,3,1,1,1)$ —
  the $2/\lvert\mathrm{Aut}\rvert$ measure of item (xi), computed here from $\pi P = \pi$ alone.
- $c_{ij} = c_{ji}$: **True**. The chain is reversible.
- Dissipation identity, exact in $\mathbb{Q}$ at five random densities:
  $-326993/339885$, $-203410969/209465025$, $-18718528/41335245$, $-39157237/52277550$,
  $-19076658041/5039280675$ — both sides equal.
- $\mathcal R(t) = 7.2188, 5.1672, 3.3007, 1.7548, 0.6865, 0.1569, 0.01306, 0.000188$ at
  $t = 0.25,\dots,32$: monotone non-increasing. $D(p\|\pi)$ likewise. $W_{\rm col}$ likewise.
- $\sum_v u_{\rm col} = 0.926, 0.869, 0.788, 0.705, 0.642, 0.592, 0.556, 0.543$ — the 236g vector is
  not a density (see B2).
- Exact relation, verified at four times: $\sum_ip_i\log p_i = D(p\|\pi) + \langle\log\pi\rangle_p$,
  with $\langle\log\pi\rangle_p$ itself time-dependent because $\pi$ is not uniform.

**Verdict. HOLDS** (the dissipation identity is exact on this graph, with the stationary measure the
chapter already names), **and it corrects the convention** the W-entropy receipt uses (B2).
*[theorem for the identity; computation for the numbers]*

### C(f) — Theta series, Satake type, the Brandt theta series, and the icosian unit

**Receipt.** `04_substrate/sage/65_theta_satake_shells_icosian.sage`, outputs
`_out/65_theta_satake_shells_icosian.{txt,json}`; the negative re-checked in `66` (2).

**(f)(i) Hypothesis.** $\Theta_{E_8} = E_4$ has Hecke eigenvalue $\sigma_3(p) = 1+p^3$ and Satake pair
$(p^3,1)$, so every $E_8$ mode has a real chemical potential; the same at weight 8; at weight 12 the
theta series of $E_8^3$ and of Leech split as Eisenstein $+$ cusp.

**Numbers.** $\Theta_{E_8}$ coefficients $1, 240, 2160, 6720, 17520, 30240, 60480, 82560, 140400,
181680, 272160, 319680$ equal $E_4$'s to $q^{29}$: **True**. $T_pE_4 = (1+p^3)E_4$ verified at
$p = 2,3,5,7$. Satake pairs: $(8,1)$, $(27,1)$ at $k=4$; $(128,1)$, $(2187,1)$ at $k=8$;
$(2048,1)$, $(177147,1)$ at $k=12$ — both parameters real and positive, so
$\mu = \log\alpha/s$ is real for both, at every prime and every weight.
$\dim S_4 = \dim S_8 = 0$, $\dim S_{12} = 1$.
$E_4^3 = E_{12} + \frac{432000}{691}\Delta$ (checked to $q^7$; $432000 = 2^7\cdot3^3\cdot5^3$).
$\Theta_{\Lambda_{24}} = E_4^3 - 720\Delta$ has $q^1$ coefficient $0$ and $\Delta$-coefficient
$-\frac{65520}{691}$, which is **exactly minus the $E_{12}$ $q$-coefficient**:
$\Theta_{\Lambda_{24}} = E_{12} - \frac{65520}{691}\Delta$, coefficients $1, 0, 196560, 16773120$.
$\Delta$'s Satake at $p=2$: $\tau(2) = -24$, $\lvert\tau(2)\rvert \le 2\cdot2^{11/2} = 90.5097$,
$\theta_2 = 1.8391714154$ — a genuine phase.

**Verdict. HOLDS, and it is a new exact statement about the chapter's rootful/rootless dichotomy:**
a lattice theta series is purely Eisenstein — every chemical potential real, every mode of the
condensed/photon type — exactly when no cusp form exists in its weight, which is $d = 8$ and $d = 16$;
at $d = 24$ the cusp form exists and the rootless lattice **spends it on rootlessness**, its
$\Delta$-coefficient being fixed to $-\frac{65520}{691}$ precisely to cancel the Eisenstein
$q$-coefficient. The imaginary (massive) chemical potentials of the substrate first exist at the
Leech rung. *[theorem for the modular algebra and Deligne; identification for the "condensed vs
massive" reading]*

**(f)(ii) Hypothesis.** The Eisenstein part of the Brandt theta series has eigenvalue $q+1$ at every
prime (the photon), which is the Ward row sum; and some coefficient $B_n(i,j)$ equals an $E_8$ shell
count $\{24,120,144,240\}$.

**Numbers.** $\sum_j B_n(i,j) = \sigma_1(n)$ for **every** $n \le 24$ and every row: **True**, no
exceptions. At primes: row sums $3, 4, 6, 8, 12, 14$ at $q = 2,3,5,7,11,13$, i.e. $q+1$ exactly. Shell
counts among the entries: **0 hits for $n\le24$**, extended in receipt 66 to **0 hits for $n\le60$**,
largest entry seen $21$. Bound (second method): $B_n(i,j)\le\sum_jB_n(i,j) = \sigma_1(n)$, so $24$ is
unattainable below $n = 12$, $120$ below $n = 48$, $144$ below $n = 60$, $240$ below $n = 96$; the
values $\sigma_1(n) = 24$ occur at $n = 14, 15, 23$, where the **row sum** is $24$ for every cell —
a restatement of $\sigma_1(14) = 24$, not a shell match. Per-cell diagonal series printed for all
fifteen cells, $n = 1\ldots12$.

**Verdict.** Positive part **HOLDS** (the Ward row sum **is** the Eisenstein/photon eigenvalue $q+1$
of the cell theta series, at every prime tested — this is the theta-series face of A11). Shell-count
part: **NO RELATION FOUND**, by scan to $n = 60$ and by the row-sum bound. This extends, rather than
repeats, Chapter 6 §6.4.6's recorded negative about the corner cells' theta series: the obstruction
here is the Ward identity itself. *[theorem for the row-sum bound; computation for the scan]*

**(f)(iii) Hypothesis.** Multiplication by the icosian fundamental unit $\varphi$ maps $S_0$ onto $S_1$.

**Numbers.** With $R$ the chapter's matrix and $\bar R$ its Galois conjugate:
$RR^{\mathsf T} = (5+\sqrt5)I_4$, $\bar R\bar R^{\mathsf T} = (5-\sqrt5)I_4$,
$P_\parallel + P_\perp = I_8$, $P_\parallel^2 = P_\parallel$, $\operatorname{rank}P_\parallel = 4$ —
all exact in $\mathbb{Q}(\sqrt5)$. $M_\varphi = \varphi P_\parallel + \bar\varphi P_\perp$ has
**rational** entries, satisfies $M_\varphi^2 = M_\varphi + I$, $\operatorname{charpoly}(M_\varphi) =
(x^2-x-1)^4$ and $\operatorname{charpoly}(-M_\varphi) = (x^2+x-1)^4$ — the chapter's golden-operator
polynomial. Shells: $120+120 = 240$ at $\lvert R\alpha\rvert^2 = 4$ and $4\varphi^2$. $M_\varphi$ maps
$S_0$ into the root system, into $S_1$, and **bijectively onto $S_1$**; it maps $S_1$ to 120 distinct
vectors of Euclidean norm$^2$ $4$ (not roots) with $\lvert R\beta\rvert^2 = 4\varphi^4 = 14+6\sqrt5$;
every image lies in the $E_8$ lattice (integral in the simple-root basis).

**Verdict. HOLDS.** The rung operator of Chapter 7 §7.3.1 ("the golden closure IS the icosian
fundamental unit") acts on the substrate exactly as one rung: $S_0\to S_1$ is a bijection of the two
120-root shells, and one further application leaves the root system. *[theorem, exact in
$\mathbb{Q}(\sqrt5)$]*

### C(g) — The extra test: the mode gas of §4.6.5 is the lepton correction

**Hypotheses (before running).** $Z_p(x) - H = \sum_a n_a$ with $n_a$ the §4.6.5 occupation at
$u = \varphi^{-n}$; $\varepsilon_i = -\log(u\lambda_i)$ reproduces $n_i = 1/(e^{\varepsilon_i}-1)$;
the $u\to1/3$ divergence is the Ward zero.

**Receipt.** `04_substrate/sage/67_mode_gas_occupation_is_the_lepton_correction.sage`, outputs
`_out/67_mode_gas_occupation_is_the_lepton_correction.{txt,json}`.

**Numbers.**
- At $u = 1/137$: $Z_p = 15.031875065404$, $\sum n_i = Z_p - 15 = \mathbf{0.031875065404381}$ — the
  number §4.6.1 already prints for the $\alpha$ partition shift at $\beta = 137$.
- Bose–Einstein form on the positive modes: $\max\lvert n_i - 1/(e^{\varepsilon_i}-1)\rvert =
  3.71\times10^{-68}$ at $u = 1/137$ (and $\sim10^{-66}$ at $u = 1/5$).
- Muon, $u = 0.0048363316989479930$: $Z_p - H = \sum_an_a = 0.011359900628318228371$ (difference
  $1.20\times10^{-65}$), and $n^*-b-\delta = c(Z_p-H) = 0.00262151552961189885$ exactly. Eleven
  positive occupations summing to $0.0918144634035$, twelve negative summing to $-0.0804545627752$;
  photon occupation $3u/(1-3u) = 0.014722605305027$ — the number the audit receipt already prints.
- Tau, $u = 0.00028758537571333701$: $Z_p - H = \sum_an_a = 0.00087011740588586925$; photon
  occupation $0.00086350111802038$.
- Ordering on the $u$ axis: $u_\tau = 0.000288 < u_\mu = 0.004836 < \alpha = 0.007297 < 1/3$.

**Verdict. HOLDS, exactly.** *[theorem for the identity; computation for the values]*

---

## (D) Proposed insertions (not applied)

### D1 — into §4.6.5, immediately after the sentence ending "…with the photon mode as the condensate." (line 5731)

> **The occupation numbers are the lepton mass equation (2026-09-06; receipt
> `04_substrate/sage/67_mode_gas_occupation_is_the_lepton_correction.sage`).** The variable $q$ in
> $Z_p(q) = \sum_i(1-q\lambda_i)^{-1}$ is the hopping strength $u$ of Chapter 7 §7.3.1c: with
> $u = 1/x$ and $x = \varphi^n$ the identity
> $$Z_p(x) - H \;=\; \operatorname{Tr}\bigl[x(xI-B)^{-1}\bigr] - H \;=\; \sum_a \frac{u\lambda_a}{1-u\lambda_a}
> \;=\; \sum_a n_a$$
> is exact, so **the correction term of the lepton mass fixed point is the total occupation of this
> gas at the flip cost the mass itself sets**, and the same functional at $u = 1/\beta$ is the
> resolvent §4.6.1 calls "the lattice's response to one flip": at $u = 1/137$ it returns
> $\sum_a n_a = 0.031875065404381$, the $\alpha$ partition shift already printed there. The
> condensation point $q\to1/3$ is the photon mode $\lambda = 3$ alone, whose occupation is
> $3u/(1-3u)$; its pole is the vanishing of the Ward factor $1-3u$, i.e. of the Eisenstein eigenvalue
> of $\det(I-uB)$ (§4.5.6, the row-sum conservation $B\mathbf1 = 3\mathbf1$). The three levels sit at
> $u_\tau = 0.000288 < u_\mu = 0.004836 < \alpha = 0.007297 < 1/3$: the leptons are the level's gas
> **below** the photon's condensation, and the fine-structure constant is a third point on the same
> axis. On the same axis $1/3$ is the Ollivier curvature quantum $1/(q+1)$ of the $(q+1)$-regular graph
> (§4.6.6), so the photon's flip cost and the curvature quantum are one number. *[theorem for the
> identities; computation for the values; identification for reading the three points as one axis]*

### D2 — into §4.5.2d, at the end of the "**The comparison made**" block (after line 4802)

> **The Gibbs bias is a regulator at two named directions, and one of them is the cell's own
> extremality (2026-09-06; receipt `04_substrate/sage/63_gibbs_bias_regulators_and_entropy.sage`).**
> For a Bloch polar angle $\theta$ with $c = \cos\theta$ the two-state populations are
> $p_0 = (1+c)/2$, $p_1 = (1-c)/2$, so the odds are $\cot^2(\theta/2)$, the bias is
> $2\log\cot(\theta/2)$, and $p_0p_1 = \sin^2\theta/4$. The bias is $2\log(2\cos(\pi/n))$ — a
> Chebyshev unit, the odds a Beraha number $B_n = 4\cos^2(\pi/n)$ — exactly when
> $\cot(\theta/2) = 2\cos(\pi/n)$, and the framework uses two members of that family:
>
> | direction | $\cos\theta$ | $\cot(\theta/2)$ | odds | bias | $p_0p_1$ | $\sin^2\theta$ |
> |---|---|---|---|---|---|---|
> | $[111]$, the magic angle (§4.1.3) | $1/\sqrt3$ | $2\cos(\pi/Z_A)$ | $2+\sqrt3 = \cot\frac{\pi}{12}$ | $\operatorname{Reg}\mathbb{Q}(\sqrt3) = 1.316957896924817$ | $1/Z_B$ | $2/3 = \cos^2([111],[110])$ |
> | the cell's extremality $r_0/a$ (§4.1.2) | $1/\sqrt5$ | $2\cos(\pi/S) = \varphi$ | $\varphi^2$ | $2\log\varphi = 0.962423650119207$, the height rung | $1/S = (r_0/a)^2$ | $4/5 = \sigma_1/S = c_i/J_i$ |
>
> Every entry is exact in $\overline{\mathbb{Q}}$. Three things follow. The bias the Gibbs model needs
> at the golden-extremality direction is **the height rung of Chapter 7 §7.3.1**, $2\log\varphi$ per
> rung in height, so the regulator pairing of the paragraph above is realised on the cell's own
> geometry and not only by analogy. That direction is the **unique** one with $p_0p_1 = \cos^2\theta$,
> and there $p_0p_1 = 1/S$ is the extremality $(r_0/a)^2$ itself while $\sin^2\theta = 4/5$ is
> simultaneously the Kerr/CFT charge per unit spin $c_i/J_i$ (§4.1.4d), the Ricci-surgery vertex yield
> $12/15$ (§4.6.6), and $\sin^2\theta_{\rm weak}$ (Chapter 5 §5.3.6b). And the dephased entropy of
> Eq. \eqref{eq:two-shell-dephased-entropy} has the closed form
> $$S_{[111]} = \tfrac12\log Z_B - \tfrac{1}{2\sqrt{n_c}}\log(2+\sqrt3) = 0.515706736463554327,\qquad
> S_{\rm golden} = \tfrac12\log S - \tfrac{1}{\sqrt S}\log\varphi = 0.589514485735048168,$$
> verified to sixty digits; $\tfrac1{2\sqrt{n_c}} = \tfrac12\cos\theta_{111}$ is the magic-angle
> cosine. Recorded as exact identities and an observation, since the shell operator of
> Eq. \eqref{eq:two-shell-adjacency-quotient} selects neither direction. *[theorem for the algebraic
> identities; computation for the entropies; identification for the readings]*

### D3 — into §4.5.2d, after the Satake/chemical-potential table (after line 4778)

> **What the substrate's own lattices are, in this dictionary (2026-09-06; receipt
> `04_substrate/sage/65_theta_satake_shells_icosian.sage`).** The theta series of the cascade's
> lattices are modular forms and can be sorted by the same rule. $\Theta_{E_8} = E_4$ has Hecke
> eigenvalue $\sigma_3(p) = 1+p^3$ and Satake pair $(p^3, 1)$: **both** chemical potentials are real,
> so every $E_8$ mode is of the condensed, photon type and none is of the Deligne type. The same holds
> at $d = 16$ for $E_8\oplus E_8$ and $D_{16}^+$, whose common theta series is $E_4^2$, because
> $\dim S_4 = \dim S_8 = 0$: at those two rungs no cuspidal mode exists at all. At $d = 24$,
> $\dim S_{12} = 1$ and both weight-12 theta series carry a cusp form —
> $\Theta_{E_8^3} = E_4^3 = E_{12} + \tfrac{432000}{691}\Delta$ and
> $\Theta_{\Lambda_{24}} = E_{12} - \tfrac{65520}{691}\Delta$ — whose Satake parameters are
> $2^{11/2}e^{\pm i\theta_2}$ with $\theta_2 = 1.8391714154$, i.e. imaginary chemical potentials. And
> the Leech coefficient is not free: $-\tfrac{65520}{691}$ is exactly minus the $q$-coefficient of
> $E_{12}$, so the cusp form is spent cancelling the Eisenstein $q$-coefficient — **rootlessness is
> the cuspidal admixture**. This is §4.4.1's rootful/rootless dichotomy read in the chemical-potential
> dictionary: roots are the condensed sector, and the massive modes of the substrate first exist at
> the rung where the theta series first has room for a cusp form. *[theorem for the modular algebra,
> Deligne for the bound; identification for the condensed/massive reading]*

### D4 — into §4.5.2b or §4.5.2c, after the two-shell table (after line 4155)

> **The icosian unit is the rung operator on the shells (2026-09-06; receipt
> `04_substrate/sage/65`, block (iii)).** With $P_\parallel = R^{\mathsf T}R/(5+\sqrt5)$ and
> $P_\perp = \bar R^{\mathsf T}\bar R/(5-\sqrt5)$ — verified $P_\parallel + P_\perp = I_8$,
> $P_\parallel^2 = P_\parallel$, rank 4, exactly in $\mathbb{Q}(\sqrt5)$ — multiplication by the
> icosian fundamental unit is the rational matrix $M_\varphi = \varphi P_\parallel + \bar\varphi
> P_\perp$. It preserves the $E_8$ lattice, satisfies $M_\varphi^2 = M_\varphi + I$ with
> $\operatorname{charpoly}(-M_\varphi) = (x^2+x-1)^4$ — the orbit-$a$ polynomial of §4.5, so
> $-M_\varphi$ is a golden operator in the sense of that subsection — and it acts on the fold as one
> rung: it maps Shell 1 **bijectively onto** Shell 2, and maps Shell 2 to 120 distinct lattice vectors
> of norm$^2$ $4$, outside the root system, at $\lvert R\beta\rvert^2 = 4\varphi^4$. So the ladder
> $\{\varphi^n\}$ of Chapter 7 §7.3.1, which that section identifies with the fundamental unit of the
> icosian ring, has exactly two rungs inside the root system, and the two 120-root shells are those
> two rungs. *[theorem, exact in $\mathbb{Q}(\sqrt5)$]*

### D5 — into §4.6.6, appended to the 2026-09-05 precision note on the W-entropy (after line 5790)

The text of B2 above, verbatim.

### D6 — into §4.6.7, after Theorem P (after line 6212)

> *The four starting means are framework fractions (2026-09-06; receipt `04_substrate/sage/61`).*
> Recomputed with independent exact transport, $\bar\kappa_w(167) = -3/20 = -n_c/(\sigma_1S)$,
> $\bar\kappa_w(197) = -5/18 = -S/h(E_7)$, $\bar\kappa_w(263) = -26/99 = -2N_+/(n_c^2\beta_0)$ and
> $\bar\kappa_w(349) = -13/42 = -N_+/(n_c\dim G_2)$. All four denominators are framework products and
> all four numerators framework integers; recorded as data, with the vocabulary-density guard stated —
> these are small rationals and no mechanism selects them. The same receipt reproduces Theorem C's
> nineteen curvatures edge for edge, and records that $349$ carries no positively curved edge at the
> Brandt weights, unlike $167$, $197$ and $263$. *[computation]*

### D7 — into §4.6.6, after the curvature-quantum paragraph (after line 5771)

> *The curvature quantum is the photon's flip cost (2026-09-06; receipt `04_substrate/sage/62`,
> block (2)).* In the flip-cost coordinate of Chapter 7 §7.3.1c, $x_q(s) = q^s + q^{1-s}$ and
> $u = 1/x_q$, the photon sits at $s = 1$ where $x_q(1) = q+1$ is the Perron eigenvalue and the graph
> degree, so $u = 1/(q+1)$ **is** the curvature quantum of this subsection, at $q = 2,3,5,7,11,13$
> alike. The Eisenstein factor $1-(q+1)u$ of $\det(I-uB_q)$ vanishes there, the mode's occupation
> diverges (§4.6.5), and the matter domain is $u$ strictly below one curvature quantum. The coordinate
> is symmetric under $s\to1-s$ with fixed point $s = \tfrac12$, where $x_q = 2\sqrt q$ is the Deligne
> edge. *[theorem for the change of variables; identification for reading the two $1/(q+1)$ as one]*

### D8 — into §4.9, as a new open problem

> - **Open problem** (2026-09-06, §4.6.7 and Chapter 7 §7.3.1c): which normalisation of the
>   Ollivier–Ricci tangent the physics selects. The flow of §4.6.6 fixes the total edge weight; the
>   tangent used for the lepton susceptibility fixes the row sums (the Ward condition, so that the
>   photon is preserved). They differ by $\operatorname{diag}(\mathrm{local}_i-\bar\kappa_w)B$ exactly,
>   and the two give $d\log m/d\rho$ differing by factors $35.16$ (muon) and $4.18$ (tau). A joint
>   geometry–field theory has to state which matrix enters the determinant, which is the sixth of the
>   seven missing assumptions in `cell_action_lepton_audit.md`. *[computation]*

---

## (E) The strongest connection found

**The mode gas of §4.6.5, the resolvent of §4.6.1, and the lepton mass equation are one function.**

$$\boxed{\;Z_p(x)-H \;=\; \operatorname{Tr}\bigl[x(xI-B)^{-1}\bigr]-H \;=\;\operatorname{Tr}\bigl[B(\beta I-B)^{-1}\bigr]\Big|_{\beta=x}\;=\;\sum_a\frac{u\lambda_a}{1-u\lambda_a}\;=\;\sum_a n_a,\qquad u=\tfrac1x\;}$$

with $n_a$ **exactly** the Bose–Einstein occupation §4.6.5 already writes,
$n_a = 1/(e^{\varepsilon_a}-1)$, $\varepsilon_a = -\log(u\lambda_a)$ (agreement $3.7\times10^{-68}$ on
every positive mode).

The number that carries it: at $u = 1/137$ the total occupation is
$$\sum_a n_a \;=\; 0.031875065404381,$$
which is the $\alpha$ partition shift §4.6.1 already prints at $\beta = 137$
(`experiments/sage/ch04_substrate/resolvent_is_lattice_response.sage`, quoted at line 5500 as
$0.031875065404$); and at $u = \varphi^{-n^*}$ the same sum is the correction term of the lepton mass
fixed point, $c\sum_a n_a = n^* - b - \delta$, verified exactly at both levels:
$0.00262151552961189885$ (muon) and $0.000624214660744210546$ (tau).

Its pole is the Ward factor: the photon mode $\lambda = 3$ contributes $3u/(1-3u)$, diverging at
$u = 1/3$ — which is simultaneously §4.6.5's "Bose-Einstein condensation onto the photon", the zero of
the Eisenstein factor of $\det(I-uB)$, the $p = 2$ local Euler factor of $\zeta(s)\zeta(s-1)$, the
Bose–Einstein threshold $\mu = \log2 = \varepsilon_2$ of §4.5.2d's Eisenstein row, and the Ollivier
curvature quantum $1/(q+1)$ of §4.6.6. The three physical points sit on one axis in the order
$u_\tau = 0.000288 < u_\mu = 0.004836 < \alpha = 0.007297 < 1/3$.

**Receipt:** `04_substrate/sage/67_mode_gas_occupation_is_the_lepton_correction.sage`, output
`_out/67_mode_gas_occupation_is_the_lepton_correction.{txt,json}` (differences $1.20\times10^{-65}$
and $3.52\times10^{-66}$ at 220 bits), with the Ward-factor half in
`62_kerr_cft_temperature_vs_gas.sage` block (3) and the curvature-quantum half in block (2).

**Tier: theorem-grade** for the algebraic identity and for $u_\gamma = 1/(q+1)$;
**computation-grade** for the four numbers; **identification-grade** for reading the three points on
the $u$ axis as one physical statement — that $\alpha$, the muon and the tau are the same gas read at
three flip costs, all below the photon's condensation.

The runner-up, and the prettier of the two: at the Bloch direction whose cosine is the cell's own
golden extremality $r_0/a = 1/\sqrt5$ (§4.1.2), the spinor half-angle cotangent is exactly $\varphi$,
the Gibbs odds are exactly $\varphi^2$, the bias is exactly $2\log\varphi$ — the height rung of
Chapter 7 §7.3.1 — the product of the populations is exactly $1/S = (r_0/a)^2$ (the unique direction
where that happens), and $\sin^2\theta = 4/5$ is the Kerr/CFT charge per unit spin, the Ricci-surgery
vertex yield, and $\sin^2\theta_{\rm weak}$ at once. Receipt
`04_substrate/sage/63_gibbs_bias_regulators_and_entropy.sage`, all checks exact in
$\overline{\mathbb{Q}}$. *[theorem for the algebra; identification for the reading]*
