# Chapter 11 against the chemical-potential / height thread — connection audit

Date: 2026-09-06. Agent: Opus, Chapter 11 (`11_qm_brandt_arithmetic/chapter.md`).
Nothing in this file has been applied to any chapter. No chapter, note or write-up was edited. No commit.

> **Main-session correction, 2026-09-07 (receipt `11_qm_brandt_arithmetic/sage/170`).** The C(f)(i)/B4 negative applies to the
> non-backtracking pencil on an undirected graph only. For the *directed* flip multigraph the linear determinant $1/\det(I - uB)$ — the
> lepton's Grassmann determinant — is an Euler product over prime directed cycles with nonnegative integer counts (Bowen–Lanford),
> $\pi_d = 4, 23, 10, 57, 56, 294, 348, \ldots$ at 167, brute-force confirmed for $d \le 7$ and exact as a power series to $O(u^{25})$ at
> 167, 197, 263, 349; for the pencil, $\pi_2 = e - 7$ with every other count nonnegative. The landed §11.5.1 text carries both paragraphs.

Terminology, per Tom's steer of 2026-09-06: the parameter `s` is **cost per flip / depth in bits**, not a
temperature. The extremal-Kerr cell has zero Hawking temperature and there is no bath. `−log u = n log φ`
is the cost of one 2-isogeny step; the "energies" of the primon gas are flip counts. The word
"temperature" appears below only inside quotations of Hartnoll–Yang or of existing thesis text.

---

## (0) What I read, with line ranges

**The thread, whole.**

| source | range | notes |
|---|---|---|
| `07_mass_spectrum/chapter.md` | 779–1390 (§7.3.1 through end of §7.3.1c) | Links 1–14, §7.3.1b, §7.3.1c; today's Link 3b, 13, 14 |
| `04_substrate/chapter.md` | 4531–4818 (§4.5.2d whole) | today's paragraph at 4754–4802 |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | 1–98 (whole) | |
| `cell_action_lepton_audit.md` | 1–284 (whole) | |
| `02_background_sm_precision/chapter.md` | 911–1049 (§chemical-potentials, §conformal-primon-gas, §two-routes) | |
| `11_qm_brandt_arithmetic/sage/_out/137_chemical_potentials_and_heights.txt` | 1–41 | |
| `11_qm_brandt_arithmetic/sage/_out/137a_twisted_root_numbers.txt` | 1–36 | |
| `07_mass_spectrum/sage/_out/77_banach_variable_is_the_hecke_temperature.txt` | 1–12 | |
| `experiments/sage/_out/cell_action_lepton_audit_check.txt` | 1–14 | |
| `experiments/sage/_out/lepton_banach_chemical_ricci.json` | `rows` (both, whole, incl. the 23×23 `Tdot`) | |

**My chapter, whole.** `11_qm_brandt_arithmetic/chapter.md`, 2182 lines, read in six passes:
1–330, 330–659, 659–1038, 1038–1377, 1377–1717, 1717–2016, 2016–2182.
Section map (`grep -n "^#"`): §11.0 (11), §11.1 (50), §11.2 (145) with §11.2.1 (147), §11.2.2 (156),
§11.2.3 (176), §11.2.4 (191), §11.2.5 (322), §11.2.6 (372); §11.3 (411); §11.4 (438) with §11.4.1 (440),
§11.4.2 (470), §11.4.3 (486); §11.5 (544) with §11.5.1 (546), §11.5.2 (561), §11.5.2b (601), §11.5.3 (646),
§11.5.4 (676); §11.6 (709) with §11.6.1 (711) … §11.6.7 (1195), §11.6.8 (1337), §11.6.8b (1451),
§11.6.8c (1519), §11.6.8d (1582), §11.6.8e (1667), §11.6.8f (1718 and 1789), §11.6.9 (1982);
§11.7 (2016); §11.8 (2044); §11.9 (2101).

**Receipts read whole.** `11_qm_brandt_arithmetic/sage/92_baryon_asymmetry_lives_in_the_odd_sector.sage`
(35 lines) and its `_out`; `_out/97_end_of_time_energies_and_the_series_threshold.txt`;
`11_qm_brandt_arithmetic/sage/103_height_of_the_golden_ladder.sage` (91 lines);
`11_qm_brandt_arithmetic/sage/41_qg_path_integral_ihara.sage` (74 lines);
`11_qm_brandt_arithmetic/sage/07_ollivier_ricci_optimal_transport.sage` (header + LP);
`11_qm_brandt_arithmetic/sage/122_exact_curvatures_and_fixed_point_lemmas.sage` (flow definition);
`05_brandt_hamiltonian/chapter.md` 2630–2700 (Theorem 1.6.K, verbatim);
`14_number_theory/rh_proof/scripts/05_ihara_roots.sage`.

**Lean, statements only (read, not built, not run).**
`16_riemann_hypothesis/lean_rh_final/RHClose/HeckeLOperator.lean` — header §"The object" (lines 15–62),
§3 `localSeries_mul_pencil`, §4 `heckeL`, `heckeL_photon_zeta` (line 413); the photon eigenvalue of the
matrix Dirichlet series is `(1 − N^{−s})(1 − N^{1−s})ζ(s)ζ(s−1)`.
`16_riemann_hypothesis/lean_rh_final/RHClose/BrandtUnitary.lean` — header (10–62) and the statement names:
`U_zero`, `U_add`, `U_mul_conjTranspose`, `U_mem_unitaryGroup`, `hasDerivAt_U`, `U_mulVec_eigen`,
`U_mulVec_psi` (photon `e^{−3it}`), `frequency_gap`, `gap_pos`, `Wc_commute_UB`, `U_eq_conj_UB`,
and `heat_trace_pos` (`0 < Tr e^{−τ S₂}`, the Wick-rotated partition function, line 333).

**Rebuild-rule search before writing any script.** Grepped `*/sage/*.sage` for `ihara`, `Hashimoto`,
`krein`, `wick`, `2u^2`, `chemical`, `Satake` (results listed in receipt 163's docstring). The corpus
files this work stands on and extends, named:
`11_qm_brandt_arithmetic/sage/41_qg_path_integral_ihara.sage` (the determinant `det(I − uB + 2u²I)`,
the Ramanujan poles, the walk counts `N_m`),
`.../92_baryon_asymmetry_lives_in_the_odd_sector.sage` (the sheet-swap projector and `tr(B^k|odd)`),
`.../97_end_of_time_energies_and_the_series_threshold.sage` (the fifteen eigenvalues in `s`),
`.../103_height_of_the_golden_ladder.sage` (the trace form and the rung heights),
`.../07_ollivier_ricci_optimal_transport.sage` and `.../122_exact_curvatures_and_fixed_point_lemmas.sage`
(the exact PPL curvatures and the normalised flow),
`.../137_chemical_potentials_and_heights.sage` + `137a` (today's Satake/regulator/twist receipts),
`07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage` (the change of variable),
`14_number_theory/rh_proof/scripts/05_ihara_roots.sage` (the same determinant, no prefactor),
`experiments/sage/lepton_banach_chemical_ricci.sage` (the tangent `Ṫ` and the roots).

**Blunt fact about the chapter.** `grep -i` over all 2182 lines returns **zero** occurrences of
*chemical*, *fugacity*, *Heegner*, *regulator*, *Gross*, *Grassmann*, *Gibbs*, *twist*, *Möbius*,
*Satake* (one, at line 112, and only to say the `t_k` are Satake parameters). The whole chemical-potential
and height thread is absent from Chapter 11 even though Chapter 11 already carries, in its own words,
the coordinate the thread runs in.

---

## (A) The map

`file:line` are in `11_qm_brandt_arithmetic/chapter.md` unless stated.

| # | Ch11 place | quoted sentence | thread item | relation | why (one sentence) |
|---|---|---|---|---|---|
| A1 | 74–76 | "On the $(q+1)$-regular tree the adjacency eigenvalue is $\lambda(s) = q^s + q^{1-s}$: real $s \in (\tfrac12, 1]$ is the complementary series … $s = \tfrac12 + it$ the principal series" | §7.3.1c eq. `lepton-banach-temperature` $x = 2^s + 2^{1-s}$; receipt 77 | **EXTENDS** (the strongest) | The lepton mass variable and Ch11's tree parameter are the *same function of s*; Ch7's ladder point $x = m/m_e$ is Ch11's eigenvalue slot, so the mass is read on the coordinate Ch11 already uses for the spectrum (receipt 160 (1)–(2)). |
| A2 | 83–90 (table) | "$1/\varphi = 0.618$ … principal … $t = 1.948376$ … **golden, odd**" | Link 13's $\theta_2/\pi = 0.693856106095$ and $0.429881019551$ (receipt 137 (1)) | **ALREADY STATED, in the other variable** | $t_a = \theta_a/\log 2$ and Link 13's $\theta_p$ are the same Satake angle; Ch11's fifteen $t_k$ are Ch4 §4.5.2d's chemical potentials at $p = 2$ divided by $\log 2$. |
| A3 | 92–93 | "with $t_k = \theta_k / \log 2$ where $\lambda_k = 2\sqrt2 \cos\theta_k$, and no complementary-series cuspidal mode at all — that is Deligne" | Ch4 §4.5.2d "the Deligne bound *is* the statement that the massive modes' chemical potentials are imaginary" | **CONSISTENT** | Same inequality, two readings: no complementary series ⟺ every Satake parameter has $|\alpha| = \sqrt p$ ⟺ $\operatorname{Re}\mu_p = \tfrac12\log p$ at both parameters. |
| A4 | 96–98 | "The **mass gap** is the principal-series threshold: $H = (q+1) - \lambda(s) = (\sqrt q - 1)^2 + \ldots$" | §7.3.1c "$x$ … has its minimum $2\sqrt2$, the Deligne edge, at the centre $s = \tfrac12$" | **CONSISTENT** | Both say the Deligne edge is the boundary of the real-$s$ branch; receipt 160 (2) puts the electron exactly there and the muon/tau strictly beyond. |
| A5 | 99–102 | "The **photon** sits at the two endpoints $s = 0, 1$ of the complementary series — the Ihara roots $u = 1, 1/q$ of the Eisenstein factor" | Link 13 "at the centre $s = 1$ the Eisenstein factor $\zeta(s)$ has Julia's Hagedorn pole"; audit's "$1 - 3u$ … zero at $s = 1$: True" | **ALREADY STATED** | Ch11's $s \in \{0,1\}$ endpoints and the audit's Ward factor $1 - 3u$ vanish at the same two points, verified again in receipt 160 (4)–(5). |
| A6 | 112–122 | "The $t_k$ are the Satake parameters of the newforms at the place $2$; Hartnoll–Yang's $\varepsilon_k$ are the archimedean parameters of weight-0 Maass forms. These are different places" | Link 13's "gas words identification-grade"; Ch5 §5.5.5 precision note | **CONSISTENT** | Ch11 already carries the exact caveat the thread needs; nothing in the thread weakens or strengthens it. |
| A7 | 124–141 | "the framework's **monodromy pairing** $([i],[j]) = w_i \delta_{ij}$ … makes $B_2(167)$ self-adjoint in a non-standard (Brandt-weighted) inner product" | receipt 137 (2)'s Gram matrix and the Rosati self-adjointness of Link 3 | **CONSISTENT** | Two different self-adjointness statements (Brandt weights on the graph; Rosati on $A_f$), both making a non-obviously-symmetric operator symmetric for a weighted form. |
| A8 | 161–167 | "$\lvert\langle j\vert U\vert i\rangle\rvert^2 = \ldots = \text{closed walk } i \to j \to i$ … **The square is the round trip**" | receipt 92 / Link's trace-form heights $L_{2n} = \operatorname{tr}(B^{2n}\vert_{\text{odd}})$ | **EXTENDS** | The trace-form heights are the *odd-sector round trips*: $\sum_n L_{2n}u^{2n}$ has denominator $1 - 3u^2 + u^4$ = the golden factor of $\det(I - u^2B^2)$, and $B^2$ is exactly §11.2.2's round trip (receipt 161 (c)). |
| A9 | 191–227 | "the Ward identity … $P = B_2/(q+1)$ is a **stochastic matrix** … **Time and probability are one conservation law**" | the note's tangent $\dot T_{ij} = B_{ij}[\sum_k P_{ik}\kappa_{ik} - \kappa_{ij}]$, $P = B/3$ | **EXTENDS** | The note's $P = B/3$ is literally §11.2.4's stochastic matrix, and the note's row-sum-zero condition is §11.2.4's Ward conservation carried to the tangent (receipt 165 (3): $\dot T\mathbf 1 = 0$ exactly). |
| A10 | 229–238 | "**The Krein generalization (Turok).** … the Born rule must be generalized to keep probabilities positive" | the note's occupation $N_a$ "need not be positive" | **EXTENDS** | Receipt 162 (4): the sign of $N_a$ at both lepton roots is exactly the Krein sign of the mode, 11+/12− at 263 and 15+/14− at 349, all matching; the Krein-negative sector is the negative-occupation sector. |
| A11 | 333–341 | "define the **indefinite (Krein) inner product** … Its inertia is exactly $(n_+, n_-) = (8, 7)$" | receipt 137's two places; §7.3.1's matter place $\sigma_1: a_2 \mapsto -\varphi$ | **CONTRADICTS in wording** (see B2) | Ch11 calls $-\varphi$ the *ghost*; Ch7 Link 1/receipt 104 call the $-\varphi$ embedding the *matter place* where $m^2 = h_1\varphi^{2n}$ lives. |
| A12 | 356–359 | "the eigenvector at $\lambda = 1/\varphi$ has Krein norm $[v,v] = +1/\varphi > 0$ (physical), the one at $\lambda = -\varphi$ has $[v,v] = -\varphi < 0$ (ghost)" | Link 1, Link 4 | **CONTRADICTS in wording** | Same as A11; both reproduced exactly in receipt 162 (6) ($+0.618033988749895$, $-1.618033988749895$, photon $+3$). |
| A13 | 413–422 | "the Bass-Ihara determinant $\det(I - Bu + 2u^2 I)$ has its $28 = 2\cdot14$ poles exactly on $\lvert u\rvert = 1/\sqrt2$" | §7.3.1c's $u = t/(1+2t^2)$ and $\det(I - uB) = \det(I - tB + 2t^2I)/(1+2t^2)^H$ | **EXTENDS** | The lepton's linear determinant *is* this Ihara determinant at the flip-cost variable $t$, over the Jacobian; verified exactly in $\mathbb{Q}(t)$ at 167, 263, 349 (receipt 163 (ii)). |
| A14 | 486–504 (table) | "Galois $\sigma: \sqrt5 \to -\sqrt5$ … $\sigma_x$ … **$\mathcal{C}$** ($S^+ \leftrightarrow S^-$)" | Link 1 "The Galois conjugation … §11.4.3 reads that conjugation as charge conjugation" | **ALREADY STATED** | Link 1 cites this line; the thread adds only that the two places are $\sigma_1: a_2 \mapsto -\varphi$ and $\sigma_2: a_2 \mapsto 1/\varphi$, a labelling Ch11 does not carry (see B2). |
| A15 | 506–527 | "the orbit-a eigenpair $\{1/\varphi, -\varphi\}$, which are the roots of $T^2 + T - 1$ = the **fundamental unit of $\mathbb{Z}[\varphi]$ and its Galois conjugate**" | Ch4 §4.5.2d "the lepton ladder's rung is the corresponding quantity for $\mathbb{Q}(\sqrt5)$: $\log\varphi$ … per rung" | **EXTENDS** | Ch4's new sentence makes $\log\varphi$ the *regulator* of the field whose fundamental unit this is; Ch11 has the unit but not the regulator reading. |
| A16 | 546–559 | "The quantum path integral — the sum over histories — is the **Ihara zeta**" | the audit's $\Gamma_F = -\log\det K$, "one complex Grassmann multiplet" | **EXTENDS + needs precision** (B3, B4) | Receipt 164: the Ihara determinant factors as $\prod_a(1-\alpha_a u)(1-\beta_a u)$ with $\alpha_a\beta_a = 2$, i.e. it *is* a Grassmann determinant of the doubled (Frobenius) spectrum; the audit's $\det(I - uB)$ is the same object with the Verschiebung $2u^2$ dropped. |
| A17 | 561–599 | "Measurement collapse is the **Atkin-Lehner involution** $W$ … $W$ IS Connes' real structure $J$" | receipt 92's projector $P_- = (I - T_{167})/2$, Link 11's "root-number-odd sector … Turok's CPT-odd sheet" | **CONSISTENT** | The sheet-swap projector of receipt 92 is built from exactly this $W = T_{167}$; the trace-form heights live in its $-1$ eigenspace. |
| A18 | 676–683 | "**Decoherence is the Ramanujan decay.** … the cuspidal-to-vacuum ratio decays as $(\sqrt2/3)^k$" | Link 13 "the photon gas condenses at the temperature where the golden gas's partition function vanishes" | **CONSISTENT** | Same two scales, $\sqrt 2$ (cuspidal) and $3$ (Eisenstein); receipt 160 (3) gives the exact fugacity modulus $\lvert z\rvert = 2^{1/2-s}$ that interpolates them. |
| A19 | 685–705 | "$\lvert a_2\rvert \le 2\sqrt2$ (Ramanujan-Petersson, Deligne 1974) $=$ $\lvert S\rvert \le 2\sqrt2$ (CHSH / Tsirelson)" | §7.3.1c "$x$ … minimum $2\sqrt2$, the Deligne edge, at the centre $s = \tfrac12$" | **CONSISTENT** | The Tsirelson number and the minimum of the lepton mass coordinate are the same number, for the same reason. |
| A20 | 1073–1113 | "the **Wick rotation** … the Galois conjugation $\sqrt5 \to -\sqrt5$ swaps the orbit-a unit pair" | Link 4's mirror ladder $h_2\varphi^{-2n}$, Link 11's antimatter place | **CONSISTENT** | Ch11's Galois swap and Ch7's two-place split are the same involution; Ch7 adds the measured ratio $h_2/h_1 = 0.797802852800$. |
| A21 | 1195–1256, 1258–1296 | "the normalised Ollivier-Ricci flow $dw/dt = -\kappa\cdot w$"; curvature table "EM $q=2$ … 19 edges … mean $\kappa = -0.175$ … 4 / 6 / 9" | the note's Ollivier tangent at the particle levels | **CONSISTENT numerically, DIFFERENT object** (B5) | Receipt 165 (1) reproduces the table exactly in rationals ($4$ positive, $6$ zero, $9$ negative, mean $-10/57 = -0.17544$), but the note's tangent is the *row-normalised* variant, not the chapter's globally-normalised flow. |
| A22 | 1337–1358 (Pillar 1) | "**Pillar 1 — the Ward identity IS time.** The row sum $q + 1 = 3$ … **The speed of light is a Ward identity**" | the audit's "The Ward mode is explicit. If $Sv = 3v$, then $Kv = (1-3u)v$ … no priming is appropriate on the lepton domain $u < 1/3$" | **EXTENDS** | The Ward mode Ch11 calls time is the audit's Eisenstein factor $1 - 3u$ of the lepton determinant; the lepton domain $u < 1/3$ is exactly "cost per flip above the graph's own $\log 3$" (receipt 163 (iii)). |
| A23 | 1360–1376 (Pillar 2) | "The Krein index $n_+ - n_- = 8 - 7 = 1$ IS the number of time dimensions" | — | **CONTRADICTS at other levels** (B1) | Receipt 162 (1): the index is $+1$ at 167 and 349 but $-1$ at 263 (inertia $(11,12)$). |
| A24 | 1416–1420 | "$J = \hbar$ at extremal Planck mass … The Kerr/CFT central charge $c_L = 12J/\hbar = 12 = Z_A$" | Ch4 §4.5.2d's "$\pi/12$ is the $\mathbb{Z}/12 = Z_A$" | **CONSISTENT** | Two independent appearances of $Z_A = 12$ as an angle denominator and a central charge; no new computation offered here. |
| A25 | 1422–1438 | "the Atkin-Lehner involution $W$ gives $N_-$ time-antisymmetric modes … total **24**" | receipt 92's $\dim(\text{odd}) = 2$ at 167 | **CONSISTENT** | $N_- = 2$ at 167 is the dimension of the sheet-swap-odd space in which $L_{2n}$ is computed. |
| A26 | 1508–1515 | "at $q = 2$: the cell geometry is nearly transparent … $\alpha = 1/137$ of the cavity modes get trapped" | — | no relation found | The Hecke-ladder radial reading has no counterpart in the thread. |
| A27 | 1600–1620 | "the probe's 'matter density' is three minus the self-loop count at $v$ … A genuine matter density for the field-equation test remains to be defined" | the note's "the graph Ricci update and scalar Banach update act on different variables"; the audit's item 6 | **CONSISTENT** | Both say the same open item from two sides: no matter density, and no joint action forcing the tangent. |
| A28 | 1694–1700 | "$\zeta(u)^{-1} = \det(I - uB_2 + 2u^2 I) = \exp(\sum_m N_m u^m/m)$, the sum over closed-geodesic histories. … The histories $N_m = \{4, 20, 18, 38, 60, 144\}$" | Theorem 1.6.K (Ch5 §5.5.5); the note's Euler-product reading | **CONTRADICTS** (B3) | Two errors in one line: $\zeta^{-1}$ and $\exp(\sum N_m u^m/m)$ are reciprocals of each other, not equal; and the $\{4,20,18,38,60,144\}$ are the Chebyshev traces $\operatorname{Tr}p_m(B)$, which are *not* the coefficients of $-u\,d\log\det/du$ (receipt 163 (i)). |
| A29 | 1789–1812 (§11.6.8f "the square is a norm") | "the Néron–Tate height on $A_f(\mathbb{Q}) = \mathbb{Z}[\varphi]P$ is **one** form, $\operatorname{Tr}(w\,x\bar x)$" | Link 3 / Link 3b / receipt 137 (2), corrected today | **CONTRADICTS** (B6) | The norm form $\operatorname{Tr}(w\,x\bar x) = N(x)\operatorname{Tr}(w)$ is $-\operatorname{Tr}(w) < 0$ at $x = \varphi$ and is not a height; the height is the trace form $\operatorname{Tr}(w\,x^2)$. |
| A30 | 1839–1861 | "with $\tilde n = n$, BCJ's own case, the double copy of a golden quantity is its one-place *square*, which is the object … Chapter 7 §7.3.1 [uses] for the height; the Galois-conjugate choice below gives the *norm*, a different bilinear object" | Link 3's correction | **CONSISTENT and already correct** | This 2026-09-05 precision note already draws exactly the square/norm distinction that Link 3 formalised on 2026-09-06; only line 1809's formula was left uncorrected. |
| A31 | 1875–1934 | "the framework's quaternion Gram block at level 167 … $G_{167} = \begin{pmatrix}84 & 167\\167 & 334\end{pmatrix}$, $\det G_{167} = 167$" | receipt 137 (2)'s Gram matrix of $\operatorname{Tr}(w x^2)$, $\det = 5\,h_1h_2$ | **CONSISTENT, different object** | Two $2\times2$ Gram matrices with named determinants ($167 = p_\alpha$; $5N(w) = 5h_1h_2 = 0.124824235001$); no relation established, and none claimed. |
| A32 | 1941–1959 | "**The mixing time is the renormalization cycle.** … $\tau_{\text{mix}} = -\log K = \log 5808 = 8.667$" | §7.3.1c's contraction bounds $\lvert F_n\rvert < 0.001729$ (muon), $< 0.000367$ (tau) | **CONSISTENT, unrelated constants** | Both are Banach Lipschitz numbers; the lepton one is $\sim10^{-3}$, the $\alpha$ one $1/5808$; no shared derivation. |
| A33 | 2029–2040 (§11.7) | "the Born rule IS the Weil positivity statement … $Q(f,f) = 2\sum_{\gamma>0}\lvert\hat f(\tfrac12+i\gamma)\rvert^2$" | Link 13's $L'(f_6^\sigma,1)$ at the central zero | **CONSISTENT** | Both put the physics at the centre of an $L$-function; Ch11 at $\tfrac12$ for $\zeta$, the thread at $s = 1$ for weight 2 (the same point after the standard shift). |
| A34 | 2101–2177 (§11.9) | eleven open problems | Link 12's three open items | no overlap | Ch11's open list and Ch7's open list are disjoint; the thread closes nothing in §11.9 and opens nothing new there. |
| A35 | `RHClose/BrandtUnitary.lean` `heat_trace_pos` | "`Z(τ) = Tr e^{−τ S₂} > 0` for every real `τ`" | Link 13's partition function | **EXTENDS** | The kernel already carries a positive partition function of the level-167 spectrum; it is $\operatorname{Tr}e^{-\tau S}$, a *different* partition function from $1/\det(I - uB)$ (receipt 160 (6) gives both), and the chapter does not say which one the gas is. |

---

## (B) Contradictions and errors, each with the exact corrected sentence

Additive only. Every correction is a replacement sentence to be inserted next to (not instead of) the
existing text, per the never-delete rule; where a formula is simply wrong, the replacement formula is given.

### B1 — §11.6.8 Pillar 2 (line 1366): the Krein index is not $+1$ at every level

**Existing.** "The Krein index $n_+ - n_- = 8 - 7 = 1$ IS the number of time dimensions — the Lorentzian
signature $(7, 1)$ of the 8D cell emerges from the eigenvalue count."

**Measured (receipt 162 (1), exact eigenvalue sign counts on $B_2(p)$, $p = 167, 263, 349$).**
$167: (8, 7)$, index $+1$. $263: (11, 12)$, index $-1$. $349: (15, 14)$, index $+1$.
§11.6.8b (lines 1496–1506) already records that the index varies with the Hecke frequency $q$
($[1,3,1,1,1,1]$ at $q = 2,3,5,7,11,13$) and restricts the time reading to $q = 2$; it does not record
that the index also varies with the *level*.

**Corrected sentence to add after line 1370.**

> *Precision, 2026-09-06 (receipt `11_qm_brandt_arithmetic/sage/162`).* The index $+1$ is a fact about the
> vacuum level, not about the tower: the eigenvalue sign counts of $B_2(p)$ are $(8,7)$ at $p = 167$,
> $(11,12)$ at $p = 263$ and $(15,14)$ at $p = 349$, so the Krein index is $+1$, $-1$, $+1$. The
> "index $=$ one time dimension" reading is therefore a statement about $B_2(167)$ at $q = 2$ alone — the
> same restriction §11.6.8b makes across Hecke frequencies, now also across levels. What survives at every
> level is the *straddle*: the physical/ghost split is the sign of the eigenvalue, and receipt 162 (4)
> identifies that sign with the sign of the Hartnoll–Yang charged-pair occupation number at the place 2.
> *[computation]*

### B2 — §11.2.5 (lines 356–359) and §11.4.3: "ghost" collides with Chapter 7's "matter place"

**Existing (§11.2.5).** "the eigenvector at $\lambda = 1/\varphi$ has Krein norm $[v,v] = +1/\varphi > 0$
(physical), the one at $\lambda = -\varphi$ has $[v,v] = -\varphi < 0$ (ghost)."

**The thread's labelling (Ch7 §7.3.1b Link 1, receipt 104's table header).** "place 1 the $a_2 = -\varphi$
embedding, place 2 the $a_2 = 1/\varphi$ embedding", with $h_1 = 0.176895449810$ at place 1 and
$h_2 = 0.141127694506$ at place 2, and Link 4: "mass squared is the height at the place where matter
lives", i.e. $m^2 \leftrightarrow h_1\varphi^{2n}$ at the $-\varphi$ place.

**So Chapter 11 calls $-\varphi$ the ghost and Chapter 7 calls the $-\varphi$ place the matter place.**
These are two different objects — a Krein norm of an eigenvector inside one 15-dimensional space, and a
real embedding of the coefficient field $\mathbb{Q}(\sqrt5)$ — and the numbers do not conflict
(receipt 162 (6) reproduces $+0.618033988749895$ and $-1.618033988749895$ exactly). The *words* conflict.

**Sentence to add after line 359.**

> *A labelling note (2026-09-06).* "Physical" and "ghost" here are Krein signs of eigenvectors inside
> $\mathbb{C}^{15}$; they are not the same labels as Chapter 7 §7.3.1b's "matter place" and "antimatter
> place", which are the two real embeddings $\sigma_1: a_2 \mapsto -\varphi$ and
> $\sigma_2: a_2 \mapsto 1/\varphi$ of the coefficient field. Chapter 7 puts $m^2 = h_1\varphi^{2n}$ at
> $\sigma_1$, the $-\varphi$ embedding — the one this section calls Krein-negative. Nothing is
> inconsistent (an embedding of a number field carries no Krein sign), but the two vocabularies must not
> be merged: the Krein straddle is a statement about the 15-dimensional Brandt module, the two places are
> a statement about $\mathbb{Q}(\sqrt5)$. *[identification]*

### B3 — §11.6.8e (line 1695): the path-integral formula is inverted, and the $N_m$ are the wrong sequence

**Existing.** "$\zeta(u)^{-1} = \det(I - uB_2 + 2u^2 I) = \exp(\sum_m N_m u^m/m)$, the sum over
closed-geodesic histories. … The histories $N_m = \{4, 20, 18, 38, 60, 144\}$"

Two errors. (i) $\zeta(u)^{-1} = \det(\cdots)$ and $\zeta(u) = \exp(\sum_m N_m u^m/m)$ are *reciprocals*;
as written the line asserts $\zeta = \zeta^{-1}$. (ii) The sequence $\{4, 20, 18, 38, 60, 144\}$ is
$\operatorname{Tr}p_m(B)$ with $p_0 = I$, $p_1 = B$, $p_m = Bp_{m-1} - qp_{m-2}$ (receipt 41's `pm`), which
is the *closed non-backtracking walk count with tails allowed*, i.e. the Seeley–DeWitt/spectral-action
coefficient. The coefficients of $-u\,\frac{d}{du}\log\det(I - uB + 2u^2I)$ are a different sequence:
$\{4, -10, 10, -2, 24, 68, 144, 158, 622, 870, \ldots\}$ (receipt 163 (i)), with negative entries.

**Corrected sentences.**

> The QG path integral is
> $\zeta_I(u) = \det(I - uB_2 + 2u^2 I)^{-1} = \exp\bigl(\sum_m N_m u^m/m\bigr)$, the generating function
> of the closed-geodesic histories, with $N_m$ the coefficients of
> $-u\,\frac{d}{du}\log\det(I - uB_2 + 2u^2 I) = \{4, -10, 10, -2, 24, 68, 144, 158, \ldots\}$
> (receipt `11_qm_brandt_arithmetic/sage/163`). Its unitarity *is* the graph-RH: all $28$ cuspidal poles lie
> on the Ramanujan circle $|u| = 1/\sqrt2$ (Deligne). The Seeley–DeWitt / Lagrangian coefficients
> $\{4, 20, 18, 38, 60, 144\}$ are a *different* trace of the same operator — $\operatorname{Tr}p_m(B_2)$
> with $p_m = B_2p_{m-1} - qp_{m-2}$ (receipt 41), the non-backtracking walk counts with tails allowed —
> and the two sequences are related exactly by
> $\operatorname{Tr}A_m = N_m + H\,[m = 2] + \operatorname{Tr}p_{m-2}(B_2)$, where $A_m$ is the tailless
> recursion $A_2 = B_2^2 - (q+1)I$; equivalently the difference series is
> $u^2\operatorname{Tr}\bigl[(I - uB_2 + 2u^2I)^{-1}\bigr]$ (receipt 163 (i), verified as a power-series
> identity to $O(u^{21})$). *[computation]*

### B4 — §11.5.1 and §11.6.8e: the Euler-product-over-prime-cycles reading fails at 167

**Existing (§11.5.1, lines 548–558).** "The quantum path integral — the sum over histories — is the
**Ihara zeta** of $B_2(167)$ … equals the sum over closed flip-paths on the supersingular graph, which is
the Ihara zeta (the generating function of closed non-backtracking walks)."

**Measured (receipt 163 (i)).** Three independent structural obstructions show the level-167 flip graph is
not an undirected multigraph at all: (1) the sum of out-degrees is $3 \times 15 = 45$, odd, so no
undirected multigraph on 15 vertices has these degrees; (2) the symmetrised adjacency $A = B\operatorname{diag}(w)$
with the Brandt monodromy weights $w = (2,1,1,1,1,1,1,1,1,1,1,3,1,1,1)$ has row sums in $\{3,4,5\}$, not
constant; (3) $A$ has an odd diagonal entry $A_{14,14} = 1$, half a self-loop. Consequently the classical
Bass–Hashimoto prefactor $(1-u^2)^{r-1}$ of Ch5 §5.5.5 has $r - 1 = (q-1)H/2 = 15/2$, a half-integer.
Möbius-inverting $1/\det(I - uB + 2u^2I)$ gives prime-cycle counts
$\pi_m = 4, -7, 2, 2, 4, 12, 20, 20, 68, 86, \ldots$ — **$\pi_2 = -7 < 0$**. With the forced exponent
$15/2$ restored, $\pi_2 = 1/2$, still not an integer. Only the ad-hoc integer exponents $r - 1 = 7$ or $8$
give nonnegative integers, so no Euler-product reading is forced by the object.
**Control (receipt 163 (i)), validating the machinery on a genuine 3-regular graph:** on the Petersen
graph, $\det(I - uW) = (1-u^2)^{|E|-|V|}\det(I - uA + 2u^2I)$ holds exactly, the tailless $N_m$ from
$\det(I - uW)$ are $\{0,0,0,0,120,120,0,240,360,1320\}$, the $\pi_m$ are all nonnegative integers
$\{0,0,0,0,24,20,0,30,40,120\}$, and $\prod_m(1-u^m)^{-\pi_m} = 1/\det(I - uW)$ to $O(u^{21})$.

**Sentence to add after line 558 (and cross-referenced from §11.6.8e).**

> *Precision, 2026-09-06 (receipt `11_qm_brandt_arithmetic/sage/163`).* "Ihara zeta" here means the
> determinant $\det(I - uB_2 + 2u^2I)^{-1}$, which is what every receipt computes and what Theorem 1.6.K
> factorises. It is *not*, at level 167, an Euler product over prime cycles of a graph: the level-167 flip
> multigraph does not exist as an undirected object (the out-degrees sum to the odd number $45$; the
> symmetrised adjacency $B\operatorname{diag}(w)$ has row sums $3, 4, 5$; it has the odd diagonal entry
> $A_{14,14} = 1$), and Möbius-inverting the determinant gives $\pi_2 = -7$, a negative cycle count.
> The determinant identity is exact and is the load-bearing one:
> $\det(I - uB_2 + 2u^2I) = (1-u)(1-2u)\prod_{f}(1 - a_f(2)u + 2u^2)$ over the fourteen newforms, verified
> with remainder $0$ and quotient degree $28$, and numerically to $2.5\times10^{-15}$ at $u = 1/7$
> (receipt 163). The "sum over closed geodesics" is therefore the *determinant's* generating function, not
> a literal cycle enumeration on a graph at this level. *[computation; the factorisation theorem-grade on
> Bass–Hashimoto + Eichler/Jacquet–Langlands]*

### B5 — §11.6.7: the note's Ricci tangent is not this section's flow

**Existing (line 1258).** "Running the normalised Ollivier-Ricci flow $dw/dt = -\kappa \cdot w$ on
$B_2(167)$ with the actual Wasserstein-1 curvatures".

**Measured (receipt 165).** With one exact curvature table (PPL, unweighted graph distance, Brandt
weighting — reproducing §11.6.7's table exactly: $4$ positive, $6$ zero, $9$ negative, mean
$-10/57 = -0.175438\ldots$, and the four positive edges $(0,1), (7,8), (7,13), (8,13)$ all at $+1/3$):

- the note's tangent $\dot T_{ij} = B_{ij}\bigl[\sum_k P_{ik}\kappa_{ik} - \kappa_{ij}\bigr]$ has **every
  row sum exactly $0$** (Ward preserved) and is **not symmetric**, and it moves the self-loops
  ($\dot T_{00} = 2/9$, $\dot T_{14,14} = -2/9$);
- the chapter's flow, linearised, is $\dot W_{ij} = w_{ij}(\bar\kappa_w - \kappa_{ij})$ with
  $\bar\kappa_w = -3/20$, and its row sums are
  $(-29/30, 11/20, 53/60, 13/60, -7/60, 13/60, -7/60, -47/60, -47/60, 53/60, 73/60, -9/20, -3/20, -47/60, 11/30)$,
  **not zero**, and its diagonal is zero (self-loops are not flowed);
- the two differ in $40$ of $225$ entries, $\max|\dot T - \dot W| = 67/90$, $\operatorname{rank}\dot T = 13$,
  $\operatorname{rank}\dot W = 15$, and the entrywise ratios take $15$ distinct values on the support of
  $\dot W$ (so neither is a multiple of the other);
- **the note's tangent is exactly the row-normalised flow tangent**: replacing the global
  $\bar\kappa_w$ by the per-row $\sum_j w_{ij}\kappa_{ij}/\sum_j w_{ij}$ reproduces $\dot T$ entry for
  entry (`row_normalised_flow_equals_note: True`).

Second method for the negative, as required: the row sums are a definitional check independent of the
entrywise comparison — $\dot T\mathbf 1 = 0$ and $\dot W\mathbf 1 \ne 0$ settle it without any curvature
arithmetic.

**Sentence to add after line 1296.**

> *The two tangents, distinguished (2026-09-06; receipt `11_qm_brandt_arithmetic/sage/165`).* The flow of
> this section normalises globally on symmetric edge weights, so its linearisation
> $\dot w_{ij} = w_{ij}(\bar\kappa_w - \kappa_{ij})$, $\bar\kappa_w = -3/20$, does **not** preserve the
> Ward row sum — its row sums run from $-29/30$ to $73/60$. The tangent used in the lepton Banach note
> (`LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md`), $\dot T_{ij} = B_{ij}[\sum_k P_{ik}\kappa_{ik} - \kappa_{ij}]$
> with $P = B/3$, is the **row-normalised** version of the same object: on the same exact curvature table
> it is reproduced entry for entry by replacing $\bar\kappa_w$ with the per-row average, and every row sum
> is exactly $0$, so the Eisenstein mode at $3$ survives. The two tangents differ in $40$ of $225$ entries,
> with $\max$ difference $67/90$, and neither is a multiple of the other. So the note's Ricci response is
> not "the first step of §11.6.7's flow"; it is the first step of the Ward-preserving flow, which is the
> construction `cell_action_lepton_audit.md` §Ricci coupling says is required. *[computation]*

### B6 — §11.6.8f line 1809: the height is the trace form, not the norm form

**Existing.** "the Néron–Tate height on $A_f(\mathbb{Q}) = \mathbb{Z}[\varphi]P$ is **one** form,
$\operatorname{Tr}(w\,x\bar x)$, whose two real-place components $h_1\varphi^{2n}$ and $h_2\varphi^{-2n}$
are the ladder squared and its decaying mirror".

**The correction made today** (Ch7 §7.3.1 line 865, Link 3 line 1037, receipt 137 block (2), receipt 103's
comment lines 8 and 12): $\operatorname{Tr}(w\,x\bar x) = N(x)\operatorname{Tr}(w)$, which at $x = \varphi$
(where $N(\varphi) = -1$) equals $-\operatorname{Tr}(w) < 0$ and is therefore not a height. The height is
the **trace form** $\operatorname{Tr}(w\,x^2) = \sigma_1(w)\sigma_1(x)^2 + \sigma_2(w)\sigma_2(x)^2$,
each place squaring its own embedding. Receipt 137 (2) prints it: `det Gram == 5 N(w) == 5 σ₁(w) σ₂(w): True`.

**Corrected sentence (replace the formula in line 1809, keeping the sentence).**

> A fifth register, added 2026-09-05 and corrected 2026-09-06 (receipt 137 (2)): the Néron–Tate height on
> $A_f(\mathbb{Q}) = \mathbb{Z}[\varphi]P$ is **one** form, the trace form
> $\hat h(xP) = \operatorname{Tr}_{\mathbb{Q}(\sqrt5)/\mathbb{Q}}(w\,x^2) = \sigma_1(w)\sigma_1(x)^2 + \sigma_2(w)\sigma_2(x)^2$
> — *not* the norm form $\operatorname{Tr}(w\,x\bar x) = N(x)\operatorname{Tr}(w)$, which is
> $-\operatorname{Tr}(w) < 0$ at $x = \varphi$ — whose two real-place components $h_1\varphi^{2n}$ and
> $h_2\varphi^{-2n}$ are the ladder squared and its decaying mirror (Chapter 7 §7.3.1, receipts 103, 137).
> This is the same square-versus-norm distinction the precision note below draws for BCJ: the height is the
> *square at each place, summed*, which is the trace form; the norm is the other bilinear object.

Note that this makes §11.6.8f *internally* consistent: the 2026-09-05 precision note at lines 1839–1842
already says "with $\tilde n = n$, BCJ's own case, the double copy of a golden quantity is its one-place
*square*, which is the object … Chapter 7 §7.3.1 [uses] for the height; the Galois-conjugate choice below
gives the *norm*, a different bilinear object, and the two should not share the name". Line 1809 is the one
place in the subsection that still names the norm form as the height.

### B7 — §11.1 line 75: the lepton mass points lie outside the range this sentence describes

**Existing.** "real $s \in (\tfrac12, 1]$ is the complementary series ($|\lambda| > 2\sqrt q$), …
and $s \in \{0, 1\}$ the trivial representation ($\lambda = q + 1$)."

**Measured (receipt 160 (2)).** The muon sits at $s = 7.691803595388$ and the tau at
$s = 11.763721827174$, both real and $> 1$, where $x = 2^s + 2^{1-s}$ is $206.768282708467$ and
$3477.228275323682$ — above the Perron value $3$, hence outside the tree's unitary dual entirely. This is
not a contradiction; it is the missing clause.

**Sentence to add after line 80.**

> The classification continues past the endpoint: real $s > 1$ gives $\lambda(s) > q+1 = 3$, above the
> Perron eigenvalue, so no representation sits there and no eigenvalue of $B_2(p)$ does either. That
> region is exactly the lepton domain of Chapter 7 §7.3.1c — $u = 1/\lambda < 1/3$, cost per flip
> $-\log u > \log 3$ — where the resolvent $\operatorname{Tr}[x(xI-B)^{-1}]$ is finite and every factor of
> $\det(I - uB)$ is strictly positive (receipt `11_qm_brandt_arithmetic/sage/162`, checked at
> $x = 4, 10, 100, 3477$ and $p = 167, 263, 349$: $0$ non-positive factors of $15$, $23$, $29$). The
> spectrum lives on $\operatorname{Re}s = \tfrac12$ and at $s \in \{0,1\}$; the masses live strictly
> beyond $s = 1$. *[computation]*

---

## (C) Sage tests

All receipts are in `11_qm_brandt_arithmetic/sage/`, outputs (text + JSON) in
`11_qm_brandt_arithmetic/sage/_out/`. Each ran in under two minutes except 165 (~3 minutes, 19 exact PPL
transports). Every hypothesis was written into the script docstring before the run.

### C(a) — the Wick rotation: what the electron's point is in Chapter 11's unitary language
**Receipt `160_temperature_coordinate_is_the_tree_parameter.sage`** → `_out/160_*.txt`, `_out/160_*.json`.

**Hypothesis (before the run).** The lepton mass coordinate $x = 2^s + 2^{1-s}$ of §7.3.1c is
term-for-term Chapter 11 §11.1's tree parameter $\lambda(s) = q^s + q^{1-s}$ at $q = 2$; the electron's
$\tau = 1.7448$ is the point where the mass slot $x$ equals $1$; and the $p = 2$ fugacity
$z_a = \alpha_a 2^{-s}$ has modulus $1$ exactly on $\operatorname{Re}s = \tfrac12$.

**Numbers.**
- All fifteen eigenvalues of $B_2(167)$ recomputed in $s$ independently of receipt 97 and agreeing with
  it: photon $\lambda = 3$ at $s = 1$; the two golden modes at $s = \tfrac12 + 1.948375598742\,i$
  ($\lambda = 1/\varphi$, $\theta = 1.350511052940$) and $s = \tfrac12 + 3.144805759427\,i$
  ($\lambda = -\varphi$, $\theta = 2.179813245556$); round-trip error $\le 2.37\times10^{-66}$ at 220 bits.
  These $\theta$ are exactly the two chemical potentials of receipt 137 (1),
  $\theta_2/\pi = 0.693856106095$ and $0.429881019551$.
- Mass points: photon $x = 3$ at $s = 1$, $|r| = |2^{1/2-s}| = 0.7071067811865$; electron $x = 1$ at
  $s = \tfrac12 + 1.744837513313\,i$, $|r| = 1$ exactly; muon $x = 206.768282708467$ at
  $s = 7.691803595388$, $|r| = 6.839925868916\times10^{-3}$; tau $x = 3477.228275323682$ at
  $s = 11.763721827174$, $|r| = 4.067072059477\times10^{-4}$.
- $\cos^2(\tau_e\log 2) = 0.125000000000000$ exactly (i.e. $1/8$).
- The fugacity $z_a(\tfrac12 + i\tau) = e^{i(\theta_a - \tau\log 2)}$ has $|z_a| = 1.000000000000000$ for
  all fourteen cuspidal modes at $\tau = \tau_e$; its argument at the electron's point runs from
  $-0.841691098841$ to $+1.483846107272$, and $z_a = 1$ (unit fugacity, occupation pole) happens exactly
  at $\tau = t_a$, i.e. exactly when $x = \lambda_a$.
- Exact algebra at the electron anchor $u = 1/x = 1$: $\det(I - B) = 94 = \operatorname{charpoly}(1)$, and
  the three sector factors are the Ward $(1 - 3u)|_{u=1} = -2$, the golden
  $P_a(u) = 1 + u - u^2 = (1 - u/\varphi)(1 + u\varphi)$ with $P_a(1) = \mathbf{1}$, and the wild
  $Q_b(1) = -47$; product $(-2)\cdot 1\cdot(-47) = 94$, checked.
- $P_a(u) = 1$ has exactly the roots $u \in \{0, 1\}$ (the polynomial $P_a(u) - 1 = u - u^2$), and
  $P_a(u) = 0$ at $u = \varphi, -1/\varphi$.
- Both partition functions of the same spectrum, for the record:
  $\operatorname{Tr}e^{-\tau S} = 14.845470515951074,\ 19.229104325353994,\ 41.923494284707807,\ 352.212142390471911$
  at $\tau = 0.1, 0.5, 1, 2$; and $\det(I - uB) = 0.039862896315753$ at $x = 4$,
  $0.980265917601355$ at the muon $x$, $0.998848254362119$ at the tau $x$.

**Verdict: HOLDS, and it answers the question asked.** In Chapter 11's unitary language the electron's
point $\tau = 1.744837513313$ is the parameter of the mode whose phase advances at unit rate:
$U(t)$ acts on an eigenvector of eigenvalue $\lambda$ by $e^{-i\lambda t}$ (`BrandtUnitary.U_mulVec_eigen`),
the photon by $e^{-3it}$ (`U_mulVec_psi`), and the electron's $x = 1$ is the slot $\lambda = 1$, i.e. the
phase $e^{-it}$ — one radian of $U$ per unit of $t$. $2^{i\tau}$ is not itself a phase of $U$; the exact
relation is $\theta = \tau\log 2$, the conversion between the imaginary part of $s$ and the Hashimoto phase
$\theta$ of §11.5.4, so a mode's $p=2$ fugacity is $e^{i(\theta_a - \tau\log 2)}$ and reaches $1$ exactly
at $\tau = t_a$ — receipt 97's fourteen "end-of-time energies" are exactly the imaginary depths at which
each mode's charged pair at the prime 2 has unit fugacity. The electron is not one of them
(nearest golden mode $t = 1.948376$, gap $+0.203538085429$).
And the exact relation involving the golden pair at $x = 1$: **the golden factor of $\det(I - uB)$ equals
its vacuum value $1$ at exactly two points, $u = 0$ and $u = 1$, and $u = 1$ is the electron anchor** — so
the golden sector contributes exactly zero to $\log\det$ at the electron, while the Ward factor contributes
$-2$ and the wild sector $-47$. *[theorem for the algebra; computation for the spectrum;
identification for the reading]*

### C(b) — the trace-form heights and the golden Ihara factor
**Receipt `161_trace_form_heights_are_odd_sector_round_trips.sage`** → `_out/161_*`.

**Hypothesis.** $\operatorname{tr}(B^{2n}|_{\text{odd}}) = L_{2n}$ at 167 for $n \le 10$ with receipt 92's
projector; the generating function is $(2-3u^2)/(1-3u^2+u^4)$; and $1 - 3u^2 + u^4$ is the golden factor of
the *round-trip* determinant $\det(I - u^2B^2)$, not of the Ihara pencil.

**Numbers.**
- $\operatorname{tr}(B^k|_{\text{odd}})$ for $k = 1..20$ with $P_- = (I - T_{167})/2$, $\dim = 2$:
  $-1, 3, -4, 7, -11, 18, -29, 47, -76, 123, -199, 322, -521, 843, -1364, 2207, -3571, 5778, -9349, 15127$.
  Even $k$: $= L_k$ on all ten. Odd $k$: $= -L_k$ on all ten. Extends receipt 92 (which stopped at $k=10$).
- $\sum_n L_{2n}u^{2n} = 2 + 3u^2 + 7u^4 + 18u^6 + 47u^8 + 123u^{10} + 322u^{12} + 843u^{14} + 2207u^{16} + 5778u^{18} + 15127u^{20} + 39603u^{22}$,
  equal to $(2-3u^2)/(1-3u^2+u^4)$ to $O(u^{24})$: **True**.
- $1 - 3u^2 + u^4 = P_a(u)P_a(-u)$ with $P_a(u) = 1 + u - u^2$: **True**, exactly; and
  $= \prod_{\lambda\in\{1/\varphi,-\varphi\}}(1 - u^2\lambda^2)$: **True** in $\mathbb{Q}(\sqrt5)$; and it
  is the reverse of $T^2 - 3T + 1$, the minimal polynomial of $\varphi^2$, which is the golden factor of
  $\operatorname{charpoly}(B^2) = (x-9)(x^2-3x+1)(\deg\,12)$.
- The Bass–Hashimoto (Ihara) golden factor is
  $\prod(1 - \lambda u + 2u^2) = 4u^4 + 2u^3 + 3u^2 + u + 1$, which is **not** $1 - 3u^2 + u^4$;
  difference $3u^4 + 2u^3 + 6u^2 + u$.
- Log-derivative check: $-u\,d\log[P_a(u)P_a(-u)]/du = 6u^2 + 14u^4 + 36u^6 + 94u^8 + 246u^{10} + \ldots = 2\sum_{n\ge1}L_{2n}u^{2n}$.
- Control at $u = 1$ across the tower: the golden factor $T^2+T-1$ divides $\operatorname{charpoly}$ only at
  167; $\det(I - B) = 94, -24, 410, 112$ at $p = 167, 197, 263, 349$, with per-sector values
  $(-2, 1, -47)$ at 167, $(-2, 3, -1, -4)$ at 197, $(-2, -5, 41)$ at 263, $(-2, 1, -56)$ at 349.

**Verdict: HOLDS.** The exact relation asked for is: $1 - 3u^2 + u^4 = P_a(u)\,P_a(-u)$ — the *linear*
(Grassmann) golden determinant factor times its parity reflection, equivalently the golden factor of
$\det(I - u^2B^2)$ — whereas the golden Ihara factor $(1 + \varphi u + 2u^2)(1 - u/\varphi + 2u^2)$
expands to $1 + u + 3u^2 + 2u^3 + 4u^4$ and is a different quartic. So the trace-form heights are generated
by the *round-trip* operator $B^2$ of §11.2.2 restricted to the sheet-swap-odd sector, not by the
non-backtracking pencil. *[theorem for the polynomial identities; computation for the traces]*
Registered as an observation with a control, not a claim: at $u = 1$ the wild sector's factor at 167 is
$-47$, and $47 = L_8 = \operatorname{tr}(B^8|_{\text{odd}})$ is the fourth trace-form rung and the exponent
of $\eta_B = (65/16)\varphi^{-47}$ (Ch12 §12.1.2); the same quantity at 197, 263, 349 is $-4, 41, -56$,
none of them Lucas numbers, so nothing forces the coincidence.

### C(c) — the Krein split and the sign structure of $\det(I - uB)$
**Receipt `162_krein_split_is_the_occupation_sign.sage`** → `_out/162_*`.

**Hypothesis.** On the lepton domain $u < 1/3$ every factor $1 - u\lambda_a$ is positive, so the sign split
of the determinant's factors is *not* the Krein split; the Krein split is the sign of $\lambda_a$, i.e. of
the derivative of each factor.

**Numbers.** Brandt monodromy weights recovered and the Eichler relation checked
($B\operatorname{diag}(w)$ symmetric: True at all three levels; $|S - S^\top|_{\max} \le 1.19\times10^{-66}$).
Inertia: $167 \to (8,7,0)$, index $+1$; $263 \to (11,12,0)$, index $-1$; $349 \to (15,14,0)$, index $+1$.
Non-positive factors of $\det(I - uB)$ at $x = 4, 10, 100, 3477$: $0$ of $15$, $0$ of $23$, $0$ of $29$ in
every case, with $\det(I - uB) = 0.039862896315753 \to 0.998848178654$ at 167. Krein-positive/negative
counts equal the eigenvalue sign counts by construction.
Hartnoll–Yang occupation at the actual roots: at the muon ($n^* = 11.079525650466536$,
$x = 206.7682827085$, $t = 4.836557964724\times10^{-3}$, $4t = 1.934623185890\times10^{-2}$) the
occupations split $11$ positive / $12$ negative and `sign(N_a) == sign(λ_a) for all a: True`, with the
smallest positive eigenvalue $0.264100547638 \gg 4t$; at the tau ($n^* = 16.944701601623343$,
$t = 2.875854232831\times10^{-4}$) the split is $15$ / $14$, again matching, smallest positive eigenvalue
$0.216390031020 \gg 4t = 1.150341693132\times10^{-3}$. Split of the resolvent:
muon $Z_p - H = 0.011359900628318 = 0.091814463403517 + (-0.080454562775199)$, ratio $1.141196474587$;
tau $0.000870117405886 = 0.006770410420033 + (-0.005900293014147)$, ratio $1.147470202548$.
§11.2.5's own numbers reproduced: $\operatorname{tr}J = 1$ at 167, orbit-a Krein norms
$+0.618033988749895$ and $-1.618033988749895$, photon $+3.000000000000000$.

**Verdict: the naive form is WRONG, and the correct form HOLDS.** The Krein split is *not* the sign split
of $\det(I - uB)$'s factors on the lepton domain — there is no sign split there, every factor is positive
(a theorem: $\max\lambda = 3$ by Ward/Perron, and $x > 3$ on the domain). What the Krein split *is*, on the
same domain, is the sign of the Hartnoll–Yang charged-pair occupation number $N_a$ at the place $2$:
$N_a = (\lambda_a t - 4t^2)/(1 - \lambda_a t + 2t^2)$ with positive denominator, so
$\operatorname{sign}N_a = \operatorname{sign}(\lambda_a - 4t) = \operatorname{sign}\lambda_a$ whenever no
eigenvalue lies in $(0, 4t)$ — verified at both lepton roots with two orders of magnitude of margin.
**The Krein-negative (ghost) sector is exactly the negative-occupation sector of the gas.**
*[theorem for the positivity of the factors and for $\operatorname{sign}N_a$; computation for the counts]*

### C(d) — the path integral's sign against the Grassmann action
**Receipt `164_path_integral_sign_vs_grassmann_action.sage`** → `_out/164_*`.

**Hypothesis.** §11.5.1's path integral, written as $\Gamma_{\text{eff}} = -\log\det(I - uB + 2u^2I)$,
carries the *fermionic* sign, the same as the audit's $A_{\text{eff}}$, and differs from it only by the
Verschiebung term $2u^2$.

**Numbers.**
- Exact in $\mathbb{Q}(u)$ at $p = 167, 263, 349$:
  $\det(I - uB + 2u^2I) = u^H\operatorname{charpoly}(B)\bigl((1+2u^2)/u\bigr)$ — **True** at all three, so
  the Ihara determinant is $\prod_a(1 - \alpha_a u)(1 - \beta_a u)$ with $\alpha_a + \beta_a = \lambda_a$,
  $\alpha_a\beta_a = 2$ (Satake pairs verified to $2.37\times10^{-66}$; $|\alpha_a| = \sqrt2$ for every
  cuspidal mode at all three levels — Deligne).
- At $u = \varphi^{-n^*}$, $n^* = 11.079525650466536$: on $B_2(167)$,
  $\det(I - uB) = 0.980265917601355397$, so the fermionic term $-\operatorname{Tr}\log K = +1.99314\times10^{-2}$,
  the bosonic term $+\tfrac12\operatorname{Tr}\log K = -9.96570\times10^{-3}$, and the Ihara term
  $-\log\det(I - uB + 2u^2I) = +1.92288\times10^{-2}$ (ratio to the fermionic term $0.964747$).
  On $B_2(263)$, the muon's own level: $\det(I - uB) = 0.989539357444095824$, fermionic
  $+1.051574\times10^{-2}$ (matching `cell_action_lepton_audit_check.txt` line 1 to all printed digits),
  bosonic $-5.257870\times10^{-3}$, Ihara $+9.439289\times10^{-3}$ (ratio $0.897634$).
  Tau at $u = \varphi^{-16.944701601623343}$: on 167, fermionic $+1.152409\times10^{-3}$, Ihara
  $+1.149928\times10^{-3}$ (ratio $0.997847$); on 349, fermionic $+8.664367\times10^{-4}$ (matching the
  audit's line 1 for 349), Ihara $+8.616396\times10^{-4}$ (ratio $0.994463$).
- Ward factor $1 - 3u = 0.985491004903155998$ (muon), $0.999137243872859959$ (tau), with Eisenstein
  response $3u/(1-3u) = 1.472261\times10^{-2}$ and $8.635011\times10^{-4}$ — identical to the audit's
  printed values.

**Verdict: HOLDS.** §11.5.1's path integral is fermionic in sign, not bosonic: both $-\log\zeta^{-1}$ and
the audit's $-\operatorname{Tr}\log K$ are $+$ on the lepton domain, while a commuting Gaussian gives the
opposite sign and half the magnitude. The exact relation between them is the Verschiebung: the Ihara
determinant is the Grassmann determinant of the *doubled* (Frobenius) spectrum
$\{\alpha_a, \beta_a\}$ with $\alpha\beta = p$, and the lepton determinant $\det(I - uB)$ keeps only the
Frobenius *trace* — precisely the distinction `RHClose/HeckeLOperator.lean`'s header draws
("`e^{−iB₂t}` exponentiates the *trace* of Frobenius … the pencil `1 − a_p u + p u²` carries the `p·u²`
(Verschiebung) that makes it Frobenius"). *[theorem for the determinant identities; computation for the
values]*

### C(e) — the Ollivier–Ricci tangent versus the flow's first step
**Receipt `165_ricci_tangent_vs_flow_first_step.sage`** → `_out/165_*`. Full data in B5 above.

**Hypothesis.** The note's tangent is the first step of §11.6.7's flow.

**Verdict: WRONG, with the correct statement identified.** The note's tangent is the first step of the
*row-normalised* (Ward-preserving) flow, verified entry for entry
(`row_normalised_flow_equals_note: True`), not of §11.6.7's globally-normalised flow, whose linearisation
has non-zero row sums. Re-checked by a second, independent method (the row sums themselves:
$\dot T\mathbf 1 = 0$, $\dot W\mathbf 1 \ne 0$). Everything else in the chapter's curvature table is
reproduced exactly in rationals: $\kappa = +1/3$ on $(0,1), (7,8), (7,13), (8,13)$; $0$ on
$(2,11), (3,4), (3,6), (4,5), (5,6), (9,12)$; $-1/3$ on $(4,8), (6,7), (10,14), (13,14)$; $-2/3$ on
$(1,2), (1,3), (2,9), (5,10), (9,10)$; mean $-10/57$. *[computation]*

### C(f) — the flip graph's own gas, in flip counts (coordinator's addendum)
**Receipt `163_flip_gas_ihara_euler_product_and_cost_per_flip.sage`** → `_out/163_*`.

**Hypothesis, stated before the run.** (i) $Z_I(u) = \prod_{[C]}(1 - u^{|C|})^{-1}$ with
$Z_I^{-1} = (1-u^2)^{r-1}\det(I - uB + 2u^2I)$ holds at 167 with some integer $r$, the prime-cycle counts
are nonnegative integers, and the Euler product reproduces the determinant; the Theorem 1.6.K
factorisation is exact. (ii) The lepton determinant is the flip-gas determinant at $t$, over the Jacobian.
(iii) The photon is where the cost per flip equals $\log 3$.

**(i) — numbers.** Structure of the level-167 flip multigraph: out-degrees all $3$ (Ward), $B$ not
symmetric, Brandt weights $w = (2,1,1,1,1,1,1,1,1,1,1,3,1,1,1)$ (weight $>1$ at vertices $0$ and $11$),
$A = B\operatorname{diag}(w)$ symmetric with diagonal $(2,0,\ldots,0,2,0,1)$ and row sums $\{3,4,5\}$.
Three obstructions to an undirected multigraph model: out-degree sum $45$ (odd); non-constant row sums;
odd diagonal entry $A_{14,14} = 1$. Consequently $r - 1 = (q-1)H/2 = 15/2$.

Four sequences, all computed:

| $m$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| $\operatorname{Tr}(B^m)$ | 4 | 50 | 34 | 278 | 284 | 1844 | 2440 | 13342 | 21454 | 101710 |
| $\operatorname{Tr}p_m(B)$ (receipt 41 / Ch11 $N_{B_k}$) | 4 | 20 | 18 | 38 | 60 | 144 | 264 | 446 | 1150 | 1762 |
| $\operatorname{Tr}A_m$ (tailless recursion) | 4 | 5 | 14 | 18 | 42 | 106 | 204 | 302 | 886 | 1316 |
| $-u\,d\log\det(I-uB+2u^2I)/du$ | 4 | −10 | 10 | −2 | 24 | 68 | 144 | 158 | 622 | 870 |

Exact relation, verified as a power-series identity to $O(u^{21})$:
$\operatorname{Tr}A_m - [\text{det log-derivative}]_m$ has generating function
$u^2\operatorname{Tr}\bigl[(I - uB + 2u^2I)^{-1}\bigr] = Hu^2 + \sum_{k\ge1}\operatorname{Tr}p_k(B)u^{k+2}$,
i.e. the difference sequence is $0, 15, 4, 20, 18, 38, 60, 144, 264, 446$ — $H = 15$ followed by the
Seeley–DeWitt walk counts themselves.

Möbius inversion of $1/\det(I - uB + 2u^2I)$:
$\pi_m = 4, -7, 2, 2, 4, 12, 20, 20, 68, 86, 139, 378, 664, 1214, 2184, 4034, 7616, 14474, 27940, 52404$.
$\pi_2 = -7$. The formal product $\prod_m(1-u^m)^{-\pi_m}$ does reproduce $1/\det$ to $O(u^{21})$ (that is
an algebraic tautology), but with a negative exponent it is not a cycle count. Restoring the forced
prefactor exponent $15/2$ gives $N_1..N_8 = 4, 5, 10, 13, 24, 83, 144, 173$ and
$\pi_1..\pi_8 = 4, 1/2, 2, 2, 4, 12, 20, 20$ — $\pi_2 = 1/2$, not an integer. Integer exponents $7$ and $8$
give nonnegative integers ($\pi_2 = 0$ and $1$ respectively) but are not forced by anything.

**Control (validates the machinery).** Petersen graph, 3-regular, $10$ vertices, $15$ edges,
$|E| - |V| = 5$. Built the Hashimoto edge matrix $W$ ($30\times30$) with the reversal involution:
$\det(I - uW) = (1-u^2)^{5}\det(I - uA + 2u^2I)$ — **True**, exactly. The tailless counts from
$\det(I - uW)$ are $0,0,0,0,120,120,0,240,360,1320$ (equal to neither $\operatorname{Tr}A_m$ nor
$\operatorname{Tr}p_m(A)$), their $\pi_m = 0,0,0,0,24,20,0,30,40,120$ are all nonnegative integers, and
$\prod_m(1-u^m)^{-\pi_m} = 1/\det(I - uW)$ to $O(u^{21})$ — **True**.

**Theorem 1.6.K, exactly.** $\det(I - uB + 2u^2I)$ divided by the Eisenstein factor $(1-u)(1-2u)$ leaves
remainder $\mathbf{0}$ and quotient of degree $\mathbf{28} = 2\times14$; numerically the quotient equals
$\prod_f(1 - a_f(2)u + 2u^2)$ over the fourteen cuspidal eigenvalues to $9.89\times10^{-15}$ at $u = 3/10$
and $2.49\times10^{-15}$ at $u = 1/7$.

**(i) verdict: the determinant identity and Theorem 1.6.K HOLD exactly; the Euler-product-over-prime-cycles
form is WRONG at 167** (negative cycle count $\pi_2 = -7$; no integer prefactor exponent is available;
the graph does not exist as an undirected multigraph). Re-checked by a second method as required: the
structural obstructions (odd degree sum, non-constant row sums, odd diagonal) are independent of the
Möbius computation and reach the same conclusion, and the Petersen control shows the machinery produces
the correct nonnegative answer when the graph *is* a graph. *[theorem for the factorisation and for the
Petersen Bass identity; computation for the sequences and the obstructions]*

**(ii) — numbers.** In $\mathbb{Q}(t)$, exactly:
$\det(I - uB)\big|_{u = t/(1+2t^2)} = \det(I - tB + 2t^2I)/(1 + 2t^2)^H$ — **True** at $p = 167$ ($H = 15$),
$263$ ($H = 23$), $349$ ($H = 29$). **Verdict: HOLDS**, as a polynomial identity, not a numerical check.
This is the exact bridge: the lepton's Grassmann determinant *is* Chapter 11's path-integral determinant
at the flip-cost variable $t = 2^{-s}$, divided by the Jacobian $(1+2t^2)^H$. *[theorem]*

**(iii) — numbers, no reading.**

| | muon (level 263) | tau (level 349) | photon | electron anchor |
|---|---|---|---|---|
| $n^*$ | 11.079525650466536 | 16.944701601623343 | — | 0 |
| $-\log u = n^*\log\varphi$, nats | 5.331598759055692 | 8.153990782807556 | 1.098612288668110 | 0 |
| $-\log u$, bits | 7.691871089699398 | 11.763722065810777 | 1.584962500721156 | 0 |
| $\log 3$, nats / bits | 1.098612288668110 / 1.584962500721156 | same | same | same |
| excess $n^*\log\varphi - \log 3$, nats | 4.232986470387582 | 7.055378494139446 | 0 | −1.098612288668110 |
| excess, bits | 6.106908588978241 | 10.178759565089621 | 0 | −1.584962500721156 |
| golden term $-\log(1 + u - u^2)$ | $-4.801396420595015\times10^{-3}$ | $-2.874613493920163\times10^{-4}$ | — | $0$ exactly |
| $-\log\det(I - uB)$ at the own level | $1.051573964806256\times10^{-2}$ | $8.664366824501541\times10^{-4}$ | — | — |

*[computation]*

---

## (D) Proposed insertions — exact text, with tiers and locations. NOT applied.

### D1 — new subsection §11.1a, to be inserted after line 122 (after the "Precision, 2026-09-05" paragraph of §11.1)

> #### 11.1a The mass coordinate is the tree parameter — the depth reading of $s$ (2026-09-06) {#sec:mass-coordinate-is-s}
>
> The classification above assigns each eigenvalue a parameter $s$ through $\lambda = 2^s + 2^{1-s}$. Chapter 7
> §7.3.1c assigns each charged lepton a parameter $s$ through the *same* formula, with the mass ratio
> $x = m/m_e = \varphi^{n}$ in place of the eigenvalue (receipt `07_mass_spectrum/sage/77`;
> re-derived independently in receipt `11_qm_brandt_arithmetic/sage/160`). It is one coordinate, used twice:
> the spectrum occupies it, and the masses occupy it.
>
> | mode | $x = \lambda$ or $m/m_e$ | $s$ | where |
> |---|---|---|---|
> | photon (Eisenstein, Ward) | $3$ | $1$ | endpoint of the complementary series; the Ihara root $u = 1/3$ |
> | golden, odd | $1/\varphi = 0.618033988750$ | $\tfrac12 + 1.948375598742\,i$ | principal series |
> | golden, odd | $-\varphi = -1.618033988750$ | $\tfrac12 + 3.144805759427\,i$ | principal series |
> | electron anchor | $1$ | $\tfrac12 + 1.744837513313\,i$ | principal line, $\cos^2(\tau\log2) = 1/8$ |
> | muon | $206.768282708467$ | $7.691803595388$ | real, beyond $s = 1$ |
> | tau | $3477.228275323682$ | $11.763721827174$ | real, beyond $s = 1$ |
>
> Two exact consequences, and one exception, all *[computation]* on receipt 160.
>
> First, $\operatorname{Re}s$ is the cost per flip. Writing $u = 1/x = \varphi^{-n}$, the cost of one
> 2-isogeny step is $-\log u = n\log\varphi$, and the graph's own entropy per flip is the Perron $\log 3$.
> The photon sits at cost exactly $\log 3$ ($1.584962500721156$ bits); the electron anchor at cost $0$;
> the muon at $7.691871089699398$ bits and the tau at $11.763722065810777$ bits, i.e. $6.106908588978241$
> and $10.178759565089621$ bits *above* the graph's entropy per flip (receipt 163 (iii)). The whole
> lepton domain of §7.3.1c, $u < 1/3$, is the region "cost per flip above $\log 3$", which is $s > 1$ —
> strictly beyond the endpoint of the complementary series, where no representation and no eigenvalue lies,
> and where every factor of $\det(I - uB)$ is strictly positive.
>
> Second, on the critical line the flip is free. The Satake parameter at the place $2$ is
> $\alpha_a = \sqrt2\,e^{i\theta_a}$ with $\lambda_a = 2\sqrt2\cos\theta_a$, so the mode's weight per flip
> is $z_a = \alpha_a 2^{-s} = 2^{1/2-s}e^{i\theta_a}$ and $|z_a| = 2^{1/2-\operatorname{Re}s}$: equal to $1$
> exactly on $\operatorname{Re}s = \tfrac12$, and $z_a = 1$ exactly when $\theta_a = (\operatorname{Im}s)\log 2$,
> i.e. when $\operatorname{Im}s = t_a$, the end-of-time parameter of the table above. So the fourteen $t_k$
> are the depths at which each mode's weight per flip is exactly unity — the occupation pole of that mode
> at the place $2$. Every eigenvalue of $B_2(167)$ sits there; the muon and tau sit at
> $|z| = 6.839925868916\times10^{-3}$ and $4.067072059477\times10^{-4}$, deep inside.
>
> The exception is the electron. Its $x = 1$ is on the critical line ($|z| = 1$) but is not any $t_a$: the
> nearest is the golden $t = 1.948375598742$, a gap of $0.203538085429$. What is exact at $x = 1$ is
> algebraic rather than spectral: the golden factor of $\det(I - uB)$, namely
> $P_a(u) = 1 + u - u^2 = (1 - u/\varphi)(1 + u\varphi)$, satisfies $P_a(u) = 1$ at exactly two points,
> $u = 0$ and $u = 1$, and $u = 1$ is the electron anchor. So at the electron the golden sector contributes
> exactly $0$ to $\log\det(I - uB)$, while the Ward factor contributes $\log|{-2}|$ and the wild sector
> $\log|{-47}|$, with $\det(I - B) = 94 = (-2)\cdot 1\cdot(-47)$ — the whole determinant, exactly, in
> integers. *[theorem for the algebra at $u=1$; computation for the table; identification for "cost per
> flip"]*

### D2 — paragraph to insert at the end of §11.2.5, after line 362

> **The Krein sign is the occupation sign (2026-09-06; receipt `11_qm_brandt_arithmetic/sage/162`).** Read
> the level's spectrum as Hartnoll–Yang's charged oscillators at the prime $2$ (Chapter 2
> §\ref{sec:conformal-primon-gas}; Chapter 7 §7.3.1c): with $t = 2^{-s}$, $r = \sqrt2\,t$ and
> $\lambda_a = 2\sqrt2\cos\theta_a$, the occupation of the pair at mode $a$ is
> $N_a = (\lambda_a t - 4t^2)/(1 - \lambda_a t + 2t^2)$, and the denominator is positive on the whole lepton
> domain. Hence $\operatorname{sign}N_a = \operatorname{sign}(\lambda_a - 4t)$, which is
> $\operatorname{sign}\lambda_a$ whenever no eigenvalue lies in $(0, 4t)$. At the muon's own root
> ($p = 263$, $t = 4.836557964724\times10^{-3}$, $4t = 1.934623185890\times10^{-2}$, smallest positive
> eigenvalue $0.264100547638$) and at the tau's ($p = 349$, $4t = 1.150341693132\times10^{-3}$, smallest
> positive eigenvalue $0.216390031020$) the condition holds with two orders of magnitude to spare, and the
> split is exactly the Krein split: $11$ positive and $12$ negative occupations at $263$, $15$ and $14$ at
> $349$. **The Krein-negative sector is the negative-occupation sector of the gas.** The resolvent that
> fixes the lepton rung splits accordingly:
> $Z_p - H = \sum_a \lambda_a/(x - \lambda_a) = 0.091814463403517 - 0.080454562775199 = 0.011359900628318$
> at the muon and $0.006770410420033 - 0.005900293014147 = 0.000870117405886$ at the tau, the physical and
> ghost sectors nearly cancelling (ratios $1.141196474587$ and $1.147470202548$) and their small residue
> being the entire correction that moves the rung off its base $b$. *[theorem for the sign statement;
> computation for the counts and the split]*

### D3 — paragraph to insert in §11.5.1 after line 559

Text as given in **B4** above (the precision note on the Euler product), plus:

> The bridge to the mass equation is exact and is a change of variable. With $u = t/(1 + 2t^2)$,
> $$\det(I - uB)\;=\;\frac{\det(I - tB + 2t^2 I)}{(1 + 2t^2)^{H}},$$
> an identity in $\mathbb{Q}(t)$ verified at $p = 167, 263, 349$ (receipt
> `11_qm_brandt_arithmetic/sage/163` (ii)). The left side is the kernel of the one-complex-Grassmann-multiplet
> action whose stationary point is the charged-lepton mass (Chapter 7 §7.3.1c; `cell_action_lepton_audit.md`);
> the right side is this section's path integral at the flip-cost variable $t = 2^{-s}$, over a Jacobian.
> The two determinants differ by exactly one term: the pencil $1 - \lambda u + 2u^2$ carries the
> Verschiebung $p\,u^2$ that makes it Frobenius, and $\det(I - uB)$ keeps only the Frobenius trace
> (`RHClose/HeckeLOperator.lean`, header). Equivalently, factoring each pencil over its Satake pair
> $\alpha_a\beta_a = 2$, $\alpha_a + \beta_a = \lambda_a$ — verified exactly as
> $\det(I - uB + 2u^2I) = u^H\operatorname{charpoly}(B)((1+2u^2)/u)$ at all three levels (receipt
> `11_qm_brandt_arithmetic/sage/164`) — the path integral is itself a Grassmann determinant, of the doubled
> spectrum. Its sign is the fermionic one: at the muon's root on $B_2(263)$, $-\log\det(I - uB) =
> +1.051573964806\times10^{-2}$ and $-\log\det(I - uB + 2u^2I) = +9.439288624023\times10^{-3}$, while a
> commuting Gaussian would give $-5.257869824031\times10^{-3}$, the opposite sign and half the magnitude.
> *[theorem for the identities; computation for the values]*

### D4 — paragraph to insert in §11.2.2 after line 174

> **The round trip generates the trace-form heights (2026-09-06; receipt
> `11_qm_brandt_arithmetic/sage/161`, extending receipts 92 and 103 (d)).** The round-trip operator of this
> section is $B_2^2$. On the sheet-swap-odd sector — the two-dimensional $-1$ eigenspace of the
> Atkin–Lehner involution of §11.5.2, the golden pair — its traces are the Lucas numbers:
> $\operatorname{tr}(B_2^{2n}|_{\text{odd}}) = L_{2n} = \operatorname{Tr}_{\mathbb{Q}(\sqrt5)/\mathbb{Q}}(\varphi^{2n})
> = 3, 7, 18, 47, 123, 322, 843, 2207, 5778, 15127$ for $n = 1,\ldots,10$ (and $-L_k$ on odd powers), with
> generating function
> $$\sum_{n\ge0} L_{2n}u^{2n} \;=\; \frac{2 - 3u^2}{1 - 3u^2 + u^4},\qquad
> 1 - 3u^2 + u^4 \;=\; P_a(u)\,P_a(-u),\quad P_a(u) = 1 + u - u^2,$$
> i.e. the denominator is the golden factor of $\det(I - u^2B_2^2)$ — the round trip — and equals the
> linear golden determinant factor times its parity reflection. (It is *not* the golden Ihara factor
> $(1 + \varphi u + 2u^2)(1 - u/\varphi + 2u^2) = 1 + u + 3u^2 + 2u^3 + 4u^4$, a different quartic.) These
> $L_{2n}$ are exactly the trace-form heights $\operatorname{Tr}(w\,x^2)$ at $w = 1$ of the ladder rungs
> (Chapter 7 §7.3.1, receipt 103): the Born round trip on the CPT-odd sector *is* the height of the
> corresponding rung. *[computation for the traces; theorem for the polynomial identities; identification
> for "round trip $=$ height"]*

### D5 — sentence to insert in §11.6.8 Pillar 1, after line 1358

> The same identity is the Eisenstein factor of the lepton determinant. In the mass variable $u = \varphi^{-n}$,
> $\det(I - uB_2)$ has the factor $1 - 3u$ from the Ward mode, vanishing exactly at $u = 1/3$, i.e. at
> $x = 3$, i.e. at $s = 1$ — the photon's point in the coordinate of §11.1a. Its response,
> $3u/(1 - 3u)$, is $1.472260530502739\times10^{-2}$ at the muon's root and
> $8.635011180203754\times10^{-4}$ at the tau's, and it is *not* removed by the subtraction of $H$ in
> $Z_p - H$ (`cell_action_lepton_audit.md`, §Weighted local form: "The subtraction by $H = \dim S$ … does
> not remove the Ward mode. No priming is appropriate on the lepton domain $u < 1/3$"). So the mode this
> pillar calls time contributes to every lepton mass, at the level of one part in $10^{2}$–$10^{4}$ of the
> correction term. *[computation]*

### D6 — the four corrections of §(B), as sentences, at lines 1370 (B1), 359 (B2), 1695 (B3), 1296 (B5), 1809 (B6), 80 (B7)

Given verbatim in section (B) above. B6 is the only one that replaces an existing formula; the rest are
additive.

---

## (E) The single strongest connection

**The lepton mass coordinate is Chapter 11's tree parameter, and the lepton domain is $s > 1$ — receipt
`11_qm_brandt_arithmetic/sage/160`, with the determinant bridge in receipt `163` (ii). Tier: theorem for the
change of variable and for the identity $\det(I - uB)|_{u = t/(1+2t^2)} = \det(I - tB + 2t^2I)/(1+2t^2)^H$
(exact in $\mathbb{Q}(t)$ at 167, 263, 349); computation for the placements; identification for the
"cost per flip" reading.**

Chapter 11 §11.1 lines 74–110 already write every eigenvalue of $B_2(167)$ as $\lambda = 2^s + 2^{1-s}$ and
classify them by $s$ — that is the chapter's own sentence, from 2026-09-04. Chapter 7 §7.3.1c, from
2026-09-06, writes the charged-lepton mass ratio as $x = 2^s + 2^{1-s}$ through the same formula. Nobody
had put the two tables side by side. Doing so gives one coordinate carrying the whole picture: the photon
at $s = 1$ (cost per flip exactly $\log 3$, the graph's own entropy per flip, and the zero of the Ward
factor $1 - 3u$); the entire spectrum on $\operatorname{Re}s = \tfrac12$ (weight per flip of modulus one,
the Deligne/Ramanujan statement in flip-cost form); the electron anchor at $x = 1$ on that same line, where
the golden factor of the determinant returns to its vacuum value $1$ — the only nonzero point where it does;
and the muon and tau at $s = 7.6918$ and $11.7637$, real and beyond $s = 1$, i.e. outside the tree's unitary
dual entirely, at $6.11$ and $10.18$ bits per flip above $\log 3$. The bridge that makes this more than a
coincidence of formulas is receipt 163 (ii): the determinant whose stationary point *is* the mass equation
is the determinant of this chapter's path integral, at the same $t = 2^{-s}$, over the Jacobian
$(1 + 2t^2)^H$ — so §11.5.1 and §7.3.1c are one object in two variables, differing only by the Verschiebung
term that separates the Frobenius trace from Frobenius itself.

The runner-up, on a different axis: **the Krein sign is the occupation sign** (receipt 162, D2) — the
$(8^+, 7^-)$ split of §11.2.5 is exactly the sign of the Hartnoll–Yang charged-pair occupation number at
the place $2$, checked at both lepton roots with two orders of magnitude of margin. Tier: theorem for the
sign statement, computation for the counts.

---

## Receipts written (all new, none overwritten)

| receipt | output |
|---|---|
| `11_qm_brandt_arithmetic/sage/160_temperature_coordinate_is_the_tree_parameter.sage` | `_out/160_*.txt`, `_out/160_*.json` |
| `11_qm_brandt_arithmetic/sage/161_trace_form_heights_are_odd_sector_round_trips.sage` | `_out/161_*.txt`, `_out/161_*.json` |
| `11_qm_brandt_arithmetic/sage/162_krein_split_is_the_occupation_sign.sage` | `_out/162_*.txt`, `_out/162_*.json` |
| `11_qm_brandt_arithmetic/sage/163_flip_gas_ihara_euler_product_and_cost_per_flip.sage` | `_out/163_*.txt`, `_out/163_*.json` |
| `11_qm_brandt_arithmetic/sage/164_path_integral_sign_vs_grassmann_action.sage` | `_out/164_*.txt`, `_out/164_*.json` |
| `11_qm_brandt_arithmetic/sage/165_ricci_tangent_vs_flow_first_step.sage` | `_out/165_*.txt`, `_out/165_*.json` |

Two of my own errors, caught and fixed before any result was recorded, noted for the record: receipt 162
first used `(B^T − 3I).kernel()` for the Brandt weights (Sage's `.kernel()` is the *left* kernel, so it
returned the all-ones Ward vector, not the weights) — replaced with `BrandtModule.monodromy_weights()` and
the Eichler check `B·diag(w)` symmetric; and receipt 164's first Satake check reported `False` at all three
levels from a $10^{-20}$ tolerance against double-precision eigenvalues — replaced with the exact identity
$\det(I - uB + 2u^2I) = u^H\operatorname{charpoly}(B)((1+2u^2)/u)$ in $\mathbb{Q}(u)$, which holds.
