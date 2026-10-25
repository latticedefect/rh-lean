# Chapter 13 against the 2026-09-06 chemical-potential / heights / lepton-Banach thread — connection audit

Date: 2026-09-07. Agent: Opus, Chapter 13 (`13_engagements_open_conclusions/chapter.md`, 4834 lines).
Nothing in this file has been applied to any chapter, note or write-up. No commit. Nothing was built or
run under `16_riemann_hypothesis/` or `14_number_theory/`; the Lean files named below were **read for
their statements only**.

Terminology, per Tom's steer of 2026-09-06: the parameter `s` is **cost per flip / depth in bits**, not a
temperature. The cell is extremal Kerr, Hawking temperature zero, no bath. `−log u = n log φ` is the cost
of one 2-isogeny step. The word "temperature" appears below only inside quotations of existing text.

---

## (0) What I read, with line ranges

**The thread, in the dispatch's order, whole.**

| source | range | note |
|---|---|---|
| `THE_PICTURE_2026-09-06.md` | 1–343 (whole) | §§1–8, §9a what fell, §9b what the chapter checks added |
| `07_mass_spectrum/chapter.md` | 789–1501 (§7.3.1 → the §7.3.2 heading) | Links 1–14, §7.3.1b, §7.3.1c |
| `04_substrate/chapter.md` | 4545–4886 (§4.5.2d → the §4.5.3 heading) | the Satake/chemical dictionary, the two regulators |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | 1–106 (whole, incl. the addendum) | |
| `cell_action_lepton_audit.md` | 1–302 (whole, incl. both addenda) | |
| `CHECK_CHEMICAL_HEIGHTS_OPUS_2026-09-06.md` | 1–724 (whole) | A1–A43, B1–B7, C-i…C-v, D, E1–E12, F1–F6 |
| `CONNECT_CH10_OPUS_2026-09-06.md` | 165–214 (B3, B4), 447–518 (C5, C6, C7), 606–628 (D4) | |
| `CONNECT_CH11_OPUS_2026-09-06.md` | 1–60 (header + the 2026-09-07 main-session correction), 183–246 (B3, B4), 518–598 (C(f)), 671–692 (D3) | |
| `02_background_sm_precision/chapter.md` | 911–1055 (chemical potentials, conformal primon gas, the two routes) | |
| `05_brandt_hamiltonian/chapter.md` | 2561–2790 (§5.5.5, Theorem 1.6.K with its 2026-09-04 precision note) | |

**Receipt outputs, whole.** `11_qm_brandt_arithmetic/sage/_out/137a_twisted_root_numbers.txt`;
`_out/143_tie_together_local_global.txt`; `_out/170_euler_product_over_prime_flip_orbits.txt`;
`10_sm_lagrangian/sage/_out/13_ihara_variable_is_the_fugacity.txt`;
`07_mass_spectrum/sage/_out/77_banach_variable_is_the_hecke_temperature.txt`.

**Corpus searched before writing any script (rebuild rule).** Searched under mathematical names —
"Euler factor", "local factor", "elementary symmetric", "complete homogeneous", "Witten index",
"Spector", "Möbius", "Heegner", "self-inversive", "palindromic", "twin", "parity flip" — across
`experiments/sage/`, `11_qm_brandt_arithmetic/sage/`, `10_sm_lagrangian/sage/`, `07_mass_spectrum/sage/`,
`06_alpha/sage/`, `14_number_theory/`, `fresh_derivation/`. The files this dispatch stands on and extends:

- `experiments/sage/ch13_engagements/22_framework_Lfunctions_critical_line.sage` (local RH per Euler
  factor at every prime, Deligne, both embeddings) and `23_local_to_global_bridge.sage` (the
  approximate functional equation, the q = 2 datum as leading term) — the corpus for test (a).
- `14_number_theory/rh_proof/scripts/05_ihara_roots.sage` (root radii at ten primes, float) and
  `10_sm_lagrangian/sage/13_ihara_variable_is_the_fugacity.sage` — the corpus for test (b). **READ, not
  run**; nothing under `14_number_theory/` was executed.
- `experiments/sage/cell_action_lepton_audit_opus_1_identities.sage` item (12) (the `e_k`, `h_k` table at
  167 and their product) — the corpus for test (c).
- `experiments/sage/ch13_engagements/174_all_15_supersingular_CM_discriminants.sage` (the ten CM
  discriminants of the supersingular locus at 167) together with `11_qm_brandt_arithmetic/sage/109`,
  `110`, `141`, `137a` — the corpus for test (d).
- `fresh_derivation/200_milestone1_tower/10`–`14` (the twin-prime spin tests, the V1/V3 digit variants,
  the Möbius-seam Taylor expansion) and `07_mass_spectrum/sage/85` — the corpus for test (e).
- `10_sm_lagrangian/sage/11`, `16` (the α saddle at 400 bits from the exact charpoly, digits
  `[1,−2,16,−8,−97,113,35,−26]`, δ = Σ c_k/240^{k+1}) — the corpus for test (f).
- `10_sm_lagrangian/sage/14_two_nonbacktracking_counts.sage`, `11_qm_brandt_arithmetic/sage/163`, `170` —
  the corpus for test (h).
- `11_qm_brandt_arithmetic/sage/97` and `140` (both golden $L'$ values), and receipts `159`, `121` (the
  three original verifications of the Fricke partition) — the corpus for test (i).
- Lean, statements only, read not built: `16_riemann_hypothesis/lean_rh_final/RHClose/LeeYangDoor.lean`
  (header + `isingZ_inv`, `weightedApproximant_zeros_real`, `centeredApproximant_zeros_real`,
  `typedApproximant_phase_real`), `ClassicalRH/LeeYang/Brandt167.lean` (`J167`, `isingZ_diag`,
  `isingZ_diag_self_inversive`, `lee_yang_at_level_167`), `RHClose/PROOF-PATH.md` headings.

**My chapter, whole.** `13_engagements_open_conclusions/chapter.md`, 4834 lines, read in sixteen passes:
1–230, 230–470, 470–720, 720–1030, 1030–1280, 1280–1620, 1620–1950, 1950–2320, 2320–2650, 2650–3040,
3040–3410, 3410–3720, 3720–4060, 4058–4400, 4400–4592, 4590–4834. Section map from
`grep -n "^#"`: §13.0 (12), §13.1 (36) with §13.1.1 (38) … §13.1.34 (2638); §13.2 (3405) with §13.2.0
(3407), §13.2.A (3579), §13.2.1 (3715), §13.2.2 (3753), §13.2.3 (3794); §13.3 (3851); §13.4 (3876);
§13.4b (3923) with §13.4b.1 (3933), §13.4b.2 (3956), §13.4b.3 (3983), §13.4b.4 (4010); §13.5 (4058);
§13.6 (4089) with §13.6.1 (4091) … §13.6.5 (4246); §13.7 (4307) with §13.7.1 (4309) … §13.7.6 (4592);
§13.8 (4655); §13.9 (4758).

---

## (A) The map — every place in Chapter 13 the thread touches

Relation codes: **AS** = already stated; **CONS** = consistent, nothing to change; **EXT** = the thread
extends or sharpens it; **CONTRA** = contradicts, correction in (B).

### A.1 The graph-RH, the Ramanujan circle, and the critical line

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A1 | ch13:44–48 | "$\lvert\lambda_{\text{cuspidal}}\rvert \leq 2\sqrt{q} \Longleftrightarrow \lvert u\rvert = \frac{1}{\sqrt{q}} \Longleftrightarrow \operatorname{Re}(s) = \frac{1}{2}$ (exact)" | **AS** | This is exactly the Chapter 10 landing "the Ramanujan circle of the Ihara zeta is the critical line $s=\tfrac12$"; §13.1.1 had the chain first, in the same variables. |
| A2 | ch13:51–56 | "verified to machine precision for all four test eigenvalues (memory `riemann-closure-same-machinery-all-dimensions`; tests 154/155)" | **EXT** | Test (b) upgrades "four test eigenvalues, machine precision" to *all 14 cuspidal eigenvalues, exactly*, at four levels: $\lambda^2 - 8 < 0$ over $\mathbb{A}$ gives $\lvert u\rvert^2 = 1/2$ with no numerics (receipt 02). |
| A3 | ch13:58–65 (§13.1.2) | "the same … machinery closes graph-RH at **every cascade rung** … and **every framework-selected prime**" | **CONS** | Receipt 02 confirms it at 167, 197, 263, 349 exactly; the tightest margin is $\max\lambda^2/8 = 0.9782$ at 349. |
| A4 | ch13:413–432 (§13.1.8) | "phase closure $=$ resonance $=$ the critical line, verified directly on the operator: all $14$ cuspidal walks of $B_2(167)$ sit on $\lvert u\rvert = 1/\sqrt 2$ and the photon is real ($u = 1$)" | **AS/EXT** | Correct; receipt 02 adds the second Eisenstein root $u = 1/q = 1/2$, which §13.1.8 does not list, and the exact $\tau$ table $s = \tfrac12 + i\tau$. |
| A5 | ch13:1128–1133 (§13.1.20) | "$B_2(167)$ is the vacuum. The photon ($\lambda = 3$, Eisenstein) propagates on every vertex. Graph-RH at level 167 is proved." | **CONS** | Untouched by tonight. |
| A6 | ch13:2709 (§13.1.34) | "$\zeta_X(u)^{-1} = \det(I - Bu + qu^2 I) = \prod_\alpha (1 - \alpha u)$" | **CONTRA (B4)** | The Bass prefactor $(1-u^2)^{r-1}$ is missing and its exponent at 167 is $15/2$, not an integer (receipt 08). |
| A7 | ch13:1889–1902 (§13.1.25 point 7) | "$\lambda_j = 2\sqrt{q}\,\cos\!\left(\frac{\omega_j \ln q}{2}\right)$ … All 14 cuspidal eigenvalues recovered to $< 10^{-15}$" | **CONS/EXT** | The same change of variables as Chapter 7 §7.3.1c's $\theta_a = \tau_a\log 2$; receipt 02 lists the fourteen $\theta_a$ and $\tau_a$ exactly (golden pair at $\theta_2 = 1.350511052940$, $2.179813245556$). |

### A.2 Local versus global — the Euler factor at 2, and the adelic lift

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A8 | ch13:74–79 (§13.1.3) | "The relationship between the framework's proved graph-RH and the classical conjecture involves the **adelic lift** — gluing the local-at-each-prime results into a global statement." | **EXT** | Test (a) makes "the local-at-each-prime results" precise: at $q = 2,3,5,7,11,13$ the pencil $\det(I - uB_q + qu^2I)$ **is** the inverse local factor of $\zeta(s)\zeta(s-1)\prod_f L(f,s)$, exactly, and numerically at $u = 2^{-s}$, $s = 2,3$ to $10^{-37}$. What the lift still needs is named in (D2). |
| A8b | ch13:1006–1010 (§13.1.19) | "The assembly across levels is the Euler product; the golden part of the assembly is $L(s, \chi_5)$; the photon part is $\zeta(s)$" | **EXT** | The thread's own local/global split is sharper and is about a different pair: the **lepton determinant** $\det(I-uB)$ is the local factor at the single place $2$ with the Verschiebung removed (receipts `11_qm/163` (ii), `170`), while **Gross–Zagier** is the global $L(f_6,s)$ at the centre $s = 1$, all places — Chapter 7 §7.3.1c's table "the rung is local, the scale is global". Chapter 13 has no counterpart to that table. |
| A9 | ch13:4679–4683 (§13.8) | "~~**The adelic lift**~~ — **CLOSED** (§13.1.19, §13.1.20)" | **CONTRA (B1)** | The closure rests on §13.1.19's claim that GRH for $L(s,\chi_5)$ follows from Deligne, which is a category error; the lift is open. |
| A10 | ch13:341–349 (§13.1.7 three-zeta table) | "**Ihara** $Z_I(u)$ on $B_2(167)$ … the gauge partition function (Matsuura-Ohta 2022)" | **CONS** | Theorem 1.6.K, unchanged. |
| A11 | ch13:353–356 | "$\log Z_I(u) = \sum_{k\ge 1} N_{B_k}\,u^k/k$, with coefficients that *are* the framework walk counts" | **CONTRA (B3)** | The two non-backtracking sequences agree only at $k = 1$ (receipt 08, two independent paths per sequence). Same wording at ch13:1684 and ch13:4381–4386. |
| A12 | ch13:1016–1018 (§13.1.19) | "the Ihara zeta's photon factor $(1-u)(1-2u)$ at $u = 2^{-s}$ gives $\zeta(s)\zeta(s-1)$" | **AS** | Exactly the Ward $=$ Eisenstein identity of thread check C-iii, receipt 143 (iii): $1 - 3u = (1-2^{-s})(1-2^{1-s})/(1+2^{1-2s})$. §13.1.19 has the numerator; the thread supplies the Jacobian and the zeros $s = 0, 1$. |
| A13 | ch13:1013–1021 (§13.1.19) | "GRH for $L(s, \chi_5)$ is in Deligne's territory … So the factor $L(s, \chi_5)$ of the Dedekind zeta is **on the critical line** (proven)." | **CONTRA (B1)** | $L(s,\chi_5)$ is a degree-1 Dirichlet $L$-function; Deligne 1974 bounds Fourier coefficients of holomorphic cusp forms and says nothing about its zeros. Link 11 of §7.3.1b makes the same distinction from the other side: $\mathbb{Q}(\sqrt5)$ is the *coefficient* field of $f_6$, not the field whose Dedekind zeta factors. |
| A14 | ch13:1690–1698 (§13.1.25 point 3) | "$\log Z[\phi^{(0)}]$ … $\longleftrightarrow \log \zeta_{\text{Ihara}}(B_2(167)) = \sum_{k \geq 1} \frac{N_{B_k}}{k} u^k$" | **CONTRA (B3)** | Same wrong pairing as A11. |

### A.3 The Witten index, the fermionic sign, Spector and Möbius

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A15 | ch13:4252–4262 (§13.6.5) | "the gas then carries a **fermion-number operator**, and on integer states that operator is the **Möbius function**: $(-1)^F = \mu(n)$" | **EXT** | Test (c) supplies the finite-spectrum identity that survives — $(\sum_k(-1)^ke_ku^k)(\sum_kh_ku^k)=1$ at all four levels — and three exact obstructions to an actual Möbius map (negative $e_k$; $\det B = -27$; finite index set). |
| A16 | ch13:4269–4272 | "**Every framework-named prime is a Möbius-fermion** — $\mu(p) = -1$ for all 22 tested" | **CONS** | Untouched. |
| A17 | ch13:4274–4283 | "**The bridge number is Pauli-blocked** — $\mu(144) = 0$" | **CONS** | Untouched. |
| A18 | ch13:4295–4305 | "there is **no aggregate Möbius signal**; the structural content is the prime sub-family (100%) and $\mu(144) = 0$" | **CONS/EXT** | The chapter's own honesty is right; test (c) adds the *reason at the spectral level*: 7 of the 15 eigenvalues are negative, so the level's own "fugacities" cannot be $p^{-s}$. |
| A19 | `cell_action_lepton_audit.md` "Constructive normalized action"; ch13 has no counterpart | — | **NEW** | Chapter 13 nowhere carries the Grassmann/one-multiplet reading of $\det(I-uB)$; §13.6.5's fermion operator is the Atkin-Lehner involution, a different object. See (D3). |

### A.4 Lee–Yang, and the central zero as a partition-function zero

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A20 | ch13 — **absent** | `grep -n "Lee"` over the chapter returns only "Leech"; there is no Lee–Yang statement anywhere in Chapter 13 | **NEW** | Test (g) shows the Ihara pencil is a self-inversive integer polynomial with respect to $\lvert u\rvert = 1/\sqrt q$ — the Lee–Yang shape — and that the corpus already carries a *different* Lee–Yang object at 167 (`ClassicalRH/LeeYang/Brandt167.lean`). See (D4). |
| A21 | ch13:393–399 (§13.1.7c) | "The golden pair's $L(f,1) = 0$ is forced by the odd functional equation; its first derivative $L'(f,1) = 0.8196 \neq 0$" | **EXT** | Receipt 09 re-derives $\varepsilon$ per orbit from $a_{167}$ alone and both golden derivatives with no PARI; Link 13/14 read that zero as the *centre* of the twisted gas, and Link 14's $\varepsilon(f\otimes\chi_D) = (D/167)$ makes it a Lee–Yang zero the twist can move. |
| A22 | ch13:386–391 (§13.1.7c table) | "wild (orbit-b), 12 forms, $\varepsilon = +1$, $L(f,1) = 0.8826 \neq 0$, rank 0, bounded nonzero" | **CONTRA (B10)** | Receipt 09b gives the twelve embedding values individually: they range over $[0.2775, 2.3743]$ and $0.8826$ is one of them (the embedding with $a_2 = -2.5489$). |

### A.5 The twisted gas, the parity, and the cells

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A23 | ch13:225–246 (§13.1.5) | "the seven nontrivial Coxeter exponents $\{7,11,13,17,19,23,29\}$ sort by this transparency … inert $\{7,13,17,23\}$ … split $\{11,19,29\}$" | **CONS, do not conflate** | This is inert/split of a rational prime in $\mathbb{Q}(\sqrt5)$. Link 5's dichotomy is inert/split of **167** in $\mathbb{Q}(\sqrt D)$. Two different fields, two different splittings; both are real, neither implies the other. |
| A24 | ch13:2755–2775 (§13.1.34, receipt 174) | "**Every CM discriminant is a named framework constant.** The framework's integer vocabulary IS the set of imaginary quadratic orders whose maximal CM curves reduce to supersingular curves at the vacuum prime." | **EXT** | Test (d): all ten are **inert** at 167, i.e. the vacuum cells of Link 5, i.e. exactly the discriminants where the Kohnen form $g_6$ vanishes (Link 10). Chapter 13 has the list; the thread supplies what it is. |
| A25 | ch13:2789–2800 (§13.1.34) | "$\mathcal{H} \cdot \sqrt{p_\alpha} = 10.218 \cdot \sqrt{167} = 132.047 \approx Z_A \cdot \beta_0 = 132$" | **CONS** | The democratic Heegner sum runs over the ten **inert** discriminants; test (d) confirms the set is exactly the cell set, which is why the ramified $D = -167$ destroys the match (the chapter already records that, ch13:2820–2829). |
| A26 | ch13:4033–4046 (§13.4b.4 seam note) | "$c_k \to (-1)^k c_k$ is the shift $m \to m + 6$ of the $\mathbb{Z}/12 = SL_2(\mathbb{Z})^{\mathrm{ab}}$ character index, the action of the centre $-1 = S^2 = (ST)^3$" | **AS/verified** | Receipt 06 (4) checks $\zeta_{12}^{6k} = (-1)^k$ and the square-root map $\zeta_{12}^{3k} = i^k$; the statement is exact. |
| A27 | ch13:4033–4046 | "the middle one, $Q_b(T) \to Q_b(-T)$, is $\lambda \to -\lambda$ on the wild sector, the half-period shift $t \to t + \pi/\log 2$ of the 2-adic spectral parameter" | **EXT** | Test (f) separates the two: the **digit** reflection moves the source, the **spectral** reflection $B \to -B$ moves every resolvent term. Their α-fixed points differ by $5.85\times10^{-2}$, not by the digit shift $6.94\times10^{-5}$. |

### A.6 The Heegner census, the Borcherds witness, and the rungs

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A28 | ch13:3860–3864 (§13.3) | "The class number $h(-167) = 11$ appears as a Heegner discriminant in the principal parts of level-167 Borcherds products … The 167-only set is $\{2, 3, 7, 11, 12\}$ … the 163-only set is $\{15\}$" | **EXT + CONTRA (B2)** | Test (d): read as discriminants, all five 167-only indices are **inert** at 167 — the vacuum cells, the zeros of $g_6$ — while the one 163-only index $15$ is **split**, and $D = -15$ is precisely the rung $+1$ of receipt 141 ($c(15) = -\varphi$). The word "Heegner discriminant" in §13.3 is Borcherds' divisor index, not Gross–Zagier's splitting condition. |
| A29 | ch13:3866–3872 (§13.3) | "This strengthens condition 2 (class number) of Theorem 1.6.L into a Borcherds-machinery witness" | **EXT** | The witness survives and gets sharper: it is a cell/rung dichotomy, the same one Link 5 and Link 10 carry. |
| A30 | ch13:2745–2752 (§13.1.34, receipt 173) | "only 6 distinct roots mod 167 — the 11 CM curves of discriminant $-167$ coalesce into 6 supersingular $j$-invariants" | **CONS** | $D = -167$ is the **ramified** discriminant, $(D/167) = 0$; it is neither a cell in Link 5's sense nor a Heegner discriminant. Receipt 04 records the trichotomy. |
| A31 | ch13:2836–2848 (§13.1.34) | "the 10 unramified discriminants … are the **photon sector's CM structure** … $D = -167$ builds the $\Delta$ (matter) side" | **CONS/EXT** | Test (d) gives the arithmetic behind the split: unramified-inert (cells) versus ramified. |

### A.7 §13.4b's Banach Taylor universality and the one-equation family

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A32 | ch13:3944–3954 (§13.4b.1) | "**V3 parity** $c_k \to (-1)^k c_k$ | $0.00115965309$ | $\mathbf{+0.78}$ **ppm** | **30×** closer" | **CONS, reproduced** | Test (e) recomputes at 400 bits: $+0.7806$ ppm (V3), $+24.2065$ ppm (V1), $+3072.6$ ppm (V2). |
| A33 | ch13:3983–4008 (§13.4b.3) | "**The load-bearing condition is same-$H$, not twin distance.**" | **CONS** | Test (e) (5) confirms $H(197) = H(199) = 17$, $H(263) = H(269) = 23$, $H(349) = 29 \ne H(347) = 30$. |
| A34 | ch13:3996–4004 (theorem candidate) | "$a^*(p') - a^*(p) = \frac{\alpha}{288\pi}\bigl[\sum \Delta\sigma_k a^*(p)^k + (\delta' - \delta)\bigr] + O(a^{*9})$" | **EXT** | Test (e) identifies the coefficient $\alpha/288\pi$ as the **inverse stiffness** of the g-2 member of the one family, $c = b/N_{B_6}$ with $b = \alpha/2\pi$, and verifies the Class-B polynomial $aP' + \mu aP - (144+\delta)P = 0$ to $10^{-119}$ with $\mu(\alpha/2\pi) = 144$ exactly. |
| A35 | ch13:3925–3931 (§13.4b intro) | "whose **foundation layer** (the Banach Taylor universality theorem) is computation-grade, while whose **physical interpretation** … remains identification-grade and open" | **CONS** | The tiering is right; the family placement (D5) does not promote it. |

### A.8 The tier ledger, the open problems, and the closing claims

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A36 | ch13:4093–4098 (§13.6.1) | "**Theorem-grade**: … graph-RH at level 167 (Deligne + Ihara → Dirichlet); Theorem 1.6.L (167 forced); the orbit-b → $F_4(26)$ eigenvalue match" | **CONS** | Graph-RH's tier is confirmed exactly by receipt 02. |
| A37 | ch13:4125–4130 (§13.6.2) | "**1 open**: the **Hubble tension epoch mismatch** … the framework's one genuinely open cosmological weakness" | **CONTRA (B5)** | The count "1 open" predates the thread; §13.8 needs the new open items of (D6) — the $A_f$ height normalisation, the electron's rung, the Ricci-tangent normalisation. |
| A38 | ch13:4679–4683 (§13.8) | "~~**The adelic lift**~~ — **CLOSED**" | **CONTRA (B1)** | See A9/A13. |
| A39 | ch13:4798–4806 (§13.9) | "the exact Bose-Einstein occupation $n_i = q\lambda_i/(1 - q\lambda_i)$ … **Temperature is the flip rate**" | **CONTRA (B6)** | Two things: the "$q$" there is the hopping strength $u$, not the isogeny prime (Chapter 4 §4.6.5 says so in its own 2026-09-06 paragraph, `04_substrate/chapter.md:5803–5805`); and "temperature" is the word the 2026-09-06 steer replaces with "cost per flip". |
| A40 | ch13:4784–4796 (§13.9) | "**What RH and YM mean.** They are the same statement: **the vacuum is lossless.**" | **CONS/EXT** | Test (g) gives the sentence an exact algebraic form at 167: the pencil is self-inversive about $\lvert u\rvert = 1/\sqrt q$ and $\det(I + uB + qu^2I)$ has all-nonnegative integer coefficients. |
| A41 | ch13:3405–3455 (§13.2.0) | "the framework's $F_4(26)$ Hecke trace targets … are now directly verified as the Hecke traces of the **unique** degree-26 Galois orbit in $S_4(\Gamma_0(167))$" | **CONS** | Untouched by tonight; weight 4, a different automorphic space from the thread's weight-2 objects. |
| A42 | ch13:4058–4086 (§13.5) | the eight decisive pending tests | **CONS** | None is altered; item 7 ($a_\tau = 0.001\,161\,44$) is a value of the same g-2 member of the family (test (e)). |
| A43 | ch13:466–507 (§13.1.9) | "the semilocal Sonin space has dimension $\sim 2 = N_-$" | **CONS** | Not touched; recorded so the reader is not tempted to read the thread's Krein $(8^+,7^-)$ into it — receipt 03 gives $8$ positive, $7$ negative eigenvalues, which is a different count from $N_- = 2$. |
| A47 | ch13:2501–2504 (§13.1.32) | "Each lepton breaks the condensate by adding modes … **The mass of each lepton IS the energy cost of the additional modes** — the spectral gap between the photonic vacuum and the broken state." | **CONS, distinct** | A class-number observation ($\Delta H = \{2,8,14\}$, step $Z_B$), not the mass formula. The thread's mechanism is $m_\ell^2 = h_1\varphi^{2n^*_\ell}$ with $n^*_\ell$ the local fixed point at the particle's own level and $h_1$ the global Gross–Zagier scale at 167 (Chapter 7 §7.3.1c). Neither derives the other; both stand. |
| A48 | ch13:2505–2507 (§13.1.32) | "The g-2 Banach polynomial at level $p$ … and **the mass** emerges as the root of the combined polynomial — the gap." | **CONTRA (B9)** | The root of the g-2 (Class B) polynomial is the **anomaly** $a_\ell$, not the mass; Chapter 7 §7.5.5 separates the two equations, and test (e) places them as two different members of the one family. |
| A49 | ch13:2549–2637 (§13.1.33) | "leptons stratified by $G_2 \subset \mathrm{Spin}(7) \subset \mathrm{Spin}(8)$" | **CONS, distinct** | Same status as A47: a level-arithmetic stratification, not the mass mechanism. |
| A44 | ch13:4746–4750 (§13.8) | "`open:nested-cpt-forcing`, restated (2026-09-05): the three reflections are three $-1$'s in three named groups" | **EXT** | Test (f) separates two of the three at the level of numbers: the digit reflection (the centre of $SL_2(\mathbb{Z})$) and the spectral reflection $B \to -B$ (the sign of the tree parameter) give $\alpha$-fixed points $137.036068515757$ and $136.977583635052$ — they are not the same operation. The forcing question is unchanged. |
| A45 | ch13:4741–4745 (§13.8) | "**The weight-0 Maass spectrum of $\Gamma_0(167)$** (`open:maass-spectrum-cover`, 2026-09-05)" | **CONS** | Untouched tonight; the place dictionary the entry cites is the one test (a) makes exact. |
| A46 | ch13:4135–4192 (§13.6.3) | "**The density is the footprint of one derived structure, not a fishing license.**" | **EXT** | Test (d) supplies a clean instance: §13.3's five "framework-named" Borcherds indices are named because they *are* the CM discriminants of the supersingular locus at 167 — an arithmetic reason, not a vocabulary hit. |

---

## (B) Contradictions and errors, each with the exact corrected sentence (additive; nothing deleted)

### B1 — §13.1.19 line 1013–1021 and §13.8 line 4679: the adelic lift is not closed, and $L(s,\chi_5)$ is not Deligne's

**Current (ch13:1013–1021).** "GRH for $L(s, \chi_5)$ is in Deligne's territory (the $\chi_5$ factor comes
from the orbit-a, a weight-2 cuspidal form with field $\mathbb{Q}(\sqrt{5})$ — its L-function satisfies
GRH by Deligne 1974). So the factor $L(s, \chi_5)$ of the Dedekind zeta is **on the critical line**
(proven). … **Both factors of the Dedekind zeta are addressed**."

Three errors compounded. (i) $L(s,\chi_5)$ is the degree-1 Dirichlet $L$-function of the quadratic
character mod 5; it is not the $L$-function of any weight-2 cusp form. (ii) Deligne 1974 proves the
Ramanujan–Petersson bound on the *Fourier coefficients* of holomorphic cusp forms; it is a statement about
the **local** parameters, and it implies nothing about the location of the global zeros of any
$L$-function. What Deligne gives is exactly what test (a) computes: every local Euler factor has its two
zeros on $\operatorname{Re}(s) = \tfrac12$. (iii) The coefficient field $\mathbb{Q}(\sqrt5)$ of $f_6$ and
the field $\mathbb{Q}(\sqrt5)$ whose Dedekind zeta factors as $\zeta\cdot L(s,\chi_5)$ are the same field
playing two unrelated roles — Link 11 of Chapter 7 §7.3.1b states the distinction explicitly ("it indexes
the places, not the points").

**Corrected sentence (additive, to be appended at ch13:1025 and cross-referenced from §13.8):**

> *Precision, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/01`).* Two statements must be kept
> apart. **Local RH, proved:** by Deligne 1974 with Jacquet–Langlands, every local Euler factor of every
> $L(f,s)$, $f \in S_2(\Gamma_0(167))$, has both its zeros exactly on $\operatorname{Re}(s) = \tfrac12$;
> equivalently the pencil $\det(I - uB_q(167) + q u^2 I)$ equals $(1-u)(1-qu)\prod_f(1 - a_f(q)u + qu^2)$
> exactly, verified over $\mathbb{Q}[u]$ at $q = 2, 3, 5, 7, 11, 13$ and numerically against the actual
> $p = 2$ Euler factors of $\zeta(s)\zeta(s-1)\prod_f L(f,s)$ at $s = 2, 3$ to $10^{-37}$. **Global RH,
> open:** neither Deligne nor the extremality theorem locates the zeros of the assembled
> $\zeta(s)$, of $L(f,s)$, or of the Dirichlet $L$-function $L(s,\chi_5)$, whose GRH is an open problem in
> its own right and is not a corollary of Deligne. The coefficient field $\mathbb{Q}(\sqrt5)$ of the
> golden newform indexes the two real *places* of $f_6$; it is not the field whose Dedekind zeta factors
> (Chapter 7 §7.3.1b, Link 11). The adelic lift is therefore **open**, as §13.1.3 states, and the §13.8
> entry marking it closed is withdrawn.

### B2 — §13.3 lines 3860–3864: "Heegner discriminant" is used in Borcherds' sense, and the set is the cell set

**Current.** "The class number $h(-167) = 11$ appears as a Heegner discriminant in the principal parts of
level-167 Borcherds products … a **5-vs-1 asymmetry** in framework-named Heegner discriminants between the
two lattices. The 167-only set is $\{2, 3, 7, 11, 12\}$ … the 163-only set is $\{15\}$."

**Corrected sentence (additive, to be appended after ch13:3864):**

> *Which "Heegner" (2026-09-07; receipt `13_engagements_open_conclusions/sage/04`).* The index set above is
> Borcherds' — the principal-part **norms** $m$ of the input form, indexing Heegner *divisors* $H(m)$ on
> the orthogonal Shimura variety. It is not the Gross–Zagier condition "$167$ split in
> $\mathbb{Q}(\sqrt D)$". Read as discriminants, in either convention $D = -m$ or $D = -4m$, all five
> 167-only indices are **inert** at 167: $(D/167) = -1$ for $D = -2, -3, -7, -11, -12$ and for
> $-8, -12, -28, -44, -48$. By Link 5 these are the vacuum cells; by Kohnen's sign condition (Link 10)
> they are exactly the discriminants where the weight-$3/2$ form $g_6$ **vanishes**; four of the five,
> $\{3, 7, 11, 12\}$, are literally among the ten CM discriminants of the supersingular locus computed in
> §13.1.34 (receipt 174), and the fifth, $2$, is $-8$ in that list. The one 163-only index, $15$, is
> **split** at 167, and $D = -15$ is the rung $+1$ of the golden ladder, $c(15) = -\varphi$ in receipt 110
> and $y_{K_{-15}} = \varphi\,y_{K_{-20}}$ in receipt 109. So the 5-vs-1 asymmetry is, at 167, the
> cell/rung dichotomy itself: the level-167 principal part is supported on the vacuum's own CM
> discriminants, the level-163 one on a Heegner rung. *[computation for the symbols; theorem for Kohnen's
> sign condition; the reading identification-grade]*

### B3 — §13.1.7 line 356, §13.1.25 line 1684, §13.7.3 line 4381: the wrong non-backtracking sequence

**Current (three places, same wording).** "$\log Z_I(u) = \sum_{k\ge 1} N_{B_k}\,u^k/k$, with coefficients
that *are* the framework walk counts" (ch13:353–356); "$\log \zeta_{\text{Ihara}}(B_2(167)) = \sum_{k \geq
1} \frac{N_{B_k}}{k} u^k$" (ch13:1683–1684); "$\zeta_{\text{Ihara}}(B_2(167)) = \exp(\sum_k N_{B_k}\, u^k /
k)$" (ch13:2352–2353); and the walk list at ch13:4381–4386.

**Corrected sentence (additive; the Chapter 10 correction D5 restated for Chapter 13):**

> *Precision, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/08`, two independent paths per
> sequence; the same correction as Chapter 10 §10.4.3).* Two non-backtracking counts live on the same Bass
> matrix and must not be conflated. The framework's $N_{B_k} = \operatorname{Tr}p_k(B)$, with
> $p_k = Bp_{k-1} - qp_{k-2}$, has generating function $\sum_k N_{B_k}t^k = \operatorname{Tr}M(t)^{-1}$,
> the *resolvent* of $M(t) = I - tB + qt^2I$; the Ihara zeta's own count is
> $\sum_k N_k t^k = t\,\tfrac{d}{dt}\log\zeta(t)$. At 167 the two are
> $N_{B_k} = 4, 20, 18, 38, 60, 144, 264, 446, \ldots$ and $N_k = 4, 5, 10, 13, 24, 83, 144, 173, \ldots$;
> **they agree only at $k = 1$**. The Lagrangian's Taylor coefficients are the $\operatorname{Tr}p_k$
> family, and every walk-count reading in this chapter ($N_{B_2} = 20$, $N_{B_3} = 18$, $N_{B_6} = 144$)
> belongs to that family; the Matsuura–Ohta diagram sum is the other one. *[computation]*

### B4 — §13.1.34 line 2709: the Bass prefactor is missing and is not an integer power at 167

**Current.** "$\zeta_X(u)^{-1} = \det(I - Bu + qu^2 I) = \prod_\alpha (1 - \alpha u)$, a product over 30
Hashimoto eigenvalues."

**Corrected sentence (additive, after ch13:2711):**

> *Precision, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/08`; Chapter 11 §11.5.1's
> 2026-09-06 note, receipt `11_qm_brandt_arithmetic/sage/163`).* The Bass–Hashimoto identity carries a
> prefactor: $\zeta_X(u)^{-1} = (1-u^2)^{r-1}\det(I - Bu + qu^2I)$, and at 167 the weighted exponent is
> $r - 1 = (\sum_{ij}B_{ij})/2 - H = 45/2 - 15 = 15/2$, not an integer — $B_2(167)$ is a weighted directed
> multigraph with loops, not the adjacency matrix of an undirected multigraph. What is exact and
> load-bearing is the determinant and its factorisation $\det(I - Bu + qu^2I) = (1-u)(1-qu)\prod_f(1 -
> a_f(q)u + qu^2)$, verified over $\mathbb{Q}[u]$ at $q = 2,3,5,7,11,13$ (receipt 01), and the product
> $\prod_\alpha(1-\alpha u)$ over the 30 roots is a correct restatement of it. The *cycle* reading that
> does hold at 167 is the directed one, on the linear determinant: $1/\det(I - uB) = \prod_d(1 -
> u^d)^{-\pi_d}$ with $\pi_d = 4, 23, 10, 57, 56, 294, 348, \ldots$ all nonnegative integers
> (Bowen–Lanford; receipt `11_qm_brandt_arithmetic/sage/170`, reproduced here). Möbius-inverting the
> *pencil* without the prefactor gives $\pi_2 = -7$. *[theorem for Bass–Hashimoto and for Bowen–Lanford;
> computation for the exponents and the counts]*

### B5 — §13.6.2 line 4125: the open count

**Current.** "**1 open**: the **Hubble tension epoch mismatch** (Chapter 12 §12.5.2) — the framework's one
genuinely open cosmological weakness."

**Corrected sentence (additive, appended at ch13:4130):**

> *Updated 2026-09-07.* The sentence is about the eight *structural weaknesses* of the original self-audit
> and stays as written for those. It is not a global count of open problems: §13.8, as updated below,
> carries the adelic lift (reopened, B1), the $A_f$ height normalisation, the electron's rung on the 167
> ladder, and the Ricci-tangent normalisation, all named with their mechanisms.

### B6 — §13.9 lines 4800–4803: the variable and the word

**Current (ch13:4800–4803).** "The statistics of many transfers IS Boltzmann — the exact Bose-Einstein
occupation $n_i = q\lambda_i/(1 - q\lambda_i)$ on the spectrum of $B_2(167)$ (Chapter 4 §4.6.5, verified to
$10^{-16}$). Temperature is the flip rate; the blackbody is exact, not approximate."

**Corrected sentence (additive, appended at ch13:4806):**

> *Notation and wording, 2026-09-07 (Chapter 4 §4.6.5's own 2026-09-06 paragraph, receipt
> `04_substrate/sage/67`).* The variable $q$ in $n_i = q\lambda_i/(1-q\lambda_i)$ is the **hopping
> strength** $u$ of Chapter 7 §7.3.1c, not the isogeny prime $q = 2$; with $u = 1/x$, $x = \varphi^n$, the
> sum $\sum_i n_i = \operatorname{Tr}[x(xI-B)^{-1}] - H$ is exactly the correction term of the lepton mass
> fixed point, and at $u = 1/137$ it is the $\alpha$ partition shift $0.031875065404381$. And there is no
> temperature here: the cell is extremal, its Hawking temperature is exactly zero (§4.1.9), so what the
> sentence names is a **cost per flip** — $-\log u = n\log\varphi$ in golden folds, $t = 2^{-s}$ in bits at
> the place 2, with $s = 1$ the photon ($u = 1/3$) and $s > 1$ the leptons.

### B7 — §13.1.7c line 396: one place quoted where there are two

**Current.** "its first derivative $L'(f,1) = 0.8196 \neq 0$ gives analytic rank exactly 1".

**Corrected sentence (additive):**

> *Both places, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/09b`, independent of PARI and
> of the $q$-expansions; receipts 97 and 140).* $f_6$ has two real embeddings and the derivative is a pair:
> $L'(f_6^{\sigma_1},1) = 0.81964228357730\ldots$ at the place $a_2 \mapsto -\varphi$ and
> $L'(f_6^{\sigma_2},1) = 1.11670077306332\ldots$ at $a_2 \mapsto 1/\varphi$. The analytic rank is 1 at
> each place, so $\operatorname{rank}A_f(\mathbb{Q}) = 2$ (Kolyvagin–Logachev), and the product of the two
> derivatives is $L^{(2)}(A_f,1)/2! = 0.915295171706$ — the number Chapter 7 §7.3.1b Link 3b divides by the
> regulator.

### B9 — §13.1.32 lines 2505–2507: the g-2 polynomial's root is the anomaly, not the mass

**Current.** "The g-2 Banach polynomial at level $p$ combines vacuum data ($\alpha$ from level 167,
$N_{B_6} = 144$) with lepton data ($P_p$ from level $p$), and the mass emerges as the root of the combined
polynomial — the gap."

The root of that polynomial is $a_\ell$, the anomalous magnetic moment, not $m_\ell$. Chapter 7 §7.5.5
keeps the two apart — "Class A, the exponent iterated" for the mass and the algebraic Class-B equation for
$g\!-\!2$ — and the note `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` opens by saying so.

**Corrected sentence (additive, appended at ch13:2507):**

> *Which polynomial, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/05`; Chapter 7 §7.5.5,
> §7.3.1c).* Two different members of one Banach family live at each lepton level, and the sentence above
> names the wrong one. The **g-2 (Class B)** equation $aP_p'(a) + \mu aP_p(a) - (144 + \delta)P_p(a) = 0$,
> with $\mu = 288\pi/\alpha$ and $\mu\cdot(\alpha/2\pi) = 144$ exactly, has the **anomaly** $a_\ell$ as
> its root — at 197 it returns $a_e = 0.00115965218128$, CODATA to $4\times10^{-23}$. The **mass (Class A)**
> equation is $n = b + \delta + c\,[\operatorname{Tr}(x(xI - B)^{-1}) - H]$ with $x = \varphi^n$, whose root
> is the golden depth $n^*_\ell$ ($11.0795256505$ at 263, $16.9447016016$ at 349). The first carries the
> bosonic sign $+\log\det(I - aB)$, the second the Grassmann $-(c/\log\varphi)\log\det(I - \varphi^{-n}B)$.
> The class-number gaps $\Delta H = \{2, 8, 14\}$ of this subsection are a separate, level-arithmetic
> observation and are not an input to either equation.

### B10 — §13.1.7c line 386–391: "$0.8826$" is one wild embedding, not the wild sector

**Current (the §13.1.7c table).** "**wild** (orbit-b) | 12 forms | $+1$ | $0.8826 \neq 0$ | 0 | bounded
nonzero; photon-binding".

**Corrected sentence (additive, appended after the table at ch13:391):**

> *Per embedding, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/09b`).* The wild sector's
> twelve central values are twelve different numbers, not one: computed from the Brandt matrices alone
> (spectral projectors of $B_2(167)$ at 300 bits, $a_p$ from $B_p(167)$, $a_n$ by multiplicativity, the
> completed functional equation with $\varepsilon = a_{167} = +1$), they range over
> $[0.277541164796,\ 2.374337490544]$, and the quoted $0.8826$ is the value at the embedding with
> $a_2 = -2.548915521291712$, namely $0.882569529705832$. What is uniform across the sector is the sign
> $\varepsilon = +1$ and the non-vanishing, which is what the "bounded nonzero / photon-binding" reading
> uses. The golden pair's two derivatives are likewise a pair, $0.819642283577305$ and
> $1.116700773063323$ (B7).

**B8 — nothing else in Chapter 13 that the thread touches is wrong.** Every other number the thread bears
on and that Chapter 13 quotes — the graph-RH chain, the $\theta$/eigenvalue dictionary, the CM
discriminant list, the twin-prime ppm figures, the $\mathbb{Z}/12$ character reading, the $F_4(26)$
traces — reproduces here.

**Two stale cross-references noticed in passing, outside tonight's zone, recorded not acted on.**
(i) §13.6.1's tier ledger (ch13:4097) still lists "the orbit-b → $F_4(26)$ eigenvalue match
($T_3/T_5/T_7$)" while §13.2.0 and §13.8 record the bridge closed at 44/44 primes with Galois-orbit Hecke
stability. (ii) §13.1.20 (ch13:1120–1133) and §13.9 (ch13:4820–4825) state RH and YM "proved through the
composed chain", while §13.1.34's own status pointer of 2026-06-10 (ch13:3380–3390) re-tiers step 4 of
that chain to identification-grade for the Eisenstein sector at the ramified place. Neither is a
consequence of tonight's thread and neither is corrected here; both are flagged so the next pass sees
them.

---

## (C) Tests — hypothesis, receipt, run, numbers, verdict

All receipts are in `13_engagements_open_conclusions/sage/`, outputs in `sage/_out/` as `.txt` + `.json`.
Every spectrum below comes from the **exact characteristic polynomial** (`charpoly().roots(AA)`), coerced
into `RealField(160–400)`; no floating eigenvalue solver is used anywhere.

### C(a) — local versus global, exactly. Receipt `01_local_euler_factors_and_the_adelic_lift.sage`

**Hypothesis, written before the run.** The pencil $\det(I - uB_q(p) + qu^2I)$ equals
$(1-u)(1-qu)\prod_f(1 - a_f(q)u + qu^2)$ exactly at every $q$, because $\operatorname{charpoly}(B_q(p)) =
(T - (q+1))\cdot\operatorname{charpoly}(T_q \mid S_2(\Gamma_0(p)))$ (Jacquet–Langlands); the **linear**
determinant $\det(I - uB_2)$ equals $(1-3u)\prod_f(1 - a_f(2)u)$, the same local data without the
Verschiebung $qu^2$; and numerically at $u = 2^{-s}$ the pencil equals the product of the genuine $p = 2$
Euler factors of $\zeta(s)\zeta(s-1)$ and the fourteen $L(f,s)$.

**Numbers.** At $p = 167$, for $q = 2, 3, 5, 7, 11, 13$: the Eisenstein factor splits ($T - (q+1)$ divides
`charpoly`, remainder 0) **6/6**; the quotient equals $\operatorname{charpoly}(T_q \mid S_2)$ from
`ModularSymbols` **6/6**; the pencil factorises over $\mathbb{Q}[u]$ **6/6**. Linear determinant:
$\det(I - uB_2(167)) = 1 - 4u - 17u^2 + 78u^3 + 99u^4 - 578u^5 - 212u^6 + 2066u^7 + 10u^8 - 3778u^9 +
550u^{10} + 3351u^{11} - 710u^{12} - 1113u^{13} + 324u^{14} + 27u^{15}$, and it equals
$(1-3u)\,u^{14}Q_{\mathrm{cusp}}(1/u)$ exactly. Numerically, with the 14 embeddings of the two Galois
orbits (degrees 2 and 12) from Sage's $q$-expansions:

| $s$ | pencil at $u = 2^{-s}$ | $\prod$ actual Euler factors at $p=2$ | $\lvert$diff$\rvert$ |
|---|---|---|---|
| 2 | $0.47375612201122408$ | $0.47375612201122408$ | $3.762\times10^{-37}$ |
| 3 | $0.65150860813864068$ | $0.65150860813864068$ | $7.523\times10^{-37}$ |

Same identity at 197 (deg 34), 263 (deg 46), 349 (deg 58): **4/4**. At the ramified place,
$B_{167}(167)^2 = I$ with eigenvalues $\{\pm1\}$ — an involution, not a pencil.

**What the adelic lift needs beyond the place 2, exactly.** (i) the local factor at **every** finite
$q \ne 167$ — present, one $B_q(167)$ per $q$, six verified here; (ii) the ramified place $q = 167$, where
$B_{167}$ is the Atkin–Lehner involution and the local factor is $(1 - a_{167}q^{-s})^{-1}$ of degree 1,
not a pencil; (iii) the archimedean factor $\Gamma_{\mathbb{C}}(s) = 2(2\pi)^{-s}\Gamma(s)$, which no
Brandt matrix carries; (iv) the analytic continuation and functional equation of the assembled product,
which is where the global zeros live and which no finite determinant supplies.

**Verdict: HOLDS.** Theorem-grade for the factorisation (Bass–Hashimoto + Eichler/Jacquet–Langlands),
computation-grade for the numbers.

### C(b) — the graph-RH and the Ramanujan circle. Receipt `02_ramanujan_circle_is_the_critical_line.sage`

**Hypothesis.** 28 of the 30 roots of $\det(I - uB_2(167) + 2u^2I)$ lie on $\lvert u\rvert = 1/\sqrt2$
*exactly* (not to a tolerance), the other two being $u = 1$ and $u = 1/2$; the fourteen $\tau$ with
$s = \tfrac12 + i\tau$ are the Satake angles over $\log 2$; the same holds at 197, 263, 349.

**Numbers.** Exact route, over the algebraic reals: every cuspidal eigenvalue is an algebraic real with $\lambda^2 - 8 < 0$, so
each factor $1 - \lambda u + 2u^2$ has conjugate roots of product $1/2$ and hence
$\lvert u\rvert^2 = 1/2$ **exactly**.

| $p$ | $H$ | pencil degree | cuspidal | on $\lvert u\rvert = 1/\sqrt2$ (exact) | off-circle | $\max\lambda^2/8$ |
|---|---|---|---|---|---|---|
| 167 | 15 | 30 | 14 | **28** | $u = 1,\ 1/2$ | $0.870755665134405$ |
| 197 | 17 | 34 | 16 | **32** | $u = 1,\ 1/2$ | $0.864028516107641$ |
| 263 | 23 | 46 | 22 | **44** | $u = 1,\ 1/2$ | $0.826105805498043$ |
| 349 | 29 | 58 | 28 | **56** | $u = 1,\ 1/2$ | $0.978199640808783$ |

The fourteen $\tau_a = \theta_a/\log 2$ at 167, ordered by $\lambda$:
$3.885574933716434$, $3.757662220269674$, $\mathbf{3.144805759427269}$, $2.970318721801345$,
$2.892267254494467$, $2.775217952569054$, $2.300995496119424$, $2.027248359857698$,
$\mathbf{1.948375598742486}$, $1.423734304823083$, $1.396116356831305$, $1.231041035736829$,
$0.793193516029641$, $0.530533939054864$. The two bold entries are the golden pair, at
$\theta_2 = 2.179813245556$ ($\lambda = -\varphi$) and $1.350511052940$ ($\lambda = 1/\varphi$) — receipt
`07/86`'s numbers to the last printed digit, and receipt 137's $\theta_2/\pi = 0.693856106095$,
$0.429881019551$. The image of the circle under $z = 1/u + 2u$ is real to $10^{-90}$ and spans
$[-2\sqrt2, 2\sqrt2]$. Numeric cross-check at 100 bits: 28 of 30 roots on the circle to $10^{-25}$; the
other two have $\lvert u\rvert = 0.500000$ and $1.000000$.

**Verdict: HOLDS**, and upgrades §13.1.1's "verified to machine precision for all four test eigenvalues"
to an exact statement about all cuspidal eigenvalues at four levels. Theorem-grade (Deligne + exact
algebra).

### C(c) — the Witten index on the finite spectrum. Receipt `03_witten_index_and_the_mobius_question.sage`

**Hypothesis.** The duality $(\sum_k(-1)^ke_ku^k)(\sum_kh_ku^k) = 1$ holds identically at every level;
there is **no** exact map between the Möbius function on the primes and the sign structure of the $e_k$,
and the predicted mechanism of failure is negative eigenvalues plus a multiplicative relation.

**Numbers.** At 167, $e = (1, 4, -17, -78, 99, 578, -212, -2066, 10, 3778, 550, -3351, -710, 1113, 324,
-27)$ and $h = (1, 4, 33, 122, 638, 2234, 9523, 32084, 122051, 399860, 1417666, 4549687, 15398617,
48662121, 159521459, 498267098)$ — reproducing the audit receipt exactly — with product $1$ to
$O(u^{16})$; the same at 197, 263, 349 ($e_1 = \sigma_1 = 1, 2, 3$ and $e_H = \det B = 156, 57, 48$).

Three obstructions, each checked two ways:

1. **Positivity.** A positive-fugacity gas has every $e_k > 0$. Here $e_k < 0$ at $k = 2, 3, 6, 7, 11, 12,
   15$ — 7 of 16. Second check: the spectrum has $8$ positive and $7$ negative eigenvalues (the Krein
   split), smallest $-2.548915521292$.
2. **Freeness.** Spector's $(-1)^F = \mu(n)$ needs unique factorisation of the "integers"; here
   $\prod_a\lambda_a = \det B_2(167) = -27$ is rational — one exact multiplicative relation — and the
   golden pair supplies a second, $(1/\varphi)(-\varphi) = -1$.
3. **Cardinality.** $\mu$ lives on infinitely many primes; the index set is $H = 15$ eigenvalues at one
   place, giving $2^{15} = 32768$ "squarefree integers".

**Verdict: the identity HOLDS; the Möbius map is NO RELATION FOUND** (a clean negative, three independent
obstructions, each with a second check). Theorem-grade for the identity and for obstructions 1–3;
Chapter 13 §13.6.5's own "no aggregate Möbius signal" is confirmed and given its spectral reason.

**Extra, from the same run.** The **pencil**'s elementary symmetric functions at 167 are *all
nonnegative*: $e = (1, 4, 13, 34, 77, 162, 302, 550, 918, 1546, 2458, \ldots, 65536, 32768)$ with
$e_1 = \sigma_1 = 4$, $e_2 = 13 = N_+$, $e_3 = 34 = \sigma_3$, $e_{30} = 2^{15}$. That observation is
pursued in test (g).

### C(d) — the Borcherds witness against the Kohnen form. Receipt `04_borcherds_witness_vs_kohnen_rungs.sage`

**Hypothesis.** §13.3's 167-only set $\{2,3,7,11,12\}$, read as discriminants in either convention, is
**inert** at 167 — the vacuum cells, the zeros of $g_6$ — and contains no rung; the 163-only $\{15\}$ is
split and is the rung $+1$. Mechanism: "Heegner divisor" (Borcherds, a norm index) and "Heegner
discriminant" (Gross–Zagier, $N$ split) are different notions.

**Numbers.**

| $m$ | $D = -m$ | is a discriminant? | $(D/167)$ | status | $D = -4m$ | $(D/167)$ | status |
|---|---|---|---|---|---|---|---|
| 2 | $-2$ | no | $-1$ | inert (cell) | $-8$ | $-1$ | inert (cell) |
| 3 | $-3$ | yes | $-1$ | inert (cell) | $-12$ | $-1$ | inert (cell) |
| 7 | $-7$ | yes | $-1$ | inert (cell) | $-28$ | $-1$ | inert (cell) |
| 11 | $-11$ | yes | $-1$ | inert (cell) | $-44$ | $-1$ | inert (cell) |
| 12 | $-12$ | yes | $-1$ | inert (cell) | $-48$ | $-1$ | inert (cell) |
| **15** | $-15$ | yes | $\mathbf{+1}$ | **split (Heegner)** | $-60$ | $+1$ | split (Heegner) |

The ten supersingular CM discriminants of §13.1.34 (receipt 174) — $-3, -4, -7, -8, -11, -12, -16, -19,
-24, -27$ — are **10/10 inert**, 0 split, 0 ramified. The complete rung table of receipt 141 is 100% split
at every rung ($0, \pm1, \pm2$, the $\sqrt5$ and $2$ multipliers, and the six torsion discriminants) —
Kohnen's sign condition $c(\lvert D\rvert) = 0$ unless $(D/167) = w_{167} = +1$ confirmed on all 36. Rung
hits from §13.3's set: reading $D = -m$ gives exactly one, $D = -15$ (rung $+1$, the 163-only index);
reading $D = -4m$ gives none. $h(-167) = 11 = \beta_0$ and $(-167/167) = 0$, ramified.

**Verdict: HOLDS, and it is the sharpest thing in this report.** The §13.3 asymmetry is the cell/rung
dichotomy: level 167's principal part is supported on the vacuum's own CM discriminants (where $g_6$
vanishes), level 163's on the one Heegner rung. The "seventh witness" is **not** a rung; it is the cell
set. Computation-grade for the symbols, theorem-grade for Kohnen's sign condition and for Link 5's
inert/split dichotomy, identification-grade for the reading.

### C(e) — §13.4b in the one-equation family. Receipt `05_twin_prime_equation_in_the_one_family.sage`

**Hypothesis.** §13.4b's construction is the **g-2 (Class B)** member of the family: the fugacity
coordinate $u = a$, the **bosonic** sign ($+1$ on $\log\det$), base $b = \alpha/2\pi$, inverse stiffness
$c = \alpha/(288\pi) = (\alpha/2\pi)/N_{B_6}$, with the parity flip acting on the **source** $\delta$
only. Predicted splittings: V1 $+24.2$ ppm, V3 $+0.78$ ppm.

**Numbers** (400 bits, exact spectra):

| variant at 199 | digits | $a_{199}$ | ppm vs $a_e$ |
|---|---|---|---|
| V1 identity | $[-53, 97, 60, 87, 52, 14, -45, 94]$ | $0.0011596802523861237$ | $+24.2065$ |
| V2 global sign | $[53, -97, -60, -87, -52, -14, 45, -94]$ | $0.0011632153292505299$ | $+3072.6006$ |
| **V3 parity $(-1)^k$** | $[-53, -97, 60, -87, 52, -14, -45, -94]$ | $0.0011596530865279785$ | $\mathbf{+0.7806}$ |

with $a_e = 0.0011596521812800000000424362$ against CODATA 2018 $0.00115965218128$ (difference
$4.244\times10^{-23}$). The equation identified: $\mu = 288\pi/\alpha = 123987.25094$ and
$\mu\cdot(\alpha/2\pi) = 144$ **exactly**; $Z_p(a) - H = \operatorname{Tr}[aB(I-aB)^{-1}] = -a P'(a)/P(a)
= 0.0012309469873352376$ (three forms agreeing to $5\times10^{-120}$ and $5\times10^{-123}$); and the
Class-B polynomial $aP'(a) + \mu a P(a) - (144+\delta)P(a) = 9.914\times10^{-119}$.

**The family, as one table:**

| member | level | coordinate | base $b$ | inverse stiffness $c$ | determinant term | $c/b$ |
|---|---|---|---|---|---|---|
| $\alpha$ (Ch6 §6.1 / Ch10 saddle) | 167 | $z = 1/u$ (linear) | $137$ | $1$ | $-\log\det$ (fermionic) | $1/137$ |
| muon mass (Ch7 §7.3.1c) | 263 | $n = \log_\varphi(1/u)$ | $144/13$ | $3/13$ | $-(c/\log\varphi)\log\det$ (Grassmann) | $1/48$ |
| tau mass (Ch7 §7.3.1c) | 349 | $n = \log_\varphi(1/u)$ | $305/18$ | $33/46$ | $-(c/\log\varphi)\log\det$ (Grassmann) | $297/7015$ |
| **g-2 / §13.4b twin** | 197, 199, 263, 349 | $u = a$ (fugacity) | $\alpha/2\pi$ | $\alpha/288\pi$ | $+\log\det$ (bosonic) | $1/144$ |

Depth in bits of the g-2 roots, $x = 1/a = 2^s + 2^{1-s}$: $a_e$ sits at $x = 862.32753$,
$s = 9.7520882$ bits (against $\log_2(2\pi/\alpha) = 9.7499$, the figure THE_PICTURE §9b quotes); the V3
twin at $s = 9.7520871$; V1 at $9.7520533$. Same-$H$ census: $(197,199)$ both 17; $(263,269)$ both 23;
$(263,257)$ 23 vs 22; $(349,347)$ 29 vs 30; $(167,173)$ both 15. Walk-count differences
$\Delta\sigma_k(199\!-\!197) = [3, 1, 27, 17, 203, 199, 1501, 1801]$.

**Verdict: HOLDS.** §13.4b's construction is the bosonic member of the one family, in the fugacity
coordinate, with the reflection acting on the source only. Theorem-grade for the equation identification,
computation-grade for the roots.

### C(f) — the digit reflection. Receipt `06_digit_reflection_vs_quadratic_twist.sage`

**Hypothesis.** The reflection acts on the source; the quadratic twist acts on the spectrum
($a_p \to -a_p$ at the $D$-inert primes, i.e. $B \to -B$ at the place 2). They are different operations;
neither reflected quantity is algebraic of small degree and height.

**Numbers.** $\delta$ and $\delta' = \sum(-1)^kc_k/240^{k+1}$:

| array | digits | $\delta$ | $\delta'$ | $\delta'/\delta$ |
|---|---|---|---|---|
| $\alpha$ | $[1,-2,16,-8,-97,113,35,-26]$ | $+4.133099319359345714\times10^{-3}$ | $+4.202548585152050473\times10^{-3}$ | $+1.016803193058$ |
| muon | $[0,-1,-22,35,9,-85,-53,116]$ | $-1.894198615315556\times10^{-5}$ | $+1.575913838608747\times10^{-5}$ | $-0.831968636164$ |
| tau | $[0,-21,-34,-49,89,-103,-116,86]$ | $-3.670574818441437\times10^{-4}$ | $+3.621387239020034\times10^{-4}$ | $-0.986599488676$ |
| electron g-2 | $[-53,97,60,87,52,14,-45,94]$ | $-2.191449389898888\times10^{-1}$ | $-2.225130469906141\times10^{-1}$ | $+1.015369316838$ |

Fixed points of $z = 137 + \text{shift} + \operatorname{Tr}[S(zI-S)^{-1}]$ at 400 bits:

| case | shift | spectrum | $z^*$ |
|---|---|---|---|
| no digits | $0$ | $B$ | $137.03186702672552044813747760254616$ |
| $\alpha$ digits $\delta$ | $4.133099\times10^{-3}$ | $B$ | $137.03599908399999785001934596267879$ |
| **reflected digits $\delta'$** | $4.202549\times10^{-3}$ | $B$ | $\mathbf{137.03606851575668797684457196181652}$ |
| $\alpha$ digits, spectrum $-B$ | $4.133099\times10^{-3}$ | $-B$ | $136.97758363505157942861111900480289$ |
| reflected digits, spectrum $-B$ | $4.202549\times10^{-3}$ | $-B$ | $136.97765309644149691862512477403402$ |
| no digits, spectrum $-B$ | $0$ | $-B$ | $136.97344981417555362152824756100116$ |

The first two rows reproduce THE_PICTURE §9a's corrected 400-bit values ($137.03186702672552044$ and
$137.03599908399999785$) independently. The reflected saddle sits $6.943175668797685\times10^{-5}$ above
CODATA; $\lvert z_{\text{refl}} - z_{\text{twist}}\rvert = 5.848488\times10^{-2}$, three orders of
magnitude larger than the reflection's own shift. `algdep` at 140 and 360 bits rejects $\delta'$ (as an
irrational), $z'$, $z' - z$ and $z_{\text{twist}}$ at degree 8 — heights run from $\sim10^4$ to
$\sim10^{13}$ with the polynomial changing, the noise floor in every case. $\delta'$ itself is rational:
$23129842792525813/5503765708800000000$. The $\mathbb{Z}/12$ statement is exact:
$\zeta_{12}^{6k} = (-1)^k$ and $\zeta_{12}^{3k} = i^k$.

**What the reflected fixed point is: the number $137.036068515756687977$.** No framework meaning is
attached; any reading would be identification-grade and none is offered.

**Verdict: the reflection is NOT a quadratic twist in disguise — a clean negative,** confirmed two ways:
numerically (the two fixed points differ by $5.85\times10^{-2}$) and structurally (the reflection changes
one constant, the twist changes every one of the 15 resolvent terms). Computation-grade.

### C(g) — extra: the pencil is self-inversive with nonnegative coefficients (the Lee–Yang shape). Receipt `07_pencil_is_self_inversive_lee_yang_shape.sage`

**Hypothesis.** (i) $P(u) = q^Hu^{2H}P(1/(qu))$ exactly, so the pencil is self-inversive about
$\lvert u\rvert = 1/\sqrt q$; (ii) $\det(I + uB + qu^2I)$ has all nonnegative integer coefficients;
(iii) the corpus's Ising object at 167 is a different polynomial with its own zero set.

**Numbers.** The functional equation holds as an identity in $\mathbb{Q}(u)$ and coefficientwise
($c_{2H-k} = q^{H-k}c_k$) at $(p,q) = (167,2), (167,3), (167,5), (167,7), (197,2), (263,2), (349,2)$ —
**7/7**. Two-line proof: $u^2(1 - \lambda/(qu) + q/(qu)^2) = (1 - \lambda u + qu^2)/q$, then take the
product over the $H$ eigenvalues. Coefficient census of $\det(I + uB + qu^2I)$: **all nonnegative, 7/7**,
minimum coefficient $1$ in every case; at $(167,2)$ the vector is

$$1, 4, 13, 34, 77, 162, 302, 550, 918, 1546, 2458, 3969, 6078, 9433, 13760, 20129, 27520, 37732, 48624,$$
$$63504, 78656, 98944, 117504, 140800, 154624, 165888, 157696, 139264, 106496, 65536, 32768$$

with $e_1 = \sigma_1 = 4$, $e_2 = 13 = N_+$, $e_3 = 34 = \sigma_3$, $e_{30} = 2^{15}$; at $q = 3, 5, 7$ the
top coefficients are $3^{15}, 5^{15}, 7^{15}$ and $e_1 = 6, 8, 14$.

The corpus's Ising object, `isingZ_diag` on $J_{167} = (B + B^{\mathsf T})/6$ at $\beta = 1$, computed here
directly from the $2^{15}$ subsets: coefficients $1, 2.7929638047, 5.0530818169, 7.4132918991,
9.8290612846, 11.871932420, 13.374775383, 14.137975129$ and their mirror; palindromic to a relative
$1.4\times10^{-14}$ (the corpus's `isingZ_diag_self_inversive`); all 15 roots on $\lvert z\rvert = 1$ to
$1.06\times10^{-13}$ (the corpus's `lee_yang_at_level_167` + `zeros_on_unit_circle`).

**Verdict: HOLDS.** Theorem-grade for the functional equation (two lines), computation-grade for the
coefficient census and for the Ising roots. The two Lee–Yang-shaped objects at 167 are **different
polynomials**: the Ising one has degree 15, transcendental coefficients, and zeros on $\lvert z\rvert=1$;
the Ihara pencil has degree 30, integer coefficients, and 28 of 30 zeros on $\lvert u\rvert = 1/\sqrt2$
with the two Eisenstein zeros off the circle. Chapter 13 carries neither.

### C(h) — extra: Chapter 13's Ihara cycle statements. Receipt `08_ihara_cycle_statements_audit.sage`

**Hypothesis.** (i) The two non-backtracking sequences agree only at $k = 1$; (ii) the Bass prefactor
exponent at 167 is $15/2$; (iii) the *linear* determinant is a genuine Euler product over prime directed
flip-orbits with nonnegative integer counts.

**Numbers.** Two independent paths per sequence, both agreeing:

| $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|
| $N_{B_k} = \operatorname{Tr}p_k(B)$ | 4 | 20 | 18 | 38 | 60 | 144 | 264 | 446 | 1150 | 1762 |
| Ihara $[t^k]\,t\,d\log\zeta$ | 4 | 5 | 10 | 13 | 24 | 83 | 144 | 173 | 622 | 885 |

(paths: matrix recursion vs $[t^k]\operatorname{Tr}M(t)^{-1}$; log-derivative series vs
$\operatorname{Tr}T_k(B) + (E-V)(1+(-1)^k)$ with the Chebyshev-$T$ matrix recursion — all exact integer
arithmetic.) They agree only at $k = 1$. $\sum_{ij}B_{ij} = 45$, $H = 15$, $r - 1 = 15/2 = (q-1)H/2$, not
an integer. The directed prime-orbit counts from $\pi_d = \frac1d\sum_{e\mid d}\mu(d/e)\operatorname{Tr}
(B^e)$ are $4, 23, 10, 57, 56, 294, 348, 1633, 2380, 10138, 17319, 66881$ — all nonnegative integers — and
$\prod_d(1-t^d)^{-\pi_d} = 1/\det(I - tB)$ to $O(t^{17})$. Applying the same inversion to the pencil with
no prefactor gives $\pi_2 = -7$; with the forced exponent $15/2$ it gives $\pi_2 = 1/2$.

**Verdict: (i) and (ii) confirm the corrections B3 and B4; (iii) HOLDS.** This reproduces receipts
`10_sm/14`, `11_qm/163` and `11_qm/170` independently, from Möbius inversion of $\operatorname{Tr}(B^e)$
rather than from the determinant's logarithm.

### C(i) — extra: §13.1.7c's root-number partition, re-derived without PARI and without $q$-expansions. Receipt `09b_root_number_partition_from_brandt.sage`

**Hypothesis, written before the run.** The golden pair has $a_{167} = -1$ (Fricke $w_{167} = +1$, root
number $\varepsilon = -1$, $L(1) = 0$ at both places) with $L'(1) = 0.81964228357730$ and
$1.11670077306332$; the twelve wild embeddings have $a_{167} = +1$, $\varepsilon = +1$, $L(1) \ne 0$, one
of them near §13.1.7c's $0.8826$; $\det(I - B - B^2) = 0, -319, 142351, 7684864$ at the four levels.

**Two runs, and my own bug in the first.** The first attempt (`09`) built the newform $q$-expansions to 260
coefficients; it does not finish — Sage's algebraic-real arithmetic on the degree-12 orbit overflows the
PARI stack in the last block (the orbit-b third power sum), which is the same failure mode that had to be
removed from receipt 08. `09b` replaces the $q$-expansions entirely: spectral projectors of $B_2(167)$ at
300 bits, $a_p$ read off $B_p(167)$ as $(B_pv)_k/v_k$, $a_n$ by Hecke multiplicativity, and the power sum
from integer traces. Its **first** run mislabelled the eigenvalue of `BrandtModule(167).hecke_matrix(167)`
as $w_{167}$ when it is $a_{167}$ ($U_N$, not the Fricke involution), which inverted $\varepsilon$ on all
fourteen cuspidal modes and would have contradicted the thesis. Caught and corrected before any verdict was
recorded; the convention is fixed against receipt 140's own sentence ("$a_{167} = -1$ … so the
Atkin–Lehner eigenvalue is $w_{167} = +1$ and $\varepsilon(f_6) = -w_{167} = -1$").

**Numbers** (300-bit spectral projectors, residual $\lvert B_2v - \lambda v\rvert < 1.12\times10^{-83}$;
$B_{167}^2 = I$; completed-$L$ sums truncated at $n = 64$, where $e^{-2\pi\cdot 64/\sqrt{167}} = 3\times10^{-14}$):

| mode | $\lambda_2$ | $a_{167}$ | $w_{167}$ | $\varepsilon$ | $L(1)$ or $L'(1)$ |
|---|---|---|---|---|---|
| 2 | $-1.618033988749895 = -\varphi$ | $-1$ | $+1$ | $-1$ | $L(1) = 0$, $L'(1) = 0.819642283577304953$ |
| 8 | $+0.618033988749895 = 1/\varphi$ | $-1$ | $+1$ | $-1$ | $L(1) = 0$, $L'(1) = 1.116700773063323160$ |
| 0 | $-2.548915521291712$ | $+1$ | $-1$ | $+1$ | $L(1) = \mathbf{0.882569529705832134}$ |
| 1, 3–7, 9–13 (ten more wild) | — | $+1$ | $-1$ | $+1$ | $L(1) \in [0.277541164796,\ 2.374337490544]$ |
| 14 | $+3$ | $+1$ | $-1$ | — | Eisenstein (photon) |

The two golden derivatives reproduce receipt 97's PARI values $0.8196422835773049284$ and
$1.116700773063323278$ to 13 places (the residual is the $n = 64$ truncation), and mode 0's
$L(1) = 0.882569529705832$ is §13.1.7c's "$0.8826$" — it is **one** of the twelve wild values, not all
twelve, which range over $[0.2775, 2.3743]$. And $\det(I - B - B^2) = 0$, $-319 = -11\cdot29$,
$142351 = 11\cdot12941$, $7684864 = 2^8\cdot11\cdot2729$ at $167, 197, 263, 349$ — receipt `07/86`'s
values exactly, with the factor $\beta_0 = 11$ at every level away from the vacuum. The orbit-b third
power sum is $\operatorname{Tr}(B^3) - 3^3 + L_3 = 34 - 27 + 4 = 11$, a different construction from the
Eisenstein golden defect $3^2 + 3 - 1 = 11$; recorded as an observation, with no identification attached.

**Verdict: HOLDS**, with the correction that §13.1.7c's single figure "$0.8826$" is one wild embedding's
central value rather than a sector-wide constant (B10 below). Theorem-grade for the Fricke/root-number
relation, computation-grade for the $L$-values.

---

## (D) Proposed insertions, and the §13.8 status update. NOT applied.

### D1 — §13.1.1, appended after line 56 (the exact form of graph-RH)

> **Graph-RH exactly, not to a tolerance (2026-09-07; receipt
> `13_engagements_open_conclusions/sage/02_ramanujan_circle_is_the_critical_line.sage`).** The chain above
> is exact over $\overline{\mathbb{Q}}$, and the verification need not be numerical. Each cuspidal factor
> of the Bass pencil is $1 - \lambda u + qu^2$ with $\lambda$ an algebraic real; Deligne gives
> $\lambda^2 - 8 < 0$, so its two roots are complex conjugates of product $1/q$ and therefore have
> $\lvert u\rvert^2 = 1/q$ **exactly**. At the four framework levels this puts $28/30$, $32/34$, $44/46$
> and $56/58$ roots on the circle, the remaining two at each level being the Eisenstein $u = 1$ and
> $u = 1/q$; the tightest Deligne margin in the tower is $\max\lambda^2/(4q) = 0.978199640808783$ at 349.
> In the depth coordinate $s = \tfrac12 + i\tau$ the fourteen cuspidal modes at 167 sit at
> $\tau_a = \theta_a/\log 2$, the Satake angles over $\log 2$ (Chapter 7 §7.3.1c), with the golden pair at
> $\tau = 1.948375598742486$ and $3.144805759427269$ — the two chemical potentials of $f_6$ at the prime
> $2$. *[theorem for the exact radii; computation for the table]* `view:graph-rh-is-exact-not-numerical`.

### D2 — §13.1.3, appended after line 79 (what the adelic lift needs, itemised)

> **What the lift needs, itemised (2026-09-07; receipt
> `13_engagements_open_conclusions/sage/01_local_euler_factors_and_the_adelic_lift.sage`).** The
> "local-at-each-prime results" are exactly this: at every finite $q \ne 167$ the Brandt matrix $B_q(167)$
> gives the inverse local factor of $\zeta(s)\zeta(s-1)\prod_f L(f,s)$ at $q$, since
> $\operatorname{charpoly}(B_q) = (T - (q+1))\operatorname{charpoly}(T_q\mid S_2(\Gamma_0(167)))$
> (Jacquet–Langlands) and hence
> $\det(I - uB_q + qu^2I) = (1-u)(1-qu)\prod_f(1 - a_f(q)u + qu^2)$ — verified over $\mathbb{Q}[u]$ at
> $q = 2, 3, 5, 7, 11, 13$, and numerically at $u = 2^{-s}$ against the genuine $p = 2$ Euler factors of
> the fourteen $L(f,s)$ and of $\zeta(s)\zeta(s-1)$ to $10^{-37}$ at $s = 2$ and $s = 3$. What the lift
> needs beyond that is four things, none of which a finite determinant supplies: **(i)** the product over
> *all* finite places, **(ii)** the ramified place $q = 167$, where $B_{167}$ is an Atkin–Lehner
> involution ($B_{167}^2 = I$, eigenvalues $\pm1$) and the local factor has degree 1, **(iii)** the
> archimedean factor $\Gamma_{\mathbb{C}}(s)$, and **(iv)** the analytic continuation and functional
> equation of the assembled product, which is where the global zeros live. Deligne locates the zeros of
> each *local* factor; the global statement is a different theorem.
> *[theorem for the factorisation; computation for the numbers]*

### D3 — §13.6.5, appended after line 4305 (the fermionic sign, at the level of symmetric functions)

> **The duality that survives, and the three obstructions (2026-09-07; receipt
> `13_engagements_open_conclusions/sage/03_witten_index_and_the_mobius_question.sage`, extending
> `experiments/sage/cell_action_lepton_audit_opus_1_identities.sage` item 12).** On the level's own
> spectrum the boson/fermion duality is an **identity**: $\det(I - uB) = \sum_k(-1)^ke_ku^k$ (elementary
> symmetric — one quantum per mode, signed) and $1/\det(I - uB) = \sum_kh_ku^k$ (complete homogeneous —
> unrestricted occupation), and their product is $1$; at 167,
> $e = (1, 4, -17, -78, 99, 578, -212, -2066, 10, 3778, 550, -3351, -710, 1113, 324, -27)$ and
> $h = (1, 4, 33, 122, 638, 2234, 9523, 32084, \ldots)$, and the same holds at 197, 263, 349. This is the
> finite-spectrum form of $\zeta(s)\sum\mu(n)n^{-s} = 1$, and it is the sign the lepton action needs: one
> complex Grassmann multiplet gives $-\log\det K$ where a commuting Gaussian gives
> $+\tfrac12\log\det K$ (`cell_action_lepton_audit.md`; Chapter 10's own effective action supplies it at
> the vacuum level with coefficient 1). What does **not** hold is an exact Möbius map, for three
> independent reasons, each checked two ways: the spectrum has $7$ negative eigenvalues so $e_k < 0$ at
> $k = 2,3,6,7,11,12,15$ whereas a positive-fugacity gas has every $e_k > 0$; $\prod_a\lambda_a = \det
> B_2(167) = -27$ is one exact multiplicative relation (and the golden pair gives a second,
> $(1/\varphi)(-\varphi) = -1$), so the "species" do not generate a free semigroup; and the index set is
> finite. So §13.6.5's "no aggregate Möbius signal" has a spectral reason, and the surviving content is
> the symmetric-function identity, not a realisation of $\mu$. *[theorem for the identity and the three
> obstructions; identification for calling either side a gas]*

### D4 — new §13.1.1b, immediately after §13.1.1 (the Lee–Yang shape of graph-RH)

> #### 13.1.1b Graph-RH in Lee–Yang form — the pencil is self-inversive with nonnegative coefficients
>
> **The functional equation of the pencil (2026-09-07; receipt
> `13_engagements_open_conclusions/sage/07_pencil_is_self_inversive_lee_yang_shape.sage`).** The Bass
> pencil obeys, exactly,
> $$\det(I - uB_q + qu^2I) \;=\; q^H u^{2H}\,\det\bigl(I - (qu)^{-1}B_q + q(qu)^{-2}I\bigr),
> \qquad\text{i.e.}\qquad c_{2H-k} \;=\; q^{H-k}\,c_k$$
> on its coefficients — a two-line consequence of $u^2(1 - \lambda/(qu) + q/(qu)^2) =
> (1 - \lambda u + qu^2)/q$ applied factor by factor. It is therefore a **self-inversive** polynomial with
> respect to the circle $\lvert u\rvert = 1/\sqrt q$, verified as a polynomial identity at $(p,q) =
> (167,2), (167,3), (167,5), (167,7), (197,2), (263,2), (349,2)$. Self-inversivity by itself does **not**
> put the zeros on the circle — it forces them into pairs $u \leftrightarrow 1/(q\bar u)$ symmetric about
> it, and the Eisenstein factor is exactly such a pair *off* the circle, $u = 1/q$ strictly inside and
> $u = 1$ strictly outside. What puts the rest on the circle is the second ingredient, in the corpus's own
> form (`ClassicalRH/LeeYang/Proof.lean`: `no_zeros_outside_of_no_zeros_inside`, `zeros_on_unit_circle`):
> *self-inversive plus no zeros strictly inside implies every zero on the circle*. Here "no zeros inside"
> for the cuspidal block is Deligne's bound, factor by factor. So graph-RH at 167 has the exact shape of a
> Lee–Yang theorem — a partition function's zeros pinned to a circle by an inversion symmetry plus a
> one-sided exclusion — with Deligne in the role Lee–Yang's ferromagnetic couplings play in the Ising case.
> And the coefficients are not merely real:
> $\det(I + uB_q + qu^2I)$ has **all nonnegative integer** coefficients at every level and every $q$
> tested, beginning $1, \sigma_1, N_+, \sigma_3, \ldots$ at $(167,2)$ — $1, 4, 13, 34, 77, 162, \ldots$ —
> and ending at $q^H$.
>
> **Two Lee–Yang objects at 167, and they are different.** The vendored corpus already carries one:
> `ClassicalRH/LeeYang/Brandt167.lean` builds the symmetric ferromagnetic coupling
> $J_{167} = (B + B^{\mathsf T})/6$ and proves `lee_yang_at_level_167` and
> `isingZ_diag_self_inversive`, so the Ising partition function's 15 zeros lie on $\lvert z\rvert = 1$
> (recomputed here directly from the $2^{15}$ subsets at $\beta = 1$: palindromic to $1.4\times10^{-14}$,
> all radii $1$ to $1.1\times10^{-13}$). The Ihara pencil is a *different* polynomial at the same level —
> degree 30, integer coefficients, circle of radius $1/\sqrt q$ — and it is the one that carries graph-RH.
> The distinction matters for the RH tree: `RHClose/LeeYangDoor.lean`'s weighted door puts the primon gas
> on the Ising side ($\omega_p = \log p$, fugacities $p^{1/2-s}$); the pencil side is where Deligne acts.
> *[theorem for the functional equation and for the corpus's Lee–Yang statement; computation for the
> coefficient census and the Ising roots; identification for reading the two as one picture]*
> `view:graph-rh-is-lee-yang-on-the-pencil`.

### D5 — §13.4b.3, appended after line 4008 (the family placement)

> **Which equation this is (2026-09-07; receipt
> `13_engagements_open_conclusions/sage/05_twin_prime_equation_in_the_one_family.sage`).** The Banach
> iteration used above is the **g-2 (Class B)** member of the single family that Chapter 7 §7.3.1c,
> Chapter 6 §6.1 and Chapter 10 §10.1.1b now share. Written in the form $\text{coordinate} = b + c\,\delta
> + c\,[Z_p - H]$ it has coordinate $u = a$ (the anomaly *is* the fugacity of the linear determinant), base
> $b = \alpha/2\pi$, inverse stiffness $c = \alpha/(288\pi) = (\alpha/2\pi)/N_{B_6}$, and the **bosonic**
> sign $+\log\det(I - aB)$ where the lepton mass equation carries the Grassmann $-(c/\log\varphi)\log\det$;
> equivalently $aP'(a) + \mu aP(a) - (144+\delta)P(a) = 0$ with $\mu = 288\pi/\alpha$ and
> $\mu\cdot(\alpha/2\pi) = 144$ exactly (verified to $10^{-119}$ at the electron root). The parity
> transform $c_k \to (-1)^kc_k$ acts on the **source** $\delta$ alone; the coordinate, the coefficient and
> the sign are untouched, which is why a single-rule digit change can move the root by sub-ppm without
> disturbing anything else. In the depth coordinate the electron's g-2 root sits at $x = 1/a = 862.32753$,
> $s = 9.7520882$ bits — beside $\log_2(2\pi/\alpha) = 9.7500$ — while $\alpha$ itself sits at
> $s_\alpha = 7.0983$ and the muon and tau masses at $7.6919$ and $11.7637$. *[theorem for the equation
> identification; computation for the numbers]*

### D6 — §13.8, the collected open problems: the exact status update, verbatim

Replace nothing; append the following block at the end of §13.8, before "Each is named with an `open:`
label…" (ch13:4744). Items marked **REOPENED**, **NEW**, **SHARPENED**, **CORRECTED**, **CLOSED**. The
`open:` labels below are *proposed* names for the new items; the existing labels
(`open:borcherds-heegner-formal-witness`, `open:nested-cpt-forcing`, `open:maass-spectrum-cover`) are
quoted as they stand in the chapter.

> **Status update, 2026-09-07 (the chemical-potential / heights / lepton-Banach thread of 2026-09-06, and
> the six chapter reports; receipts `13_engagements_open_conclusions/sage/01`–`09`).**
>
> - **REOPENED — the adelic lift.** The entry above marking it *CLOSED (§13.1.19, §13.1.20)* is withdrawn.
>   §13.1.19's supporting sentence — "GRH for $L(s,\chi_5)$ is in Deligne's territory … so the factor
>   $L(s,\chi_5)$ of the Dedekind zeta is on the critical line (proven)" — conflates the degree-1 Dirichlet
>   $L$-function of the quadratic character mod 5 with the degree-2 $L$-function of the golden newform
>   whose *coefficient* field is $\mathbb{Q}(\sqrt5)$, and reads Deligne's bound on Fourier coefficients as
>   a statement about global zeros. What is proved is **local RH at every place**: the pencil
>   $\det(I - uB_q(167) + qu^2I)$ is exactly the inverse local factor of
>   $\zeta(s)\zeta(s-1)\prod_fL(f,s)$ at $q$ (verified over $\mathbb{Q}[u]$ at $q = 2,3,5,7,11,13$;
>   numerically at $u = 2^{-s}$ to $10^{-37}$). What the lift still needs is itemised in §13.1.3: all
>   finite places, the ramified place 167, the archimedean factor, and the continuation. `open:adelic-lift`.
> - **CLOSED — Chapter 10's `gamma-eff-122`.** The constant 122 in
>   $\Gamma_{\text{eff}}(z) = -z + \log\det(zI - B) + 122\log z$ is forced: the saddle condition, multiplied
>   by $z$, is $z = (122 + H) + \operatorname{Tr}[B(zI-B)^{-1}] = 137 + \operatorname{Tr}[B(zI-B)^{-1}]$,
>   the $\alpha$ Banach equation, so $122 = 137 - H(167)$ is the $H\log x$ subtraction
>   (`CONNECT_CH10_OPUS_2026-09-06.md` B2, C1, C4; receipts `10_sm_lagrangian/sage/11`, `16`). Recorded
>   here because §13.1.25 and §13.7.3 both quote $\Gamma_{\text{eff}}$ with its 122.
> - **SHARPENED — the BSD ratio of the golden surface.** With $\lvert A_f(\mathbb{Q})_{\mathrm{tors}}\rvert
>   = 1$ proved in Sage, the cuspidal subgroup trivial, and $c_{167} = 1$ with bounds $(1,1)$, the ratio
>   $L'(f_6^{\sigma_1},1)L'(f_6^{\sigma_2},1)/\operatorname{Reg}$ reduces to
>   $\Omega_{A_f}\lvert\text{Ш}\rvert/[\mathbb{Z}[\varphi]P : \mathbb{Z}[\varphi]y_K]^2$ — two unknowns
>   instead of five (thread check B4; receipts `11_qm_brandt_arithmetic/sage/140`, `143`).
>   `open:af-real-period`.
> - **NEW — the $A_f$ height normalisation factor.** On elliptic curves the Gross–Zagier constant is
>   $\kappa = \deg\varphi/2$ (36 of 38 rows, modular degrees 2, 4, 6, 8, 10, 28); the choice-free quantity
>   at 167 is the theta-height in $J_0(167)$ of the $f_6$-isotypic Heegner class, exactly half receipt
>   104's numbers ($h_1 = 0.088447724905$, $h_2 = 0.070563847253$, $\operatorname{Reg}_J = 0.031206058750$,
>   ratio $29.330687961147$). The transport factor for a surface with a non-principal induced polarisation
>   is **unverified**; every ratio, rung, parity and $\varphi^{\pm2}$ is untouched (thread check F;
>   receipts `145`, `146`). `open:af-height-normalisation`.
> - **NEW — the electron's rung on the 167 ladder.** The ladder's zero is fixed by $m_e$ and the Heegner
>   rung by arithmetic; no receipt connects them, and the crossing rung $-0.11735672$ of the two
>   place-ladders has no particle (Chapter 7 §7.3.1b Link 12(i)). `open:electron-rung`.
> - **NEW — which Ricci normalisation the physics selects.** The lepton note's tangent is the row-normalised,
>   Ward-preserving variant; Chapter 4 §4.6.7's flow normalises the total edge weight, and the two differ by
>   $\operatorname{diag}(\text{local}_i - \bar\kappa_w)B$ exactly, giving $d\log m/d\rho$ larger by
>   $35.16\times$ (muon) and $4.18\times$ (tau) (receipts `04_substrate/sage/61`,
>   `11_qm_brandt_arithmetic/sage/165`). `open:ricci-normalisation-choice`.
> - **CORRECTED — the Euler-product-over-cycles reading.** It holds for the **directed** linear determinant:
>   $1/\det(I - uB) = \prod_d(1-u^d)^{-\pi_d}$ with $\pi_d = 4, 23, 10, 57, 56, 294, 348, \ldots$ all
>   nonnegative integers, at all four levels (Bowen–Lanford; receipt
>   `11_qm_brandt_arithmetic/sage/170`, reproduced in `13_engagements/sage/08`). It does **not** hold for the
>   undirected non-backtracking pencil at 167, where the forced prefactor exponent is $15/2$ and Möbius
>   inversion without it gives $\pi_2 = -7$ (receipt `11_qm_brandt_arithmetic/sage/163`, with a Petersen
>   control). The two non-backtracking sequences $\operatorname{Tr}p_k(B)$ and $[t^k]t\,d\log\zeta$ agree
>   only at $k = 1$; §13.1.7, §13.1.25 and §13.7.3 quote the first family, which is the correct one for the
>   Lagrangian. `open:` none — this is a correction, not an open item.
> - **SHARPENED — the Borcherds–Heegner seventh witness (§13.3).** Its 167-only index set
>   $\{2,3,7,11,12\}$ is, read as discriminants, **inert at 167** — the vacuum cells, the zeros of the
>   Kohnen form $g_6$ — and four of the five are literally the CM discriminants of the supersingular locus
>   in §13.1.34; the 163-only index $15$ is **split**, and $D = -15$ is the rung $+1$ of the golden ladder.
>   The open item is unchanged in kind (promote the asymmetry to a formal seventh condition of
>   Theorem 1.6.L) but is now a statement about the cell/rung dichotomy.
>   `open:borcherds-heegner-formal-witness`.
> - **NEW — the microscopic origin of the Grassmann sector.** The lepton closure has an exact one-loop
>   auxiliary-fermion representation (one complex multiplet, kernel $K = I - uB$, stiffness
>   $\log\varphi/c$), and Chapter 10's own effective action supplies the sign at the vacuum level with
>   coefficient 1; what remains is the hopping law $u = \varphi^{-n}$, the level-dependent stiffness, and
>   the harmonic tree (`cell_action_lepton_audit.md`, both addenda). `open:grassmann-sector-origin`.
> - **Clean negatives recorded so they are not re-tried.** The digit reflection $c_k \to (-1)^kc_k$ is not
>   the quadratic twist $B \to -B$ (fixed points $137.036068515757$ versus $136.977583635052$; receipt
>   `13_engagements/sage/06`). There is no exact Möbius map on the level's spectrum — negative $e_k$,
>   $\det B = -27$, finite index set (receipt `13_engagements/sage/03`). No algebraic relation of degree
>   $\le 8$ and height $\le 10^4$ holds for the reflected saddle, the reflected digit sum, or the twisted
>   saddle.

**Verdict counts.** Nine tests run, of which the mandate named six: (a) HOLDS, (b) HOLDS, (c) identity
HOLDS / Möbius map NO RELATION FOUND, (d) HOLDS, (e) HOLDS, (f) clean negative (the reflection is not the
twist), plus three extras: (g) HOLDS (new), (h) HOLDS and confirms two corrections, (i) HOLDS with one
correction. **Corrections proposed: ten (B1–B10)**, of which one reopens a §13.8 entry (B1), two are
mathematical errors (B1, B9), four are precision/attribution (B2, B3, B4, B10), two are notation or
wording (B5, B6), one is completeness (B7). **Clean negatives recorded: three** — no Möbius map on the
level's spectrum, the digit reflection is not the quadratic twist, and no algebraic relation of degree
$\le 8$ and height $\le 10^4$ for the reflected saddle or the twisted saddle. **One error of my own,
caught and recorded:** the first `09b` run inverted $\varepsilon$ by reading the level-prime Brandt
eigenvalue as $w_{167}$ rather than $a_{167}$; corrected against receipt 140 before any verdict was
written down.

---

## (E) The single strongest connection

**Receipt `13_engagements_open_conclusions/sage/04_borcherds_witness_vs_kohnen_rungs.sage` — §13.3's
Borcherds–Heegner seventh witness IS the cell/rung dichotomy of Chapter 7 §7.3.1b Links 5 and 10.**

Chapter 13 §13.3 has stood since `fresh_start/76` as a five-integers-versus-one curiosity: the level-167
Borcherds products carry framework-named indices $\{2, 3, 7, 11, 12\} = \{\sigma_1^{(b)}, n_c, b, \beta_0,
Z_A\}$ in their principal parts, the level-163 ones carry $\{15\} = \{H(167)\}$, and the asymmetry was
recorded as a witness without a mechanism. Tonight's thread supplies the mechanism exactly, and it is the
dichotomy the whole mass sector runs on:

$$(D/167) = -1 \;\Longleftrightarrow\; \text{vacuum cell} \;\Longleftrightarrow\; c(\lvert D\rvert) = 0
\quad\text{versus}\quad (D/167) = +1 \;\Longleftrightarrow\; \text{Heegner} \;\Longleftrightarrow\;
c(\lvert D\rvert) = \varphi^k.$$

All five 167-only indices are inert at 167 in both index conventions ($D = -m$ and $D = -4m$), so by
Deuring they are discriminants of CM curves reducing to the supersingular locus. In the convention
$D = -m$, four of the five — $-3, -7, -11, -12$ — are *literally* in §13.1.34's own ten-element CM list
(receipt 174), and the fifth, $m = 2$, is $-8$ in that list.
By Kohnen's sign condition with $w_{167}(f_6) = +1$ these are exactly the discriminants where the
weight-$3/2$ form $g_6$ **vanishes**. The single 163-only index, $15$, is split at 167, and $D = -15$ is
the **rung $+1$** of the golden ladder: $c(15) = -\varphi$ in receipt 110, $y_{K_{-15}} = \varphi\,
y_{K_{-20}}$ in receipt 109, $\sqrt{\lvert D\rvert}L$ ratios $(1/\varphi^2, \varphi^2)$ in receipt 137 (5).

So §13.3's asymmetry reads: *the level-167 Borcherds product's principal part is supported on the vacuum's
own CM discriminants — the twists that keep the central zero — while the level-163 one is supported on a
Heegner rung, a twist that lifts it.* The 5-vs-1 count is the count of framework-named cells against
framework-named rungs at the two levels, and the "framework integers" $\{2,3,7,11,12\}$ appear because
they *are* the vacuum's CM discriminants, not because a dense vocabulary happened to cover them —
§13.6.3's anti-vocabulary-density discipline is satisfied here by an exact arithmetic reason.

Tiering, kept strictly: the Kronecker symbols and the census are **computation-grade** (receipt 04);
Kohnen's sign condition, Deuring's lifting, and the inert/split dichotomy of Link 5 are **theorem-grade**;
the sentence "the seventh witness is the cell set, not a rung" is **theorem-grade given the index
convention**, and any reading of *why* Borcherds' principal part lands on the cells rather than the
rungs is **identification-grade** and is not asserted here. What this closes is a mechanism gap, not an
open problem: §13.3's Open Problem `open:borcherds-heegner-formal-witness` (promote the asymmetry to a
formal seventh condition of Theorem 1.6.L) stays open, but it is now a question about the cell/rung
dichotomy, which the thread has in hand at 36 discriminants below 200 and 767 below 5000.

**The one limit of this finding, stated plainly.** I take §13.3's index sets — $\{2,3,7,11,12\}$ at 167,
$\{15\}$ at 163 — as given; they come from `scratch/ch13_engagements/from_fresh_start.md` / `fresh_start/76`,
which I did not read and did not recompute, and rebuilding the Borcherds principal parts at both lattices
is not something this dispatch attempted. What receipt 04 establishes is what those integers **are**
arithmetically at 167: five inert discriminants (vacuum cells, $g_6$-zeros) against one split one (the
rung $+1$). If the index sets are ever recomputed and change, the arithmetic reading changes with them;
the Kronecker symbols themselves are exact and will not.

---

## Receipts written by this dispatch

All in `13_engagements_open_conclusions/sage/`, outputs in `sage/_out/` (`.txt` + `.json`).

| receipt | contents |
|---|---|
| `01_local_euler_factors_and_the_adelic_lift.sage` | charpoly split and pencil factorisation at $q = 2,3,5,7,11,13$; the linear determinant; the numerical $p=2$ Euler-factor check at $s = 2,3$; the four levels; the ramified place |
| `02_ramanujan_circle_is_the_critical_line.sage` | exact radii from $\lambda^2 - 8 < 0$; the fourteen $\tau_a$ and $\theta_a$ at 167; four levels; the $z$-image of the circle |
| `03_witten_index_and_the_mobius_question.sage` | $e_k$, $h_k$ and their product at four levels; the Krein sign census; the three obstructions to a Möbius map; the pencil's positive $e_k$ |
| `04_borcherds_witness_vs_kohnen_rungs.sage` | §13.3's index set in two conventions; the ten CM discriminants; the complete rung table with $(D/167)$; Kohnen's sign condition; the two senses of "Heegner" |
| `05_twin_prime_equation_in_the_one_family.sage` | $a_e$ and the three digit variants at 199; the Class-B polynomial identity; the four-member family table; the depth in bits; the same-$H$ census |
| `06_digit_reflection_vs_quadratic_twist.sage` | $\delta$ and $\delta'$ for four digit arrays; six $\alpha$-type fixed points at 400 bits; the $\mathbb{Z}/12$ character check; `algdep` verdicts |
| `07_pencil_is_self_inversive_lee_yang_shape.sage` | the pencil's functional equation at seven $(p,q)$; the nonnegative-coefficient census; the corpus Ising object at 167 recomputed from $2^{15}$ subsets |
| `08_ihara_cycle_statements_audit.sage` | the two non-backtracking sequences, two paths each; the prefactor exponent $15/2$; the directed prime-orbit Euler product; the pencil's $\pi_2 = -7$ |
| `09_root_number_partition_and_golden_defect.sage` | first attempt at the Fricke partition and the $L$-values from the newform $q$-expansions; **it does not run to completion** — Sage's algebraic-real arithmetic on the degree-12 orbit overflows the PARI stack in its last block. Kept for the record; superseded by `09b`. |
| `09b_root_number_partition_from_brandt.sage` | the same computation with no $q$-expansions and no PARI: spectral projectors of $B_2(167)$ at 300 bits, $a_p$ from $B_p(167)$, $a_n$ by multiplicativity, $w_{167}$ from the Atkin–Lehner involution, then $L(f^\sigma,1)$ and $L'(f_6^\sigma,1)$ from the completed functional equation; the golden defect and $\det(I - B - B^2)$ from integer traces |
