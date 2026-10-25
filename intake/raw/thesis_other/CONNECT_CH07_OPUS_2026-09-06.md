# Chapter 7 × the chemical-potential / Banach-gas thread (2026-09-06)

Agent: Opus, Chapter 7 (`07_mass_spectrum/chapter.md`). Nothing edited, nothing committed, nothing under
`16_riemann_hypothesis/` touched. New receipts: `07_mass_spectrum/sage/85–89` with outputs in
`07_mass_spectrum/sage/_out/`.

---

## (0) What I read, in full, with line ranges

**The thread**

| source | range | note |
|---|---|---|
| `07_mass_spectrum/chapter.md` §7.3.1 | 779–1008 | golden ladder, arithmetic home, Heegner rungs, GKZ |
| `07_mass_spectrum/chapter.md` §7.3.1b | 1009–1232 | Links 1–14 (Link 3b, 13, 14 are today's) |
| `07_mass_spectrum/chapter.md` §7.3.1c | 1233–1390 | today's Banach-in-gas-variables subsection |
| `04_substrate/chapter.md` §4.5.2d | 4531–4818 | two-shell states, [111] Gibbs odds, today's chemical-potential paragraph at 4736–4780 |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | whole (7197 B) | the note |
| `cell_action_lepton_audit.md` | whole (12329 B) | the audit |
| `02_background_sm_precision/chapter.md` | 911–929, 930–969, 970–1042 | chemical potentials / conformal primon gas / two routes meet |
| `11_qm_brandt_arithmetic/sage/_out/137_chemical_potentials_and_heights.txt` | whole | blocks (1)–(5) |
| `11_qm_brandt_arithmetic/sage/_out/137a_twisted_root_numbers.txt` | whole | both embeddings, 15 discriminants |
| `07_mass_spectrum/sage/_out/77_banach_variable_is_the_hecke_temperature.txt` | whole | the temperature coordinate |
| `experiments/sage/_out/cell_action_lepton_audit_check.txt` | whole | six blocks |
| `experiments/sage/_out/lepton_banach_chemical_ricci.json` | `rows` (both) + `scope`, `all_checks_passed` | 119 checks pass |

**Chapter 7 read whole, 4718 lines**, in these passes: 1–200, 200–420, 420–640, 640–780, 779–1010,
1009–1233, 1233–1400, 1397–1625, 1625–1900, 1900–2175, 2175–2500, 2500–2830, 2830–3110, 3110–3410,
3410–3820, 3820–4170, 4170–4500, 4500–4718. Section index logged from `grep -n "^#\{1,3\} "`.

**Corpus searched before writing any script** (the rebuild rule): `07_mass_spectrum/sage/*.sage` (77 scripts),
`experiments/sage/**`, `11_qm_brandt_arithmetic/sage/**`. The receipts I stand on and extend, named:

- `07_mass_spectrum/sage/09_lepton_g2.sage` — the Class-B polynomial, the digit arrays, the degree ladder.
- `07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage` — `x = 2^s + 2^{1-s}`, the occupation identity.
- `07_mass_spectrum/sage/07_lepton_tower.sage` — the depths, Koide `K`, `kappa = 1/486`.
- `07_mass_spectrum/sage/76_golden_structure_icosian_unit.sage` — the orbit-a factor and exact `Q(sqrt5)` work.
- `07_mass_spectrum/sage/35_B3_inter_plane_quarks.sage`, `36_compression_ladder_all_q.sage` — the `T_q` census.
- `experiments/sage/lepton_banach_chemical_ricci.sage` — the roots `n*` and the 119 checks.
- `11_qm_brandt_arithmetic/sage/137_chemical_potentials_and_heights.sage`, `137a` — the Satake angles, the twists.

---

## (A) The map — every place in Chapter 7 outside §7.3.1–7.3.1c that the thread touches

| # | file:line | quoted sentence (abridged) | relation | why (one sentence) |
|---|---|---|---|---|
| A1 | `07_mass_spectrum/chapter.md:1774–1790` | "**Class B (lepton $g$-2)** iterates $a_\ell$ *directly* … $q P_p'(q) + \mu q P_p(q) - (144 + \delta_{\ell,g2}) P_p(q) = 0$" | **EXTENDS** | the variable `q` here **is** §7.3.1c's fugacity `u` — `Z_p(q) = H - qP'/P` is the same resolvent — so the g-2 root has a temperature `s`, a `t = 2^{-s}`, an `r = sqrt2 t` and a Ward factor `1 - 3q`, all computed in receipt 85. |
| A2 | `:1766–1773` | "**Class A (lepton masses)** iterates the *exponent* … the fixed point is **transcendental**" | **ALREADY STATED + EXTENDS** | §7.3.1c is the Class-A equation; receipt 85 adds that the two classes differ by the **statistics of the determinant** (Class A `-log det` = Grassmann, Class B `+log det` = complex boson). |
| A3 | `:1863–1878` | "The partition function $Z_p(q)$ … has an immediate physical reading as a **conformal primon gas** … writing $q = e^{-s}$ and $\log\lambda_i$ as oscillator frequencies" | **CONTRADICTS** | the frequency dictionary here is incompatible with §7.3.1c's (frequency `log 2` for every mode, `lambda = 2 sqrt2 cos theta` a Satake datum) and is ill-defined for the negative eigenvalues; see B1. |
| A4 | `:1871–1873` | "find the $q$ at which the level-$p$ primon-gas partition function crosses $\mu q - (H(p) - 144 - \delta_{\ell,g2})$" | **CONTRADICTS** | sign slip: the crossing line is `mu q - (144 + delta - H(p))`; verified numerically in receipt 85 (`17.0012` vs `270.6`); see B2. |
| A5 | `:1880` | "$\alpha$ and $\alpha_s$ are two fixed points of the same primon gas at two different Hecke frequencies — $\alpha$ at $T_2$, $\alpha_s$ at $T_3$ … Perron eigenvalue $q+1$ and a cuspidal band bounded by $2\sqrt q$" | **CONSISTENT + EXTENDS** | receipt 88 shows §7.3.1c's change of variable is exact at every `q`, with `x = q^s + q^{1-s}`, minimum `2 sqrt q` at `s = 1/2` and `x = q+1` at `s = 1`; Perron `q+1` and in-band `14/15` confirmed at `q = 2,3,5,7,11,13`. |
| A6 | `:1669`, `:1793`, `:1832` | "The universal Schwinger coupling $\mu = 288\pi/\alpha$" | **EXTENDS** | `mu * (alpha/2pi) = 144` **exactly**, so the Schwinger fugacity is the point where the linear source balances the cavity, and `F(alpha/2pi) = q P'(q) - delta_l P(q)` exactly (receipt 85). |
| A7 | `:1683` | "test script `sage/09_lepton_g2.sage`" | **ERROR IN THE RECEIPT** | that script codes `mu = 288*pi/alpha_inv`, i.e. `288 pi alpha = 6.6025`, not `288 pi / alpha = 123987.25`; see B3. |
| A8 | `:1451–1456` | "all 14 cuspidal Hashimoto eigenvalues … lie exactly on the Ramanujan circle $\lvert\mu\rvert=\sqrt q=\sqrt2$ (the 28 poles of $\det(I - Bu + 2u^2 I)$ on $\lvert u\rvert = 1/\sqrt2$)" | **CONSISTENT (with a notation collision)** | that `u` is §7.3.1c's `t = 2^{-s}`; `|t| = 2^{-1/2}` is `Re s = 1/2`, so the Koide `sqrt2 = sqrt q` and the Deligne edge `x(1/2) = 2 sqrt q` are the same `q = 2` datum; see B4. |
| A9 | `:1436–1450` | "the three computed lepton pole masses satisfy the **Koide relation** … $K = 2/3$ to $9\times10^{-6}$ **as an output**" | **CONSISTENT** | receipt 87: `K = 0.666660511465521990308`, absolute gap `-6.1552e-6`, relative `9.233e-6` — the chapter's `9e-6` is the *relative* deviation; no exact temperature statement exists (test (c)). |
| A10 | `:463–468` | "$Q_b'(1)/Q_b(1) = 54/(-47)$ is the **orbit-b matter density of states at unit energy**" | **EXTENDS** | receipt 86 (4b): `cp'(1)/cp(1) = -1/2 + 3 + (-54/47) = 127/94` exactly, so the proton's phase-lock ratio is the **orbit-b share of the level-167 gas occupation at the electron-anchor temperature** `x = 1`, `s = 1/2 + 1.744838 i`. |
| A11 | `:4588–4605` | "$\operatorname{Tr}(k_u^*k_u + k_d^*k_d) \leftrightarrow Q_b'(1) = 54$; $\operatorname{Tr}(k_\nu^*k_\nu + k_e^*k_e) \leftrightarrow Q_a'(1) = 3 = n_c$" | **EXTENDS** | the Yukawa-bridge numbers are the **sector split of one gas occupation** at `x = 1` (Eisenstein `-1/2`, orbit-a `+3`, orbit-b `-54/47`), not two unrelated evaluations. |
| A12 | `:4113–4126` | "The partition function $Z(\alpha)$ at the saddle $\beta^*=137$ converges to $H(p)$ … resolvent 0.015, 0.009, 0.009, 0.032, 0.010, 0.018, 0.027" | **EXTENDS** | receipt 88 (6) reproduces every entry: this table is the same gas at fugacity `u = alpha`, i.e. temperature `s_2 = 7.0982574503808336113`. |
| A13 | `:548–566` | "the nine class-number-1 imaginary-quadratic discriminants … **6 of the 9 singular moduli $j(\tau_d) \bmod 167$ land on the framework's level-167 supersingular list** — a $7.3\sigma$ signal above the vocabulary-density baseline. The six that land are the 'inert' discriminants … the three that miss are the 'split' ones" | **EXTENDS (promotes to theorem)** | receipt 86 (7): the split is exactly `(D/167)`; by Link 5 (Deuring) the inert ones are cells and by Link 10 (Kohnen) `c(|D|) = 0` there — so the "7.3σ" is a theorem, and the three misses are ladder rungs (`-43` rung `-1`, `-67` rung `+2`, `-163` multiplier `2`). |
| A14 | `:249`, `:256` | "$f_\mu = [1,-1,-22,35,9,-85,-53,116]$", "$f_\tau = [37,53,3,-49,89,-103,-116,86]$" | **EXTENDS** | receipt 89: §7.3.1c's mass digits are exactly `c_k = f_k + [a X(1+X)^k]_k` — muon `a=-1,k=0`; tau `a=-37,k=2` — and `sum c = g(1)` (`-1`, `-148`), so today's digit arrays are the §7.2.7 frustration arrays plus the backbone mode term. |
| A15 | `:2493–2530` | "the four forces are four Banach fixed points of one primon gas at Hecke frequencies $q\in\{2,3,5,7\}$ … the in-plane edge count grows" | **CONSISTENT + EXTENDS** | receipt 88 (1)–(3): the change of variable, the temperature, the occupation and the Deligne band all carry over verbatim to every `q`; the in-plane/between-plane census has no temperature reading (test (b), negative part). |
| A16 | `:3117–3175` | "The Eisenstein eigenvalue of $\Delta L$ is **exactly zero** at every Hecke transition … every cuspidal eigenvalue … is **nonzero**" | **CONSISTENT** | the same dichotomy the audit's Ward factor carries: `K v = (1-3u) v` on the constant mode, `1 - lambda t + 2t^2` on the cuspidal ones. |
| A17 | `:2888–2896` | "the Ihara substitution $u = q^{-s}$ mapping $\lvert u\rvert = 1/\sqrt q$ to $\operatorname{Re}(s) = 1/2$" | **CONSISTENT (notation collision)** | this `u` is §7.3.1c's `t`; §7.3.1c's `u` is `t/(1+2t^2)`; §7.7.1h2's `t` is a heat-kernel time — three different objects under two letters; see B4. |
| A18 | `:2033–2044` | "$\alpha_s = 1/\sqrt{\operatorname{Tr}(B_3^2)} = 1/\sqrt{72}$" | **CONSISTENT** | receipt 88 (3) recomputes `Tr(B_q^2) = 50, 72, 136, 192, 298, 386` at `q = 2,3,5,7,11,13`; `192` at `q=7` is §7.7.1k0f's `Tr(B_7^2)`. |
| A19 | `:1502–1520` | "$7 + 11 + 37 + 47 = 102 = \beta_1$ … $\beta_0 = 11$ (QCD running, gives the Higgs condensate)" | **EXTENDS** | receipt 86 (6): the golden-closure norm `det(I - B - B^2) = (-1)^H prod (lambda^2 + lambda - 1)` is divisible by `Q_a(3) = 11 = beta_0` at **every** level (74/74 primes) because the Eisenstein eigenvalue is `3` — the matter prime is the photon's own golden-closure defect. |
| A20 | `:1657–1671`, `:1893–1912` | "polynomials of **forced degree $H(p)+1$**"; "$\Delta\deg = \{0,2,8,14\}$" | **CONSISTENT + EXTENDS** | the `+1` is the linear source `mu q` in the action `A(q)` of receipt 85 (not a "Fock-space dimension"); the `H(p)` modes are the gas modes; see B5. |
| A21 | `:1928–1962` | "**doubly Gross-Zagier** — the rational orbit $E_{197}$ and the quintic orbit $A_1^{(5)}$ both have $w_{197} = +1$, hence two independent central $L$-vanishings" | **CONSISTENT** | the same root-number mechanism as Link 14 (`epsilon = chi_D(-N) epsilon(f)`), one level down; the electron's stability and the vacuum's cells are two readings of one sign condition. |
| A22 | `:2373–2400` | "$\operatorname{sv}(B\vert_{R\to B}) = \{\varphi, \sqrt2, 1/\varphi, 0\}$ … the $\sqrt2 = \sqrt q$ is the Deligne-Ramanujan critical amplitude" | **CONSISTENT** | `sqrt2 = sqrt q` is the Ramanujan radius `|t|` at `Re s = 1/2`; the golden pair are the units whose determinant vanishing is the §7.3.1 closure (receipt 86). |
| A23 | `:4070–4130` | "the gap floor $(\sqrt q - 1)^2$ is **level-independent**"; "All cuspidal eigenvalues within the Ramanujan bound $2\sqrt q$ at every $p$" | **CONSISTENT** | in the temperature coordinate this is the statement that every cuspidal mode has `Re s = 1/2` and only the Perron mode has `s = 1`; receipt 88 (3) confirms `14/15` in band at every `q`. |
| A24 | `:4430–4450` | "$11 + 10 + 13 + 14 = 48 = \lvert\Phi(F_4)\rvert$" (the class-number tower chord) | **CONSISTENT** | unaffected by the thread; recorded because §7.3.1b Link 2 uses the same class numbers at the coefficient-field level. |
| A25 | `:616–624` | "**Every hadron backbone divides by the cavity 144**" | **CONSISTENT** | `144` re-enters the thread as the constant term of the Class-B action `A(q)`; `mu (alpha/2pi) = 144` exactly (receipt 85). |
| A26 | `:1621–1653` (§7.4) | "$263 \equiv 167 \equiv -1 \pmod{12}$ … maximum Dirac chiral structure" | **CONSISTENT** | the `Z/12` here is the same `Z_A = 12` whose characters are the digit rows of Ch6 §6.4.6 and whose unit `cot(pi/12)` is Ch4 §4.5.2d's Gibbs bias; no numerical interaction with the gas variables. |

---

## (B) Contradictions and errors, each with the exact corrected sentence

**B1 — §7.5.5, line 1865–1867: the primon-gas dictionary is the wrong one and is ill-defined.**
Current: *"writing $q = e^{-s}$ and $\log\lambda_i$ as oscillator frequencies, $Z_p$ is the canonical
partition function of $H(p)$ non-interacting bosonic oscillators with Hamiltonian eigenvalues
$\omega_i = \log\lambda_i$."* Eleven of the fifteen Brandt eigenvalues at level 167 are negative, so
`log lambda_i` is not real; and §7.3.1c fixes a different, exact dictionary. Corrected sentence
(additive — keep the old one and append):

> *Correction (2026-09-06, receipt `07_mass_spectrum/sage/85`).* The dictionary that makes this exact is
> §7.3.1c's, not $q = e^{-s}$ with frequencies $\log\lambda_i$: the variable $q$ **is** the fugacity
> $u$ of §7.3.1c, $u = t/(1+2t^2)$ with $t = 2^{-s}$, every mode has the **same** frequency $\log 2$,
> and the eigenvalue enters as the Satake datum $\lambda_a = 2\sqrt2\cos\theta_a$ through the charged-pair
> factor $1 - \lambda_a t + 2t^2 = 1 - 2r\cos\theta_a + r^2$, $r = \sqrt2\,t$. In these variables the
> $g$-2 root sits at $x = 1/a_\ell$, i.e. $s_{g2} = 9.752088$ (electron), $9.744311$ (muon),
> $9.749867$ (tau), all within $6\times10^{-3}$ of $\log_2(2\pi/\alpha) = 9.749907$.

**B2 — §7.5.5, line 1871: sign error in the crossing line.**
Current: *"find the $q$ at which the level-$p$ primon-gas partition function crosses
$\mu q - (H(p) - 144 - \delta_{\ell,g2})$"*. Corrected:

> **find the $q$ at which the level-$p$ gas's occupation $Z_p(q)$ crosses the Schwinger line
> $\mu q - (144 + \delta_{\ell,g2} - H(p))$**

(Step 1 at line 1795 is already correct — $Z_p = \mu a_\ell - (144 - H(p) + \delta_{\ell,g2})$ — so only
the primon-gas paragraph carries the slip. Numerically at the electron root: $Z_p = 17.0012$;
$\mu q - (144 + \delta - H) = 17.0012$; the printed form gives $270.6$. Receipt 85.)

**B3 — `07_mass_spectrum/sage/09_lepton_g2.sage`: `mu` is coded as its own reciprocal-in-$\alpha$.**
The script has `mu = mpmath.mpf(288) * mpmath.pi / alpha_inv`, which is $288\pi\alpha = 6.602489\ldots$,
not $\mu = 288\pi/\alpha = 288\pi\,\alpha^{-1} = 123\,987.2509438940262348623$. The Banach iteration in that
script is unaffected (it never uses `mu`), but its printed "universal Schwinger coupling" and its
"Schwinger is NOT a root" residual are computed from the wrong $\mu$. Corrected line:

> `mu = mpmath.mpf(288) * mpmath.pi * alpha_inv   # = 288 pi / alpha`

With the correct $\mu$ the Banach fixed point **is** a root of the printed polynomial (Newton seeded at
the Banach value stays there, $|F(q^*)| = 0$ at 300 bits, agreement $10^{-91}$); with the coded $\mu$ it is
not (Newton runs away to $q = 0.5514$). Receipt 85.

**B4 — three objects, two letters: `u`, `t`.** §7.3.4:1453 and §7.7.1h:2892 use `u` for the Ihara/Hashimoto
variable ($|u| = 1/\sqrt q$ on the critical line); §7.3.1c uses `u` for the fugacity $\varphi^{-n}$ and `t`
for the Ihara variable; §7.7.1h–7.7.1i use `t` for a heat-kernel time ($t_d = 1/Z_B + i\pi/N_+$).
Corrected convention sentence, to be added once in §7.3.1c and cross-referenced:

> *Notation.* Throughout §7.3.1c, $t = 2^{-s}$ is the Ihara–Hashimoto variable — the $u$ of §7.3.4 and
> §7.7.1h, whose Ramanujan circle $|t| = 1/\sqrt2$ is the critical line — and $u = t/(1+2t^2) = \varphi^{-n}$
> is the fugacity of the linear determinant. The complex times $t$ of §7.7.1h–7.7.1i are heat-kernel times
> on $\Delta L$ and are a third variable.

**B5 — §7.5.5, line 1873–1874: "Fock-space dimension".**
Current: *"The polynomial degree $H(p) + 1$ is the Fock-space dimension of the level-$p$ primon gas plus one
(the dilatation coordinate)."* A Fock space over $H$ oscillators is infinite-dimensional. Corrected:

> The polynomial degree $H(p)+1$ is the number of gas modes $H(p)$ plus one for the linear source $\mu q$
> in the effective action $A(q) = \log\det(I - qB) + \mu q - (144 + \delta_{\ell,g2})\log q$, whose
> stationarity $A'(q) = 0$ **is** \eqref{eq:g2-banach-polynomial}.

**B6 — §7.5.5, line 1885–1888: the "Schwinger not a root" numbers are mislabelled, and one sign is wrong.**
Current: *"the Schwinger term is provably **not** a root at any level ($P_e(\alpha/2\pi) = -0.218$,
$P_\mu = -0.558$, $P_\tau = -0.0036$)"*. Those are values of the **Banach polynomial** $F$, not of
$P_p = \det(I - qB)$ (which is $0.99881$, $0.99762$, $0.99646$ there), and the electron's sign is positive.
Corrected:

> the Schwinger term is provably **not** a root at any level: with $F(q) = qP_p' + \mu qP_p - (144+\delta)P_p$,
> $F(\alpha/2\pi) = +0.2176512983$ (electron), $-0.5579542961$ (muon), $-0.0035915606$ (tau). Exactly,
> since $\mu\cdot(\alpha/2\pi) = 144$, $F(\alpha/2\pi) = \bigl[qP_p'(q) - \delta_{\ell,g2}P_p(q)\bigr]_{q=\alpha/2\pi}$,
> so the Schwinger point is a root **iff** $\delta_{\ell,g2}$ equals the level's own occupation there.

**B7 — §7.3.1 / §7.3.1b, the rung convention at $D = -15$ (the item the dispatch flagged).**
§7.3.1 says *"the $D = -15$ point is that point times $\varphi$"* while its own table gives
$\sqrt{h_1(-15)/h_1(-20)} = 1/\varphi$ at place 1 ($a_2 = -\varphi$), and Link 14's table gives the place-1
ratio $1/\varphi^2$ for $D = -15$ and labels it *rung $+1$*. Both are internally consistent **only** if the
rung is counted at the Galois place $\sigma_2$; at the matter place $\sigma_1$ — the place where Link 4 puts
$m^2 = h_1\varphi^{2n}$ — the multiplier has absolute value $1/\varphi$ and $D = -15$ is one rung **down**.
The place-neutral corrected sentence:

> and the $D = -15$ point is $u\cdot y_{K_{-20}}$ for a golden unit $u$ with $|\sigma_1(u)| = 1/\varphi$ and
> $|\sigma_2(u)| = \varphi$ — one rung down at the matter place, one rung up at the Galois place; the "rung"
> column of Link 14 counts rungs at $\sigma_2$, so that the mass-side rung of §7.3.1c (which lives at
> $\sigma_1$) is its negative.

(Receipt 137 block (5) is what decides it: place 1 ratios to $D=-20$ are $1/\varphi^2$ at $D=-15,-40$ and
$\varphi^2$ at $D=-43$; the Kohnen coefficients $c(15) = -\varphi$, $c(43) = -1/\varphi$ are written in the
opposite embedding. Nothing is wrong in the tables — only the words "times $\varphi$"/"rung $+1$" need
their place named.)

**B8 — §7.3.1c, the words "grand potential" and "pressure": correct, but the domain must be stated.**
$V = \tfrac12(n-b-\delta)^2 - \frac{c}{\log\varphi}\log P$ with $-\log P = \log Z_{\rm lin}$ and
$\beta\Omega = -\log Z_{\rm lin} = \log P$ is exactly as written, and $V' = n - F(n)$ checks
(receipt 89: residual $10^{-120}$). But $Z_{\rm lin} = \prod_a (1-u\lambda_a)^{-1}$ is a **bosonic**
partition function only where every factor is positive, i.e. $u < 1/3$, which is exactly the lepton domain
$s > 1$ that the subsection names. Suggested addition:

> The grand-potential reading holds on the lepton domain $u < 1/3$ ($s > 1$), where every factor
> $1 - u\lambda_a$ is positive; at the electron anchor $u = 1$ the Ward factor is $1 - 3u = -2$ and
> $\det(I - B_2(197)) = -24 < 0$, so the anchor is outside the domain of the thermodynamic reading — which is
> the same statement as "the electron is the one lepton inside the Deligne disc", now with its sign.

**B9 — §7.3.4, "to $9\times10^{-6}$".** The absolute gap is $K - 2/3 = -6.15520114468\times10^{-6}$; the
$9\times10^{-6}$ is the **relative** deviation ($9.233\times10^{-6}$). One word:

> to $9\times10^{-6}$ **relative** as an output

**Not an error, recorded for the ledger:** §7.3.1c's $n^*$ values reproduce exactly at 400 bits from the
chapter's own $b$, $c$, digits — $n^*_\mu = 11.0795256504665356663710496653$,
$n^*_\tau = 16.9447016016233445112328180515$ (receipt 89), matching
`experiments/sage/_out/lepton_banach_chemical_ricci.json` to all printed digits. The note's roots are
independently confirmed.

---

## (C) Tests — hypothesis, receipt, run, numbers, verdict

Every run is Sage 10.7, `RealField(300)`/`RealField(400)`, on this machine, single process, each under 6 s.

### (a) The $g$-2 Class-B equation in the gas variables — `07_mass_spectrum/sage/85_g2_banach_in_gas_variables.sage`

**Hypotheses, stated before the run.** (a1) The $q$ of \eqref{eq:g2-banach-polynomial} is the fugacity $u$ of
§7.3.1c, so $q^* = t/(1+2t^2)$ with $t = 2^{-s}$ and $x = 1/q^*$; (a2) the polynomial is the stationarity
condition of $A(q) = \log\det(I - qB) + \mu q - (144+\delta)\log q$; (a3) the sign of the log-determinant in
$A$ is $+1$, i.e. **complex-boson**, opposite to the Class-A mass potential's $-c/\log\varphi$ (Grassmann);
(a4) $A''(q^*) > 0$; (a5) in $z = 1/q$ the action takes Chapter 10's three-term shape.

**Numbers** (`_out/85_g2_banach_in_gas_variables.txt`), $\mu = 288\pi\alpha^{-1} = 123987.2509438940262348623$:

| level | $q^*$ (Banach = Newton, $10^{-91}$) | $x = 1/q^*$ | $s$ | $\beta = s-\tfrac12$ | $1-3q^*$ | $A''(q^*)$ | $\log z$ coefficient $144+\delta-H$ |
|---|---|---|---|---|---|---|---|
| 197 e | $0.00115965218128000000004$ | $862.32752901497$ | $9.752088246961156$ | $9.252088246961156$ | $0.99652104345616$ | $+1.06917\times10^{8}$ | $126.78085506101011$ |
| 263 μ | $0.00116592059000000000040$ | $857.69134585744$ | $9.744310831352249$ | $9.244310831352249$ | $0.99650223822999$ | $+1.06341\times10^{8}$ | $121.55685901519320$ |
| 349 τ | $0.00116143880366387375824$ | $861.00102463031$ | $9.749867252036348$ | $9.249867252036348$ | $0.99651568358901$ | $+1.06750\times10^{8}$ | $115.00000000000000$ |

Identities checked: $|t/(1+2t^2) - q^*| < 3\times10^{-93}$; $A'(q^*) < 7\times10^{-86}$;
$\mu q^* - (144+\delta) - (Z_p - H) < 5\times10^{-89}$; $Z_p - H$ from the resolvent equals the
Hartnoll–Yang occupation sum with $r = \sqrt2 t$ to $2\times10^{-92}$; $\sum_a N_a$ computed per eigenvalue
equals $-t\,\partial_t\log\det(I - tB + 2t^2 I)$ to $2\times10^{-89}$; $\mu\,(\alpha/2\pi) = 144$ exactly;
$F(\alpha/2\pi) = [qP' - \delta P]$ to $6\times10^{-89}$; the two forms of $A(q^*)$ agree to $0$.
$\det(I - q^*B) = 0.99881, 0.99762, 0.99646 > 0$ (the boson reading is legitimate here).
$s_{g2} - \log_2(2\pi/\alpha) = +2.18\times10^{-3}, -5.60\times10^{-3}, -4.00\times10^{-5}$.

**Verdict: HOLDS.** The g-2 equation is exactly a gas equation in the same variables, and it is the
stationarity of a **complex-boson** one-loop action — the mirror of the mass equation's Grassmann one.
Both roots are minima ($A'' > 0$; $V'' = 1 - F_n > 0$ in the note).

### (b) The same family at another Hecke place — `07_mass_spectrum/sage/88_hecke_temperature_at_q3.sage`

**Hypotheses.** (b1) $u = t/(1+qt^2)$, $x = 1/t + qt$, $1 - u\lambda = (1-\lambda t + qt^2)/(1+qt^2)$ hold for
every $q$ (symbolic); (b2) $t = q^{-s}$ gives $x = q^s + q^{1-s}$, minimum $2\sqrt q$ at $s = \tfrac12$,
$x = q+1$ at $s = 1$; (b3) the occupation is $(\lambda t - 2qt^2)/(1-\lambda t + qt^2)$ with $r = \sqrt q\,t$;
(b4) the quark $\varphi$-depths of §7.7.1b have no recognisable $q = 3$ temperature; (b5) the T_q census of
§7.7.1d is the same family.

**Numbers.** Symbolic residual of (b1) is `0` in $\mathbb{Q}(q,t,a)$. $x(1/2) = 2\sqrt q$ and $x(1) = q+1$ at
$q = 2,3,5,7$; $x(s) - x(1-s) = 0$ at $s = 0.3+0.7i$. $B_q(167)$: Perron $= q+1$ and $14/15$ eigenvalues in
$[-2\sqrt q, 2\sqrt q]$ at $q = 2,3,5,7,11,13$; $\operatorname{Tr}(B_q^2) = 50, 72, 136, 192, 298, 386$.
Quark depths, $x = \varphi^n$: up ($n=3$) $x = 4.2360679775$, $s_2 = 1.885481034$, $s_3 = 1.096925227$;
down ($23/5$) $x = 9.1483578687$, $s_2 = 3.157730830$, $s_3 = 1.980345469$; strange ($54/5$)
$x = 180.745092633$, $s_2 = 7.497724337$, $s_3 = 4.730509499$. **The photon $x = 3$ is $s_2 = 1$ (Perron at
its own place) but $s_3 = \tfrac12 + 0.4766001446\,i$ — inside the Deligne disc of the strong gas, i.e. on
its critical line**; the gluon Eisenstein $x = 4$ is $s_3 = 1$ and $s_2 = 1.771553303$ (real, outside the
disc). $\alpha^{-1}$ as $x$ at $q=2$: $s_2 = 7.0982574503808336113$; $\alpha_s^{-1} = 8.48528137$ at $q=3$:
$s_3 = 1.9058507886296634727$.

**Verdict: HOLDS for the family (b1)–(b3), NO RELATION FOUND for (b4).** The compression ladder is the same
partition-function family read at another Hecke frequency; the in-plane/between-plane counts and the quark
depths acquire no exact temperature statement. The negative was re-checked by a second method — block (7) of
the same receipt scans all seven depths at both places against every rational of denominator $\le 60$: the
smallest residual anywhere is $1.331\times10^{-6}$, for $56/3$ at $q = 2$ against $635/49$, a
denominator-49 fit and not a framework rational; every other residual is $\ge 2.5\times10^{-5}$.

### (c) Koide in the temperature coordinates — `07_mass_spectrum/sage/87_koide_in_temperature_coordinates.sage`

**Hypotheses.** (c1) $\sqrt{x_q(s) + 2\sqrt q} = q^{s/2} + q^{(1-s)/2}$ exactly (a *half-place* identity);
(c2) $K$ from the framework $x_\ell$ equals $2/3$ only to $\sim10^{-5}$; (c3) the Deligne-shifted Koide
$K' = \sum(x+2\sqrt2)/(\sum\sqrt{x+2\sqrt2})^2$ is **not** $2/3$; (c4) no algebraic relation of degree $\le4$
among $s_\mu$, $s_\tau$, $\tau_e$, $K$.

**Numbers.** (c1) symbolic difference `0`. $x_e = 1$, $x_\mu = 206.76828270846717969$,
$x_\tau = 3477.2282753236821525$; $s_e = \tfrac12 + 1.744837513313081981\,i$, $s_\mu = 7.691803595388175208$,
$s_\tau = 11.763721827173525627$. $K_{\rm fw} = 0.666660511465521990308316$,
$K_{\rm PDG} = 0.666660511465521990306146$, $K - 2/3 = -6.15520114468\times10^{-6}$ (relative
$9.233\times10^{-6}$). $K' = 0.649221200884381327752$, $K' - 2/3 = -1.74454657823\times10^{-2}$.
`algdep(·, deg ≤ 4, height ≤ 1e6)` returns nothing at $10^{-25}$ for $s_\mu$, $s_\tau$, $\tau_e$,
$s_\tau - s_\mu = 4.071918231785350420$, $s_\tau/s_\mu = 1.529384062045834993$, $K$, $K'$; `lindep` on
$(s_\mu, s_\tau, 1)$ and $(s_\mu, s_\tau, \tau_e, 1)$ returns 27- and 36-digit coefficients (no relation).
Brannen $\rho = \sqrt{6K-2} = 1.414200505159410535$, $\rho - \sqrt2 = -1.305721\times10^{-5}$.
**The Koide-exact tau depth** is $n_\tau^{\rm Koide} = 16.94482910814675854723$ against the Banach
$16.94470160162334451123$: a depth gap of $1.27506523414\times10^{-4}$, a temperature gap
$s^{\rm Koide}_\tau - s^{*}_\tau = 8.85204020980\times10^{-5}$, i.e. $1776.96902729$ MeV vs
$1776.86000000$ MeV (PDG $1776.86\pm0.12$).

**Verdict: NO RELATION FOUND** — $K = 2/3$ does not become an exact statement about the three temperatures,
and the natural half-place ("Deligne-shifted") version is false. The negative is double-checked by two
independent integer-relation routines and by recomputing $K$ from PDG masses. What *is* exact and new is (c1),
the half-place identity, and the quantitative restatement: Koide and the level-349 Banach root differ by
$\Delta s = 8.852\times10^{-5}$ in the tau's temperature, one PDG error bar.

### (d) "Mass is the remainder of charpoly mod $(T^2+T-1)$" as a determinant statement — `07_mass_spectrum/sage/86_golden_points_are_critical_line_temperatures.sage`

**Hypotheses.** (d1) $\det(I - uB) = u^H\,\mathrm{cp}(1/u)$ gives, at the two golden points $u = \varphi$
($x = 1/\varphi$) and $u = -1/\varphi$ ($x = -\varphi$), exactly $\varphi^H(r(\varphi-1)+s)$ and
$(-1)^H\varphi^{-H}(s - r\varphi)$ for the remainder $rT + s$; (d2) the two values are Galois conjugates;
(d3) their product is $\det(I - B - B^2)$; (d4) both golden points lie on the critical line in the
temperature coordinate, and their $\tau$ are the Satake angles $\theta_2$ of receipt 137 divided by $\log 2$.

**Numbers** (exact in $\mathbb{Q}(\sqrt5)$).

| level | remainder $rT+s$ | matches §7.3.1 table | $\det(I-\varphi B)$ | $\det(I + B/\varphi)$ | product $=\det(I - B - B^2)$ |
|---|---|---|---|---|---|
| 167 | $0$ | yes | $0$ | $0$ | $0$ |
| 197 | $-93T + 59$ | yes | $2719 + 1216\sqrt5 = 5438.05866064$ | $2719 - 1216\sqrt5 = -0.0586606397$ | $-319 = -11\cdot29$ |
| 263 | $-392T - 419$ | yes | $-\tfrac{42373477}{2} - \tfrac{18949995}{2}\sqrt5 = -4.2373477\times10^{7}$ | $-\tfrac{42373477}{2} + \tfrac{18949995}{2}\sqrt5 = -0.00335943638$ | $142351 = 11\cdot12941$ |
| 349 | $-59456T + 36688$ | yes | $-33247272 - 14868632\sqrt5 = -6.6494544\times10^{7}$ | $-33247272 + 14868632\sqrt5 = -0.11557134693$ | $7684864 = 2^8\cdot11\cdot2729$ |

The two determinants are exact Galois conjugates at every level (`True` at all four). The product equals
$\det(I - B - B^2)$ exactly at all four. Divisibility by $11 = Q_a(3) = 3^2+3-1$ holds at **74 of 74** primes
$11 \le p < 400$ — forced by the Eisenstein eigenvalue $3$. Temperature coordinate:
$x = 1/\varphi \Rightarrow s = \tfrac12 + 1.94837559874248592\,i$, $\theta = \tau\log2 = 1.35051105294014944$;
$x = -\varphi \Rightarrow s = \tfrac12 + 3.14480575942726879\,i$, $\theta = 2.17981324555568901$. Receipt 137
block (1) gives $\theta_2 = 1.350511052940$ ($a_2 = 1/\varphi$) and $2.179813245556$ ($a_2 = -\varphi$):
agreement $1.5\times10^{-13}$ and $3.1\times10^{-13}$ (receipt 137 is printed to 12 digits). The general
identity $x(\tfrac12 + i\theta_\lambda/\log2) = \lambda$ holds for every in-band eigenvalue at all four levels
to $4\times10^{-90}$ (14/15, 16/17, 22/23, 28/29 in band).

**Verdict: HOLDS, and it upgrades the reading.** The golden remainder of §7.3.1 is the value of the
fermionic determinant $\det(I - uB)$ of §7.3.1c at the two golden critical-line temperatures; the vacuum's
"golden closure" is the **vanishing of the level's partition function at the chemical potentials
$\theta_2 = \theta_2(f_6)$**, and mass is its non-vanishing.

### (e) The electron's rung as a level-197 gas statement — same receipt, blocks (4), (4b)

**Hypotheses.** (e1) The anchor condition $n_e = 0$ is **not** $Z_{197}(1) - H = 0$; (e2) the occupation
formula continues analytically to the electron's complex temperature and reproduces the real resolvent;
(e3) the anchor lies outside the lepton domain ($1 - 3u < 0$).

**Numbers.** $\det(I - B_2(197)) = -24 = -2Z_A$, $P'(1) = -4 = -\sigma_1$, and therefore
$$Z_{197}(x{=}1) - H(197) \;=\; -\tfrac{1}{6} \;=\; -\tfrac{1}{Z_B}\quad\text{exactly.}$$
At the other levels: $167 \to \det = 94 = 2L_8$, $Z-H = -1283/94$; $263 \to \det = 410$, $Z-H = -1379/410$;
$349 \to \det = 112 = \sigma_1^2 b$, $Z-H = -205/14$. **Control:** $Z(x{=}1)-H$ is a unit fraction $\pm1/k$ at
only **2 of 63** primes $11 \le p < 400$ — $p = 23$ ($-1/2 = -1/q$, the cascade seed) and $p = 197$
($-1/6 = -1/Z_B$, the electron). The Ward factor is $1 - 3u = -2$; $s = \tfrac12 + 1.744837513313\,i$;
$t = 0.25 - 0.661437827766\,i$, $|r| = 1$ exactly; the complex occupation sum is
$-17 + 44.5368137363\,i$, and the occupation formula returns $Z - H = -0.16666666666666666667$, matching the
resolvent to $1.1\times10^{-88}$. Sector split at level 167 at the same point:
$\mathrm{cp}'(1)/\mathrm{cp}(1) = \underbrace{-\tfrac12}_{\text{Eisenstein}} + \underbrace{3}_{Q_a'(1)=n_c}
+ \underbrace{(-\tfrac{54}{47})}_{Q_b'(1)/Q_b(1)} = \tfrac{127}{94}$, exact.

**Verdict: HOLDS (e2, e3), and (e1) is a clean negative with a positive replacement.** The anchor is not a
zero of the occupation; it is the point where the level-197 occupation is exactly $-1/Z_B$, a value no other
framework-adjacent prime below 400 shares except the cascade seed 23.

### (f) The depths $144/13$ and $305/18$ in the temperature coordinate — `07_mass_spectrum/sage/89_depths_in_the_temperature_coordinate.sage`

**Hypotheses.** (f1) $n^* - b = \delta + c(Z_p - H)$ exactly; (f2) the gas correction in $s$ has the closed
form $\log_2\frac{x^*+\sqrt{x^{*2}-8}}{x_b+\sqrt{x_b^2-8}}$; (f3)
$ds/dn = \frac{\log\varphi}{\log2}(1-8/x^2)^{-1/2}$.

**Numbers** (400-bit).

| | muon (263) | tau (349) |
|---|---|---|
| $b$ | $144/13 = 11.076923076923076923$ | $305/18 = 16.944444444444444444$ |
| $\delta$ (digits) | $-1.89419861531555607\times10^{-5}$ | $-3.67057481844143758\times10^{-4}$ |
| $c(Z_p - H)$ at $n^*$ | $+2.62151552961189885\times10^{-3}$ | $+6.24214660744210546\times10^{-4}$ |
| $n^*$ | $11.0795256504665356663710496653$ | $16.9447016016233445112328180515$ |
| residual of (f1) | $9.24\times10^{-120}$ | $8.33\times10^{-120}$ |
| $x(b)$ | $206.5094904397420212500$ | $3476.798005117051375305$ |
| $s(b)$ | $7.68999661046889905620$ | $11.76354329782247354633$ |
| $s(n^*)$ | $7.69180359538817520778$ | $11.76372182717352562740$ |
| gas correction $s^*-s(b)$ | $1.806984919276151582\times10^{-3}$ | $1.785293510520810702\times10^{-4}$ |
| (f2) residual | $1.01\times10^{-121}$ | $2.39\times10^{-120}$ |
| $(s^*-s_b)/\bigl[(n^*-b)\tfrac{\log\varphi}{\log2}\bigr]$ | $1.000093690854481286$ | $1.000000330862499059$ |
| $(1-8/x^{*2})^{-1/2}-1$ | $9.35735495843\times10^{-5}$ | $3.30821557461\times10^{-7}$ |
| digits' share of $s$ | $-1.3132519122\times10^{-5}$ | $-2.5474961084\times10^{-4}$ |
| $\beta = s^*-\tfrac12$ | $7.191803595388175208$ | $11.263721827173525627$ |
| mass at $b$ / at $n^*$ (MeV) | $105.526132922$ / $105.658375500$ | $1776.640132376$ / $1776.860000000$ |

**Verdict: HOLDS.** The gas correction has the exact closed form (f2); the departure of $ds/dn$ from
$\log\varphi/\log2 = 0.694241913630617302$ is exactly $(1-8/x^2)^{-1/2}$, i.e. the Deligne edge felt at the
particle's own scale, and it is $9.4\times10^{-5}$ at the muon and $3.3\times10^{-7}$ at the tau. The digits
lower the temperature; the gas term raises it.

### (g) Extra, not asked for: today's digit arrays are §7.2.7's frustration arrays — same receipt 89

**Hypothesis.** The §7.3.1c digit arrays are the §7.2.7 vacuum digits $c_k = f_k + [a\,X(1+X)^k]_k$.
**Numbers.** Muon $a=-1$, $k=0$: backbone coefficients $[-1,0,\dots]$, $f = [1,-1,-22,35,9,-85,-53,116]$
(sum $0$) $\Rightarrow c = [0,-1,-22,35,9,-85,-53,116]$, sum $-1 = g_\mu(1)$. Tau $a=-37$, $k=2$: backbone
$[-37,-74,-37,0,\dots]$, $f = [37,53,3,-49,89,-103,-116,86]$ (sum $0$) $\Rightarrow
c = [0,-21,-34,-49,89,-103,-116,86]$, sum $-148 = g_\tau(1)$. Both equal §7.3.1c's arrays exactly.
**Verdict: HOLDS.**

---

## (D) Proposed insertions — exact text, tiered, NOT applied

**D1 — §7.3.1c, after the "The Banach variable is the inverse temperature at the place 2" table.**

> **The imaginary part of $s$ is the chemical potential (2026-09-06; receipt
> `07_mass_spectrum/sage/86_golden_points_are_critical_line_temperatures.sage`, block (5)).** On the critical
> line $s = \tfrac12 + i\tau$ the coordinate reads $x = 2\sqrt2\cos(\tau\log 2)$, and Deligne's parametrisation
> of a cuspidal eigenvalue reads $\lambda_a = 2\sqrt2\cos\theta_a$. So the two are the same coordinate:
> $$\theta_a \;=\; \tau_a\,\log 2, \qquad s_a = \tfrac12 + i\,\theta_a/\log 2,$$
> and the imaginary part of the Banach temperature is the Hartnoll–Yang chemical potential of Link 13, in units
> of $\log 2$. Checked for every in-band eigenvalue at $167, 197, 263, 349$ (14/15, 16/17, 22/23, 28/29) to
> $4\times10^{-90}$, and against receipt 137's $\theta_2$ to $3\times10^{-13}$. In particular the two golden
> points $x = 1/\varphi$ and $x = -\varphi$ — the roots of the orbit-a polynomial — sit at
> $\tau = 1.948375598742$ and $3.144805759427$, i.e. at $\theta_2 = 1.350511052940$ and $2.179813245556$: the
> two chemical potentials of the golden form at the prime $2$, one per real place. *[theorem for the change of
> variables; computation for the numbers]*

**D2 — §7.3.1, appended to the "Mass is the remainder of a polynomial division" paragraph.**

> **The remainder is the fermionic determinant at the golden temperatures (2026-09-06; receipt
> `07_mass_spectrum/sage/86`).** Since $\det(I - uB) = u^H\,\mathrm{charpoly}(1/u)$, the remainder
> $rT+s$ of the division is exactly the value of §7.3.1c's determinant at the two golden points:
> $$\det(I - \varphi B) = \varphi^H\bigl(r(\varphi-1)+s\bigr), \qquad
> \det(I + B/\varphi) = (-1)^H\varphi^{-H}\bigl(s - r\varphi\bigr),$$
> exact in $\mathbb{Q}(\sqrt5)$ at all four levels, and the two values are Galois conjugates — the
> matter-place and antimatter-place readings of one element. Their product is the integer
> $$\det(I - \varphi B)\,\det(I + B/\varphi) \;=\; \det(I - B - B^2) \;=\; (-1)^H\prod_a\bigl(\lambda_a^2+\lambda_a-1\bigr),$$
> which is $0$ at $167$, $-319 = -11\cdot 29$ at $197$, $142351 = 11\cdot 12941$ at $263$ and
> $7684864 = 2^8\cdot11\cdot2729$ at $349$. The factor $11 = 3^2+3-1$ is the Eisenstein eigenvalue's own
> golden-closure defect and is present at every level (74 of 74 primes $11 \le p < 400$): **the matter prime
> $\beta_0$ of §7.3.5 is the photon's failure to close the golden braid.** Both golden points lie on the
> critical line, at the chemical potentials of D1, so "the vacuum closes" is the statement that the level-167
> partition function *vanishes* at its own chemical potentials — the central zero of Link 13 read at the place
> $2$ — and mass is its non-vanishing. *[theorem for the identities; computation for the values and the census]*

**D3 — §7.5.5, after the boxed \eqref{eq:g2-banach-polynomial} derivation.**

> **The $g$-2 polynomial is a stationarity condition, and its statistics are the opposite of the mass
> equation's (2026-09-06; receipt `07_mass_spectrum/sage/85_g2_banach_in_gas_variables.sage`).** Dividing
> \eqref{eq:g2-banach-polynomial} by $qP_p(q)$ gives $P_p'/P_p + \mu - (144+\delta_{\ell,g2})/q = 0$, which is
> $A'(q) = 0$ for
> $$A(q) \;=\; \log\det(I - qB_2(p)) \;+\; \mu\,q \;-\; \bigl(144 + \delta_{\ell,g2}\bigr)\log q .$$
> The determinant enters with coefficient $+1$: a **complex boson** contributes $\Gamma = +\log\det K$, where
> the Class-A mass potential of §7.3.1c carries $-\frac{c}{\log\varphi}\log\det K$, the **complex Grassmann**
> sign of the cell-action audit. The two Banach classes therefore differ not only in which variable is iterated
> but in the statistics of the one-loop determinant: masses are the fermionic face of the level's gas, the
> anomalous moments the bosonic one. At the roots $A''(q^*) = +1.069\times10^{8}$, $+1.063\times10^{8}$,
> $+1.068\times10^{8}$ (electron, muon, tau) — minima — with $\det(I - q^*B) = 0.99881, 0.99762, 0.99646 > 0$,
> so the bosonic reading is legitimate on the $g$-2 domain. In the Chapter 10 variable $z = 1/q$,
> $$A \;=\; \log\det(zI - B) \;+\; \bigl(144 + \delta_{\ell,g2} - H(p)\bigr)\log z \;+\; \mu/z ,$$
> the same three-term shape as $\Gamma_{\rm eff}(z) = -z + \log\det(zI-B) + 122\log z$ of §10.1 with the linear
> term replaced by $\mu/z$; the $\log z$ coefficients are $126.780855$, $121.556859$, $115$ exactly.
> Finally $\mu\cdot(\alpha/2\pi) = 144$ **exactly**, so the Schwinger point is where the linear source balances
> the cavity, and $F(\alpha/2\pi) = \bigl[qP_p' - \delta_{\ell,g2}P_p\bigr]_{q = \alpha/2\pi}$. In the gas
> variables the roots sit at $x = 1/a_\ell = 862.328, 857.691, 861.001$, i.e.
> $s_{g2} = 9.752088, 9.744311, 9.749867$, all within $6\times10^{-3}$ of $\log_2(2\pi/\alpha) = 9.749907$, with
> Ward factor $1 - 3a_\ell = 0.99652, 0.99650, 0.99652$. *[theorem for the identities; computation for the
> numbers]*

**D4 — §7.3.1c, in the paragraph that lists the digits.**

> The digit arrays are not new data: they are the frustration arrays of §7.2.7 plus that particle's backbone
> mode. With $g(x) = a\,x(1+x)^k + f(x)$ and $f(1) = 0$, the vacuum digits are $c_k = f_k + [a\,x(1+x)^k]_k$,
> and at $a = -1$, $k = 0$ (muon) and $a = -37$, $k = 2$ (tau) this reproduces
> $[0,-1,-22,35,9,-85,-53,116]$ and $[0,-21,-34,-49,89,-103,-116,86]$ exactly, with $\sum_k c_k = g(1) = -1$
> and $-148$. So $\delta_\ell$ in \eqref{eq:lepton-banach-gas} is the same object as the $f$-array that carries
> the cross-particle references of §7.2.7 — the muon's $-\sigma_2(197) = -53$ and the tau's $+53$ sit at
> positions 7 and 2 of the digits that fix the rung. *[computation; receipt
> `07_mass_spectrum/sage/89_depths_in_the_temperature_coordinate.sage`]*

**D5 — §7.2.10, appended to "The strange sector meets the Heegner discriminants".**

> *Promoted 2026-09-06 (receipt `07_mass_spectrum/sage/86`, block (7); §7.3.1b Links 5, 10, 14).* The
> six-lands / three-misses split is not a statistical signal: it is $(D/167)$. The six that land are the six
> discriminants inert at $167$ — by Deuring exactly the CM points that reduce to supersingular cells — and the
> three that miss are split, hence Heegner. By Kohnen's sign condition the weight-$3/2$ form $g_6$ attached to
> $f_6$ *vanishes* at the inert ones ($c(3) = c(4) = c(7) = c(8) = c(11) = c(19) = 0$) and takes golden units at
> the split ones: $c(43) = -1/\varphi$ (rung $-1$), $c(67) = \varphi^2$ (rung $+2$), $c(163) = 2$. So the three
> Heegner numbers that "miss" the supersingular list are three rungs of the lepton ladder of §7.3.1, and the
> $7.3\sigma$ vocabulary-density estimate can be retired in favour of the theorem. *[theorem (Deuring, Kohnen);
> computation for the nine Legendre symbols]*

**D6 — §7.3.2, appended.**

> **The depths in the temperature coordinate (2026-09-06; receipt
> `07_mass_spectrum/sage/89_depths_in_the_temperature_coordinate.sage`).** The framework depths and the Banach
> roots differ by the gas: at the muon $s(144/13) = 7.68999661046889905620$ against
> $s(n^*) = 7.69180359538817520778$, a correction $1.806984919276\times10^{-3}$; at the tau
> $s(305/18) = 11.76354329782247354633$ against $11.76372182717352562740$, a correction
> $1.785293510521\times10^{-4}$. The correction has the closed form
> $\log_2\bigl[(x^*+\sqrt{x^{*2}-8})/(x_b+\sqrt{x_b^2-8})\bigr]$, and
> $ds/dn = \frac{\log\varphi}{\log 2}\,(1-8/x^2)^{-1/2}$: the departure from the naive
> $\log\varphi/\log 2 = 0.694241913630617302$ is exactly the Deligne edge $2\sqrt2$ felt at the particle's own
> scale, $9.357\times10^{-5}$ at the muon and $3.308\times10^{-7}$ at the tau. Of the shift, the digits
> contribute $-1.313\times10^{-5}$ (muon) and $-2.547\times10^{-4}$ (tau) — they *lower* the temperature — and
> the level's occupation contributes the rest. *[theorem for the closed form; computation for the numbers]*

**D7 — §7.5.7 (or §7.3.1c's electron row), new paragraph.**

> **The electron anchor is an exact value of the level-197 gas (2026-09-06; receipt
> `07_mass_spectrum/sage/86`, block (4)).** At $x = 1$ — the anchor, the one lepton inside the Deligne disc,
> $s = \tfrac12 + 1.744837513313\,i$ — the level-197 determinant and occupation are
> $$\det\bigl(I - B_2(197)\bigr) = -24 = -2Z_A, \qquad P'(1) = -4 = -\sigma_1, \qquad
> Z_{197}(1) - H(197) = -\tfrac{1}{6} = -\tfrac{1}{Z_B}\ \ \text{exactly.}$$
> Among the 63 primes $11 \le p < 400$ with $\det(I-B) \neq 0$, only two give a unit fraction: $p = 23$, the
> cascade seed, with $-1/2 = -1/q$, and $p = 197$, the electron, with $-1/Z_B$. The Ward factor there is
> $1 - 3u = -2$, so the anchor sits outside the lepton domain $u < 1/3$ and outside the grand-potential
> reading — the sign-level statement of "the electron is the lepton on the critical line". At the vacuum the
> same evaluation point splits by sector as
> $\mathrm{cp}'(1)/\mathrm{cp}(1) = -\tfrac12 + 3 - \tfrac{54}{47} = \tfrac{127}{94}$, whose three terms are the
> Eisenstein mode, $Q_a'(1) = n_c$ and $Q_b'(1)/Q_b(1) = -54/47$ — the two numbers of the Yukawa bridge §7.8.3c
> and the proton's density of states §7.2.9, now visibly one occupation at one temperature. *[computation; the
> exclusivity a census]*

**D8 — §7.7.1d, appended.**

> **The compression ladder is the same partition-function family at another place (2026-09-06; receipt
> `07_mass_spectrum/sage/88_hecke_temperature_at_q3.sage`).** §7.3.1c's change of variable is exact at every
> Hecke place: with $u = t/(1+qt^2)$, $x = 1/t + qt$ and $t = q^{-s}$,
> $$1 - u\lambda_a = \frac{1 - \lambda_a t + qt^2}{1 + qt^2}, \qquad x = q^{s} + q^{1-s},$$
> minimum $2\sqrt q$ (the Deligne edge) at $s = \tfrac12$, $x = q+1$ (the Perron eigenvalue of $T_q$) at
> $s = 1$, and the local factor is Hartnoll–Yang's $1 - 2r\cos\theta_a + r^2$ with $r = \sqrt q\,t$. Checked
> symbolically in $\mathbb{Q}(q,t,a)$ and numerically at $q = 2,3,5,7,11,13$ on $B_q(167)$, where the Perron
> eigenvalue is $q+1$ and 14 of 15 eigenvalues lie inside $[-2\sqrt q, 2\sqrt q]$. One asymmetry is worth
> recording: the photon's own value $x = 3$ is $s = 1$ at $q = 2$ but $s = \tfrac12 + 0.476600144563\,i$ at
> $q = 3$ — *inside* the strong gas's Deligne disc, i.e. on its critical line — while the gluon Eisenstein
> value $x = 4$ is $s = 1$ at $q = 3$ and real $s = 1.771553303164$ at $q = 2$. The Hecke transition
> $\Delta = B_3 - B_2$ of §7.7.1e is, in these variables, the move that takes the Perron mode of one gas onto
> the critical line of the next. *[theorem for the change of variables; computation for the spectra;
> identification for the reading]*

**D9 — §7.7.1k0h, one sentence after the $Z(\alpha)$ table.**

> In the variables of §7.3.1c this table is the level's gas at fugacity $u = \alpha$, i.e. at the temperature
> $s_2 = 7.0982574503808336113$ ($x = \alpha^{-1} = 137.035999084$); the "resolvent" column is
> $Z_p - H = -u\,\partial_u\log\det(I - uB)$, reproduced to all printed digits at $p = 23, 67, 107, 167, 197,
> 263, 349, 401, 499$ (receipt `07_mass_spectrum/sage/88`, block (6)). *[computation]*

**D10 — §7.3.4, one sentence.**

> In the temperature coordinate the Koide constraint is not exact: solving $K = 2/3$ for the tau depth gives
> $n_\tau = 16.944829108147$ against the level-349 Banach root $16.944701601623$ — a gap of
> $1.275\times10^{-4}$ in depth, $8.852\times10^{-5}$ in $s$, and $0.109$ MeV in mass, i.e. one PDG error bar.
> No algebraic relation of degree $\le 4$ and height $\le 10^{6}$ holds for $s_\mu$, $s_\tau$, $\tau_e$ or $K$
> (receipt `07_mass_spectrum/sage/87`). *[computation; a clean negative, recorded so it is not re-tried]*

---

## (E) The single strongest connection

**Receipt `07_mass_spectrum/sage/86_golden_points_are_critical_line_temperatures.sage`, blocks (1)–(2) and (5).**

Chapter 7's opening statement about lepton mass — *"mass IS the algebraic failure of the golden polynomial to
divide the charpoly"*, §7.3.1, 2026-06-14 — and today's thread are the same sentence in two coordinates. The
division remainder $rT+s$ is exactly the value of the thread's fermionic determinant at the two golden points,
$\det(I-\varphi B) = \varphi^H(r(\varphi-1)+s)$ and $\det(I+B/\varphi) = (-1)^H\varphi^{-H}(s-r\varphi)$,
exact in $\mathbb{Q}(\sqrt5)$ at $167, 197, 263, 349$; the two values are Galois conjugates, so they are the
matter-place and antimatter-place readings of one element, the same C-conjugation as Link 1; and those two
points sit on the **critical line** at $\tau\log 2 = 1.350511052940$ and $2.179813245556$ — which are, to
$3\times10^{-13}$, the two Satake angles $\theta_2$ of the golden newform computed in receipt 137 block (1),
one per real place. So "the golden factor divides the charpoly at 167 and not at the lepton levels" is
"the level's partition function has a zero at its own chemical potentials at 167 and not at the lepton
levels" — Link 13's central zero, read at the one place $2$. The product of the two determinants is the
integer $\det(I-B-B^2)$, whose Eisenstein factor is $3^2+3-1 = 11 = \beta_0$ at every level (74/74 primes
tested), which identifies the matter prime of §7.3.5 as the photon's own golden-closure defect.

Tier: **theorem-grade** for the determinant identities, the Galois conjugacy, the product identity and the
$\theta_a = \tau_a\log2$ change of variables; **computation-grade** for the four levels' exact values, the
$3\times10^{-13}$ match against receipt 137 and the 74/74 census; **identification-grade** for the words
"mass is the non-vanishing of the golden gas's partition function at its own chemical potentials".

---

## Receipts written (all new, none overwritten)

| script | output |
|---|---|
| `07_mass_spectrum/sage/85_g2_banach_in_gas_variables.sage` | `_out/85_g2_banach_in_gas_variables.txt` / `.json` |
| `07_mass_spectrum/sage/86_golden_points_are_critical_line_temperatures.sage` | `_out/86_golden_points_are_critical_line_temperatures.txt` / `.json` |
| `07_mass_spectrum/sage/87_koide_in_temperature_coordinates.sage` | `_out/87_koide_in_temperature_coordinates.txt` / `.json` |
| `07_mass_spectrum/sage/88_hecke_temperature_at_q3.sage` | `_out/88_hecke_temperature_at_q3.txt` / `.json` |
| `07_mass_spectrum/sage/89_depths_in_the_temperature_coordinate.sage` | `_out/89_depths_in_the_temperature_coordinate.txt` / `.json` |
