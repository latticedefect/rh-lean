# Chapter 10 and the 2026-09-06 chemical-potential / lepton-Banach thread

Date: 2026-09-06. Agent: Opus, Chapter 10 (`10_sm_lagrangian/chapter.md`).
Nothing in any chapter, note or write-up was edited. Nothing was committed. Nothing under
`16_riemann_hypothesis/` was touched.

> **Main-session check, 2026-09-06 23:45 (additive).** The saddle digit strings printed by receipt 11 blocks (2) and quoted in
> (A4), (C1), (D1) and (E) — `137.031867026725507230…` and `137.035999083999996628…` — are reliable to $10^{-14}$ only (the
> receipt's own occupation `0.031867026725520448…` already shows the correct tail). 400-bit Newton on the exact rational $P$
> gives shift-122 saddle `137.03186702672552044813747760255` (residual $6\times10^{-120}$ against $z = 137 + \operatorname{Tr}[B(zI-B)^{-1}]$)
> and shift-$(122+\delta)$ saddle `137.03599908399999785001934596268` (CODATA to $2\times10^{-12}$). Every identity, sign and
> reading in this report is unaffected; the landed Chapter 10 text (D1–D8, 2026-09-06) carries the corrected digits.


---

## (0) What was read, with line ranges

**The thread, whole:**

| source | range | note |
|---|---|---|
| `07_mass_spectrum/chapter.md` §7.3.1 → §7.3.2 | lines 779–1391 | the golden ladder, Links 1–14, §7.3.1b, §7.3.1c (the Banach equation in the gas's variables) |
| `04_substrate/chapter.md` §4.5.2d → §4.5.3 | lines 4531–4819 | including the paragraph at line 4754, "The comparison made: real and imaginary chemical potentials" |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | lines 1–97 (whole) | |
| `cell_action_lepton_audit.md` | lines 1–285 (whole) | the file that names Chapter 10 directly, lines 97–119 |
| `02_background_sm_precision/chapter.md` | lines 911–1050 | §chemical-potentials, §conformal-primon-gas, §two-routes (the last paragraph of §two-routes, lines 1035–1049, is the Matsuura–Ohta / Kazakov–Migdal → non-backtracking-walk-counts → Chapter 10 hand-off) |

**Receipt outputs, whole:**
`11_qm_brandt_arithmetic/sage/_out/137_chemical_potentials_and_heights.txt` (41 lines);
`_out/137a_twisted_root_numbers.txt` (36 lines);
`07_mass_spectrum/sage/_out/77_banach_variable_is_the_hecke_temperature.txt` (12 lines);
`experiments/sage/_out/cell_action_lepton_audit_check.txt` (14 lines);
the two `rows` of `experiments/sage/_out/lepton_banach_chemical_ricci.json` (all scalar fields;
`potential_descent`, `Tdot`, `starts`, `finite_differences`, the certified intervals and the
119 `checks` entries inspected separately — all 119 pass).

**My chapter, whole:** `10_sm_lagrangian/chapter.md`, lines 1–1560, in five reads
(1–170, 170–392, 392–600, 600–820, 817–1005, 1003–1220, 1220–1440, 1440–1560).
Section boundaries: §10.0 line 11; §10.1 line 51 (§10.1.1 line 53, §10.1.2 line 66,
§10.1.3 line 98, §10.1.4 line 148, §10.1.4b line 167, §10.1.5 line 391, §10.1.6 line 418,
§10.1.7 line 538); §10.2 line 590 (§10.2.1 line 619, §10.2.2 line 656, §10.2.3 line 731);
§10.3 line 817 (§10.3.1 line 819, §10.3.2 line 834, §10.3.3 line 854); §10.4 line 1003
(§10.4.1 line 1030, §10.4.2 line 1078, §10.4.3 line 1127); §10.5 line 1159 (§10.5.1 line 1183);
§10.6 line 1218 (§10.6.1 line 1220 … §10.6.6 line 1434); §10.7 line 1483; §10.8 line 1503;
§10.9 line 1526.

**My chapter's own Sage, whole** (the folder holds three scripts, not ten):
`10_sm_lagrangian/sage/01_inter_plane_lagrangian_test.sage` + `_out/…txt`;
`10_sm_lagrangian/sage/10_sm_walk_count_taylor.sage` + `_out/…txt`;
`10_sm_lagrangian/sage/independent_chapter10_audit.sage` (present, untouched).

**Receipts §10.1 and the neighbouring sections cite, read for the rebuild rule** (searched under
mathematical names — "Gamma_eff", "saddle", "kappa", "hopping", "Wilson", "Ihara", "det(I - uB)"
— across `10_sm_lagrangian/sage/`, `11_qm_brandt_arithmetic/sage/`, `07_mass_spectrum/sage/`,
`06_alpha/sage/`, `experiments/sage/`):
`06_alpha/sage/10_saddle_effective_action.sage` (the saddle);
`06_alpha/sage/14_alpha_as_a_temperature_of_the_167_gas.sage` + `_out/…txt` — **written today,
20:35, by the concurrent Chapter 6 agent; its block (4) already establishes saddle(122) = Banach(δ=0)
and A(ν) = −Γ_eff**, and I do not repeat it, I extend it on the Chapter 10 side;
`experiments/sage/ch13_engagements/131_goldstone_wilson_dirac_assembly.sage` and
`142_wilson_dirac_geodesic_selector.sage` (the Wilson mass operator `M_W(λ) = n_c(3−λ)/2a`);
`experiments/sage/ch10_lagrangian/01_color_quartet_and_bosonic_dirac.sage` (the quartet);
`06_alpha/chapter.md` lines 627–700 and 1205–1240 (the rhs slot `g(−1) = 137 − H = 122` and the
`saddle_shift` Lean entry at line 1360).

---

## (A) The map — every place in Chapter 10 the thread touches

| # | file:line | quoted sentence | relation | why |
|---|---|---|---|---|
| A1 | `10_sm_lagrangian/chapter.md:57–59` | "$\Gamma_{\text{eff}}(z) = -z + \log P(z) + 122 \log z$ … where $P(z) = \det(zI - B_2(167)) = \operatorname{charpoly}(B_2(167))$" | **ALREADY STATED, and the audit's premise is correct** | the audit quotes Γ₁₀ with `det(zI − B)`; §10.1.1 does define exactly that, so the audit's rewrite `log det(I − B/x) = log det(xI − B) − H log x` applies verbatim |
| A2 | `:61–62` | "the constant 122 is a framework integer (the leading-log coefficient; $122 = 2\cdot61$, related to the framework's layer count)" | **CONTRADICTS** | the saddle identity forces `122 = 137 − H(167) = 137 − 15` (receipt 11 (1), exact over ℚ[z]); the `2·61` / layer-count reading is arithmetic coincidence, and Chapter 6 line 684 already carries `g(−1) = 137 − H = 122` |
| A3 | `:70` | "$\Gamma_{\text{eff}}'(z) = -1 + \frac{P'(z)}{P(z)} + \frac{122}{z} = 0$" | **EXTENDS — this is the strongest link** | multiplying by z gives, as a polynomial identity, `z = (122 + H) + Tr[B(zI−B)^{-1}] = 137 + Tr[B(zI−B)^{-1}]`: literally the lepton fixed point `n = b + δ + c[Tr(x(xI−B)^{-1}) − H]` at `c = 1`, `b + δ → 137`, `x → z` (receipt 11 (1)–(2)) |
| A4 | `:76` | "$z^* = \alpha^{-1} = 137.035\,999\,084$" | **CONTRADICTS (numerically)** | with the shift exactly 122 the saddle is `137.031867026725507230366929434240`; α⁻¹ needs shift `122 + δ`, δ = 0.004133099319359346 (receipt 11 (2); §10.1.1's own receipt `_out/10_sm_walk_count_taylor.txt` prints the 4.13e−3 gap and calls it "the E₈ vacuum correction") |
| A5 | `:98–116` | "the Taylor expansion of $\Gamma_{\text{eff}}$ around its $\alpha^{-1}$ saddle IS the Standard Model Lagrangian … walk-count integers $N_{B_k}$ … $[4, 20, 18, 38, 60, 144]$" | CONSISTENT with `Tr p_k(B)`; see A12 for the Ihara reading | `N_{B_k} = Tr p_k(B)` is verified three ways in receipt 14 (A) |
| A6 | `:133` | "photon propagator \| Eisenstein mode ($\lambda = 3$, the $[111]$ axis) \| $1/(\beta^* - 3)$" | **EXTENDS** | `3/(z−3) = 3u/(1−3u)` is exactly the audit's Ward/Eisenstein response of `K = I − uB`; at the α saddle both equal 0.022382046767300986 (receipt 11 (3), and the sibling Ch6 receipt 14 (5)) |
| A7 | `:156` | "$\Gamma_{\text{eff}} = \log \zeta_{\text{Ihara}}(B_2(167)) = \log Z_{\text{lattice gauge}}$" | **CONTRADICTS** | log ζ carries `−log det`, Γ_eff carries `+log det`, and the variables differ (`z` vs the Ihara `t`, related by `z = 1/t + 2t`). The exact rewrite is in receipt 13 (4) |
| A8 | `:189–196` | "$\log P(z) = \log\det(zI - B_2(167)) = \operatorname{Tr}\log(zI - B_2(167))$ — also a trace of a function of the operator" | CONSISTENT | this is the same `Tr log K` object the audit's Grassmann integral produces; the only question is its coefficient and sign, settled in A9 |
| A9 | `:401` | "loop corrections \| the resolvent trace $\operatorname{Tr}[B(\beta^* I - B)^{-1}] = \sum_k \sigma_k/\beta^k$ (all closed walks, all lengths)" | **EXTENDS** | in §7.3.1c's words this row *is* "the total occupation of the level's charged 2-gas at the temperature the mass itself sets"; at 167 the occupation is 0.031865984680638504, split Eisenstein +0.022382, golden −0.007139, wild +0.016623 (sibling receipt `06_alpha/sage/_out/14_…txt` (3)) |
| A10 | `:625–634` | "the combinatorial Laplacian $L = D - A$ … For the 3-regular isogeny graph at level 167, $L = 3I - B_2(167)$; its kernel is the all-ones Eisenstein mode … **this zero mode IS the photon**" | **EXTENDS — the audit's $H_0$ is already here** | the audit's `H₀ = 3I − B` and its kernel `K = (1−3u)I + uH₀` are, in Chapter 10's own words, `(bare mass)·I + (hopping)·(graph Laplacian)`; `K = I − uB = (1−3u)I + uL` verified over ℚ[u] at p = 167, 263, 349 (receipt 12 (1)) |
| A11 | `:740–743` | "$F''(\beta) = 1 + \operatorname{Tr}[B/(\beta I - B)^2]$ … $B$ sits **inside** the log-trace of $\Gamma_{\mathrm{eff}}$ ($-\operatorname{Tr}[B\log(\beta I - B)]$, §10.1.1)" | **CONTRADICTS the attribution** (the formula itself is right) | §10.1.1's Γ_eff has `+Tr log(zI − B)`, not `−Tr[B log(βI − B)]`. `Γ''_eff(β*) = −0.007299192795868621`; `1 + Tr[B(β*I−B)^{-2}] = +1.000252177288591726`. They are second derivatives of two different antiderivatives of the same residual, linked by `−z Γ'_eff(z) = V'_α(z)` at δ = 0 (receipt 16 (3), exact over ℚ(z)) |
| A12 | `:759–762` | the sector table "Eisenstein $+66.2\%$ … orbit-a $-20.2\%$ … orbit-b $+54.0\%$" | CONSISTENT — reproduced | 66.217 %, −20.205 %, 53.988 % at 300 bits (receipt 16 (5)) |
| A13 | `:830–832` | "The hopping operator $E(k) = \sum \cos(k\cdot d)$ satisfies $E(0) = 12 = Z_A$" | CONSISTENT (a different operator) | this is the FCC hopping, not the Brandt hopping; the Brandt one is A14 |
| A14 | `:843` | "the chiral point $\kappa_c = 1/(2 d r) = 1/(2\cdot4\cdot3) = 1/24 = 1/(2 Z_A)$" | **EXTENDS, with a second κ_c that must be distinguished** | the hopping determinant on the Brandt graph, `det(I − κB)`, has its first zero at `κ_c = 1/(q+1) = 1/n_c = 1/3` exactly, at all of 167, 263, 349 (receipt 12 (2)). The lepton hopping is `κ = u = φ^{−n} = 1/x`; the Ward factor `1 − 3u` is `1 − κ/κ_c` |
| A15 | `:1139` | "propagator $i/(k^2 - m^2)$ \| inverse hopping-operator deviation $\operatorname{Tr}[(\beta^* I - B)^{-2}]^{-1}$ … the pole at $k^2 = m^2$ is the **trapped-mode eigenvalue**" | CONSISTENT | `Tr[(β*I−B)^{-2}] = 8.023074512386852e−04`; the resolvent language is the thread's |
| A16 | `:1141` | "Schwinger parameters $\alpha_j \in [0,\infty)$ \| flip counts at vertex $j$; $e^{-\alpha_j A_j}$ is the Brandt heat-kernel" | **EXTENDS** | `exp Γ_eff(z) = z^{122} e^{−z} \det(zI − B)` is a Gamma/Schwinger measure times a Grassmann partition function; `∫₀^∞ z^{122} e^{−z} det(zI−B)\,dz = Γ(123)·49236337454724545874032077556403` exactly (receipt 11 (7)) |
| A17 | `:1150` | "By Matsuura-Ohta the sum over all diagrams is the Ihara zeta $\sum_k N_{B_k}u^k/k$ (§10.1.4)" | **CONTRADICTS** | `t\,d/dt \log \zeta` has coefficients `4, 5, 10, 13, 24, 83, 144, 173, …`, not `N_{B_k} = 4, 20, 18, 38, 60, 144, 264, …`. Both sequences verified three independent ways each (receipt 14) |
| A18 | `:1159–1175` | "the Dirac resonance … $167$ … Dirac ✓ · $263$ … Dirac ✓ · $197$ … 2 chiral · $349$ … 0 chiral" | CONSISTENT — verified | the count of entries with `B[i,j] ≠ B[j,i]` is 4, 2, 4, 0 at 167, 197, 263, 349, matching the `j=0` (p ≡ 2 mod 3) and `j=1728` (p ≡ 3 mod 4) conditions exactly (receipt 15 (1)) |
| A19 | `:1252` | "mass threshold \| $\sqrt{q} = \sqrt{2}$ = the trap-on/off boundary" | **EXTENDS** | in the thread's coordinate `x = 2^s + 2^{1−s}` the trap boundary `2√2` is the minimum at `s = 1/2`; all 28 cuspidal Ihara roots lie on `|t| = 1/\sqrt2` and that circle maps onto `[−2\sqrt2, 2\sqrt2]` (receipt 13 (3)) |
| A20 | `:1304` | "the coupling constants are the graph's condensation temperatures (§9.3.7)" | **EXTENDS** | the α saddle's temperature is now a number: `s_α = 7.098257450380833333`, `β_HY = s − 1/2 = 6.598257450380833333`, `t = 2^{−s} = 0.007298129922690562` (receipt 13 (2)) |
| A21 | `:1358` | the coefficient table row "$\kappa_c$ \| $1/(2Z_A) = 1/24$ (§10.3.2) \| $0.04167$ \| — \| prediction" | **EXTENDS / needs the qualifier of A14** | two critical hoppings, ratio `(1/3)/(1/24) = 8 = \operatorname{rank}(E_8) = 2Z_A/n_c` |
| A22 | `:1528–1531` | "**Open Problem** … the leading-log coefficient 122 … a first-principles derivation of *why 122* … is open" | **CONTRADICTS (the problem is closed)** | `122 = 137 − H(167)` is forced by the saddle identity of A3; Chapter 6 §6.8.2's Lean entry `saddle_shift = 137 − 15 = 122` (chapter.md:1360) already records the integer |
| A23 | `:1536–1538` | "**Open Problem** … porting the Ihara-zeta = effective-action identity to Lean" | **CONTRADICTS the identity to be ported** | the identity as displayed (A7) is not correct as an equality; the corrected form is in (B3) below |
| — | anywhere in `10_sm_lagrangian/chapter.md` | the words *chemical*, *Grassmann*, *Berezin*, *fugacity*, *height*, *L-function*, *Ward* | **absent** | the thread's vocabulary does not occur in Chapter 10 at all; every connection below is a re-reading of objects already in the chapter, not an import |

---

## (B) Contradictions and errors, each with the exact corrected sentence

All corrections are **additive**: they add a sentence or a qualifier; no existing route is deleted
or softened.

### B1 — the audit's own Chapter 10 paragraph is right on `P(z)` and on the rewrite, and wrong on "sign" and "subtraction"

`cell_action_lepton_audit.md:99–111` says Chapter 10 "supplies the same resolvent algebra, but not
the required sign, subtraction, coefficient, or coordinate kinetic term."

Checked item by item against §10.1.1 (receipt 11):

* **`P(z) = det(zI − B)`** — correct, §10.1.1 line 59 says exactly this. The audit's rewrite
  `log det(I − B/x) = log det(xI − B) − H log x` therefore applies verbatim (independently
  re-verified at both lepton levels to 1.4e−54 and 1.2e−53 in `experiments/sage/_out/cell_action_lepton_audit_check.txt` (2)).
* **"not the required sign"** — **wrong**. Γ_eff has `Γ''(z*) < 0`: it is *maximised* at the saddle,
  so the functional that descends to the saddle is `−Γ_eff`, and
  `−Γ_eff(z) = z − 137\log z − \log\det(I − B/z)` — the coefficient of `−log det K` is exactly
  `1`, one complex Grassmann multiplet, not the boson's `+1/2`. Verified to 3.966e−118 (receipt 11 (4)).
* **"not the required subtraction"** — **wrong**. The `H log x` subtraction is precisely what the
  `122 log z` term performs: `122 = 137 − H`, and `−Γ_eff = z − 122\log z − \log\det(zI−B)
  = z − 137\log z − \log\det(I − B/z)`. The subtraction is not missing; it is the shift.
* **"not the required coefficient"** — **correct**. Chapter 10 has `c/\log\varphi = 1`, i.e.
  `c = \log\varphi = 0.481211825059603471`; the leptons have `c = 3/13` and `33/46`.
* **"not the coordinate kinetic term"** — **correct in substance, wrong in wording**. The coordinate
  is not different in kind: `ν = log z` and the lepton's `n = ν/\log\varphi` are the same log-coordinate
  up to a constant. What differs is the *tree potential*: Chapter 10's is `e^{ν} − 137ν`, the lepton's is
  `(\log\varphi/2c)(n − b − δ)^2`. Curvatures at the root: `A_{10}''(ν^*) = 137.066425598714914713`
  (receipt 11 (5)) versus `A_\ell''(n^*) = 2.088273277873570422` (muon) and `0.670983313091394140` (tau).
* **"the same resolvent algebra"** — **understated**. It is the same *equation*.

**Corrected sentence for the audit (proposed, not applied):**

> Chapter 10 uses $\Gamma_{10}(z) = -z + \log\det(zI-B) + 122\log z$ with $P(z)=\det(zI-B)$, and its
> saddle condition, multiplied through by $z$, is exactly the lepton fixed point at $c=1$ in the linear
> coordinate: $z = (122 + H) + \operatorname{Tr}[B(zI-B)^{-1}] = 137 + \operatorname{Tr}[B(zI-B)^{-1}]$,
> so the constant 122 *is* the $H\log x$ subtraction, $122 = 137 - H(167)$. Written as the functional that
> descends to that saddle, $-\Gamma_{10}(z) = z - 137\log z - \log\det(I - B/z)$, which is the constructive
> auxiliary action $A_{\rm eff} = \text{tree} - \log\det K$ of this note with one complex Grassmann
> multiplet, $K = I - uB$, $u = 1/z$. Chapter 10 therefore already supplies the sign, the subtraction and
> the determinant; what it does not supply is the harmonic tree $\tfrac{\log\varphi}{2c}(n-b-\delta)^2$, the
> level-dependent inverse stiffness $c$ ($3/13$, $33/46$ against Chapter 10's $c = \log\varphi$), or the
> hopping law $u = \varphi^{-n}$ that makes the coordinate a mass. The statement in the original lepton engine
> that this is the Chapter 10 Lagrangian mass coefficient is still an identification, but the gap is now
> exactly three named items, not five.

### B2 — §10.1.1 line 61: the origin of 122

**Current:** "the constant 122 is a framework integer (the leading-log coefficient; $122 = 2 \cdot 61$,
related to the framework's layer count)."

**Corrected sentence (additive):**

> The constant $122$ is not free: multiplying the saddle condition by $z$ gives, as an identity of
> polynomials, $z\,\Gamma_{\text{eff}}'(z)\,P(z) = \bigl[-z + 122 + H + \operatorname{Tr}(B(zI-B)^{-1})\bigr]P(z)$,
> so the saddle sits at $z = (122 + H(167)) + \operatorname{Tr}[B(zI-B)^{-1}]$ and the leading-log
> coefficient is forced by the backbone: $122 = 137 - H(167) = 137 - 15$ — the same integer Chapter 6
> carries as the rhs slot $g(-1) = 137 - H$ (§6.4.2) and as the Lean constant `saddle_shift` (§6.8.2).
> The factorisation $122 = 2\cdot 61$ is arithmetic, not the derivation. *[theorem — an exact identity
> over $\mathbb{Q}[z]$; receipt `10_sm_lagrangian/sage/11_gamma_eff_is_the_banach_potential.sage` (1)]*

and, correspondingly, **§10.9 Open Problem `open:gamma-eff-122` is closed**, not open:

> **Closed 2026-09-06.** $122 = 137 - H(167)$ is forced by the saddle identity; see §10.1.1.

### B3 — §10.1.4 line 156: the Ihara identity as displayed

**Current:** $\Gamma_{\text{eff}} = \log \zeta_{\text{Ihara}}(B_2(167)) = \log Z_{\text{lattice gauge}}$.

Two things are off: the sign of the determinant, and the variable.
`1/\zeta(t) = (1-t^2)^{E-V}\det(I - tB + qt^2 I)` for the $q$-isogeny graph, so `\log\zeta` carries
`−\log\det`; Γ_eff carries `+\log P`. And the Ihara variable `t` is not `z`: the Bass/Hashimoto identity
`\det(I - tB + 2t^2 I) = t^{H}P(1/t + 2t)` (verified over ℚ[t] at 167, 263, 349, receipt 13 (1))
gives `z = 1/t + 2t`.

**Corrected sentence (additive):**

> Precisely, with the Ihara variable $t$ and $z = t^{-1} + qt$ (the Bass–Hashimoto change of variable,
> $\det(I - tB + qt^2I) = t^{H}P(z)$, exact),
> $$\Gamma_{\text{eff}}(z) \;=\; -z + 122\log z \;-\;\Bigl[\log\zeta_{\text{Ihara}}(t) + (E-V)\log(1-t^2) + H\log t\Bigr],$$
> so the effective action is *minus* the log of the Ihara zeta plus explicit elementary terms — the
> determinant enters $\log\zeta$ with the opposite sign to $\log P$. At the $\alpha$ saddle,
> $t = 0.007298129922690562$, $\log\zeta(t^*) = 0.029326981490175552$, and the rewrite reproduces
> $\Gamma_{\text{eff}}(z^*)$ to $0$ at 300 bits. The weighted Brandt graph has
> $(\sum_{ij}B_{ij})/2 - H = 15/2$, a half-integer, because $B_2(167)$ is not symmetric (four entries with
> $B[i,j]\neq B[j,i]$, §10.3.3) — the Ihara exponent $E-V$ is therefore the weighted count and not a
> genuine edge count; that caveat belongs with the identity. *[theorem for the Bass identity;
> computation for the numbers; receipt `13_ihara_variable_is_the_fugacity.sage` (1), (4)]*

### B4 — §10.4.3 line 1150: the walk-count series of the Ihara zeta

**Current:** "the sum over all diagrams is the Ihara zeta $\sum_k N_{B_k}u^k/k$."

`t\,d/dt\log\zeta` has coefficients `4, 5, 10, 13, 24, 83, 144, 173, 622, 885, 1533, 4627, 8636, 17141,
32790, 64717`; the framework's `N_{B_k} = Tr\,p_k(B)` are `4, 20, 18, 38, 60, 144, 264, 446, 1150, 1762,
3833, 8136, 16302, 33398, 65394, 131498`. They agree only at `k = 1`. Both sequences were computed three
independent ways (receipt 14): `N_{B_k}` by the matrix recursion, by `[t^k]\operatorname{Tr}M(t)^{-1}`, and
by the spectral sum `\sum_i (1 - \lambda_i t + qt^2)^{-1}`; the Ihara count by the log-derivative series, by
`\operatorname{Tr}T_k + (E-V)(1+(-1)^k)` with the Chebyshev-T recursion, and numerically at 300 bits from
the Satake angles. All three agree within each column.

**Corrected sentence (additive):**

> Two non-backtracking counts live on the same Bass matrix $M(t) = I - tB + qt^2I$ and must not be
> conflated. The framework's $N_{B_k} = \operatorname{Tr}p_k(B)$, with $p_k = Bp_{k-1} - qp_{k-2}$
> (the Chebyshev-$U$ recursion), has generating function $\sum_k N_{B_k}t^k = \operatorname{Tr}M(t)^{-1}$
> — the *resolvent* of the Bass matrix. The Ihara zeta's own count is
> $\sum_k N_k t^k = t\,\frac{d}{dt}\log\zeta(t) = \operatorname{Tr}(W^k)$ with $W$ the Hashimoto edge
> matrix, i.e. $\sum_i(\alpha_i^k + \beta_i^k) + (E-V)(1+(-1)^k)$ with $\alpha_i\beta_i = q$,
> $\alpha_i + \beta_i = \lambda_i$ (the Chebyshev-$T$ recursion). The two sequences agree only at $k = 1$:
> $N_{B_6} = 144$ while $N_6 = 83$ and $N_7 = 144$. The Lagrangian's Taylor coefficients are the
> $\operatorname{Tr}p_k$ family; the Matsuura–Ohta diagram sum is the $\operatorname{Tr}W^k$ family.
> *[computation, three independent paths per sequence; receipt `14_two_nonbacktracking_counts.sage`]*

### B5 — §10.2.3 line 743: which functional the Hessian belongs to

**Current:** "$B$ sits **inside** the log-trace of $\Gamma_{\mathrm{eff}}$
($-\operatorname{Tr}[B\log(\beta I - B)]$, §10.1.1)".

§10.1.1 has `+\operatorname{Tr}\log(zI-B)`. The formula `F'' = 1 + \operatorname{Tr}[B(\beta I-B)^{-2}]`
and the sector table are both correct — but of a *different* functional.

**Corrected sentence (additive):**

> The Hessian used here is that of the Chapter 6 Banach potential
> $V_\alpha(\beta) = \tfrac12(\beta - 137 - \delta)^2 - \operatorname{Tr}[B\log(\beta I - B)]$, whose
> stationary point is the same $\beta^* = \alpha^{-1}$ as the saddle of $\Gamma_{\text{eff}}$ — the two
> functionals are antiderivatives of the same residual in two metrics, linked exactly by
> $-z\,\Gamma_{\text{eff}}'(z) = V_\alpha'(z)$ at $\delta = 0$ (an identity over $\mathbb{Q}(z)$).
> $V_\alpha''(\beta^*) = 1 + \operatorname{Tr}[B(\beta^*I-B)^{-2}] = +1.000252177288591726$, while
> $\Gamma_{\text{eff}}''(\beta^*) = -\operatorname{Tr}[(\beta^*I-B)^{-2}] - (122+\delta)/\beta^{*2}
> = -0.007299192795868621$ (negative: $\Gamma_{\text{eff}}$ is *maximised* at the saddle). $V_\alpha$ is
> the Chapter 10 member of the family whose lepton members are the $V(n)$ of Chapter 7 §7.3.1c, with
> $V''(\beta^*) = 1.000252$ at $167$, $1.001449243087769281$ at the muon and $1.000302920890689951$ at
> the tau. The eigenvalue sign in the numerator, and therefore the whole spin-statistics reading below,
> is unchanged. *[theorem for the link identity; computation for the numbers; receipt
> `16_two_second_derivatives.sage`]*

### B6 — §10.3.2 line 843 and the §10.6.5 table row: two critical hoppings

**Current:** "the chiral point $\kappa_c = 1/(2 d r) = 1/(2 \cdot 4 \cdot 3) = 1/24 = 1/(2 Z_A)$."

**Corrected sentence (additive):**

> That is the free four-dimensional Wilson value at $d = 4$, $r = n_c = 3$. The Brandt graph carries its
> own critical hopping: the hopping determinant $\det(I - \kappa B) = \kappa^{H}P(1/\kappa)$ has its first
> zero at $\kappa_c = 1/(q+1) = 1/n_c = 1/3$, exactly, at $p = 167$, $263$ and $349$ (the Perron/Eisenstein
> eigenvalue is exactly $3$ at every level). The two differ by $(1/3)/(1/24) = 8 = \operatorname{rank}(E_8)
> = 2Z_A/n_c$. *[computation; receipt `12_wilson_hopping_is_the_lepton_kernel.sage` (2), (4)]*

### B7 — §10.1.2 line 76: the saddle location needs the digits

**Corrected sentence (additive):**

> With the shift exactly $122$ the saddle is $z^* = 137.031867026725507230366929434240$, which is the
> Chapter 6 Banach fixed point with the vacuum digits switched off ($\delta = 0$) — the two agree to
> $0$ at 400 bits. The measured $\alpha^{-1} = 137.035999084$ is the saddle of the same action with the
> shift $122 + \delta$, $\delta = \sum_k c_k/240^{k+1} = 0.004133099319359346$. So the effective action
> reproduces $\alpha^{-1}$ once the vacuum digits enter the leading-log coefficient, and the $4.13\times10^{-3}$
> the receipt calls "the $E_8$ vacuum correction" is exactly $\delta$. *[computation, 400 bits; receipt
> `11_gamma_eff_is_the_banach_potential.sage` (2)]*

### B8 — a stale print in `10_sm_lagrangian/sage/01_inter_plane_lagrangian_test.sage`

Lines at the end of §8 print `det(M₁) = 264` and then three narrative lines asserting `= 300 = …`. The
chapter (line 561) is right — `det = 264 = Z_A\cdot\sigma_1^{(b)}\cdot\beta_0 = 12\cdot2\cdot11`. The
script's trailing lines are stale text left from an earlier plane assignment and should be deleted from the
script (not from the chapter). Recorded, not applied.

---

## (C) Sage tests — hypothesis, receipt, run, numbers, verdict

Five receipts, all in `10_sm_lagrangian/sage/`, outputs in `10_sm_lagrangian/sage/_out/` as `.txt` + `.json`.
Every run was under two minutes on one core; no `@parallel` was needed.

### C1 (Mandate C(a)) — the exact relation between Γ_eff and the lepton potential V(n)

**Hypothesis, stated before the run.** §10.1.1's `P(z)` is `det(zI − B)`, so by the audit's rewrite the
lepton determinant is the `H log x`-subtracted Chapter 10 determinant. I expected the saddle condition,
multiplied by `z`, to be the lepton fixed-point map with `c = 1`, and I expected `122` to be `137 − H`
rather than an independent input. I expected Γ_eff to carry the *bosonic* sign relative to the lepton
action (that is what the audit's wording implies) and to be *falsified* on that point only if Γ_eff turned
out to be maximised at the saddle.

**Receipt.** `10_sm_lagrangian/sage/11_gamma_eff_is_the_banach_potential.sage`,
output `_out/11_gamma_eff_is_the_banach_potential.{txt,json}`. Extends
`10_sm_lagrangian/sage/10_sm_walk_count_taylor.sage`, `06_alpha/sage/10_saddle_effective_action.sage`,
`06_alpha/sage/14_alpha_as_a_temperature_of_the_167_gas.sage` (today, Chapter 6 agent),
`07_mass_spectrum/sage/77_…`, `experiments/sage/cell_action_lepton_audit_check.sage`.

**Numbers.**

* Identity over ℚ[z], block (1): `z·Γ'(z)·P(z) − [−z + 122 + H + Tr B(zI−B)^{-1}]·P(z) = 0`, and
  `z P'(z) − H P(z) = P(z)·Tr[B(zI−B)^{-1}]` as polynomials — `True`. Hence
  **`z = 137 + Tr[B(zI−B)^{-1}]`** and `122 + H = 137`, `137 − H = 122`, `N_{B_6} − b − H = 144 − 7 − 15 = 122`.
* Saddle, 400 bits, block (2):

| quantity | value |
|---|---|
| δ_α = Σ c_k/240^{k+1} | 0.004133099319359345713564835023 |
| saddle, shift 122 | 137.031867026725507230366929434240 |
| Banach fixed point at δ = 0 | 137.031867026725507230366929434240 (difference **0.000e+00**) |
| saddle, shift 122 + δ | 137.035999083999996628335793502629 |
| Banach fixed point with δ | 137.035999083999996628335793502629 (difference 9.914e−119) |
| Γ_eff(z*), shift 122 | 537.006856875400444550905377 |
| Γ_eff′(z*) | 0.000e+00 |
| Γ_eff″(z*) | **−0.007299413015320247062612** (negative: a maximum) |
| −z ∂_z log P at z* | −15.031867026725519664864805 |
| H + Tr[B(z*I−B)^{-1}] | 15.031867026725519664864805 |
| Tr[B(z*I−B)^{-1}] (the occupation) | 0.031867026725520448959816 |

* Temperature, block (3): `s(z*) = 7.098257450380833333269948`, `2^s + 2^{1−s} − z* = 9.914e−119`,
  `β_HY = 6.598257450380833333269948`, `u = 1/z* = 0.007297352569283801528022`,
  `1 − 3u = 0.978107942292148591079126`, `3u/(1−3u) = 3/(z*−3) = 0.022382046767300985828930`,
  `u < 1/3` **True**.
* Sign, block (4): `−Γ_eff(z*) = z* − 137 log z* − log det(I − B/z*)` to **3.966e−118**. The coefficient of
  `−log det K` is `1`: one complex Grassmann multiplet. A real boson would give `+1/2`. The lepton needs
  `−(c/log φ)`, so Chapter 10 sits at `c/log φ = 1`, `c = log φ = 0.481211825059603470755576`.
* Lepton levels in the same shape, block (5): muon `n* = 11.079525650466536035310128`,
  `x = 206.768282708467182829`, mass `105.658375500000` MeV, `Tr[B(xI−B)^{-1}] = 0.011359900628318228`,
  `F_n = −0.001449243087769342`, `A_ℓ″(n*) = 2.088273277873570422`, `s = 7.691803595388175374`,
  `1 − 3u = 0.985491004903155998`; tau `n* = 16.944701601623343379`, `x = 3477.228275323682282760`,
  mass `1776.860000000000` MeV, `Tr = 0.000870117405885869`, `F_n = −0.000302920890689901`,
  `A_ℓ″(n*) = 0.670983313091394140`, `s = 11.763721827173526435`, `1 − 3u = 0.999137243872859959`.
  Chapter 10's own curvature: `A_10″(ν*) = 137.066425598714914713`, i.e. `31.739762250923782005` in the
  `n = ν/log φ` coordinate.
* The Chapter-10-shaped shift that would put a lepton at a `c = 1` saddle: `Λ_μ = 206.756922807838861900`,
  `Λ_τ = 3477.227405206276216632` — no framework integer, fractional parts `0.7569` and `0.2274`
  (compare `122 + H(263) = 145`, `122 + H(349) = 151`).
* Block (7): `exp Γ_eff(z) = z^{122}e^{−z}\det(zI−B)`;
  `∫₀^∞ = Γ(123)·49236337454724545874032077556403 = 4.862110086526e+234`; the Gaussian saddle
  approximation gives `4.859153857982e+234`, ratio `0.999391986506`.

**Verdict: HOLDS, with one clause of the audit falsified.** The Chapter 10 saddle equation *is* the
lepton Banach equation at `c = 1` in the linear coordinate, `122` *is* the `H log x` subtraction, and
Γ_eff carries the **fermionic** sign (`−1 × log det K` in the descent potential), not the bosonic one.
What Chapter 10 does not supply is the harmonic tree, the level-dependent `c`, and the hopping law
`u = φ^{−n}`.

### C2 (Mandate C(b)) — the Wilson-Dirac kinetic operator and the hopping parameter *(the sharpest test in this chapter)*

**Hypothesis, stated before the run.** If the audit's `K = (1−3u)I + uH₀` is affine in `H₀ = 3I − B`, and
if `H₀` is Chapter 10's own graph Laplacian (§10.2.1) and its Wilson mass operator (receipt 142), then
`K` is a Wilson-fermion kernel `I − κM` with hopping `κ = u` and hopping matrix `M = B`; its critical
hopping is `κ_c = 1/λ_max = 1/3` (the Perron/Eisenstein eigenvalue), the Ward factor `1 − 3u` is
`1 − κ/κ_c`, and the Wilson bare mass in lattice units is `a m = \tfrac12(1/κ − 1/κ_c) = \tfrac12(x − 3)`,
vanishing exactly at the photon. I expected `κ_c = 1/3` to be *different* from §10.3.2's `1/24`, and I did
**not** expect the two to be equal.

**Receipt.** `10_sm_lagrangian/sage/12_wilson_hopping_is_the_lepton_kernel.sage`,
output `_out/12_wilson_hopping_is_the_lepton_kernel.{txt,json}`. Extends §10.2.1, §10.3.1–2 and their
receipts `experiments/sage/ch13_engagements/131_…`, `142_…`, plus
`experiments/sage/cell_action_lepton_audit_check.sage`.

**Numbers.**

* Block (1), over ℚ[u]: `I − uB == (1 − 3u)I + uL` with `L = 3I − B` — **True at p = 167, 263, 349**;
  row sums of `B` are `[3]` and of `L` are `[0]` at all three levels.
* Block (2): `det(I − κB) == κ^H P(1/κ)` **True** at all three levels; `λ_max = 3.000000000000000000000000`
  exactly (`charpoly(3) == 0` True); the smallest positive root of `det(I − κB)` is
  `0.333333333333333314829616 = 1/3` to better than 1e−40 at all three levels.
* Block (3), the Wilson bare mass:

| mode | x | κ = 1/x | κ/κ_c = 3u | a·m = (x−3)/2 |
|---|---:|---:|---:|---:|
| photon | 3.000000000000 | 0.333333333333333 | 1.000000000000000 | **0.000000000000** |
| electron anchor | 1.000000000000 | 1.000000000000000 | 3.000000000000000 | −1.000000000000 |
| α saddle z* | 137.035999084000 | 0.007297352569284 | 0.021892057707851 | 67.017999542000 |
| muon | 206.768282708467 | 0.004836331698948 | 0.014508995096844 | 101.884141354234 |
| tau | 3477.228275323682 | 0.000287585375713 | 0.000862756127140 | 1737.114137661841 |

* Block (4): free 4d Wilson `κ_c = 1/24 = 0.041666666667`; Brandt `κ_c = 1/3 = 0.333333333333`;
  ratio `8 = rank(E_8) = 2Z_A/n_c` (True).
* Block (5): the spectrum of `L = 3I − B = H₀` at 167 runs from `0.000000000000000` (the photon) to
  `5.548915521291711`; `n_c(3−λ)/2` is receipt 142's Wilson mass, `0` at the photon and `8.323373281938`
  at the deepest cuspidal mode.
* Block (6): `z^{15}\det(I − B/z) − \operatorname{charpoly}(B)(z) = 0` over ℚ[z].

**Verdict: HOLDS.** Chapter 10's Dirac sector *is* the Grassmann sector the audit says is missing, as an
operator: the audit's kernel is `(bare mass)·I + (hopping)·(Chapter 10's Laplacian)`, the hopping parameter
is `κ = u = φ^{−n} = m_e/m`, the critical hopping is the Perron eigenvalue `κ_c = 1/n_c = 1/3` at every
level, and the chiral (massless) limit `κ → κ_c` is exactly the photon `x = 3`, `s = 1`, `1 − 3u = 0`. The
leptons sit at `κ/κ_c = 0.0145090` (muon) and `0.00086276` (tau) — deep in the sub-critical, heavy-quark
region of the Wilson phase diagram. What Chapter 10 does *not* supply is the *law* `κ = φ^{−n}` linking the
hopping to the modulus; that item of the audit's list survives untouched.

### C3 (Mandate C(c)) — the Dirac resonance at 167 and 263 versus the lepton temperatures

**Hypothesis, stated before the run.** §10.5 predicts 4 chiral vertices at `p ≡ 11 (mod 12)` (both `j=0`
and `j=1728` supersingular), 2 at `197 ≡ 5`, 0 at `349 ≡ 1`; the count is observable as the number of
entries with `B[i,j] ≠ B[j,i]`. I expected that to check out. On the temperatures I expected
**NO RELATION**: §7.3.1c already says `s_μ` and `s_τ` are "not recognisable numbers", and the Dirac
resonance is a congruence on `p` while `s` is set by the mass, so a relation would be a surprise.

**Receipt.** `10_sm_lagrangian/sage/15_dirac_resonance_vs_lepton_temperature.sage`,
output `_out/15_dirac_resonance_vs_lepton_temperature.{txt,json}`.

**Numbers.**

| name | p | p mod 12 | mod 3 | mod 4 | H(p) | asym entries | j=0 / j=1728 ss | λ_max |
|---|---:|---:|---:|---:|---:|---:|---|---:|
| vacuum | 167 | 11 | 2 | 3 | 15 | **4** | True/True | 3.0000 |
| electron | 197 | 5 | 2 | 1 | 17 | **2** | True/False | 3.0000 |
| muon | 263 | 11 | 2 | 3 | 23 | **4** | True/True | 3.0000 |
| tau | 349 | 1 | 1 | 1 | 29 | **0** | False/False | 3.0000 |
| quartet | 347 | 11 | 2 | 3 | 30 | 4 | True/True | 3.0000 |
| quartet | 359 | 11 | 2 | 3 | 31 | 4 | True/True | 3.0000 |
| bosonic | 107 | 11 | 2 | 3 | 10 | 4 | True/True | 3.0000 |

Temperatures: `s_α = 7.098257450380833333`, `s_μ = 7.691803595388175374`,
`s_τ = 11.763721827173526435`, `s_photon = 1`. Differences: `s_μ − 1 = 6.691803595388175374`,
`s_τ − s_μ = 4.071918231785350173`, `s_μ − s_α = 0.593546145007341597`,
`s_τ − s_α = 4.665464376792692214`; ratios `s_μ/s_α = 1.083618571058661217`,
`s_τ/s_μ = 1.529384062045834991`. Nearest framework integer: `s_α → b = 7` at 0.0983,
`s_μ → b = 7` at 0.6918, `s_τ → Z_A = 12` at 0.2363. `algdep` at degrees 2, 3, 4 with height bound
`10^6`: **none found** for any of the three.

**Verdict on the resonance: HOLDS** — the chapter's chiral counts 4/2/4/0 are exactly the asymmetric-entry
counts, and the congruence conditions `p ≡ 2 (mod 3)` and `p ≡ 3 (mod 4)` reproduce them.
**Verdict on a temperature relation: NO RELATION FOUND** — the Dirac congruence does not show in `s`, and
`s_α`, `s_μ`, `s_τ` admit no algebraic relation of degree ≤ 4 and height ≤ 10⁶. This is consistent with
§7.3.1c ("no closed form is claimed") and is recorded so it is not re-tried. Second method for the negative:
the nearest-integer scan over ten framework constants leaves gaps of 0.098–0.692, and the independent
identity `n\log\varphi/\log2 = s + \log_2(1+2^{1-2s})` reproduces `7.691871089699398034` and
`11.763722065810776840` from the depths alone, giving the same non-recognisable numbers by a second route.

### C4 (Mandate C(d)) — the 122

**Hypothesis, stated before the run.** Chapter 6 line 684 reads the rhs slot as `g(-1) = 137 - H = 122`, so
I expected `122` to be exactly `137 − H(167)` and the "coincidence with `g(−1)`" to be an identity, not a
coincidence — but I expected to have to *check* whether `122` is forced by the saddle or merely matched to it,
since §10.9 lists it as open.

**Receipt.** `11_gamma_eff_is_the_banach_potential.sage` (1) and (2); cross-read against
`06_alpha/chapter.md:642, 684, 819, 860, 1360` and `06_alpha/sage/10_saddle_effective_action.sage`.

**Numbers.** `122 + H = 137`; `137 − H = 122`; `N_{B_6} − b − H = 144 − 7 − 15 = 122`; the polynomial
identity is exact (`0` over ℚ[z]). With shift `122` the saddle lands on the Banach fixed point at `δ = 0`
to `0.000e+00` at 400 bits; with shift `122 + δ` it lands on `α^{-1}` to `9.914e−119`. Chapter 6's rhs slot
2 is `σ₁σ₃ + 1 − H = 4·34 + 1 − 15 = 122`, the same integer, and Chapter 6 §6.8.2 carries it as the Lean
constant `saddle_shift = 137 − 15 = 122` (`native_decide`).

**Verdict: HOLDS — exact identity, not coincidence.** `122` is forced: it is the backbone minus the class
number, i.e. the `H log z` subtraction of the audit written into the leading-log coefficient. Open Problem
`open:gamma-eff-122` is answered.

### C5 (extra, forced by C1) — the Ihara variable is the fugacity, and the sign of log ζ

**Hypothesis, stated before the run.** The Bass/Hashimoto substitution `z = 1/t + qt` of §10.1.4 and the
temperature substitution `x = 2^s + 2^{1−s}`, `t = 2^{−s}` of receipt 77 are the same change of variable at
`q = 2`; the Ramanujan bound should appear as all cuspidal Bass roots lying on `|t| = 1/\sqrt q`, whose image
under `z = 1/t + 2t` is the Deligne segment `[−2\sqrt2, 2\sqrt2]`, i.e. the critical line `s = 1/2`.

**Receipt.** `10_sm_lagrangian/sage/13_ihara_variable_is_the_fugacity.sage`,
output `_out/13_ihara_variable_is_the_fugacity.{txt,json}`.

**Numbers.** Bass identity `det(I − tB + 2t²I) = t^H P(1/t + 2t)` **True** at 167, 263, 349.
`z = 1/t + 2t = 2^s + 2^{1−s}` to `≤ 3.8e−88` at the photon, the α saddle, the muon and the tau.
Factorisation at 167: `(t−1)(t−1/2)` times a quartic times a degree-24 factor; **28 of the 30 roots lie
exactly on `|t| = 1/\sqrt2 = 0.707106781186547573`** (to 1e−30), the other two being the Eisenstein
`t = 1` and `t = 1/2 = 1/q`. Sample images of that circle under `z = 1/t + 2t`: `2.828427124746190`,
`2.482178322254982`, `1.528205697480359`, `0.200075019925572`, all real, imaginary part ≤ 1e−90.
At the α saddle: `log P(z*) = 73.773129578702906883`, `log det(I − tB + 2t²I) = −0.028927500598602059`,
`−H log t = 73.802057079301505382`, and `log det(Bass) − H log t − log P(z*) = 0.000e+00`;
`log ζ(t*) = 0.029326981490175551`; the corrected rewrite of §10.1.4 reproduces Γ_eff(z*) exactly.
`(\sum_{ij}B_{ij})/2 − H = 15/2`.

**Verdict: HOLDS for the change of variable and the Ramanujan circle; the displayed §10.1.4 identity is
WRONG in sign and variable** (corrected sentence in B3).

### C6 (second method for C5's negative) — the two non-backtracking counts

**Hypothesis, stated before the run.** If §10.4.3's `\sum_k N_{B_k}u^k/k = \log\zeta` were right, the
coefficients of `t\,d/dt\log\zeta` would be `N_{B_k}`. I expected them not to be, because
`\sum_k \operatorname{Tr}p_k(B)\,t^k = \operatorname{Tr}M(t)^{-1}` is a resolvent, not a log-derivative —
but a negative must be re-checked by a second method before it is reported, so three code paths per
sequence.

**Receipt.** `10_sm_lagrangian/sage/14_two_nonbacktracking_counts.sage`,
output `_out/14_two_nonbacktracking_counts.{txt,json}`.

**Numbers.** `N_{B_k}` by matrix recursion, by `[t^k]\operatorname{Tr}M(t)^{-1}`, and by the spectral sum:
**all three agree** for `k = 0..16`. Ihara `N_k` by log-derivative series, by
`\operatorname{Tr}T_k + (E-V)(1+(-1)^k)`, and numerically at 300 bits: **all three agree** for `k = 1..16`.

| k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| N_{B_k} | 4 | 20 | 18 | 38 | 60 | 144 | 264 | 446 | 1150 | 1762 |
| N_k (Ihara) | 4 | 5 | 10 | 13 | 24 | 83 | 144 | 173 | 622 | 885 |

`B` has 4 entries with `B[i,j] ≠ B[j,i]`. Note `N_7(\text{Ihara}) = 144 = N_{B_6}` — recorded as data, no
reading attached.

**Verdict: the §10.4.3 sentence is WRONG** (three independent paths per sequence; corrected sentence in B4).

### C7 (extra, forced by A11) — the two second derivatives

**Hypothesis, stated before the run.** §10.2.3's `F''` and §10.1.1's `Γ_eff''` are second derivatives of two
different antiderivatives of the same Banach residual; I expected them to differ in sign and magnitude and
to be linked by the metric factor `z`, and I expected §10.2.3's sector percentages to reproduce.

**Receipt.** `10_sm_lagrangian/sage/16_two_second_derivatives.sage`,
output `_out/16_two_second_derivatives.{txt,json}`.

**Numbers.** At the common root `β* = 137.035999083999996628335794`:
`Γ_eff′ = 0.000e+00`, `V_α′ = −2.148e−91`; `Γ_eff″ = −0.007299192795868621359834`;
`V_α″ = 1 + Tr[B(βI−B)^{-2}] = 1.000252177288591726167510`; `Tr[B(βI−B)^{-2}] = 2.521772885918088e−04`;
`Tr[(βI−B)^{-2}] = 8.023074512386852e−04`. The link `−P(z)zΓ′(z) − P(z)V′(z) = 0` over ℚ(z) — exact.
Three curvatures: Γ_eff(167) `−0.007299192795868621`; V_α(167) `+1.000252177288591726`;
V_lepton(muon) `+1.001449243087769281`; V_lepton(tau) `+1.000302920890689951`.
Sector shares of `Tr[B(β*I−B)^{-2}]`: Eisenstein `+66.217 %` (1.669853391645495e−04), orbit-a
`−20.205 %` (−5.095324832879961e−05), orbit-b `+53.988 %` (1.361451977560589e−04) — the chapter's table
(66.2, −20.2, 54.0) reproduced.

**Verdict: HOLDS** — the formula and the table are right, the attribution is not (B5).

---

## (D) Proposed insertions — exact text, tiers, and where. NOT applied.

### D1 — §10.1.1, after the sentence defining 122 (line 64), a new paragraph

> **Where the 122 comes from (2026-09-06; receipt `10_sm_lagrangian/sage/11_gamma_eff_is_the_banach_potential.sage`).**
> The leading-log coefficient is not an input. Multiply the saddle condition by $z$: since
> $\operatorname{Tr}[z(zI-B)^{-1}] = H + \operatorname{Tr}[B(zI-B)^{-1}]$, the identity
> $z P'(z) - H P(z) = P(z)\operatorname{Tr}[B(zI-B)^{-1}]$ holds in $\mathbb{Q}[z]$ and
> $$z\,\Gamma_{\text{eff}}'(z) = 0 \iff z \;=\; \bigl(122 + H(167)\bigr) + \operatorname{Tr}\!\bigl[B(zI-B)^{-1}\bigr]
> \;=\; 137 + \operatorname{Tr}\!\bigl[B(zI-B)^{-1}\bigr].$$
> So $122 = 137 - H(167) = 137 - 15$: the leading-log coefficient is the $\alpha$ backbone minus the class
> number, which is exactly the $H\log z$ subtraction that converts $\det(zI-B)$ into $\det(I - B/z)$. It is the
> same integer Chapter 6 carries as the rhs slot $g(-1) = \sigma_1\sigma_3 + 1 - H = 122$ (§6.4.2) and as the
> Lean constant `saddle_shift` (§6.8.2). Two consequences. First, the saddle *equation* is the lepton Banach
> equation of Chapter 7 §7.3.1c, $n = b + \delta + c[\operatorname{Tr}(x(xI-B)^{-1}) - H]$, at $c = 1$ with the
> linear coordinate $x = z$ and the backbone $b + \delta \to 122 + H$. Second, with the shift exactly $122$ the
> saddle is $137.031867026725507230366929434240$, which is the Chapter 6 Banach fixed point with the vacuum
> digits off ($\delta = 0$) to $0$ at 400 bits; $\alpha^{-1} = 137.035999084$ is the saddle of the same action at
> shift $122 + \delta$, $\delta = 0.004133099319359346$ — the "$E_8$ vacuum correction" the receipt prints is
> exactly $\delta$. *[theorem for the identity; computation, 400 bits, for the saddle]*
> `view:the-122-is-the-class-number-subtraction`.

Tier: **theorem** (identity) + **computation** (numbers).

### D2 — new §10.1.1b, immediately after §10.1.1

> ### 10.1.1b The effective action is a one-loop Grassmann determinant with a Gamma-function tree {#sec:gamma-eff-is-grassmann}
>
> The saddle of $\Gamma_{\text{eff}}$ is a *maximum*: $\Gamma_{\text{eff}}''(z^*) = -0.007299$. The functional
> that *descends* to it is $-\Gamma_{\text{eff}}$, and using $122 = 137 - H$,
> $$-\Gamma_{\text{eff}}(z) \;=\; z \;-\; 137\log z \;-\; \log\det\!\bigl(I - B/z\bigr),$$
> exactly (checked to $4\times10^{-118}$). This is the constructive auxiliary action of the 2026-09-06 cell-action
> audit, $A_{\rm eff} = \text{tree} - \log\det K$ with $K = I - uB$, $u = 1/z$, and the coefficient of
> $-\log\det K$ is $1$: **one complex Grassmann multiplet**, the Witten-index / Möbius-signed face of the
> conformal primon gas (Chapter 2 §\ref{sec:conformal-primon-gas}). A real boson would give $+\tfrac12\log\det K$;
> the lepton potential of §7.3.1c needs $-(c/\log\varphi)\log\det K$, so Chapter 10 is the member of that family
> at $c = \log\varphi$. Equivalently, before taking logs,
> $$e^{\Gamma_{\text{eff}}(z)} \;=\; z^{122}\,e^{-z}\,\det(zI - B)
> \;=\; z^{122}e^{-z}\!\int d\bar\chi\,d\chi\;e^{-\bar\chi(zI-B)\chi},$$
> a Grassmann partition function against a Gamma-function (Schwinger) measure — the same $e^{-\alpha_j A_j}$
> measure §10.4.3 reads as the Brandt heat kernel. The integral is exact:
> $\int_0^\infty z^{122}e^{-z}\det(zI-B)\,dz = \Gamma(123)\cdot 49\,236\,337\,454\,724\,545\,874\,032\,077\,556\,403
> = 4.8621\times10^{234}$, and the Gaussian saddle approximation gives $4.8592\times10^{234}$, a ratio of
> $0.99939$ — the saddle expansion of §10.1.3 is accurate to $6\times10^{-4}$ on the full integral.
>
> What the lepton sector adds to this, and Chapter 10 does not have, is exactly three items: the harmonic tree
> $\tfrac{\log\varphi}{2c}(n-b-\delta)^2$ in place of $e^{\nu} - 137\nu$ (curvatures at the root:
> $137.066$ here, $2.0883$ at the muon, $0.6710$ at the tau), the level-dependent inverse stiffness $c$
> ($3/13$ at $263$, $33/46$ at $349$), and the hopping law $u = \varphi^{-n}$ that makes the coordinate a mass.
> A Chapter-10-shaped action ($c = 1$, exponential tree) does *not* put a lepton at its saddle with a framework
> shift: the required $\Lambda_p = x_* - \operatorname{Tr}[B(x_*I-B)^{-1}]$ is $206.7569$ at $263$ and $3477.2274$
> at $349$, no integer. *[theorem for the rewrite and the Berezin integral; computation for the numbers]*
> `view:gamma-eff-is-one-grassmann-multiplet`.

Tier: **theorem** for the algebra, **computation** for the numbers, **identification** for "the Grassmann
sector of the audit is this term".

### D3 — §10.3.2, replacing nothing, appended after the $\kappa_c$ bullet (line 843)

> **The Brandt graph's own critical hopping, and the lepton hopping parameter (2026-09-06; receipt
> `10_sm_lagrangian/sage/12_wilson_hopping_is_the_lepton_kernel.sage`).** $1/24$ is the free four-dimensional
> Wilson value at $d = 4$, $r = n_c = 3$. The *graph's* Wilson determinant is
> $\det(I - \kappa B) = \kappa^{H}P(1/\kappa)$, and its first zero is at
> $$\kappa_c \;=\; \frac{1}{\lambda_{\max}} \;=\; \frac{1}{q+1} \;=\; \frac{1}{n_c} \;=\; \frac13,$$
> exactly, at $p = 167$, $263$ and $349$ (the Perron eigenvalue is exactly $3$ at every level, the Eisenstein
> photon). The two critical hoppings differ by $(1/3)/(1/24) = 8 = \operatorname{rank}(E_8) = 2Z_A/n_c$.
> This identifies the lepton kernel of §7.3.1c as a Wilson fermion on the isogeny graph: with
> $u = \varphi^{-n} = m_e/m$,
> $$K \;=\; I - uB \;=\; (1-3u)\,I \;+\; u\,L, \qquad L = 3I - B,$$
> an exact identity over $\mathbb{Q}[u]$ at all three levels — **bare mass times the identity plus hopping times
> the Chapter 10 Laplacian of §10.2.1**, whose kernel is the photon. The hopping parameter is the inverse mass
> ratio, $\kappa = m_e/m$; the Ward factor of the audit is $1 - 3u = 1 - \kappa/\kappa_c$; the Wilson bare mass in
> lattice units is
> $$a\,m_W \;=\; \tfrac12\bigl(\kappa^{-1} - \kappa_c^{-1}\bigr) \;=\; \tfrac12\,(x - 3),$$
> which vanishes **exactly at the photon** $x = 3$, i.e. at $s = 1$ in the temperature coordinate
> $x = 2^s + 2^{1-s}$ — the chiral limit of the Wilson operator and the Bose–Einstein threshold of Chapter 4
> §4.5.2d are the same point. The leptons sit at $\kappa/\kappa_c = 0.0145090$ (muon) and $0.00086276$ (tau),
> deep in the sub-critical region; the $\alpha$ saddle at $0.0218921$. Receipt
> `experiments/sage/ch13_engagements/142_wilson_dirac_geodesic_selector.sage`'s Wilson mass
> $M_W(\lambda) = n_c(3-\lambda)/2a$ is the same operator $L$: its spectrum at $167$ runs from $0$ at the photon
> to $5.5489$ at the deepest cuspidal mode. What is *not* supplied by the Wilson reading is the law
> $\kappa = \varphi^{-n}$ itself. *[theorem for the affine identity and $\kappa_c$; computation for the values;
> identification for "the lepton kernel is a Wilson fermion on $B_2(p)$"]*
> `view:lepton-hopping-is-the-wilson-parameter`.

Tier: **theorem** for the algebra and `κ_c`; **computation** for the table; **identification** for the reading.

### D4 — §10.1.4, appended (the corrected Ihara statement, B3 + C5)

> **The Ihara variable is the fugacity, and the sign (2026-09-06; receipt
> `10_sm_lagrangian/sage/13_ihara_variable_is_the_fugacity.sage`).** Stated exactly, with the Ihara variable $t$
> and $z = t^{-1} + qt$ (Bass–Hashimoto: $\det(I - tB + qt^2I) = t^{H}P(z)$, verified over $\mathbb{Q}[t]$ at
> $167$, $263$, $349$),
> $$\Gamma_{\text{eff}}(z) \;=\; -z + 122\log z \;-\;\Bigl[\log\zeta_{\text{Ihara}}(t) + (E-V)\log(1-t^2) + H\log t\Bigr],$$
> so the effective action is minus $\log\zeta$ plus elementary terms; $\log\zeta$ carries $-\log\det$ where
> $\Gamma_{\text{eff}}$ carries $+\log P$. That change of variable is the temperature substitution of Chapter 7
> §7.3.1c: at $q = 2$, $t = 2^{-s}$ gives $z = 2^s + 2^{1-s}$ — the **Ihara variable of the lattice gauge
> partition function is the fugacity of the conformal primon gas**, and the $\alpha$ saddle sits at
> $s_\alpha = 7.098257450380833$, $t = 0.0072981299$, against the photon at $s = 1$ and the electron anchor at
> $s = \tfrac12 + 1.7448i$ on the critical line. The Deligne bound appears here as a circle: at $167$, $28$ of the
> $30$ roots of $\det(I - tB + 2t^2I)$ lie exactly on $|t| = 1/\sqrt{q} = 0.70710678118$ (the other two are the
> Eisenstein $t = 1$ and $t = 1/q = 1/2$), and $z = 1/t + 2t$ maps that circle onto the real segment
> $[-2\sqrt2, 2\sqrt2]$ — **the Ramanujan circle of the Ihara zeta is the critical line $s = \tfrac12$**. One
> caveat belongs with the identity: $B_2(167)$ is not symmetric (four entries, §10.3.3), so the Ihara exponent
> $E - V = (\sum_{ij}B_{ij})/2 - H = 15/2$ is a weighted half-integer, not an edge count.
> *[theorem for Bass–Hashimoto and the change of variable; computation for the roots and the numbers]*
> `view:ihara-variable-is-the-fugacity`.

Tier: **theorem** + **computation**.

### D5 — §10.4.3, appended after the "sum over all diagrams" sentence (line 1150)

The corrected-sentence text of **B4** above, verbatim, tiered *[computation, three independent paths per
sequence]*.

### D6 — §10.2.3, appended after line 743

The corrected-sentence text of **B5** above, verbatim, tiered *[theorem for the link identity; computation
for the numbers]*.

### D7 — §10.5, appended after the Dirac-resonance table (line 1175)

> **Verified from the matrix (2026-09-06; receipt
> `10_sm_lagrangian/sage/15_dirac_resonance_vs_lepton_temperature.sage`).** The chiral-vertex count is the number
> of entries with $B_2(p)[i,j] \neq B_2(p)[j,i]$: it is $4$ at $167$ and $263$, $2$ at $197$, $0$ at $349$, exactly
> as the $j = 0$ ($p \equiv 2 \bmod 3$) and $j = 1728$ ($p \equiv 3 \bmod 4$) conditions require; the colour
> quartet $347$, $359$ and the bosonic level $107$ also carry $4$. The resonance does **not** show in the level's
> temperature: $s_\alpha = 7.0983$ at $167$, $s_\mu = 7.6918$ at $263$, $s_\tau = 11.7637$ at $349$, with
> $s_\tau - s_\mu = 4.0719$ and $s_\mu - 1 = 6.6918$; `algdep` at degrees $2$, $3$ and $4$ with height bound
> $10^6$ finds nothing for any of the three, and the nearest framework integer is $0.098$–$0.692$ away. A clean
> negative, recorded so it is not re-tried: the Dirac congruence is a condition on $p$, the temperature is set by
> the mass, and no relation links them. *[computation]*

Tier: **computation** (both the positive verification and the negative).

### D8 — §10.9, two edits

> - **Open Problem `open:gamma-eff-122` — closed 2026-09-06.** $122 = 137 - H(167)$ is forced by the saddle
>   identity (§10.1.1, receipt 11).
> - **Open Problem `open:ihara-lagrangian-lean`** — the identity to be ported is the corrected one of §10.1.4
>   (the Bass–Hashimoto change of variable plus the sign), not $\Gamma_{\text{eff}} = \log\zeta$ as previously
>   displayed.

---

## (E) The single strongest connection

**Chapter 10's effective action already *is* the auxiliary Grassmann action the 2026-09-06 cell-action audit
says is missing — at the vacuum level, at $c = \log\varphi$, in the log coordinate — and its leading-log
coefficient is exactly the audit's $H\log x$ subtraction.**

The number: multiplying §10.1.2's saddle condition by $z$ gives, as an identity in $\mathbb{Q}[z]$,

$$z \;=\; \bigl(122 + H(167)\bigr) + \operatorname{Tr}\!\bigl[B(zI-B)^{-1}\bigr] \;=\; 137 + \operatorname{Tr}\!\bigl[B(zI-B)^{-1}\bigr],
\qquad 122 = 137 - H = 137 - 15,$$

which is the lepton fixed point $n = b + \delta + c\,[\operatorname{Tr}(x(xI-B)^{-1}) - H]$ at $c = 1$; and

$$-\Gamma_{\text{eff}}(z) \;=\; z - 137\log z - \log\det\!\bigl(I - B/z\bigr)$$

to $3.966\times10^{-118}$ — the audit's $A_{\rm eff} = \text{tree} - \log\det K$, $K = I - uB$, $u = 1/z$,
with the coefficient of $-\log\det K$ equal to $1$: one complex Grassmann multiplet, the fermionic sign, not
the boson's $+\tfrac12$. With the shift $122$ the saddle is $137.031867026725507230366929434240$ = the Chapter 6
Banach fixed point at $\delta = 0$ (difference $0$ at 400 bits); with $122 + \delta$ it is $\alpha^{-1}$.

Tier: **theorem-grade** for the two identities (finite-dimensional algebra over $\mathbb{Q}$, and an exact
rewrite of logarithms); **computation-grade**, 400 bits, for the saddle values; **identification-grade** for
the reading "the Grassmann sector the audit asks for is this term". Receipt:
`10_sm_lagrangian/sage/11_gamma_eff_is_the_banach_potential.sage`, blocks (1), (2), (4);
output `10_sm_lagrangian/sage/_out/11_gamma_eff_is_the_banach_potential.txt`.

The runner-up, and the sharpest test proposed for this chapter, is C2: the lepton kernel is a Wilson fermion
on the isogeny graph, $K = (1-3u)I + uL$ with $L$ Chapter 10's own Laplacian, hopping $\kappa = u = m_e/m$,
critical hopping $\kappa_c = 1/n_c = 1/3$ exactly at $167$, $263$, $349$, Wilson bare mass
$a\,m_W = \tfrac12(x-3)$ vanishing exactly at the photon $x = 3$, $s = 1$. Muon $\kappa/\kappa_c = 0.0145090$,
tau $0.00086276$, $\alpha$ saddle $0.0218921$. Tier: theorem for the algebra and $\kappa_c$, computation for
the values, identification for the reading.

---

## Receipts written by this dispatch

| receipt | output | what it establishes |
|---|---|---|
| `10_sm_lagrangian/sage/11_gamma_eff_is_the_banach_potential.sage` | `_out/11_….txt`, `_out/11_….json` | the saddle identity, $122 = 137-H$, the saddle at 400 bits, the temperature, the Grassmann sign, the lepton levels in the same shape, the Laplace form |
| `10_sm_lagrangian/sage/12_wilson_hopping_is_the_lepton_kernel.sage` | `_out/12_….txt`, `_out/12_….json` | $K = (1-3u)I + uL$; $\kappa_c = 1/3$ at three levels; the Wilson bare mass table; the two $\kappa_c$; $L = H_0$ |
| `10_sm_lagrangian/sage/13_ihara_variable_is_the_fugacity.sage` | `_out/13_….txt`, `_out/13_….json` | Bass–Hashimoto at three levels; $t = 2^{-s}$; 28/30 roots on the Ramanujan circle; the corrected $\log\zeta$ rewrite |
| `10_sm_lagrangian/sage/14_two_nonbacktracking_counts.sage` | `_out/14_….txt`, `_out/14_….json` | the two walk-count sequences, three independent paths each (the second-method check of C5's negative) |
| `10_sm_lagrangian/sage/15_dirac_resonance_vs_lepton_temperature.sage` | `_out/15_….txt`, `_out/15_….json` | chiral counts 4/2/4/0 from the matrix; the temperatures; the algdep negative |
| `10_sm_lagrangian/sage/16_two_second_derivatives.sage` | `_out/16_….txt`, `_out/16_….json` | $\Gamma''_{\rm eff}$ vs $V''_\alpha$; the link identity; the §10.2.3 sector table reproduced |

No file outside `10_sm_lagrangian/sage/` and this report was created or modified.
