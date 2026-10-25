# CONNECT_CH06 — Chapter 6 (α) against the 2026-09-06 chemical-potential / lepton-Banach thread

Agent: Opus, Chapter 6 lane. Date 2026-09-06. Nothing in any chapter, note or write-up was edited;
nothing was committed; nothing under `16_riemann_hypothesis/` was touched.

---

## (0) What I read, in full, with line ranges

**Thread sources (all read whole, in the order given by the dispatch):**

| source | range | what it gave me |
|---|---|---|
| `07_mass_spectrum/chapter.md` §7.3.1 | lines 779–1008 | golden ladder, remainder table, Heegner rungs, Kohnen |
| `07_mass_spectrum/chapter.md` §7.3.1b Links 1–14 | lines 1009–1232 | Link 3b (regulator 5h₁h₂), Link 13 (GZ in gas variables), Link 14 (root number = (D/167)) |
| `07_mass_spectrum/chapter.md` §7.3.1c | lines 1233–1390 | the Banach equation in gas variables, eq. (lepton-banach-gas), the temperature table |
| `04_substrate/chapter.md` §4.5.2d | lines 4531–4818 | two-shell states, [111] Bloch odds, the 2026-09-06 paragraph on real vs imaginary chemical potentials |
| `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` | whole (7197 bytes) | F(n) = b + δ + c[Z_p−H], V(n), the HY conversion, the Ricci response |
| `cell_action_lepton_audit.md` | whole (12329 bytes) | the three failures of the scalar action, the Grassmann representation, the Ward mode, the Chapter-10 relation |
| `02_background_sm_precision/chapter.md` | lines 911–1050 | chemical potentials/fugacity, the conformal primon gas, the two routes at B₂(167) |
| `11_qm_brandt_arithmetic/sage/_out/137_chemical_potentials_and_heights.txt` | whole | Satake pairs at p=2, Reg = 5h₁h₂ = 0.124824235001, [111] odds block |
| `11_qm_brandt_arithmetic/sage/_out/137a_twisted_root_numbers.txt` | whole | root numbers and twisted central values at both places |
| `07_mass_spectrum/sage/_out/77_banach_variable_is_the_hecke_temperature.txt` | whole | x = 2^s + 2^{1−s}, the four modes' s |
| `experiments/sage/_out/cell_action_lepton_audit_check.txt` | whole | the six identity blocks |
| `experiments/sage/_out/lepton_banach_chemical_ricci.json` | both `rows` in full | n*, F′, certified intervals, Ricci response, euler_t, effective β at q=2 |

**My chapter, read whole:** `06_alpha/chapter.md`, lines 1–1390, in five passes —
1–180, 180–410, 410–620, 620–900, 900–1160, 1160–1390. Section map:
§6.0 (10–73), §6.1 (74–145: 6.1.1 at 76–131, 6.1.2 at 133–145), §6.2 (146–511: 6.2.1 148–176,
6.2.2 177–261, 6.2.2b 262–315, 6.2.2c 316–348, 6.2.2d 349–399, 6.2.3 400–485, 6.2.4 486–511),
§6.3 (512–607: 6.3.1 514–564, 6.3.2 565–582, 6.3.3 583–596, 6.3.4 597–607),
§6.4 (608–988: 6.4.1 610–626, 6.4.2 627–720, 6.4.3 721–744, 6.4.4 745–759, 6.4.5 760–773,
**6.4.6 774–899**, **6.4.7 900–988**), §6.5 (989–1012), §6.6 (1013–1151: 6.6.1 1027–1046,
6.6.2 1047–1063, 6.6.3 1064–1085, 6.6.4 1086–1104, **6.6.5 1105–1151**), §6.7 (1152–1179),
§6.8 (1180–1252), §6.9 (1253–1280), §6.10 (1281–1328), §6.11 (1329–1390).

**Chapter-6 Sage read:** `06_alpha/sage/05_chemical_potentials_pfaffian.sage` (whole — the
2026-09-06 corrected version, which now states "Its doubled phases generate Z/4, not the mod-3
constraint rows. The latter use the modular corner characters in receipt 98. The level-167 golden
orbit trace −1 is not an individual Hecke eigenvalue"), `10_saddle_effective_action.sage` (whole),
and the receipts §6.1/§6.3/§6.4/§6.5 cite: `_out/01_banach_iteration.txt`,
`_out/07_full_resolvent_contraction.txt`, `_out/04_vacuum_digits_e8_lattice.txt`,
`_out/13_closure_decomposition_check.txt`. Also read for the rebuild rule:
`experiments/sage/ch05_brandt/10_E197_curve_selection.sage`,
`notes/Turok Correspondance/notebooks/17_curve_E197_selects_the_tower.sage`,
`11_qm_brandt_arithmetic/sage/105_gz_normalisation_control_37a1.sage`,
`11_qm_brandt_arithmetic/sage/104a_gross_zagier_ingredients_167.gp` (the `mfsymbol`/`mfpetersson`
call pattern), `07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage`.

**Rebuild-rule statement.** Before writing anything I grepped `06_alpha/sage`,
`07_mass_spectrum/sage`, `11_qm_brandt_arithmetic/sage`, `experiments/sage` and
`notes/Turok Correspondance/notebooks` for `2^s`, `Hecke temperature`, `chemical`, `primon`,
`occupation`, and for the curve `[0,0,1,-5,4]`. The corpus files my new work stands on and extends,
by name: `07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage` (the temperature
coordinate and the HY occupation identity — I reuse both verbatim);
`06_alpha/sage/01_banach_iteration.sage`, `04_vacuum_digits_e8_lattice.sage`,
`07_full_resolvent_contraction.sage`, `10_saddle_effective_action.sage`,
`13_closure_decomposition_check.sage` (the α fixed point, digits, spectrum, saddle);
`11_qm_brandt_arithmetic/sage/137_chemical_potentials_and_heights.sage` (Satake pairs at p = 2, the
[111] odds, the regulator); `11_qm_brandt_arithmetic/sage/98/99/101` (corner characters, Weil
representation, the 4×3 table); `11_qm_brandt_arithmetic/sage/104/105` (the Gross–Zagier
normalisation and its 37a1 control); `experiments/sage/ch05_brandt/10_E197_curve_selection.sage`
(E₁₉₇'s selection and point counts); `experiments/sage/lepton_banach_chemical_ricci.sage` (the
lepton fixed points n*). No existing receipt computes s_α, the α equation's occupation split by
sector, the minimal polynomial of α⁻¹, E₁₉₇'s rank/L′/Heegner heights, or the corner-angle identity
for the [111] odds — that is what receipts 14–20 add.

---

## (A) The map — every place Chapter 6 touches the thread

| # | file:line | quoted sentence | relation | why (one sentence) |
|---|---|---|---|---|
| A1 | `06_alpha/chapter.md:27` | "$\alpha^{-1} = \underbrace{137}_{\text{cavity backbone}} + \underbrace{\operatorname{Tr}[B(\beta I - B)^{-1}]}_{\text{horizon resolvent}} + \underbrace{\delta}_{E_8\text{ vacuum digits}}$" | **EXTENDS** | This is the lepton equation `F(n) = b + δ + c[Z_p(x) − H]` of §7.3.1c with `b = 137`, `c = 1`, `x = β` and `H = 15`: Tr[B(βI−B)⁻¹] = Z₁₆₇(β) − H identically (receipt 14 (1), residual 7.5×10⁻¹²⁰). |
| A2 | `:78–81` | "$\alpha^{-1}$ is the **Banach fixed point** of the map $\beta \mapsto 137 + \operatorname{Tr}[B(\beta I - B)^{-1}] + \delta$" | **EXTENDS** | Same map class as the lepton Banach attractor; the only structural difference is the modulus-to-hopping rule, `u = 1/β` here versus `u = φ^{−n}` there (audit item 2). |
| A3 | `:89–91` | "the map is a contraction because $\beta = \alpha^{-1} \approx 137$ sits **far above every spectral pole** … the nearest pole is at $\beta = 3$" | **CONSISTENT** | In the place-2 temperature coordinate this is `s_α = 7.0982574503808333` versus the photon's `s = 1`; equivalently `u = 1/β* = 0.007297352569` ≪ 1/3, the audit's lepton domain `u < 1/3 ⟺ s > 1` (receipt 14 (2), (5)). |
| A4 | `:102–104` | "all 14 cuspidal eigenvalues satisfy the Deligne bound $\lvert\lambda_i\rvert \le 2\sqrt2$" | **ALREADY STATED** | This is §4.5.2d's "the Deligne bound *is* the statement that the massive modes' chemical potentials are imaginary": receipt 15 (5) lists all fourteen `μ = ½log2 ± iθ_a` with real θ, and the Eisenstein λ = 3 as the one non-tempered mode. |
| A5 | `:127–131` | "the Lipschitz denominator $132^2 = (Z_A\beta_0)^2$ … the Banach saddle IS the attractor point" | **CONSISTENT** | The contraction constant is `3/(β−3)²` = the photon-pole derivative alone; in gas words the only near-resonant mode is the parabolic one (already said in §6.6.5, line 1131). |
| A6 | `:262–315` §6.2.2b | "$R(q) = (q^2-3q+1) + \mathrm{Norm}(a_q(f_6))$ … $R(2) = -1 + (-1) = -2$" | **CONSISTENT** | The Ricci/Weyl split is on the same golden eigenvalue pair whose two places carry `h₁, h₂` in Link 3; the thread's Ricci *response* `dn*/dρ` has no α counterpart computed anywhere (see D4). |
| A7 | `:425–432` | "Deligne's theorem … guarantees $\lvert\lambda\rvert \le 2\sqrt q$ … $\Delta < 0$ is a **theorem**" | **CONSISTENT** | Same theorem that puts every cuspidal `s` on the critical line in the temperature coordinate; the frustration `b = 7 = 4q − (\text{trace})²` is the discriminant of the same quadratic that the substitution `x = 2^s + 2^{1−s}` inverts. |
| A8 | `:458–470` | "$\lvert\mu\rvert = \sqrt q$ … the graph-theoretic analogue of $\operatorname{Re}(s) = 1/2$" | **EXTENDS** | It is not an analogue but the literal statement in the thread's coordinate: `λ = 2√2 cos θ` with real θ is exactly `s = ½ + iθ/log 2` (receipt 14 (6), receipt 15 (5)). |
| A9 | `:516–523` | "$\operatorname{Tr}[B(\beta I-B)^{-1}] = \sum_k \sigma_k/\beta^k = \beta P'(\beta)/P(\beta) - 15$" | **ALREADY STATED** | Equals `−u ∂_u log det(I − uB)` at `u = 1/β`, the exact identity of §7.3.1c eq. (lepton-banach-potential) and of `cell_action_lepton_audit.md` block 1 (receipt 14 (1)). |
| A10 | `:530–541` | "the resolvent IS the lattice response function … its value at $\beta = 137$ is **how much one flip leaks**" | **EXTENDS** | It is the total occupation of the level-167 charged 2-gas at temperature `s_α`: `Σ_a N_a = 0.028663774701655514` plus the normalisation and Jacobian gives `0.031865984680638504` (receipt 14 (6), residual 7.5×10⁻¹²⁰). |
| A11 | `:565–582` §6.3.2 | "| photon (Eisenstein) | $3/(137-3)$ | $+0.0223881$ | golden (orbit-a) | $(2-137)/(137^2+137-1)$ | $-0.0071410$ |" | **EXTENDS** | The golden row splits over the two real places of ℚ(√5) with exactly the two Satake angles of receipt 137 block (1): `θ₂/π = 0.693856106095` (a₂ = −φ, matter place, term −0.011669577529713357) and `0.429881019551` (a₂ = 1/φ, antimatter place, term +0.004530444273365093) — receipt 20. |
| A12 | `:583–596` §6.3.3 | "the **first hop alone** dominates … $\sigma_1/137 = 0.0292$ is **92%** of the entire correction" | **CONSISTENT** | In the gas variables the first hop is the leading term of the high-temperature (`r = √2 t = 0.0103211143`) expansion of the occupation. |
| A13 | `:610–625` §6.4.1 | "$\delta = \sum_{k=1}^{8} c_k/240^k$ … $\delta = g(1/240)$" | **EXTENDS** | In the action `A(ν) = e^ν − (137+δ)ν − log det(I − e^{−ν}B)` the digits enter **only** as the shift `122 → 122 + δ` of the charge conjugate to the scale `ν = log β` (receipt 14 (4), 15 (2)). |
| A14 | `:632–641` §6.4.2 | "$A$ is the $\mathbb{Z}/12 = \mathbb{Z}/4\times\mathbb{Z}/3$ DFT functional matrix with $\det A = -768$" | **EXTENDS** | `1/3 − 1/4 = 1/12` is the same splitting that makes the [111] Gibbs bias `cot(π/3 − π/4) = cot(π/12) = 2+√3` (receipt 18 (1)); and `disc ℚ(√3) = 12 = Z_A`. |
| A15 | `:774–785` §6.4.6 | "they are the quantized phases of the $E_{197}$ conformal primon gas … $\theta_p = \arccos(a_p/2\sqrt p)$; rational $\theta/\pi$ occurs only at $p = 2$ … and the supersingular primes with $a_p = 0$" | **CONSISTENT** (and promotable) | Verified for `p < 10000` (only `a_p = 0` at 15 primes and `(2, −2)`) and proved by a Niven argument: rational `θ_p/π` forces `a_p² ∈ {0, p, 2p, 3p, 4p}`, so for prime `p` only `a_p = 0`, `(2,±2)`, `(3,±3)` (receipt 19 (1), (2)). |
| A16 | `:782–784` | "The doubled phases $e^{2i\theta_p}$ give exactly two evaluation points: $e^{2i\cdot 3\pi/4} = -i$ … and $e^{2i\cdot\pi/2} = -1$" | **CONSISTENT** | The two doubled phases generate `μ₄ ≅ ℤ/4`, cyclic of order 4, elements of order 1, 2, 4 (receipt 19 (3)). |
| A17 | `:798` | "**Orbit-b sector** (mod-3, prime 2): the period-3 component from $\theta_2 = 3\pi/4$." | **CONTRADICTS** | A doubled Satake phase of order 3 needs `a_p² = p`, impossible for prime `p`; so no elliptic curve over ℚ and no eigenvalue of B₂(167) supplies a period-3 doubled phase (receipt 19 (4), (5)). The corrected script 05 says the same in its docstring. |
| A18 | `:806–844` §6.4.6 | "the eight rows are the characters of $SL_2(\mathbb{Z})^{\mathrm{ab}} \cong \mathbb{Z}/12$ … sorted by corner … the photon and the gauge scalar on the time corner, colour on the space corner" | **EXTENDS** | The two corner cyclic factors are exactly the two cotangents that build §4.5.2d's Gibbs bias: `cot(π/4) = 1` from the time corner ℤ/4, `cot(π/3) = 1/√3 = cos θ_{111}` from the space corner ℤ/3 (receipt 18 (1)). |
| A19 | `:846–880` | "the eight digits fill [a $4\times3$ table] … the least-derived input … is now *seven margins and two moments*" | **CONSISTENT** | Unchanged by anything here; the margins are integers and δ's status as a chemical potential (A13) does not derive them. |
| A20 | `:900–940` §6.4.7 | "$\operatorname{Pf}(A_{\text{skew}}) = -621/16 = -n_c^3 H(263)/\sigma_1^2$ … a cross-level signal in a nominally level-167 matrix" | **CONSISTENT** | The thread's "the rung is local, the scale is global" is the same phenomenon read the other way: the muon level 263 appears inside the vacuum level's constraint matrix. |
| A21 | `:955–985` | "$(\mathbb{Z}/12, x^2/24) = \operatorname{disc}(A_3)\oplus\operatorname{disc}(A_2(-1))$ … the Gauss sum has $\lvert G\rvert^2 = 12$ and argument $2\pi/8$" | **EXTENDS** | Reproduced exactly (receipt 18 (3)); and `π/12 = 2π/24` makes the [111] Gibbs angle one step of the modulus 24 = \|Mp₂(ℤ)^ab\| that the same subsection names for η. |
| A22 | `:989–1011` §6.5 | "$\alpha^{-1} = 137 + 0.031\,866 + 0.004\,133 = 137.035\,999\,084\,000$" | **CONSISTENT** | Receipt 14 reproduces `res(β*) = 0.031865984680638504` and `δ = 0.004133099319359346` at 400 bits. |
| A23 | `:1029–1035` §6.6.1 | "four elastic modes of one crystal, **four condensation depths of one primon gas**, four Hecke frequencies of one operator" | **EXTENDS** | The depths are now numbers on one axis: `s_photon = 1`, `s_electron = ½ + 1.744837513313 i`, `s_α = 7.098257450381`, `s_μ = 7.691803595388`, `s_τ = 11.763721827174` (receipts 14, 17, and 77). |
| A24 | `:1122–1125` §6.6.5 | "the golden term … is the root-number-odd sector … the sector whose $L$-function vanishes at the centre (receipt 97)" | **EXTENDS** | Receipt 20 splits that term over the two places, whose central derivatives `L′(f₆^{σ_i},1)` are exactly the `h₁, h₂` of Links 3b/6/13. |
| A25 | `:1131–1137` §6.6.5 | "the photon sits at $s \in \{0,1\}$, the only mode off the principal line … every massive mode is principal by Deligne" | **ALREADY STATED** | This is the temperature coordinate of receipt 77, before that receipt existed: receipt 14 (5) confirms `1 − 3u = 0` exactly at `s = 1` and `s = 0`, and receipt 15 (5) puts every other mode on `Re s = ½`. |
| A26 | `:1207–1209` §6.8.2 | "$\Gamma_{\text{eff}}(z) = -z + \log P(z) + 122\log z$ has its **saddle point at $z = \alpha^{-1} = 137.035\,999\,084$**" | **CONTRADICTS** | The saddle with shift 122 is `137.031867026725507230366929434240`, the δ = 0 (geometry-only) fixed point; the saddle is at α⁻¹ only when the shift is `122 + δ` (receipt 14 (4), three independent methods). |
| A27 | `:1219–1229` §6.8.2 | "the Banach convergence IS the symmetry breaking … the Lipschitz constant $K = 1/5808$" | **CONSISTENT** | Unaffected. |
| A28 | `:1241–1252` §6.8.4 | "$G/\alpha = \varphi^{-214}\cdot 137$ … gravity sits at depth $2n_e = 214$ … the one-place *square*" | **CONSISTENT** | Same one-place-square convention Link 4 uses for `m² = h₁φ^{2n}`; the chapter already flags it as the square and not the norm. |
| A29 | `:1281–1327` §6.10 | "the base $240 = \lvert\Phi(E_8)\rvert$ … the remaining formalization: deriving that the encoding scheme *must* be positional base-$D_4$" | **EXTENDS** | Receipt 15 (7): α⁻¹ is an algebraic number of degree exactly 16 over ℚ, and the δ = 0 value is an algebraic *integer* of degree 16 — a closed-form statement §6.10 does not record. |
| A30 | `:1370–1382` §6.11 | "Sage certifies *what* the digits are … the 15-digit numerical value … inherently computation-grade" | **EXTENDS** | The value is not merely computable to arbitrary precision: it is the unique root above the spectrum of an explicit irreducible degree-16 integer polynomial (receipt 15 (7)), so "what the digits are" is now a statement about an algebraic number. |

---

## (B) Contradictions and errors, each with the exact corrected sentence I propose

Additive only — nothing deleted; each proposal is a replacement sentence plus, where useful, an added
clause. **Not applied.**

### B1 — §6.4.6, line 798: the mod-3 rows cannot come from a doubled Satake phase

**Present text (line 798):**
> - **Orbit-b sector** (mod-3, prime 2): the period-3 component from $\theta_2 = 3\pi/4$.

**Why it is wrong.** A doubled phase `e^{2iθ_p}` has order 3 iff `2θ_p ∈ {2π/3, 4π/3}` iff
`cos θ_p = ±1/2` iff `a_p = ±√p` iff `a_p² = p`, which for a prime `p` forces `p` to be a square.
So *no* elliptic curve over ℚ has a good prime whose doubled Satake phase is of order 3, and in
particular `θ₂ = 3π/4` doubles to `−i`, of order 4. The doubled phases of E₁₉₇ generate exactly
`μ₄ ≅ ℤ/4` (elements of order 1, 2, 4). The same holds for B₂(167): an order-3 doubled phase would
need an eigenvalue `λ = ±√2`, and `min_a |λ_a − √2| = 0.14513911445416830`,
`min_a |λ_a + √2| = 0.08789724789390634`. Receipt 19 (3), (4), (5). The 2026-09-06 correction to
`06_alpha/sage/05_chemical_potentials_pfaffian.sage` states the same conclusion in its docstring
("Its doubled phases generate Z/4, not the mod-3 constraint rows"), so the script and the chapter
text are currently out of step.

**Proposed corrected sentence (replacing line 798):**
> - **Orbit-b sector** (mod-3): the period-3 component. It is *not* a doubled Satake phase —
>   `e^{2i\theta_p}` has order 3 only if `a_p^2 = p`, impossible at a prime, so no good prime of
>   any elliptic curve over $\mathbb{Q}$ and no eigenvalue of $B_2(167)$ supplies one; the doubled
>   phases of $E_{197}$ generate $\mathbb{Z}/4 = \langle -i\rangle$ (2026-09-06, receipt
>   `06_alpha/sage/19_rational_satake_phases_and_the_mod3_rows.sage`). The $\mathbb{Z}/3$ comes
>   from the other corner: it is the character group of $\operatorname{Stab}(\rho)$ in the reading
>   below (receipt 98), and the primon-gas reading fixes only the two points $-1$ and $-i$ of the
>   $\mathbb{Z}/4$ factor. *[theorem for the impossibility; identification for the corner source]*

### B2 — §6.8.2, lines 1207–1209: the Chapter-10 saddle with shift 122 is the δ = 0 value

**Present text (lines 1207–1209):**
> The framework's effective action $\Gamma_{\text{eff}}(z) = -z + \log P(z) + 122 \log z$
> has its **saddle point at $z = \alpha^{-1} = 137.035\,999\,084$** (Chapter 10;
> `06_alpha/sage/10_saddle_effective_action.sage`).

**Why it is wrong, and by how much.** `Γ′_eff(z) = 0` with shift `k` is `z = (k + H) + [Z₁₆₇(z) − H]`,
i.e. the Banach equation with backbone `k + H = k + 15`. With `k = 122` that is the α equation with
`δ` set to zero, whose root is `137.031867026725507230366929434240` — checked three ways at 400
bits: Newton on `Γ′_eff`, direct Banach iteration with `δ = 0` (agreement `0.000e+00`), and the
largest real root of the monic integer polynomial `z^16 − 141z^15 + 527z^14 + 2373z^13 − 10353z^12
− 13745z^11 + 76084z^10 + 29838z^9 − 268570z^8 − 5068z^7 + 484134z^6 − 66499z^5 − 422936z^4
+ 87637z^3 + 138336z^2 − 39825z − 3294`. The gap to α⁻¹ is `0.004132057274477401`, which is δ up to
`1.042×10⁻⁶` (the resolvent moves too). Receipt 14 (4). The chapter's own script already prints
"saddle − Banach = … (the delta shifts the saddle)".

**Proposed corrected sentences (replacing lines 1207–1209):**
> The framework's effective action $\Gamma_{\text{eff}}(z) = -z + \log P(z) + (122 + \delta)\log z$
> has its **saddle point at $z = \alpha^{-1} = 137.035\,999\,084$** (Chapter 10;
> `06_alpha/sage/10_saddle_effective_action.sage`, `14_alpha_as_a_temperature_of_the_167_gas.sage`).
> The charge conjugate to the scale is $137 - H = 122$ shifted by the vacuum digits; with the bare
> $122$ the saddle is the geometry-only value $137.031\,867\,026\,725\,507$ of §6.3.4, and the
> digits move it to the closure. Setting $\Gamma'_{\text{eff}} = 0$ is exactly the Banach equation
> of §6.1.1, since $z\,P'(z)/P(z) = Z_{167}(z)$ and $122 + \delta + H = 137 + \delta$.
> *[theorem for the equivalence; computation for the two roots]*

### B3 — §6.5, line 993: the quoted relative error

**Present text (line 993, inside the closure display):**
> $= 137.035\,999\,084\,000 \qquad (\text{relative error } 1.6 \times 10^{-17})$

**What the receipts give.** At 400 bits the fixed point is `137.035999083999996628335793502629`; against
the truncated decimal `137.035999084` the absolute residual is `3.372×10⁻¹⁸` and the relative
residual `2.46×10⁻²⁰` (receipts 14 (1), 01). The quoted `1.6×10⁻¹⁷` is neither of those. Since
CODATA 2018 is `137.035999084(21)`, no residual below `1.5×10⁻¹⁰` relative is meaningful against the
measurement; the honest number is the one against the framework's own arbitrary-precision value.

**Proposed corrected parenthesis:**
> $= 137.035\,999\,084\,000$ (the 400-bit fixed point is $137.035\,999\,083\,999\,996\,628$;
> residual against the truncated CODATA decimal $3.4\times10^{-18}$, and CODATA's own uncertainty
> is $\pm 2.1\times10^{-8}$, so the match is limited by the measurement, not by the iteration).

### B4 — §6.4.6, lines 780–782: an assertion that is a theorem

Not an error — a tier that can be raised. "rational $\theta/\pi$ occurs only at $p = 2$ … and the
supersingular primes" is currently presented as an observation. It is a theorem (Niven): see D3.

### B5 — a stale-looking negative I re-checked and withdraw

My first pass computed `L′(E₁₉₇,1) = 0.78741118311882` from `E.lseries().deriv_at1()` and got a BSD
ratio of `1.000115` — an apparent 1.15×10⁻⁴ failure. That is an artifact of `deriv_at1`, which
returned the dyadic rational `26421135/2^25` (`algdep` degree 1, receipt 16 (5)). Recomputed with
Dokchitser at 100 digits, `L′(E₁₉₇,1) = 0.7873204700252105503466282243608` and the BSD ratio is
`0.999999999999999888977697537484`, i.e. `|ratio − 1| = 9.34×10⁻¹⁷` (receipt 16b (1), (2)). **No BSD
discrepancy.** Recorded so the first number is not re-used.

---

## (C) Sage tests — hypothesis before each run, then numbers, then verdict

All receipts are in `06_alpha/sage/`, outputs in `06_alpha/sage/_out/` as `.txt` + `.json`.
Working precision `RealField(400)` unless stated.

### C(a) — the α equation is the lepton equation; α⁻¹ is a temperature at the place 2

**Hypotheses, stated before the run.**
- H-a1: `Tr[B(βI−B)⁻¹] = Z₁₆₇(β) − H` with `H = 15` identically, so the α equation has the form
  `F(x) = b + δ + c[Z_p(x) − H]` with `b = 137`, `c = 1`, and the modulus equal to the resolvent
  variable itself (`x = β`, not `φ^n`). Predicted HOLDS.
- H-a2: `β* > 2√2`, so `s_α` is real and `> 1`; `u = 1/β* < 1/3`, the audit's lepton domain.
  Predicted HOLDS.
- H-a3: the three sector occupations sum to the resolvent. Predicted HOLDS.
- H-a4: the sign is the fermionic one, with coefficient exactly 1. Predicted HOLDS.
- H-a5: the exact action is `A(ν) = e^ν − (137+δ)ν − log det(I − e^{−ν}B)` with `ν = log β`, and
  `A = −Γ_eff` with shift `122 + δ`. Predicted HOLDS.

**Receipt.** `06_alpha/sage/14_alpha_as_a_temperature_of_the_167_gas.sage` →
`_out/14_alpha_as_a_temperature_of_the_167_gas.{txt,json}` (123 lines). Stands on receipts 01, 04,
07, 10, 13 and on `07_mass_spectrum/sage/77`.

**Numbers.**

```
delta                          = 0.004133099319359345713564835023
beta*  (400 bit)               = 137.035999083999996628335793502629
Tr[B(b*I-B)^-1] (matrix)       = 0.031865984680638503867555755278
sum_a lam/(b*-lam) (spectrum)  = 0.031865984680638503867555755278
Z_167(b*) - H                  = 0.031865984680638503867555755278
|matrix - spectrum|            = 4.841e-122      |Z-H - resolvent| = 7.503e-120
137 + delta + [Z-H] - b*       = 9.914e-119
```

Temperature at the place 2 (`x = 2^s + 2^{1−s}`, `t = 2^{−s}`, `r = √2 t`, `u = t/(1+2t²)`):

| quantity | value (30 digits) |
|---|---|
| `s_α` | `7.098257450380833333269947615918` |
| `β_HY = s_α − ½` | `6.598257450380833333269947615918` |
| `t = 2^{−s}` | `0.007298129922690562397524782767` |
| `r = √2 t = 2^{½−s}` | `0.010321114316629902141198016352` |
| `u = t/(1+2t²)` | `0.007297352569283801528021715654` |
| `1/β*` | `0.007297352569283801528021715654` (`|u − 1/β*| = 1.8×10⁻¹²²`) |
| `2^s + 2^{1−s} − β*` | `3.966×10⁻¹¹⁸` |
| `2^{s_α}` | `137.021402824154620248009450733662` |

Occupation of the level-167 gas at `s_α`, split by sector (30 digits):

| sector | closed form | value |
|---|---|---|
| Eisenstein (photon) | `3/(β*−3)` | `+0.022382046767300985828930137700` |
| golden (orbit-a) | `(2−β*)/(β*²+β*−1)` | `−0.007139133256348265295365695948` |
| wild (twelve orbit-b poles) | `β*Q_b′/Q_b − 12` | `+0.016623071169685782466629575538` |
| **total** | | `+0.031865984680638503867555755278` |
| `β* − 137 − δ` | | `+0.031865984680638503867555755278` |

Per-pole table (all fifteen, `λ` then `λ/(β*−λ)`, 30 digits) is in the receipt; the fifteen
Hartnoll–Yang charged-pair data at the place 2 (`θ_a/π` and the occupation `N_a`) are in block (6),
with

```
sum_a N_a                                        = 0.028663774701655514443032757299
[sum N_a + 4H t^2/(1+2t^2)]/[(1-2t^2)/(1+2t^2)]  = 0.031865984680638503867555755278
Z_167(b*) - H                                    = 0.031865984680638503867555755278   |diff| 7.479e-120
```

**Bosonic or fermionic sign — the answer.** The α term is `+[−u ∂_u log det(I − uB)]` at `u = 1/β`,
the *same* sign as the lepton's `+c[Z_p − H]`. Writing it as an action in `ν = log β`:

```
A(nu)   = e^nu - (137 + delta) nu - log det(I - e^{-nu} B)
A'(nu*) = 2.465e-118        A''(nu*) = 137.070556450688457061914959922433   (a minimum)
A(nu*)  = -537.027192668802285879792179912329
-[-z + log det(zI - B) + (122 + delta) log z] = -537.027192668802285879792179912329   |diff| 0.000e+00
```

so the determinant enters as `−log det K`, `K = I − uB` — precisely `Γ_F = −log det K` of one
complex Grassmann multiplet in `cell_action_lepton_audit.md` ("Constructive normalized action").
A commuting boson would give `+½ log det K`. **The Grassmann/Witten-index reading applies to α
verbatim, and more cleanly than to the leptons: the coefficient is exactly 1** — one complex
multiplet, no `c/log φ` stiffness, so the audit's item 4 ("a derived normalization `c/log φ`… `c` is
not an ordinary integer species count") is empty for α. Two differences from the leptons: the tree
term is `e^ν − (137+δ)ν` rather than the harmonic well `½(n−b−δ)²` (equivalently `A_α = −Γ_eff`,
the audit's Chapter-10 relation with the sign supplied), and the hopping law is `u = 1/β` rather
than `u = φ^{−n}` — the modulus *is* the temperature variable. The Ward mode behaves exactly as the
audit requires:

```
u = 1/b* = 0.007297352569283801528021715654
1 - 3u   = 0.978107942292148591079126163095
3u/(1-3u)= 0.022382046767300985828930137700  =  3/(b*-3) = 0.022382046767300985828930137700
u < 1/3 (lepton domain, s > 1): True ;  s_alpha > 1: True ;  1 - 3u = 0 at s = 1 and s = 0
```

i.e. the Eisenstein response of the Grassmann kernel is exactly §6.3.2's photon row, un-primed, and
α sits strictly inside the domain `u < 1/3` where the audit says no priming is appropriate.

**Verdict: HOLDS** — all five hypotheses, at residuals `10⁻¹¹⁸` to `10⁻¹²²`.

### C(b) — the digits δ against the gas

**Hypotheses, stated before the run.**
- H-b1: δ is a chemical-potential quantity in one precise sense — it shifts the charge conjugate to
  the scale — and in no other. Predicted HOLDS for the first half.
- H-b2: δ has **no** exact expression in the level-167 occupation numbers at `s_α`. Predicted
  NO RELATION FOUND.
- H-b3: the digit vector `c` has no relation to the fourteen Satake angles. Predicted NO RELATION.

**Receipt.** `06_alpha/sage/15_delta_against_the_gas.sage` → `_out/15_delta_against_the_gas.{txt,json}`
(122 lines).

**Numbers.** δ exactly:

```
delta = 22747610304954587/5503765708800000000
240^8 = 11007531417600000000 = 2^32 * 3^8 * 5^8
numerator 22747610304954587 = 13 * 1090627 * 1604413037
delta = 0.0041330993193593457135648350231349468231     1/240 = 0.0041666666666666666088425508007730968529
```

δ as the charge shift (block 2): `A(ν) = e^ν − (137+δ)ν − log det(I − e^{−ν}B) = −[−z + log det(zI−B)
+ (122+δ) log z]`, and `122 = 137 − H` is *itself* an rhs slot of the digit system
(`g(−1) = σ₁σ₃ + 1 − H = 122`, §6.4.2 line 636). So the grand-canonical charge of the α gas is the
digit system's own second constraint value, shifted by the digit series it constrains.

Ratios and `algdep` (degrees 1–8; minimum coefficient height over the eight degrees):

| ratio | value | min height, deg 1–8 |
|---|---|---|
| `δ/occ_total` | `0.129702545230638399686995398952` | `1.768×10⁵⁹` |
| `δ/occ_Eisenstein` | `0.184661365527910098505159908200` | `1.901×10⁵⁸` |
| `δ/occ_golden` | `−0.578935729443641911018403334310` | `1.779×10⁵⁸` |
| `δ/occ_wild` | `0.248636324609892850334702529835` | `1.286×10⁵⁹` |
| `δ/s_α` | `0.000582269570842009680060324950` | `1.154×10⁵⁹` |
| `δ/2^{−s_α}` | `0.566323066750176185024656660971` | `8.349×10⁵⁸` |

`lindep` at 400 bits. Positive controls first: `[occ_e, occ_g, occ_w, occ_t]` returns `[−1,−1,−1,1]`
height 1 residual `0.000e+00`; `[β*, 1, δ, occ_t]` returns `[−1, 137, 1, 1]` height 137 residual
`6.2×10⁻¹¹⁹` — i.e. `lindep` recovers the α equation itself. Every row containing both δ and a
constant column returns the trivial rational relation `5503765708800000000·δ = 22747610304954587`,
so those rows are **vacuous** and are reported as such in the receipt.

**Decisive second method (block 7).** δ is rational. β* is a root of the degree-16 polynomial
`(z − 122 − δ)P(z) − zP′(z)`, cleared to

```
5503765708800000000 z^16 - 776053712551104954587 z^15 + 2900575518978819818348 z^14
+ 13060822736357584227979 z^13 - 56982260696810186457786 z^12 - 75651511680876190504113 z^11
+ 418761658307095463751286 z^10 + 164226183712559050372444 z^9 - 1478193352975306036176742 z^8
- 27893312088301449545870 z^7 + 2664646048135911318429686 z^6 - 366007427055158925022850 z^5
- 2327816881059168702821037 z^4 + 482349666225422117756770 z^3 + 761394251182826214455331 z^2
- 219194839578698805286188 z - 18130018430265433773849
```

which is **irreducible over ℚ**, degree 16, with sixteen real roots — fifteen interlacing the
spectrum of B₂(167) and one at `137.03599908399999662834` (`|root − β*| = 9.9×10⁻¹¹⁹`). Hence
`β* ∉ ℚ`, hence `occ_e = 3/(β*−3)`, `occ_g = (2−β*)/(β*²+β*−1)` and `occ_w` are all irrational
(each generates ℚ(β*): `algdep(occ_e, 16)` is irreducible of degree 16), so **δ = q·occ_X with
q ∈ ℚ is impossible for every sector** — a theorem, not a numerical negative.

**Verdict.**
- H-b1 **HOLDS** *[theorem for the algebra, identification for the reading]*: δ is a chemical
  potential in exactly one sense — it is the shift of the charge `122` conjugate to the scale
  `ν = log β`, and it enters the α action nowhere else.
- H-b2 **NO RELATION FOUND**, re-checked by two methods (algdep heights ≥ 1.8×10⁵⁸; and the
  rationality/irreducibility argument, which makes the rational-multiple case impossible outright).
- H-b3 **NO RELATION FOUND**: `lindep` on the fourteen `θ_a/π` plus 1 returns height `9.9×10⁶` with
  residual `6.6×10⁻¹⁰³`, and on `[δ, four largest angles, 1]` height `5.7×10¹⁷` residual
  `2.3×10⁻⁹¹` — no relation at this precision (consistent with §2's Sato–Tate genericity of both
  sectors).

**One exact by-product of this test.** `arccos(3/(2√2)) = i·log√2` to `1.16×10⁻¹²⁰`, so the
Eisenstein mode's Satake "angle" is purely imaginary and its two chemical potentials are
`½log2 ∓ ½log2 = (log 2, 0)` — reproducing §4.5.2d's Eisenstein row `(log p, 0)` at `p = 2` from
Chapter 6's own photon pole. *[theorem; a two-line identity]*

### C(c) — E₁₉₇'s arithmetic against the electron anchor

**Hypotheses, stated before the run.**
- H-c1: E₁₉₇ = `EllipticCurve([0,0,1,-5,4])` has conductor 197, rank 1, root number −1,
  `L(E,1) = 0`, `L′(E,1) > 0`. Predicted HOLDS.
- H-c2: `θ₂ = 3π/4`, `θ₃ = θ₅ = π/2`; no other rational `θ_p/π` for `p ≤ 50`. Predicted HOLDS.
- H-c3: the Heegner points at `|D| ≤ 100` are integer multiples of the generator (rank one, so ℤ
  rather than ℤ[φ]). Predicted HOLDS.
- H-c4: **no** exact statement joins `L′(E₁₉₇,1)` or `ĥ(P)` to the electron's place in the ladder.
  Predicted NO RELATION FOUND.

**Receipts.** `06_alpha/sage/16_E197_arithmetic_and_the_electron_anchor.sage` (89 lines out) and
`06_alpha/sage/16b_E197_gross_zagier_in_the_gas_variables.sage` (62 lines out).

**Numbers.**

```
E = y^2 + y = x^3 - 5x + 4    Cremona 197a1    conductor 197   discriminant 197   c4 = 240
j = 13824000/197   torsion 1   rank 1   analytic rank 1   root number -1   modular degree 10
L(E,1)   = 0   (Dokchitser, 100 digits)
L'(E,1)  = 0.7873204700252105503466282243607565760612
Omega    = 5.669560422253030473882517981110
Reg = hat h(gen) = 0.138867991764401510490500868400     generator = (1 : 0 : 1)
prod c_p = 1     |Sha| = 1     |torsion| = 1
Omega Reg c Sha / t^2 = 0.787320470025210661368930686876      |L'/BSD - 1| = 9.341e-17
```

`a_p` and `θ_p/π` for `p ≤ 50` (excerpt; full table in the receipt): `p=2, a=−2, θ/π = 0.75`;
`p=3, a=0, 0.5`; `p=5, a=0, 0.5`; `p=7, a=−3, 0.6918754654787824`; `p=11, a=4, 0.2939628336996454`;
`p=13, a=−2, 0.5894561875110335`; `p=17, a=−8, 0.9220208696226306`; `p=19, a=−3, 0.6118239238231987`;
`p=23, a=−3, 0.6012574493718601`; `p=29, a=7, 0.2747966550584640`; `p=31, a=−10, 0.8549992289872979`;
`p=37, a=7, 0.3048477725015599`; `p=41, a=9, 0.2519409620524752`; `p=43, a=1, 0.4757055186576626`;
`p=47, a=−11, 0.7963678734205857`. Only 2, 3, 5 are rational.

Heegner discriminants with `|D| ≤ 100` (197 split) and the heights of `y_{K_D}`:

| D | h(D) | ĥ(y_K) | ĥ(y_K)/ĥ(gen) | n |
|---|---|---|---|---|
| −7 | 1 | 0.138867991764401510 | 1 | 1 |
| −15 | 2 | 0 | 0 | 0 |
| −19 | 1 | 0.138867991764401510 | 1 | 1 |
| −23 | 3 | 0.138867991764401510 | 1 | 1 |
| −24 | 2 | 0.138867991764401510 | 1 | 1 |
| −39 | 4 | 0.555471967057606042 | 4 | 2 |
| −40 | 2 | 0.555471967057606042 | 4 | 2 |
| −43 | 1 | 0.138867991764401510 | 1 | 1 |
| −47 | 5 | 0.138867991764401510 | 1 | 1 |
| −51 | 2 | 0.555471967057606042 | 4 | 2 |
| −55 | 4 | 0 | 0 | 0 |
| −59 | 3 | 0.555471967057606042 | 4 | 2 |
| −83 | 3 | 1.249811925879613650 | 9 | 3 |
| −88 | 2 | 0 | 0 | 0 |

So **every Heegner point of the electron curve below 100 is `n·P` with `n ∈ {0, 1, 2, 3}`** — the
rank-one, ℤ-coefficient analogue of receipt 109's ℤ[φ]-rung table on the golden surface, with the
three vanishing cases (`D = −15, −55, −88`) exactly the discriminants where the twisted central
value vanishes (`L(E⊗χ_D,1) = 0`, receipt 16b (4)) — Link 14's dichotomy on E₁₉₇.

Gross–Zagier in the thread's own normalisation (receipt 16b), with PARI `mfpetersson` via
`mfsymbol`, `⟨f,f⟩ = 0.005794237013551782784770427526`, index `[Γ(1):Γ₀(197)] = 198`:

| D | `L(E⊗χ_D,1)` | GZ = `√|D| L′L_D/(8π²·198·⟨f,f⟩)` | ĥ(y_K) | ratio |
|---|---|---|---|---|
| −7 | 1.20776590751936940826 | 0.02777359835288030140 | 0.13886799176440151049 | 5 |
| −19 | 0.73308610148297403963 | 0.02777359835288030140 | 0.13886799176440151049 | 5 |
| −23 | 0.66629701601177837578 | 0.02777359835288030140 | 0.13886799176440151049 | 5 |
| −39 | 2.04672490469844570171 | 0.11109439341152121949 | 0.55547196705760604196 | 5 |
| −40 | 2.02097891246421479394 | 0.11109439341152120562 | 0.55547196705760604196 | 5 |
| −43 | 0.48730128714681658630 | 0.02777359835288030140 | 0.13886799176440151049 | 5 |
| −47 | 0.46610402937912859267 | 0.02777359835288030140 | 0.13886799176440151049 | 5 |
| −59 | 1.66404770234449506106 | 0.11109439341152121949 | 0.55547196705760604196 | 5 |
| −83 | 3.15671409595058838349 | 0.24996238517592272999 | 1.24981192587961364993 | 5 |
| −24, −51 | 2.609…, 7.159… | 0.111…, 0.444… | 0.138…, 0.555… | 5/4 |
| −15, −55, −88 | 0 | 0 | 0 | — |

The constant is `κ = 5` uniformly wherever Sage's `point_exact` returned the point over a field of
degree `h(D)` (so that the sum over conjugates is the true trace `y_K`); at `D = −24, −51` it
returned a rational point of degree 1 while `h(D) = 2`, so the trace is twice it and the ratio is
`5/4 = 5/2²`. Receipt 105 calibrated the *same* formula on 37a1 with `κ = 1` and index 38. The two
data points give **`κ = deg(φ)/2`: 37a1 has `deg φ = 2` → `κ = 1`; 197a1 has `deg φ = 10` → `κ = 5`.**
This is a normalisation fact the thread's receipt 104/105 chain did not have, and it bears on the
open item Link 12 (ii) (the index of `y_{K_{−20}}` in `P`): the analogous constant on the golden
surface is the modular degree of `A_f`, which is not computed.

Against the electron anchor: `x = 1` gives `s = ½ + iτ_e`, `τ_e = arccos(1/(2√2))/log 2 =
1.74483751331308201138`, `cos²(τ_e log 2) = 0.125` exactly. E₁₉₇'s own place-2 exponent is
`α₂ = √2 e^{3iπ/4}`, i.e. `s₂ = ½ + i τ_E` with `τ_E = (3π/4)/log 2 = 3.39927010637039517249`.
`τ_E/τ_e = 1.94818719819697783180`, `algdep` degrees 1–8 min height `3.69×10⁹`; `lindep`
`[τ_e, τ_E, 1]` height `6.55×10²⁵` residual `1.6×10⁻⁵²`; `[τ_e, log φ, log 2, π]` height
`1.75×10¹⁹` residual `2.6×10⁻⁵⁹`. `algdep(ĥ(gen), 8)` min height `3.35×10⁹`;
`algdep(L′(E,1)/ĥ(gen), 8)` min height `1.56×10¹⁰`. The comparison with the golden surface's
`h₁ = 0.176895449810`, `h₂ = 0.141127694506` cannot be pushed: those are recorded to 12 digits only,
and `lindep` on `[ĥ(gen), h₁, h₂, 1]` returned a relation with coefficient **0** on `ĥ(gen)` — an
artifact of the truncated decimals, not a finding, and reported as such.

**Verdict.** H-c1 **HOLDS**. H-c2 **HOLDS** (and see D3: it is a theorem, verified to `p < 10000`).
H-c3 **HOLDS**, exactly, and is new. H-c4 **NO RELATION FOUND** — re-checked by two methods
(`algdep` degrees 1–8 with min heights ≥ 3.3×10⁹, and `lindep` at 300 bits with heights ≥ 10¹⁹ and
residuals at the noise floor), and structurally supported: by BSD, verified here to `9.34×10⁻¹⁷`,
`ĥ(gen) = L′(E,1)/Ω`, and `Ω = 5.66956042225303047388` is a period with no framework expression, so
any exact join would have to go through Ω.

### C(d) — the three temperatures

**Hypotheses, stated before the run.**
- H-d1: the control identity `n log φ/log 2 = s + log₂(1 + 2^{1−2s})` holds for muon, tau and α.
  Predicted HOLDS.
- H-d2: no low-height algebraic relation for `s_α`, `s_μ`, `s_τ` individually, for their differences
  or ratios. Predicted NO RELATION FOUND.
- H-d3: no integer relation among `(s_α, s_μ, s_τ, 1)` or with `log φ, log 2, 137.036, 144/13,
  305/18, 3/13, 33/46`. Predicted NO RELATION FOUND.

**Receipt.** `06_alpha/sage/17_three_temperatures_integer_relations.sage` (80 lines out).

**Numbers.**

```
s_alpha = 7.0982574503808333332699476159177720546722
s_mu    = 7.6918035953881753741256943612825125455856
s_tau   = 11.7637218271735264352173544466495513916016
beta_HY = s - 1/2 : 6.598257450380833333  7.191803595388175374  11.263721827173526435
2^s     : 137.021402824154620248  206.758609592537737853  3477.227700152835495828
x       : 137.03599908399999663    206.76828270846718283    3477.22827532368228276
s_mu - s_alpha  = 0.593546145007341596766536895302
s_tau - s_mu    = 4.071918231785350172913240385242
s_tau - s_alpha = 4.665464376792692213768987130607
s_alpha - 1     = 6.098257450380833333269947615918
(n_tau - n_mu) log phi/log 2 = 4.071850976111378805910590017447
n_alpha = log(b*)/log(phi)   = 10.224693995701338522508194728289
```

Control (H-d1): muon `|lhs − rhs| = 3.098×10⁻¹²⁰`, tau `6.196×10⁻¹²⁰`, α `0.000e+00`. `lindep`
control `[n_μ log φ, s_μ log 2, log(1+2^{1−2s_μ})]` returns `[1, −1, −1]`, height 1, residual
`2.04×10⁻¹²¹`.

`algdep` degrees 1–8, minimum coefficient height (no relation was under the 10⁶ reporting
threshold at any degree):

| target | value | min height |
|---|---|---|
| `s_α` | 7.098257450380833333 | `5.955×10¹³` |
| `s_μ` | 7.691803595388175374 | `5.551×10¹³` |
| `s_τ` | 11.763721827173526435 | `6.158×10¹³` |
| `s_μ − s_α` | 0.593546145007341597 | `1.056×10¹³` |
| `s_τ − s_μ` | 4.071918231785350173 | `3.278×10¹³` |
| `s_τ − s_α` | 4.665464376792692214 | `3.166×10¹³` |
| `s_τ/s_μ` | 1.529384062045834991 | `1.295×10¹³` |
| `s_μ/s_α` | 1.083618571058661217 | `9.936×10¹²` |
| `s_τ/s_α` | 1.657268971913998579 | `9.849×10¹²` |
| `n_α = log β*/log φ` | 10.224693995701338523 | `7.371×10¹³` |
| `s_α − 7` | 0.098257450380833583 | `9.558×10¹²` |

`lindep` at 400 bits: `[s_α, s_μ, s_τ, 1]` height `1.01×10²⁷` residual `7.2×10⁻⁸²`;
`[s_α, s_μ, s_τ]` height `1.06×10³⁶` residual `8.7×10⁻⁷³`; `[s_α, log2, logφ, 1]` height
`5.00×10²⁶`; `[s_μ, log2, logφ, 1]` height `5.49×10²⁶`; `[s_τ, log2, logφ, 1]` height `9.24×10²⁶`;
`[s_α, s_μ, log2, logφ, 1]` height `2.63×10²¹`; `[s_τ−s_μ, logφ/log2, 1]` height `4.41×10³⁵`;
`[s_α, β*, 1]` height `1.76×10³⁶`. The rows `[s_μ, 144/13, 3/13, 1]` and `[s_τ, 305/18, 33/46, 1]`
returned `[0, 1, 4, −12]` and `[0, 0, −46, 33]` — coefficient **0 on the temperature**, i.e. trivial
rational relations among the rational entries; reported in the receipt as artifacts.

One near-miss recorded so it is not re-chased: `s_α = 7.09825745038083333326994761…` shows nine
consecutive 3s and then breaks; `algdep(s_α − 7, ≤8)` finds nothing under height `9.6×10¹²`.

**Verdict.** H-d1 **HOLDS** (residuals `10⁻¹²⁰`). H-d2 and H-d3 **NO RELATION FOUND**, re-checked by
two methods (`algdep` at degrees 1–8 and `lindep` at 400 bits), with a positive control recovered at
height 1 in both. Every relation not found is listed above with its height, so the negative is
quantified rather than asserted.

### C(e) — the corner characters and the [111] Bloch odds

**Hypotheses, stated before the run.**
- H-e1: `p₀/p₁ = 2+√3 = cot(π/12)` exactly (already in receipt 137 block 3). Predicted HOLDS.
- H-e2: there is an exact link between the [111] odds and the ℤ/12 = ℤ/4 × ℤ/3 of §6.4.6, via
  `1/3 − 1/4 = 1/12`. Predicted HOLDS.
- H-e3: `2±√3` occurs among the twelve values `g(ζ₁₂^m)` of the digit generating function.
  Predicted NO — reported honestly whichever way.
- H-e4: `log(2+√3)` and `log φ` are not commensurable. Predicted NO RELATION FOUND.

**Receipt.** `06_alpha/sage/18_the_111_odds_and_the_corner_characters.sage` (65 lines out).

**Numbers — the exact identities (all `True` symbolically in ℚ(√3)).**

```
cos(theta_111) = 1/sqrt3 = cot(pi/3)                                        True
theta_111 = 0.95531661812450929805 rad = 54.7356103172 deg
p_0/p_1 = (1 + 1/sqrt3)/(1 - 1/sqrt3) == cot(pi/12) = sqrt3 + 2             True
cot(pi/3 - pi/4) == cot(pi/12)                                              True
(cot(pi/3) cot(pi/4) + 1)/(cot(pi/4) - cot(pi/3)) = (1 + 1/sqrt3)/(1 - 1/sqrt3)
1/3 - 1/4 = 1/12        1/3 + 1/4 = 7/12        cot(7 pi/12) = sqrt3 - 2 = -1/(2 + sqrt3)
tan^2(theta_111/2) = tan(pi/12) = 2 - sqrt3
```

Fields, exactly: `disc ℚ(√3) = 12 = Z_A = |SL₂(ℤ)^ab|`, `h = 1`, fundamental unit `2+√3`,
regulator `1.31695789692481679545`; `disc ℚ(√5) = 5`, `h = 1`, regulator
`0.48121182505960347076`. Dirichlet residues `2hR/√disc`: ℚ(√3) `0.76034599630094634737`,
ℚ(√5) `0.43040894096400406088`. Ratio `log(2+√3)/log φ = 2.736752981416648911050515380339`.

Weil form (reproducing §6.4.7 independently): Gauss sum
`G = 2.44948974278317788134 + 2.44948974278317788134 i`, `|G|² = 12.00000000000000000000`,
`arg(G)/2π = 0.125` (signature 1 mod 8); `q`-values of `(ℤ/12, x²/24)` are
`[0, 1/24, 1/6, 3/8, 2/3, 1/24, 1/2, 1/24, 2/3, 3/8, 1/6, 1/24]`, the `⟨3⟩ = ℤ/4` part
`[0, 3/8, 1/2, 3/8] = disc(A₃)` and the `⟨4⟩ = ℤ/3` part `[0, 2/3, 2/3] = disc(A₂(−1))`.

`g(ζ₁₂^m)` exactly in ℚ(ζ₁₂), all twelve (new data — receipt 101 (ii) recorded only that the
off-axis six are "generic"):

| m | `g(ζ₁₂^m)` | row |
|---|---|---|
| 0 | `32` | `g(1)` |
| 1 | `−81z³ + 16z² + 63z − 105` | off-axis |
| 2 | `113z² + 28` | off-axis |
| 3 | `−147z³ − 145` | `Re/Im g(i)` |
| 4 | `153z² + 101` | the mod-3 column data (`129 + 28ζ₃ − 125ζ₃²`) |
| 5 | `−18z³ − 16z² − 63z − 89` | off-axis |
| 6 | `122` | `g(−1)` |
| 7 | `81z³ + 16z² − 63z − 105` | off-axis |
| 8 | `−153z² + 254` | the mod-3 column data |
| 9 | `147z³ − 145` | `Re/Im g(i)` |
| 10 | `−113z² + 141` | off-axis |
| 11 | `18z³ − 16z² + 63z − 89` | off-axis |

with `√3 = ζ₁₂ + ζ₁₂^{−1} = −z³ + 2z` and `2+√3 = −z³ + 2z + 2`. **None of the twelve equals
±(2±√3).** Entropy `S = 0.51570673646355436048` nats (receipt 137: `0.515706736464`).
`lindep`: `[log(2+√3), log φ, log 2, π]` height `1.84×10¹⁹` residual `2.1×10⁻⁵⁸`;
`[log(2+√3), log φ, 1]` height `3.08×10²⁵` residual `9.1×10⁻⁵³`;
`[S, log2, log3, 1]` height `1.39×10¹⁹` residual `7.4×10⁻⁶¹`;
control `[log(2+√3), log(2−√3)]` returns `[1, 1]` height 1 residual `2.0×10⁻⁹⁰`.

**Verdict.**
- H-e1 **HOLDS** (symbolically exact).
- H-e2 **HOLDS**, and sharply: `cot(π/4) = 1` is the time corner's ℤ/4 contribution, `cot(π/3) =
  1/√3` is the space corner's ℤ/3 contribution *and* is `cos θ_{111}` itself, and the cotangent
  subtraction formula turns the pair into `cot(π/3 − π/4) = cot(π/12) = 2+√3 = p₀/p₁`. The
  complementary combination `1/3 + 1/4 = 7/12` gives `cot(7π/12) = −1/(2+√3)`, the inverse unit,
  with numerator `7 = b`. *[theorem for the identities; identification for the reading]*
- H-e3 **NO** — verdict recorded as predicted, re-checked by direct inspection of the exact
  coefficient vectors (only `m ∈ {1, 5, 7, 11}` have a `z¹` term at all, with coefficients ±63 and
  ±18, never 2).
- H-e4 **NO RELATION FOUND** at 300 bits (heights ≥ 1.8×10¹⁹), control recovered at height 1.

### C(f) — extra, same protocol: the golden sector of α over the two places

**Hypothesis.** The golden row of §6.3.2 splits over the two real places of ℚ(√5) with exactly the
two Satake angles of receipt 137 block (1), and the ratio of the two place-terms has a closed form
tending to `−φ²`. Predicted HOLDS.

**Receipt.** `06_alpha/sage/20_golden_sector_of_alpha_over_the_two_places.sage` (36 lines out).

**Numbers.**

| place | `a₂` | `θ₂/π` | `μ = ½log2 ± iθ` | `λ/(β*−λ)` |
|---|---|---|---|---|
| σ₁ (matter, `h₁`) | `−φ` | `0.693856106094750679780248` | `0.346573590280 ± 2.179813245556 i` | `−0.011669577529713356933704915264` |
| σ₂ (antimatter, `h₂`) | `1/φ` | `0.429881019551330290084934` | `0.346573590280 ± 1.350511052940 i` | `+0.004530444273365092505700957304` |

Match to receipt 137 block (1): `2.49×10⁻¹³` and `3.30×10⁻¹³` (that receipt printed 12 digits).

```
t_1/t_2                        = -2.575813060613040050839117611758
-phi^2 (b* - 1/phi)/(b* + phi) = -2.575813060613040050839117611758   |diff| 1.549e-120
limit b -> infinity            = -phi^2 = -2.618033988749894902525738871191
correction (b*-1/phi)/(b*+phi) = 0.983873040488288164162611337815
golden sector total            = -0.007139133256348265295365695948   ( = (2-b*)/(b*^2+b*-1) )
at b = 137 (the §6.3.2 row)    = -0.007140967997884157918153658073  = -135/18905
golden share of the resolvent  = -0.22403617298811859260
golden share of alpha^-1       = -5.210e-05
```

Level by level (`charpoly(B₂(p)) mod (T²+T−1)`, reproducing the §7.3.1 remainder table):

| level | dim | remainder | golden pair in the spectrum |
|---|---|---|---|
| 167 | 15 | `0` | yes |
| 197 | 17 | `−93T + 59` | no |
| 263 | 23 | `−392T − 419` | no |
| 349 | 29 | `−59456T + 36688` | no |

**Verdict: HOLDS.** And the level table is the structural point: the two-place golden structure
inside the α resolvent exists **only at the vacuum level 167**, which is §7.3.1c's "the scale `h₁`
is global (level 167, all places), the rung `n*` is local (the particle's level, the one place 2)"
seen from inside Chapter 6.

### C(g) — extra, same protocol: rational Satake phases (the B1 test)

**Hypothesis.** `θ_p/π ∈ ℚ` at a good prime of `E/ℚ` iff `a_p = 0`, `(p,a_p) = (2,±2)` or
`(3,±3)`; and no doubled phase has order 3. Predicted HOLDS.

**Receipt.** `06_alpha/sage/19_rational_satake_phases_and_the_mod3_rows.sage` (83 lines out).

**Numbers.** `2cos(πk/q)` has degree `φ(q)/2`; `(a_p/√p)² = a_p²/p ∈ ℚ` forces `φ(q) ≤ 4`, so
`q ∈ {1,2,3,4,5,6,8,10,12}`; among those only `q = 1,2,3,4,6` give a rational square, with
`a_p²/p ∈ {0,1,2,3,4}`. `a_p²= p` and `a_p² = 4p` need `p` square; `a_p² = 2p` gives `p = 2`,
`a_p = ±2`; `a_p² = 3p` gives `p = 3`, `a_p = ±3`. Census for E₁₉₇, `p < 10000`: 15 supersingular
primes `[3, 5, 59, 317, 467, 659, 1459, 2063, 2447, 2659, 2939, 4231, 4703, 9209, 9719]` (59 is the
Monster prime of Ch5 line 490) and exactly one non-supersingular hit, `(2, −2)`. Doubled-phase
group `⟨−i, −1⟩ = μ₄`, orders `{1,2,4}`, `3 ∤ 4`. For B₂(167): `√2` is not a root of the charpoly,
`min|λ−√2| = 0.14513911445416829982`, `min|λ+√2| = 0.08789724789390633564`.

**Verdict: HOLDS.** This is what makes B1 a correction rather than a doubt.

---

## (D) Proposed insertions — exact text, with tier and location. NOT APPLIED.

### D1 — new subsection §6.1.3, after line 131 (end of §6.1.1)

> #### 6.1.3 The Banach equation is the lepton equation, and $\alpha^{-1}$ is a temperature (2026-09-06; receipt `06_alpha/sage/14_alpha_as_a_temperature_of_the_167_gas.sage`)
>
> Chapter 7 §7.3.1c writes the charged-lepton mass fixed point as
> $F(n) = b + \delta + c\,[Z_p(x) - H]$ with $Z_p(x) = \operatorname{Tr}[x(xI-B)^{-1}]$ and
> $x = \varphi^n$. Equation \eqref{eq:banach-map} is the same equation. Since
> $Z_{167}(\beta) = H + \sum_a \lambda_a/(\beta - \lambda_a)$, the horizon resolvent is
> $\operatorname{Tr}[B(\beta I - B)^{-1}] = Z_{167}(\beta) - H$ with $H = 15$, so
> $$\alpha^{-1} = b + \delta + c\,[Z_{167}(x) - H], \qquad b = 137,\quad c = 1,\quad x = \beta,$$
> the lepton equation at the vacuum level with unit coupling and with the modulus equal to the
> resolvent variable itself — the leptons' hopping law $u = \varphi^{-n}$ is here $u = 1/\beta$.
> *[theorem; the identity is checked at $10^{-119}$]*
>
> In the level's own temperature coordinate (receipt `07_mass_spectrum/sage/77`,
> $x = 2^{s} + 2^{1-s}$ at the Hecke place $2$, $t = 2^{-s}$, $r = \sqrt2\,t$,
> $u = t/(1+2t^2)$), the fine-structure constant is a temperature:
>
> | mode | $x$ | $s$ | $\beta_{\mathrm{HY}} = s - \tfrac12$ |
> |---|---|---|---|
> | photon | $3$ | $1$ | $\tfrac12$ |
> | electron anchor | $1$ | $\tfrac12 + 1.744837513313\,i$ | — |
> | $\alpha^{-1}$ | $137.035999084$ | $7.098257450380833333$ | $6.598257450380833333$ |
> | muon | $206.7682827085$ | $7.691803595388$ | $7.191803595388$ |
> | tau | $3477.2282753237$ | $11.763721827174$ | $11.263721827174$ |
>
> and the resolvent is the total occupation of the level-167 charged $2$-gas at that temperature:
> with $D_a = 1 - \lambda_a t + 2t^2$ and $N_a = (\lambda_a t - 4t^2)/D_a$ Hartnoll–Yang's
> occupation of the charged pair at $p = 2$,
> $$Z_{167} - H = \frac{\sum_a N_a + 4Ht^2/(1+2t^2)}{(1-2t^2)/(1+2t^2)} = 0.031\,865\,984\,680\,638\,504,$$
> checked to $7\times10^{-120}$, with $\sum_a N_a = 0.028\,663\,774\,701\,655\,514$. So the
> statement of §6.6.2 — "$\alpha$ is how much one flip leaks out" — has an exact thermodynamic
> reading: **$\alpha^{-1} - 137 - \delta$ is the occupation of the vacuum's own charged gas at the
> temperature $\alpha$ itself sets.** *[theorem for the identities; identification for the reading]*
>
> Two contact points with Chapter 4 §4.5.2d follow at once. The Eisenstein pole is the
> non-tempered mode: $\arccos(3/(2\sqrt2)) = i\log\sqrt2$ exactly, so its two chemical potentials
> are $\tfrac12\log 2 \mp \tfrac12\log 2 = (\log 2,\ 0)$ — the Eisenstein row of §4.5.2d, recovered
> from Chapter 6's own photon pole. And every cuspidal pole obeys $|\lambda_a| \le 2\sqrt2$, i.e.
> $s_a = \tfrac12 + i\theta_a/\log 2$ lies on the critical line: §6.6.5's "the photon sits at
> $s \in \{0,1\}$, the only mode off the principal line" is this statement, in the same
> coordinate. *[theorem]*

### D2 — new paragraph at the end of §6.4.1, after line 626

> **The digits are the shift of one charge (2026-09-06; receipts
> `06_alpha/sage/14`, `15_delta_against_the_gas.sage`).** In the coordinate $\nu = \log\beta$ the
> Banach equation \eqref{eq:banach-map} is the stationarity of
> $$A(\nu) = e^{\nu} - (137 + \delta)\,\nu - \log\det\bigl(I - e^{-\nu}B\bigr)
> \;=\; -\Bigl[-z + \log\det(zI - B) + (122 + \delta)\log z\Bigr], \quad z = e^{\nu},$$
> exact to $0$ at $400$ bits, with $A'(\nu^*) = 2.5\times10^{-118}$ and
> $A''(\nu^*) = 137.070556450688457$. The vacuum digits enter this action in one place only: as the
> shift $122 \to 122 + \delta$ of the coefficient of $\log z$ — the charge conjugate to the scale in
> the grand-canonical reading of Chapter 2 §\ref{sec:chemical-potentials}. That coefficient is
> itself a constraint value of the digit system, $122 = g(-1) = \sigma_1\sigma_3 + 1 - H$
> (§6.4.2). So $\delta$ *is* a chemical-potential quantity, in exactly that sense and no other.
> *[theorem for the identity; identification for the reading]*
>
> It is not, however, a function of the gas's occupation numbers. $\delta =
> 22747610304954587/5503765708800000000$ is rational, while $\beta^*$ is a root of an irreducible
> integer polynomial of degree $16$ (§6.10 below), so each sector occupation
> $3/(\beta^*-3)$, $(2-\beta^*)/(\beta^{*2}+\beta^*-1)$ and the wild remainder generates
> $\mathbb{Q}(\beta^*)$ and is irrational: $\delta = q\cdot(\text{occupation})$ with
> $q \in \mathbb{Q}$ is impossible. Numerically, `algdep` on $\delta/(\text{occupation})$ at degrees
> $1$–$8$ returns nothing below coefficient height $1.8\times10^{58}$ at 400 bits, and `lindep`
> against the fourteen Satake angles nothing below height $9.9\times10^{6}$ with residual
> $7\times10^{-103}$. A clean negative, recorded so it is not re-tried. *[theorem for the
> impossibility; computation for the searches]*

### D3 — replacement for §6.4.6 lines 780–782 (raises a tier) plus B1's replacement of line 798

> $\theta_p = \arccos(a_p/2\sqrt p)$; rational $\theta/\pi$ occurs only at $p = 2$ ($\theta_2 =
> 3\pi/4$, the unique non-supersingular rational value) and the supersingular primes with $a_p = 0$
> ($\theta = \pi/2$). This is a theorem, not an observation (2026-09-06, receipt
> `06_alpha/sage/19_rational_satake_phases_and_the_mod3_rows.sage`): $2\cos(\pi k/q)$ has degree
> $\varphi(q)/2$ over $\mathbb{Q}$, and $(a_p/\sqrt p)^2 = a_p^2/p$ is rational, so
> $\varphi(q)\le 4$ and $a_p^2/p \in \{0,1,2,3,4\}$; $a_p^2 = p$ and $a_p^2 = 4p$ force $p$ to be a
> square, $a_p^2 = 2p$ forces $(p, a_p) = (2, \pm2)$ and $a_p^2 = 3p$ forces $(3, \pm3)$. For
> $E_{197}$, $a_3 = 0$, so $p = 2$ is the only non-supersingular case — verified over all
> $p < 10\,000$, where the supersingular primes are $3, 5, 59, 317, 467, 659, 1459, 2063, 2447,
> 2659, 2939, 4231, 4703, 9209, 9719$ ($59$ is the Monster prime of Chapter 5). *[theorem]*

*(and then line 798 replaced by the sentence given in B1.)*

### D4 — new paragraph at the end of §6.4.6, after line 844 (the corner-character block)

> **The two corner angles are the [111] Gibbs bias (2026-09-06; receipt
> `06_alpha/sage/18_the_111_odds_and_the_corner_characters.sage`).** Chapter 4 §4.5.2d computes the
> population ratio of the $[111]$ Bloch state on the two Elser–Sloane shells and finds
> $p_0/p_1 = (1 + 1/\sqrt3)/(1 - 1/\sqrt3) = 2 + \sqrt3 = \cot(\pi/12)$, whose logarithm is the
> regulator of $\mathbb{Q}(\sqrt3)$. That $\pi/12$ is this section's $\mathbb{Z}/12$, and the two
> factors that split it are the two corners:
> $$\cos\theta_{111} = \frac{1}{\sqrt3} = \cot\frac{\pi}{3}, \qquad \cot\frac{\pi}{4} = 1,
> \qquad \frac{p_0}{p_1} = \frac{\cot\frac\pi3\cot\frac\pi4 + 1}{\cot\frac\pi4 - \cot\frac\pi3}
> = \cot\!\Bigl(\frac{\pi}{3} - \frac{\pi}{4}\Bigr) = \cot\frac{\pi}{12} = 2+\sqrt3,$$
> exactly, with $\tfrac13 - \tfrac14 = \tfrac1{12}$ the very splitting $\mathbb{Z}/12 =
> \mathbb{Z}/4 \times \mathbb{Z}/3$ that indexes the rows of $A$: the time corner
> $\operatorname{Stab}(i) \cong \mathbb{Z}/4$ supplies $\cot(\pi/4) = 1$ and the space corner's
> $\mathbb{Z}/3 \subset \operatorname{Stab}(\rho)$ supplies $\cot(\pi/3)$, which *is* the $[111]$
> direction cosine. The complementary combination $\tfrac13 + \tfrac14 = \tfrac7{12}$ gives
> $\cot(7\pi/12) = -(2-\sqrt3) = -1/(2+\sqrt3)$, the inverse unit, with numerator $b = 7$.
> Two further exact coincidences of moduli: $\operatorname{disc}\mathbb{Q}(\sqrt3) = 12 = Z_A =
> |SL_2(\mathbb{Z})^{\mathrm{ab}}|$, so the field whose fundamental unit is the Gibbs bias is the
> real quadratic field of the digit system's own modulus; and $\pi/12 = 2\pi/24$ makes the bias
> angle one step of the modulus $24 = |Mp_2(\mathbb{Z})^{\mathrm{ab}}|$ of $\eta$'s multiplier and
> of the quadratic refinement $x^2/24$ of §6.4.7. *[theorem for the identities; identification for
> the reading]* Two negatives, for the record: none of the twelve values $g(\zeta_{12}^m)$ of the
> digit generating function equals $\pm(2\pm\sqrt3)$ (they are listed in the receipt), and
> $\log(2+\sqrt3)$ and $\log\varphi$ admit no integer relation at 300 bits below coefficient height
> $1.8\times10^{19}$. *[computation]*

### D5 — new bullet in §6.10, after the base-240 bullet (line 1327)

> - **$\alpha^{-1}$ is an algebraic number of degree 16** (2026-09-06; receipt
>   `06_alpha/sage/15_delta_against_the_gas.sage`, block 7). Clearing denominators in
>   $(\beta - 122 - \delta)P(\beta) = \beta P'(\beta)$, $P = \operatorname{charpoly}(B_2(167))$,
>   gives an **irreducible** integer polynomial of degree $16$ with leading coefficient $240^8$
>   whose largest real root is $\alpha^{-1} = 137.035\,999\,083\,999\,996\,628$; the other fifteen
>   real roots interlace the spectrum of $B_2(167)$, so $\alpha^{-1}$ is the unique root above the
>   spectrum — Banach uniqueness read algebraically. With $\delta = 0$ the polynomial is **monic**,
>   $$z^{16} - 141 z^{15} + 527 z^{14} + 2373 z^{13} - 10353 z^{12} - 13745 z^{11} + 76084 z^{10}
>   + 29838 z^{9} - 268570 z^{8} - 5068 z^{7} + 484134 z^{6} - 66499 z^{5} - 422936 z^{4}
>   + 87637 z^{3} + 138336 z^{2} - 39825 z - 3294,$$
>   irreducible of degree $16$, so the geometry-only value $137.031\,867\,026\,725\,507$ of §6.3.4
>   is an **algebraic integer**; its trailing coefficient is $-3294 = -122\cdot 27 = -(137-H)\cdot
>   |\det B_2(167)|$ and its subleading one is $-141 = -(122 + \sigma_1 + H)$. So the closure is
>   not merely "computable to arbitrary precision" (§6.1.1): it is a specified algebraic number,
>   and the open question about the base-240 encoding is the question of why the *rational* shift
>   $\delta$ takes the value that makes the degree-16 root land on CODATA. *[theorem for the
>   minimal polynomials; computation for the roots]*

### D6 — new paragraph in §6.4.6, after the $E_{197}$ material (after line 803)

> **The electron curve's own Heegner rungs (2026-09-06; receipts
> `06_alpha/sage/16_E197_arithmetic_and_the_electron_anchor.sage`, `16b`).** $E_{197}$ has rank
> one, root number $-1$, $L(E,1) = 0$, $L'(E,1) = 0.787\,320\,470\,025\,210\,550$, generator
> $(1:0:1)$ of canonical height $\hat h = 0.138\,867\,991\,764\,401\,510$, modular degree $10$, and
> BSD holds at $|{\rm ratio}-1| = 9.3\times10^{-17}$. Its Heegner points at the fourteen split
> discriminants $|D| \le 100$ are *rungs*, as on the golden surface but over $\mathbb{Z}$ rather
> than $\mathbb{Z}[\varphi]$: $y_{K_D} = n_D\cdot P$ with $n_D = 1$ at $D = -7, -19, -23, -24, -43,
> -47$; $n_D = 2$ at $-39, -40, -51, -59$; $n_D = 3$ at $-83$; and $n_D = 0$ at $-15, -55, -88$,
> which are exactly the discriminants where the twisted central value $L(E\otimes\chi_D, 1)$
> vanishes — Chapter 7 Link 14's dichotomy on the electron's own curve. Gross–Zagier in the
> normalisation of receipts 104/105 reproduces every height with one constant,
> $\kappa = \deg\varphi/2$: $\kappa = 5$ here ($\deg\varphi = 10$) against $\kappa = 1$ on 37a1
> ($\deg\varphi = 2$), on nine discriminants each. *[theorem (Gross–Zagier) + computation]*
> No exact statement joins these numbers to the electron's place in the golden ladder: `algdep` at
> degrees $1$–$8$ on $\hat h$, on $L'(E,1)$, on $L'/\hat h$ and on the ratio of the two place-2
> exponents $\tau_{E} / \tau_{e} = 1.948\,187\,198\,196\,978$ returns nothing below coefficient
> height $3.3\times10^{9}$, and by BSD $\hat h = L'(E,1)/\Omega$ with
> $\Omega = 5.669\,560\,422\,253\,030$, a period with no framework expression. Recorded as a clean
> negative. *[computation]*

### D7 — new sentence for §6.3.2, after line 581

> The golden row splits over the two real places of $\mathbb{Q}(\sqrt5)$ with the two chemical
> potentials of Chapter 4 §4.5.2d: at the matter place ($a_2 = -\varphi$,
> $\theta_2/\pi = 0.693\,856\,106\,095$) the term is $-0.011\,669\,577\,529\,713\,357$ and at the
> Galois place ($a_2 = 1/\varphi$, $\theta_2/\pi = 0.429\,881\,019\,551$) it is
> $+0.004\,530\,444\,273\,365\,093$, in the exact ratio
> $-\varphi^2(\beta - 1/\varphi)/(\beta + \varphi) = -2.575\,813\,060\,613\,040$, which tends to
> $-\varphi^2$ as $\beta \to \infty$ — the same $\varphi^{\pm2}$ that separates the rungs of the
> twisted central values in Chapter 7 §7.3.1b Link 14. The two places carry $h_1$ and $h_2$ there,
> and they carry these two terms here; and they exist only at level $167$: the golden pair divides
> the characteristic polynomial at $167$ and at no other level of the tower (remainders
> $-93T + 59$, $-392T - 419$, $-59456T + 36688$ at $197, 263, 349$). *[computation]* (Receipt
> `06_alpha/sage/20_golden_sector_of_alpha_over_the_two_places.sage`.)

### D8 — one sentence for §6.6.5, at the end of the resolvent bullet (line 1130)

> Read in the gas's own variables (2026-09-06, §6.1.3): the parabolic term is the level's one
> non-tempered mode, $\arccos(3/2\sqrt2) = i\log\sqrt2$, whose chemical potentials are $(\log 2, 0)$
> — Julia's neutral gas and the Bose–Einstein threshold of Chapter 2
> §\ref{sec:chemical-potentials} — while every cuspidal mode has $\tfrac12\log 2 \pm i\theta_a$ with
> $\theta_a$ real, i.e. sits on the critical line. "$\alpha$ is a fixed point because the only mode
> near resonance is the massless one" is therefore: the only mode with a *real* chemical potential
> is the photon. *[theorem for the identities; identification for the reading]*

---

## (E) The single strongest connection

**Chapter 6's α equation is the lepton Banach equation of §7.3.1c at the vacuum level, with backbone
$b = 137$, coupling $c = 1$, and the modulus equal to the temperature variable itself; and it is
stationarity of the *fermionic* action the 2026-09-06 cell-action audit constructs — with
coefficient exactly one.**

The number: at 400 bits,

```
alpha^-1 = 137.035999083999996628335793502629
         = 137 + delta + [ Z_167(beta) - H ],   H = 15,  residual 9.914e-119
s_alpha  = 7.098257450380833333269947615918      (2^s + 2^{1-s} = alpha^-1, place 2)
A(nu)    = e^nu - (137 + delta) nu - log det(I - e^{-nu} B)   is stationary at nu* = log(alpha^-1)
A'(nu*)  = 2.465e-118        A''(nu*) = 137.070556450688457061914959922433
A(nu*) + Gamma_eff(z; shift 122 + delta) = 0.000e+00     (exactly, at 400 bits)
Ward:  K.1 = (1 - 3u).1,  1 - 3u = 0.978107942292148591,  3u/(1-3u) = 3/(beta-3) = 0.022382046767300986
```

**Tier: theorem-grade** for every identity above (they are finite-dimensional algebra plus a change
of variables, checked at residual $10^{-118}$ to $10^{-122}$); **identification-grade** for the
reading that the resolvent term *is* the occupation of the vacuum's charged $2$-gas at the
temperature α sets.

Why it is the strongest. The audit `cell_action_lepton_audit.md` lists seven missing assumptions for
a genuine derivation of the lepton closure, of which items 3 and 4 — "fermionic/ghost auxiliary
fields producing $-\operatorname{Tr}\log K$ rather than the bosonic $+\tfrac12\operatorname{Tr}\log
K$", and "a derived normalization $c/\log\varphi$ separately at levels 263 and 349" — are the two
that make the Grassmann representation look like an added ingredient. For α both are already
supplied by Chapter 6 as written: the sign is the one the equation has, and the coefficient is
exactly $1$, i.e. one complex Grassmann multiplet with no fractional species number and no stiffness
to derive. What the α case then exposes is that the tree term is not a harmonic well but
$e^{\nu} - (137+\delta)\nu$ — which is *minus* Chapter 10's effective action with the charge
$122 = 137 - H = g(-1)$ shifted by $\delta$. So Chapter 6 and Chapter 10 and the lepton engine are
one variational problem in three coordinates, the vacuum digits are the shift of its charge, and the
fermionic sign the audit had to postulate for the leptons is the sign α has had since §6.1.1. The
same computation also corrects §6.8.2 (B2): with the bare $122$ the saddle is the geometry-only
$137.031\,867\,026\,725\,507$, not $\alpha^{-1}$.

Runner-up, at the same tier and worth the same attention: **$p_0/p_1 = \cot(\pi/3 - \pi/4) =
\cot(\pi/12) = 2+\sqrt3$**, which makes Chapter 4 §4.5.2d's Gibbs bias the cotangent of the
difference of Chapter 6 §6.4.6's two corner angles, with $\cot(\pi/3) = 1/\sqrt3$ being the $[111]$
direction cosine itself and $\operatorname{disc}\mathbb{Q}(\sqrt3) = 12 = Z_A$. *[theorem]*
