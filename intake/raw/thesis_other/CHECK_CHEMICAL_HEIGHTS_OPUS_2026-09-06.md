# Independent check of the 2026-09-06 chemical-potential / heights / lepton-Banach landing

> **Main-session correction, 2026-09-07 06:40.** A14/B6's prose says "27 of 30 unit multiples … one is 2 times it"; the report's own table and receipt 141's `multipliers` key give **26** unit multiples of 30, two `√5` (−120, −148) and **two** doublings (−163 **and −187**). The prose is off by one; the table is right (recount: `Turok Correspondance/notebooks/147`).

Date: 2026-09-06. Checker: a separate session with no inherited memory. Every source named in the
dispatch was read in full before any computation. No chapter, note, or existing receipt was edited;
nothing under `16_riemann_hypothesis/` was touched or run.

**Method of independence.** The landing's L-values come from PARI (`lfunmf`, `lfuntwist`,
`mfpetersson`, `mfkohneneigenbasis`, Hecke matrices on the Kohnen plus space). This check uses
**none of that machinery**. Every L-value here is computed from the Sage `Newforms(Gamma0(167), 2)`
q-expansion by the exact completed-L expansion

$$\Lambda(s)=\sum_n b_n\bigl[c_n^{-s}\Gamma(s,c_n)+\varepsilon\,c_n^{s-2}\Gamma(2-s,c_n)\bigr],\qquad
c_n=\frac{2\pi n}{\sqrt M},\qquad L(s)=\frac{\Lambda(s)}{(\sqrt M/2\pi)^s\,\Gamma(s)},$$

which at $s=1$ gives $L'(f,1)=2\sum_n (a_n/n)E_1(2\pi n/\sqrt N)$ for $\varepsilon=-1$ and
$L(f\otimes\chi_D,1)=2\sum_n (a_n\chi_D(n)/n)e^{-2\pi n/(|D|\sqrt N)}$ for $\varepsilon=+1$. The
Brandt spectra at the lepton levels are rebuilt as $\operatorname{charpoly}(B_2(p))=(T-3)\cdot
\operatorname{charpoly}(T_2\mid S_2(\Gamma_0(p)))$ from Sage's `ModularSymbols` (Jacquet–Langlands),
not from `BrandtModule`. The Ollivier–Ricci optimal transport is solved with scipy HiGHS and then
**certified exactly over $\mathbb{Q}$** by an exact rational primal on the float support plus an
integer 1-Lipschitz dual with matching objective (LP duality). The Petersson normalisation used at
level 167 is PARI's `mfpetersson`; its convention is validated independently here by
$\|f\|^2=\deg(\varphi)\,\mathrm{Vol}(E)/(4\pi^2)$ on elliptic newforms and by nine Gross–Zagier
control points on 37a1, 43a1, 53a1 — and then, in section (F), on 38 rows across modular degrees
2, 4, 6, 8, 10 and 28, which is where the normalisation constant turns out to depend on the modular
degree.

**Receipts written (12).**

| receipt | contents |
|---|---|
| `11_qm_brandt_arithmetic/sage/140_independent_height_form_regulator_bsd.sage` | trace form, Gram, determinant, Fibonacci linearity, two-place split; $L'(f^\sigma,1)$; root number from $a_{167}$ and numerically at $s=3$; Petersson normalisation control on 37a1/43a1/53a1; $h_1,h_2$ at seven $D$; regulator, $L'L'$, ratio, BSD bookkeeping |
| `11_qm_brandt_arithmetic/sage/141_independent_twisted_gas_census.sage` | root numbers at all fifteen fundamental $-3\ge D\ge-43$, both places, determined numerically; twisted central values; $\sqrt{|D|}L$ table; the **complete** Heegner census $-200<D<0$, both places, with multipliers and rungs |
| `11_qm_brandt_arithmetic/sage/142_independent_satake_dictionary_and_ihara_poles.sage` | Satake/chemical-potential dictionary at $q=2,3,5,7,11,13$; Deligne as $\operatorname{Re}\mu=\tfrac12\log p$; $[111]$ Bloch odds, the two regulators, the entropy; $\det(I-uB+2u^2I)$ at 167, its factors and their zeros in $u$ and $s$ |
| `11_qm_brandt_arithmetic/sage/143_tie_together_local_global.sage` | integer-relation searches (hypotheses stated first); $A_f$ invariants from Sage; the exact Ward $=$ Eisenstein identity and the local partition-function identity; the golden-sector trace heights |
| `11_qm_brandt_arithmetic/sage/144_quoted_number_audit.sage` | every derived constant quoted in §7.3.1, §7.3.1b, §4.5.2d recomputed with $\lvert$difference$\rvert$ |
| `11_qm_brandt_arithmetic/sage/145_gross_zagier_modular_degree_factor.sage` | (F) the modular-degree factor in the Gross–Zagier normalisation, on 18 rank-1 curves of modular degree 2, 4, 6, 8, 10, 28 |
| `11_qm_brandt_arithmetic/sage/146_af_height_normalisation_consequences.sage` | (F) the intrinsic form of that law, the modular kernel of $A_f$, and the consequences for $h_1,h_2$, $\mathrm{Reg}$ and the BSD ratio |
| `07_mass_spectrum/sage/78_independent_lepton_banach_and_temperature.sage` | lepton spectra from modular symbols; fixed points by bisection; the exact identities; interval-contraction certificate; the $s$-table |
| `07_mass_spectrum/sage/79_independent_ollivier_ricci_response.sage` | certified exact optimal transport at 263 and 349; the tangent; $dn^*/d\rho$ and finite-difference checks |
| `experiments/sage/cell_action_lepton_audit_opus_1_identities.sage` | audit items 1, 2, 3, 4, 8, 9, 10, 12 |
| `experiments/sage/cell_action_lepton_audit_opus_2_weighted_berezin.sage` | audit items 5, 6 |
| `experiments/sage/cell_action_lepton_audit_opus_3_ricci_scale_obstruction.sage` | audit item 7 |

Outputs are in the matching `_out/` directories (`.txt` + `.json`; receipt 141 also appends rows to
`_out/141_independent_twisted_gas_census.rows.jsonl` as they land).

---

## (A) Every claim checked

Tier of each verdict is stated in the last column: **T** = theorem-grade (composition of published
theorems or exact algebra), **C** = computation-grade (verified numerically to the stated
precision), **I** = identification-grade (a defensible reading, not a theorem).

### A.1 The trace-form height and the regulator (Links 3, 3b; receipts 103, 137 block (2))

| # | claim | rests on | my receipt | verdict | numbers | tier |
|---|---|---|---|---|---|---|
| A1 | $\mathrm{Gram}(1,\varphi)$ of $\operatorname{Tr}(w x^2)$ is $\begin{pmatrix}2x_0 & x_0+5y_0\\ x_0+5y_0 & 3x_0+5y_0\end{pmatrix}$ for $w=x_0+y_0\sqrt5$ | 137 (2) | 140 (1) | **HOLDS** | exact, as polynomials in $\mathbb{Q}(\sqrt5)[x_0,y_0]$ | T |
| A2 | $\det \mathrm{Gram}=5x_0^2-25y_0^2=5N(w)=5\sigma_1(w)\sigma_2(w)=5h_1h_2$ | 137 (2) | 140 (1) | **HOLDS** | exact identity of polynomials | T |
| A3 | the Gram matrix has the $(a,b,a+b)$ shape of Link 3, with $a=\operatorname{Tr}(w)$, $b=\operatorname{Tr}(w\varphi)$ | 103, 137 | 140 (1) | **HOLDS** | $a=2x_0$, $b=x_0+5y_0$, $a+b=\operatorname{Tr}(w\varphi^2)$ | T |
| A4 | $\hat h(\varphi^nP)=aF_{2n-1}+bF_{2n}=h_1\varphi^{2n}+h_2\varphi^{-2n}$ | 103 (a) | 140 (1) | **HOLDS** | exact in $\mathbb{Q}(\sqrt5)$ for $n=0,\dots,25$ (test $w=3+\sqrt5/7$) | T |
| A5 | the **norm** form $\operatorname{Tr}(w\,x\bar x)=N(x)\operatorname{Tr}(w)$, $=-\operatorname{Tr}(w)$ at $x=\varphi$, is not a height | 137 (2) | 140 (1) | **HOLDS** | exact; the 2026-09-06 notation fix is correct | T |
| A6 | positivity $\iff h_1,h_2>0$ | 103 (a) | 140 (1) | **HOLDS** | leading minor $2x_0>0$ and $\det=5N(w)>0$ | T |
| A7 | $\operatorname{Reg}(\mathbb{Z}[\varphi]y_K)=5h_1h_2=0.124824235001$ | 137 (2) | 140 (5), 144 | **HOLDS** | recomputed $0.12482423500173119995$ | C |
| A8 | $L'(f_6^{\sigma_1},1)L'(f_6^{\sigma_2},1)=0.915295171706$ | 97, 137 | 140 (2)(5), 144 | **HOLDS** | recomputed $0.91529517170616405504$; each factor to 32 digits (below) | C |
| A9 | ratio $=7.332671990304$ | 137 (2) | 140 (5), 144 | **HOLDS to 11 significant figures; the 12th–13th quoted digits are wrong** | correct value $7.3326719902867398600$; the quoted string came from the 12-digit $h_1,h_2$ | C |
| A10 | the BSD reading: ratio $=\Omega_{A_f}\lvert Ш\rvert\prod_p c_p/(\lvert\mathrm{tors}\rvert^2\,[\text{index}]^2)$, index-squared in the denominator | 137, Link 3b | 140 (5), 143 (ii) | **HOLDS in the index direction; the torsion factor is mis-stated** (see B3) | index scaling verified exactly: $c=3+2\varphi$, $N(c)=11$, $\det\mathrm{Gram}$ scales by $121=N(c)^2$; per place by $\lvert\sigma_i(c)\rvert^2$ | T for the algebra, C for the numbers, conditional on BSD |

Independent $L'$ values (my E$_1$ sums, 1151 terms, 260-bit arithmetic):

$$L'(f_6^{\sigma_1},1)=0.81964228357730492843930677876522,\qquad
L'(f_6^{\sigma_2},1)=1.1167007730633232780191229233980,$$

differing from receipt 97/104a's PARI values by $5.0\times10^{-33}$ and $2.9\times10^{-33}$.

**Root number, determined independently.** $a_{167}=-1$ in the q-expansion, so the Atkin–Lehner
eigenvalue is $w_{167}=+1$ and $\varepsilon(f_6)=-w_{167}=-1$. Confirmed numerically without using
that relation, by comparing the Dirichlet series $\sum a_n n^{-3}$ against the completed expansion
with $\varepsilon=\pm1$ at $s=3$: place 1 gives $0.80958245813085$ (Dirichlet) versus
$0.80958246330538$ ($\varepsilon=-1$) and $0.82163892162516$ ($\varepsilon=+1$); place 2 gives
$0.97153343218564$ versus $0.97153343538776$ and $0.99313054708405$. Both places: $\varepsilon=-1$.

**Gross–Zagier normalisation, controlled independently.** The constant
$8\pi^2\,[\mathrm{SL}_2(\mathbb{Z}):\Gamma_0(N)]\,\langle f,f\rangle_{\mathrm{PARI}}$ with
$\kappa_D=1$ (no class-number factor) reproduces Sage's canonical Heegner-point heights at nine
control points, ratio $1.000000000000$ in every case:

| curve | $D$ | GZ value | $\hat h(y_K)$ | ratio |
|---|---|---|---|---|
| 37a1 | $-7,-11,-40,-47$ | $0.051111408239969$, $0.051111408239969$, $0.204445632959875$, $0.051111408239969$ | same | $1.000000000000$ |
| 43a1 | $-7,-8,-19$ | $0.062816507087488$, $0.062816507087488$, $0.251266028349951$ | same | $1.000000000000$ |
| 53a1 | $-11,-43$ | $0.092981484638654$, $0.836833361747889$ | same | $1.000000000000$ |

and PARI's `mfpetersson` for 37a1 is reproduced from Sage alone
($\deg\varphi\cdot\mathrm{Vol}(E)/(4\pi^2\cdot 38)=0.00978300388186042169$ against PARI's
$0.0097830038818604223757$, difference $6.9\times10^{-19}$). Receipts 104 and 105 are therefore
independently confirmed, including their class-number decision (no $h(D)$ factor) — receipt 105's
control is reproduced with entirely different L-values and extended to two more curves.

**One qualification, added after the fact and pursued in (F).** All three control curves above
(37a1, 43a1, 53a1) have modular degree 2. Extending the same control to modular degrees 4, 6, 8, 10
and 28 (receipt 145) shows that the constant is **not** $\kappa=1$ in general but
$\kappa=\deg\varphi/2$. The nine control points therefore confirm receipt 105's calibration
exactly, and they cannot see the degree. See section (F).

### A.2 Twisted root numbers and the twisted gas (Link 14; receipts 137a, 137 block (5))

| # | claim | rests on | my receipt | verdict | numbers | tier |
|---|---|---|---|---|---|---|
| A11 | $\varepsilon(f\otimes\chi_D)=\varepsilon(f)\chi_D(-N)=(D/167)$ for fundamental $D<0$, $\gcd(D,167)=1$ | 137a | 141 (1) | **HOLDS** | the root number equals $(D/167)$ at all fifteen $D$ and at **both** places, determined numerically (not assumed) at $s=3$ | T (Atkin–Li) + C |
| A12 | Link 14's fifteen-row table: $(D/167)$, $h(D)$, root number, both central values | 137a | 141 (1) | **HOLDS** | every central value reproduced to 15 digits; the eight inert $D$ have $L(1)=0$ identically ($(1+\varepsilon)$ factor at $s=1$) | C |
| A13 | $\sqrt{|D|}L(f^\sigma\otimes\chi_D,1)$: one number $11.040519369260/4.185758824756$ at $D=-20,-23,-35,-39$; $\varphi^{\mp2}$ at $-15,-40$; $\varphi^{\pm2}$ at $-43$ | 137 (5) | 141 (2) | **HOLDS** | ratios $0.381966011250=1/\varphi^2$ and $2.618033988750=\varphi^2$ to 12 digits | C |
| A14 | the multiplier/rung census for every fundamental Heegner $D$ in $(-200,0)$ | 109, 109a | 141 (3)(4) | **HOLDS and EXTENDS** | see the table below | C on cited T |

**The complete census, both places, one table** (receipt 141; multiplier fitted from
$x=\sqrt{h_1(D)/h_1(-20)}$, $y=\sqrt{h_2(D)/h_2(-20)}$; worst fit error over the 30 non-torsion
discriminants $7.2\times10^{-36}$):

| $c_D$ (up to sign) | rung | discriminants |
|---|---|---|
| $1$ | $0$ | $-20,\ -23,\ -35,\ -39,\ -104,\ -151,\ \mathbf{-164}$ |
| $\varphi$ | $+1$ | $-15,\ -40,\ -68,\ -71,\ -103,\ -111,\ -119,\ -139$ |
| $1/\varphi$ | $-1$ | $-43,\ -51,\ -83,\ -91,\ -131$ |
| $\varphi^2$ | $+2$ | $-52,\ -67,\ -79,\ -136,\ \mathbf{-184}$ |
| $1/\varphi^2$ | $-2$ | $-123$ |
| $\sqrt5$ | — | $-120,\ -148$ |
| $2$ | — | $-163,\ \mathbf{-187}$ |
| torsion ($c_D=0$) | — | $-55,\ -59,\ -95,\ -143,\ -155,\ -159$ |

The three entries in bold are the discriminants receipt 109 recorded as "not finished at the second
place by the PARI run". They are now computed: $|c(-164)|=1$, $|c(-184)|=\varphi^2$,
$|c(-187)|=2$ — exactly the values receipt 110 predicted from the Kohnen form ($c(164)=1$,
$c(184)=\varphi^2$, $c(187)=-2$). So the census is complete at 36 discriminants: **6 torsion, 30
non-torsion, of which 27 are unit multiples of one point on five consecutive rungs $-2\dots+2$, two
are $\sqrt5$ times it, and one is $2$ times it.** The chapter's "24 of 27" becomes "27 of 30", and
the open item "three were not finished" closes. This is an independent confirmation of
Gross–Kohnen–Zagier on three further discriminants, from heights alone with no half-integral form.

### A.3 The Satake / chemical-potential dictionary (Ch4 §4.5.2d; receipt 137 blocks (1), (3))

| # | claim | my receipt | verdict | numbers | tier |
|---|---|---|---|---|---|
| A15 | $\alpha_p p^{-s}=\exp[-s(\log p-\log\alpha_p/s)]$, so $\mu=\log\alpha_p/s$; Hartnoll–Yang's $\operatorname{Tr}e^{-sH+i\theta Q}$ has $\mu=i\theta/s$ | 142 (1) | **HOLDS** | algebra exact; matches HY eqs. (78)–(80), read from the PDF | T |
| A16 | cuspidal pair $\tfrac12\log p\pm i\theta_p$; Eisenstein $(\log p,0)$ at $s=1$ | 142 (1) | **HOLDS** | at $p=2$: $\mu=0.346573590280\pm2.179813245556\,i$ and $\pm1.350511052940\,i$; Eisenstein $(0.693147180560,0)$ | T |
| A17 | $\theta_2/\pi=0.693856106095$ ($a_2=-\varphi$) and $0.429881019551$ ($a_2=1/\varphi$) | 142 (1), 144 | **HOLDS** | $0.69385610609475$, $0.42988101955133$ | C |
| A18 | the Deligne bound is the statement about the massive modes' chemical potentials | 142 (1) | **HOLDS as the formula, OVERSTATED as the sentence** (see B1) | $\max_q\lvert a_q\rvert/(2\sqrt q)=0.683744154944<1$ over $q\le13$, both places | T |
| A19 | $p_0/p_1=2+\sqrt3=\cot(\pi/12)$ and $\tan^2(\theta_{111}/2)=2-\sqrt3=\tan(\pi/12)$ | 142 (2) | **HOLDS** | exact in $\overline{\mathbb{Q}}$ | T |
| A20 | $\log(2+\sqrt3)=1.316957896924817$ is the regulator of $\mathbb{Q}(\sqrt3)$; $\log\varphi=0.481211825060$ that of $\mathbb{Q}(\sqrt5)$ | 142 (2), 144 | **HOLDS** | Sage `regulator()` agrees to 16 digits; $2\log\varphi=0.96242365011920689500$ | T + C |
| A21 | dephased entropy $=0.515706736464$ nats | 142 (2), 144 | **HOLDS** | $0.51570673646355432664$ | C |

A numerical note for the record, since the two numbers are adjacent in the same block:
$\theta_2/\pi$ at place 1 is $0.693856106095$ and $\log 2 = 0.693147180560$; they differ by
$7.1\times10^{-4}$ and are not the same number.

### A.4 The lepton Banach equation in the gas's variables (§7.3.1c; the note; receipt 77)

| # | claim | my receipt | verdict | numbers | tier |
|---|---|---|---|---|---|
| A22 | $\operatorname{charpoly}(B_2(p))=(T-3)\operatorname{charpoly}(T_2\mid S_2(\Gamma_0(p)))$ at 263 and 349 | 78 (1) | **HOLDS** | exact; $\dim S_2=22,28$; $H=23,29$; $\max\lvert\lambda_{\rm cusp}\rvert=2.570767676003$, $2.797426875983<2\sqrt2$ | T (Jacquet–Langlands) + C |
| A23 | $n^*=11.07952565046654$ (muon) and $16.94470160162334$ (tau) | 78 (2) | **HOLDS** | by bisection on $n-F(n)$ (not by iteration): $11.07952565046653566637$ and $16.94470160162334451123$ | C |
| A24 | $Z_p-H=-u\,\partial_u\log\det(I-uB)=\operatorname{Tr}[uB(I-uB)^{-1}]$ | 78 (3), E-1 (1) | **HOLDS** | symbolic identity; finite difference vs analytic $\lvert$diff$\rvert=8.6\times10^{-27}$, $8.4\times10^{-27}$ | T |
| A25 | $F_n=-0.00144924308777$, $-0.000302920890690$; $V''=1-F_n$ | 78 (3) | **HOLDS** | $-0.00144924308776934240$, $-0.000302920890689900765$ | C |
| A26 | interval certificate: self-map on $b\pm0.01$ and contraction, bounds $<0.001729$ and $<0.000367$ | 78 (4) | **HOLDS** | my `RealIntervalField(220)` bounds: $0.001728874144$ and $0.0003661527917$; self-map strict at both levels | T (interval arithmetic) |
| A27 | $t=2^{-s}$, $u=t/(1+2t^2)$, $x=1/u=2^s+2^{1-s}$, invariant under $s\to1-s$, minimum $2\sqrt2$ at $s=\tfrac12$ | 78 (3)(5) | **HOLDS** | exact; $\lvert 2^s+2^{1-s}-x\rvert<3.1\times10^{-64}$ at both roots | T |
| A28 | each cuspidal factor $1-\lambda t+2t^2$ is HY's $1-2r\cos\theta+r^2$ with $r=\sqrt2 t$, $\lambda=2\sqrt2\cos\theta$ | 78 (3) | **HOLDS** | exact rational identity; and HY's own $\beta$ is our $s-\tfrac12$ because $r=2^{1/2-s}$ | T |
| A29 | $N_a=(\lambda t-4t^2)/(1-\lambda t+2t^2)=\sum_\pm re^{\pm i\theta}/(1-re^{\pm i\theta})$ | 78 (3) | **HOLDS** | exact; and the summed conversion at the roots to $0$ and $9.9\times10^{-69}$ | T |
| A30 | the $s$-table: photon $1$; electron $\tfrac12+1.744837513313\,i$ with $\cos^2(\tau\log2)=1/8$; muon $7.691803595388$; tau $11.763721827174$ | 78 (5) | **HOLDS** | $s_\mu=7.69180359538817521$, $s_\tau=11.7637218271735256$; $s_\tau-s_\mu=4.071918231785$; $s_\mu-1=6.691803595388$; $n\log\varphi/\log2=7.691871089699$, $11.763722065811$ | C |
| A31 | Ollivier–Ricci tangent, row sums zero, $dn^*/d\rho=-0.00001715458846558$, $-0.00004583310571165$ | 79 | **HOLDS** | my own exact optimal transport, **certified on 32/32 and 42/42 edges**: $-0.000017154588465581909534$ and $-0.000045833105711648074263$; $\lvert$diff$\rvert=1.9\times10^{-18}$ both | C |
| A32 | $d\log m/d\rho=-0.000008254990823669$, $-0.00002205543244765$ | 79 | **HOLDS** | $-8.2549908236690929866\times10^{-6}$, $-2.2055432447651904684\times10^{-5}$ | C |
| A33 | finite-difference check at $h=10^{-3},10^{-4}$ | 79 | **HOLDS** | my errors $5.7\times10^{-15}\to5.7\times10^{-17}$ (muon), $4.1\times10^{-18}\to4.1\times10^{-20}$ (tau) | C |

### A.5 The cited theorems (mandate (e))

| # | citation | what the theorem says | verdict |
|---|---|---|---|
| A34 | **Gross–Zagier per place** (Links 6, 13) | Gross–Zagier 1986, Thm I.6.3 / V.1.3: for a newform $f$ of weight 2 level $N$ and $K$ satisfying the Heegner hypothesis, $L'(f,K,1)=\frac{8\pi^2\lVert f\rVert^2}{u^2\sqrt{|D|}}\langle y_f,y_f\rangle$ with $L(f,K,s)=L(f,s)L(f\otimes\chi_D,s)$. The height pairing is $K_f$-valued and its $\sigma$-component obeys the same formula with $f^\sigma$. | **HOLDS as cited.** The hypotheses are met: $N=167$ prime, $(D/167)=+1$ (so 167 splits), $\gcd(D,167)=1$, $D<-4$ so $u=1$. The normalisation constant is independently verified on nine control points. Zhang 2001 is not needed at prime level; citing "Gross–Zagier–Zhang" is not wrong, it is broader than required. |
| A35 | **Kohnen–Zagier** (Link 9) | Kohnen–Zagier 1981 (level 1) and Kohnen 1985 (odd squarefree level): $\lvert c(\lvert D\rvert)\rvert^2/\langle g,g\rangle = \text{const}\cdot\sqrt{\lvert D\rvert}L(f\otimes\chi_D,1)/\langle f,f\rangle$ for fundamental $D$ with $(D/p)=w_p$ at every $p\mid N$. | **HOLDS as cited.** At $N=167$ prime the condition is $(D/167)=w_{167}=+1$, i.e. the Heegner condition, exactly as Link 9 uses it. |
| A36 | **Kohnen's sign condition** (Link 10) | Kohnen 1982/1985: the plus-space newform attached to $f$ has $c(\lvert D\rvert)=0$ unless $(D/p)=w_p$ for every $p\mid N$. | **HOLDS as cited.** $w_{167}(f_6)=-a_{167}=+1$, verified from the q-expansion; so $c=0$ at every inert $D$. |
| A37 | **twisted root-number formula** (Link 14) | Atkin–Li: $\varepsilon(f\otimes\chi_D)=\varepsilon(f)\chi_D(-N)$ for $\gcd(D,N)=1$. With $\varepsilon(f_6)=-1$ and $D<0$: $\chi_D(-N)=\chi_D(-1)\chi_D(N)=-(D/167)$, giving $\varepsilon=(D/167)$. | **HOLDS as cited**, and verified numerically at all fifteen $D$, both places. |
| A38 | **Kolyvagin–Logachev** (Link 2) | KL 1989: for a modular abelian variety $A_f$ with $\operatorname{ord}_{s=1}L(f,s)\le1$, $\operatorname{rank}A_f(\mathbb{Q})=[K_f:\mathbb{Q}]\cdot\operatorname{ord}$ and $Ш$ is finite. | **HOLDS as cited**, conditional on the computed $L'\ne0$ at both places, which this check reproduces to 32 digits. The statement is for the isogeny class, so "subvariety" versus "optimal quotient" does not change the rank. |
| A39 | **Gross–Kohnen–Zagier** (Link 8) | GKZ 1987, Thm C: for $N$ prime, $\sum_D y_D q^{|D|}$ is a weight-$3/2$ form with values in $J_0(N)(\mathbb{Q})\otimes\mathbb{Q}$. | **HOLDS as cited**, with the standing caveat that GKZ gives it in $J_0(N)(\mathbb{Q})\otimes\mathbb{Q}$ — the integrality of the multipliers, and the normalisation $c(20)=1$, are computation, which the chapter already marks as such. My census gives the multipliers independently of any half-integral form and agrees on all 30 non-torsion discriminants. |

### A.6 The golden-sector trace heights (§7.3.1; receipt 137 block (4))

| # | claim | my receipt | verdict | numbers | tier |
|---|---|---|---|---|---|
| A40 | $\operatorname{tr}(B_2(167)^{2n}\mid_{\rm odd})=L_{2n}=\operatorname{Tr}(\varphi^{2n})$, $n=1..7$ | 143 (iv) | **HOLDS** | $3,7,18,47,123,322,843$, all three columns identical; the odd projector $(I-W)/2$ has rank 2, $W^2=I$, $[W,B]=0$ | C |
| A41 | these are the trace-form heights at $w=1$ | 143 (iv) | **HOLDS** | $\operatorname{Tr}(1\cdot x^2)$ at $x=\varphi^n$ is $\varphi^{2n}+\varphi^{-2n}=L_{2n}$: exact | T |
| A42 | generating function $(2-3u^2)/(1-3u^2+u^4)$, and $1-3u^2+u^4=(1-\varphi^2u^2)(1-\varphi^{-2}u^2)$ | 143 (iv) | **HOLDS** | agrees to $O(u^{18})$; the factorisation is exact in $\mathbb{Q}(\sqrt5)$ | T |
| A43 | the $47$ of $\eta_B=(65/16)\varphi^{-47}$ is the height of the fourth rung | 143 (iv) | **HOLDS** | $L_8=47$ | C |

---

## (B) Errors and overstatements found, with proposed corrected sentences

**B1 — the Deligne clause overshoots (Ch4 §4.5.2d; Turok note Link 13).**
Current: "*the Deligne bound is the statement that the massive modes' chemical potentials are
imaginary*" (chapter) and "*Deligne's bound is the statement that the massive modes' chemical
potentials are imaginary and the photon's alone are real*" (Turok note).
The cuspidal chemical potentials are $\tfrac12\log p\pm i\theta_p$ — they have a nonzero real part.
The chapter's own preceding sentence and table are right; the compressed clause is not.
Proposed replacement (both places): "*the Deligne bound is the statement that both Satake
parameters of a massive mode sit at the same real chemical potential $\tfrac12\log p$, so that the
pair differs only in an imaginary part $\pm i\theta_p$; the photon's two modes, at $\log p$ and $0$,
are the only ones with unequal real potentials.*" Verified in receipt 142 (1):
$|a_p|\le2\sqrt p \iff$ the roots of $X^2-a_pX+p$ are complex conjugates of modulus $\sqrt p
\iff \operatorname{Re}\mu_p=\tfrac12\log p$ at both parameters.

**B2 — two digits of the BSD ratio (Link 3b; Turok note Link 3).**
Current: "$7.332671990304$". Recomputed at 260 bits with $L$-values independent of PARI:
$7.3326719902867398600$. The quoted string is right to 11 significant figures and wrong in the
12th and 13th; it inherited the truncation of the 12-digit $h_1,h_2$ that receipt 137 was fed.
Proposed: quote "$7.33267199029$" (or the full $7.3326719902867$). The same applies to the
Turok note's "$7.3327$", which is correct as written.

**B3 — the BSD torsion factor and the polarisation (Link 3b; Turok note Link 3).**
Current: "$\dots/\,|A_f(\mathbb{Q})_{\mathrm{tors}}|^2$" and "over the torsion squared and the
index squared". For an abelian variety that is not principally polarised, BSD's denominator is
$|A(\mathbb{Q})_{\mathrm{tors}}|\cdot|A^\vee(\mathbb{Q})_{\mathrm{tors}}|$, and $\operatorname{Reg}$
is the $A\times A^\vee$ Néron–Tate pairing. Chapter 5 §5.3.3 records that the polarisation $A_f$
inherits from $J_0(167)$ is **not** principal ($A\cap B$ of order 16, modular degree 4), so the two
torsion orders are not automatically equal and the height used is the polarisation-induced one.
Proposed replacement for the BSD sentence of Link 3b: "*Birch–Swinnerton-Dyer reads
$L'(f_6^{\sigma_1},1)L'(f_6^{\sigma_2},1)=\Omega_{A_f}\operatorname{Reg}(A_f)\,|Ш|\prod_pc_p/
(|A_f(\mathbb{Q})_{\rm tors}|\,|A_f^\vee(\mathbb{Q})_{\rm tors}|)$, with $\operatorname{Reg}$ the
$A_f\times A_f^\vee$ pairing; the height computed here is the one induced by the $J_0(167)$
polarisation, which is not principal (§5.3.3).*"

**B4 — the ratio can now be reduced, not merely named (Link 3b, Link 12(ii); Turok note Links 3, 12).**
Sage computes, for the two-dimensional factor $A_f=\,$`167a` of $J_0(167)$ (receipt 143 (ii)):
rational torsion subgroup order $=1$ (`multiple_of_order` $=$ `divisor_of_order` $=1$, so this is
proved, not bounded), cuspidal subgroup order $=1$, Tamagawa number at 167 $=1$ with bounds
$(1,1)$ and no unknown primes, modular degree 4, conductor $27889=167^2$. Since 167 is the only
bad prime, $\prod_pc_p=1$. Hence
$$\boxed{\;7.3326719902867\;=\;\frac{\Omega_{A_f}\,|Ш(A_f)|}{[\mathbb{Z}[\varphi]P:\mathbb{Z}[\varphi]y_K]^{2}}\;}$$
(assuming $|A_f^\vee(\mathbb{Q})_{\rm tors}|=1$ as well). This replaces "one number … divided by the
torsion squared and the index squared" with a two-unknown statement, and it makes the open item of
Link 12(ii) sharper: if $Ш$ is trivial and $y_K$ generates, then $\Omega_{A_f}=7.33267199029$ exactly.

**B5 — "the Petersson norm 0.6474" is a ratio, not a norm.**
§7.3.1 writes "*its three ingredients across the places are $L'$: 1.3624, $L(\otimes\chi_{-20},1)$:
0.3791, $\langle f,f\rangle$: 0.6474*" — the phrase "across the places" makes these place-2/place-1
ratios and the chapter is correct. Recomputed (receipt 144): $1.3624245545136$, $0.3791269853129$,
$0.6474430521975$. For the record, so the number is not re-used as a norm:
$\langle f^{\sigma_1},f^{\sigma_1}\rangle_{\rm PARI}=0.0038565430402825$,
$\langle f^{\sigma_2},f^{\sigma_2}\rangle_{\rm PARI}=0.0024968919969315$, and
$168\cdot\langle f^{\sigma_1},f^{\sigma_1}\rangle_{\rm PARI}=0.6478992308$ — close to, and distinct
from, the ratio $0.6474430522$.

**B6 — the census is no longer incomplete (§7.3.1, Turok note Link 7).**
"three were not finished at the second place by the PARI run ($-164,-184,-187$)" and "of the 27
non-torsion points" can be updated: all 36 are now computed at both places (receipt 141), giving 30
non-torsion, 27 of them unit multiples on rungs $-2\dots+2$, and the three completed values agree
with receipt 110's Kohnen coefficients. Proposed: "*of the 30 non-torsion points, 27 are unit
multiples of one point occupying five consecutive rungs, two are $\sqrt5$ times it and one is $2$
times it; the three discriminants the first PARI run left unfinished at the second place
($-164,-184,-187$) were completed independently on 2026-09-06 and match the Kohnen coefficients
$c(164)=1$, $c(184)=\varphi^2$, $c(187)=-2$.*"

**B7 — nothing else quoted is wrong.** Receipt 144 recomputes every derived constant in §7.3.1,
§7.3.1b and §4.5.2d. All agree to their quoted precision, including the ones most exposed to
rounding: the crossing rung ($-0.11735672$; "$-0.1174$", "$-0.117$" and "$0.12$" are all correct
roundings), $\log(h_2/h_1)/\log\varphi=-0.46942687590$ (quoted $-0.46943$),
$\rho(-15)/\rho(-20)=6.8541019662497=\varphi^4$, $\hat h(y_K)=0.31802314431640$ and
$0.43704515034317$ at the next rung.

---

## (C) Tie-together: candidates, runs, verdicts

Each hypothesis was written into the receipt header before its run.

**C-i — integer relations for the lepton temperatures (receipt 143 (i)).**
*Hypotheses (stated first):* H1 $n^*_\mu,n^*_\tau$ algebraic of degree $\le8$ with small height —
prediction NO. H2 $s^*_\ell$ a small-integer $\mathbb{Q}$-combination of
$\{1,\log\varphi/\log2,\log h_1/\log2,\log h_2/\log2,\log\hat h/\log2,\log L'_1/\log2,\log L'_2/\log2\}$
— prediction NO. H3 $s^*_\tau-s^*_\mu$ algebraic of degree $\le6$ — prediction NO. H4 $1-3u$ at the
roots algebraic of small degree — prediction NO.
*Run:* `algdep` at two precisions (140 bits and 560 bits) with the stability criterion "same
polynomial and height $\le10^4$"; `lindep` at 140 and 560 bits.
*Numbers:* every height grows from $\sim10^5$ at 42 digits to $\sim10^{10}$–$10^{26}$ at 150 digits
and the polynomial changes — the noise floor, in every case. `lindep` coefficients grow from
$4.5\times10^5$ to $1.5\times10^{17}$. **Verdict: all four REJECTED — clean negatives**, and they
agree with §7.5.5's own registered negative ("at 500-digit precision neither $n^*_\mu$ nor $n^*_\tau$
satisfies a polynomial of degree $\le18$"). The precision-limited entries ($h_2/h_1$, $\hat h$, the
BSD ratio, all known here to 24 digits) are also rejected, consistent with receipt 104's `algdep`.
The one exact relation in this coordinate is the change of variable itself:
$n\log\varphi/\log2=s+\log_2(1+2^{1-2s})$, reproduced to $2\times10^{-180}$.

**C-ii — decomposing the BSD ratio (receipt 143 (ii)).** *Result:* the three Sage-computable
factors are all trivial (B4 above), reducing the ratio to $\Omega_{A_f}|Ш|/\text{index}^2$
(the ratio is $7.3326719902867$ in receipt 104's normalisation and carries the factor of section (F)).
*What Sage cannot do:* `Newform.period(M)` raises `TypeError: unsupported operand parent(s) for *:
'Number Field in a0 with defining polynomial x^2 + x - 1' and 'Real Field with 60 bits'` — Sage
10.7's period routine is written for rational coefficient fields only. `ModularAbelianVariety`
exposes `lattice()`, `homology()`, `lseries()`, `modular_degree()`, `rational_torsion_subgroup()`,
`tamagawa_number()` but **no period map**. So $\Omega_{A_f}$ is **UNVERIFIED**: computing it needs a
numerical integration of the two newform conjugates over a basis of the integral homology of $A_f$
(the Manin-symbol period map), which is not in Sage and which I did not build.

**C-iii — the exact Ward $=$ Eisenstein bridge. This is the best finding of this check
(receipt 143 (iii), receipt 142 (3)).** With $t=2^{-s}$ and $u=t/(1+2t^2)=1/x$ the lepton kernel's
Ward factor is, identically in $t$,

$$\boxed{\;1-3u \;=\; \frac{(1-t)(1-2t)}{1+2t^2}\;=\;\frac{(1-2^{-s})(1-2^{1-s})}{1+2^{1-2s}}\;}$$

— the Eisenstein Euler factor of the Ihara zeta at $q=2$, divided by the Jacobian of the change of
variable. Its only zeros are $s=0$ and $s=1$: **the Ward mode of the lepton determinant vanishes
exactly at the photon's two Ihara poles**, and at the muon and tau it equals
$0.985491004903156021$ and $0.999137243872859989$ (both reproduced from the main session's
$0.985491004903$, $0.999137243873$). The identity extends to the whole determinant:

$$\det(I-\varphi^{-n}B_2(p)) \;=\; \frac{(1-t)(1-2t)\prod_{f\ \rm cusp}(1-a_f(2)t+2t^2)}{(1+2t^2)^{H}}
\;=\;\frac{1}{(1+2t^2)^{H}\,Z_2^{(p)}(s)},$$

with $Z_2^{(p)}(s)$ the level-$p$ conformal primon gas's **local** partition function at the place 2
(all $H$ modes). Hence, exactly,

$$V(n)\;=\;\tfrac12(n-b-\delta)^2\;+\;\frac{c}{\log\varphi}\Bigl[H\log(1+2t^2)+\log Z_2^{(p)}(s)\Bigr].$$

Checked to $1.8\times10^{-65}$ and $1.8\times10^{-66}$ at the two roots, with
$Z_2^{(263)}(s^*_\mu)=1.0094844140179265311$ and $Z_2^{(349)}(s^*_\tau)=1.0008620110892445410$.
This upgrades §7.3.1c's "one partition-function family read twice" from an identification to an
**identity at the level of the local factors**: the lepton potential is the level's own local
grand potential at the Hecke place 2, at the temperature the mass sets, plus a Jacobian. The one
thing that stays identification-grade is calling $Z_2^{(p)}$ "the gas" — it is one Euler factor of
$\prod_fL(f,s)$, not the full product.

Two consequences, both exact: the lepton domain $u<1/3$ is $x>3$ is $s>1$, so **both leptons sit
strictly on the cold side of the photon's Hagedorn point $s=1$** ($s_\mu=7.6918$, $s_\tau=11.7637$);
and $Z_{\rm lin}=1/\det(I-uB)$ has its pole exactly at $u=1/3$, the Perron/Ward eigenvalue
(smallest root of $\det(I-uB)$ computed as $0.333333\ldots$ to 90 digits).

Also recorded (receipt 142 (3)): $\det(I-uB+2u^2I)$ at level 167 has degree 30 and factors as
$(1-u)(1-2u)\cdot(4u^4+2u^3+3u^2+u+1)\cdot(\text{degree-24 wild factor})$; the golden quartic's four
roots all have $|u|=1/\sqrt2$ exactly, i.e. $\operatorname{Re}s=\tfrac12$ with
$\operatorname{Im}s=\pm3.1448057594,\pm1.9483755987$. So the **local** golden factor's zeros are on
the Ramanujan circle $\operatorname{Re}s=\tfrac12$ while the **global** $L(f_6,s)$ has its central
zero at $s=1$; both statements in Link 13 are true and they are about different objects.

**C-iv — the trace heights (receipt 143 (iv)).** $\operatorname{tr}(B^{2n}|_{\rm odd})=L_{2n}=
\operatorname{Tr}(w x^2)$ at $w=1$, $x=\varphi^n$: verified, all three columns equal for $n=1..7$,
generating function confirmed to $O(u^{18})$. Registered negative: the two quadratics are different
objects — $1-3u^2+u^4$ is the characteristic polynomial of $\varphi^2$ (a real quadratic unit),
while the golden **Ihara** factor at $q=2$ is $4u^4+2u^3+3u^2+u+1$; their resultant is $7600\ne0$,
so they share no root. The trace-height generating function is not the local $L$-factor.

**C-v — the boson/fermion duality behind the audit's sign (receipt E-1 (12)).** On the finite
spectrum, $\det(I-uB)=\sum_k(-1)^ke_ku^k$ (elementary symmetric — one quantum per mode, signed) and
$Z_{\rm lin}=1/\det(I-uB)=\sum_kh_ku^k$ (complete homogeneous — unrestricted occupation), and their
product is 1 to $O(u^{16})$: at level 167, $e=(1,4,-17,-78,99,578,-212,-2066,10,3778,550,-3351,-710,
1113,324,-27)$ and $h=(1,4,33,122,638,2234,9523,32084,122051,399860,1417666,4549687,15398617,
48662121,159521459,498267098)$. This is the finite-spectrum form of $\zeta(s)\cdot\sum\mu(n)n^{-s}=1$
that Chapter 2 attaches to Spector's supersymmetric primon gas. So the sign the cell-action audit
needs, $\Gamma_F=-\log\det K=+\log Z_{\rm lin}$ against the bosonic
$\Gamma_B=+\tfrac12\log\det K$, **is** that duality — as an identity about symmetric functions of
the $H$ eigenvalues at the single place 2. Reading those $H$ modes as Spector's primes is
identification-grade: Spector's $(-1)^F=\mu(n)$ lives on the primes, and here the index set is the
level's spectrum at one place.

---

## (D) What I could not verify, and what it would take

1. **$\Omega_{A_f}$, the real period of the golden surface.** Sage 10.7 cannot compute it
   (`Newform.period` fails on a degree-2 coefficient field; `ModularAbelianVariety` has no period
   map). It would take a numerical Manin-symbol period map: integrate $f_6^{\sigma_1},f_6^{\sigma_2}$
   over a basis of $H_1(A_f,\mathbb{Z})$ via continued-fraction path splitting, then take the real
   period as $c_\infty$ times the covolume of the $+1$ eigenlattice under complex conjugation. With
   it, and $Ш$ (bounded by Kolyvagin), the index $[\mathbb{Z}[\varphi]P:\mathbb{Z}[\varphi]y_K]$
   would be decided from $\text{ratio}=\Omega|Ш|/\text{index}^2$ — where the ratio itself carries
   the normalisation factor of section (F).
2. **$|A_f^\vee(\mathbb{Q})_{\rm tors}|$.** Sage's routine is for the abelian subvariety of
   $J_0(167)$; the dual's torsion is not exposed. Needed to make B4's boxed identity unconditional.
3. **$|Ш(A_f)|$.** Kolyvagin–Logachev gives finiteness; the order is not computed here.
4. **The signs of the Kohnen coefficients** $c(|D|)$. Heights give $|\sigma_i(c_D)|$ only, so my
   census confirms the magnitudes ($1,\varphi^{\pm1},\varphi^{\pm2},\sqrt5,2$) and not the signs;
   the signs remain receipt 110's computation from the plus-space Hecke matrices.
5. **Receipt 110's Kohnen eigenform itself.** I did not rebuild the weight-3/2 form; I checked its
   consequences (the multiplier table, including three discriminants it predicted that receipt 109
   had not reached) from heights alone. Rebuilding it independently would need a second
   half-integral-weight implementation.
6. **The provenance of $b$, $c$ and $\delta$** in the lepton equation — see (E) item 11.
7. **The transport factor $m$ that converts receipt 104's absolute heights into a height on $A_f$**
   — see (F) F5. The elliptic law $\kappa=\deg\varphi/2$ is verified on 36 rows; what plays the
   role of $\deg\varphi$ for a two-dimensional factor with a non-principal induced polarisation is
   not settled here. The choice-free quantity (the theta-height in $J_0(167)$) is given instead.

---

## (E) The cell-action / lepton-Banach audit (`cell_action_lepton_audit.md`)

Receipts: `experiments/sage/cell_action_lepton_audit_opus_1_identities.sage`,
`..._2_weighted_berezin.sage`, `..._3_ricci_scale_obstruction.sage` (+ `_out/`). I read
`experiments/sage/_out/cell_action_lepton_audit_check.txt` first and went past it in every item.

**E1 — the exact stationary identity. HOLDS.** Symbolically (four generic eigenvalues):
$-u\,\partial_u\log\prod(1-u\lambda)=\operatorname{Tr}[uB(I-uB)^{-1}]=\operatorname{Tr}[x(xI-B)^{-1}]-H$.
Numerically at 300 bits, at the two roots, by central finite difference in $n$ with $h=10^{-60}$:
muon $0.00546651851384875059585527$ against the analytic $0.00546651851384875059585527$
($\lvert$diff$\rvert=6.0\times10^{-31}$, and $5.1\times10^{-90}$ between the two analytic forms);
tau $0.000418710784902466878751141$ ($1.3\times10^{-30}$, $5.8\times10^{-90}$).
$V'(n^*)=2.4\times10^{-90}$ and $6.8\times10^{-91}$. *Tier: theorem for the identities, computation
for the roots.*

**E2 — the bosonic Gaussian and its sign. HOLDS; the Krein data do not change it.**
$H_0=3I-B$ has all eigenvalues $\ge0$ (min $=0$, the photon) with $\dim\ker H_0=\dim\ker H_0^2=1$;
$\det{}'H_0=90387$, $\det{}'H_0^2=8.1698\times10^9$, so
$\Gamma_{\rm scalar}=+\tfrac12\log\det{}'H_0^2=+\log|\det{}'H_0|=11.4118557307295584$. The
one-mode Gaussian $\int d\phi\,e^{-k\phi^2/2}=\sqrt{2\pi/k}$ fixes the $+\tfrac12$.
The kernel is fixed and second order: $I-uB$ at $u=1/3$ **is** $H_0/3$ (exact), and the lepton roots
are far from there — $u^*_\mu=0.00483633169894799301$ and $u^*_\tau=0.000287585375713337010$,
i.e. $u^*/(1/3)=0.0145$ and $0.00086$. On the Krein question the audit missed nothing: the
indefiniteness $(8^+,7^-)$ lives in $B$, whereas $H_0^2$ is a square and is positive semidefinite
both in the coordinate metric and in the Brandt weight metric ($G=D^{-1}$: $GH_0^2$ symmetric with
all eigenvalues $\ge0$), so the Gaussian is convergent with no contour problem; and $W=T_{167}$
($W^2=I$, $[W,B]=0$) commutes with $H_0^2$ and only block-diagonalises the determinant — it does
not turn it into a ratio. *Tier: theorem for the algebra, computation for the spectra.*

**E3 — the Grassmann representation. HOLDS, including an explicit Berezin integral at the real
size.** (a) Exterior algebra, exact: at $N=4$ and $N=5$ the top coefficient of $(-1)^NQ^N/N!$ with
$Q=\bar\chi K\chi$ equals $\det K$ up to the ordering sign ($-363$ vs $-363$; $-1331$ vs $-1331$).
(b) At the actual sizes, $\int d\psi\,e^{\frac12\psi^TA\psi}=\operatorname{Pf}(A)$ with
$A=\begin{pmatrix}0&K^T\\-K&0\end{pmatrix}$: at $N=23$ (46×46) and $N=29$ (58×58), evaluated at a
rational $u$ within $2^{-100}$ of $u^*$, $\operatorname{Pf}(A)=(-1)^{N(N-1)/2}\det K$ **exactly**,
with $\det K=0.98953935744409581736$ and $0.99913393856542819467$. (c) An independent bisection on
$dA_{\rm eff}/dn=0$ returns $11.07952565046653566637$ and $16.94470160162334451123$ — the same roots
to the last printed digit ($\lvert$diff$\rvert=0$). One complex multiplet; no fractional species
count. One thing worth adding to the note: $A_{\rm eff}=(\log\varphi/c)\,V$ exactly, so the two
potentials have the same stationary points and curvatures scaled by $\log\varphi/c=2.0852512419249$
(muon) and $0.67078011978005$ (tau) — the audit's "$c$ is the inverse stiffness of the bare modulus"
is precisely this rescaling. *Tier: theorem.*

**E4 — the Ward/Eisenstein mode. HOLDS.** $K\mathbf1=(1-3u)\mathbf1$ (max residual $0$ and
$4.9\times10^{-91}$); $1-3u=0.985491004903156021$ and $0.999137243872859989$, reproducing the main
session's $0.985491004903$ and $0.999137243873$; response $3u/(1-3u)=3/(x-3)=0.0147226053050273906$
and $0.000863501118020375359$, equal to the last digit. The rewrite
$\operatorname{Tr}[x(xI-S)^{-1}]-H=\operatorname{Tr}[uS(I-uS)^{-1}]$ is a symbolic identity: it moves
the $H$ and does not project out the Eisenstein mode, which still contributes $3/(x-3)\ne0$. On
$u<1/3$, $K$ is invertible with $\det K>0$, so no priming or gauge fixing is appropriate — correct.
In the temperature coordinate, $1-3u=(1-t)(1-2t)/(1+2t^2)$ identically, vanishing exactly at $s=1$
and $s=0$ (C-iii). *Tier: theorem.*

**E5 — the weighted local form and the Berezin measure. HOLDS. The metric is $G=D^{-1}$.**
The Brandt relation is $BD=DB^T$ with $D=\operatorname{diag}(\text{monodromy weights})$ (verified at
167, 263, 349), so the metric for which $B$ is self-adjoint is $G=D^{-1}=\operatorname{diag}(1/w_i)$:
$B^TG=GB$ exactly at all three levels, $G$ symmetric positive definite. Weights: level 167
$[1,1,1,1,1,1,1,1,1,1,2,1,1,3,1]$ ($\det G=1/6$), level 263 $[2,1,\dots,3,\dots]$ ($\det G=1/6$),
level 349 all 1 ($\det G=1$). $S=G^{1/2}TG^{-1/2}$ is symmetric to $2.3\times10^{-72}$ at 240 bits
(exactly at 349). $\det[G(I-uT)]=\det G\cdot\det(I-uT)$ **identically in $u$** at all three levels,
so the induced measure $(\det G)^{-1}d\bar\eta\,d\eta$ gives $\det(I-uT)=\det(I-uS)$ with no
$\log\det G$; the coordinate-fixed measure gives the extra $-\log\det G$, which is
$n$-independent at fixed $G$. The Grassmann Jacobian direction is checked explicitly: with
$\chi=M\eta$ the kernel becomes $M^TKM$ with determinant $(\det M)^2\det K$, and
$\int d\bar\chi d\chi=(\det M)^{-2}\int d\bar\eta d\eta$, so the two Berezin integrals agree
(exterior algebra at $N=3$, exact). *Tier: theorem.*

**E6 — metric-compatible transport and the separate Ward condition. HOLDS.**
$\Omega=\tfrac12G^{-1}\dot G$ gives $\Omega^TG+G\Omega-\dot G=0$ identically for symmetric $G,\dot G$
(generic symbolic $3\times3$). The two conditions are genuinely independent: $G=\operatorname{diag}
(1,2,3)$ with $T=\begin{pmatrix}1&1&1\\ \frac12&2&1\\ \frac13&\frac23&0\end{pmatrix}$ has $T^TG=GT$
and $T\mathbf1=(3,\tfrac72,1)\ne3\mathbf1$ — metric compatibility does not force the row-sum
identity. The two-site example is confirmed symbolically: $T\mathbf1=3\mathbf1$, $T^TG=GT$,
$\det[G(I-uT)]-\det G\det(I-uT)=0$, and $(I-uT)\mathbf1=(1-3u)\mathbf1$, with the same Ward
eigenvalue for $(1-3u)I+u(3I-T)$. *Tier: theorem.*

**E7 — the Ricci/vertex-scale obstruction. HOLDS, and the curvatures are re-derived exactly.**
My certified transport at level 167 reproduces **all nineteen** edge curvatures saved in
`_out/chemical_ricci_relationship.json` **exactly as rationals** (19/19 certified by LP duality),
multiset $\{-\tfrac23\times5,\ -\tfrac13\times4,\ 0\times6,\ +\tfrac13\times4\}$.
On the support $\{(i,j):i\le j,\ B_{ij}\ne0\}$ (22 pairs, 3 of them self-loops) the incidence matrix
$E$ ($E[e,i]{+}{=}1$, $E[e,j]{+}{=}1$) has rank 15, and $\operatorname{rank}[E\mid \text{vel}]=16$:
**the Ricci edge velocity has a component outside every vertex-scale-induced velocity.** The exact
least-squares split gives $\lVert\text{vel}\rVert^2=86/33$,
$\lVert E\,\text{scale}\rVert^2=375293/229680$, $\lVert\text{shape}\rVert^2=20297/20880$ — a
residual fraction of $0.373$, with $E^T\text{shape}=0$ exactly, a shape space of dimension
$22-15=7$, and 6 of the 7 basis vectors of $\ker E^T$ pairing non-trivially with the velocity (one
value $y\cdot\text{vel}=4$). The conclusion is normalisation-independent: the all-ones vector lies
in $\operatorname{col}(E)$, and the same rank jump holds for $\kappa$ itself.
The row-sum claim also holds: the unmodified edge-weight update $W_{ij}\to B_{ij}(1-\mathrm{d}t\,
\kappa_{ij})$ at $\mathrm{d}t=1/10$ gives row sums
$[44/15,31/10,47/15,46/15,91/30,46/15,91/30,89/30,89/30,47/15,19/6,3,3,89/30,46/15]$ — spread
$7/30$, not constant — while the row-stochastic construction $P=\operatorname{diag}(1/\deg)W$ has
all row sums 1 and $3P$ all row sums 3. *Tier: computation, with the algebra theorem-grade.*

**E8 — the affine kernel versus the perfect square. HOLDS.** $K=(1-3u)I+uH_0=I-uB$ identically in
$u$; $K^2=(1-3u)^2I+2u(1-3u)H_0+u^2H_0^2$ identically. Eigenvalue by eigenvalue on the 15-dim
spectrum, $(1-u\lambda)^2$ versus $(3-\lambda)^2$ (full table in the receipt): at $u=u^*_\mu$ the
$K^2$ eigenvalues run over $[0.971,1.025]$ while $H_0^2$ runs over $[0,30.79]$; at $u=1/3$,
$K=H_0/3$ so $K^2=H_0^2/9$, matching $(3-\lambda)^2/9$ exactly, not $(3-\lambda)^2$. Equality
$(1-u\lambda)^2=(3-\lambda)^2$ forces $\lambda=2/(1-u)$ or $\lambda=4/(1+u)$, at most two
eigenvalues for any $u$; so $K^2\ne H_0^2$ for every $u$. *Tier: theorem.*

**E9 — the Chapter 10 relation. HOLDS, and the audit's sign statement is right for §10.1's
definition.** §10.1 (`10_sm_lagrangian/chapter.md:57-60`) defines
$\Gamma_{\rm eff}(z)=-z+\log P(z)+122\log z$ with $P(z)=\det(zI-B_2(167))=\operatorname{charpoly}$ —
so it is $\det(zI-B)$, not $\det(I-zB)$. Then $\log\det(I-B/x)=\log\det(xI-B)-H\log x$ (verified to
$2.3\times10^{-89}$ and $2.9\times10^{-88}$ at the two roots), and $V$'s determinant term is
$-(c/\log\varphi)[\log P(x)-H\log x]=0.005042912545327268$ (muon), $0.001291685094564601$ (tau) —
the negative, $(H\log x)$-subtracted Chapter 10 determinant times $c/\log\varphi$, in the coordinate
$n=\log_\varphi x$. **Audit's statement: CORRECT.** One notational caution for readers: §7.5.5 uses
$P_p(q)=\det(I-qB)$ with $q=1/x$, the reversed polynomial — the two conventions are consistent
($Z_p$ is the same function) but the symbol $P$ means different things in §10.1 and §7.5.5.
*Tier: theorem.*

**E10 — the Ihara identity. HOLDS at all three levels.**
$\det(I-uB+2u^2I)=u^H\det((u^{-1}+2u)I-B)$ exactly in $\mathbb{Q}[u]$ at 167 (degree 30), 263
(degree 46) and 349 (degree 58). *Tier: theorem.* (Receipt 59 had 167; this extends it.)

**E11 — the seven "missing assumptions": provenance audit.** Verdicts are about the audit's own
named sources plus Chapters 4, 10, 11 — not a physics judgement.

| # | item | verdict | evidence |
|---|---|---|---|
| 1 | a dynamical lepton modulus $n$ with tree action $\tfrac12(n-b-\delta)^2$ | **present only as of 2026-09-06, and as an antiderivative** | the phrase "harmonic well" appears once, at `07_mass_spectrum/chapter.md:1266`, in §7.3.1c, which itself says "an antiderivative of the existing equation, not a derivation of a microscopic action". Absent from all ten named sources: `07_lepton_tower.sage:199-220`, `ch07_spectrum/04:27-38`, `ch07_spectrum/05:66-80` and `fresh_derivation/40/18:18-40` all iterate $n\to F(n)$ with no potential. |
| 2 | the first-order kernel $K=I-\varphi^{-n}B$ / the hopping law $u=\varphi^{-n}$ | **present only as a substitution, never derived** | the only occurrences of $u=\varphi^{-n}$ are `07_mass_spectrum/chapter.md:1255,1259` (§7.3.1c, 2026-09-06) and the audit itself. The named sources write $Z(\varphi^n)$ directly (`07_lepton_tower.sage:203`, `18_lepton_mass_from_lagrangian_inline.sage:22`). §7.5.5 (`chapter.md:1760+`) names the variable but derives no hopping law. |
| 3 | fermionic/ghost auxiliary fields giving $-\operatorname{Tr}\log K$ | **absent before 2026-09-06; now present as a construction** | "Grassmann" appears exactly once in Chapters 4/7/10/11, at `07_mass_spectrum/chapter.md:1269`, added today and pointing at `cell_action_lepton_audit.md`. "Berezin" and "ghost field" do not appear. Ch4's Krein passage (`04_substrate/chapter.md:5151-5182`) supplies an indefinite **metric**, not a Grassmann sector. |
| 4 | a derived normalisation $c/\log\varphi$ at 263 and 349 | **absent** | $c$ enters every named source as a hard-coded argument called `norm`: `07_lepton_tower.sage:199,215-216`; `ch07_spectrum/04:28,44-45`; `ch07_spectrum/05:66,76-77`; `fresh_derivation/40/18:18,44-47`. No file in the corpus derives $3/13$ or $33/46$; the only occurrences are restatements (`07_mass_spectrum/chapter.md:1249-1250`, `notes/Turok Correspondance/4_writeup_for_turok.md:690`). |
| 5 | treatment of the Ward zero mode and determinant positivity along the path | **present and settled, for the lepton domain** | Ward is established at all four levels (`11_qm_brandt_arithmetic/sage/21_probability_spine_ward.sage:24-29`; `04_substrate/sage/46:196-197`); the photon is the unique zero mode of $H_0^2$ (`04_substrate/chapter.md:5190`). On $u<1/3$ the lepton kernel $K=I-uB$ is invertible with $\det K>0$ (E4), so the priming that $H_0^2$ needs is not needed here. What is absent is any treatment along a **varying** path $B(\rho)$. |
| 6 | a joint geometric action whose variation gives the Ollivier–Ricci tangent | **absent** | no match for "variational principle", "action whose variation", "gradient flow of" in Chapters 4, 10, 11. `51_ward_rowsum_under_ricci_flow.sage:14-16,198-212` states the flow as an update rule and measures the row-sum damage; `cell_scale_ward_krein_model.sage:50-65` records the obstruction. Ch11 §11.6.7-§11.6.8d treats the flow as an identification and §11.6.8d lists the field equations as open. |
| 7 | independent origin for $\delta$ and the backbones $b$ | **$b$: present as framework-integer identifications. $\delta$: present only as the registered open conjecture.** | $b_\mu=144/13=Z_A^2/N_+$ (`05_brandt_hamiltonian/chapter.md:1699`, `appendices/G_cross_level/appendix.md:16`, `07_lepton_tower.sage:63`); $b_\tau=305/18=\sigma_1^2+m_5/h(E_7)$ (`ch07_spectrum/05:30`). The digits are "identified before the iterate" (`fresh_derivation/40/18:42-43`) and their origin is explicitly the registered open item: `07_mass_spectrum/SPECTRUM_DERIVATION.md:550` "The honest seam — Conjecture C3", and `18_lepton_mass_from_lagrangian_inline.sage:64` "OPEN (shared with alpha): why these specific framework-constant digits populate delta (Conjecture C3)". The base-240 convergence, but not the digit values, is derived from the Deligne bound (`07_mass_spectrum/RULES.md:319-321`). |

So the audit's list is accurate: items 1–4 and 6 are not consequences of the sources it names; item 5
is settled on the lepton domain and open along a flow; item 7 is half-present ($b$) and half the
existing Conjecture C3 ($\delta$). Its closing sentence — "the lepton Banach closure has an exact
one-loop auxiliary-fermion representation and a consistent local Ricci response, but its microscopic
identification with the existing perfect-square cell action remains assumption-dependent" —
**HOLDS**.

**E12 — the tie-together for the audit's fermionic sign.** Covered in C-v and C-iii above. Two
exact facts to add to the record, with numbers: the Ward/Eisenstein factor of the lepton kernel is
$1-3u=(1-2^{-s})(1-2^{1-s})/(1+2^{1-2s})$, vanishing exactly at the photon temperature $s=1$ (and at
$s=0$); $Z_{\rm lin}=1/\det(I-uB)$ has its pole exactly at $u=1/3$; and the lepton domain $u<1/3$ is
$s>1$, with $1-3u=0.985491004903156021$ at the muon and $0.999137243872859989$ at the tau (the main
session's $0.985491004903$ and $0.999137243873$ reproduced). The required fermionic sign is the
finite-spectrum boson/fermion duality $\bigl(\sum_k(-1)^ke_ku^k\bigr)\bigl(\sum_kh_ku^k\bigr)=1$ —
an **identity**; calling it Spector's supersymmetric primon gas is an **identification**, since
Spector's $(-1)^F=\mu(n)$ is indexed by the primes and this one by the level's spectrum at the
single place 2.

---

---

## (F) The modular-degree factor in the Gross–Zagier normalisation

Raised by the Chapter 6 agent (`CONNECT_CH06_OPUS_2026-09-06.md` §C(c), receipt
`06_alpha/sage/16b_E197_gross_zagier_in_the_gas_variables.sage`): on elliptic curves the constant
$\kappa$ in receipts 104/105's formula is $\deg\varphi/2$, not 1. Verified here independently.

### F.1 The elliptic law — VERIFIED, and it is degree-free (receipt 145)

Write $h^{(104)} := \sqrt{|D|}\,L'(f,1)\,L(f\otimes\chi_D,1)\big/\bigl(8\pi^2\,[\Gamma(1):\Gamma_0(N)]\,
\langle f,f\rangle_{\rm PARI}\bigr)$. Since $[\Gamma(1):\Gamma_0(N)]\langle f,f\rangle_{\rm PARI}
=\lVert f\rVert^2=\deg\varphi\cdot\mathrm{Vol}(E)/(4\pi^2)$ (Manin constant 1; verified in receipt
140 against PARI to $6.9\times10^{-19}$), the claim $\kappa=\deg\varphi/2$ is exactly equivalent to
the degree-free statement

$$\boxed{\;\hat h_E(y_K)\;=\;\frac{\sqrt{|D|}\;L'(E,1)\;L(E\otimes\chi_D,1)}{4\,\mathrm{Vol}(E)}\;}$$

with $\mathrm{Vol}(E)$ the covolume of the Néron period lattice and $\hat h$ Sage's canonical height.
Receipt 145 tests it on 18 rank-1 curves, 38 (curve, $D$) rows, with my own $L$-values (E$_1$ and
exponential sums from the q-expansion, cross-checked against Sage's `lseries` on the quadratic twist
to $\le3.4\times10^{-15}$ on every row), Sage's `modular_degree` and `period_lattice`, and Sage's
`heegner_point(...).point_exact()` traced to $E(\mathbb{Q})$:

| modular degree | curves | $\kappa=R\cdot\deg/2$ observed | $\deg/2$ |
|---|---|---|---|
| 2 | 37a1, 43a1, 53a1, 61a1, 79a1, 83a1 | $1.0000000000$ | 1 |
| 4 | 57a1, 58a1, 77a1, 91a1, 99a1, 123b1 | $2.0000000000$ | 2 |
| 6 | 92b1 | $3.0000000000$ | 3 |
| 8 | 129a1, 106b1, 229a1 | $4.0000000000$ | 4 |
| 10 | 197a1 | $5.0000000000$ | 5 |
| 28 | 141a1 | $14.0000000000$ | 14 |

$R=1$ to $10^{-10}$ on **36 of 38 rows**; the two exceptions are rows where the Heegner point is
torsion (197a1 at $D=-15$, and 79a1 at $D=-24$, where the twist has root number $-1$ — my
$\varepsilon=+1$ exp-sum returns a negative number there, which is the tell-tale). **Verdict:
$\kappa=\deg\varphi/2$ HOLDS.** *[computation on 36 rows; the equivalence to the boxed degree-free
form is exact algebra given $\lVert f\rVert^2=\deg\varphi\,\mathrm{Vol}(E)/(4\pi^2)$]*

### F.2 What the quantity $h^{(104)}$ intrinsically is — the choice-free statement

The degree in F.1 comes from the passage $J_0(N)\to E$, and can be removed. Let $\pi:J_0(N)\to E$ be
the modular parametrization on Jacobians and $\pi^\vee$ its dual, so $\pi\circ\pi^\vee=[\deg\varphi]$
and the $f$-isotypic idempotent is $e_f=\tfrac{1}{\deg\varphi}\pi^\vee\pi$. For $c_K$ the Heegner
class in $J_0(N)(K)$ and $y_K=\pi(c_K)$,

$$\langle c_f,c_f\rangle_{J_0(N)}=\tfrac{1}{\deg^2}\langle \pi^\vee y_K,\pi^\vee y_K\rangle_J
=\tfrac{1}{\deg^2}\langle y_K,\pi\pi^\vee y_K\rangle_E=\frac{\hat h_E(y_K)}{\deg\varphi}
=\frac{h^{(104)}}{2}.$$

So $h^{(104)}/2$ is the **theta-height in $J_0(N)$ of the $f$-isotypic projection of the Heegner
class** — intrinsic, with no modular degree and no polarisation choice in it; the residual $1/2$ is
the constant relating Gross–Zagier's $\langle\,,\rangle$ to the height normalisation Sage's
`EllipticCurve.height()` uses, and it is the same on every curve and every $D$ (verified
curve-by-curve in receipt 146 (1)). *[theorem for the algebra; computation for the constant $1/2$,
36 rows, 6 modular degrees]*

Applied at level 167, place by place, this gives the statement that needs no transport:

$$\hat h_{J_0(167)}\bigl(c_{f_6^{\sigma_1}}\bigr)=0.088447724905158505,\qquad
\hat h_{J_0(167)}\bigl(c_{f_6^{\sigma_2}}\bigr)=0.070563847253040604,$$

sum $0.159011572158199109$, $\mathrm{Reg}_J=5h_1h_2=0.031206058750432800$, and
$L'L'/\mathrm{Reg}_J=29.330687961147$.

### F.3 The factor for $A_f$ — determined as far as the data determine it

Sage's data for $A_f=\,$`167a` (receipt 146 (2)), independently confirming Chapter 5 §5.3.3: the
**modular kernel** is a finite subgroup with invariants $[2,2,2,2]$, order $16$; `modular_degree`
$=4$ (Sage defines it as the square root of the degree of the modular kernel, and it returns 2 for
37a1 and 10 for 197a1, matching `EllipticCurve.modular_degree`). $A_f\cap B$ has the same
invariants $[2,2,2,2]$.

Transporting the elliptic law by that modular degree gives $m=\deg/2=4/2=2$, i.e.
$h_\sigma^{\rm corrected}=2\,h_\sigma^{(104)}$. **This transport is identification-grade, not
theorem-grade**: the elliptic derivation used $\pi\circ\pi^\vee=[\deg\varphi]$, which is
multiplication by an integer only because $E$ is principally polarised and one-dimensional. For a
surface the composite $\pi\circ\theta^{-1}\circ\pi^\vee$ is an isogeny $A^\vee\to A$, not a scalar,
and the height on $A_f$ is defined only once a polarisation is named — and the one $A_f$ inherits
from $J_0(167)$ is not principal (§5.3.3; degree 16, confirmed above).

The full table of alternatives, with every number (receipt 146 (3)); the BSD ratio scales as
$\text{ratio}\to\text{ratio}/m^2$:

| normalisation | $m$ | $h_1$ | $h_2$ | $\hat h=h_1+h_2$ | $\mathrm{Reg}=5h_1h_2$ | $L'L'/\mathrm{Reg}$ |
|---|---|---|---|---|---|---|
| receipt 104 as it stands ($\kappa=1$) | $1$ | $0.176895449810$ | $0.141127694506$ | $0.318023144316$ | $0.124824235002$ | $7.332671990287$ |
| **theta-height of $c_f$ in $J_0(167)$ — choice-free (F.2)** | $\tfrac12$ | $0.088447724905$ | $0.070563847253$ | $0.159011572158$ | $0.031206058750$ | $29.330687961147$ |
| elliptic law transported by `modular_degree` $=4$ | $2$ | $0.353790899621$ | $0.282255389012$ | $0.636046288633$ | $0.499296940007$ | $1.833167997572$ |
| if the transport factor were $\tfrac14$ | $\tfrac14$ | $0.044223862453$ | $0.035281923627$ | $0.079505786079$ | $0.007801514688$ | $117.322751844588$ |
| if the transport factor were $4$ | $4$ | $0.707581799241$ | $0.564510778024$ | $1.272092577266$ | $1.997187760028$ | $0.458291999393$ |

### F.4 What is and is not affected

**Not affected — every ratio.** The factor $m$ is the same at both places and for every $D$, so
$h_2/h_1=0.797802852800401815$ in every row of the table, and every quantity of the form
$\sqrt{h_i(D)/h_i(D')}$ is untouched. Concretely: the whole rung table of receipt 109 and my
extension of it (A14), the $\varphi^{\pm1},\varphi^{\pm2},\sqrt5,2$ multipliers, the equalities at
$D=-20,-23,-35,-39$, the $\varphi^4$ shift, the crossing rung $-0.11735672$, the Kohnen–Zagier
check, and the whole of Link 14 (which uses $\sqrt{|D|}L(f^\sigma\otimes\chi_D,1)$ with no height at
all). Verified numerically in receipt 146 (3).

**Affected — the absolute numbers.** $h_1$, $h_2$, $\hat h(y_K)=0.318023$ (and $0.437045$ at
$D=-15$), $\mathrm{Reg}=5h_1h_2=0.124824$ and the BSD ratio $7.3327$, all of which appear in
§7.3.1, §7.3.1b Link 3b, §5.3.3, and Links 3 and 12 of the Turok note. Also affected: §7.3.1c's
$m_\ell^2=h_1\varphi^{2n^*}$ as a numerical scale (the shape is untouched).

### F.5 Proposed corrections

*(a) In receipt 104's header and every place the absolute heights are quoted*, replace the
statement "$\kappa_D=1$ for every $D$, calibrated on 37a1" with: "*$\kappa_D=\deg\varphi/2$ on
elliptic curves — 1 on 37a1, 43a1, 53a1 (degree 2), 2, 3, 4, 5 and 14 at degrees 4, 6, 8, 10, 28
(receipt 145, 36 rows); the calibration curve's degree being 2 is why $\kappa=1$ fitted it. The
quantity the formula computes with $\kappa=1$ is twice the theta-height in $J_0(N)$ of the
$f$-isotypic projection of the Heegner class.*"

*(b) The safest form of the §7.3.1 sentence* (replacing "$\hat h(y_K)=h_1+h_2=0.318023$ is the
canonical height, over $\mathbb{Q}$ in Sage's normalisation, of the Heegner point of the golden
surface"): "*$h_1+h_2=0.159012$ is the Néron–Tate theta-height in $J_0(167)$ of the $f_6$-isotypic
projection of the Heegner class at $D=-20,-23,-35$, and $0.218523$ one rung up at $D=-15$; the
corresponding height on $A_f$ itself depends on which polarisation $A_f$ is given, the one inherited
from $J_0(167)$ having degree 16 (§5.3.3), and is not fixed here.*"

*(c) Link 3b and Turok Link 3*: the regulator and the ratio inherit the same factor. In the
choice-free normalisation, $\mathrm{Reg}=0.031206058750$ and
$L'L'/\mathrm{Reg}=29.330687961147=\Omega_{A_f}|Ш|/\text{index}^2$ (using B4's
$|A_f(\mathbb{Q})_{\rm tors}|=1$, $c_{167}=1$). Whichever normalisation is chosen, the sentence
"one number, the real period would decompose it" survives; only the number changes.

### F.6 Verdict for (F)

| # | claim | verdict | tier |
|---|---|---|---|
| F1 | $\kappa=\deg\varphi/2$ on elliptic curves | **HOLDS** — 36 of 38 rows, modular degrees 2, 4, 6, 8, 10, 28 | C |
| F2 | equivalently $\hat h_E(y_K)=\sqrt{|D|}L'L_D/(4\mathrm{Vol}(E))$, degree-free | **HOLDS** | T given $\lVert f\rVert^2=\deg\varphi\,\mathrm{Vol}/(4\pi^2)$, C for the rows |
| F3 | $h^{(104)}/2$ is the theta-height of $c_f$ in $J_0(N)$ | **HOLDS** | T for the algebra, C for the constant $\tfrac12$ |
| F4 | receipt 104's absolute $h_1,h_2,\hat h,\mathrm{Reg}$, and the BSD ratio, carry an undetermined factor | **CONFIRMED** — the chapter's numbers are the $m=1$ row of the F.3 table | C |
| F5 | the correct factor for $A_f$ | **UNVERIFIED** — Sage gives `modular_degree` $=4$ and modular kernel $(\mathbb{Z}/2)^4$ of order 16 (confirming §5.3.3), and transporting the elliptic law by it gives $m=2$; the transport itself is not a theorem | I |
| F6 | every ratio is unaffected | **HOLDS** | T + C |

**What would settle F5**: either (i) one worked two-dimensional example — a modular abelian surface
where an independent height of a Heegner point is computable — or (ii) the Gross–Zagier statement
for $A_f$ written with the polarisation named, which turns $m$ into the degree of the comparison
between that polarisation and the one $A_f$ inherits from $J_0(167)$. Until then the choice-free
statement of F.2 is the one that carries no unknown.

**Precision note (from the same addendum).** Every lepton and Brandt number in this report is
computed from **exact** characteristic polynomials: the spectra come from `charpoly().roots(AA)`
(exact algebraic numbers) coerced into `RealField(220)`–`RealField(600)`, and the fixed points from
bisection on that data, so the 20-digit strings quoted in (A) and (E) are sound. No value of
$\alpha^{-1}$ or of a Chapter 6/10 saddle is quoted anywhere in this report.

---

## Verdict counts

Section (A), 43 numbered claims: **43 HOLD, 0 WRONG, 0 UNVERIFIED.** Three carry a qualification
recorded in (B): A9 holds to 11 of its 13 quoted significant figures (B2); A18 holds as a formula
while its compressed sentence overshoots (B1); A10 holds in the direction claimed with the BSD
torsion factor mis-stated (B3). Section (A) also **extends** the record at A14 — three Heegner
discriminants the earlier PARI run left unfinished are now computed at both places and match the
Kohnen-form predictions.

Section (B): **6 corrections proposed**, one of them (B4) a strict sharpening rather than a fix.

Section (C), 5 tie-together candidates: **1 new exact identity (C-iii, the best finding), 1 exact
identity re-derived plus 1 clean negative (C-iv), 1 exact identity with an identification attached
(C-v), 4 clean negatives (C-i), 1 open item advanced but not closed (C-ii).**

Section (D): **7 items UNVERIFIED**, each with what it would take (item 7 is F5).

Section (E), 12 items: **12 HOLD, 0 WRONG, 0 UNVERIFIED.** Item 11 is a provenance audit; its seven
sub-items split as 3 absent, 2 present only as an identification or a substitution, 1 present and
settled on the lepton domain, 1 half-present with the remainder being the registered Conjecture C3.
The audit's own closing sentence HOLDS.

Section (F), 6 claims: **5 HOLD, 0 WRONG, 1 UNVERIFIED (F5, the transport factor for $A_f$).**

Overall: **61 HOLD, 0 WRONG, 7 UNVERIFIED**, 6 proposed corrections, 1 completed census, and one new
exact identity joining the local and global halves.
