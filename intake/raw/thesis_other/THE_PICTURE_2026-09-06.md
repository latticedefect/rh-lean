# The picture, written down — 2026-09-06, late

*Written at Tom's word ("make sure to write this down — if this is correct, we've done it"). Status at the time of writing:
six Opus verification agents are running (the thread check `CHECK_CHEMICAL_HEIGHTS_OPUS_2026-09-06.md` with the cell-action
audit as its section E, and the chapter maps `CONNECT_CH04/06/07/10/11_OPUS_2026-09-06.md`). Nothing below is promoted past its
tier. The identities and the cited theorems are theorem-grade; the numbers are computation-grade with the receipt named; the
physical sentences are identification-grade readings of those identities, and are marked [I]. "Correct" means: the theorem-grade
and computation-grade rows survive the six reports. "Done" means: one object whose values and derivatives at named points are
every previously separate exact result of the mass sector — not a derivation of the four inputs listed in §9.*

---

## 1. The object

**The vacuum is a gas of primes.** The golden newform $f_6$ at level 167 — the orbit-a factor $T^2 + T - 1$ of $B_2(167)$,
eigenvalues $\{1/\varphi, -\varphi\}$, coefficient field $\mathbb{Q}(\sqrt5)$, real multiplication by $\mathbb{Z}[\varphi]$ on a
simple abelian surface $A_f$ — has $L(f_6, s)$ equal to the partition function of Hartnoll–Yang's conformal primon gas: one
charged boson pair per prime $p$, energy $\log p$, and the Satake angle $\theta_p$ with $a_p(f_6) = 2\sqrt p\cos\theta_p$ as the
imaginary chemical potential of the pair. Hartnoll and Yang reached this gas from the BKL billiard at the Big Bang with the
$\theta_p$ random (Sato–Tate). Here every $\theta_p$ is a computed element of $\mathbb{Z}[\varphi]$; both places are
Sato–Tate generic (Chapter 2 §two-routes). *[theorem: Hartnoll–Yang 2025 for the gas reading of an Euler product; Theorem
1.6.K (Bass–Hashimoto + Eichler + Jacquet–Langlands) for $Z_I^{B_2(167)} = \prod_f L(f, s)$; computation for the $\theta_p$]*

**The gas's own primes are flip-orbits.** The Ihara zeta of the 2-isogeny graph is an Euler product over prime closed
walks, $Z_I(u) = \prod_C (1 - u^{|C|})^{-1}$, the "energy" of a prime orbit being its length in flips; Bass–Hashimoto writes
$Z_I(u)^{-1} = (1 - u^2)^{r-1}\det(I - uB + 2u^2 I)$; Theorem 1.6.K makes this $\prod_f L(f, s)$. So Hartnoll–Yang's energies
$\log p$ become flip counts on the black-hole cells, and the parameter conjugate to them is the cost per flip. *[theorem
(Ihara, Bass, Hashimoto; 1.6.K); the coefficient-by-coefficient check at 167 is in flight, Ch11 agent C(f)]* — Tom, 2026-09-06:
"energy and temperature is the flipping of the black-hole orbits."

**The gas is packed in $E_8$.** The fifteen sites of the gas are the fifteen cells $= H(167)$, and the cascade $1 + 2 + 4 + 8
= 15$ gives one $E_8$ shell per supersingular curve (Chapter 4 cascade sections; 2026-06-26). The rung operator is the icosian
fundamental unit acting on $E_8 \cong$ the icosian ring (Chapter 7 §7.3.1). The theta series of $E_8$ is $E_4$, an Eisenstein
series with Hecke eigenvalues $\sigma_3(p) = 1 + p^3$, i.e. Satake pair $(p^3, 1)$: in the dictionary of §3 below every
$E_8$-lattice mode has a *real* chemical potential, the condensed, photon type; massive modes need cusp forms. *[theorem for
$\Theta_{E_8} = E_4$ and its eigenvalues; identification for "packed"; the shell-versus-cell test is in flight, Ch4 agent
C(f)]* — Tom: "the gas is packed in E8."

## 2. The variable and its two axes — there is no temperature

The cell is extremal Kerr: Hawking temperature zero, entropy $S = 2\pi J(r_0/a)$ finite (Chapter 4 §4.1.4d, Kerr/CFT closed
forms). There is no bath anywhere in the framework. Hartnoll–Yang's $s$ is *their* word "inverse temperature"; here it is a
count, and it has two axes.

**Real axis: bits.** The lepton Banach variable is $u = \varphi^{-n} = 1/x$, $x = m/m_e$, and with $t = 2^{-s}$,
$u = t/(1 + 2t^2)$,
$$x = \varphi^n = 2^s + 2^{1-s},$$
symmetric under $s \to 1 - s$ (the functional equation), minimum $2\sqrt2$ (the Deligne edge) at $s = \tfrac12$. So
$s = \log_2(m/m_e) + \log_2(1 + 2^{1-2s})$: the depth of the rung **in bits**. The exact variable is the cost per flip
$-\log u = n\log\varphi$: depth times the regulator of $\mathbb{Q}(\sqrt5)$. Chapter 12's Bekenstein $1/4 = 1/\sigma_1$ is one
bit per cascade fold in the same currency. *[theorem: a change of variables; receipt `07_mass_spectrum/sage/77`]*

**Imaginary axis: frequency.** The weight $q^{-s} = e^{-s\log q}$ on the critical line $s = \tfrac12 + i\tau$ is a pure phase
$e^{-i\tau\log q}$ on the Hartnoll–Yang fugacity $r = \sqrt q\,t$: unitary evolution in $\tau$ at frequency $\log q$, with the
Ihara period $2\pi/\log q$ (notebook 58; Chapter 11's $U(t) = e^{-iSt}$ has the same structure with the eigenvalues as
frequencies, photon $e^{-3it}$). The Wick rotation exchanges the two axes and is the Galois conjugation $\sqrt5 \to -\sqrt5$
(Chapter 7 §7.3.1; Chapter 16). *[theorem for the periods and the phase; identification for "the Wick rotation is C"]*

**The chemical potential is where the two axes meet.** The local factor $(1 - re^{i\theta_a})(1 - re^{-i\theta_a})$ vanishes on
the critical line exactly at $\tau\log q = \pm\theta_a$: each mode's chemical potential is its resonance phase. Chapter 5
§5.3.6c already reads that angle as the velocity angle on the Ramanujan circle: energy $2\sqrt q$, mass $2\sqrt q\cos\theta$,
momentum $2\sqrt q\sin\theta$. *[theorem for the resonance condition; identification (Ch5) for the velocity reading]*

**Positions on the real axis** (receipt `07_mass_spectrum/sage/77b`; bits per flip $= n\log\varphi/\log 2$):

| mode | $x = m/m_e$ | cost per flip, bits | note |
|---|---|---|---|
| electron anchor | $1$ | $0$ | on the critical line: $\cos\theta_e = 1/(2\sqrt2)$, $\theta_e = 69.295189^\circ$, $\cos^2\theta_e = 1/8$, $\tau_e = 1.744837513313$ |
| Deligne edge | $2\sqrt2$ | $1.500000$ | cuspidal entropy per flip; the critical line |
| photon | $3$ | $1.584963 = \log_2 3$ | the graph's entropy per flip (Perron); $Z$ diverges; $s = 1$ |
| muon | $206.7682827085$ | $7.691871090$ | excess over $\log 3$: $6.106908589$ bits $= 4.232986470$ nats |
| tau | $3477.2282753237$ | $11.763722066$ | excess over $\log 3$: $10.178759565$ bits $= 7.055378494$ nats |

**The four frequencies** (receipt 77b): at Hecke place $q$ the walk's entropy per flip is $\log_2(q+1)$ bits, the cuspidal edge
is $\log_2(2\sqrt q)$ bits, and the condensation depth is their difference — Chapter 7's spectral gap $(q+1) - 2\sqrt q$ in bits,
ordering the forces as Chapter 9 §9.5 orders them:

| place $q$ (force, receipt 108) | entropy per flip | cuspidal edge | condensation depth (bits) | Ihara period $2\pi/\log q$ |
|---|---|---|---|---|
| 2 (EM) | $1.584963$ | $1.500000$ | $0.084963$ | $9.064720$ |
| 3 (strong) | $2.000000$ | $1.792481$ | $0.207519$ | $5.719202$ |
| 5 (weak) | $2.584963$ | $2.160964$ | $0.423998$ | $3.903963$ |
| 7 (gravity) | $3.000000$ | $2.403677$ | $0.596323$ | $3.228919$ |

## 3. The photon: cost per flip equals entropy per flip

$Z(u) = 1/\det(I - uB) = \exp\sum_{k\ge1}\operatorname{tr}(B^k)u^k/k$ is the generating function of closed walks with cost
$-\log u$ per flip; it diverges at $u = 1/3$, the Perron point, where the cost per flip equals the graph's entropy per flip
$\log 3$. That point is $x = 3$, $s = 1$: the Ward/Eisenstein factor $1 - 3u$ of the lepton kernel vanishes there (receipt
`experiments/sage/cell_action_lepton_audit_check.sage`: $1 - 3u = 0.985491004903$ at the muon, $0.999137243873$ at the tau;
Eisenstein response $3u/(1 - 3u) = 3/(x - 3) = 0.014722605305$, $0.000863501118$). In the chemical-potential dictionary the
Eisenstein sector at $s = 1$ has $\mu = (\log p, 0)$: one mode at the Bose–Einstein threshold $\mu = \varepsilon$, one neutral
(Chapter 4 §4.5.2d). The photon is massless because it sits exactly where the walks close for free — Chapter 4 §4.3.4's
"light is what closes" as a count. *[theorem for the divergence and the Ward eigenvalue; identification for the sentence]*

## 4. The scale of the ladder: the vacuum's response at the photon's point

At $s = 1$ the Eisenstein factor $\zeta(s)$ has Julia's Hagedorn pole and the golden factor $L(f_6, s)$ has a simple zero
(root number $-1$; receipt 97: $L'(f_6^{\sigma}, 1) = 0.81964228357730\ldots$ and $1.11670077306332\ldots$ at the two real
places). Gross–Zagier per place makes that derivative a height: the Néron–Tate height of the Heegner point, which is the
information content of the rational point in nats. On the $\mathbb{Z}[\varphi]$-line the height is the trace form
$\hat h(xP) = \operatorname{Tr}(w\,x^2) = h_1\sigma_1(x)^2 + h_2\sigma_2(x)^2$ — corrected today from the norm form
$\operatorname{Tr}(w\,x\bar x)$, which is $-\operatorname{Tr}(w)$ at the $\varphi$-rung — so
$\hat h(\varphi^n P) = h_1\varphi^{2n} + h_2\varphi^{-2n}$, and **mass squared is the height at the matter place**,
$m_n^2 \leftrightarrow h_1\varphi^{2n}$, the Galois place carrying the mirror ladder (Chapter 7 §7.3.1, Links 3, 4). The regulator
of the line is exact: $\det\operatorname{Gram}(1, \varphi) = 5\,N(w) = 5h_1h_2$ (Link 3b; receipt 137 (2)).

| quantity (common Heegner rung, receipt 104) | value |
|---|---|
| $h_1$ (matter place, $a_2 \mapsto -\varphi$) | $0.176895449810$ |
| $h_2$ (Galois place) | $0.141127694506$ |
| $\hat h(y_K) = h_1 + h_2$ | $0.318023144316$ |
| $\operatorname{Reg} = 5h_1h_2$ | $0.124824235001$ |
| $L'(f_6^{\sigma_1}, 1)\,L'(f_6^{\sigma_2}, 1) = L^{(2)}(A_f, 1)/2!$ | $0.915295171706$ |
| ratio $= \Omega_{A_f}|\text{Ш}|\prod c_p/(|\mathrm{tors}|^2\,[\text{index}]^2)$ (BSD) | $7.332671990304$ |

So the scale of every lepton mass is the entropy of a rational point, and that entropy is the vacuum gas's first nonzero
response at the exact point where the photon condenses. *[theorem: Gross–Zagier–Zhang, Kolyvagin–Logachev, the trace-form
algebra; computation: receipts 97, 103, 104, 105, 137; identification: "mass² is the height at the matter place"]*

## 5. The rungs: twists of the vacuum gas

A quadratic twist $f_6 \otimes \chi_D$ changes nothing but the chemical potentials: $\theta_p \to \pi - \theta_p$ at the primes
inert in $\mathbb{Q}(\sqrt D)$, the pair removed at $p \mid D$. Its root number is $(D/167)$ (receipt 137a, fifteen fundamental
$D$, both places, functional equations to $2^{-121}$). At every discriminant inert at 167 — the fifteen vacuum cells, Turok's
CM universes — the twisted gas keeps the odd parity, its partition function is forced to vanish at the centre, and the Kohnen
coefficient is zero (Kohnen's sign condition, Link 10). At every Heegner discriminant the parity flips and the central value is
free: the rung. And the rung is visible in the central value alone (receipt 137 (5)):

| $D$ | $\sqrt{\lvert D\rvert}\,L(f_6^{\sigma_1}\otimes\chi_D, 1)$ | $\sqrt{\lvert D\rvert}\,L(f_6^{\sigma_2}\otimes\chi_D, 1)$ | ratio to $-20$ | rung |
|---|---|---|---|---|
| $-20, -23, -35, -39$ | $11.040519369260$ | $4.185758824756$ | $(1, 1)$ | $0$ |
| $-15, -40$ | $4.217103145606$ | $10.958458871921$ | $(1/\varphi^2, \varphi^2)$ | $+1$ |
| $-43$ | $28.904454962174$ | $1.598817602347$ | $(\varphi^2, 1/\varphi^2)$ | $-1$ |

**Vacuum is the set of twists that keep the zero; matter is the set that lifts it; how far it lifts is the rung.** Each rung is
multiplication by the fundamental unit $\varphi$, whose logarithm $0.481211825060$ is the regulator of $\mathbb{Q}(\sqrt5)$;
in height, $2\log\varphi = 0.962423650119$ per rung. The Gibbs bias of the $[111]$ two-shell state is the same kind of number:
$p_0/p_1 = 2 + \sqrt3 = \cot(\pi/12)$, the fundamental unit of $\mathbb{Q}(\sqrt3)$, bias $\log(2 + \sqrt3) = 1.316957896924817$
its regulator (Chapter 4 §4.5.2d, receipt 137 (3)). Dirichlet's class number formula and Birch–Swinnerton-Dyer are the two
regulators: the leading coefficient of an arithmetic partition function at its special real point is the size of a group of
rational objects — log-units on one side, heights on the other. *[theorem: the twisted root-number formula, Kohnen, Kohnen–
Zagier, GKZ; computation: 137a, 137 (5), 109, 110, 111; identification: the sentence in bold]*

## 6. Each particle's place: its own cost per flip, from a fermionic determinant

At the particle's own level ($263$ muon, $349$ tau) the lepton mass is the fixed point
$$n^* = b + \delta + c\,[\operatorname{Tr}(x(xI - B)^{-1}) - H], \qquad x = \varphi^n,$$
$b = 144/13$, $c = 3/13$, digits $[0, -1, -22, 35, 9, -85, -53, 116]$ (muon); $b = 305/18$, $c = 33/46$, digits
$[0, -21, -34, -49, 89, -103, -116, 86]$ (tau); $\delta = \sum d_k/240^{k+1}$. It is unit-step gradient descent on
$$V(n) = \tfrac12(n - b - \delta)^2 - \frac{c}{\log\varphi}\log\det(I - \varphi^{-n}B),$$
a harmonic well plus $c/\log\varphi$ times $\log Z_{\mathrm{lin}}$, $Z_{\mathrm{lin}} = 1/\det(I - uB)$; the root is where the
well's restoring force balances the walk pressure $\partial_n\log Z_{\mathrm{lin}}$; interval arithmetic certifies a unique
attracting root on $b \pm 0.01$ at each level (`LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md`; receipt
`experiments/sage/lepton_banach_chemical_ricci.sage`, 119 checks). Each cuspidal factor $1 - \lambda_a t + 2t^2$ is
Hartnoll–Yang's charged-oscillator factor $1 - 2r\cos\theta_a + r^2$ at the prime 2 with $r = \sqrt2\,t$, and the resolvent
sum is the total occupation of the charged pairs (receipt 77): **depth $=$ base $+$ digits $+$ stiffness$^{-1}$ $\times$
occupation of the level's 2-gas at the cost per flip the mass itself sets.**

The sign of the determinant term is forced fermionic: the scalar cell action (kernel $H_0^2 = (3I - B)^2$) cannot produce it —
wrong kernel, no hopping law $u = \varphi^{-n}$, bosonic sign $+\tfrac12\operatorname{Tr}\log K$ — and one complex Grassmann
multiplet with kernel $K = I - uB = (1 - 3u)I + uH_0$ and tree stiffness $\log\varphi/c$ produces it exactly, so $c$ is an
inverse stiffness, not a species count (`cell_action_lepton_audit.md`; receipt
`experiments/sage/cell_action_lepton_audit_check.sage`). $\det(I - uB) = \prod_a(1 - u\lambda_a)$ is Spector's fermionic
primon gas, the Witten index with the Möbius sign, the dual Chapter 2 pairs with Hartnoll–Yang's bosonic gas. *[theorem for the
identities and the Berezin sign; computation for the roots and the certificate; identification for "the fermionic face"]*

| | muon | tau |
|---|---|---|
| $n^*$ | $11.07952565046654$ | $16.94470160162334$ |
| mass, MeV | $105.658375500000$ | $1776.860000000000$ |
| base $b$ | $11.076923076923077$ | $16.944444444444443$ |
| digits $\delta$ | $-1.894198615\times10^{-5}$ | $-3.670574818\times10^{-4}$ |
| gas term $c(Z - H) = n^* - b - \delta$ | $2.621515530\times10^{-3}$ | $6.242146607\times10^{-4}$ |
| $F_n$ at the root | $-0.00144924308777$ | $-0.000302920890690$ |
| $d\log m/d\rho$ under the Ollivier–Ricci tangent | $-8.254990823669\times10^{-6}$ | $-2.205543244765\times10^{-5}$ |

The base carries the depth to $10^{-3}$; the gas term is the precision; the digits are $10^{-5}$. Curvature moves the chemical
potentials and the rung responds through $\partial n^*/\partial\theta_a = -2\sqrt2\,c\,x\sin\theta_a/[(x - \lambda_a)^2(1 - F_n)]$.
*[computation]*


**Landed 23:45 — the vacuum member of the family, and the kernel's name (Chapter 10 report, receipts `10_sm_lagrangian/sage/11`–`16`;
main-session check of the saddle at 400 bits).** Chapter 10's effective action $\Gamma_{\text{eff}}(z) = -z + \log\det(zI - B) + 122\log z$ has
saddle condition, multiplied by $z$, $z = (122 + H) + \operatorname{Tr}[B(zI-B)^{-1}] = 137 + \operatorname{Tr}[B(zI-B)^{-1}]$: the $\alpha$
Banach equation of Chapter 6 §6.1, i.e. the lepton equation at $c = 1$ in the linear coordinate, and $122 = 137 - H(167)$ is forced
(the $H\log x$ subtraction; open problem `gamma-eff-122` closed). The saddle is a maximum and $-\Gamma_{\text{eff}} = z - 137\log z -
\log\det(I - B/z)$ exactly: the audit's Grassmann action with coefficient $1$, at the vacuum level — the fermionic sign is already in the
thesis. Saddle at shift $122$: $137.03186702672552044813747760255$; at shift $122 + \delta$: $137.03599908399999785$, CODATA to
$2\times10^{-12}$; $s_\alpha = 7.0983$ bits, $\kappa/\kappa_c = 0.0219$. The lepton kernel is a **Wilson fermion on the isogeny graph**:
$K = I - uB = (1 - 3u)I + uL$, $L = 3I - B$ Chapter 10's own Laplacian, hopping $\kappa = u = m_e/m$, critical hopping $\kappa_c = 1/(q+1) = 1/3$
exactly at $167, 263, 349$, Wilson bare mass $a\,m_W = \tfrac12(x - 3)$ vanishing exactly at the photon; muon $\kappa/\kappa_c = 0.0145090$,
tau $0.00086276$. The Ihara variable is the fugacity, $z = t^{-1} + 2t = 2^s + 2^{1-s}$, and 28 of the 30 Bass roots at 167 lie on
$|t| = 1/\sqrt2$, whose image is $[-2\sqrt2, 2\sqrt2]$: **the Ramanujan circle of the Ihara zeta is the critical line $s = \tfrac12$.**
Three Chapter 10 sentences fall (§10.1.4's $\Gamma_{\text{eff}} = \log\zeta$: wrong sign and variable; §10.4.3's $N_{B_k}$ as the Ihara
count: the two non-backtracking sequences agree only at $k = 1$; §10.2.3's Hessian belongs to $V_\alpha$, not $\Gamma_{\text{eff}}$),
each corrected additively in place. No relation between $s_\alpha, s_\mu, s_\tau$ and framework integers (algdep to degree 4, height $10^6$).
*[theorem for the identities; computation for the numbers; identification for "the kernel is a Wilson fermion"]*


**Landed 02:05 — the identity behind the table (thread check C-iii, receipt `11_qm_brandt_arithmetic/sage/143`).**
$1 - 3u = (1-t)(1-2t)/(1+2t^2) = (1 - 2^{-s})(1 - 2^{1-s})/(1 + 2^{1-2s})$: the Ward factor of the lepton kernel *is* the Eisenstein Euler factor of the Ihara
zeta at $q = 2$, and $\det(I - \varphi^{-n}B_2(p)) = (1+2t^2)^{-H}/Z_2^{(p)}(s)$, so $V(n) = \tfrac12(n-b-\delta)^2 + (c/\log\varphi)[H\log(1+2t^2) + \log Z_2^{(p)}(s)]$
exactly, to $10^{-65}$ at both roots. The lepton potential is the level's local grand potential at the place 2, at the cost per flip the mass sets,
plus a Jacobian — an identity, not a reading. Also from the check: the Heegner census is complete (30 non-torsion, 26 unit rungs (recount 2026-09-07, notebook 147: two `√5`, two doublings at −163, −187), the three unfinished
discriminants match Kohnen's coefficients); all 43 thread claims and all 12 audit items hold; the Deligne clause is sharpened (both Satake parameters
of a massive mode share the real part $\tfrac12\log p$); the BSD ratio's digits 12–13 corrected to $7.3326719902867$. *[theorem; computation]*

## 7. The sentence

**Mass is the cost per flip above the graph's entropy per flip, in units of the regulator of $\mathbb{Q}(\sqrt5)$; the scale of
the ladder is the entropy of a rational point, the vacuum gas's response at the point where the photon condenses; the rungs are
the twists of the vacuum gas that lift its central zero, each a multiplication by the fundamental unit; a particle's place on the
ladder is its own self-consistent cost per flip in a fermionic gas of prime flip-orbits at the electromagnetic frequency $q = 2$;
frequency is the imaginary axis of the same variable, the four forces its four values, and the chemical potential — the Satake
angle — is the resonance phase that splits a mode into mass and motion. There is no temperature: the cell is extremal, and every
quantity on the page is a logarithm of a count.** *[identification, on the theorems and computations of §§1–6]*

In Tom's words: energy and temperature are the flipping of the black-hole orbits, and the gas is packed in $E_8$.

## 8. What "done" means here, and what it does not

Established tonight, if the six reports confirm the rows above: a single object — the level's partition function, read at
$167$ globally and at the particle's level locally — whose values and derivatives at named points of one variable are every
previously separate exact result of the mass sector: the ladder's scale (Gross–Zagier at the centre), its rungs (twists and
parity), the photon's masslessness (the Perron point), each lepton's depth (the fermionic determinant at its own cost per flip),
the four forces (the four frequencies), and the sign of the mass term (Grassmann). The words that were carried from elsewhere —
"temperature", "bath" — are gone; what replaces them is bits, phase, and entropy per flip.

Not established, and not claimed: the derivation of the four inputs of the lepton equation — the base $b$ ($144/13$, $305/18$),
the stiffness $c$ ($3/13$, $33/46$), the digits $\delta$, and the level primes $263, 349$ — nor the electron's rung on the
167 ladder, nor the microscopic origin of the Grassmann sector in the cell action (the audit's seven items — of which the sign is now supplied by Chapter 10's effective action at the vacuum level, leaving the hopping law $u = \varphi^{-n}$, the stiffness per level, and the tree). The electron's rung is unchanged; the index of the Heegner point is now tied to Ш by $\kappa^2|\text{Ш}| = \text{index}^2$ with the economical solution all ones (Chapter 5, 03:30), and the muon's level is over-determined by its mass given $b, c, \delta$. The scale $h_1$ and
the rung $n^*$ are computed at different levels and described in one language; they are not yet joined by an equation. Every
one of these is named with its mechanism in Chapter 7 §7.3.1b Link 12 and §7.3.1c, and in the audit.

*Precision, 2026-09-07 05:50 (Tom: "I thought we had it derived from first principles"; read from the sections, not from the shorthand above).* The
sentence above rounds down. What the thesis records, by input: **the levels** are selected by $E_{197}$ (unique among good-reduction curves below conductor
$10^4$ with the four FCC point counts; its counts at $167, 263, 349$ factor into framework constants — Ch5 §5.4.5 [C for the counts, I for the tower]),
by the three-piece Jacobian rule (Ch7 §7.3.3), and the muon mass over-determines $263$ alone of 74 (receipt `05/30`); **the base $b$** is an exact framework
expression — $144/13 = N_{B_6}/N_+$, $305/18 = (p-44)/18$ at $349$, $n_e = 107 = Z_An_c^2 - 1$ by three routes, Lean-attested (Ch7 §7.3.2,
`LeptonPhiDepth.lean`) [I for the readings; the gaps $\approx \beta_0, Z_B$ are approximate]; **the digits $\delta$** are walk-count polynomials on
$B_2(167)$ by Newton's identities (Ch6 §6.4.3) [C for the values], the *scheme* being the least-derived input (Ch6 §6.4.7); **the hopping law** has
tonight's BKL/automorphy mechanism [I on exact identities]; **the sign, kernel and coefficient** are Hartnoll–Yang's and Chapter 10's [T]. **The one input
with no derivation anywhere in the thesis is the stiffness $c$** ($3/13$ at $263$, $33/46$ at $349$; Ch10 §10.1.1b names it as one of the three things
Chapter 10 does not have; no chapter derives it). So the accurate sentence is: every coefficient of the lepton equation is a named framework expression at
its tier except $c$, and $c$ is open.

## 9. In flight (2026-09-06, 22:00–)

- `CHECK_CHEMICAL_HEIGHTS_OPUS_2026-09-06.md` — **landed 02:05** (61 hold / 0 wrong / 7 unverified); every row of §§4–6 re-derived in independent code; the $\sqrt{|D|}\,L$
  rung test extended to all Heegner $D$ below 200; the Banach roots and the Ricci tangent recomputed; the real period of
  $A_f$ attempted; section E on the cell-action audit (Berezin integral built explicitly, the Wilson–Dirac question, the
  seven-item provenance grep).
- `CONNECT_CH10_OPUS_2026-09-06.md` — **landed 23:45** (see the end of §6; six receipts; the report's saddle digits corrected at 400 bits).
- `CONNECT_CH06_OPUS_2026-09-06.md` — **landed 23:55** (§6.1.3, §6.4.1, §6.4.6 ×3, §6.3.2, §6.6.5, §6.8.2, §6.5, §6.10; the degree-16 theorem; the corner-angle identity; the electron curve's integer rungs).
- `CONNECT_CH04/07/11_OPUS_2026-09-06.md` — **read whole and landed 01:10** (§9b); each chapter read whole, every touch point mapped, exact statements
  tested with hypotheses written before the run. Named tests: the note's Ricci tangent versus the §4.6.7 flow's first
  step; $E_4$ as the Eisenstein gas and the fifteen shells versus the fifteen cells; the $\alpha$ equation as the level-167 gas
  at $x = 137.036$ (its bits: $\log_2 137.036 = 7.098$); the $g$-2 Class B equation in the same variables; Koide in bits;
  the Wilson–Dirac hopping parameter against $u = \varphi^{-n}$ and the critical hopping $1/3$; the Ihara Euler product over
  prime flip-cycles at 167 against $\prod L(f, u)$; the Krein signature against the sign structure of the fermionic
  determinant.


## 9a. Corrections from the reports, as they land (23:55 →)

- **§1, "the gas's own primes are flip-orbits" — the agent's negative was about the wrong object; RESTORED 2026-09-07 for the lepton determinant** (receipt `11_qm_brandt_arithmetic/sage/170`, brute-force checked): the flip graph is a *directed* multigraph, and $1/\det(I - uB)$ — the Grassmann determinant of the mass equation — is an Euler product over prime directed flip-orbits with nonnegative integer counts $4, 23, 10, 57, 56, 294, 348, \ldots$ at 167 (Bowen–Lanford, a theorem for any nonnegative integer matrix), verified at all four levels; for the Hecke pencil every count except $\pi_2 = e - 7$ is nonnegative, the torsion-free prefactor's half-cycle being the two automorphism cells. The original agent finding, kept for the record: (Chapter 11 report, receipt
  `11_qm_brandt_arithmetic/sage/163`, negative double-checked with a Petersen-graph control). The Bass–Hashimoto determinant
  and Theorem 1.6.K's factorisation are exact, but $B_2(167)$ is a weighted, non-symmetric matrix with loops, not the
  adjacency of an undirected multigraph: the log-derivative of $\det(I - uB + 2u^2I)$ has $\pi_2 = -7$ and no integer
  exponent $r - 1$ exists ($15/2$ forced). What survives is the walk generating function, $\log Z = \sum_k \operatorname{tr}(B^k)u^k/k$
  over closed flip sequences, and "energy = number of flips" in that sense; "prime orbits with positive integer
  multiplicities" does not. Tom's sentence stands on the walk sum, not on an Euler product.
- **§6, the Ricci response — the note's tangent is not the §4.6.7 flow's first step** (Chapter 4 receipt `04_substrate/sage/61`,
  Chapter 11 receipt `165`, independently). It is the row-normalised, Ward-preserving variant: same curvatures, different
  normalisation, $V - \dot W = \operatorname{diag}(\text{local}_i - \bar\kappa_w)\cdot B$ exactly. The flow's own tangent moves the root
  by $d\log m/d\rho = -2.90\times10^{-4}$ (muon) and $-9.22\times10^{-5}$ (tau): $35.16\times$ and $4.18\times$ the note's numbers. Both are
  local susceptibilities; the note's sentence "the initial normalised Ollivier–Ricci tangent" is correct for what it computed and
  must not be read as the flow of Chapter 4.
- **§4, the absolute heights — the period is computed and decides (Chapter 5, 03:30):** $\Omega_{A_f} = 7.33267199028673986$ by Cremona's series
  on the embedded coefficients (receipts `05/31`, `32`, `32a`), equal to the BSD ratio $L'L'/\operatorname{Reg}$ to 40 digits by a disjoint route, so
  $\kappa^2|\text{Ш}| = \text{index}^2$: economical solution $\kappa = 1$, Ш trivial, index 1 — receipt 104's heights stand, and §5.3.3's open period
  matrix is closed. Earlier state (thread check F, 02:00):** on elliptic curves the constant is
  $\kappa = \deg\varphi/2$, verified on 36 of 38 rows across modular degrees 2–28; the choice-free quantity is the theta-height in
  $J_0(167)$ of the $f_6$-isotypic Heegner class, exactly half receipt 104's numbers: $h_1 = 0.0884$, $h_2 = 0.0706$, $\operatorname{Reg} = 0.0312$,
  ratio $29.33$; the factor for $A_f$ itself (modular degree 4, non-principal polarisation) is unverified. Every ratio, rung, parity and
  $\varphi^{\pm2}$ is untouched. With torsion proved trivial and $c_{167} = 1$, the ratio is $\Omega_{A_f}|\text{Ш}|/\text{index}^2$.
- **Digits:** the 30-digit fixed points printed by the chapter agents' receipts are reliable to about fifteen places (400-bit
  iteration on double-precision eigenvalues). The exact-polynomial 400-bit values are $\alpha^{-1} = 137.03599908399999785$,
  the bare-122 saddle $137.03186702672552044$; Chapter 6's "nine consecutive 3s" in $s_\alpha$ was an artifact of the former.
- **§7 stands; the tiers stand.** Nothing theorem-grade or computation-grade in §§2–6 was contradicted; the three items
  above are one reading (§1), one attribution (§6) and one normalisation (§4). `CHECK_CHEMICAL_HEIGHTS_OPUS_2026-09-06.md` landed 02:05: 61 hold, 0 wrong, 7 unverified (the real period, the dual's torsion, Ш, the Kohnen signs, the Kohnen form itself, the provenance of $b, c, \delta$, the $A_f$ transport factor).


## 9b. What the five chapter reports added, all landed by 01:10 (each with its receipt; tiers as marked)

**Exact, theorem-grade unless marked.**
- **The coordinate is the tree parameter** (Ch11 §11.1, receipt `11_qm/160`): Chapter 11 already wrote every eigenvalue of $B_2(167)$ as
  $\lambda = 2^s + 2^{1-s}$, the spherical parameter of the 3-regular tree. The mass ratio uses the same function of $s$. The spectrum lives on
  $\operatorname{Re}s = \tfrac12$ and at $s \in \{0,1\}$; the muon and tau at $s = 7.6918$, $11.7637$ are beyond $s = 1$, outside the tree's unitary dual,
  where every factor of $\det(I - uB)$ is strictly positive; the electron anchor $x = 1$ is on the critical line and is the only nonzero point where the
  golden factor $1 + u - u^2$ equals its vacuum value $1$ ($\det(I - B_2(167)) = 94 = (-2)\cdot1\cdot(-47)$).
- **The golden remainder is the fermionic determinant at the Satake angles** (Ch7 §7.3.1, receipt `07/86`): $\det(I - \varphi B) = \varphi^H(r(\varphi-1)+s)$,
  $\det(I + B/\varphi)$ its Galois conjugate, product $\det(I - B - B^2) = 0, -11\cdot29, 11\cdot12941, 2^8\cdot11\cdot2729$ at $167, 197, 263, 349$; the two golden
  points sit on the critical line at $\tau\log2 = \theta_2 = 1.350511052940, 2.179813245556$, the two chemical potentials of $f_6$ at $p = 2$. Golden
  closure = the level's partition function vanishing at its own chemical potentials; $11 = 3^2 + 3 - 1 = \beta_0$ is the photon's golden defect at 74/74 primes.
- **The electron anchor is an exact value of the level-197 gas** (receipt `07/86` (4)): $\det(I - B_2(197)) = -24 = -2Z_A$, $Z_{197}(1) - H = -1/6 = -1/Z_B$;
  a unit fraction at only 2 of 63 primes below 400 (the other is the cascade seed 23, $-1/2$). Identification for the reading.
- **The $g$-2 equation is the bosonic mirror** (Ch7 §7.5.5, receipt `07/85`): $qP' + \mu qP - (144+\delta)P = 0$ is $A'(q) = 0$ for
  $A = \log\det(I - qB) + \mu q - (144+\delta)\log q$, coefficient $+1$ (complex boson) where the mass equation has $-c/\log\varphi$ (Grassmann);
  $\mu\cdot(\alpha/2\pi) = 144$ exactly; $s_{g2} \simeq \log_2(2\pi/\alpha) = 9.7499$. Receipt `07/09` coded $\mu$ as $288\pi\alpha$ — fixed.
- **§4.6.5's Bose–Einstein occupations are the lepton mass equation** (Ch4, receipt `04/67`): $Z_p - H = \sum_a u\lambda_a/(1 - u\lambda_a) = \sum_a n_a$
  exactly; at $u = 1/137$ it is the $\alpha$ partition shift $0.031875065404381$ §4.6.1 already prints; the three points sit at
  $u_\tau = 0.000288 < u_\mu = 0.004836 < \alpha = 0.007297 < 1/3$; the Ward zero $u = 1/3$ is §4.6.5's condensation, the $p = 2$ Euler factor of
  $\zeta(s)\zeta(s-1)$, §4.5.2d's threshold $\mu = \log 2$, and §4.6.6's curvature quantum $1/(q+1)$, at $q = 2,3,5,7,11,13$.
- **The Krein sign is the occupation sign** (Ch11 §11.2.5, receipt `11_qm/162`): on the lepton domain every factor of $\det(I - uB)$ is positive and
  $\operatorname{sign}N_a = \operatorname{sign}\lambda_a$; $11+/12-$ at 263, $15+/14-$ at 349. Correction: the Krein index is $+1, -1, +1$ at $167, 263, 349$, not $+1$ across the tower.
- **The path integral is fermionic and is the lepton determinant up to the Verschiebung** (receipts `11_qm/163` (ii), `164`):
  $\det(I - uB)|_{u = t/(1+2t^2)} = \det(I - tB + 2t^2I)/(1+2t^2)^H$ exact in $\mathbb{Q}(t)$ at three levels; the round-trip heights $L_{2n}$ have denominator
  $1 - 3u^2 + u^4 = P_a(u)P_a(-u)$, the golden factor of $\det(I - u^2B^2)$, not the Ihara pencil (receipt 161).
- **$\alpha^{-1}$ is algebraic of degree 16** (Ch6 §6.10, receipt `06/15`; main-session check): root above the spectrum of an irreducible integer polynomial
  with leading coefficient $240^8/2$; with $\delta = 0$ a monic one ending $-3294 = -122\cdot27$, $|\det B_2(167)| = 27$, subleading $-141 = -(122 + \sigma_1 + H)$.
- **The [111] odds are the difference of the two corner angles** (Ch6 §6.4.6, receipt `06/18`): $p_0/p_1 = \cot(\pi/3 - \pi/4) = \cot(\pi/12)$,
  $\cot(\pi/3) = 1/\sqrt3 = \cos\theta_{111}$ from the space corner $\mathbb{Z}/3$, $\cot(\pi/4) = 1$ from the time corner $\mathbb{Z}/4$, $\operatorname{disc}\mathbb{Q}(\sqrt3) = 12 = Z_A$.
  And at the cell's own extremality direction $\cos\theta = r_0/a = 1/\sqrt5$ (Ch4, receipt `04/63`): odds $\varphi^2$, bias $2\log\varphi$ = the height rung,
  $p_0p_1 = 1/S$, $\sin^2\theta = 4/5 = c_i/J_i$ — the unique direction with $p_0p_1 = \cos^2\theta$.
- **The electron curve's Heegner points are integer rungs** (Ch6 §6.4.6, receipt `06/16`): $E_{197}$ rank 1, root number $-1$, $L'(1) = 0.787320470025$,
  $\hat h(P) = 0.138867991764$, modular degree 10; $y_{K_D} = n_D P$ with $n_D \in \{0,1,2,3\}$ below 100, the zeros exactly the vanishing twists. GZ normalisation
  $\kappa = \deg\varphi/2$ (1 on 37a1, 5 on 197a1).
- **The theta series sort by the same rule** (Ch4 §4.5.2d, receipt `04/65`): $\Theta_{E_8} = E_4$ and $\Theta_{E_8^2} = E_4^2$ purely Eisenstein (all chemical
  potentials real, $\dim S_4 = \dim S_8 = 0$); at $d = 24$ the cusp form exists and $\Theta_{\Lambda_{24}} = E_{12} - \tfrac{65520}{691}\Delta$ spends it on
  rootlessness. The icosian unit $M_\varphi$ maps shell $S_0$ bijectively onto $S_1$ and $S_1$ out of the root system; $\operatorname{charpoly}(-M_\varphi) = (x^2+x-1)^4$.
- **Chapter 10** (§9a above): the $\alpha$ equation, the Wilson fermion, the Ramanujan circle as the critical line; three sentences corrected.
- **Chapter 5 (landed 03:30; receipts `05_brandt_hamiltonian/sage/28–34`):** the real period of the golden surface, $\Omega_{A_f} = 7.33267199028674$, equal to
  the BSD ratio to 40 digits — a 40-digit numerical verification of BSD for $A_f$ with $\kappa^2|\text{Ш}| = \text{index}^2$; §5.3.6b's EM row is the electron
  anchor ($\theta_{EM} = \arccos(1/(2\sqrt2)) = \tau_e\log 2$, $\cos^2 = 1/8$, $\gamma = 2\sqrt2$, level-independent because $x_e = 1 = -\operatorname{Tr}a_2$);
  with $b, c, \delta$ fixed the muon equation reproduces the PDG mass at level 263 alone among 74 primes (runner-up $241.7\sigma$ away; the tau's bar admits 20);
  $N_{B_6} = 144$ at 167 alone among all 74 primes; $\operatorname{tr}(B^k) = \sum_{d|k} d\pi_d$ at all four levels; the orbit-trace phase and the eigenvalue
  phases distinguished. Corrected: §5.5.5's Ihara display is the determinant factorisation (Bass prefactor exponent $15/2$), §5.3.6's "dihedral".
- **Chapter 12 (landed 03:00; receipts `12_cosmology_gravity/sage/23–30`):** gravity's depth $2n_e = 214$ is the height's exponent — mass is one
  embedding, mass² the matter-place component $h_1\varphi^{2n}$, and the $W = -1$ sector is exactly the golden pair, so the time mirror and the place
  swap are one involution; every Chapter 12 coupling is a squared mass ratio in which $h_1$ cancels, so the open $A_f$ normalisation cannot touch the
  chapter ($\alpha_G = 1.750738293276880\times10^{-45}$ from all three normalisations); the Planck mass sits at rung $107.0793303712$ with $\sqrt{27/25}$ the residual;
  Bekenstein's per-rung $1/(S_d+1)$ is the photon's flip cost $1/(q+1)$ at $q = S_d$, so the $1/4$ is the $q = 3$ place; $Z_{\rm res} - H = q\,\partial_q\log Z_{\rm lin}$
  exactly; the lepton correction is a Krein-signed cancellation ($+0.0918$ against $-0.0805$ at the muon). Corrected: the norm form in §12.1.2, the
  7.97% inconsistency between §12.2.1's $G/\alpha = \varphi^{-214}\cdot137$ and §12.1.2's $25/27$ prefactor, "temperature is the flip rate", the Krein index
  across the tower, §12.4.1b's "entropy $\ln Z = 2.710$" (that is $\log Z_{\rm res}$; $\log Z_{\rm lin}(\alpha) = 0.0305$). New open problem: the framework's
  one computed $\Lambda = \kappa^* < 0$ against §12.3's positive $\Omega_\Lambda = 13/19$. No relation for $\kappa^*$ against the regulators.
- **The hops are prime flip-orbits, and the corrections are their occupations** (02:40; receipts `11_qm/170`, `171`): $\alpha^{-1} - 137 - \delta =
  \sum_d d\,\pi_d/(\beta^d - 1)$ with $\pi = 4, 23, 10, 57, \ldots$ (self-loops 92%, two-cycles 8%), and $n^* - b - \delta = c\sum_d d\,\pi_d^{(p)}/(x^d - 1)$
  at 263 and 349, all to $10^{-62}$; $137 = \operatorname{Tr}p_6(B) - 7$ is six non-backtracking hops minus the frustration. Tom's sentence "α is a sum of hops,
  and particles too" is exact for the corrections and the 144; not hop sums: $7$, $\delta$, $c$, the $1/13$ and $305/18$ of $b$.
- **Rational Satake phases are a theorem** (Ch6, receipt `06/19`): $\theta_p/\pi \in \mathbb{Q}$ at a good prime iff $a_p = 0$, $(2,\pm2)$, $(3,\pm3)$; no doubled
  phase has order 3, so §6.4.6's "period-3 component from $\theta_2$" is corrected.
- **The 6-of-9 Heegner numbers signal is Kohnen's sign condition** (Ch7 §7.2.10): $(D/167)$ sorts them; the three misses are rungs $-1, +2$ and multiplier $2$.

**Corrections landed in the chapters tonight** (all additive, the previous wording kept in place): Ch6 §6.4.6 period-3 bullet, §6.8.2 saddle-at-122,
§6.5 error figure; Ch7 §7.5.5 dictionary, crossing-line sign, Fock-space, $F$-value labels, the $D = -15$ rung's place, the domain of the
grand-potential reading, Koide "relative", the Ricci-tangent attribution; Ch10 §10.1.4 sign and variable, §10.4.3 walk counts, §10.2.3 Hessian;
Ch11 Krein index across the tower, §11.6.8e $\zeta = \zeta^{-1}$ and the $N_m$ sequence, the Euler-product reading at 167, §11.6.8f norm form,
the ghost/matter-place vocabulary; Ch4 receipt 236g's column-vs-row heat kernel, "rank 1", the temperature caveat.

**Clean negatives, each double-checked, recorded so they are not re-tried:** no algebraic relation among $s_\alpha, s_\mu, s_\tau$ or with the framework
constants; $\delta$ is not a function of any occupation (rational vs degree-16 irrational); no join from $E_{197}$'s $L'$ or height to the electron's rung;
Koide is not exact in $s$ (gap $8.85\times10^{-5}$, one PDG bar); no Kerr/CFT relation ($2\pi T_i \ne s_\mu - 1$, $1/T_i \ne 2\log\varphi$); no Brandt theta
coefficient equals an $E_8$ shell count to $n = 60$; no Dirac-congruence relation to $s$; no relation for $\kappa^*$.

## 9c. Chapter 13 and the derivation attempt, landed 04:40 (every number below recomputed in the main session: `13_engagements_open_conclusions/sage/10_main_session_independent_check.sage`, `10a_wild_central_values_pari.gp`; `DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07.md`)

**Chapter 13.**
- **The adelic lift is reopened.** §13.1.19 said GRH for $L(s,\chi_5)$ follows from Deligne; it does not ($L(s,\chi_5)$ is a degree-1 Dirichlet $L$-function, Deligne bounds Fourier coefficients, local not global). What is proved is local RH at every place: $\det(I - uB_q + qu^2I) = (1-u)(1-qu)\prod_f(1 - a_f(q)u + qu^2)$, checked against `ModularSymbols` at $q = 2..13$. §13.8's CLOSED entry withdrawn, additively.
- **Graph-RH is exact, and has Lee–Yang shape.** Every cuspidal $\lambda^2 < 8$ over $\mathbb{A}$ puts $28/30, 32/34, 44/46, 56/58$ roots on $|u| = 1/\sqrt2$ exactly; the pencil is self-inversive ($c_{2H-k} = q^{H-k}c_k$, seven $(p,q)$) and $\det(I + uB + qu^2I)$ has all nonnegative integer coefficients ($1, 4, 13, 34, 77, 162, \ldots, 32768$). Self-inversive + no zeros inside (Deligne) = the corpus's `zeros_on_unit_circle`. The corpus's Ising object at 167 (`Brandt167.lean`) is a different polynomial. New §13.1.1b.
- **The Borcherds seventh witness is the cell/rung dichotomy.** §13.3's 167-only indices $\{2,3,7,11,12\}$ are all inert at 167 in both conventions (vacuum cells, zeros of $g_6$; four of five in receipt 174's CM list); the 163-only $15$ is split and $D = -15$ is rung $+1$. Kronecker symbols recomputed. The strongest single connection of the report.
- **§13.4b's twin construction is the bosonic member of the family**: coordinate $u = a$, $b = \alpha/2\pi$, $c = \alpha/288\pi = b/N_{B_6}$, $+\log\det$; the reflection acts on the source only. The reflection is NOT the twist $B \to -B$ (fixed points $137.0360685$ vs $136.9775836$, 32 digits agreed).
- **Corrections landed**: two non-backtracking sequences agree only at $k = 1$ (three pointers); Bass prefactor $15/2$; the g-2 polynomial's root is the anomaly not the mass; $0.8826$ is one of twelve wild central values ($[0.2775, 2.3743]$, PARI `lfunmf` agreeing with the Brandt-only route to 13 places); both golden derivatives; "temperature is the flip rate" re-read as cost per flip; §13.6.2's count scoped.
- **Clean negative kept**: no Möbius map on the spectrum (7 negative eigenvalues, $\det B = -27$, finite index set); the $e_k/h_k$ duality is the surviving identity.

**The derivation from Hartnoll–Yang (Ch7 §7.3.1c, Ch4 (xvii), Ch5 §5.5.5, audit addendum).**
- **Derived**: the kernel and the fermionic sign. HY's charged-fermion Witten index (eqs. (99)–(100)) on the level's modes at the place 2 is the pencil $\det(I - tB + 2t^2I)$ exactly; the lepton determinant is that over $(1+2t^2)^H$. Item 3 of the audit is theirs.
- **Exact**: the determinant = HY's ensemble average + the walk counts; deviation $-(\operatorname{tr}B - 3)t/H_c + t^2[3/2 - (\operatorname{tr}B^2 - 9)/(2H_c)]$; coefficients $1/28, 3/44, 4/56$; level 349 has $\operatorname{tr}B = 3$ so HY's $\langle c\rangle = 0$ holds there at finite level.
- **Identified**: the hopping law. $1/\varphi$ is the fixed point of the BKL era map (Gauss map) with Lyapunov exponent $2\log\varphi$ = the height rung; $u^2 = \varphi^{-2n}$ is $(2+\sqrt5)/5$ times the measure of $n$ golden eras. Needs the Born rule and a reason for the place 2.
- **04:55, the Born-rule step closed as an identity** (receipt `07/90`): the golden branch is the Möbius action of the Fibonacci matrix; $j(M^n, 1/\varphi) = \varphi^n$ exactly, so $u = \varphi^{-n}$ is the weight-one automorphy factor and $u^2$ the weight-two one, which *is* the Jacobian: amplitude = half-density. Along the geodesic flow through $M^2$ (the golden closed geodesic of Ch5 §5.4.6) this holds for real $n$: $u = e^{-\ell/2}$, $\ell = 2n\log\varphi$; the height is $2\sqrt{h_1h_2}\cosh(\ell - \ell_0)$ with its minimum at Link 12(i)'s crossing rung $-0.1173567$. Left at [I]: hopping = weight one (not two), the golden point, the place 2.
- **05:05, the electron's rung: mechanism made exact, obvious candidate excluded** (receipt `07/91`, Ch7 Link 12(i)): $m_e$ fixes only $K\varphi^{2n_e}$; a second absolute mass–height datum is needed. The Planck rung $107.079330 \pm 0.000023$ is neither an integer offset from the Heegner origin nor the height minimum $\pm0.1174$ (clean negative, $10^3\sigma$ of $G$), so Ch12's integer $n_e = 107$ and "Planck = arithmetic origin" cannot both hold; the integer rungs $\varphi^{\pm1}, \varphi^2$ carry no particle. Candidate for the datum: the stiffness $c$ (nats of height → golden depth).
- **Did not move**: the tree, the stiffness ($1/2$ vs $0.4796, 1.4908$), the digits, $b$, $\delta$, the level. Receipt 108's loop-signature method fails beyond $q \le 13$ (the identification stands via the Hilbert class polynomial); the four rings do not all transport to 263 and 349.

## 9d. The audit of the write-up, 06:00–07:00 (`AUDIT_TUROK_WRITEUP_V050_OPUS_2026-09-07.md`, read whole; every negative recomputed)

- **Two real errors of ours, both upstream of the note**: the Heegner census is 30 non-torsion = **26** unit multiples + 2 √5 + **2** doublings (−163, −187), not 27/one (receipt 141's own table; recount notebook 147) — fixed in Ch7 ×3, this file, CLAUDE.md, the CHECK note, the write-up; and the heights at rung ±1 are in ratio φ^{∓2}, the points in ratio φ^{∓1} (the note said φ^{∓1} of the heights).
- **The most exposed tier in the note**: §7's Candidate A — the answer to Turok's own §5 ask — presented Deligne ⇒ Li–Yau ⇒ Münch as a composition of theorems; flag 116 had re-tiered it. Replaced by the exact reversible dissipation identity of receipt 04/64 [T], with the monotonicity as a measurement [C]. The replacement is stronger than the claim.
- **Rounding audit both ways**: 9 rounded down (the withdrawn −0.26 negative still standing in §9; the vacuum Einstein theorem absent; 122 'not derived'; the period 'uncomputed' in §2; Bekenstein 'not derived as one thing'; …), 9 rounded up (the Candidate A tier; the pencil 'Euler product over prime cycles'; the ζ sign and the two non-backtracking sequences; 50-step surgery rows; 'FCC cuboctahedron' flat; 'all four rings' mixing two quartets; §11's notebook-140 description; 10⁻⁷⁰ misattributed; 'forty digits' unprinted). All applied.
- **The α⁻¹ 30-digit discrepancy (audit G6) — solved**: `"%.30f" % x` on a Sage real prints the nearest DOUBLE; 137.035999083999996628… is that double for the true …99785. This is the mechanism behind 2026-09-06's '30-digit strings reliable to 15 places'. Twenty receipts carry the pattern (memory `reference-2026-09-07-percent-f-formatting-truncates-sage-reals`); 06/14 and 10/11 patched and rerun.
- **Write-up v0.51**: 60+ anchored edits, zero failed anchors; flags 128–136; ledger E2 for notebooks 136–164; notebooks 147 (recount) and 148–164 (copies of every receipt the note cites, run in the folder). Not applied, listed for Tom: audit items B9, B12–B17, B23, B24, B26–B28 (further insertions).

## 9e. What we missed, found at the end (07:10; receipt `07/92`)

- **The stiffness is an integer.** $c/b = 1/144$ (g-2), $3/144$ (muon, exact), and for the tau $k = 6$ gives $m_\tau = 1776.8515$ MeV, $0.07\sigma$; the June $33/46$ is $k = 6.097$ tuned to the central value. The muon pins $k$ to $10^{-4}$, the tau's bar is $1.37$ in $k$. So $c = k\,b/N_{B_6}$, $k \in \{1, 3, 6\}$, and the one underived real coefficient becomes an underived integer — with a falsifiable tau prediction $8.5$ keV below the PDG central value. [I for the rule; C for the fixed points]
- **07:30, receipt `07/93`**: the muon selects the place 2 ($k$ integer only at $q = 2$, to $3\times10^{-6}$; at $q = 3, 5, 7, 11, 13$: $1.08, 1.03, 0.63, 0.50, 0.25$); weight-two hopping needs $k = 728$ (excluded); hadrons have no gas term ($k \approx 10^{-4}$: the resolvent is $\alpha$'s and the leptons'); candidate for the integer: $k = (H(p) - H(197))/2 = 0, 3, 6$ — the extra cuspidal modes beyond the electron's level in pairs [I, three points].
- **07:45, receipt `11_qm/172` — a clean negative**: the gas-occupation density $[uS(I-uS)^{-1}]_{vv}$ is $uS_{vv}$ to leading order at the lepton hoppings ($r = -1.000$ with $3 - S_{vv}$; $+0.29$ with the Ollivier scalar), so it is not a field-equation test either; any diagonal of a function of $B$ is self-loop-dominated at small $u$. Recorded in Ch11 §11.6.8d.
- **07:50, receipt `07/94`**: under $c(p) = \tfrac{H(p)-17}{2}\,b/144$ the muon still selects 263 alone of 74, and the tau's admissible levels fall from 20 to 2 (349 at $-0.07\sigma$, 311 at $+0.41\sigma$). The integer rule is doing work at two levels.
- **08:20, Arkani-Hamed et al. 2607.27315 read whole; receipt `07/95`**: our four CKM parameters give $|V_{td}| = 0.00857$ (current PDG $0.00863 \pm 0.00019$), superseding the table's $3/377$; the triangle is $\alpha = 87.39°$, $\beta = 23.89°$ ($2.6\sigma$ from $\sin 2\beta$ — an open tension, recorded), $\gamma = 68.72°$; not a 9-link texture ($\delta/\pi = 1/\varphi^2 \ne 3/8$; $1.2$–$1.4°$ from every $\alpha, \beta$ island). Note: `Refs/papers/arkanihamed2026_flavor.md`.

## 9f. Three graphs, one junction (2026-10-04; main session, from the sections read in full that day)

*Sources read whole for this section: this file; Ch4 §4.1.1, §4.4.4; Ch10 §10.4.4; Ch9 §9.5.1, §9.5.3; the `c4_c7_regulated/` notes
C4_C5_CONTEXT_MAP, STATUS, BLACK_HOLE_GALOIS_CONNECTION, C4_K3_KERNEL_AND_PHYSICAL_CUTS, C5_MECHANISM_PERIOD_TARGETS, D4_CY3_MAGNETIC_SOURCE,
PHOTON_LEG_AND_RESONANCE_SOURCE, EXACT_CURRENT_LATTICE_AND_CONTACTS, RESONANCE_SOURCE_REDUCTION_AND_C5_REMAINDER, PHYSICAL_CUT_AND_SPIN_RESONANCE,
TRIDENT_ANALYTIC_CANCELLATION, TRIDENT_EXCHANGE_LIGHTFRONT, TRIDENT_ANGULAR_PERIODS_AND_PRECISION; all72_regulated/STATUS; Ch7 review_checks_2026-10-02
electron source audits (five); Ch9 review_checks_2026-10-02 current_action_to_qed_diagrams_synthesis and ricci_to_qed_diagram_transport;
fresh_start/37, /52, /67.*

The thesis runs one construction at three levels: closed walks on a graph of black-hole cells, generated by one determinant.

| level | graph | generating object | what it produces | tier and source |
|---|---|---|---|---|
| internal | 2-isogeny graph of supersingular cells, $B_2(p)$ | $\det(I-uB)$, Ihara zeta = Hartnoll–Yang gas | mass ladder (lepton equation at $q=2$), $\alpha$ as the $c=1$ vacuum member, photon at $u=1/3$ | [T] identities, [C] roots; §§1–6 above |
| spatial | D4 / FCC packing of the Kerr cells (Ch4 §4.4.4 ladder rung $D_4$, kissing 24) | Wilson determinant and inverse, a spin-valued nonbacktracking operator | every QED diagram as a walk; $C_2$, $C_3$ reproduced on shell from the thesis's action map | [T] Wilson–Ihara (Ch10 §10.1.4); [C] all72_regulated |
| black-hole periods | direction sectors of the same D4 alphabet | lattice Green functions | 8-direction section = the 4PM K3 = all six $C_4$ elliptic blocks; 16-direction sector = the 5PM CY3, monodromy $\mathrm{Sp}_4$ | [T] D4_CY3_MAGNETIC_SOURCE, C5_MECHANISM_PERIOD_TARGETS; [C] Eichler runs |

The second and third rows are one lattice. The first and second are both Ihara/nonbacktracking walk systems on black-hole cells,
one in arithmetic space and one in physical space. That sentence is [I], resting on the [T] rows.

**Where the levels already touch (recorded before today).** The electron curve $E_{197}$ is a fiber of the $C_4$ period quartic; its
6-torsion marking has Galois groups of order **144** ($S_3\times S_4$) and **288** ($\mathrm{GL}_2(\mathbb F_2)\times\mathrm{GL}_2(\mathbb F_3)$),
the two normalizations of the electron $g{-}2$ equation $288a=x[144+\delta_e+R_{197}(a)]$ [T for the groups, I for the reading;
BLACK_HOLE_GALOIS_CONNECTION names it a testable source-normalization candidate]. The $g{-}2$ equation is the bosonic mirror of the
lepton equation with $c/b=1/144$, $k=1$ (§9e). $C_3$'s top weight is $-\tfrac{215}{24}\zeta(5)+\tfrac{83}{72}\pi^2\zeta(3)$, exactly where
the one-determinant measure shows ($N=1$; all72_regulated/STATUS), with $215=7c_1+8c_2$ from $B_2(197)$ cycle counts [C/I].

**The one junction.** The open object is the map coupling the internal walk gas $B_2(197)$ to the spatial walk gas: the source
$\delta_e(x)$, in the record's words "a single source-defined map $w\mapsto(K_\psi,K_A,V,J^\mu)$" (Ch9 synthesis §4). Its requirements:

1. $d_0=0$, $d_1=-95.1019420868\ldots$ with the five-class ledger and the corner/self-energy IR cancellation; $d_2=+327.276\ldots$,
   $d_3=-536.124\ldots$ (Ch7 electron_g2_source_diagram_classes, electron_g2_saddle_series12) [C].
2. Nonanalytic in $x$: no source analytic at $x=0$ reproduces the bubble chain's factorial growth (Borel pole at $t=6$;
   electron_chain_source_nonanalyticity) [T]. A finite window gives an entire partition (synthesis l.159), so the continuum limit is the mechanism.
3. Weight $2n+1$ at order $x^n$: the exact grading gives maximal weights 3 and 5 for $C_2,C_3$, and 7 for the graded
   polylogarithmic $C_4$ reference blocks (qed_weight_grading_audit, 2026-10-04). That audit explicitly leaves the elliptic blocks and
   six numerical master finite parts ungraded. If $C_5$ has a nonzero weight-9 component while the lower coefficients have the stated
   weights, the source identity forces that component into $d_4$, with coefficient 288; the neutral-source reduction preserves it.
   The proposal $C_5=-3C_4+2/13$ then cannot reproduce that component as a graded period identity. [T for the displayed algebra and
   graded reference blocks; I for the full five-loop weight prediction. A relation between special numerical period values needs its own proof.]
4. Determine whether the independent CY3 sector survives the fifth-order magnetic diagram sum and with which weight.
   Its generic period system is not reducible to the $C_4$ K3 plus a constant ($\mathrm{Sp}_4$) [T], but that theorem does not assign it
   to QED $C_5$ (C5_MECHANISM_PERIOD_TARGETS, final paragraph of its CY3 section). The five-fermion $C_4$ cut already has a scalar banana
   CY3 carrier, so the period geometry alone does not select the QED loop order.
5. Its magnetic insertion is fixed: $-2/r^2$ times the flux susceptibility, the full FCC4 response $16u^2(R_0G+R_1G'+R_2G'')/(dr^2)$,
   with the photon-leg conversion $R=PM$ (D4_CY3_MAGNETIC_SOURCE, PHOTON_LEG) [T].

Once that map exists, $C_5$ (the Volkov comparison, $5.891(61)$; Aoyama et al.'s 2025 Set V revision now agrees), the electron
$g{-}2$ from first principles, and the Ricci/gravity insertions (Ch12 §12.2.1a, same $-2/r^2$) follow from one object.

**Tom's correction, same day: the junction is already the coupling assignment.** "We have the full particle spectrum: 167 e.g.
alpha and 197 electron." Read against the sections: level 167's vacuum gas supplies the photon coupling, $\alpha^{-1}=137.03599908399999785$
(§6 above; Ch6 §6.1) [C, digits calibrated per Ch9 §9.5.1]; level 197's rank-one newform line $P_e$ ($a_2=-2$) is the charge generator in
$\rho_e(A)=I-P_e+e^{ieA}P_e$ (Ch10 §10.4.4) [C; physical selection I]; with those two inputs the spatial Wilson–Maxwell action factors into one
charged block and sixteen neutral blocks and generates the full one-flavor lattice QED diagram family (e197_qed_functional_factorization;
Ch9 synthesis l.97) [T, finite]. Levels 263 and 349 supply the muon and tau masses for the mass-dependent loops (two_loop_vp_mass_ricci) [C].
So the map $w\mapsto(K_\psi,K_A,V,J^\mu)$ is $(167\to e,\ 197\to P_e,\ \text{D4 Wilson},\ \text{Maxwell cochain})$; the $C_n$ are the spatial
walks ($C_2$, $C_3$ already exact from this map), and the degree-18 equation reorganizes that series, its source fixed by inversion.
The framework's $g{-}2$ is QED at $\alpha_{167}$ plus the 263/349 mass terms. What remains open is narrower than the sentence
"one junction" above: (i) the derivation of the $\alpha$ right-hand-side digits (Ch6 §6.4.7; 14 admissible alternatives,
tau_alpha_rhs_family); (ii) the accepted-window continuum limit (one-loop $\Pi$ at $4.8\times10^{-4}$ from QED at $a=1/12$); (iii) the
physical selection of $P_e$. The $C_5=-3C_4+2/13$ test becomes a structural claim about what the same spatial calculation returns at five loops.

**Hartnoll–Yang's open interaction is the spatial walk system (same day; DERIVATION_FROM_HARTNOLL_PRIMON_2026-09-07 and
notes/hartnoll_turok_packing_bridge_2026-09-06 read whole).** HY's many-body CQM is a tensor product of decoupled pointwise primon
gases at the UV fixed point; "Einstein's equation emerges as a renormalisation group flow away from the CQM", and the coupling of
BKL points away from that limit is the interaction Hamiltonian their paper does not supply (HY §7.3; packing bridge §2). Per cell the
thesis has HY's gas exactly: the charged-fermion Witten index is $\det(I-tB+2t^2I)$ in $\mathbb Q[t]$ at 167, 197, 263, 349 (DERIVATION
§C(iv)) [T]. Between cells it has the D4/FCC Wilson hops (Ch4 §4.4.4, Ch10 §10.4.4), a nonbacktracking spatial walk system whose
direction sectors give the 4PM K3 and 5PM CY3 black-hole scattering periods [T]. So: the gas lives on the black-hole singularity
(HY §1), the cells are extremal Kerr (Ch4 §4.1), and cell–cell coupling produces black-hole–black-hole scattering periods, which are
QED's four-loop elliptic constants. The D4 hop is a candidate for HY's missing interaction [I on T rows]. A second, exact contact:
HY's ensemble average discards the finite walk counts, and those counts are the lepton gas term (DERIVATION §B2); in the $g{-}2$ source
the $-\tfrac12$ of $d_1=288C_2-\tfrac12$ (the "Banach resolvent feedback" line of the five-class ledger) is $t_1C_1$ with
$t_1=\operatorname{Tr}B_2(197)=1$, a term HY's average throws away [T]. Caveats kept: the arithmetic Ricci flow is not HY's RG (Ch4
direction note); weight-2 Brandt forms are not weight-0 Maaß forms and no transfer theorem is available (packing bridge §5).

**Also recorded 2026-10-04.** The trident spectral route: B-diagonal $=0$ at every order and Compton diagonal $=$ the bubble chain
(TRIDENT_ANALYTIC_CANCELLATION) [T]; the exchange remainder $X_n$ is unfinished, and its dominant joint corner is a double-precision
failure of the sector kernel, not a divergence (TRIDENT_EXCHANGE_CORNER_PRECISION) [C]. A trace rule for $d_1,d_2$ is null against its
base rate (electron_source_trace_pattern_*) [C]. The physical-point residual $6.66$ re-extracts the CODATA-2018 calibration (§9.5.1) and
is not evidence on $C_5$.

## 10. Files

Chapters: `07_mass_spectrum/chapter.md` §7.3.1 (notation fix), §7.3.1b Links 3b, 13, 14, §7.3.1c; `04_substrate/chapter.md`
§4.5.2d (the comparison paragraph); `notes/Turok Correspondance/4_writeup_for_turok.md` v0.49 (Link 3, Links 13–15, Q34,
§11). Notes: `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md`, `cell_action_lepton_audit.md`, this file. Receipts:
`11_qm_brandt_arithmetic/sage/137_chemical_potentials_and_heights.sage`, `137a_twisted_root_numbers_cells_vs_heegner.gp`;
`07_mass_spectrum/sage/77_banach_variable_is_the_hecke_temperature.sage`, `77b_bits_and_frequencies_at_the_four_places.sage`;
`experiments/sage/lepton_banach_chemical_ricci.sage`, `experiments/sage/cell_action_lepton_audit_check.sage`; Turok notebooks
137, 137a, 138, 139 (outputs identical to the receipts; 139 passes 119/119). Pending text change on Tom's steer: every
"temperature" in §7.3.1c, write-up Link 15 and Q34 becomes "depth in bits" / "cost per flip", after the reports land.
