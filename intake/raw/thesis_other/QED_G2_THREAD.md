# The QED / g−2 thread — current statement (2026-10-05)

Start here for any work on the anomalous moments or the loop coefficients $C_n$. Sources: `THE_PICTURE_2026-09-06.md`
(read whole), Ch7 §7.5, Ch9 §9.5, `09_strong_yangmills_qed_precision/review_checks_2026-10-03/c4_c7_regulated/C4_C5_CONTEXT_MAP.md`,
and Tom's corrections of 2026-10-05. Tiers: [T] theorem, [C] computation, [I] identification, [open].

## 1. The breakthrough: the prime, the Banach polynomial, Galois

- **The prime selects the particle.** Level $p$, $H(p)$ supersingular cells, $B_2(p)$: $167$ vacuum ($\alpha$), $197$ electron
  (its mass and its $g-2$), $263$ muon, $349$ tau.
- **The Banach polynomial at that prime is the fixed-point equation**, one determinant $\det(I-uB_2(p))$ in three faces:
  - $\alpha$ at 167: the $c=1$ vacuum member (Ch10 saddle, $122 = 137-H(167)$ forced); $\alpha^{-1}$ algebraic of degree 16;
    $\alpha^{-1}=137.03599908399999785$ [T identities, C digits; digits calibrated per Ch9 §9.5.1].
  - The electron mass at 197: the anchor $x=m/m_e=1$ on the critical line, an exact value of the level-197 gas,
    $\det(I-B_2(197))=-24=-2Z_A$, $Z_{197}(1)-H=-1/6=-1/Z_B$ (THE_PICTURE §9b); its depth
    $n_e=2\operatorname{Tr}B_e^2+\operatorname{Tr}B_e=2\cdot53+1=107$ (Ch9 §9.5.6, Ch10 §10.4.2) [C for the identities, I for the selection].
  - Masses at 263, 349: $n^*=b+\delta+c\,[Z_p(\varphi^{n})-H]$, Grassmann sign, stiffness $c=k\,b/144$
    ($k=3$ muon exact, $k=6$ tau at $0.07\sigma$; candidate $k=(H(p)-17)/2$) [C roots, I for the integer rule].
    $n_\mu=11.07952565046654$, $n_\tau=16.94470160162334$.
  - $g-2$ at 197, 263, 349: $qP_p'+\mu qP_p-(144+\delta_\ell)P_p=0$, $\mu=288\pi/\alpha$, degree $H(p)+1=18,24,30$;
    the bosonic member (coefficient $+1$), $\mu\cdot\alpha/2\pi=144$ exactly (Ch7 §7.5.5) [T form].
- **Galois organizes it.** The Hecke factors of $B_2(p)$ are Galois orbits; $\sqrt5\to-\sqrt5$ is the matter/Galois-place swap
  and the Wick rotation. The numbers that recur are orbit invariants (§3).

## 2. The loops

- **$C_n$ is the $n$-loop order**, common to every charged lepton's expansion $a_\ell=\sum C_n(\alpha/\pi)^n+\ldots$
- **The particle dependence is the mass-dependent loops**, functions of the mass ratios $m_\ell/m_e=\varphi^{n_\ell}$.
- **The source $\delta_\ell(x)$ carries the loops.** With a fixed source the polynomial's series fails already at two loops: it
  gives $C_2=\operatorname{Tr}B_2(p)/576$ with $\operatorname{Tr}B_2(p)=4,1,2,3$ at $167,197,263,349$, against QED's
  $-0.328478965579\ldots$ (receipt `07_mass_spectrum/review_checks_2026-10-05/particle_two_loop_traces.sage`; Ch7 §7.5.2) [C].
  So $\delta_\ell(x)=d_1x+d_2x^2+\cdots$ must depend on the coupling. Inverse map: $\delta=288a/x-144-R_p(a)$.
  For the electron: $d_1=-95.1019420868\ldots$, $d_2=+327.276\ldots$, $d_3=-536.124\ldots$ (Ch7 electron_g2 receipts) [C].
  The recursions carry the electron's walk counts $\operatorname{Tr}B_2(197)^k=1,53,13,273,151,1679$:
  $288C_3=d_2+C_2+53C_1^2$, $C_4=(d_3+C_3+53C_2+13/8)/288$,
  $C_5=(d_4+C_4+53C_3+53C_2^2+\tfrac{39}{4}C_2+\tfrac{273}{16})/288$ [T].
- **The source comes from the action:** $167\to\alpha$, $197\to P_e$ (charge projector), the D4 Wilson action, the Maxwell
  cochain; the $C_n$ are that action's walks (THE_PICTURE §9f) [I on T rows].

## 3. Where each order stands

| | status | Galois / polynomial structure |
|---|---|---|
| $C_2$ | exact from the action's diagram map (all72) [C] | rational term $197/144$ |
| $C_3$ | all 72 graphs, own numerators and counterterms; **every master derived (AMFlow), 156 digits vs LR, poles cancel, 2026-10-06** [C] | $\zeta(5)$ coefficient $-215/24=-\operatorname{Tr}(4B_e^2+3B_e)/24$ with one charged determinant; $17101=7^2\cdot349$ |
| $C_4$ | Laporta's value to 35 digits (his weights and masters as inputs); **class I(a) (set 17) from own numerators, reductions and AMFlow masters: all 36 printed digits, poles cancel, 2026-10-18** [C]; rest of the own assembly in progress (family06: 105,514 terms in 473 sectors left) [C] | elliptic family with $E_{197}$ as a fiber; Galois groups of order 144 and 288 = the $g-2$ normalizations; symmetric square = 4PM black-hole K3 [T]; $C_4/C_3\approx-\varphi$ to 0.05%; elliptic blocks: $\sqrt3E_{4a}$ = period + quasi-period of $f_{4,6}$ [T], $\sqrt3E_{5a}=\tfrac{483913}{400}L(f_{4,6},4)$ [C], $E_{6a}$–$E_{7b}$ open |
| $C_5$ | $-3C_4+2/13=5.8905834486$ vs Volkov 2024 $5.891(61)$ [C comparison; +2/13 still marked retracted in §9.5.7] | $2/13=\operatorname{Tr}B_b/Q_b(2)$, orbit-b at 167; the $J^{11}$ cofactor at $11=2L+1$ vertices [T]; the 13 of the muon's $b=144/13$, $c=3/13$ |

**C2 with no published inputs (2026-10-05, `09_strong_yangmills_qed_precision/review_checks_2026-10-05/c2_derived_masters_gated.py`):**
the action's two-loop graphs and counterterms (all72) with every master derived: I15 from its all-ε ₃F₂ form, constants recognized
by BootLoops `lockpick.pslq_gate` (audit, planted + known-hit + negative controls, dps 50/80, height 10⁴), matching the held-out
Laporta–Remiddi table order by order; I16 the exact Gamma quotient; I18 tadpoles. Poles cancel;
$C_2=197/144+\pi^2/12+\tfrac34\zeta(3)-\tfrac12\pi^2\ln2$, difference from Petermann $0$ [C]. In the Dirichlet-η basis
$C_2=197/144+\eta(2)+\eta(3)-6\eta(1)\eta(2)$, unit coefficients only in the gauge-invariant total [T identity, I reading].

**C3 with derived masters — the map (2026-10-05, corrected 2026-10-06).** The completed C3 assembly (all72) uses the 17
Laporta–Remiddi masters. Read from every graph's own weights (not the receipt's summary series, which misled the first
reading), the orders needed are: $I_1$ through $\epsilon^0$; $I_2$–$I_7$, $I_{10}$ through $\epsilon^1$; $I_8,I_9,I_{13},I_{14},I_{15},I_{16},I_{17}$
through $\epsilon^2$; $I_{12},I_{18}$ through $\epsilon^3$. *Correction:* the earlier statement that C3 needs only $\epsilon^{-3..0}$ and that
its $\mathrm{Li}_4(\tfrac12)$ comes only from the two-loop sunrise is withdrawn: $I_2,I_4,I_6,I_8,I_9,I_{12},I_{13}$ carry $\ln2$ and
$\mathrm{Li}_4(\tfrac12)$ at the higher orders C3 uses.
Derived so far (BootLoops: AMFlow.cpp fork built in `research_tools/amflow-cpp`, constants by `lockpick.pslq_gate`):
$I_{16},I_{18}$ exact; $I_{15}$ through $\epsilon^2$; $I_8,I_9,I_{10},I_{12},I_{13},I_{14},I_{17}$ through $\epsilon^0$, each matching the
held-out table, run-to-run agreement 95–110 digits. Route for the rest: numerical masters at 150 digits straight into the
assembly (higher-order constants need no closed form), then C3 itself identified in its weight-5 ring.

**C3 with every master derived — DONE (2026-10-06, `09_strong_yangmills_qed_precision/review_checks_2026-10-05/c3_numeric_masters.py`).**
All masters come from our AMFlow runs at goal 150:
- $I_1$ through $\epsilon^0$, composed from three finite integrals with numerator $-(k_2\cdot p)$. A blind weight-5 search gives
  $-\pi^2\zeta(3)/2+5\zeta(5)$.
- $I_2$–$I_7$ and $I_{10}$ through $\epsilon^1$.
- $I_8,I_9,I_{12}$–$I_{14},I_{17}$ through $\epsilon^3$.
- $I_{15},I_{16}$ through $\epsilon^2$.
- $I_{18}=-1/(\epsilon(1-\epsilon))^3$ exactly.

These go into the 72 graphs with computed counterterms. Poles cancel to $<10^{-157}$, and
$C_3=1.18124145658720000627475398221287785336878939093\ldots$ agrees with the held-out Laporta–Remiddi closed form to
**156 digits**. The pipeline control (the table, two values of the unknown $C1$) reproduces the closed form to 196 digits.
Ch9 §9.5.6 [C].

A blind PSLQ of $C_3$ itself in the 20-member weight-5 ring at height $10^6$ (its denominators need it) costs about 166 digits
for the two-precision gate, more than the 156 in hand. That search needs an AMFlow rerun at goal ≈ 220. The held-out
agreement already certifies the closed form with zero fitted parameters.

**C4 class I(a) with every master derived — DONE (2026-10-18, `09_strong_yangmills_qed_precision/review_checks_2026-10-03/c4_c7_regulated/vp_classes/STATUS.md`).**
The triple vacuum-polarization chain (Laporta 2017 set 17), from the action's own numerators, Kira reductions (three-bubble
chain in the transverse bubble form) and AMFlow masters at goals 30 and 45, with on-shell charge renormalization:
- $R_3=0.00087686585888999069791374893971372616590790\ldots$. This matches all 36 printed significant digits of set 17
  (Laporta truncates), and the independent $D=4$ dispersive value to 51 digits. Poles cancel to $4\times10^{-61}$. Goals 30
  and 45 agree to 30.5 digits.
- Controls in the same assembly: one bubble, $119/36-\pi^2/3$, to 63 digits; two bubbles vs $D=4$, to 55 digits.
- The transverse bubble form is exact-in-$D$ equal to the full form at one and two bubbles. At three it is supported by this
  agreement, not proven.

This is the easiest $C_4$ class (a 1D dispersive integral also gives it). It validates the own pipeline at four loops; it is
not a new prediction. [C]

**C4's elliptic constants in closed form (2026-10-18, `09_strong_yangmills_qed_precision/review_checks_2026-10-18/route3_periods/README.md`; Ch9 §9.5.6c).**
Every constant of Laporta's eqs. (39)–(47) is evaluated at 100 and 120 digits; the values rebuild Table 3 to every printed
digit. It is then scanned against the periods and quasi-periods of $f_{4,6}=(\eta_1\eta_2\eta_3\eta_6)^2$, the on-shell
sunrise form. Here $M(a,b,c)=\int I_0^aK_0^bt^c\,dt$.
- $B_3=16M(1,5,1)/(\sqrt3\pi)=(8\sqrt3\pi/3)L(f_{4,6},2)$ and $C_3=(16\sqrt3/(7\pi))[M(1,5,1)-8M(1,5,3)]$. These are theorems
  of Zhou, recomputed here [T]. $C_3$ needs the quasi-period $M(1,5,3)$. So
  $\sqrt3E_{4a}=-(27550138M(1,5,1)+35725423M(1,5,3))/48600$, which is Broadhurst–Roberts' Bessel term.
- $f_2(0,0,1)=(324\sqrt3/(5\pi))L(f_{4,6},4)$, so $\sqrt3E_{5a}=\tfrac{483913}{400}L(f_{4,6},4)$. This is a non-critical
  L-value, not stated in the sources read [C, $10^{-125}$; found by the M24/K3 session, `review_checks_2026-10-18/m24_k3/`].
- The log-free members are elementary: $f_1(0,0,0)=63\zeta(3)/10$, $f_2(0,0,0)=3\sqrt3\pi^3/10$ [C].
- The other 17 log-weighted $f$'s, hence $E_{6a}$–$E_{7b}$: no relation found with periods, quasi-periods, products,
  $L(f_{4,6},4..6)$, $L'$, twists, vacuum moments, $\pi$-shifts and log/$\zeta(3)$/$\sqrt3$ coefficients. About
  $2.5\times10^6$ trials; family-wise chance $<10^{-20}$; a bounded null, not irreducibility [C].
- All of it is level 6 (primes 2, 3); no 167 or 197 object enters [C].

**Electron line vs photon vacuum, split by closed loops (2026-10-06, `09_strong_yangmills_qed_precision/review_checks_2026-10-05/class_split_two_primes.sage`).**
Each $C_n$ splits into an open-line part (no closed electron loop) and a closed-loop part:
- $C_2, C_3$: all72 `charged_multiplicity_source.json`, as polynomials in $n_{\rm det}$.
- $C_4$: Laporta 2017 eqs. (5)–(6).

| | open line | closed loops | total |
|---|---|---|---|
| $C_2$ | −0.34416638744 | +0.015687421859 | −0.32847896558 |
| $C_3$ | +0.90497926917 | +0.27626218742 | +1.1812414566 |
| $C_4$ | −2.1768660277 | +0.26462026281 | −1.9122457649 |

The ratios were compared with the 32 eigenvalues of $B_2(167)$ and $B_2(197)$ (candidate set declared before the run).
- **Open line, $C_3/C_2 = -2.6294818$:** sits on 197's degree-10 eigenvalue $-2.6291117$, relative gap $1.4\times10^{-4}$, chance 0.9%
  for one comparison. This hit is new; over the 7 other ratios the look-elsewhere chance is about 6%.
- **Total, $C_4/C_3$:** sits on 167's orbit-a $-\varphi$, gap $5\times10^{-4}$. This hit was known before the run.
- The other six ratios have chance ≥ 27%. [C numbers; I reading]

$C_3$'s top weight in source units ($\times288$):
- open line: $-2820\,\zeta(5)+412\,\pi^2\zeta(3)$;
- one closed loop (the six light-by-light graphs, photon–photon scattering through the vacuum): $+240\,\zeta(5)-80\,\pi^2\zeta(3)$;
- total: $-2580=-12\cdot215$ with $215=\operatorname{Tr}(4B^2+3B)$ at 197.

$240=|\Phi(E_8)|=\zeta(-7)^{-1}$ is Ch6's vacuum base (Ch9 §9.5.9). [C arithmetic; I reading]

**The black-hole period ladder (2026-10-06 reading; sources read whole: `c4_c7_regulated/BLACK_HOLE_GALOIS_CONNECTION.md`,
`C4_K3_KERNEL_AND_PHYSICAL_CUTS.md`, `C5_MECHANISM_PERIOD_TARGETS.md`, `D4_CY3_MAGNETIC_SOURCE.md` §1, Laporta 2017 eqs. 9–48).**

The D4 hopping alphabet of the Kerr-cell packing has direction sectors. Each added dimension multiplies the return counts by
$\binom{2n}{n}$ (a Hadamard product; exact):

| sector | return counts | period object | black-hole scattering | QED order |
|---|---|---|---|---|
| 4 directions (2D) | $\binom{2n}{n}^2$ | elliptic curve, $K$ | — | $C_3$ rung (to be computed) |
| 8 directions (3D, $x_3=0$) | $\binom{2n}{n}^3$ | Legendre K3 periods = Sym² of the $\Gamma_1(6)$ family; its L-function $f$ belongs to the family's total space, not the K3 (note below) | 4PM (Klemm et al. 2401.07899 eq. 9) | all six $C_4$ elliptic blocks [T, exact pullback; 246 bits] |
| 16 directions (4D, BCC) | $\binom{2n}{n}^4$ | ${}_4F_3$ CY3, monodromy Sp₄ | 5PM (eqs. 10–11) | $C_5$'s candidate new sector [T for the sector; whether it enters $C_5$ open] |

The function classes match the PM ladder: 3PM is polylogarithmic, the K3 first appears at 4PM, the CY3 at 5PM. That matches
$C_3$ (alternating MZVs), $C_4$ (K3) and $C_5$ (CY3?). [I on the T rows]

**Where $f$ lives (2026-10-18; receipts `09_strong_yangmills_qed_precision/review_checks_2026-10-18/m24_k3/README.md`, Ch9 §9.5.6c–d).**
- $f=\eta(\tau)^2\eta(2\tau)^2\eta(3\tau)^2\eta(6\tau)^2$ (6.4.a.a) is the only weight-4 cusp form on $\Gamma_1(6)$ [T].
- The $C_4$ curve $Y^2=b(b-4)[b^2-2(s+1)b+(s-1)^2]$ is a $\Gamma_1(6)$ family, 2-isogenous at equal $s$ to the Bloch–Vanhove
  sunrise cubic, with fibres $I_1,I_6,I_2,I_3$ at the cusps $s=0,1,9,\infty$; the $C_4$ range $s\in[1,9]$ runs cusp to cusp, from
  the electron shell to the three-particle threshold [C].
- $f$ is the L-function of the family's total space, a rigid Calabi–Yau threefold (Saito–Yui; Livné–Yui), and of its parabolic
  cohomology. A K3 fibre ($\rho=19$, $T=U(2)\oplus\langle4\rangle$) has L-function $\operatorname{Sym}^2L(E_s)$, not $L(f)$. So the row
  above should be read as: the K3 periods are the Sym² of the family's periods; $f$ attaches to the family [T].
- In terms of $f$: $B_3=\tfrac{8\sqrt3\pi}{3}L(f,2)$ and $C_3$ = $L(f,2)$ plus the quasi-period $M(1,5,3)$ [T, Zhou];
  $\sqrt3E_{5a}=\tfrac{483913}{400}L(f,4)$ [C, 120 digits]; the other 17 log-weighted constants are bounded nulls [C].
- $f$ is Mason's $M_{24}$ class-6A eta product, a label forced by level 6 [T]; no other $M_{24}$ eta product enters any of the 22
  constants (declared scan) [C]; a geometric order-6 symmetry cannot act on these periods [T, argued in the receipt].

The polylog constants sit at the black-hole and modular special points:
- $C_2, C_3$: sums at $-1$, i.e. $\ln2$ and $\mathrm{Li}_n(\tfrac12)$. Here $\tfrac12$ is the fixed point of the black-hole period involution
  $\kappa\mapsto1-\kappa$, which exchanges the two elliptic cycles (BLACK_HOLE_GALOIS_CONNECTION), and equals extremal Kerr
  $M\Omega_H=\tfrac12$ (Ch9 §9.5.3).
- $C_4$ adds $e^{i\pi/3}$ ($V$ constants, $\mathrm{Cl}_n(\pi/3)$) and $e^{i\pi/2}$ ($W$ constants, $\mathrm{Cl}_n(\pi/2)$). These are the two
  elliptic points $\rho$ and $i$ of $\mathrm{SL}_2(\mathbb Z)$, the seam's space and time corners (Ch4 (ix)); orders 6 and 4, with
  $\operatorname{lcm}=12=Z_A$ = Ch6's $\mathrm{SL}_2(\mathbb Z)^{ab}$.
- No $\pi/5$ and no $\sqrt5$ occur anywhere in Laporta's eqs. (9)–(48): through four loops QED's periods use only the
  crystallographic tiling orders $\{2,3,4,6\}$; the golden order 5 enters $C_4$ only through the total-level near-cancellation
  $C_4+\varphi C_3$ between the open-line and closed-loop classes (Ch9 §9.5.6d) [C for the census; I for the reading].
- [T for where the constants sit; I for the readings]

Electron and vacuum on this ladder:
- $C_4$'s curve is the electron's own three-fermion cut (two electrons and a positron, 738 graphs), and $E_{197}$ is a fiber of it.
- The Kerr–Wilson hop reversal weight $7/144$ equals $-(N_{b,6}-2N_{b,4})/N_6$ of 167's orbit-b, the same block that gives $C_5$'s $2/13$
  (C5_MECHANISM).
- Test that follows: the magnetic period of the 4-direction sector should carry $C_3$'s $\mathrm{Li}_4(\tfrac12)$, $\ln^42$, $\pi^2\ln^22$.

*Caveat, same day, after reading D4_CY3_MAGNETIC_SOURCE to the end:* the record states that the lattice expansion index
counts returns, and that Feynman loop order is fixed afterwards by the photon contractions: "neither the hopping length nor the
period order is that loop index" (l.263–265, 487–489). So the "QED order" column above is a reading to test, not a map.

Only one row is exact. All six $C_4$ elliptic blocks are periods of the 8-direction K3: [T].

The parent bulk point ($d=8$, $m=2$, $r=3$, $u=1/32$) sits at $\kappa=1/2$, the self-dual point of $\kappa\mapsto1-\kappa$ (l.261–262).

**The cell picture of g−2 (Tom, 2026-10-06: spacetime is tiny extremal Kerr cells, α the base resonance, the electron a defect at
197 in the hop-flip energy).** Read through today's numbers:
- **The defect's own walks (197).** These give the low-order integers:
  - $C_2$'s $197/144$;
  - $C_3$'s ζ(5) numerator $215=4t_2+3t_1$ of $B_2(197)$;
  - the open-line $C_3/C_2$ on 197's degree-10 eigenvalue ($1.4\times10^{-4}$).
- **The base resonance (167).** It sets the higher-order steps:
  - $C_4/C_3\to-\varphi$. $\varphi$ is the golden mode, the base of the hop-cost law $u=\varphi^{-n}$.
  - $C_5\approx-3C_4+2/13$. The 3 is the Eisenstein eigenvalue $q+1$, which is the photon's critical hopping inverse: $I-uB=(1-3u)I+u(3I-B)$ is
    massless at $u=1/3$. So each step at high order multiplies by $-1/u_\gamma$.
  - $C_3$'s vacuum (light-by-light) top weight carries $240=|\Phi(E_8)|$, the vacuum base of α.
  - The Kerr–Wilson hop weight $7/144$ is an orbit-b resolvent of 167.
- **The cells (extremal Kerr).** The loop periods are the cells' scattering periods:
  - $C_2, C_3$ constants at $\tfrac12$, which is extremal $M\Omega_H$ and the parent hopping $\kappa$;
  - $C_4$ = the 4PM K3 [T];
  - $C_5$'s candidate sector = the 5PM CY3.

[Each number C or T as cited above; the cell reading I.]

**Why C4 next, and why family06 first (2026-10-06).** Family06 is the C4 family whose cut geometry is the elliptic one:
- its genus-one slice and its generic elliptic bridge (`c4_open_family_cuts.json`, FAMILY06_GENERIC_ELLIPTIC_BRIDGE);
- its sunrise-square sector, which carries the symmetric-square period of the 4PM black-hole K3.

So its remaining 473 sectors are where the electron defect's four-loop self-interaction becomes the black-hole K3, with
$E_{197}$ as its fiber. Computing them with our own masters (AMFlow, as for $C_3$) tests three things:
- whether the vacuum's golden mode ($C_4\approx-\varphi C_3$) is carried by the K3 sectors or only by the total;
- whether $r_4=C_4+\varphi C_3=-0.00095694$ sits in the electron-line sectors (197's degree-10 block);
- the source $d_3=288C_4-C_3-53C_2-13/8$, sector by sector.

$C_5$ ($-3$ = photon critical hopping, $2/13$ = orbit-b, 5PM CY3) is then tested on top of it.

**C5 block scan (2026-10-05, `09_strong_yangmills_qed_precision/review_checks_2026-10-05/c5_cofactor_block_scan.sage`):**
applying the cofactor rule at $J^{11}$ to every Galois block at 167, 197, 263, 349, only the vacuum's orbit-b (the unique
degree-12 orbit) pencils out: $2/13$, $C_5=5.8906$, $-0.007\sigma$ vs Volkov; all lower-degree blocks give $5.7367$, all
higher-degree blocks diverge. The 13 is $Q_b(2)$ at 167, not $\operatorname{Tr}B_e^3$ [C]. Inputs still: $-3=-n_c$, $J\leftrightarrow$
magnetic insertion [I].

Finite-action sources completed 2026-10-05: all 39,741 C5 contact classes (`full_contact_C5/`) and all 1,943 C4 classes
(`full_contact_C4/`). **Open:** the bridge from these 14-site arrays to $d_4$ (photon leg $R=PM$, pole/Schur readout, mass
counterterms and continuum limit exist for the uniform lattice; window transport is not written), and the test
$\mathcal T_5=d_4+865C_4+53C_3+53C_2^2+\tfrac{39}{4}C_2-\tfrac{5667}{208}=0$.

The same gap holds one order down (2026-10-18). `full_contact_C4/` has 550 of 1,943 classes; at 0.8 s per class the rest is
cheap. $d_3$ is known only by inverting the known $C_4$. I found no receipt in `c4_c7_regulated/` that carries a
finite-action sum through the Pauli projection, continuum limit, counterterms and $d$ matching to $d_2$ or $C_3$ either
(search not exhaustive) [open]. That bridge, tested at $C_3$, is what an own-action $C_4$ needs. The resume of the C4 sum
needs `review_checks_2026-10-03/qed_open_line_sixth_order_contractions.py`, which is outside the sparse checkout.

## 4. Superseded — do not build on

- Ch9 §9.5.2's table assigning loop orders to particles (C3→tau, C4→muon, C5→vacuum): May 2026, `fresh_start/69`, jammed in
  2026-05-28 (`ad1ff114`); corrected in place 2026-10-05. Other `ad1ff114`-era §9.5 insertions are unchecked against this statement.

## 5. Working rules for this thread

Read THE_PICTURE and this file first. Attempt a route before concluding against it; negatives are your bug first. Search the
whole tree (`rg`) before building anything; reuse existing checkers. Report results plainly; lead with what is achieved.

Tool facts (2026-10-18, `vp_classes/STATUS.md`):
- AMFlow.cpp: pass `amf_options.ending_schemes = ["Tradition","Cutkosky","SingleMass"]` explicitly. The binary's default
  is `{Tradition}` only (`include/amflow/pipeline/amfsystem.hpp:103`, against its own docs). A single-mass vacuum boundary
  beyond the banana table then fails as "no Vacuum entry".
- macOS does not enforce `AMFLOW_KIRA_MEM_CAP_GB` (it becomes RLIMIT_AS). Fence AMFlow/Kira with `vp_classes/guard_run.py`
  on macOS, amflow-kit `memfence` on Linux.
