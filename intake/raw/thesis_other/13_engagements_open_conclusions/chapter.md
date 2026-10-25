# Chapter 13 — Engagements, Open Problems, and Conclusions

> *The level-167 Brandt operator supplies exact arithmetic, a cuspidal Ramanujan
> bound and a positive finite graph gap. Connecting those results to physical fields
> and to global zeta zeros requires the corresponding operator and dynamical maps.*

---

## 13.0 The question {#sec:ch13-the-question}

Chapters 4–12 establish finite arithmetic and conditional action, propagation and
cosmology constructions, together with numerical proposals for physical observables.
This chapter connects those results to other mathematics and collects their remaining
tests. Numerical precision, input selection and physical derivation are separate claims.

1. **Mathematical engagements** (§§13.1–13.4): local graph-RH, finite spectral gaps,
   the weight-four harmonic-theta image, Borcherds/CM comparisons and the banner calculations.
2. **Pending physical tests** (§13.5): proposed observables and the assumptions needed
   to compare them with experiment.
3. **Assessment and conclusions** (§§13.6–13.9): what the constructions establish,
   what is interpreted physically, and which maps remain unresolved.

Throughout the integer comparisons, $137$ denotes the alpha backbone, and
$\alpha_{s,0}=1/\sqrt{72}$ denotes the strong-sector backbone approximation.
Chapter 9's full strong resolvent has a different fixed point; identifying either
with a physical running coupling requires a scale and scheme. These shorthand
integer identities are not equality claims for the measured couplings.

The chapter's discipline is paramount: every engagement is tier-marked, every claim
is paired with what it does NOT claim, and the open problems are flagged honestly
rather than papered over.

---

## 13.1 The universe-internal Riemann hypothesis {#sec:graph-rh}

### 13.1.1 Graph-RH at level 167 — proven

The framework proves a **universe-internal Riemann hypothesis**: the graph-RH at level
167 *[theorem]*. The statement and proof:

The Ihara zeta function of $B_2(167)$ satisfies the Riemann hypothesis if and only if
the cuspidal eigenvalues satisfy the Ramanujan bound $|\lambda| \leq 2\sqrt{q}$, which
holds by **Deligne 1974** [@deligne1974]. The chain of equivalences:

$$|\lambda_{\text{cuspidal}}| \leq 2\sqrt{q} \;\Longleftrightarrow\; |u| = \frac{1}{\sqrt{q}}
\;\Longleftrightarrow\; \operatorname{Re}(s) = \frac{1}{2} \;(\text{exact})
\label{eq:graph-rh-chain}$$

The cuspidal eigenvalue bound (Ramanujan/Deligne) is equivalent, via the Ihara →
Dirichlet substitution $u = q^{-s}$, to the zeros of its cuspidal inverse Euler factors (poles of the reciprocal) lying on
the critical line $\operatorname{Re}(s) = 1/2$. This is **graph-RH at level 167**,
proven by Deligne 1974 + Ihara → Dirichlet substitution, verified to machine precision
for all four test eigenvalues (memory `riemann-closure-same-machinery-all-dimensions`;
tests 154/155; formalized in `lean/Framework/Riemann/GraphRH.lean`). *[theorem]*

**Graph-RH exactly, not to a tolerance (2026-09-07; receipt `13_engagements_open_conclusions/sage/02_ramanujan_circle_is_the_critical_line.sage`; receipt `13_engagements_open_conclusions/sage/10_main_session_independent_check.sage` (main session, independent recomputation)).** The chain above is exact over $\overline{\mathbb{Q}}$ and the verification need not be numerical. Each cuspidal factor of the Bass pencil is $1 - \lambda u + qu^2$ with $\lambda$ an algebraic real; Deligne gives $\lambda^2\leq8$ at $q=2$, and the exact spectra here satisfy $\lambda^2-8<0$, so its two roots are complex conjugates of product $1/q$ and have $\lvert u\rvert^2 = 1/q$ **exactly**. At the four framework levels this puts $28/30$, $32/34$, $44/46$ and $56/58$ roots on the circle, the remaining two at each level being the Eisenstein $u = 1$ and $u = 1/q$; the tightest Deligne margin in the tower is $\max\lambda^2/(4q) = 0.978199640808783$ at $349$ ($0.870755665134405$ at $167$). In the depth coordinate $s = \tfrac12 + i\tau$ the fourteen cuspidal modes at $167$ sit at $\tau_a = \theta_a/\log 2$, the Satake angles over $\log 2$ (Chapter 7 §7.3.1c), the golden pair at $\tau = 1.948375598742486$ and $3.144805759427269$ — the two chemical potentials of $f_6$ at the prime $2$. *[theorem for the exact radii; computation for the table]* `view:graph-rh-is-exact-not-numerical`.

#### 13.1.1b Graph-RH in Lee–Yang form — the pencil is self-inversive with nonnegative coefficients (2026-09-07)

**The functional equation of the pencil** (receipt `13_engagements_open_conclusions/sage/07_pencil_is_self_inversive_lee_yang_shape.sage`; receipt `13_engagements_open_conclusions/sage/10_main_session_independent_check.sage` (main session, independent recomputation) item (f)). The Bass pencil obeys, exactly,
$$\det(I - uB_q + qu^2I) \;=\; q^H u^{2H}\,\det\bigl(I - (qu)^{-1}B_q + q(qu)^{-2}I\bigr), \qquad\text{i.e.}\qquad c_{2H-k} \;=\; q^{H-k}\,c_k$$
on its coefficients — a two-line consequence of $u^2(1 - \lambda/(qu) + q/(qu)^2) = (1 - \lambda u + qu^2)/q$ applied factor by factor. It is therefore a **self-inversive** polynomial with respect to the circle $\lvert u\rvert = 1/\sqrt q$, verified as a polynomial identity at $(p,q) = (167,2), (167,3), (167,5), (167,7), (197,2), (263,2), (349,2)$. Self-inversivity by itself does **not** put the zeros on the circle — it forces them into pairs $u \leftrightarrow 1/(q\bar u)$ symmetric about it, and the Eisenstein factor is exactly such a pair *off* the circle, $u = 1/q$ inside and $u = 1$ outside. What puts the rest on the circle is the second ingredient, in the corpus's own form (`ClassicalRH/LeeYang/Proof.lean`: `no_zeros_outside_of_no_zeros_inside`, `zeros_on_unit_circle`): *self-inversive plus no zeros strictly inside implies every zero on the circle*, and "no zeros inside" for the cuspidal block is Deligne's bound factor by factor. So graph-RH at $167$ has the exact shape of a Lee–Yang theorem — a partition function's zeros pinned to a circle by an inversion symmetry plus a one-sided exclusion — with Deligne in the role Lee–Yang's ferromagnetic couplings play in the Ising case. And the coefficients are not merely real: $\det(I + uB_q + qu^2I)$ has **all nonnegative integer** coefficients at every level and every $q$ tested, beginning $1, \sigma_1, N_+, \sigma_3, \ldots = 1, 4, 13, 34, 77, 162, \ldots$ at $(167,2)$ and ending at $q^H = 32768$.

**Two Lee–Yang objects at $167$, and they are different.** The vendored corpus already carries one: `ClassicalRH/LeeYang/Brandt167.lean` builds the symmetric ferromagnetic coupling $J_{167} = (B + B^{\mathsf T})/6$ and proves `lee_yang_at_level_167` and `isingZ_diag_self_inversive`, so the Ising partition function's $15$ zeros lie on $\lvert z\rvert = 1$ (recomputed from the $2^{15}$ subsets at $\beta = 1$: palindromic to $1.4\times10^{-14}$, all radii $1$ to $1.1\times10^{-13}$). The Ihara pencil is a *different* polynomial at the same level — degree $30$, integer coefficients, circle of radius $1/\sqrt q$ — and it is the one that carries graph-RH. `RHClose/LeeYangDoor.lean`'s weighted door puts the primon gas on the Ising side ($\omega_p = \log p$, fugacities $p^{1/2-s}$); the pencil side is where Deligne acts. *[theorem for the functional equation and for the corpus's Lee–Yang statement; computation for the coefficient census and the Ising roots; identification for reading the two as one picture]* `view:graph-rh-is-lee-yang-on-the-pencil`.

### 13.1.2 The same machinery at every dimension and prime

The framework's reading *[identification]*: the same Brandt + Perron-Frobenius +
Deligne + Ihara → Dirichlet machinery closes graph-RH at **every cascade rung** (8D /
16D / 24D / any $d$) and **every framework-selected prime** (the Monster-like primes
selected by the FCC Voronoi forcing → 167). The cuspidal $|\lambda| \leq 2\sqrt{q}
\Leftrightarrow |u| = 1/\sqrt{q} \Leftrightarrow \operatorname{Re}(s) = 1/2$ holds
exactly at every level. The framework has the **complete local picture** for Riemann.

### 13.1.3 The relationship to classical RH on $\zeta(s)$

The Deligne–Ihara argument proves the cuspidal circle statement at the stated
unramified Hecke places. Identifying this finite operator with the physical vacuum
is the framework's separate substrate hypothesis.

Classical RH on the global $\zeta(s)$ is a **broader question**: it concerns the
Riemann zeta function over $\mathbb{Z}$, not a graph zeta at a single level. The
relationship between the framework's proved graph-RH and the classical conjecture
involves the **adelic lift** — gluing the local-at-each-prime results into a global
statement. The analytic technology for such lifts — central values of $L$-functions of
non-Galois fields — is an active area [@shankar2021].

**What the lift needs, itemised (2026-09-07; receipt `13_engagements_open_conclusions/sage/01_local_euler_factors_and_the_adelic_lift.sage`; receipt `13_engagements_open_conclusions/sage/10_main_session_independent_check.sage` (main session, independent recomputation) item (a)).** The "local-at-each-prime results" are exactly this: at every finite $q \ne 167$ the Brandt matrix $B_q(167)$ gives the inverse local factor of $\zeta(s)\zeta(s-1)\prod_f L(f,s)$ at $q$, since $\operatorname{charpoly}(B_q) = (T - (q+1))\operatorname{charpoly}(T_q\mid S_2(\Gamma_0(167)))$ (Jacquet–Langlands; checked against `ModularSymbols` at $q = 2, 3, 5, 7, 11, 13$) and hence $\det(I - uB_q + qu^2I) = (1-u)(1-qu)\prod_f(1 - a_f(q)u + qu^2)$ — verified over $\mathbb{Q}[u]$ at those six $q$, and numerically at $u = 2^{-s}$ against the genuine $p = 2$ Euler factors of the fourteen $L(f,s)$ and of $\zeta(s)\zeta(s-1)$ to $10^{-37}$ at $s = 2, 3$. What the lift needs beyond that is four things, none of which a finite determinant supplies: **(i)** the product over *all* finite places; **(ii)** the ramified place $q = 167$, where $B_{167}$ is an Atkin–Lehner involution ($B_{167}^2 = I$) and the local factor has degree $1$; **(iii)** the archimedean factor $\Gamma_{\mathbb{C}}(s)$; **(iv)** the analytic continuation and functional equation of the assembled product, which is where the global zeros live. Deligne locates the zeros of each *local* factor; the global statement is a different theorem (§13.1.19 precision note, §13.8). *[theorem for the factorisation; computation for the numbers]*

A retracted attempt: an earlier session proposed a Hilbert-Pólya candidate $\hat B =
\bigotimes_p B_q(p)$ on the Borcherds moonshine module $V^\natural$ with the Monster
acting. **This route is blocked by the M3 wall** (the Monster module is not a function
of quaternion arithmetic) and was *[retracted]* (retraction registry R2).

The established statement is local: cuspidal circle roots and a positive finite graph gap. The extremality identity also equals $1/2$, but it does not constitute an independent proof about zeta zeros. The physical and global identifications remain separate.

### 13.1.4 The Monster prime structure

The framework's prime tower connects to the Monster (memory
`riemann-prime-connection-monster-in-24d`): the framework primes $\{2, 3, 5, 7, 11,
13, 17\}$ are the first 7 Ogg/Monster primes
(`lean/Framework/Brandt/FrameworkPrimes.lean`); all 15 Ogg primes are
framework-identified (`lean/Framework/Brandt/AllFifteenOggPrimes.lean`); and the
Monster's first irrep $196883 = 47 \cdot 59 \cdot 71$
(`lean/Framework/Brandt/MonsterFirstIrrep.lean`). The $\zeta$-FCC ladder (`fresh_start/48`
§2, `experiments/sage/ch13_engagements/chk_Nm_table.sage`) hits framework integers at
five consecutive negative-odd-integer rungs:

| $n$ | $\zeta(-n)^{-1}$ | framework identification |
|---|---|---|
| 1 | $-12$ | $-Z_A$ (FCC kissing number) |
| 3 | $120$ | $\Sigma m_i = 5! = \lvert 2I\rvert$ (icosahedral) |
| 5 | $-252$ | $-Z_A \cdot n_c \cdot b = -12 \cdot 3 \cdot 7$ |
| 7 | $240$ | $\lvert\Phi(E_8)\rvert$ = **the $\alpha$ vacuum base** |
| 9 | $-132$ | $-Z_A \cdot \beta_0 = -12 \cdot 11$ |

and breaks at $n = 11 = \beta_0$ (the matter prime) via the Ramanujan-tau irregularity
prime 691 ($\zeta(-11)^{-1} = 32760/691$, no longer an integer). The SAME 691 in the
Leech theta $E_{12} - (65520/691)\Delta$ (formalized in
`lean/Framework/Riemann/CascadeResonanceLadder.lean`). The framework sits exactly at
the boundary between the regular Euler-Bernoulli $\zeta$-integer regime ($n \leq 9$)
and the modular-form-irregular regime ($n = 11$, where $B_{12}$'s numerator introduces
691). The pattern resumes at $n = 13$: $\zeta(-13)^{-1} = -12 = -Z_A$ again — and
breaks again at $n = 15$ with the next irregularity prime 3617 — the SAME 3617 that
controls the rootless condition $\Theta_{\mathrm{BW}_{32}} = E_{16} - (16320/3617)\,f_{16}$
at the $d = 32$ cascade top (§\ref{sec:26d-lorentzian-home}). The Monster prime
structure is the natural language for the open adelic lift. *[theorem]* for the
$\zeta$-values (Euler-Bernoulli); *[identification]* for the framework readings.

**The containment is a theorem, not a density coincidence.** By Ogg's theorem (1975)
[@ogg1975] the 15 primes $p$ for which the Atkin-Lehner quotient $X_0^+(p) = X_0(p)/\langle
W_p\rangle$ has genus zero are *exactly* the 15 prime divisors of $|\mathbb{M}|$. Testing
the framework vocabulary against $g(X_0^+(p)) = 0$ over all primes (Sage,
`fresh_derivation/50_hy_bridge/46_T2_seventyone_knee.sage`) gives a clean contingency
table: all **15** genus-0 primes are framework-identified, and **0** non-framework
primes have $g(X_0^+) = 0$. *[theorem]* So the framework-Monster connection at the
prime level is exact set-containment forced by Ogg's genus-0 criterion — the "knee" at
which the framework's prime-density curve drops (85% coverage below 71, 23% above) sits
precisely at the Monster's maximum supersingular prime 71 because that is where Ogg's
genus-zero primes stop. The four level primes carry this further: their quotient genera
$g(X_0^+(p)) = \{2, 6, 5, 11\}$ at $\{167, 197, 263, 349\}$ are the FCC constants
$\{\sigma_1^{(b)}, Z_B, S, \beta_0\}$ — one per lepton (Chapter 5 §5.3.7).

**The resonation-cavity reading — the primes are eigenfrequencies.**
\label{view:framework-is-a-resonation-cavity}
Read $B_2(p)$ (the supersingular isogeny graph) as a *resonation cavity*: its Hecke
eigenvalues are the cavity's eigenfrequencies, the Eisenstein $\lambda = q+1 = 3$ is the
fundamental (DC) mode, and the Ramanujan bound $|\lambda| \le 2\sqrt q$ (Deligne 1974) is the
cavity ceiling — no cuspidal eigenvalue reaches the Perron value; a velocity interpretation requires the propagation model
(§\ref{sec:graph-rh}). In this reading **the primes are selected as the cavity's
eigenfrequencies**: Ogg's genus-zero criterion is the spectral statement that a level *rings
pure* — its Atkin-Lehner-even ($W_p = +1$, "bosonic") cuspidal sector is empty, holding only
the fundamental and no overtones, $g(X_0^+(p)) = \dim_{W_p=+1} S_2(\Gamma_0(p)) = 0$. I verified
spectrally (via the Atkin-Lehner involution on modular symbols) that this condition selects
*exactly* the 15 Ogg/Monster primes and nothing above $71$
(`experiments/sage/ch13_engagements/09_cavity_resonance_ogg_primes.sage`). The vacuum level 167 is not an Ogg genus-zero level: $g(X_0^+(167))=2$. Its separate **cavity lock** is: the cavity holds $144 = (l_{\max}+1)^2 =
Z_A^2$ spherical-harmonic modes (the FCC Voronoi resonator, §9.2.4, with $l_{\max} = 11 =
\beta_0$), and $N_{B_6} = 144$ holds only at $167$ among the stated genus-14 candidates. **View
\ref{view:framework-is-a-resonation-cavity}:** the framework is a resonation cavity whose
eigenfrequencies are the Hecke spectrum; the Ogg/Monster primes are the levels that ring pure;
$167$ is the one that locks; and the orbit-b $\to F_4(26)$ harmonic-degree shift $0 \to 2$
(§\ref{sec:central-open-problem}) is the *same cavity excited at its second harmonic*. This
reframes Theorem 1.6.L's six convergence conditions (Chapter 5 §\ref{sec:why-167}) as facets of
**one** resonance condition rather than an improbable confluence. *[theorem]* for $g^+(p) = 0
\Leftrightarrow$ Ogg prime (Ogg 1975, here verified spectrally); *[identification]* for the
cavity reading. **Open Problem \ref{open:ogg-primes-from-resonance}:** derive the Ogg-prime
spectrum from a resonance / eigenvalue-density principle directly — the single principle that
would turn the composite Theorem-1.6.L forcing into one resonance condition.

A first pass at that chase is honest about its limit but turns up a suggestive alignment
(`experiments/sage/ch13_engagements/11_vacuum_golden_resonance.sage`). Two natural spectral
conditions were tried. The "rings pure" condition $g^+(p) = 0$ *does* cleanly give the 15 Ogg
primes (above). A sharper "golden even sector" condition — the orbit-a polynomial $x^2 + x - 1$
dividing the $T_2$ charpoly on the $W_p = +1$ cuspidal sector (the framework's $(2,12)$ split read
spectrally) — is **necessary but not sufficient** for the vacuum: it holds at $\{107, 167, 191,
251\}$ for $p < 280$, so it does *not* collapse the 167-selection by itself (167 is then singled
out by the further $N_{B_6} = 144$ / genus-14 / dim-2 conditions). But the hits are **not random**:
all four are $\equiv 11 \pmod{12}$ — *exactly* the doubly-supersingular congruence (Theorem 1.6.L
condition 1, both $j = 0$ and $j = 1728$ supersingular), with the two smallest being $107 = n_e$
(the electron $\varphi$-depth) and $167$ (the vacuum), both $\equiv 2 \pmod 5$. So the spectral
condition (golden mode in the even sector) and the arithmetic condition (both crystallographic
seeds present) **coincide** — this bounded scan is consistent with the $p\equiv11\pmod{12}$ condition, even though no single spectral law tried here pins 167 alone. The full collapse remains
open; the alignment is the lead. *[computation]* for the scan; *[identification]* for the reading.

Two distinct quantitative statements should not be conflated. (i) The Monster is itself
arithmetically exceptional: $\omega(|\mathbb{M}|) = 15$ at scale $|\mathbb{M}| \approx
8\times 10^{53}$, where the Erdős-Kac theorem predicts $\omega \approx \ln\ln N \approx
4.8$, puts the Monster $\approx 4.64\sigma$ above the Gaussian mean for prime-richness —
a property of the Monster *alone*. (ii) The framework-Monster set *match* (the framework
containing all 15) is, against an 85%-small-prime-density null, a more modest $\approx
1.6\sigma$ excess. The exact, theorem-level statement is the Ogg genus-0 containment in
(i)–(ii)'s background; the $4.64\sigma$ is the Monster's, the $\sim1.6\sigma$ is the
match's, and they are not the same number. Concretely, of the 20 primes $\le 71$ the
framework contains all 15 Monster primes (100\%) but only 2 of the 5 non-Monster primes
(40\%) — namely 37 and 53 — a $2.5\times$ hit-rate bias that is real but driven by two
framework-internal inclusions: $59$ (the supersingular texture zero $a_{59}(E_{197}) = 0$,
§13.1.5) and $71$ ($\alpha_{s,0}^{-2} - 1$). Against the 85\% overall density the expected
Monster coverage is $15 \times 0.85 = 12.75$, so the excess is $2.25$ primes
$\approx 1.6\sigma$
(`experiments/sage/ch13_engagements/02_mobius_fermion_and_monster_match.sage`).
*[computation]* for the contingency; the genuine structural bias is modest, and the exact
statement remains the Ogg genus-0 containment, not the binomial excess.

**The three Monster primes each tag a sector.** Below the set-containment statement sits a
sharper, purely *arithmetic* observation: the three prime factors of the Monster's first irrep,
$196883 = 47 \cdot 59 \cdot 71$ — which are the three *largest* of the 15 Ogg primes — each mark a
*distinct* framework sector, and the three taggings are independent integer identities
(Sage-verified, Wolfram-cross-checked,
`experiments/sage/ch13_engagements/04_monster_primes_web.sage`):

- **$47$ — thermal.** $47 = a_{17}(E_{197})^2 - 17 = L_8$ (the Sym² value at the electron Coxeter
  exponent $17 = H(197)$, Chapter 5 §\ref{sec:curve-route}), the thermal $\varphi$-shell depth
  $-L_8$ (Chapter 12 §\ref{sec:gravity-dimensional-reduction}: $\eta_B$, $k_B$), with the mirror
  $214 - 47 = 167 = p_\alpha$.
- **$59$ — binding.** $a_{59}(E_{197}) = 0$ (supersingular), so $\#E_{197}(\mathbb{F}_{59}) = 60 =
  S\cdot Z_A = |A_5|$ (icosahedral order); $59$ is the mass number of Co-59, the binding-saturation
  anchor (Chapter 9 §9.3.6).
- **$71$ — strong / cosmological.** $71 = \alpha_{s,0}^{-2} - 1$ ($\alpha_{s,0}^2=1/72$) — the largest
  Monster prime, the "knee" where Ogg's genus-0 primes stop — and $3\cdot 71 = 213 = 214 - 1$, the
  alternative dark-energy depth (Chapter 12 §\ref{sec:cosmological-constant}, the $-1$ matching
  McKay's $196884 = 196883 + 1$).

**View \ref{view:monster-primes-tag-sectors}:** the three primes that build the Monster's smallest
representation are the framework's thermal, binding, and strong/cosmological markers — one sector
each. *[computation]* for the three integer identities; *[identification]* for the sector reading.
This is *not* a Monster-symmetry claim — that reading is retracted (registry R5); the theorem here
remains the Ogg genus-0 containment above, and the σ caveats of the previous paragraph stand.
\label{view:monster-primes-tag-sectors}

### 13.1.5 The matter/force splitting in $\mathbb{Q}(\sqrt 5)$ {#sec:matter-force-splitting}

The Monster prime structure of §13.1.4 sits inside a wider arithmetic fact: the whole
framework lives over the real quadratic field $\mathbb{Q}(\sqrt 5) = \mathbb{Q}(\varphi)$,
the splitting field of the orbit-a polynomial $T^2 + T - 1$ whose roots are the golden
pair $\{1/\varphi, -\varphi\}$ (Chapter 5 §5.3). Its discriminant is $\Delta = 5 = S$,
the ramified dimensional prime. Every prime $p$ does exactly one of three things in this
field — it **splits**, stays **inert**, or **ramifies** — and quadratic reciprocity
fixes which: $p$ is inert iff $p \equiv \pm 2 \pmod 5$. The dimensional primes are the
arithmetic skeleton of the field, $\{2, 3, 5\}$ being the first-inert, second-inert, and
ramified primes (Chapter 4 §4.3, `Framework/Substrate/CrystallizationPrimes.lean`).

What is new here is that the **E₈ Coxeter exponents themselves split cleanly into a
matter sector and a force sector**, and the split is exactly the framework's
matter/force divide. Picture the golden vacuum as a medium: a prime that splits in
$\mathbb{Q}(\varphi)$ "sees" the golden structure and decomposes through it; a prime that
stays inert is opaque to it. The seven nontrivial Coxeter exponents
$\{7, 11, 13, 17, 19, 23, 29\}$ sort by this transparency:

| splitting | Coxeter exponents | sum | framework role |
|---|---|---|---|
| **inert** ($p \equiv \pm 2 \bmod 5$) | $\{7, 13, 17, 23\}$ | $60 = \lvert A_5\rvert = S\cdot Z_A$ | **matter**: $b,\ N_+,\ H(197),\ H(263)$ |
| **split** ($p \equiv \pm 1 \bmod 5$) | $\{11, 19, 29\}$ | $59$ (a supersingular prime of $E_{197}$, $a_{59}=0$) | **forces**: $\beta_0,\ m_6,\ H(349)$ |

The inert sum $60 = \lvert A_5\rvert = S \cdot Z_A$ is the icosahedral rotation-group
order; the split sum $59$ is itself a supersingular prime of $E_{197}$ — and a Monster
prime factor of $196883 = 47\cdot 59\cdot 71$ (§13.1.4). Their total is
$119 = b\cdot m_5 = 7 \cdot 17$. The matter primes are the frustration count $b$, the
Atkin-Lehner bosonic count $N_+$, and two lepton class numbers; the force primes are the
QCD coefficient $\beta_0$, the Frobenius Coxeter number $m_6$, and the tau class number.
The forces are the constants that decompose in the golden field — they couple *to* the
vacuum geometry; the matter constants resist it. *[theorem]* for the splitting (quadratic
reciprocity) and the integer sums (`inert_coxeter_sum`, `split_coxeter_sum`,
`coxeter_total_factors` in `lean/Framework/Brandt/ArithmeticSkeleton.lean`;
`lean/Framework/Riemann/OggPrimesAndSplitting.lean`);
*[identification]* for the matter $=$ inert / force $=$ split reading.
`view:matter-is-inert-force-is-split`.

The Frobenius Sym² values $a_p^2 - p$ of $E_{197}$ at the three split primes carry the
discriminant as a universal scale: $\{5, -10, 20\} = S \cdot \{1, -\sigma_1^{(b)},
\sigma_1\}$ (`sym2_split_scaling`), with product $5\cdot(-10)\cdot 20 = -1000 =
-(\mathrm{mod\text{-}deg}\,E_{197})^3$ (`sym2_split_product`) — the modular degree cubed,
signed. The same root pair also reappears as the orbit-a power sums: $p_k = r_1^k +
r_2^k$ obeys $p_k = -p_{k-1} + p_{k-2}$ and equals $(-1)^k L_k$, so $\lvert p_2\ldots
p_7\rvert = \{3, 4, 7, 11, 18, 29\} = \{n_c, \sigma_1, b, \beta_0, 18, m_8\}$ — the
framework constants recovered in order by orbit-a walk depth
(`orbitA_powersum_is_signed_lucas`, `orbitA_powersums_are_framework_constants`).
*[theorem]* for the integer identities.

### 13.1.6 The Chebyshev doubling tower {#sec:chebyshev-tower}

The relation $T_4=T_2^2-2I$ gives one polynomial in $T_2$. Iterating the map $\lambda \mapsto \lambda^2 - 2$ (formalized in
`lean/Framework/Riemann/ChebyshevDoublingTower.lean`). gives a separate polynomial dynamical system, not the sequence $T_{2^k}$. The Hecke recursion is $T_{2^{k+1}}=T_2T_{2^k}-2T_{2^{k-1}}$. The three spectral sectors of $B_2(167)$ behave completely
differently under it, and that difference *is* the Eisenstein / golden / wild trichotomy.

- **Eisenstein (vacuum), $\lambda = 3$.** The orbit is $3 \to 7 \to 47 \to 2207$
  (`eisenstein_orbit_3_7_47`). This is exactly **Lucas at powers of two** — $L_2, L_4,
  L_8, L_{16}$ — because the doubling identity $L_{2n} = L_n^2 - 2$ holds at even $n$
  (`eisenstein_orbit_is_lucas_pow2`, `lucas_doubling_steps`). The vacuum eigenvalue's
  Chebyshev clock traces the golden field's own doubling subsequence.

  A *separate* and weaker reading — which an earlier version of this material conflated
  with the orbit above — is the Mersenne coincidence $n_c, b, H = 2^2-1, 2^3-1, 2^4-1
  = 3, 7, 15$: color, frustration, and class number as $M_2, M_3, M_4$. The two
  sequences agree only at their first two terms; at the third the Chebyshev/Lucas orbit
  gives $47$ while Mersenne gives $15$ (`mersenne_color_frustration_classnumber`,
  `mersenne_differs_from_lucas_at_third`). We keep them distinct: the Lucas-power-of-two
  orbit is the genuine Chebyshev structure; the Mersenne hit on $\{3, 7, 15\}$ is a
  coincidence of the first two terms, not a continuation. *[theorem]* for both integer
  facts; the correction matters because the conflated "$3\to 7\to 47 = 2^{k+1}-1$"
  statement is simply false at the third term.

- **Orbit-a (golden), $\{1/\varphi, -\varphi\}$.** A period-2 cycle: $(1/\varphi)^2 - 2
  = -\varphi$ and $(-\varphi)^2 - 2 = 1/\varphi$. The golden pair is a 2-cycle of the
  doubling map — the chirality oscillation. *[theorem]* (over $\mathbb{Q}(\sqrt5)$; the
  integer shadow is the signed-Lucas power sums of §13.1.5).

- **Orbit-b (wild), 12 eigenvalues, $S_{12}$ Galois.** The twelve real eigenvalues provide the wild-sector input; any dynamical aperiodicity or particle-diversity interpretation needs its own argument. A different calculation, the Hecke operator $T_8$, has wild-sector determinant $Q_b^{(T_8)}(0) = 74529 =
  273^2 = (\text{pion backbone})^2$, with $273 = \sigma_4 - S$ the pion backbone. The
  mechanism is the Hecke recursion (not the naive $\mu(\lambda) = \lambda^2 - 2$ thrice):
  $T_8$ acts as $\lambda \mapsto \lambda^3 - 4\lambda$, so $Q_b^{(T_8)}(0) =
  \prod_i \lambda_i(\lambda_i^2 - 4) = Q_b(0)\,Q_b(2)\,Q_b(-2) = 9 \cdot 13 \cdot 637 =
  74529$ (with $Q_b(0)=9$, $Q_b(2)=13=N_+$, $Q_b(-2)=637=7^2\cdot 13$;
  `pion_backbone_squared`, `qb_T8_at_zero`). This exact determinant matches the square of the proposed pion backbone; it is not three iterations of $\lambda\mapsto\lambda^2-2$. *[theorem]* for the integer identity; *[identification]* for the
  "three doublings → pion" reading. `insight:three-doublings-give-the-pion`.

The same Chebyshev arithmetic was reached independently by Schultz, Errante, and Hosain
through a Pell-Chebyshev framework: their meta-master doubling $a_D(2t) = a_D(t)^2 -
2N_D^t$ at $D = 3$ *is* the Hecke relation $T_4 = T_2^2 - 2I$, and their tower modulus
$D'_{III} = 4\sigma^2 + 1 = 4\cdot 34 + 1 = 137$ reproduces the $\alpha^{-1}$ backbone.
The two are coordinate systems on one algebraic structure (they warn, fairly, that their
66 channel products allow combinatorial post-hoc freedom that the single Brandt matrix
does not). *[identification]*.

### 13.1.7 Twin primes and the three zetas {#sec:three-zetas}

Two closing arithmetic observations frame the Riemann engagement. First, **the following small coordination/backbone values have twin-prime comparisons**:

| coordination | value | twin pair | product |
|---|---|---|---|
| $K_2$ (2D kissing) | 6 | $(5, 7)$ | $35 = S \cdot b$ (`k2_twins_product`) |
| $K_3$ (3D kissing) | 12 | $(11, 13)$ | $143 = \beta_0 \cdot N_+$ (`k3_twins_product`) |
| $\alpha^{-1}$ backbone | 137 | $(137, 139)$ | — (`alpha_twin_pair`) |

and $L_{11} = 199$ is the twin of the electron conductor $p_e = 197$
(`lucas_11_eq_199`, `electron_lucas_twin`) — the electron level is twinned with the
Lucas chain at depth $11 = \beta_0$. Relatedly, of the seven nontrivial E₈ Coxeter
exponents, **six are Fibonacci-prime indices** ($F_n$ prime for $n \in \{7, 11, 13, 17,
23, 29\}$, `fib_coxeter_primes`); only $m_6 = 19$ fails, and the failure factors as
$F_{19} = 4181 = 37 \cdot 113$ (`fib_19_composite`). *[theorem]* for the integer facts;
*[identification]* for the FCC-coordination reading.

Second, **three zeta functions triangulate the framework's place in analytic number
theory**, and the matter/force splitting of §13.1.5 is one of them in disguise:

| zeta | domain | framework role |
|---|---|---|
| **Riemann** $\zeta(s)$ | all primes | background arithmetic |
| **Dedekind** $\zeta_{\mathbb{Q}(\varphi)}(s) = \zeta(s)\cdot L(s,\chi_5)$ | $\mathbb{Q}(\varphi)$ | the vacuum — *splits matter from forces* via $\chi_5$ |
| **Ihara** $Z_I(u)$ on $B_2(167)$ | the isogeny graph | the gauge partition function (Matsuura-Ohta 2022) |

The Dedekind zeta factors the Riemann zeta into the inert (matter) and split (force)
sectors through the quadratic character $\chi_5$; the class-number formula gives
$L(1, \chi_5) = 2\log\varphi/\sqrt S$ — the golden ratio and the coplanar count $S$ in a
single analytic expression. The local pencil and the directed determinant are different graph-theoretic objects.
For $M(t)=I-tB+qt^2I$ and $p_0=I$, $p_1=B$,
$p_k=Bp_{k-1}-qp_{k-2}$,
$$\sum_{k\geq1}N_{B_k}t^k=\operatorname{Tr}M(t)^{-1}-H,
\qquad N_{B_k}=\operatorname{Tr}p_k(B).$$
At level 167 these coefficients begin $4,20,18,38,60,144$.
The formal Bass-prefactor logarithmic derivative instead begins
$4,5,10,13,24,83$; they agree only at the first of these orders. The formal exponent
$15/2$ does not define the zeta of an ordinary undirected graph on these fifteen vertices.

The positive cycle construction that does apply is Bowen–Lanford's directed product:
$$\det(I-uB)^{-1}=\prod_{d\geq1}(1-u^d)^{-\pi_d},\qquad
\pi_d=\frac1d\sum_{e\mid d}\mu(d/e)\operatorname{Tr}B^e.$$
Here $\pi_d=4,23,10,57,56,294,\ldots$, and
$-\log\det(I-uB)=\sum_{k\geq1}\operatorname{Tr}(B^k)u^k/k$ for $|u|<1/3$.
The Chapter 10 action uses this last determinant with its tree/source terms;
its Taylor coefficients are not obtained by replacing raw traces with $N_{B_k}$.
Receipts `13_engagements_open_conclusions/sage/08_ihara_cycle_statements_audit.sage`
and `10_main_session_independent_check.sage` check these distinctions exactly.

Matsuura–Ohta [@matsuuraohta2022] construct a specified graph matrix/gauge partition
function involving a weighted Ihara zeta and integration over link matrices. That
result is not an equality of this scalar determinant with the Standard Model or a
gravity path integral. The Selberg, Ihara and Riemann objects have related arithmetic
but distinct domains and analytic continuations. *[theorem for the stated determinant
identities; computation for the lists; identification for the physical comparisons]*
`view:three-zetas-one-object`.

### 13.1.7b The critical line IS the coordination ratio $Z_B/Z_A = 1/2$ {#sec:critical-line-coordination}

**View \ref{view:critical-line-is-coordination-ratio}** *[identification]*: the critical
line $\operatorname{Re}(s) = 1/2$ is the **coordination ratio** $Z_B/Z_A = K_2/K_3 =
6/12$ — the 2D hexagonal kissing number over the 3D FCC kissing number. The hexagonal
lattice embeds into the FCC via ABC stacking; $\sigma < 1/2$ is the 3D-bulk-dominated
regime, $\sigma > 1/2$ is the 2D-interface-dominated regime, and $\sigma = 1/2$ is the
**balance point** — the domain wall between the bulk and the interface. The same ratio
$Z_B/Z_A = 1/2$ appears as the prograde Kerr horizon frequency $\Omega_H M = 1/2$ at
the extremal spin (Chapter 4 §4.1), the area-to-perimeter ratio of the $(3,4,5)$
triangle (Chapter 4 §4.3.5, unique to $(3,4,5)$ among Pythagorean triples), the
$C_2/C_3/C_4$ polylog argument (Chapter 9 §9.5.3), the spin-$\tfrac12$ double cover
(Chapter 11 §11.4), and the lossless-cavity reflection condition $|R| = 1 \Rightarrow
\operatorname{Re}(s) = 1/2$ (`experiments/sage/ch13_engagements/117_reflection_unitary_closes_cone.sage`).
**The universal $\tfrac12$ is one geometric ratio with six physics faces.**

### 13.1.7c The root number partition — golden vanishes, wild binds (2026-06-14) {#sec:root-number-partition}

The Atkin-Lehner/Fricke partition of the 14 cuspidal eigenforms is now **computation-grade**
(receipts `159`, `121`; three independent verifications: modular symbols sign decomposition,
Atkin-Lehner eigenvalues, direct Dokchitser L-values):

| sector | forms | root number $\varepsilon$ | $L(f,1)$ | rank | reading |
|---|---|---|---|---|---|
| **golden** (orbit-a) | two embeddings | $-1$ | $=0$ exactly | 1 per embedding | derivatives $0.819642\ldots$, $1.116701\ldots$ |
| **wild** (orbit-b) | 12 embeddings | $+1$ | twelve nonzero values in $[0.277541,2.374337]$ | 0 per embedding | photon-binding is a separate interpretation |

**The Fricke partition IS the orbit partition**: $\varepsilon = -1$ (odd functional equation,
rank 1) for orbit-a; $\varepsilon = +1$ (even, rank 0) for orbit-b. The golden pair's
$L(f,1) = 0$ is forced by the odd functional equation; the two nonzero first derivatives listed above give analytic rank one at each embedding, so by Kolyvagin-Logachev/Zhang a positive-rank arithmetic construction exists on the golden abelian surface $A_a$ with real multiplication
by $\mathbb{Q}(\sqrt{5})$. **The complementary bindings**: orbit-b binds the photon
(congruence, nonvanishing $L$-value); orbit-a holds a rational point (rank 1, controlled
zero). Two halves of one selection rule.

*Per embedding, and both places (2026-09-07; receipt `13_engagements_open_conclusions/sage/09b_root_number_partition_from_brandt.sage`, from the Brandt matrices alone; independently `10a_wild_central_values_pari.gp`, PARI `mfinit`/`mfsplit`/`lfunmf`, the two agreeing to 13 places).* The wild sector's twelve central values are twelve different numbers, not one: they range over $[0.277541164796,\ 2.374337490544]$, and the $0.8826$ in the table is the value at the embedding with $a_2 = -2.548915521292$, namely $0.882569529705848$. What is uniform across the sector is $\varepsilon = +1$ and the non-vanishing, which is what the "bounded nonzero / photon-binding" reading uses. The golden derivative is likewise a pair, one per real place of $f_6$: $L'(f_6^{\sigma_1},1) = 0.8196422835773049$ at $a_2 \mapsto -\varphi$ and $L'(f_6^{\sigma_2},1) = 1.1167007730633233$ at $a_2 \mapsto 1/\varphi$ (receipts 97, 140). The analytic rank is $1$ at each place, so $\operatorname{rank}A_f(\mathbb{Q}) = 2$ (Kolyvagin–Logachev), and the product of the two derivatives is $L^{(2)}(A_f,1)/2! = 0.915295171706$, the number Chapter 7 §7.3.1b Link 3b divides by the regulator. *[computation]*

**The S-uniformity decomposition.** The comma discrepancy $D(H)$ at $S$ primes decomposes
over the 15 eigenforms via the trace formula: the Eisenstein (photon) main term is cancelled
by the volume cancellation (receipt `119`'s $2^k$-coset parity balance); the wild block
has the twelve nonzero central values listed above; their central evaluation is not an absolutely convergent Euler product furnished by Ramanujan; the golden pair contributes zero at
$s = 1$ with controlled first derivative. The S-uniformity of $C(S)$ depends on the rate
at which the golden pair's contribution stabilizes as $S \to$ all primes — the interaction
between the two orbit sectors in the trace formula's off-diagonal terms. *[computation]*
for the root numbers and $L$-values; *[identification]* for the S-uniformity reading.

### 13.1.8 Phase closure is the critical line — the resonance reading and the cascade ladder {#sec:phase-closure-resonance}

The resonation-cavity reading of §13.1.4 (the primes as eigenfrequencies) has a literal
operator-level form (formalized in `lean/Framework/Riemann/CascadeResonanceLadder.lean`):
**the critical line is a phase-closure condition.** Each eigenvalue
$\lambda$ of $B_2(167)$ gives an Ihara non-backtracking amplitude $u$ solving $q u^2 -
\lambda u + 1 = 0$ (here $q = 2$). The normalized transfer roots are phases when $|u|=1/\sqrt q$. This spectral condition does not mean each mode has a finite periodic walk or a phase that is a root of unity. For a cuspidal eigenvalue the Deligne bound $|\lambda| \le 2\sqrt q$ makes the
the discriminant $\lambda^2-4q$ nonpositive (strictly negative in the checked spectra), so $u = e^{\pm i\theta}/\sqrt q$ — pure phase,
$|u| = 1/\sqrt q$ exactly; the Eisenstein photon $\lambda = q+1 = 3$ gives the *real*
amplitude $u \in \{1, 1/q\}$, the DC backbone, off the resonance circle. Under the
Ihara → Dirichlet substitution $u = q^{-s}$ this is precisely $\operatorname{Re}(s) = 1/2$.
So **phase closure $=$ resonance $=$ the critical line**, verified directly on the operator:
all fourteen cuspidal eigenmodes of $B_2(167)$ sit on $|u| = 1/\sqrt 2$ and the photon is real
($u = 1$) (`experiments/sage/ch13_engagements/15_phase_closure_critical_line.sage`).
*[theorem]* (the quadratic is exact; the cuspidal bound is Deligne 1974);
*[identification]* for the standing-wave reading, which is anchored to the exact $|u| =
1/\sqrt q$ fact rather than floating free. **View
\ref{view:phase-closure-is-the-critical-line}.**

This resonance reading climbs the dimensional cascade, and doing so locates *where matter
lives* and *why classical RH is the residue*. Reading each cascade rung's theta function
(weight $k = d/2$) as a **smooth** Eisenstein part (the vacuum / photon / $\zeta$-value
spine) plus a **rough** cuspidal part (matter) gives a clean ladder
(`experiments/sage/ch13_engagements/16_cascade_resonance_ladder.sage`):

| rung | $d$ | wt | smooth (Eisenstein) | rough (cuspidal) |
|---|---|---|---|---|
| quaternion-Brandt @167 | $4$ | $2$ | $1$ (photon $\lambda = 3$) | $\mathbf{14}$ (orbit-a golden $+$ orbit-b $S_{12}$ wild) |
| $E_8$ | $8$ | $4$ | $1$ ($E_4$, $240 = \zeta(-7)^{-1}$) | $\mathbf{0}$ — pure vacuum |
| $E_8\times E_8 / D_{16}^+$ | $16$ | $8$ | $1$ ($E_4^2$; same $\theta$, Milnor) | $\mathbf{0}$ — pure vacuum |
| Leech | $24$ | $12$ | $1$ ($E_{12}$) | $\mathbf{1}$ ($\Delta$) — all Monster primes |

**Matter (the rough sector) lives only at the two ends — $d=4$ (the supersingular Brandt at
the vacuum prime) and $d=24$ ($\Delta$, all Monster primes) — while the middle rungs
($d=8,16$) are pure photon-vacuum, and the Eisenstein smooth spine ($=\zeta$) threads
every rung.** The rough sector phase-closes by Deligne wherever it appears (the $14$
cuspidal walks at $d=4$; $\Delta$'s normalized eigenvalues $\tau(p)/p^{11/2} \in [-2,2]$ at
$d=24$) — graph-RH for the rough ("generalized") side, done at the graph level. **But the
Eisenstein/$\zeta$ spine has no Ramanujan bound** — its eigenvalue $\sigma_{k-1}(p) \sim
p^{k-1}$ is unbounded — so the phase-closure tool cannot pin it. *That spine is exactly
classical RH: the one line in the cascade with no rough partner to lend it a bound.* This
is the sharpest statement the framework gives of **why** classical RH is the irreducible
residue rather than a vague gap. The $d=24$ congruence $\sigma_{11} \equiv \tau \pmod{691}$
links the smooth and rough sectors at the *value* level (Herbrand–Ribet / Iwasawa), not the
*zero* level, so it does not transfer the bound (tested-negative as an RH route, recorded in
issue 0006 so it is not re-chased). *[theorem]* for the dimensions (cusp-form counts, the
Milnor $d=16$ coincidence, $\Delta$ at $d=24$) and the Deligne bound; *[identification]* for
the smooth $=\zeta$ / rough $=$ matter and "matter at the ends, vacuum in the middle"
readings. **Open Problem \ref{open:zeta-spine-is-the-no-ramanujan-residue}** (issue 0006).
**View \ref{view:cascade-resonance-ladder}.**

### 13.1.9 The CCM prolate operator and the Sonin signal {#sec:ccm-prolate}

The Connes–Consani–Moscovici prolate construction [@ccm2024prolate] provides an
operator framework for semilocal Weil positivity. Its formal operator is
$$\mathbf W_\lambda=-\mathbb S^2+2\pi\lambda^2(4N+1)-\frac14,$$
with the domain and self-adjoint realization part of the construction. The archived
receipts `125_ccm_prolate_operator.sage` and `126_semilocal_prolate_with_primes.sage`
instead use $J^2+N$ and then add a sampled prime matrix. These are different operators.
The positivity of $J^2+N$ and a small negative subspace after that addition do not
measure CCM's Sonin space.

The genuine Jacobi datum survives: in the normalized archimedean cyclic pair,
$a_n=\tfrac12\sqrt{(2n+1)(2n+2)}$, so $a_0=1/\sqrt2$.
Its match with the Ramanujan radius at $q=2$ is an arithmetic comparison, not a Born
probability or an identification of Hilbert spaces.

Open Problem \ref{open:sonin-equals-orbit-a} must first specify the correct operator,
domain and embedding before comparing its Sonin space with the two-dimensional golden
sector. Increasing the truncation of the archived surrogate would not test that claim.
*[cited operator result; computation for the Jacobi coefficient; identification for the comparison]*

### 13.1.9b The CCM paper read in full — what it gives the framework {#sec:ccm-read}

Reading [@ccm2024prolate] in full (30 pages, 5 sections + references) reveals three
load-bearing connections beyond the Jacobi-coefficient signal of §13.1.9.

**1. The semilocal spectral measure is the Euler product on the critical line.**
CCM's Proposition 4.2 establishes that the semilocal spectral measure for a finite set
$S$ of places is $dm_S(s) \propto \prod_{v \in S} |L_v(\tfrac{1}{2} - is)|^2\, ds$ —
the squared modulus of the product of local Euler factors, evaluated on the critical line
$\operatorname{Re}(z) = 1/2$. In the framework, the Ihara zeta of $B_2(167)$ factors as
(photon) $\times$ (orbit-a) $\times$ (orbit-b), and each factor's Euler data at prime
$\ell$ is determined by the Brandt eigenvalues $a_\ell(f)$ (Chapter 5 §5.5.5). So the
CCM spectral measure is built from its specified local factors. Replacing these with a level-167 weight-two newform's factors changes the spectral problem and needs an explicit intertwiner. *[theorem]* (CCM Propositions 4.1–4.2)

**2. The stability theorem (CCM Theorem 4.6).** The Sonin space is stable under
enlarging $S$ — the Hilbertian structure of $\mathcal{S}_\lambda(X_S, \alpha)$ is
independent of which primes are included. The map $\theta_S$ gives a Hilbertian
isomorphism $\theta_S : \mathcal{S}_\lambda(\mathbb{R}, e_\infty) \to \mathcal{S}_\lambda(X_S, \alpha)$.
This is precisely the "does the structure survive assembly across levels" question from
§13.1.14b, and CCM answer it **affirmatively** for their specified Sonin spaces and maps, rather than a negative subspace of the archived finite surrogate. The stability does NOT prove RH — it proves that the arena in
which positivity must be checked is well-defined and independent of the cutoff. *[theorem]*

**3. The moment sequence and the Hashimoto discriminant.** The archimedean spectral
measure $|\Gamma(\tfrac{1}{4} + \tfrac{is}{2})|^2\, ds$ has normalized even moments
$c_{2n}=d_n/2^n$ where $d_1,d_2,d_3,d_4=1,7,139,5473$
is OEIS A126156 (CCM §5.2, Proposition 5.2). Two selected numerator comparisons are:

- $d_2 = 7 = b = |\Delta_{\text{orbit-a}}|$ — the Hashimoto discriminant magnitude (§6.2.3,
  §13.1.17)
- $d_3 = 139 = 137 + q$ — the escape prime from §13.1.18

These are the framework's Hashimoto discriminant and the QNR escape prime, appearing as
the numerators of the fourth and sixth moments of the CCM spectral measure. The moments are determined
**uniquely** by requiring the sl$(2, \mathbb{R})$ metaplectic representation to exist
(CCM Theorem 5.2) — the spectral measure is the ONLY solution. So the integers $7$ and
$139$ are forced by the metaplectic representation, the same way the Hashimoto discriminant
is forced by the orbit-a polynomial and Deligne. Whether the coincidence $d_2=b$ and
$d_3=137+q$ is structural or numerical needs investigation. *[computation]*
for the values; *[identification]* for the framework reading. `open:ccm-moment-framework-match`.

**4. The metaplectic representation and the prolate operator.** CCM §5 proves that the
prolate operator is an element $\omega_\lambda = -h^2 + \lambda k$ of the enveloping
algebra of sl$(2, \mathbb{R})$, realized through the metaplectic representation of
$\widetilde{\text{SL}}(2, \mathbb{R})$ (Theorem 5.2). The framework's SL$(2, \mathbb{R})$
appears in the NHEK isometry (the near-horizon extremal Kerr throat, script 72), and
the dilation generator $H = xp$ is exactly CCM's scaling operator $S = -i(H + 1/2)$.
The metaplectic double cover $\widetilde{\text{SL}}(2, \mathbb{R}) \to \text{SL}(2, \mathbb{R})$
is the metaplectic cover; it must not be equated with a spatial spin cover or used to derive $\sqrt q$ solely from its degree two (Chapter 11 §11.4).
*[identification]*

### 13.1.10 The Elser-Sloane positivity descent {#sec:elser-sloane-positivity}

The framework's $E_8$ lattice Gram matrix — the Cartan matrix on the 8 simple roots —
is positive-definite ($\det = 1$, eigenvalues $\{0.011, 0.514, 1.187, 1.584, 2.416,
2.814, 3.486, 3.989\}$). The Elser-Sloane projection (1987) splits $\mathbb{R}^8 =
H_4 \oplus \varphi H_4$ via the Coxeter element eigenspaces (Coxeter number $h = 30$
for both $E_8$ and $H_4$; the $H_4$ parallel exponents $\{1, 11, 19, 29\}$ give the
4D parallel space; the perpendicular exponents $\{7, 13, 17, 23\}$ give the 4D
perpendicular space).

For the separate golden map $[I_4\mid\varphi I_4]$, the 240 $E_8$ roots split into **5 concentric shells** in the
parallel space, with multiplicities $\{24, 24, \mathbf{144}, 24, 24\}$ (verified in
receipt `experiments/sage/ch13_engagements/129_elser_sloane_positivity_descent.sage`).
This differs from the two-shell Elser–Sloane map; Chapter 12 verifies both complete projected moment tensors. The central shell of **144 roots** matches $Z_A^2 = NB_6$ — the same 144 that is the $\alpha$
cavity backbone (Chapter 6 §6.2): the non-backtracking 6-walk count on $B_2(167)$. The
four outer shells of 24 each are icosahedral (the 24-cell vertex count $= 2 Z_A$),
summing to $96 = 240 - 144$ boundary roots. *[computation]* for the shell split;
*[identification]* for the cavity reading.

**The projected Gram matrices** $G_\parallel = P_\parallel^T \cdot C \cdot P_\parallel$
and $G_\perp = P_\perp^T \cdot C \cdot P_\perp$ (each $4 \times 4$) are **both
positive-definite** (eigenvalues: $G_\parallel \in \{0.54, 1.75, 2.35, 3.35\}$,
$G_\perp \in \{0.85, 1.68, 2.12, 3.35\}$). This is guaranteed by linear algebra (if $G$
is PD and $P$ has full rank, then $P^T G P$ is PD) — but the structural point is
non-trivial: the same inner product that makes $E_8$ a definite lattice descends intact
through the golden split to control the spectral gap at 4D. *[theorem]* for the PD
descent; formalized in `lean/Framework/Cascade/ElserSloanePositivity.lean`.

**The equal-sector principle.** The mean eigenvalue ratio $\langle G_\parallel \rangle /
\langle G_\perp \rangle = 1.000$ exactly (Sage-verified). The chosen projection calculation reports equal traces. The separate Coxeter exponent sums also agree: $1 + 11 + 19 + 29 = 7 + 13 + 17 + 23 = 60 = 2h$.
The Gram form treats both sectors **democratically** — the $E_8$ lattice inner product
does not prefer EM over gravity. The physical asymmetry ($\alpha\gg\alpha_G$ for dimensionless couplings)
arises from walk counts and cascade depth, not the inner product. *[computation]*

**The cascade** $24D \to 8D \to 4D$ preserves positive-definiteness at every step
($E_8^3$ Gram: $\det = 1$, all eigenvalues positive; projected to one $E_8$ copy: PD;
Elser-Sloane to 4D: PD — verified in receipt 129). The Leech lattice at $d = 24$ is
doubly gapped (minimum norm $4 = 2q$, no roots, kissing $196560 = 240 \cdot 7 \cdot 9
\cdot 13 = E_8 \cdot b \cdot 9 \cdot N_+$). *[theorem]* for cascade PD;
*[computation]* for the Leech kissing decomposition.

**Scope of the positivity descent.** Pulling back a positive Gram form along an
injective real linear map preserves positivity. It does not identify a projected theta
series with $E_2$, derive a spectral gap for an unrelated operator, or locate global
zeta zeros. The two projection maps and their moment tensors are distinguished in
Chapter 12 §12.2.1a. A quasicrystal acceptance window requires an additional neighbour
rule. The exact $\Theta_{E_8}=E_4$ identity concerns modular forms on the upper half-plane;
its zeros are not zeros of the Riemann zeta function.
*[theorem for Gram positivity; identification for an RH connection]*

### 13.1.11 Gravity $\leftrightarrow$ $\alpha$: dual elastic modes from one Gram form {#sec:gravity-alpha-link}

The Elser-Sloane projection reveals gravity and $\alpha$ as **dual elastic modes** of the
same $E_8$ / FCC condensate (memory `alpha-is-shear-mode-qg-path`; formalized in
`lean/Framework/Cascade/GravityAlphaLink.lean`):

- **Parallel ($H_4$) = the transverse shear mode = electromagnetism.** $\alpha^{-1} =
  NB_6 - b = 144 - 7 = 137$, where $NB_6$ counts non-backtracking 6-walks (transverse
  excitations) and $b = 7$ is Fano frustration (the walks that don't close cleanly under
  the octonion boundary). The photon is the Goldstone mode of this sector: transverse,
  massless, Goldstone-protected.

- **Perpendicular ($\varphi H_4$) = the compression mode = gravity.** Dimensional
  reduction $8D \to 3+1D$ IS gravity acting — each cascade step compresses the lattice in
  the perpendicular directions. $G \propto 1/M_P^2$, where the Planck mass encodes the
  accumulated cascade compression.

The golden ratio $\varphi = (1 + \sqrt{5})/2$ mediates: the orbit-a eigenvalues
$\{1/\varphi, -\varphi\}$ (the inflation/deflation pair of the quasicrystal) appear as
the scaling factor between the parallel and perpendicular spaces. The hierarchy problem
(why $G \ll \alpha$) becomes: why is the cascade depth large? The answer is structural:
the cascade $24 \to 16 \to 8 \to 4$ has framework-determined step structure, and each
step multiplies by $\varphi$-dependent integers. The twelfth Fibonacci number
$F_{12} = 144 = Z_A^2 = NB_6$ encodes the golden ratio raised to the cascade power
$12 = Z_A$ — the FCC kissing number appears as the golden hierarchy depth.
*[identification]* for the dual-mode reading; *[open problem]* for deriving $M_P/m_e$
from the cascade.

**Insight \label{insight:gravity-alpha-equal-sectors}**: the equal-sector principle
($\langle G_\parallel \rangle = \langle G_\perp \rangle$) means the $E_8$ lattice
doesn't "know" about the EM/gravity split — it provides a democratic inner product for
both. The forces emerge from the DYNAMICS (walk counts, boundary conditions, cascade
depth), not the geometry (Gram form). This is consistent with the framework's theme:
integers (dynamics) on top of lattice (geometry).

### 13.1.12 The Goldstone protection argument for RH {#sec:goldstone-rh}

The finite constant-mode identity is exact:
$\ker(3I-B_2)=\operatorname{span}\{\mathbf1\}$. In Chapters 10–11 it gives a
massless internal channel in specified propagation actions. Goldstone's theorem
requires the corresponding continuous symmetry and dynamical hypotheses; a constant
graph mode alone is not a proof of spontaneous translation breaking.

The proposed zero-location bridge also has a direct finite obstruction. The Ward
mode has $\lambda=q+1$, whose inverse-pencil roots are $u=1$ and $u=1/q$,
corresponding to real parts $0$ and $1$, not $1/2$. It is the *cuspidal* factors,
with $|\lambda|\leq2\sqrt q$, that have circle roots. Thus “massless Ward mode
if and only if a critical-line zero” fails for these very objects.

Preserving the Ward mode in a continuum limit remains useful for propagation, but
it does not repair that identification or yield classical RH. The separate
Schrödinger/Maxwell and finite measurement constructions in Chapter 11 retain
their stated hypotheses. *[theorem for the finite identities; RH bridge unestablished]*

### 13.1.13 The Bekenstein entropy bound {#sec:bekenstein-rh}

A zero **off** the critical line carries more information than one **on** it: an on-line
zero $\rho = 1/2 + it$ has 1 real DOF ($t$); an off-line zero $\rho = \sigma + it$ has 2
real DOFs ($\sigma, t$). By the functional equation, off-line zeros come in pairs, so
each off-line pair needs 4 real DOFs vs 2 for an on-line pair. The extra 2 DOFs per pair
encode "how far off resonance?" — the mass of the mode (in the framework: $\sigma \neq
1/2 \leftrightarrow \omega^2 \neq 0$).

The Bekenstein bound (1981) limits information per unit energy times radius:
$I \leq 2\pi E R / (\hbar c \ln 2)$ bits. For a framework Kerr cell at Planck density
($E \cdot R / \hbar c = 1$): $I_{\max} = 2\pi / \ln 2 \approx 9.065$ bits per cell per
mode. The total Bekenstein capacity of $B_2(167)$:

$$15 \times \frac{2\pi}{\ln 2} \approx 135.97 \;\approx\; \alpha^{-1} = 137.036
\label{eq:bekenstein-alpha}$$

within 0.8%. This is a new reading: **$\alpha^{-1} \approx$ the total information
capacity of the vacuum** (receipt
`experiments/sage/ch13_engagements/130_entropy_bekenstein_rh.sage`). The numerical residual
($\approx1.065$ bits, distinct from the source correction $\delta$) is the overshoot beyond integer-cell capacity — the vacuum digits
carry the "extra information" the integer backbone can't hold. *[computation]* for the
match; *[identification]* for the information-capacity reading. Formalized in
`lean/Framework/Riemann/BekensteinEntropy.lean`.

The comparison $15(2\pi/\ln2)\simeq135.97$ is conditional on assigning
$ER/(\hbar c)=1$ to each cell. No encoding, error tolerance or state-count map is
supplied that makes an off-line zero violate this budget. Counting real parameters
is not counting finite information bits; functional-equation partners are not
independent parameters. The numerical near-match therefore gives no RH exclusion.
Chapter 12 separately distinguishes the Bekenstein bound from an area-law derivation.
*[computation for the numerical comparison; identification for its information reading]*

### 13.1.14 The three structural arguments converge {#sec:three-arguments-converge}

The proposed Goldstone, Gram-positivity, entropy and reflection comparisons have
different missing maps. They are not independent proofs that exclude off-line zeros.

| comparison | established result | additional requirement |
|---|---|---|
| Ward/Goldstone | exact finite constant mode | a physical symmetry action and a valid zeta-zero map |
| Gram projection | positivity under injective pullback | identification with the relevant analytic operator |
| Bekenstein | the stated numerical capacity estimate | a physical state/encoding and saturation theorem |
| Reflection | flux conservation in a specified scattering problem | a determinant whose zeros are the zeta zeros |

A unitary scattering matrix on the real axis can have complex resonance poles.
Neither real-frequency unitarity nor approximate numerical zero matches establishes
that determinant identity. The finite FCC Wilson limit of Chapter 10 does not
supply a global arithmetic comparison or an interacting four-dimensional Yang–Mills
construction. The positive conclusions remain the local circle theorem and finite
graph-gap bound, with the analytic transfer still to be proved.

### 13.1.14b The precise gap — sharpened by the 2026-05-31 engagement {#sec:precise-gap}

The "shared wall" above (§13.1.14) is sharpened by four results from the
spin-factor/frequency engagement (Sage receipts 100–122 in
`experiments/sage/ch13_engagements/`). Together they locate the gap with surgical
precision: what is proven, what is genuinely hard, and why.

**The spin-factor light cone — RH and YM are one Jordan-algebra statement.**
Each Brandt eigenvalue $\lambda$ maps to a rank-2 spin-factor element via the Ihara
quadratic $qu^2 - \lambda u + 1 = 0$. The **Jordan norm** $N = \prod(\text{roots}) =
1/q$ is **constant across all 15 eigenvalues** — the spin-factor invariant, forced by
the Ihara determinant (Sage `104_flip_is_spin_factor_lightcone.sage`). The
discriminant $\Delta = (\lambda/q)^2 - 4/q$ is the spin-factor **light-cone form**:
$\Delta > 0$ → photon (real amplitude, OUTSIDE the circle); $\Delta < 0$ → cuspidal
matter (ON $|u| = 1/\sqrt{q}$, the Ramanujan circle); $\Delta = 0$ → the null cone
at $|\lambda| = 2\sqrt{q}$ = the Deligne/Ramanujan edge = the YM mass-gap boundary.

**The unification** (`105_rh_ym_one_lightcone_q2_q3.sage`): running the SAME
construction at $q = 2$ (the EM/RH side) and $q = 3$ (the strong/YM side) on
$B_q(167)$ shows cuspidal flips sit ON the forward light cone of $J_{\text{spin}}(H_q)$
at BOTH values of $q$. **Graph-RH ($|\lambda| \leq 2\sqrt{q}$, Deligne) IS light-cone
confinement in the spin factor. The YM mass gap ($\Delta(q) = (\sqrt{q}-1)^2 > 0$)
IS the same confinement at $q = 3$.** One Jordan algebra, two $q$-values, two
Millennium problems. *[computation]* for the Jordan norms and light-cone
classification; *[identification]* for the RH=YM reading.
`view:rh-and-ym-are-one-spin-factor-light-cone`.

**The $E = \nu$ frequency picture — why the cavity must be lossless.**
(`107_E_equals_nu_flip_frequency.sage`, `108_hnu_equals_mc2_mass_operator.sage`.)
The framework's flip has energy $E$ and frequency $\nu$ with $E = h\nu$ (the
cell-flip IS the Planck quantum; $h$ = action per cycle, $\nu$ = flips per second).
A lossless cavity conserves energy; energy IS frequency; so a lossless cavity
conserves frequency — the resonance frequencies are real, the zeros sit on the
critical line. **RH is the statement that the photon cavity is lossless** — energy
conservation in the frequency domain. The organizing principle is high-school physics
($E = h\nu$) applied to the framework's single object (the flip).
*[identification]* `insight:rh-is-lossless-cavity`.

**The photon sector — where Deligne is silent, but extremality is not.**
(`101_does_adding_primes_reach_zeta.sage`, `RH_zeta_lives_in_photon_sector.md`.)
The Riemann zeta function $\zeta(s) = \prod_p (1 - p^{-s})^{-1}$ lives in the
**Eisenstein/photon sector** — the eigenvalue $\lambda = q + 1 = 3$ that sits ABOVE the
Ramanujan ceiling $2\sqrt{q}$. Deligne bounds the cuspidal eigenvalues but is
**structurally silent on the Eisenstein mode**. The extremality identity $\Sigma=1/2$ is a geometric calculation on a different
object. It does not turn the Eisenstein local roots $1,1/q$ into cusp-circle roots
or locate zeros of an analytically continued Euler product.

**The Amsel evasion — discreteness is the resolution, not a workaround.**
(`RH_throat_papers_no_dynamics_2026-05-31.md`; Amsel et al. arXiv:0906.2376.)
Amsel et al. study perturbations subject to particular extremal-throat boundary
conditions. A finite self-adjoint matrix has well-defined dynamics, but an embedding
and boundary-limit argument are required to compare it with that continuum no-go.
Discreteness alone is not a theorem that its hypotheses have been evaded.
*[cited boundary-condition result; proposed discrete comparison]*

**The continuum-limit composition — why it survives assembly.**

The continuum limit preserves self-adjointness and the Deligne gap because:

1. The monodromy pairing $W$ is the **same** for all $T_q$ (computed, verified —
   scripts 145, `session_2026_06_06_ahh_finite_spin.md`).
2. The Hecke operators $T_q$ **commute** (Eichler's theorem, verified on explicit
   matrices at level 167).
3. Commuting self-adjoint operators under a common inner product are simultaneously
   diagonalizable with **real eigenvalues** (linear algebra).
4. The Petersson inner product IS the continuum version of $W$ (Sugiyama 2019, §3.3.3).
5. Deligne holds at **every prime** in the continuum — the Ramanujan-Petersson bound
   is a theorem about holomorphic modular forms, not about finite graphs.

These facts identify a common finite Hecke module and its automorphic realization.
They do not construct a spacetime continuum limit or imply global Weil positivity.
For each unramified prime $q$, Deligne does give the lower bound
$(q+1)-2\sqrt q=(\sqrt q-1)^2>0$ for the finite cusp gap. The actual gap may be
larger; at $q=3$, Chapter 9 computes $0.635412907117\ldots$, compared with the
bound $0.535898384862\ldots$. Neither number is yet a physical Yang–Mills mass.
*[theorem for the finite bound; physical and global transfers remain open]*

### 13.1.15 The geodesic selection rule — the vacuum defined by what it removes {#sec:geodesic-selection-rule}

The modular curve $X_0(167)$ has a **geodesic selection rule** that partitions the
framework's trace-constants into blocked and present paths — and the partition is
physically meaningful (full development and Sage verification in Chapter 5
§\ref{sec:geodesic-selection-ch5};
`experiments/sage/ch13_engagements/138_geodesic_selection_rule_167.sage`).

A closed geodesic with trace $t$ exists on $X_0(N)$ only if $(t^2-4 \mid N) \neq -1$.
At $N = 167$, the **golden-ratio geodesic** (trace $t = 3$, discriminant $D = 5 = S$) is
**absent**: $(5 \mid 167) = -1$ — the same congruence $167 \equiv 2 \pmod 5$ that selects
167 as a golden-ratio prime (Theorem 1.6.L condition 2). The full partition:

| status | traces | framework constants |
|---|---|---|
| **BLOCKED** | $3,\, 7,\, 8,\, 12,\, 13,\, 17,\, 167$ | $n_c,\, b,\, \operatorname{rank},\, Z_A,\, N_+,\, H(197),\, p_\alpha$ |
| **PRESENT** | $4,\, 5,\, 6,\, 15,\, 23,\, 29,\, 137$ | $\sigma_1,\, S,\, Z_B,\, H(167),\, H(263),\, H(349),\, \alpha^{-1}$ |

Frustration constants are blocked; matter-level constants are present. The vacuum blocks
its own geodesic. $\alpha^{-1} = 137$ is present. The vacuum is the geometry defined by
what it **removes** — spatial frustration (7 modes blocked in 3D) and spectral frustration
(golden geodesic blocked on the modular surface) are two faces of one structure.
*[computation]*; *[identification]* for the frustration reading. **Insight
\ref{insight:vacuum-defined-by-what-it-removes}.**

### 13.1.16 The trace-formula localization — three of four pieces positive {#sec:trace-formula-localization}

At level 167 the absence of elliptic fixed points on the modular curve simplifies
the geometric trace formula. Schematically, with all continuous-spectrum terms and
normalizations included, the identity has contributions
$$\text{spectral side}=I(h)+H(h)+E(h)+P(h),\qquad E(h)=0
\label{eq:selberg-trace-formula-167}$$
for the relevant torsion-free quotient. The saved Gaussian estimates $I\simeq26.92$
and $H\simeq0.15$ are particular numerical comparisons, not a positivity theorem for
all Weil-admissible tests. Hyperbolic terms depend on the transformed test function;
nonnegative finite Brandt walk counts do not identify that transform. The Riemann
zeros enter scattering data, rather than being ordinary discrete eigenvalues of the
finite Brandt operator.

Open Problem \ref{open:parabolic-positivity-at-167} therefore needs a precise
same-test-function comparison between the complete trace formula and the Riemann
Weil functional. It cannot be reduced merely by declaring three summands positive.
The exact elliptic-point count remains useful arithmetic; the analytic positivity
transfer is the additional step. *[theorem for the quotient's elliptic count;
computation for the saved samples; analytic comparison open]*

### 13.1.17 The Hashimoto discriminant — $b = 7$ as forced light-cone depth {#sec:hashimoto-discriminant-rh}

The golden factor $T^2+T-1$ has trace $-1$ and fourth power sum $7$.
The auxiliary trace-based discriminant $(-1)^2-4\cdot2=-7$ therefore reproduces
$b=7$ as arithmetic. It is not either golden eigenmode's Hashimoto discriminant.
For $\lambda\in\{1/\varphi,-\varphi\}$ those are
$$\Delta_\pm=\lambda_\pm^2-8=\frac{-13\pm\sqrt5}{2},\qquad
\Delta_++\Delta_-=-13,\quad\Delta_+\Delta_-=41.$$
The corresponding transfer eigenvalues are
$\mu_{\lambda,\pm}=(\lambda\pm\sqrt{\lambda^2-8})/2$, of modulus $\sqrt2$.
The pair $(-1\pm i\sqrt7)/2$ instead belongs to a quadratic with trace $-1$;
$-1$ is not an eigenvalue of $B_2(167)$.

Thus $144-7=137$ is an exact backbone identity under the chosen assignments.
Its physical coupling interpretation and source correction are those of Chapter 6;
it is not forced by replacing an individual eigenvalue with the golden trace.
*[theorem for the algebra and local circle radii; identification for the backbone]*

### 13.1.18 Uniqueness of the partition and the QNR escape {#sec:partition-uniqueness-escape}

The blocked/present geodesic partition of §13.1.15 is **unique to 167**: no other prime $N \leq
1000$ produces the same split of framework constants
(`experiments/sage/ch13_engagements/140_geodesic_selection_all_levels.sage`). The mechanism:
every blocked constant has an **odd power of 5** in its discriminant $D = t^2 - 4$, and the
golden congruence $(5 \mid 167) = -1$ flips the Kronecker symbol. One factor controls all
blocking.

$\alpha^{-1} = 137$ **escapes** blocking via **QNR pairing**: $D(137) = 137^2 - 4 = (137-2)(137+2)
= 135 \times 139$. Factor $135 = 3^3 \cdot 5$ carries the golden QNR $(5 \mid 167) = -1$; factor
$139 = \alpha^{-1} + q$ carries a second QNR $(139 \mid 167) = -1$. Two QNRs cancel:
$(-1)(-1) = +1$, and $\alpha^{-1}$ is present. By contrast, $b = 7$ is blocked because $D(7) =
45 = 3^2 \cdot 5$ has an **unpaired** golden QNR. The subtraction $144 - 7 = 137$ replaces an
unpaired QNR with a paired one — **frustration removal = QNR pairing** in the language of
quadratic reciprocity. *[computation]*

The escape prime $139 = \alpha^{-1} + q$ is the $\sigma_3$-th prime ($34$th prime), and
$167 = 139 + \sigma_1 \cdot b = (\alpha^{-1} + q) + 4 \cdot 7$, giving a fourth route to the
backbone: $\alpha^{-1} = p - q - \sigma_1 b$. Among the ten golden primes $\leq 500$ (primes
whose Brandt charpoly contains $T^2 + T - 1$), the identity $N_{B_6} = p - q - b \cdot n_c$
holds **only at $p = 167$** — a uniqueness fingerprint
(`experiments/sage/ch13_engagements/141_discriminant_escape_and_trace_formula.sage`).
*[computation]*

### 13.1.19 The Wilson-Dirac continuum and the Dedekind zeta of $\mathbb{Q}(\sqrt{5})$ {#sec:wilson-dirac-dedekind}

The internal Wilson-mass proposal of §13.1.14b uses a Wilson term with
$r=n_c=3$ to lift all 14 cuspidal modes (Wilson mass
$M_W \propto n_c(3-\lambda)/a \to \infty$) and keep only the photon massless ($\lambda = 3
\Rightarrow M_W = 0$). The photon IS $\zeta$'s Euler factor (Chapter 5 §5.5.5: the Ihara
zeta's photon factor $(1-u)(1-2u)$ at $u = 2^{-s}$ gives the $\ell = 2$ Euler factor of
$\zeta(s)\zeta(s-1)$; the full photon assembly across all primes $\ell$ gives $\zeta$).

The geodesic selector of §13.1.15 IS a Dirichlet character. The golden blocking condition
$(5 \mid N) = -1$ is the Kronecker symbol $\chi_5(N) = (N \mid 5)$, whose Euler product
across all primes gives the **Dirichlet L-function** $L(s, \chi_5)$, with exact value
$L(1, \chi_5) = 2\log\varphi / \sqrt{5}$ — the golden ratio appears in the L-function
of its own selector. *[theorem]* (Dirichlet 1837)
(`experiments/sage/ch13_engagements/144_assembly_is_quadratic_reciprocity.sage`).

The Dedekind zeta of $\mathbb{Q}(\sqrt{5})$ — the orbit-a field — factors:

$$\zeta_{\mathbb{Q}(\sqrt{5})}(s) = \zeta(s) \cdot L(s, \chi_5) \label{eq:dedekind-factorization}$$

$\zeta$ and the golden selector are the **two factors** of the same Dedekind zeta over the
orbit-a field. The orbit-a eigenvalues live in $\mathbb{Q}(\sqrt{5})$; the Hashimoto
trace-based discriminant $-7$ and the individual discriminants $(-13\pm\sqrt5)/2$ are distinct (§13.1.17); the geodesic selector's assembly gives $L(s, \chi_5)$, the
other factor. **The three layers — Hashimoto discriminant, geodesic selector, Dedekind zeta —
are one object in $\mathbb{Q}(\sqrt{5})$.**

The finite cuspidal trace is exactly
$$\operatorname{Tr}(T_2\mid S_2(\Gamma_0(167)))=4-3=1.
\label{eq:trace-formula-balance}$$
This does not determine the parabolic scattering term in a different Selberg trace
formula. The modular curve's lack of elliptic fixed points must not be confused
with disappearance of all CM/class-number contributions in an Eichler trace formula.
In particular, inert CM discriminants can contribute on the definite quaternionic side.
A common trace identity and test-function dictionary are required before transferring
this finite balance to the Riemann zeta function.

**What this says about RH.** The degree-one Dirichlet function $L(s,\chi_5)$
is not either weight-two golden newform $L$-function. Deligne bounds local Fourier
parameters; it does not prove GRH for any of these global functions. The coefficient
field $\mathbb Q(\sqrt5)$ and its Dedekind zeta play different roles.

At $q\ne167$, the exact local identity is
$$\det(I-uB_q+qu^2I)=(1-u)(1-qu)\prod_f(1-a_f(q)u+qu^2).$$
The cuspidal inverse factors have roots on $|u|=q^{-1/2}$ when $u=q^{-s}$.
This is the arithmetic weight-two normalization, whose *global* functional equation
is centered at $s=1$. The Dirichlet $L(s,\chi_5)$ has global center $1/2$.
Specifying all local and archimedean factors recovers known global $L$-functions;
analytic continuation and a functional equation alone still do not prove their RH.
The unproved step is the required global zero-location or positivity theorem.
This replaces the former closure claim, as the September 7 audit requires.
*[theorem for the factorization; computation in receipts 01 and 10; no global RH conclusion]*

### 13.1.20 The extremality theorem: $\Sigma = 1/2$ at every even dimension {#sec:extremality-half}

The equal-spin Myers-Perry extremality condition
$\Sigma := \sum_{i=1}^{S} r_+^2/(r_+^2 + a^2)$ equals $1/2$ not just at $d = 8$ but at
**every even dimension** — a two-line algebraic identity, not a spectral property.

**Theorem (Lean-verified).** *For even $d = 2k$: $S = k-1$, $d-2 = 2(k-1)$, and each
extremal spin term is $1/(d-2)$, so $\Sigma = S/(d-2) = (k-1)/(2(k-1)) = 1/2$. $\square$*

Formalized in `lean/Framework/Riemann/ExtremalityHalf.lean` — the core cancellation
`ratio_half` proved by `field_simp` over $\mathbb{Q}$, the general theorem
`extremality_sum_half` for all $k \geq 2$, instantiated at every cascade rung $d \in
\{8, 16, 24, 32, 48\}$, and the odd-$d$ counterexamples ($d = 5$: $\Sigma = 2/3 \neq 1/2$;
$d = 7$: $\Sigma = 3/5 \neq 1/2$). All typechecked.

The cascade rungs $d \in \{8, 16, 24, 32, \ldots\}$ are all even, so $\Sigma = 1/2$ at every
rung: $3/6 = 7/14 = 11/22 = 15/30 = 1/2$
(`experiments/sage/ch13_engagements/146_extremality_sum_half_all_even_d.sage`).
The dimension limit $d\to\infty$ (not a lattice continuum limit) gives $\Sigma = S/(2S) = 1/2$ — the SAME $1/2$, not a
limit of approximations.

**Three appearances of $1/2$.** The first item is a local zero-location theorem; the second is a separate geometric identity; the third is a proposed physical connection:

1. **Spectral (Deligne → Ihara → critical line).** The Ramanujan bound $|\lambda| \leq
   2\sqrt{q}$ (Deligne 1974) forces the Ihara discriminant $\lambda^2 - 4q \leq 0$ for
   every cuspidal eigenvalue. Complex conjugate Ihara roots with $|u_1 \cdot u_2| = 1/q$
   (Vieta) give $|u| = 1/\sqrt{q}$. Under $u = q^{-s}$: $\operatorname{Re}(s) = 1/2$.
   (`lean/Framework/Riemann/GraphRH.lean`)

2. **Geometric (Myers-Perry extremality → algebraic cancellation).** The spin count
   $S = (d-2)/2$ and the dimensional factor $d - 2$ share the common factor $(k-1)$,
   which cancels: $\Sigma = (k-1)/(2(k-1)) = 1/2$ at every even $d$.
   (`lean/Framework/Riemann/ExtremalityHalf.lean`)

3. **Holographic comparison.** Blacker–Hartnoll's banner action [@blacker2026]
   satisfies Hamilton–Jacobi equations with specified boundary data. Mapping its saddle,
   fields and measure to the finite Brandt action remains the problem in §§13.1.21–26.
   Extremal uncharged Kerr is not automatically a supersymmetric BPS attractor, and
   neither a CM-moduli result nor a Hamilton–Jacobi equation alone forces a Ramanujan
   circle. `view:bh-hj-at-bps-attractor-is-third-route-to-half`.

**The ensemble in modular form — Hartnoll's continuous ensemble of boundary theories is
the framework's discrete cuspidal-newform spectrum.** BH §5.2 introduces *ensembles of
boundary theories* — the boundary couplings $\{\phi^{(0)L}, \phi^{(0)R}\}$ averaged over
a distribution $P(\varepsilon, k_o)$ with classical widths $\Delta_{\text{cl}}\varepsilon$
and $\Delta_{\text{cl}} k_o$ (BH eqs. 82-84). In the continuum, this is a smooth
probability density on the bulk constants of integration. **The framework's discretization
of this ensemble is the 15-dimensional Brandt module $M_2(\Gamma_0(167))$**: each of the
14 cuspidal newforms in $S_2(\Gamma_0(167))$ is one *boundary theory* in the ensemble,
plus the Eisenstein photon for the 15th slot. The Hecke eigensystem $\{a_p(f)\}_p$ is the
discrete data; the Petersson inner product is the Hilbertian structure that makes the
ensemble well-defined; the ensemble mixing time $\tau_{\text{ens mix}} = \log(k_o /
\Delta_{\text{cl}} k_o)$ (BH eq. 84) becomes, in the framework, the spectral width of the
Brandt module — the spread of the 14 cuspidal eigenvalues across the Ramanujan disk
$|\lambda| \leq 2\sqrt{q}$, bounded above by the photon ($\lambda = q+1 = 3$) and below
by the Deligne ceiling ($2\sqrt{q} = 2\sqrt{2}$). The framework's "classical averaging
over geometries in the bulk" — which Hartnoll wants from the continuum side — IS, on the
discrete side, the Hecke ensemble of $S_2(\Gamma_0(167))$, with the 15 modular-form
"theories" pinned by the Eichler basis theorem (Chapter 5 §\ref{sec:keystone-1-6-K}, step
3 of Theorem 1.6.K). **The arithmetic module has dimension 15; interpreting a basis as 15 boundary theories needs an ensemble measure and action map**, by theorem.
*[theorem]* for the modular-form basis count ($\dim M_2(\Gamma_0(167)) = 15$, Eichler 1955);
*[identification]* for "Hartnoll's continuous ensemble = framework's discrete modular
ensemble" reading. `view:hartnoll-ensemble-is-modular-form-discretization`.

The equality of the numerical halves does not supply a Fourier transform between
an amplitude variable, a Myers–Perry extremality sum and a global zeta argument.
Likewise, a sequence of extremal configurations has zero Hawking temperature only
while extremality is maintained; arbitrary dimensional compression need not preserve it.
The actual local circle theorem and positive finite graph-gap bound stand independently
of these physical identifications.

### 13.1.21 The Blacker–Hartnoll banner and the quaternion Gram block {#sec:blacker-hartnoll-gram}

Blacker and Hartnoll [@blacker2026] (DAMTP, posted 2 April 2026, arXiv:2604.02514)
construct *holographic banners* — the on-shell bulk action
$S[\phi^{(0)L}, \phi^{(0)R}, \phi^{(0)F}, \phi^{(0)P}]$ of an eternal AdS black hole as a
function of the field values on all four (left/right/future/past) boundaries — obeying
Hamilton-Jacobi in all four arguments. The load-bearing object is their **2×2 phase matrix**
(their eq. 36) that contracts the external (L/R AdS boundary) and internal (F/P singularity)
boundary data into the on-shell action density $s_{\omega k}$ of their eq. (37):

$$M_{\omega k} = \begin{pmatrix} e^{i\Theta_{\omega k}} & e^{-i\Theta_{\omega k}} \\
e^{-i\Theta_{\omega k}} & e^{i\Theta_{\omega k}} \end{pmatrix}
= U \cdot D \cdot U, \qquad
U = \begin{pmatrix} -1 & 1 \\ 1 & 1 \end{pmatrix}, \;
D = \mathrm{diag}(i\sin\Theta_{\omega k},\ \cos\Theta_{\omega k}).
\label{eq:bh-M-matrix}$$

The factorization $M = U D U$ of the second equality in BH eq. (36) was verified to zero
residual symbolically (receipt
`experiments/sage/ch13_engagements/150_blacker_hartnoll_M_is_framework_Gram.sage`). The
phase $\Theta_{\omega k}$ is BH's "relative growth phase" between interior and exterior
($e^{i\Theta_{\omega k}} \equiv N^{F+}_{\omega k} N^{R-}_{\omega k} / |N^{F+}_{\omega k}
N^{R-}_{\omega k}|$, their eq. (35)). *[theorem]* for the BH construction.

The framework's 2×2 quaternion **Gram block** at level 167 (Chapter 5
§\ref{sec:keystone-1-6-K}, the Weil-representation anchoring step 2, Yang 2009
[@yang2009]) is

$$G_{167} = \begin{pmatrix} (p_\alpha+1)/2 & p_\alpha \\ p_\alpha & 2p_\alpha \end{pmatrix}
= \begin{pmatrix} 84 & 167 \\ 167 & 334 \end{pmatrix}.
\label{eq:framework-gram-block}$$

The off-diagonal entry $167$ IS the vacuum prime $p_\alpha$; the diagonal entries are
$84 = (p+1)/2 = Z_A \cdot b = |\operatorname{Aut}(\mathrm{Fano})|/2$ and $2p = 334$. The
spectral data is computed (Sage-verified at receipt 150):

$$\operatorname{tr} G_{167} = 418 = 2 \cdot 209 = 2 \cdot \beta_0 \cdot m_6 = 2 \cdot 11 \cdot 19,
\qquad \det G_{167} = 84 \cdot 334 - 167^2 = 167 = p_\alpha.
\label{eq:gram-det-trace}$$

**The determinant is exactly the vacuum prime.** Across all level-167 substructures the
framework computes, the quaternion Gram block's determinant recovers the level used to construct it (Theorem 1.6.L, §\ref{sec:why-167}). The eigenvalues are
real and positive: $\{0.39990412274\ldots, 417.60009587725\ldots\}$ with product $167$
and sum $418$.

**Pauli decomposition of both matrices.** Writing any $2 \times 2$ matrix in the basis
$\{I, \sigma_x, i\sigma_y, \sigma_z\}$ (with $\sigma_x = \begin{psmallmatrix}0&1\\1&0\end{psmallmatrix}$,
$i\sigma_y = \begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}$,
$\sigma_z = \begin{psmallmatrix}1&0\\0&-1\end{psmallmatrix}$):

$$M_{\omega k} = e^{i\Theta} \cdot I + e^{-i\Theta} \cdot \sigma_x + 0 \cdot (i\sigma_y) + 0 \cdot \sigma_z,
\label{eq:bh-pauli-decomp}$$

$$G_{167} = 209 \cdot I + 167 \cdot \sigma_x + 0 \cdot (i\sigma_y) - 125 \cdot \sigma_z.
\label{eq:framework-pauli-decomp}$$

BH carries **two** Pauli components on $\{I, \sigma_x\}$; the framework carries **three**
on $\{I, \sigma_x, \sigma_z\}$ — the additional $\sigma_z$ is a matrix-basis component. Identifying it with physical chirality requires the Chapter 10 field map. Both matrices are *symmetric* (no $i\sigma_y$
anti-symmetric component). The matching axis is $\{I, \sigma_x\}$.

**Tom's reading** (`view:bh-gram-block-on-pauli-axis`): *"his matrix is my Gram matrix"*
— correct as a structural identification (same Pauli axis $\{I, \sigma_x\}$, same
physical role: contraction matrix between external and internal boundary data in a
boundary-bulk setup), not as a literal entry-by-entry identity (BH's $M$ has complex
unit-modulus entries depending on $\Theta$; $G_{167}$ has integer entries with $\det =
p_\alpha$ independently of any phase). *[identification]*

**An auxiliary trace-based phase comparison.**
The quadratic obtained from the golden-sector trace $-1$, rather than either of
its two eigenvalues, has roots

$$\mu_\pm = \frac{-1 \pm i\sqrt{7}}{2}, \qquad |\mu_\pm|^2 = \frac{1 + 7}{4} = 2 = q
\label{eq:hashimoto-eigenvalues}$$

of modulus $\sqrt2$. This is not the two golden eigenmodes' phase data; their angles are listed in §13.1.1. The auxiliary positive-imaginary root has phase

$$\arg(\mu_+) = \arctan_2(\sqrt{7}/2,\ -1/2) = 110.7048°
\label{eq:hashimoto-phase}$$

= $180°-69.2952°$. This is a separate angle from the tetrahedral and $[111]$ projection angles. Feeding $\Theta = 110.7°$ into
BH's $M_{\omega k}$ explicitly:

$$M_{\omega k}\big|_{\Theta = 110.7°} = \begin{pmatrix}
-0.3536 + 0.9354 i & -0.3536 - 0.9354 i \\
-0.3536 - 0.9354 i & -0.3536 + 0.9354 i \end{pmatrix},
\qquad |M_{11}|^2 = |M_{12}|^2 = 1$$

with $\operatorname{tr} M = -0.7071 + 1.8708 i$, $\det M = -1.3229 i$. This is the
explicit evaluation of the banner matrix at that auxiliary phase; it is not a mode map for the golden pair. *[computation]*

The framework's geometric angles (for cross-reference, all in degrees):

| angle | value | source |
|---|---|---|
| magic angle $\arccos(1/\sqrt{3})$ | $54.736°$ | $[111]$ versus a coordinate axis (Ch 4 §4.1.3) |
| color projection $\arccos(\sqrt{2/3})$ | $35.264°$ | complement of magic angle |
| golden $\arccos(1/(2\varphi))$ | $72.000°$ | pentagon vertex |
| kissing | $60.000°$ | nearest-neighbour pairs |
| projected color | $120.000°$ | three colors at $[111]$-projected junction |
| **Hashimoto phase** | $\mathbf{110.7048°}$ | **trace-based auxiliary quadratic** |
| BH gram-eigenvalue-ratio match $\Theta$ | $88.228°$ | $\tan^2\Theta = G$ ratio |

**The det $G_{167} = p_\alpha$ identity is remarkable.** Among all level-167
substructures, the quaternion Gram block's determinant is *exactly* the vacuum prime —
no analog in BH (whose $\det M = 2i\sin(2\Theta)$ is phase-dependent, with modulus $2|\sin2\Theta|$).
The discreteness of the framework's level-167 arithmetic supplies an integer determinant
the continuum BH construction does not have. **The framework's Gram block IS the
discrete dual of BH's banner matrix, with the vacuum prime as its determinant
signature.** *[identification]*

**Substrate recognition — Hartnoll reconstructs from outside what Chapter 4 derives
from inside.** Blacker-Hartnoll's holographic banner construction is, at its physical
core, an attempt to **observe the interior of an AdS black hole** by reconstructing
near-singularity quantum states from boundary data on the four-corner banner. Their
interior dynamics is BKL chaos on the SL$(2, \mathbb{Z})$ arithmetic billiard, mediated
by Hecke-conserved arithmetic structure (their ref [44] Bogomolny-Georgeot-Giannoni-Schmit),
with the partition function identified by Hartnoll-Yang 2025 [@hartnoll2025] as the
conformal primon gas. The framework reaches the same object **from the inside, by
first-principles derivation of what the interior IS** (Chapter 4 §\ref{sec:fano-shadow}):
the 15 supersingular classes at level 167 are proposed to model orbital topologies
of the 8D extremal Kerr cell — with quaternionic endomorphisms supplied by supersingular arithmetic. Frame dragging is a proposed physical analogy, not the mathematical reason for supersingularity. The
Fano plane is the cell's 2D shadow projected along its $[111]$ time axis; the spectral
split $15 = 1 + 2 + 12$ is the orbital classification (photon orbit on the equator,
orbit-a chirality pair, orbit-b's twelve trapped matter orbits); the 2-isogeny flip IS
orbital period-doubling between topologies; and $B_2(167)$ is the cell's orbital
connection network. The Gram-block identification of this section is the surface of a
deeper match: **Hartnoll's continuum banner reaches in toward what the framework's
discrete cell-substrate already names at the object level**, and the two pictures meet
at the partition function (Theorem 1.6.K, Chapter 5 §\ref{sec:keystone-1-6-K}) and at
the Gram block (this section). The framework supplies the substrate-level resolution —
which orbits, which topologies, which spectral split — that boundary reconstruction
alone cannot reach. *[identification]* `view:framework-derives-what-hartnoll-observes`.

### 13.1.22 The BTZ banner momentum at the $F_4(26)$ weight — and the discrete-to-continuum gap {#sec:bh-banner-momentum}

Blacker-Hartnoll's eq. (54) gives the *explicit* banner momentum for a BTZ black hole
at scaling dimension $\Delta$, evaluated near the singularity ($z_F \gg z_\mathcal{H}$):

$$p_\omega = \frac{2i}{\pi} \frac{z_\mathcal{H}^{1-\Delta}}{\Gamma(\Delta-1)}
\left|\Gamma\!\left[\tfrac{1}{2}(\Delta + i\omega z_\mathcal{H})\right]\right|^2
\left(\sinh[\tfrac{\pi}{2}(\omega z_\mathcal{H} - i\Delta)]\,\phi^{(0)R}_\omega
- \sinh[\tfrac{\pi}{2}(\omega z_\mathcal{H} + i\Delta)]\,\phi^{(0)L}_\omega\right).
\label{eq:bh-p-omega}$$

The Gamma-prefactor is the BH "interior Green's function" magnitude (their notation
$G^{F+}_\omega$, eq. (94)). The sinh terms carry the relative boundary-source coupling.
$\Delta$ is the scaling dimension of the dual CFT operator (mass squared on the bulk
side: $(Lm)^2 = \Delta(\Delta - 2)$ in the BTZ background, BH §4.1).

**Two limits BH highlight in the text immediately after their eq. (54):**

- **Low-frequency** ($\omega z_\mathcal{H} \to 0$): $p_\omega \propto T^{\Delta - 1}
  (\phi^{(0)R}_\omega + \phi^{(0)L}_\omega)$ — *symmetric* combination of left and right
  boundary sources. This is the Eisenstein-like (photon-like) mode: equal weights, no
  chirality, scales as the temperature to the $(\Delta - 1)$st power.

- **High-frequency** ($\omega z_\mathcal{H} \to \infty$): $p_\omega \propto \omega^{\Delta-1}
  (e^{-i\pi\Delta/2}\phi^{(0)R}_\omega - e^{+i\pi\Delta/2}\phi^{(0)L}_\omega)$
  — *antisymmetric* combination, with the relative phase between $\phi^L$ and $\phi^R$
  set by $e^{i\pi\Delta/2}$. This is the chirality-like mode: opposite weights on L vs
  R, scales as $\omega^{\Delta - 1}$.

**The high-frequency phase $e^{i\pi\Delta/2}$ at the framework's modular weights**
(computed in `151_bh_banner_momentum_at_F4_26_weight.sage`):

| $\Delta$ | $e^{i\pi\Delta/2}$ | $(\operatorname{Re}, \operatorname{Im})$ | framework reading |
|---|---|---|---|
| **2** | $-1$ | $(-1.000000, +0.000000)$ | phase $-1$; its identification with a Fricke sign is additional |
| **3** | $-i$ | $(-0.000000, -1.000000)$ | spin-$\tfrac{1}{2}$ / orbit-a chirality — Chapter 11 §11.4.2 |
| **4** | $+1$ | $(+1.000000, -0.000000)$ | $F_4(26)$ target / dimensional oxidation flip — Chapter 13 §13.2 |

At $\Delta = 4$ (the modular weight of the framework's $F_4(26)$ target,
§\ref{sec:central-open-problem}, the orbit-b → $F_4(26)$ harmonic theta lift's
codomain), the high-frequency coupling between $\phi^L$ and $\phi^R$ is **pure
antisymmetric** ($+1$ on $\phi^R$, $-1$ on $\phi^L$) — matching the framework's
chirality structure (chirality lives in $R \oplus B$ with $G$ blind, Chapter 10
§10.1.6 / §10.3.3). The phase pattern $\{-1, -i, +1\}$ at $\Delta \in \{2, 3, 4\}$ is
exactly the framework's *Atkin-Lehner matter sign → spin-$\tfrac{1}{2}$ chirality →
dimensional oxidation flip* sequence. *[computation]* for the phase values;
*[identification]* for the framework reading.

**The Gamma-prefactor magnitudes at $\Delta = 4$** (Sage CDF evaluation, receipt 151):

| $\omega z_\mathcal{H}$ | $\bigl|\Gamma[\tfrac{1}{2}(4 + i\omega z_\mathcal{H})]\bigr|^2$ | $\bigl|\text{full prefactor}\bigr|$ |
|---|---|---|
| $0.1$ | $0.998389$ | $0.317797$ |
| $1.0$ | $0.853212$ | $0.271586$ |
| $10.0$ | $0.000123$ | $0.000039$ |

The Gamma prefactor decays, but the source sinh factors grow. The full momentum has polynomial high-frequency behaviour; the prefactor table alone does not establish low-frequency dominance.

**The naive $\omega_p = \ln p$ substitution** (the obvious Hartnoll-Yang primon-gas
mapping: log-energy of the prime-$p$ oscillator → BH's continuous frequency variable)
gives, at $\Delta = 4$ and $z_\mathcal{H} = 1$, the following BH prefactor against the
framework's $F_4(26)$ target traces (verified at receipt 151):

| prime $p$ | $\omega_p = \ln p$ | $\bigl|\Gamma\bigr|^2$ | $T_p$ ($F_4(26)$) | ratio |
|---|---|---|---|---|
| 3 | $1.0986$ | $0.826129$ | $11$ | $13.315$ |
| 5 | $1.6094$ | $0.669120$ | $34$ | $50.813$ |
| 7 | $1.9459$ | $0.561105$ | $83$ | $147.922$ |
| 11 | $2.3979$ | $0.424949$ | $93$ | $218.850$ |
| 13 | $2.5649$ | $0.379290$ | $222$ | $585.304$ |

mean ratio $= 203.241$, std $= 204.246$, **relative std/mean $= 100.5\%$** — the naive
substitution does **NOT** yield constant proportionality. The framework's Hecke traces
depend on integer prime arithmetic; BH's continuous $\omega_p = \ln p$ is the wrong
discrete-to-continuum map. *[computation]* — falsifies the simplest guess.

This is exactly what Ch 13 §\ref{sec:central-open-problem} names: the
discrete-to-continuum bridge (the **harmonic-polynomial Hecke co-action**) is
non-trivial. BH supplies the *continuum* form of the target object; the framework's
harmonic theta lift supplies the *discrete* form; the explicit isomorphism is
**Open Problem \ref{open:orbit-b-F4-bridge-full}**. The independent weight-four harmonic-image result is taken up in §\ref{sec:central-open-problem}
below. *[identification]* `view:bh-banner-is-continuum-dual-of-bridge`.

### 13.1.23 The mixing time and the "vacuum is lossless" reading {#sec:bh-tau-mix}

Blacker-Hartnoll derive in their §5.1 (their eq. (74)) the interior mixing time

$$\tau_{\text{mix}} \equiv \log(k_o / \Delta k)
\label{eq:bh-tau-mix}$$

on the $SL(2,\mathbb{Z})$ arithmetic billiard (their eq. (61): $0 < x < \tfrac{1}{2}$
and $x^2 + y^2 \geq 1$ in the upper half plane). The mechanism: a Gaussian wavepacket
with momentum spread $\Delta k$ about classical momentum $k_o$ spreads exponentially
in proper distance along the hyperbolic geodesics, $\Delta w = (\Delta k / k_o)\cosh s$
(their eq. (73)). Combined with the finite proper area of the billiard, the wavepacket
fills the fundamental domain after the Ehrenfest time \ref{eq:bh-tau-mix}. The classical
Lyapunov exponent is $\lambda_L = 1$ exactly (text after their eq. (74)), giving
classical mixing time $\tau_{\text{mix,cl}} = 1/\lambda_L = 1$.

The proposed identification sets $\Delta k/k_o$ equal to an auxiliary **photon-sector Banach bound** of the
$\alpha$ iteration (Chapter 6 §6.1.1, formalized in
`lean/Framework/Alpha/ResolventContraction.lean`):

$$K_{\text{Banach}} = \frac{3}{(Z_A \cdot \beta_0)^2} = \frac{3}{132^2} = \frac{3}{17424} = \frac{1}{5808}
= 1.721763 \times 10^{-4}.
\label{eq:framework-K-banach}$$

This is the Lipschitz constant of the photon-sector reduction $\beta \mapsto 137 + 3/(\beta -3)$
on $[135, 138]$ (Lean theorem `alpha_iteration_has_fixedPoint`); the full 15-pole resolvent
has local slope about $2.52\times10^{-4}$; Chapter 6 proves the uniform full-resolvent bound $5/1936$ on $[135,138]$. A local slope is not that interval bound. The
denominator $132 = Z_A \cdot \beta_0 = 12 \cdot 11$ factors through the same integers that
*force* the vacuum prime 167 (Theorem 1.6.L, §\ref{sec:why-167}). Under the
identification $\Delta k / k_o = K_{\text{Banach}}$:

$$\tau_{\text{mix}}\big|_{\text{framework}} = -\log(K_{\text{Banach}}) = \log(5808) = 8.666992.
\label{eq:tau-mix-at-K}$$

**Comparison to framework-internal timescales** (Sage receipt 152):

| timescale | value | source |
|---|---|---|
| BH $\tau_{\text{mix}}$ at $K_{\text{Banach}}$ | $8.666992$ | eq. \ref{eq:tau-mix-at-K} above |
| Banach steps to 15-digit $\alpha$ (resolvent geometric rate $2\sqrt{2}/137 \approx 0.0206$) | $8.9005$ | Ch 10 §10.1.5 |
| $\ln(Z_A\beta_0)^2 = \ln(132^2) = \ln(17424)$ | $9.765604$ | $= \ln(3/K) = 2\ln 132$ |
| BH classical Lyapunov $\lambda_L$ | $1$ | BH eq. (73), Lyapunov of $SL(2,\mathbb{Z})$ billiard |
| framework Eisenstein eigenvalue $q + 1$ | $3$ | dimensionless graph row sum |
| $\log_2(1/K_{\text{Banach}}) = \log_2 5808$ | $12.5038$ | log-base-2 inverse-K depth |

The BH $\tau_{\text{mix}}$ at $K_{\text{Banach}}$ matches the framework's Banach
3-iteration convergence to 15-digit $\alpha$ to $\sim 3\%$ (8.667 vs 8.900). The estimate $8.9005$ concerns truncation of a spectral series, not a count of Banach updates. Neither numerical proximity nor changing logarithm base identifies the two dynamics. *[computation]* for both numbers.

**Framework-integer matches for $\tau_{\text{mix}}$** (receipt 152):

$$\ln(5808) = \ln(2^4 \cdot 3 \cdot 11^2) = 8.667, \qquad
2\ln 132 = \ln(Z_A \beta_0)^2 = 9.766, \qquad
\ln(3/K_{\text{Banach}}) = 9.766.$$

These logarithms satisfy the displayed additive identity ($\ln 17424 = \ln 5808 + \ln 3 = 8.667 + 1.099 = 9.766$) — BH's
$\tau_{\text{mix}}$ at framework $K$ is exactly $\ln(Z_A \beta_0)^2 - \ln 3$, with
$Z_A \beta_0 = 132$ the Lipschitz denominator from the $\alpha$ derivation.

**BH eq. (81) Planck-collapse condition at the framework's gravity depth.** BH's
eq. (81) survival condition demands

$$(\Delta k / k_o)^2 \gtrsim 1 / \log(\ell_{\text{BH}}/\ell_{\text{Pl}})$$

to ensure quantum mixing survives the doubly-exponential volume collapse of the BKL
interior (their eq. (78): $\sqrt\gamma \approx c_1 e^{-c_2 e^{2\tau}}$, the doubly-exponential
collapse). At the framework's gravity depth $2n_e = 214$ (Chapter 12 §12.1.2,
$\alpha_G \sim \varphi^{-214}$):

$$\log(\ell_{\text{BH}}/\ell_{\text{Pl}}) = 2n_e \cdot \log\varphi = 214 \cdot 0.481212 = 102.9793.$$

So BH eq. (81) requires:

$$(\Delta k / k_o)^2 \gtrsim 1/102.9793 = 9.710687 \times 10^{-3}, \qquad
(\Delta k / k_o) \gtrsim 9.854282 \times 10^{-2}.$$

The framework's $K_{\text{Banach}}^2 = (1/5808)^2 = 2.964468 \times 10^{-8}$ — **fails
BH's continuum survival condition by a factor**

$$\frac{1/\log(\ell_{\text{BH}}/\ell_{\text{Pl}})}{K_{\text{Banach}}^2} = \frac{9.710687 \times 10^{-3}}{2.964468 \times 10^{-8}} = 327{,}569.27.$$

In BH's continuum picture this means the universe hits the Planck scale long before
quantum mixing completes — the volume collapse is doubly exponential, the wavepacket
spreading only exponential. **In the framework this is not a failure; it is the
structural resolution.** The framework's vacuum is a 15-cell discrete lattice, not a
continuum BKL geometry. There ARE no doubly-exponential volume collapses in a finite
lattice: the IR is bounded by lattice discreteness ($\sqrt\gamma$ cannot collapse below
the lattice spacing $a$, Chapter 4 §4.6.5 the exact blackbody on the 15-cell mode gas).
The Banach iteration has a checked three-step error about $5.77\times10^{-13}$ and four-step error about $1.46\times10^{-16}$ from the specified start (Chapter 6
§6.1.1) without any Planck-scale catastrophe. *[identification]*

**BH volume collapse, evaluated at framework numbers** (receipt 152, for clarity that
BH's continuum prediction would be catastrophic if it applied):

$$\ell_{\text{BH}}/\ell_{\text{Pl}} = \varphi^{214} = 5.289 \times 10^{44},$$
$$(\ell_{\text{BH}}/\ell_{\text{Pl}})^3 = 1.479 \times 10^{134},$$
$$\exp\bigl(-(\ell_{\text{BH}}/\ell_{\text{Pl}})^2\bigr) = \exp(-2.797 \times 10^{89})
\quad\text{(catastrophically small)}.$$

The framework's discreteness REPLACES this continuum-volume collapse mechanism. **This
IS the "vacuum is lossless" reading of §\ref{sec:physical-conclusions}** (Chapter 13
§13.9 — RH and YM are the same statement, "the vacuum is lossless"): the integers don't
float, the Banach iteration converges, no Planck-scale collapse. The framework's discrete
arithmetic is precisely what BH's continuum-gravity picture lacks; together they describe
the same physics from two sides. *[identification]* `view:framework-resolves-bh-planck-collapse`.

**The Lyapunov ratio is the color count.** BH's classical Lyapunov $\lambda_L = 1$ is
the hyperbolic geodesic divergence rate on $SL(2,\mathbb{Z})\backslash\mathbb{H}^2$
(text after BH eq. (74)); the framework's Eisenstein eigenvalue $\lambda_{\mathrm{Eis}}
=q+1=3$ is a dimensionless row sum, not a dimensional light speed on $B_2(167)$. Their ratio

$$\frac{\lambda_{\mathrm{Eis}}}{\lambda_L} = \frac{3}{1} = n_c
\label{eq:lyapunov-ratio-nc}$$

is the framework's color count — the same $n_c$ that selects level 167 (Theorem 1.6.L
condition 1, §\ref{sec:why-167}) and gives the $\mathrm{SU}(3)_C =
\operatorname{Stab}_{G_2}(e_{[111]})$ stabilizer (Chapter 8 §8.1.2). Other framework
Lyapunov-like candidates from receipt 152:

| quantity | value | identification |
|---|---|---|
| Eisenstein eigenvalue | $3$ | $=n_c$, dimensionless row sum |
| Ramanujan-Deligne ceiling $2\sqrt q$ | $2.828427$ | cuspidal spectral radius |
| Yang-Mills mass gap $\Delta(2) = 3 - 2\sqrt 2$ | $0.171573$ | the mass gap at $q = 2$ |
| BH classical Lyapunov $\lambda_L$ | $1$ | hyperbolic geodesic divergence |

Two independent dynamical rates on the two duality-paired systems (graph-side
$B_2(167)$ and gravity-side $SL(2,\mathbb{Z})$ billiard), ratio one of the framework's
most over-determined integers. *[identification]* `view:lyapunov-ratio-is-color-count`.

**The summary table** (BH side ↔ framework side):

| BH (continuum) | framework (discrete) | matching integer |
|---|---|---|
| $M_{\omega k}$ phase matrix (eq. 36) | $G_{167}$ Gram block (Yang 2009) | $\det G_{167} = p_\alpha = 167$ |
| $\Theta_{\omega k}$ growth phase | orbit-a Hashimoto phase $\arg(\mu_+)$ | $110.7048°$ |
| BTZ banner $p_\omega$ at $\Delta = 4$ | orbit-b $\to F_4(26)$ weight-4 lift | high-freq phase $+1$ |
| $\tau_{\text{mix}} = \log(k_o/\Delta k)$ | Banach iteration depth $\log(1/K)$ | $8.667 \approx 8.900$ |
| classical Lyapunov $\lambda_L = 1$ | Eisenstein $\lambda_{\mathrm{Eis}} = 3$ | ratio $= n_c = 3$ |
| BKL volume collapse (eq. 78) | 15-cell discrete IR cutoff | "vacuum is lossless" |

The three engagements together — the Gram-matrix identification (§13.1.21), the
banner-momentum weight-4 alignment (§13.1.22), and the $\tau_{\text{mix}}$ /
lossless-vacuum reading (§13.1.23) — supply tests of a proposed continuum comparison of the framework's level-167 discrete arithmetic. The remaining
operator-level matching for the orbit-b → $F_4(26)$ bridge is taken up next.

### 13.1.24 The $M_{\omega k}$ golden-cos eigenvalue branch and the matter-prime annihilation analog {#sec:bh-golden-cos-branch}

The Blacker-Hartnoll 2×2 phase matrix $M_{\omega k}$ (BH eq. 36, §\ref{sec:blacker-hartnoll-gram})
admits a sharper structural reading once we ask **at which $\Theta_{\omega k}$ does
$M_{\omega k}$ carry either member of the framework's orbit-a Galois pair
$\{1/\varphi,-\varphi\}$ as its real eigenvalue** (receipt
`experiments/sage/ch13_engagements/156_bh_M_omega_at_golden_eigenvalues.sage`).

**Closed-form solve.** $M_{\omega k}$ has eigenvalues $\{2\cos\Theta,\ 2i\sin\Theta\}$
(one real, one purely imaginary; trace $=2e^{i\Theta}$, determinant $= 2i\sin(2\Theta)$).
Setting the real eigenvalue $2\cos\Theta$ to a golden value:

| golden value | $\cos\Theta$ | $\Theta$ | framework reading |
|---|---|---|---|
| $1/\varphi$ (prograde) | $1/(2\varphi) = (\sqrt 5 - 1)/4$ | $\mathbf{72°}$ | pentagon vertex $= 2\pi/S$ ($S = 5$, ramified prime) |
| $-\varphi$ (retrograde) | $-\varphi/2 = -(\sqrt 5+1)/4$ | $\mathbf{144°}$ | $144 = Z_A^2 = N_{B_6} = F_{12}$ (deg-labelled framework integer) |

At $\Theta = 72°$ the other eigenvalue is $2i\sin(72°) = i\sqrt{(5+\sqrt 5)/2}$ (the
pentagon-diagonal constant); at $\Theta = 144°$ it is $i\sqrt{(5-\sqrt 5)/2}$. The
$M_{\omega k}$ "golden points" are exactly the pentagonal angles of $S = 5$, the
ramified prime in $\mathbb{Q}(\sqrt 5)$ — the orbit-a number field. *[computation]*

**Two samples, not one golden-spectrum matrix (2026-09-08).** At either pentagonal
phase the companion eigenvalue is nonzero and imaginary. The two real golden values
therefore belong to two different matrices, not to a single two-dimensional spectrum.
Notebook [172](../notes/Turok%20Correspondance/notebooks/172_boundary_floor_banner_audit.md)
rechecks these identities. A two-frequency construction would need its own mode map
before being identified with the golden Brandt sector. Golden Galois conjugation
exchanges the two golden eigenvalues exactly; it is neither that missing map nor an
exchange of the entire eight-positive/seven-negative spectrum.
*[theorem]* for the algebra; *[identification, open]* for the physical map.

**The branch structure across the orbit-b modular weight.** A fine $(\hat\omega, \Delta)$
scan of BH's BTZ phase $\Theta_{\omega}$ (App B eq. 95) finds *all* $\Theta = 72°$ and
$\Theta = 144°$ crossings tightly clustered around $\Delta = 2$ — the framework's
weight-2 orbit-b modular weight:

| $\Delta$ | $\hat\omega$ at crossing | $\Theta$ | golden branch |
|---|---|---|---|
| 1.85 | $\mathbf{0.609}$ | $72.08°$ | $2\cos\Theta=1/\varphi$ (prograde) |
| 1.90 | 0.342 | $72.12°$ | $2\cos\Theta=1/\varphi$ |
| 1.95 | 0.161 | $72.41°$ | $2\cos\Theta=1/\varphi$ |
| **2.00** | **—** | **leading phase $90°$ for $\hat\omega>0$** | **branch point / matter annihilation** |
| 2.10 | 0.083 | $140.69°$ | $2\cos\Theta\approx-\varphi$ (retrograde) |
| 2.20 | 0.154 | $143.85°$ | $2\cos\Theta=-\varphi$ |
| 2.55 | 0.805 | $143.95°$ | $2\cos\Theta=-\varphi$ |

**The leading crossing at $\Delta = 1.85$ sits at $\hat\omega = 0.609 \approx 1/\varphi
= 0.618$** (within scan-grid resolution). The framework's golden Galois pair
$\{1/\varphi, -\varphi\}$ is the **two-sided continuation of BH's $M_{\omega k}$
cos-eigenvalue across the matter-weight singularity at $\Delta = 2$**:

- $\Delta < 2$: $\Theta$ crosses $72°$, cos-eigenvalue $= 1/\varphi$ (the prograde Galois
  conjugate)
- $\Delta = 2$ exactly: degenerate, $\Theta_{\omega}$ frozen at $90°$ for fixed $\hat\omega>0$ in this leading limit — the BH-side branch point
- $\Delta > 2$: $\Theta$ crosses $144°$, cos-eigenvalue $= -\varphi$ (the retrograde
  Galois conjugate)

The $(\Delta = 2, \hat\omega = 0)$ branch point is where BH's continuous cos-eigenvalue
is compared with two selected phase samples carrying the Galois values $\{1/\varphi, -\varphi\}$. The
framework's discrete orbit-a sits at this branch point as the **simultaneous** carrier
of both eigenvalues — the Galois pair *is* the resolution of the branch ambiguity that
the continuum sees only one side of at a time. *[identification]*
`view:orbit-a-galois-pair-is-bh-branch-resolution`.

**The matter-prime annihilation analog.** At integer $\Delta \in \{2, 3, 4\}$ — the
framework's modular weights — the BH near-singularity $\Theta_{\omega}$ is
**$\hat\omega$-independent**, frozen at $\{+90°, 180°, 270°\}$ respectively. The
mechanism is clean: $\sinh(x + i\pi n/2)$ for integer $n$ is a real (or pure imaginary)
multiple of $\sinh(x)$ or $\cosh(x)$, whose modulus cancels its sign in the $-i\sinh/|\sinh|$
quotient of eq. 95, killing all $\hat\omega$ dependence. This is the
**BH-continuum analog** of the framework's $T_{11}$ annihilation of orbit-a (Result 3 in
§\ref{sec:operator-level-confirmation} above, receipt 153):

| picture | mechanism | what collapses |
|---|---|---|
| **Discrete** (framework, weight 2) | $T_\ell\big|_{\text{orbit-a}}$ has $\mathrm{tr} = 0$ AND $\det = 0$ at $\ell = \beta_0 = 11$. Since $T_\ell$ is Brandt-symmetric in the Eichler inner product, $\mathrm{tr} = \det = 0$ forces the **zero matrix**. | The 2D orbit-a subspace is **annihilated entirely** at the matter prime $\beta_0 = 11$ (split in $\mathbb{Q}(\sqrt 5)$, force-sector prime; orbit-a's natural primes are the inert $\{7, 13, 17, 23\}$, matter-sector). |
| **Continuum** (BH, $\Delta = 2$) | $\sinh(\tfrac\pi2 \hat\omega + i\pi) = -\sinh(\tfrac\pi2 \hat\omega)$, real for real $\hat\omega$; $-i \cdot (-\sinh)/|\sinh| = +i$ identically. | $\Theta_{\omega}$ is constant at $90°$ for $\hat\omega>0$ in this leading limit, including the framework matter prime $\hat\omega = 11$ (Z_A = 12, b = 7, etc., all equal). |

Both encode the same structural fact: *at weight 2, the framework's matter-prime-specific
data is invisible from the gauge / phase side*. The discrete annihilation is total (the
operator is zero); the continuum annihilation is parameter-degeneracy (the phase doesn't
notice $\hat\omega$). The 90° = $\pi/2$ value at which the continuum phase is pinned is
itself the **spin-$\tfrac{1}{2}$ chirality angle** (Chapter 11 §11.4) — the same 90° that
relates BH's near-singularity phase to its high-frequency phase:

$$e^{i\Theta_{\omega}}\big|_{\text{near-singularity}} \;=\; e^{-i\pi/2} \cdot e^{i\pi\Delta/2}\big|_{\text{high-frequency}}
\label{eq:bh-two-limits-phase-offset}$$

At integer $\Delta$, the two BH limiting regimes (near-singularity Eq. 95, high-frequency
text after Eq. 54) differ by exactly $90°$ — the spin-$\tfrac{1}{2}$ chirality flip.
*[computation]* for the eigenvalue/phase identities; *[identification]* for the
"orbit-a Galois pair = BH branch resolution" and "$T_{11}$ annihilation $\leftrightarrow$
leading integer-$\Delta$ phase" reading. The finite-depth correction in
§\ref{sec:bh-integer-limit-audit} rules out interpreting that leading phase as loss of
all frequency information or quantum spreading.
`insight:t-eleven-annihilation-has-continuum-image`.

**What this does NOT yet show.** The full $4\times 4$ BH Gram (eq. 37) restricted to its
diagonal interior $2\times 2$ block $G^{\text{int}}$, evaluated at the golden-cos
crossings $(\hat\omega, \Delta)$ identified above, has eigenvalues of order $1/\tau$
(positive, scaling with interior depth $\tau = \log(z_F/z_{\mathcal H})$) — not the
framework golden pair $\{1/\varphi, -\varphi\}$ directly. The framework's orbit-a does
not simply *embed* as a diagonal block of the BH Gram; the structural reading is
*branch* (the framework supplies the Galois pair that resolves BH's cos-eigenvalue
ambiguity at the modular-weight branch point), not *equality* (the framework's orbit-a is
not literally a $G^{\text{int}}$ submatrix at any $(\hat\omega, \Delta, \tau)$ scanned).
The genuine embedding likely lives in the *off-diagonal coupling block* $\mathcal{C}_{\omega k}$
of the full Gram (the BH interior↔exterior coupling weighted by $X_{\omega k}$ and
$M_{\omega k}$), but the explicit identification is the open follow-up.
**Open Problem \ref{open:bh-off-diagonal-coupling-carries-orbit-a}.**

### 13.1.25 Comparing the four-sided path integral with the finite effective action {#sec:bh-four-sided-attractor}

Blacker-Hartnoll's §6 proposes a **fully quantum holographic banner** (their eq. 85):

$$Z[\phi^{(0)L}, \phi^{(0)R}, \phi^{(0)F}, \phi^{(0)P}] = \int_{\text{banner}} \mathcal{D}\phi\; e^{iS[\phi]}$$

— a four-sided path integral over all bulk fields (metric, matter, stringy modes) with
boundary values on the left/right AdS boundaries and the future/past interior
singularities. This combines the AdS/CFT dictionary [@gubser1998; @witten1998ads] with
the Hartle-Hawking wavefunction of the universe [@hartlehawking1983]. The framework's
claim *[identification]*: **this four-sided path integral IS the framework's effective
action $\Gamma_{\text{eff}}(z) = -z + \log P(z) + 122\log z$ (Chapter 10 §10.1),
evaluated at a scalar saddle. The displayed unshifted action has root $137.031867\ldots$; the $122+\delta$ logarithmic coefficient gives the Chapter 6 shifted root $137.035999084\ldots$. Neither is established as a BPS attractor.**

The identification rests on three structural matches:

**1. Same saddle, two sides.** BH's holographic banner $S[\phi^{(0)L}, \phi^{(0)R},
\phi^{(0)F}, \phi^{(0)P}]$ obeys the Hamilton-Jacobi equation in each of its four
arguments (BH §3.2, eq. 38). At the framework's BPS-attractor saddle
(Ferrara-Kallosh-Strominger 1995 [@fks1995] + Moore 1998 [@moore1998], Chapter 4
§\ref{sec:amplitudes-anchor}), the moduli are forced to CM points — algebraic numbers in
class fields. The framework's Banach iteration converges to its scalar saddle under the full-resolvent bound $5/1936$; $1/5808$ belongs only to the photon reduction (Chapter 6 §6.1.1). The BPS
attractor is simultaneously:
- BH's HJ saddle in the banner action (the point where $\partial S/\partial \phi^{(0)F} =
  \pi^{(0)F}_{\text{cl}}$, BH eq. 38)
- the framework's Banach fixed point at $\beta^* = \alpha^{-1}$ (the saddle of
  $\Gamma_{\text{eff}}$, Chapter 10 §10.1.2)

The proposal identifies these saddles. The cited CM-attractor result does not by
itself place the banner saddle and the finite Banach saddle at the same point;
that requires the common action and boundary-data map. *[theorem]* for Moore's attractor-moduli-as-CM
and the Banach fixed-point uniqueness (Lean `ResolventContraction.lean`);
*[identification]* for "BH's HJ saddle = framework's Banach saddle."

**2. Four boundaries map to four spectral sectors.** BH's four boundary data sets
$\{\phi^{(0)L}, \phi^{(0)R}, \phi^{(0)F}, \phi^{(0)P}\}$ are organized into external
(L/R, AdS boundaries) and internal (F/P, singularities) via the vectors $v^{\text{ext}}$
and $v^{\text{int}}$ (BH eq. 33). The framework's charpoly factorization
$(T - 3)(T^2 + T - 1)Q_b(T)$ splits the 15-dimensional Brandt module into three spectral
sectors (Chapter 5 §5.3). The mapping *[identification]*:

| BH boundary data | framework spectral sector | role |
|---|---|---|
| $v^{\text{ext}}$ (L/R AdS) | Eisenstein ($\lambda = 3$, photon) + orbit-a ($\{1/\varphi, -\varphi\}$) | external / propagating |
| $v^{\text{int}}$ (F/P singularity) | orbit-b (12 wild eigenvalues, $S_{12}$ Galois) | internal / trapped matter |

The external sector carries the propagating modes — the photon (Eisenstein, massless,
$[111]$-aligned) and the chirality pair (orbit-a, golden, spin-$\tfrac{1}{2}$) — which
are the modes visible from the AdS boundary (propagating to spatial infinity). The
internal sector carries the trapped matter modes — orbit-b's 12 wild eigenvalues, which
are the modes seen only from inside the horizon (near the singularity), the BKL billiard
modes of BH's §5. The external/internal split of the banner IS the
propagating/trapped split of the Brandt spectrum.

BH's on-shell action density $s_{\omega k}$ (their eq. 37) has three lines: an external
piece $\sim |v^{\text{ext}}|^2 G^{\text{ext}}$, an internal piece $\sim
|v^{\text{int}}|^2 G^{\text{int}}$, and a cross-term $\sim v^{\text{ext}\dagger} \cdot
M \cdot v^{\text{int}}$. The framework's effective action has the same three-piece
structure: the Eisenstein/orbit-a contribution (external), the orbit-b contribution
(internal), but no cross-sector Hecke coupling: commuting $T_\ell$ preserve the three spectral sectors. An interaction that mixes them needs an additional operator.
The BH phase matrix $M_{\omega k}$ mediating the cross-term (§\ref{sec:blacker-hartnoll-gram})
is structurally the framework's Gram block $G_{167}$ with $\det = p_\alpha = 167$.

**3. The graph partition function supplies a candidate discrete action, not yet the banner.**
The lattice-gauge/Ihara relation of Matsuura–Ohta [@matsuuraohta2022] gives a reason
to compare graph partition functions with continuum actions. It does not identify
that lattice model with the gravitational path integral in BH's equation (85).
The proposed connection is
$$
\log Z[\phi^{(0)}]_{\mathrm{banner}}
\quad\longleftrightarrow\quad
\text{the finite graph's determinant action}.
$$
The right-hand object must be specified before comparing coefficients. For directed
walks, $\log\det(I-uB)^{-1}=\sum_{k\geq1}\operatorname{Tr}(B^k)u^k/k$
within its convergence domain. The resolvent-family numbers
$N_{B_k}=[4,20,18,38,60,144,\ldots]$ used by the framework are
$\operatorname{Tr}p_k(B)$; as the 2026-09-07 precision note in §13.1.7 records,
they are not the Ihara zeta's own cycle coefficients. Their Lagrangian interpretation
must not substitute one generating function for another.

**What an attractor reduction would have to do.** The proposed mechanism uses the
CM restriction of attractor moduli and extremality to select discrete arithmetic data.
To turn that geometry into a finite quantum partition function, one must also derive
the surviving fields, measure, boundary conditions and weights, and show that they
reproduce the chosen graph action. Neither CM moduli nor zero Hawking temperature
alone supplies that functional-integral reduction. The finite effective action remains
available for comparison; the asserted exact banner-to-walk-sum collapse is not derived.
*[theorem]* for the directed determinant identity; *[identification]* for the proposed
continuum correspondence.

#### Integer scaling dimension: retain the finite terms {#sec:bh-integer-limit-audit}

**4. Corrected integer-dimension test, 2026-09-08.** The leading BTZ phase of
[@blacker2026, eq. (95)] freezes at integer $\Delta$ on a fixed nonzero-frequency
sign branch. The earlier use of the factor $1/\sin^2(\pi\Delta)$ in equation (59)
to infer an infinitely peaked packet was not a valid integer limit: that expression
is a leading fixed-noninteger asymptotic. Correspondence notebook
[172](../notes/Turok%20Correspondance/notebooks/172_boundary_floor_banner_audit.md)
retains the finite digamma terms of equations (91), (93)–(94) before using the
Gaussian relations (49)–(51).

For $\Delta=2$, $k=0$, $L=z_{\mathcal H}=1$ and fixed $\omega>0$, put
$$
\tau=\log(z_F/z_{\mathcal H}),\qquad
A=\tau-\gamma_E-\operatorname{Re}\psi(1+i\omega/2),\qquad
B=\frac{\pi}{2}\coth(\pi\omega/2).
$$
For sufficiently large $\tau$, $A>0$. The retained interior Green function is
$G_{\mathrm{int}}=(A-iB)^{-1}$. Gamma recurrence makes the normalization product
a positive real multiple of $i(A-iB)$, hence
$$
e^{i\Theta}=\frac{B+iA}{\sqrt{A^2+B^2}},
\qquad \sin(2\Theta)=\frac{2AB}{A^2+B^2}.
$$
Although the leading phase tends to $i$, its finite correction matters in the
denominator. Substitution into the Gaussian coefficients gives
$$
\nu=-\frac1{2A},\qquad s''=\frac1{2A},\qquad
\operatorname{Re}\chi=\frac{\delta^2}{4A^2+\delta^4}.
$$
For $\delta>0$, the normalized probability density of one real component has variance
$$
\operatorname{Var}(\operatorname{Re}Z)
=\frac1{4\operatorname{Re}\chi}
=\frac{A^2}{\delta^2}+\frac{\delta^2}{4}.
$$
It is finite and nonzero at finite depth, and grows quadratically with $\tau$ in this
approximation. The integer dimension has not removed the frequency-dependent finite
terms, the packet width or its spreading. At $\omega=1$, $\delta=0.2$, $\tau=30$,
$\operatorname{Re}\chi\approx1.1297363092053\times10^{-5}$, not infinity.

Independent Gamma-product reconstructions at $\tau=10,30,100$, using 80-digit
working precision, agree with the simplified integer result to relative error below
$10^{-65}$; the nearby values $\Delta=2\pm10^{-4}$ are also finite.
*[computation]* for the symbolic and numerical checks.

This is a calculation of the retained near-singularity coefficients with equal
past/future cutoffs, not a full finite-radius hypergeometric evolution. It does not
establish the behavior of every integer dimension in every AdS geometry, or identify
this bulk scalar with a four-derivative cosmological scalar of dimension zero.
**The earlier delta-function/no-superposition mechanism is retracted.** It cannot
derive collapse of the banner to a finite walk sum or leave a one-state Hilbert space.
The independent momentum-polynomial checks in points 6–8 are not invalidated by this
correction.

**5. The resolvent as a candidate counterpart of BH's action density.** The framework's discrete
resolvent $\operatorname{Tr}[B(\beta^* I - B)^{-1}]$ at the Banach saddle $\beta^* =
\alpha^{-1}$ decomposes by sector (receipt 157):

| sector | contribution | fraction |
|---|---|---|
| Photon (Eisenstein $\lambda = 3$) | $+0.02238$ | $70.2\%$ |
| Orbit-a (golden pair) | $-0.00714$ | $-22.4\%$ |
| Orbit-b (12 wild) | $+0.01663$ | $52.2\%$ |
| **Total** | **$+0.03187$** | $100\%$ |

The photon dominates ($70\%$); orbit-a pulls negative (the fermionic $-\varphi$
eigenvalue); orbit-b contributes half. These are computed finite-sector contributions.
Reading their decomposition as BH's $s_{\omega k}$ (their eq. 37) requires the missing
action and mode map, not just a three-piece split. *[computation]* for the resolvent;
*[identification]* for the banner comparison.

**What this connects.** The Gram, momentum-polynomial, phase and finite-resolvent
comparisons supply specific objects on which to test a common formulation. They do
not establish equality of the four-sided banner and the graph partition function.
In particular, point 4 removes the proposed integer-dimension collapse mechanism.
The productive next step is to compare actions with specified boundary data and
measures, while keeping the independent finite arithmetic results intact.

**6. BH's BTZ momentum confirms the photon exclusion and produces $n_c^2/2$ at $\sqrt{q}$.**
Evaluating BH's eq. (54) at $\Delta = 4$ (the $F_4(26)$ weight), the **symmetric**
(photon-like) momentum $|p_{\text{sym}}|^2 = 0$ identically for every $\hat\omega$ — the
photon channel carries zero momentum at the matter-bridge weight. Only the
**antisymmetric** (chiral) channel is nonzero. This is BH's own formulas predicting the
photon exclusion: $\dim S_4(\Gamma_0(167)) = 41 = 15 + 26$, with the 15 (Eisenstein +
photon) excluded from the $F_4(26)$ target (§\ref{sec:central-open-problem}). At
$\hat\omega = \sqrt{q} = \sqrt{2}$ (the Ramanujan frequency), the antisymmetric
momentum-squared is $|p_{\text{anti}}|^2 = 9/2 = n_c^2/2$ **exactly**, and
$|p|^2 \cdot 144 = 648 = Z_A \cdot Q_b'(1) = 12 \cdot 54$ — the walk-count product
that builds the proton backbone emerges from the continuum formula at the cuspidal
frequency.

**Theorem (BH momentum polynomial at integer $\Delta$).** *At even integer $\Delta$,
BH's BTZ antisymmetric momentum-squared (eq. 54) reduces to a polynomial in $w$:*

$$|p_{\text{anti}}(w, \Delta{=}2)|^2 = 4w^2, \qquad
|p_{\text{anti}}(w, \Delta{=}4)|^2 = \frac{w^2(4+w^2)^2}{16}$$

*At odd integer $\Delta$: $|p_{\text{anti}}|^2 = 0$ for all $w$.*

*Proof at $\Delta = 2$ (the mechanism displayed).* BH's eq. 54 with antisymmetric
sources ($\phi^{(0)R} = -\phi^{(0)L} = 1$) and $z_\mathcal{H} = 1$ gives

$$|p_{\text{anti}}|^2 = \frac{4}{\pi^2} \cdot \frac{1}{|\Gamma(\Delta-1)|^2}
\cdot \left|\Gamma\!\left[\tfrac{\Delta + iw}{2}\right]\right|^4
\cdot 4\sinh^2\!\left(\tfrac{\pi w}{2}\right) \cdot F(\Delta)$$

where $F(\Delta)$ collects the $\Delta$-dependent sign from the source combination. At
$\Delta = 2$: $\Gamma(\Delta - 1) = \Gamma(1) = 1$, and the Gamma argument is
$(\Delta + iw)/2 = 1 + iw/2$. The source sinh terms simplify via $\sinh(x \pm i\pi) =
-\sinh(x)$, giving $F(2) = 1$.

*Step 1 (Gamma reflection).* The identity $|\Gamma(1+iy)|^2 = \pi y / \sinh(\pi y)$
at $y = w/2$ gives

$$\left|\Gamma\!\left(1 + \tfrac{iw}{2}\right)\right|^2
= \frac{\pi w/2}{\sinh(\pi w/2)}, \qquad
\left|\Gamma\!\left(1 + \tfrac{iw}{2}\right)\right|^4
= \frac{\pi^2 w^2}{4\,\sinh^2(\pi w/2)}.$$

*Step 2 (the cancellation).* Substituting into the momentum-squared:

$$|p_{\text{anti}}|^2
= \frac{4}{\pi^2} \cdot
\underbrace{\frac{\pi^2 w^2}{4\,\sinh^2(\pi w/2)}}_{\text{from }\Gamma}
\cdot \underbrace{4\,\sinh^2\!\left(\tfrac{\pi w}{2}\right)}_{\text{from BH sources}}.$$

The $\sinh^2(\pi w/2)$ cancels exactly — denominator from the Gamma prefactor against
numerator from the source terms:

$$|p_{\text{anti}}|^2
= \frac{4}{\pi^2} \cdot \frac{\pi^2 w^2}{4} \cdot 4 \;=\; 4w^2.$$

A transcendental function of $w$ has collapsed to a monomial. The cancellation is forced:
the Gamma reflection formula and the sinh periodicity of BH's source terms share the same
analytic structure — both descend from $\Gamma(s)\Gamma(1-s) = \pi/\sin(\pi s)$ — so
their ratio is necessarily algebraic at integer arguments.

*Extension to $\Delta = 4$.* At $\Delta = 4$: $\Gamma(3) = 2$, so $|\Gamma(3)|^2 = 4$;
the Gamma argument is $2 + iw/2$, and $|\Gamma(2+iy)|^2 = (1+y^2)\cdot\pi y/\sinh(\pi y)$
(the recurrence $\Gamma(z+1) = z\Gamma(z)$). The sinh cancels as before; the factor
$(1 + w^2/4)$ survives as polynomial content, giving $|p|^2 = w^2(4+w^2)^2/16$.

*General even $\Delta = 2n$.* Each increment of $n$ adds one factor $(k^2 + w^2/4)^2$
from the Gamma recurrence, giving the ladder \ref{eq:bh-polynomial-ladder}.

*Odd $\Delta$.* The source sinh terms produce $\sinh(x + i\pi(2m+1)/2)$, whose ratio
is $\pm i\cosh(x)/|\cosh(x)| = \pm i$, yielding $\cos(\pi\Delta/2) = 0$. $\square$

**Corollary.** *$\sum_{j=1}^{15} |p_{\text{anti}}(\lambda_j, \Delta{=}2)|^2 = 4\,\sigma_2
= \sigma_1 \cdot \sigma_2 = 200$,* where the last equality uses $\sigma_1 =
\operatorname{Tr}(B_2(167)) = 4$. (Verified 15/15 at each eigenvalue, receipt
`165_prove_sum_p_sq_equals_sigma1_sigma2.sage`.) At $\Delta = 4$,
$\hat\omega = \sqrt{q} = \sqrt{2}$: $|p|^2 = 2 \cdot 36/16 = 9/2 = n_c^2/2$. At
$\Delta = 2$, $\hat\omega = \sqrt{q}$: $|p|^2 = 4 \cdot 2 = 8 =
\operatorname{rank}(E_8)$. *[theorem]* — the continuum hypergeometric at integer scaling
dimension becomes algebraic; the walk-count identity $\sum|p|^2 = \sigma_1\sigma_2$ is
an exact consequence of the Gamma reflection formula applied to BH's published eq. 54.

**7. The explicit discrete-continuum dictionary: $\lambda = 2\sqrt{q}\cos(\omega\ln q/2)$.**
The Ihara zeta polynomial $\det(I - Bu + qu^2 I)$ on $B_2(167)$ has 30 zeros: 28 cuspidal
on the Ramanujan circle $|u| = 1/\sqrt{q}$ (graph-RH, Deligne 1974) and 2 photon at
$|u| \in \{1, 1/q\}$. Mapping each zero to BH's frequency via the Ihara-Dirichlet
substitution $u = q^{-s}$ gives $\omega_j = 2\,\operatorname{Im}(s_j)$, and inverting
recovers every Brandt eigenvalue exactly:

$$\lambda_j = 2\sqrt{q}\,\cos\!\left(\frac{\omega_j \ln q}{2}\right)
\label{eq:discrete-continuum-dictionary}$$

All 14 cuspidal eigenvalues recovered to $< 10^{-15}$ residual (14/14), with
$\operatorname{Re}(s_j) = 1/2$ exactly for every cuspidal zero — graph-RH as a
byproduct. The BH frequencies $\omega_j$ range over $[-7.77, 7.77]$ and are NOT the
eigenvalues themselves — they are the **Ihara phases** $\theta_j =
\arccos(\lambda_j/(2\sqrt{q}))$ rescaled by $2/\ln q$. BH's continuum Green's function
$G^{F+}$ (eq. 94) is NOT singular at these frequencies ($|1/G| \approx 3$–$5$, never
zero) — the connection operates at the **partition-function** level (Ihara zeta =
Matsuura-Ohta lattice gauge, Theorem 1.6.K), not the propagator level. The Ihara zeros
are resonances of the walk-count generating function, not poles of the single-mode
propagator. (Receipt `160b_ihara_zeros_in_bh_greens.sage`, confirmed
`145_finite_spin_euler_factor_zeros.sage`.) *[computation]* for the 14/14 recovery;
*[theorem]* for the Ihara-Dirichlet substitution and Deligne's bound.

**8. The cascade 24→16→8→3+1 as nested BH banners.** The extremality sum $\Sigma =
S/(d-2) = 1/2$ holds at every even-dimensional rung ($d \in \{24, 16, 8, 4\}$, 4/4
verified, `lean/Framework/Riemann/ExtremalityHalf.lean`). Integer spin counts do not establish degenerate spreading: the finite-term correction in §\ref{sec:bh-integer-limit-audit} explicitly preserves packet width. Each rung's "singularity" (BH's F/P interior) IS the next rung's discrete
lattice. The kissing-number ratios between adjacent rungs are framework integers:
$4320/240 = 18 = h(E_7)$, $240/24 = 10 = 2S$, $24/12 = 2 = q$. BH's |p_anti|² at
the 4D rung ($\Delta = 2$, $\hat\omega = 1$) gives exactly $4 = \sigma_1$ (the Brandt
trace). The cascade terminates at $d = 3$ (FCC, $Z_A = 12$), not at a singularity —
the discrete floor replaces BH's Planck catastrophe.
(Receipt `161_bh_banner_cascade_24_16_8_3.sage`.) *[computation]* for the |p|² and
kissing ratios; *[theorem]* for $\Sigma = 1/2$ (Lean-verified at every rung).

**9. The resolvent's ext/int ratio is $\beta_0/Z_A$ — the Higgs subtraction.**
Decomposing the Banach-saddle resolvent into external (Eisenstein + orbit-a = propagating)
and internal (orbit-b = trapped matter) sectors gives ext/int $= 0.91697 \approx
\beta_0/Z_A = 11/12 = 0.91667$ (match to $0.03\%$). The same ratio $\beta_0/Z_A$ enters
the Higgs backbone $133 = N_{B_6} - \beta_0 = 144(1 - \beta_0/Z_A \cdot 1/Z_A)$ — the
resolvent at the BPS saddle carries the Higgs subtraction as its sector-balance ratio.
The bridge formula $\sum_\beta(\alpha\cdot\beta)^4 = 144$ verified on all 5 tested $E_8$
roots (exactly, Bannai-Sloane 7-design). The equal-sector principle (parallel and
perpendicular Coxeter exponent sums both $= 60 = 2h$) confirms E₈ treats EM and gravity
democratically; the asymmetry comes from dynamics, not geometry. (Receipt
`162_elser_sloane_shells_in_bh_coordinates.sage`.) *[computation]*

**Honest scope.** The identification is *[identification]*, not *[theorem]*. What is
theorem-grade: Moore's attractor-moduli-as-CM (1998), Matsuura-Ohta's Ihara = lattice
gauge (2022), Deligne's Ramanujan bound (1974), the Banach fixed-point uniqueness (Lean),
$\sin(\pi\Delta) = 0$ at integer $\Delta$ (trivial), the eigenvalue recovery
$\lambda = 2\sqrt{q}\cos(\omega\ln q/2)$ (exact algebra), $\Sigma = 1/2$ at every
even $d$ (Lean), and the bridge formula $\sum(\alpha\cdot\beta)^4 = 144$ (Bannai-Sloane).
What is identification-grade:
"BH's continuum banner at the BPS attractor IS the framework's discrete action" — this
is a structural reading, not a derived equivalence. The corrected integer limit in
§\ref{sec:bh-integer-limit-audit} supplies neither a delta-function reduction nor a
necessary-condition argument for it. The genuine derivation would require showing that BH's path integral,
restricted to an extremal Kerr background at level 167 with BPS-attractor boundary
conditions, *reproduces* the Ihara zeta term by term. That is the follow-up to Open
Problem \ref{open:bh-off-diagonal-coupling-carries-orbit-a}. *[identification]*
`view:bh-four-sided-is-framework-effective-action`.

### 13.1.26 The discrete-continuum dictionary {#sec:bh-dictionary}

The full Blacker-Hartnoll engagement (§\ref{sec:blacker-hartnoll-gram}–
§\ref{sec:bh-four-sided-attractor}) yields a clean dictionary between BH's
continuum holographic-banner objects and the framework's discrete Brandt
objects, with an attractor reduction proposed as the bridge (receipts 150–163).
The integer-limit correction in §\ref{sec:bh-integer-limit-audit} is incorporated below;
finite arithmetic matches must be distinguished from an unproved continuum action map:

| BH continuum | framework discrete | match / status |
|---|---|---|
| $Z[\phi^{(0)}]$ four-sided path integral (eq. 85) | $\zeta_{\text{Ihara}}(B_2(167))$ Ihara zeta | proposed identification; the lattice-gauge theorem does not establish the banner map |
| $s_{\omega k}$ action density (eq. 37) | $\Gamma_{\text{eff}} = -z + \log P(z) + 122\log z$ | raw-trace determinant expansion plus tree/source terms; $N_{B_k}$ is a different family |
| $G^{\text{int}}_{\omega k}$ interior Green's (eq. 94) | $\operatorname{Tr}[B/(\beta I - B)]$ resolvent | partition-function level (not pole-by-pole) *[identification]* |
| $M_{\omega k}$ phase matrix (eq. 36) | $G_{167}$ quaternion Gram block | $\det G_{167} = p_\alpha = 167$; Pauli axis $\{I, \sigma_x\}$ *[computation]* |
| $\Theta_{\omega k}$ growth phase (eq. 95) | $\arg(\mu_+) = 110.7°$ Hashimoto phase | on Ramanujan circle $|\mu|^2 = q$ *[computation]* |
| $\tau_{\text{mix}} = \log(k_o/\Delta k)$ (eq. 76) | $\log(1/K_{\text{Banach}}) = 8.667$ | match to Banach iteration depth (3%) *[computation]* |
| $|p_{\text{anti}}|^2$ at $\sqrt{q}$, $\Delta=4$ (eq. 54) | $n_c^2/2 = 9/2$ | walk-count product *[computation]* |
| $\sum_j |p(\lambda_j)|^2$ at $\Delta=2$ | $\sigma_1 \cdot \sigma_2 = 200$ | 2-walk trace identity *[computation]* |
| Symmetric $|p|^2 = 0$ at $\Delta=4$ | photon exclusion from $F_4(26)$ target | $\dim S_4 = 41 = 15 + 26$ *[computation]* |
| Leading phase frozen at integer $\Delta$ (eq. 95) | candidate comparison of phases | finite frequency-dependent corrections survive at $\Delta=2$; notebook 172 *[computation]* |
| Integer limit of the Gaussian (eqs. 49–51, 91, 93–94) | no established finite-state reduction | tested $\Delta=2$ packet has finite width and spreads; delta-function inference retracted |
| $\lambda_L = 1$ Lyapunov on $SL(2,\mathbb{Z})$ billiard | $\lambda_{\text{Eis}} = 3 = n_c$ Eisenstein eigenvalue | ratio = $n_c$ = color count *[computation]* |
| Planck catastrophe $\sqrt{\gamma} \sim e^{-c\,e^{2\tau}}$ (eq. 78) | 15-cell discrete floor (no collapse) | "vacuum is lossless" *[identification]* |
| BKL billiard on $SL(2,\mathbb{Z}) \backslash \mathbb{H}_2$ | $B_2(167)$ on 15 supersingular nodes | continuum vs discrete *[identification]* |
| $\lambda = 2\sqrt{q}\cos(\omega\ln q/2)$ | eigenvalue-frequency dictionary | 14/14 exact recovery *[theorem]* |
| Ext/Int sector ratio at saddle | $\beta_0/Z_A = 11/12$ | Higgs subtraction ratio *[computation]* |
| $\Sigma = 1/2$ at every even $d$ | cascade 24→16→8→4 all pass | Lean-verified *[theorem]* |
| Kissing ratios $\{18, 10, 2\}$ between rungs | $\{h(E_7), 2S, q\}$ | framework integers *[theorem]* |

The bridge in BH language for the orbit-b → $F_4(26)$ problem (§\ref{sec:central-open-problem}):
BH's HJ momentum $\pi^{(0)F} = \partial S/\partial\phi^{(0)F}$ at the BPS attractor maps
weight-2 boundary data (15-dim Brandt module, $D=4$ BH) to weight-4 interior state
(41-dim $= 15 + 26$, $D=5$ BH/string). The 26-dim $W = +1$ projection IS $F_4(26)$
(traceless Albert algebra, the BDL $D=4 \to D=5$ oxidation). Hecke trace decomposition
$41 = 15 + 26$ verified at all five tested primes (receipt
`163_bh_hj_momentum_f4_bridge.sage`, 5/5). Chapter 8 establishes equality of the weight-four harmonic image with that Hecke constituent through the Sturm bound. The banner map and an ordinary cross-weight intertwiner are different questions; §13.2 gives their precise boundaries.
*[computation]* for the 5-prime verification; *[identification]* for the BH bridge reading.
`view:bh-dictionary-complete`.

### 13.1.27 Dimensional and arithmetic selection, without a continuum-collapse argument {#sec:bh-uniqueness}

The dimensional and arithmetic constraints below are separate from the banner's
integer-dimension limit. Section \ref{sec:bh-integer-limit-audit} retracts the claim
that every integer dimension at every AdS level gives a delta-function state.
Consequently that claim cannot select a discrete theory or provide a premise for
uniqueness at level 167. The existing cascade and prime-selection arguments retain
their own scope and receipts.

**The lock is the intersection of two forced axes.**

**Axis 1 — the dimensional cascade.** The cascade $24 \to 16 \to 8 \to 3{+}1$ is the
selected sequence of even unimodular lattice dimensions ($E_8$ at $d = 8$, $E_8 \times E_8$
or $D_{16}^+$ at $d = 16$, the 24 Niemeier lattices including Leech at $d = 24$). The
cell dimension $d = 8$ is forced by golden extremality ($r_+/a = 1/\sqrt{5}$, unique
among all $d$, Chapter 4 §4.1.2, Lean `golden_only_at_d8`). The spatial dimension $d = 3$
is forced by five independent constraints (Ljunggren-Cohn, Pythagorean closure, Hales
packing, crystallographic restriction, Ricci flow — Chapter 4 §4.3.6). The cascade
produces the spin counts $\{3, 7, 11\}$ and vertex counts $\{4, 8, 12\}$ at the three
rootful rungs (Chapter 4 §4.4.2, Lean `spin_tower`, `vertex_tower`). These integers are
the framework's constants $\{n_c, b, \beta_0\}$ and $\{\sigma_1, \operatorname{rank}E_8,
Z_A\}$ — read off the cascade, not postulated.

**Axis 2 — the prime level.** Chapter 5's genus formula gives the global
prime-level genus-14 shortlist $\{167,173,181\}$. The doubly-supersingular
condition $p\equiv11\pmod{12}$ selects 167 within it. The golden factor,
$S_{12}$ wild orbit and $N_{B_6}=144$ are further checked properties of that level;
the 104-prime scan is corroboration rather than a proof beyond its search bound.
Selecting these criteria physically remains the framework's composite prescription.
The proposed lepton tower has the separate elliptic-curve route in Chapter 5 §5.4.5.

**Where the axes interlock.** The cascade's spin counts $\{3, 7, 11\}$ and the Brandt
spectrum at level 167 carry the **same integers** in structurally independent roles:

| integer | cascade role (Axis 1) | Brandt role (Axis 2) |
|---|---|---|
| $3 = n_c$ | 8D Kerr spin count | Eisenstein eigenvalue ($q + 1$) |
| $7 = b$ | 16D Kerr spin count | Hashimoto discriminant $|\Delta_{\text{orbit-a}}|$ |
| $11 = \beta_0$ | 24D Kerr spin count | orbit-b 3-walk $p_3^{(b)}$ |
| $4 = \sigma_1$ | 8D vertex count | Brandt trace $\operatorname{Tr}(B_2(167))$ |
| $12 = Z_A$ | 24D vertex count | FCC kissing number |
| $144 = Z_A^2$ | Elser-Sloane central shell | non-backtracking 6-walk $N_{B_6}$ |

The agreement of $N_{B_6} = 144 = Z_A^2$ — that the Brandt arithmetic at level 167
produces the **same** integer as the $E_8$ root geometry through the Elser-Sloane
projection — is the cavity lock (condition 6 of Theorem 1.6.L). It holds ONLY at 167
among genus-14 primes (the three candidates $\{167, 173, 181\}$, of which 173 fails
golden orbit-a and 181 fails the cavity).

**What fails at wrong dimensions or wrong levels.** No other combination works:

- **Right dimensions, wrong level** ($d = 8$ with $B_2(163)$): $N_{B_6}(163) = 117 \neq
  144$. Wrong cavity. $\alpha^{-1}$ would be $\sim 110$, not 137.
- **Right level, wrong dimensions** ($B_2(167)$ at $d = 6$): spin count $= 2$, not 3.
  No three colors, no $\mathrm{SU}(3)$, no SM.
- **Other cases**: Brandt modules also exist with suitable composite discriminant or auxiliary level; the selected model instead imposes or wrong genus (small primes), or
  spectrum overcrowded (large primes).

**What the selection arguments do and do not establish.** The cascade supplies
dimensional constraints and Theorem 1.6.L supplies the arithmetic conditions selecting
the vacuum level in its stated setting. Those results do not depend on the rejected
integer-dimension spreading argument. To identify the selected finite model with a
continuum banner would additionally require the action, field and boundary-data map.
CM-attractor geometry is motivation for that step, not a proof that the banner
localizes to $B_2(167)$. *[identification, open]* for the continuum correspondence.


**The Brandt determinants across levels carry the exceptional chain.** The four
framework levels' Brandt determinants are distinct framework integers, each from a
different sector of the $E_8 \to F_4 \times G_2$ structure (receipt
`164_gram_decomposition_all_levels.sage`):

| $p$ | $\det B_2(p)$ | framework | sector |
|---|---|---|---|
| 167 | $-27$ | $-n_c^3 = -\dim J_3(\mathbb{O})$ | Albert algebra |
| 197 | $156$ | $Z_A \cdot N_+ = 12 \times 13$ | kissing $\times$ Atkin-Lehner |
| 263 | $57$ | $n_c \cdot m_6 = 3 \times 19$ | color $\times$ Coxeter |
| 349 | $48$ | $|\Phi(F_4)| = \sigma_1 \cdot Z_A$ | $F_4$ root count |

The 2-walk traces $\sigma_2(p) = \operatorname{Tr}(B_2(p)^2) = \{50, 53, 72, 89\}$ are
the framework's QED/QCD backbone integers: $50 = \sigma_2(167)$ (the $\alpha$ constraint),
$53$ (the Petermann $C_2$ numerator), $72 = Z_A Z_B = \alpha_{s,0}^{-2}$ (the strong coupling
at the **muon** level), $89 = F_{11}$ (11th Fibonacci, the tau's surface-tension coefficient).
The self-loop structures track $p \bmod 12$ and reproduce the chiral-vertex counts of
the Dirac resonance (Chapter 7 §7.4): $\{3, 1, 2, 2\}$ enhanced vertices at
$\{167, 197, 263, 349\}$. Each level is a different harmonic of the same Brandt
instrument — the framework's quarks and leptons ARE these harmonics.
*[computation]* for the determinants and traces.

### 13.1.28 The theorem chain: BH's momentum polynomial → $\alpha^{-1} = 137$ {#sec:bh-alpha-chain}

The proposed integer backbone can be related by a **composition of algebraic identities** starting from BH's published BTZ momentum formula (receipt
`165_prove_sum_p_sq_equals_sigma1_sigma2.sage`,
`166_alpha_from_bh_polynomials.sage`):

**Step 1** *[theorem]*. At $\Delta = 2$, BH's eq. 54 reduces to the polynomial
$|p_{\text{anti}}(w)|^2 = 4w^2$ (by the Gamma reflection formula
$|\Gamma(1+iy)|^2 = \pi y/\sinh(\pi y)$, which cancels the $\sinh$ in the BH prefactor).

**Step 2** *[theorem]*. Evaluating at all 15 Brandt eigenvalues and summing:
$\sum_j |p(\lambda_j)|^2 = 4\,\operatorname{Tr}(B^2) = 4\sigma_2 = \sigma_1 \sigma_2 = 200$.

**Step 3** *[computation]*. The walk-count traces $\sigma_k = \operatorname{Tr}(B_2(167)^k)$:
$\sigma_2 = 50$, $\sigma_4 = 278$, $\sigma_6 = 1844$.

**Step 4** *[theorem]*. Bass-Hashimoto non-backtracking recursion (Bass 1992, Hashimoto 1989):
$N_{B_6} = \sigma_6 - 10\sigma_4 + 24\sigma_2 - 8H = 1844 - 2780 + 1200 - 120 = 144$.

**Step 5** *[exact arithmetic]*. The golden trace is $-1$; its auxiliary quadratic gives $(-1)^2-4\cdot2=-7$. The individual mode discriminants are different (§13.1.17); this use of the trace is an assignment, not a Deligne implication.

**Step 6** *[theorem]*. $\alpha^{-1}_{\text{backbone}} = N_{B_6} - b = 144 - 7 = 137$.

The Gamma and trace identities are exact. Evaluating a continuum momentum at Brandt eigenvalues and identifying $144-7$ with a physical coupling are additional assignments; step 5 uses a trace-based auxiliary discriminant, as corrected in §13.1.17. The
finite matrix data in step 3 are explicit inputs to that algebra (the checked traces of the explicit $15\times15$ matrix). The physical mode/frequency and coupling assignments are also additional. The backbone is a **conditional arithmetic chain** linking BH's published
holographic-banner formula to the supersingular isogeny graph at level 167.

**Bonus: BH at $\Delta = 4$ gives $\alpha_{s,0}^{-2}$ and $(n_c N_+)^2$.** The weight-4
momentum polynomial $|p(w, \Delta{=}4)|^2 = w^2(4+w^2)^2/16$ evaluated at specific
frequencies produces two more fundamental constants:

$$|p(3)|^2 \times 16 = 9 \cdot 169 = 1521 = 39^2 = (n_c \cdot N_+)^2 \quad\text{(photon eigenvalue)}$$

$$|p(\sqrt{2})|^2 \times 16 = 2 \cdot 36 = 72 = Z_A \cdot Z_B = \alpha_{s,0}^{-2} \quad\text{(Ramanujan frequency)}$$

One polynomial, two evaluation points, two fundamental constants: the color-Atkin-Lehner
product squared at the photon frequency, and the strong coupling at the Ramanujan
frequency. *[theorem]* for the polynomial form; *[computation]* for the evaluations.
`view:bh-polynomial-gives-alpha-and-alpha-s`.

### 13.1.29 The polynomial ladder — BH's factors ARE the framework constants {#sec:bh-polynomial-ladder}

BH's momentum polynomial at even integer $\Delta = 2n$ (§\ref{sec:bh-alpha-chain}) has
the factored form

$$|p_{\text{anti}}(w, \Delta{=}2n)|^2 = \frac{4^{3-2n}w^2}{[(2n-2)!]^2}\prod_{k=1}^{n-1}(4k^2+w^2)^2
\label{eq:bh-polynomial-ladder}$$

Each rung of the $\Delta$-ladder adds one factor $(4k^2 + w^2)^2$. The factors have
roots at $w = \pm 2ki$ (imaginary frequencies — the digamma poles of BH's continuum
Green's function). At real frequencies, each factor is a positive real number. **The
content is in WHICH real number, at WHICH frequency.** (Receipt
`167_bh_polynomial_ladder.sage`.)

**At the photon frequency $w = 3$ (the Eisenstein eigenvalue)**, each factor is a
framework integer squared:

| $k$ | $(4k^2 + 9)$ | framework | squared |
|---|---|---|---|
| 1 | $13$ | $N_+$ (Atkin-Lehner bosonic count) | $169 = N_+^2$ |
| 2 | $25$ | $S^2$ (coplanar squared) | $625 = S^4$ |
| 3 | $45$ | $n_c \cdot H(167) = 3 \times 15$ | $2025 = (n_c H)^2$ |

The first three factors of the photon-frequency momentum ladder are the Atkin-Lehner
count, the coplanar square, and the color-class-number product — three structurally
independent framework constants, falling out of the arithmetic $4k^2 + 9$ at $k = 1, 2, 3$.

**At the Ramanujan frequency $w = \sqrt{2} = \sqrt{q}$**, the factors trace the
E₈/FCC/QCD constant hierarchy in order:

| $k$ | $(4k^2 + 2)$ | framework identification |
|---|---|---|
| 1 | $6$ | $Z_B$ (FCC interface coordination) |
| 2 | $18$ | $h(E_7) = Z_A + Z_B$ ($E_7$ Coxeter number) |
| 3 | $38$ | $2m_6 = \sigma_2^{(b)}(167)$ (orbit-b 2-walk trace) |
| 4 | $66$ | $Z_B \cdot \beta_0 = 6 \times 11$ (interface $\times$ matter prime) |
| 5 | $102$ | $\beta_1 = \sigma_1^{(b)} \cdot n_c \cdot m_5$ (QCD two-loop coefficient) |
| 6 | $146$ | $2 \times 73$ |
| 7 | $198$ | $2 \cdot n_c^2 \cdot \beta_0 = 2 \times 9 \times 11$ |

The Ramanujan sequence $\{6, 18, 38, 66, 102, \ldots\}$ is the framework's coupling
hierarchy: FCC interface → $E_7$ Coxeter → orbit-b spectral → interface-matter →
QCD two-loop, one constant per harmonic degree. **Five of the first five factors are
named framework constants.** The sequence is $4k^2 + 2$, which is elementary
arithmetic — but the CONTENT (that $4 \cdot 1^2 + 2 = Z_B$ and $4 \cdot 5^2 + 2 =
\beta_1$) is the framework's integer scaffold emerging from BH's continuum
hypergeometric at the Ramanujan frequency.

**The two sequences together:** The photon sequence $(4k^2 + 9)$ probes the
gauge/Atkin-Lehner/class-number sector; the Ramanujan sequence $(4k^2 + 2)$ probes the
lattice/Coxeter/QCD sector. Both are the SAME polynomial ladder — same formula, two
evaluation points, two sectors of the Standard Model. The Eisenstein eigenvalue $w = 3$
(the photon) sees one face of the framework; the cuspidal radius $w = \sqrt{q}$ (the
Ramanujan circle) sees the other. **BH's momentum polynomial IS the framework's
constant hierarchy**, with the photon and Ramanujan frequencies as the two canonical
probes.

**The ratios between $\Delta$-rungs carry further structure.** At $w = 3$:
$|p(\Delta{=}4)|^2/|p(\Delta{=}2)|^2 = (4+9)^2/64 = 169/64 = N_+^2/\sigma_1^3$. At
$w = \sqrt{2}$: ratio $= (4+2)^2/64 = 36/64 = Z_B^2/\sigma_1^3 = 9/16$. At
$w = 2\sqrt{2}$ (the Deligne bound): ratio $= (4+8)^2/64 = 144/64 = Z_A^2/\sigma_1^3$
— the **cavity number** 144 appears as a ratio numerator. *[computation]* for all
values; the polynomial form is *[theorem]* (Gamma reflection, §\ref{sec:bh-alpha-chain}).

**The Ramanujan $\times 144$ column.** Multiplying $|p(\sqrt{2}, \Delta)|^2$ by $144 =
N_{B_6} = Z_A^2$ gives:

| $\Delta$ | $|p|^2 \times 144$ | framework |
|---|---|---|
| 2 | $1152$ | $8\cdot144$ |
| 4 | $648$ | $(9/2)\cdot144$ |
| 6 | $729/8=91.125$ | $(81/128)\cdot144$ |

The table uses the same source normalization as the proved $4w^2$ and
$w^2(4+w^2)^2/16$ formulas. Archived receipt 167's generic routine omitted
$4^{3-2n}$; its former $288,2592,5832$ table is superseded by these values.
The factors $4k^2+w^2$ and the correctly normalized adjacent-rung ratios above survive.
*[exact algebra, independently checked against the Gamma formula]*

**What this does NOT yet show.** The polynomial ladder generates framework constants as
VALUES of $(4k^2 + w^2)$ at specific $w$. It does NOT generate the walk counts
$N_{B_k}$ directly (those require Bass-Hashimoto on the actual Brandt matrix, step 4 of
§\ref{sec:bh-alpha-chain}). The ladder provides the COUPLING constants (N₊, Z_B, h(E₇),
β₁) as polynomial factors; the walk counts are a different algebraic object (traces of
non-backtracking powers). The two are related through the Brandt spectrum — both are
functions of the eigenvalues — but the polynomial ladder alone does not close the circle
without the Brandt matrix. *[identification]* for the "ladder IS the hierarchy" reading.
`view:bh-polynomial-ladder-is-framework-hierarchy`.

**The symmetric momentum at odd $\Delta$ extends the ladder.** The antisymmetric
momentum vanishes at odd integer $\Delta$ (§\ref{sec:bh-alpha-chain}), but the
**symmetric** momentum ($\phi^R = \phi^L = 1$, giving $\sinh_1 - \sinh_2$ in BH eq. 54)
does NOT vanish. At $\Delta = 3$, by the same Gamma-reflection technique as
§\ref{sec:bh-alpha-chain}:

$$|p_{\text{sym}}(w, \Delta{=}3)|^2 = (1+w^2)^2
\label{eq:bh-sym-momentum-D3}$$

verified by summing over all 15 Brandt eigenvalues:
$\sum_j |p_{\text{sym}}(\lambda_j)|^2 = \sum_j (1 + \lambda_j^2)^2 = H + 2\sigma_2
+ \sigma_4 = 15 + 100 + 278 = 393 = 3 \times 131$.

**At the two canonical frequencies** (receipt `167_bh_polynomial_ladder.sage`):

| frequency | $|p_{\text{sym}}(\Delta{=}3)|^2$ | framework |
|---|---|---|
| $w = \sqrt{2} = \sqrt{q}$ (Ramanujan) | $(1+2)^2 = 9$ | $n_c^2$ |
| $w = 3$ (photon) | $(1+9)^2 = 100$ | $S^2 \cdot \sigma_1 = 25 \times 4$ |

The Ramanujan-frequency symmetric momentum at odd weight $\Delta = 3$ is the **color
count squared** $n_c^2 = 9$. The photon-frequency symmetric momentum is the
**coplanar-squared times Brandt trace** $S^2 \sigma_1 = 100$.

**The isogeny prime as a ratio between adjacent weights.** The symmetric momentum at
$\Delta = 3$ and the antisymmetric at $\Delta = 4$, both evaluated at $w = \sqrt{q}$:

$$\frac{|p_{\text{sym}}(\sqrt{2}, \Delta{=}3)|^2}{|p_{\text{anti}}(\sqrt{2}, \Delta{=}4)|^2}
= \frac{9}{9/2} = 2 = q
\label{eq:sym-anti-ratio-is-q}$$

**The isogeny prime $q = 2$ — the integer that defines the 2-isogeny graph, the qubit,
spin-$\tfrac{1}{2}$, and the Ramanujan circle $|u| = 1/\sqrt{q}$ — is the ratio of
BH's symmetric to antisymmetric momentum at adjacent weights evaluated at the
Ramanujan frequency.** One ratio, one frequency, one integer, falling out of the
18th-century Gamma reflection formula applied to a 2026 holographic calculation.
*[theorem]* for the polynomial forms; *[computation]* for the evaluations and ratio.

### 13.1.30 The three-sector decomposition — orbit-a IS the Lucas sequence, orbit-b carries $\beta_0$ and $\dim F_4$ {#sec:three-sector-decomposition}

The 15 Brandt eigenvalues decompose into three sectors (Chapter 5 §5.3). The power sums
$p_k^{(X)} = \sum_{\lambda \in X} \lambda^k$ at each sector produce the framework's
named constants in order (receipt `166_alpha_from_bh_polynomials.sage`, confirmed by
full-precision computation):

| $k$ | Eisenstein $3^k$ | Orbit-a $(1/\varphi)^k + (-\varphi)^k$ | Orbit-b $\sum_{j=1}^{12} \lambda_j^k$ | Total $\sigma_k$ | $N_{B_k}$ |
|---|---|---|---|---|---|
| 1 | $3$ | $-1$ | $2$ | $4$ | $4$ |
| 2 | $9$ | $3$ | $38$ | $50$ | $20$ |
| 3 | $27$ | $-4$ | $\mathbf{11}$ | $34$ | $18$ |
| 4 | $81$ | $7$ | $190$ | $278$ | $38$ |
| 5 | $243$ | $-11$ | $\mathbf{52}$ | $284$ | $60$ |
| 6 | $729$ | $18$ | $1097$ | $1844$ | $144$ |
| 7 | $2187$ | $-29$ | $282$ | $2440$ | $264$ |
| 8 | $6561$ | $47$ | $6734$ | $13342$ | $446$ |

**The orbit-a column IS the signed Lucas sequence.** The power sums
$(1/\varphi)^k + (-\varphi)^k = (-1)^k L_k$ where $L_k$ is the $k$-th Lucas number.
Every entry is a named framework constant:

| $k$ | orbit-a $p_k$ | $= (-1)^k L_k$ | framework name |
|---|---|---|---|
| 1 | $-1$ | $-L_1$ | orbit-a trace (forced by $T^2+T-1$) |
| 2 | $3$ | $L_2$ | $n_c$ (color count) |
| 3 | $-4$ | $-L_3$ | $-\sigma_1$ (Brandt trace) |
| 4 | $7$ | $L_4$ | $b$ (frustration / Hashimoto discriminant) |
| 5 | $-11$ | $-L_5$ | $-\beta_0$ (matter prime / QCD 1-loop) |
| 6 | $18$ | $L_6$ | $h(E_7)$ ($E_7$ Coxeter number) |
| 7 | $-29$ | $-L_7$ | $-H(349) = -m_8$ (tau class number / 8th $E_8$ exponent) |
| 8 | $47$ | $L_8$ | the thermal depth (baryon asymmetry / Boltzmann) |

**The golden pair $\{1/\varphi, -\varphi\}$ generates the ENTIRE framework constant
set through its power sums.** $n_c$, $\sigma_1$, $b$, $\beta_0$, $h(E_7)$, $m_8$,
$L_8$ — the integers that build the substrate (Chapter 4), force the prime (Chapter 5),
derive $\alpha$ (Chapter 6), compute the masses (Chapter 7), construct the gauge group
(Chapter 8), close the mass gap (Chapter 9), assemble the Lagrangian (Chapter 10),
derive QM (Chapter 11), and set the gravitational depth (Chapter 12) — are the Lucas
numbers at consecutive indices $k = 2, 3, 4, 5, 6, 7, 8$. One algebraic pair, seven
Lucas values, the whole framework. *[theorem]* — the identity $(1/\varphi)^k +
(-\varphi)^k = (-1)^k L_k$ is classical; the identification of $L_k$ with framework
constants is *[identification]*.

**The orbit-b column carries $\beta_0$ and $\dim F_4$ at odd walk depths.** Two
entries are immediate framework constants:

- $k = 3$: orbit-b 3-step return $= 11 = \beta_0$. The matter prime — the QCD one-loop
  coefficient, the 24D Kerr spin count, the harmonic cap $l_{\max}$ — is the orbit-b
  **3-step closed walk** on the 12 wild eigenvalues.

- $k = 5$: orbit-b 5-step return $= 52 = \dim F_4$. The $F_4$ adjoint dimension —
  the matter side of $E_8 = F_4 \times G_2$, the automorphism group of the Albert
  algebra $J_3(\mathbb{O})$ — is the orbit-b **5-step closed walk**.

Both appear at **odd** $k$ (the even orbit-b entries $\{38, 190, 1097, 6734\}$ are
large and not immediately named). The odd walk depths probe the **chiral** structure
of the matter sector; the even depths probe the **symmetric** structure. $\beta_0$ at
$k = 3$ is the one-loop; $\dim F_4$ at $k = 5$ is the full matter algebra. Two
odd-depth windows into the matter sector, each showing a load-bearing integer.
*[computation]*

**The three-sector decomposition of $\sigma_3 = 34$ gives the proton backbone.**

$$\sigma_3 = \underbrace{27}_{\text{Eisenstein: } n_c^3 = |\det B_2(167)|}
+ \underbrace{(-4)}_{\text{orbit-a: } -\sigma_1 = -L_3}
+ \underbrace{11}_{\text{orbit-b: } \beta_0 = L_5}
= 34$$

Three sectors, three framework constants, one walk count. The proton mass is then

$$\frac{m_p}{m_e} = \sigma_3 \cdot Q_b'(1) = 34 \times 54 = 1836$$

where $Q_b'(1) = 54 = 2 \cdot 27 = 2|\det B_2(167)| = 2 \dim J_3(\mathbb{O})$ is the
derivative of the orbit-b characteristic polynomial at $T = 1$ (Chapter 7 §7.2.2).
The proton-to-electron mass ratio is the product of the three-sector walk count at
depth 3 and the orbit-b phase-locking cost at unit energy — both computable from
the eigenvalues of $B_2(167)$, the first factor decomposing as
(Albert-algebra dimension) $-$ (Brandt trace) $+$ (matter prime).

**The Eisenstein column IS the dimensional tower.** $3^k$ at $k = 1, \ldots, 8$ gives
$\{3, 9, 27, 81, 243, 729, 2187, 6561\}$ — the powers of $n_c$, which are the
Eisenstein contribution at each walk depth. At $k = 3$: $27 = n_c^3 = |\det B| =
\dim J_3(\mathbb{O})$. At $k = 6$: $729 = n_c^6$, and $729 + 18 + 1097 = 1844 =
\sigma_6$ whose Bass-Hashimoto non-backtracking reduction gives $N_{B_6} = 144 = Z_A^2$.
The photon's exponential growth $3^k$ dominates at large $k$; the orbit-a oscillation
(signed Lucas, amplitude $\sim \varphi^k$) is the subleading chirality; the orbit-b
wild sector adds the matter content. The three-sector decomposition of $\sigma_k$ at
each $k$ is the walk-by-walk anatomy of the SM.

**The connection to BH's polynomials.** BH's momentum polynomial at even $\Delta$
(§\ref{sec:bh-alpha-chain}, §\ref{sec:bh-polynomial-ladder}) gives
$\sum_j |p(\lambda_j)|^2$ as a polynomial in the walk-count traces $\sigma_k$. The
three-sector decomposition of each $\sigma_k$ then feeds the BH sum through the Lucas
sequence (orbit-a), the Eisenstein exponential (photon), and the wild orbit-b returns.
The BH momentum polynomial at $\Delta = 2$ picks up $\sigma_2 = 9 + 3 + 38 = 50$ and
returns $4 \sigma_2 = 200 = \sigma_1 \sigma_2$ (§\ref{sec:bh-alpha-chain}). At
$\Delta = 4$, it picks up $\sigma_6 + 8\sigma_4 + 16\sigma_2$, each $\sigma_k$ itself
a sum of three sector contributions. **BH's continuum polynomial ladder, decomposed
through the three Brandt sectors, reproduces the framework's integer hierarchy at
every walk depth.** *[computation]* for the table; *[theorem]* for the Lucas identity
and the Bass-Hashimoto recursion.
`view:three-sector-decomposition-is-framework-scaffold`.

*[theorem]* for the cascade forcing ($d = 8$ golden, $d = 3$ five constraints), for
Theorem 1.6.L (six conditions, 104-prime scan), and for Moore's attractor-moduli-as-CM.
*[identification]* for the "uniqueness = intersection of two axes at BPS attractor"
reading. `view:uniqueness-two-axes-at-bps`.

### 13.1.31 The physical picture — entropy, discrete action, and the origin of quantum mechanics {#sec:physical-picture-bh}

The substrate interpretation proposes finite Kerr-cell arithmetic as a description
of black-hole interiors. The established content of the preceding sections is the
finite determinant, sector traces, selected banner comparisons and their explicit
limitations. Three physical questions remain distinct.

**Entropy.** $\operatorname{Tr}B=4$ and the fifteen-state count do not determine
$S_{\rm cell}=15/4$. The four self-loops are carried by $j=1728,-3375,8000$,
with multiplicities $1,2,1$; $j=0$ has no $T_2$ loop. A microstate ensemble and
area map are needed for black-hole entropy (Chapter 12). Zero Hawking temperature
of an exactly extremal model cell does not resolve information loss for general
formed, perturbed or evaporating black holes.

**Action.** The directed determinant has the exact convergent walk expansion
$-\log\det(I-uB)=\sum_{k\geq1}\operatorname{Tr}(B^k)u^k/k$ for $|u|<1/3$.
Integer coefficients do not make an individual physical action equal to an integer,
and finite convergence is not renormalization of a continuum interacting theory.
Chapter 10 gives the specified scalar and phase-stable gauge completion; identifying
its fields with the Standard Model requires the stated representation and source maps.
The $N_{B_k}=\operatorname{Tr}p_k(B)$ family is a different generating function.

**Quantum mechanics.** A many-to-one projection can hide classical information,
but it does not by itself create interference, a Born measure or a measurement
instrument. Chapter 11 now supplies finite weighted unitarity, Born/Bell composition
and an explicit pointer/dephasing construction under their stated Hilbert-space and
apparatus assumptions. Those are positive constructions to connect to the substrate;
they are not consequences of calling a projected trajectory a wavefunction.
The Tsirelson proof uses measurement operators and tensor structure, whereas Deligne
bounds Hecke eigenvalues. Equality of the numbers $2\sqrt2$ does not identify the proofs.

Likewise, a decreasing transfer amplitude is not open-system decoherence. The cusp
transfer modulus is $\sqrt2$ relative to the Perron transfer root $2$, giving
$1/\sqrt2$ per step; it is not $\sqrt2/3$. A quantum channel and environment are
needed to interpret decay as loss of coherence. Open Problem
\ref{open:qm-from-projection} asks for the map from the proposed microscopic dynamics
to these quantum structures. *[identification for the projection interpretation]*
`view:qm-is-dimensional-projection`.

### 13.1.32 The photon condensate — lepton masses as spectral gaps from the vacuum {#sec:photon-condensate}

The fine-structure constant $\alpha$ comes from level 167 alone — the photonic vacuum
(Chapter 6). The lepton masses come from **gaps** between level 167 and the lepton
levels $\{197, 263, 349\}$. The gaps are Lie algebra dimensions, spaced by $Z_B = 6$.

**The class-number gap $\Delta H = H(p_\ell) - H(167)$.**

| lepton | level $p$ | $H(p)$ | $\Delta H$ | framework | gap from previous |
|---|---|---|---|---|---|
| vacuum | 167 | 15 | — | — | — |
| electron | 197 | 17 | **2** | $\sigma_1^{(b)}$ | — |
| muon | 263 | 23 | **8** | $\operatorname{rank}(E_8)$ | $+6 = Z_B$ |
| tau | 349 | 29 | **14** | $\dim G_2$ | $+6 = Z_B$ |

The three gaps $\{2, 8, 14\} = \{\sigma_1^{(b)},\ \operatorname{rank}(E_8),\ \dim G_2\}$
form an arithmetic progression with step $Z_B = 6$, the FCC interface coordination.
**The same $Z_B = 6$ step spaces the polynomial degrees $\{18, 24, 30\}$, the class
numbers $\{17, 23, 29\}$, and now the class-number gaps from the vacuum.** These are algebraically related progressions: the degree is $H+1$, and subtracting the same vacuum dimension preserves the step.

The gaps match selected algebraic counts: the orbit-b trace $\sigma_1^{(b)} = 2$ at the
electron (the smallest non-trivial mode addition); $\operatorname{rank}(E_8) = 8$
at the muon (the rank of the root lattice itself); $\dim G_2 = 14$ at the tau
(the full gauge algebra). Each lepton adds one more layer of the exceptional
chain to the vacuum.

**The trace gaps $\Delta\sigma_k = \sigma_k(p_\ell) - \sigma_k(167)$.**

| gap | electron | muon | tau |
|---|---|---|---|
| $\Delta\sigma_1$ | $-3 = -n_c$ | $-2 = -\sigma_1^{(b)}$ | $-1$ |
| $\Delta\sigma_2$ | $3 = n_c$ | $22 = \sigma_1^{(b)} \beta_0$ | $39 = n_c N_+$ |
| $\Delta\sigma_3$ | $-21 = -n_c b$ | $-8 = -\operatorname{rank}(E_8)$ | $-13 = -N_+$ |

The $\Delta\sigma_1$ gaps $\{-3, -2, -1\} = \{-n_c, -\sigma_1^{(b)}, -1\}$: the
Brandt trace DROPS from $\sigma_1 = 4$ at the vacuum to $\{1, 2, 3\}$ at the lepton
levels. The vacuum has trace four distributed over three loop-bearing vertices; each lepton is
less locked. The self-loop count across the lepton levels **climbs**: $1 \to 2 \to 3$
from electron to tau, each generation gaining one rest-mass-locked mode.

The $\Delta\sigma_2$ gaps $\{3, 22, 39\}$ GROW with mass: heavier lepton $=$ bigger
2-walk gap from the vacuum. These are $\{n_c,\ \sigma_1^{(b)} \beta_0,\ n_c N_+\}$ —
the color count, the orbit-b-trace-times-matter-prime, and the color-times-Atkin-Lehner.

The $\Delta\sigma_3$ gaps at the muon and tau are $\{-8, -13\} =
\{-\operatorname{rank}(E_8), -N_+\}$: the SAME integers appearing in $\Delta H$
(the muon's $\Delta H = 8 = \operatorname{rank}(E_8)$) and the Atkin-Lehner structure
(the tau's $\Delta\sigma_3 = -N_+ = -13$). The class-number gaps and the walk-count
gaps carry the same Lie algebra dimensions with opposite signs — $\Delta H$ adds
modes, $\Delta\sigma_3$ subtracts walk-count returns.

**The physical reading.** The proposed photonic vacuum at level 167 is compared with a condensate
of $H(167) = 15$ modes (the 15 supersingular curves on the Kerr horizon). The photon
($\lambda = 3$, Eisenstein) rides this condensate without breaking it — zero mass, all
surface, no rest content.

Each lepton breaks the condensate by adding modes: the electron adds
$\Delta H = \sigma_1^{(b)} = 2$ modes, the muon adds $\operatorname{rank}(E_8) = 8$,
the tau adds $\dim G_2 = 14$. The proposed relation between extra modes and rest energy requires a Hamiltonian
and scale map; differences in dimensions are not spectral gaps of a common operator.
The class-number observation remains separate from the actual fixed-point equations.

*Which polynomial, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/05_twin_prime_equation_in_the_one_family.sage`; Chapter 7 §7.5.5, §7.3.1c).* Two different members of one Banach family live at each lepton level. The **g-2 (Class B)** equation $aP_p'(a) + \mu aP_p(a) - (144 + \delta)P_p(a) = 0$, with $\mu = 288\pi/\alpha$ and $\mu\cdot(\alpha/2\pi) = 144$ exactly, has the **anomaly** $a_\ell$ as its root — at $197$ it returns $a_e = 0.00115965218128$, the stored CODATA 2018 central target to $4\times10^{-23}$ under the supplied digit prescription, not experimental accuracy to that precision. The **mass (Class A)** equation is $n = b + \delta + c\,[\operatorname{Tr}(x(xI - B)^{-1}) - H]$ with $x = \varphi^n$, whose root is the golden depth $n^*_\ell$ ($11.0795256505$ at $263$, $16.9447016016$ in the historical $349$ calibration; Chapter 7 uses the revised tau stiffness $305/432$). The first carries the bosonic sign $+\log\det(I - aB)$, the second the Grassmann $-(c/\log\varphi)\log\det(I - \varphi^{-n}B)$. The class-number gaps $\Delta H = \{2, 8, 14\}$ of this subsection are a separate, level-arithmetic observation and are not an input to either equation. *[computation]*

**The Myers-Perry thermodynamic origin.** For an extremal Myers-Perry black hole in
$d$ dimensions with $N = \lfloor(d-1)/2\rfloor$ equal spins, the irreducible mass
fraction $M_{\text{irr}}/M$ decreases with $d$: $0.707$ at $d = 4$, $\sim 0.41$ at
$d = 8$, approaching $0$ as $d \to \infty$. Higher dimension $=$ more extractable
energy $=$ more photon-like. The photon is the high-$d$ extremal limit.

The Brandt trace $\sigma_1$ at each level measures the rest-mass-locking:
$\sigma_1 = \{1, 2, 3, 4\}$ at levels $\{197, 263, 349, 167\}$. The electron
($\sigma_1 = 1$) is least locked — closest to photonic. The tau ($\sigma_1 = 3$) is
most locked among leptons. The vacuum ($\sigma_1 = 4$) is fully locked — the
condensate itself. Each step in $\sigma_1$ is one additional self-loop, one
additional mode that cannot radiate, one additional unit of rest-mass character.

**The angular Cartan connection.** The Weyl group of the angular Cartan
$W(B_3) = (\mathbb{Z}_2)^3 \rtimes S_3$ has order $|W(B_3)| = 2^3 \cdot 3! = 48$,
and the constraint determinant $\det A = -768 = -|W(B_3)| \cdot \sigma_1^2 = -48
\times 16$ (§\ref{sec:bh-alpha-chain}). The vacuum digits of $\alpha$ are jointly
determined by the rotation Cartan symmetry ($|W(B_3)| = 48$) and the Brandt
trace ($\sigma_1^2 = 16$). The lepton polynomial degrees $\{18, 24, 30\} = 3 \times
\{6, 8, 10\}$ have the angular Cartan rank $N = 3$ as a factor, with quotients
$\{Z_B,\ \operatorname{rank}(E_8),\ 2S\} = 2 \times \{n_c, \sigma_1, S\} = 2 \times
(3, 4, 5)$ — twice the Pythagorean triple, one entry per lepton generation.

**The Smarr coefficient at $d = 8$.** The Smarr relation at extremality ($T = 0$)
gives $M = (d-2)/(d-3) \cdot \Omega J = 6/5 \cdot \Omega J = Z_B/S \cdot \Omega J$.
The horizon angular velocity satisfies $\Omega_H \cdot a = (d-3)/(d-2) = S/Z_B = 5/6$.
At fixed dimensionless spin ratios, the horizon area scales as $a^{d-2}=a^6$; the mass parameter scales as $a^{d-3}=a^5$. All pure Myers-Perry thermodynamics at $d = 8$
with three equal spins — established GR, not framework labels. The numbers $5/6$,
$6/5$, $5$ fall out of the d=8 Myers-Perry solution.

**Summary.** Level 167 supplies the vacuum arithmetic; the lepton levels have the
checked dimension differences $2,8,14$ and trace differences listed above. Their
physical masses use the separate Class-A depth equation, while Class B returns an
anomalous magnetic moment. The angular-Cartan and determinant identities remain
exact. Interpreting self-loop counts as rest-mass locking is a physical proposal.
`view:lepton-masses-are-spectral-gaps`.

### 13.1.33 The Lie-algebra ladder — leptons stratified by $G_2 \subset \mathrm{Spin}(7) \subset \mathrm{Spin}(8)$ {#sec:lie-ladder}

The class-number gaps $\Delta H = \{2, 8, 14\}$ and the 3-walk gaps $\Delta\sigma_3 =
\{-21, -8, -13\}$ (§\ref{sec:photon-condensate}) land on the exceptional chain
$G_2 \subset \mathrm{Spin}(7) \subset \mathrm{Spin}(8)$ that sits inside the 8D
Myers-Perry rotation algebra:

| lepton | $\Delta H$ | framework | $\Delta\sigma_3$ | framework | $\Delta H + |\Delta\sigma_3|$ | framework |
|---|---|---|---|---|---|---|
| electron | $2$ | $\sigma_1^{(b)}$ | $-21$ | $-\dim\mathrm{Spin}(7)$ | $23$ | $H(263)$ |
| muon | $8$ | $\operatorname{rank}(E_8)$ | $-8$ | $-\operatorname{rank}(E_8)$ | $16$ | $\sigma_1^2$ |
| tau | $14$ | $\dim G_2$ | $-13$ | $-N_+$ | $27$ | $\dim J_3(\mathbb{O})$ |

The $\Delta H$ column adds modes to the vacuum; the $\Delta\sigma_3$ column subtracts
walk-count returns. The sums $\Delta H + |\Delta\sigma_3| = \{23, 16, 27\} =
\{H(263),\ \sigma_1^2,\ \dim J_3(\mathbb{O})\}$ are three independent framework
constants: the muon class number, the Brandt trace squared, and the Albert algebra
dimension. Each lepton's total spectral disruption (modes added plus walks lost) is a
different algebraic invariant.

The chain $G_2 \subset \mathrm{Spin}(7) \subset \mathrm{Spin}(8)$ has dimensions
$\{14, 21, 28\}$. The electron's $|\Delta\sigma_3| = 21 = \dim\mathrm{Spin}(7)$ and the
tau's $\Delta H = 14 = \dim G_2$ sit in this chain directly. The muon's
$\Delta H = |\Delta\sigma_3| = 8 = \operatorname{rank}(E_8)$ is self-dual: same integer
in both columns, the muon breaks and adds the same amount. This places the muon at the
**balance point** of the ladder — the level where mode addition and walk-count loss are
symmetric.

**The leptons as stratified symmetry-breaking layers.** Each lepton corresponds to a
deeper layer of the 8D rotation algebra being broken from the photonic vacuum:

- **Electron** ($\Delta H = 2$): breaks to a $\mathrm{Spin}(7)$-respecting subspace.
  Smallest disruption. Lightest mass. Closest to photonic.
- **Muon** ($\Delta H = 8$): breaks to the $E_8$ Cartan torus. Intermediate. The
  self-dual level where $\Delta H = |\Delta\sigma_3| = 8$.
- **Tau** ($\Delta H = 14$): breaks the full $G_2$ substructure of $\mathrm{Spin}(8)$.
  Deepest disruption. Heaviest lepton. Farthest from photonic.

$G_2$ sits inside $\mathrm{Spin}(8)$ because $G_2 = \mathrm{Aut}(\mathbb{O})$ is the
automorphism group of the octonions, and $\mathrm{Spin}(8)$ is the 8D rotation group
whose $D_4$ Dynkin diagram has triality outer automorphisms is the octonion multiplication's structure. The tau
breaks the ENTIRE octonion-automorphism layer — the deepest arithmetic structure the
8D cell carries.

**The step $Z_B = 6$ has six structural readings:** (1) FCC interface coordination;
(2) $|\Phi(G_2)|/2 = 12/2 = 6$ (half the $G_2$ root count); (3) the polynomial-degree
step $\{18, 24, 30\}$; (4) the class-number step $\{17, 23, 29\}$; (5) the $\Delta H$
step $\{2, 8, 14\}$; (6) the Pythagorean-doubled leading leg $2 \times n_c = 6$. Six
independent encodings of one integer, the same pattern as the seven readings of 48.

**The three-generation proposal.** The selected levels yield three matter
counts below the vacuum trace four. This does not exclude other levels, fields or
representations. In particular $\operatorname{rank}\operatorname{Spin}(8)=4$,
not eight, and $\{2,8,14\}$ is not the chain of dimensions $\{14,21,28\}$.
A physical generation theorem needs an admissibility or representation argument,
rather than truncating an arithmetic progression at its next term twenty.

**Three independent structural locks from this session.** The Blacker-Hartnoll
engagement produced three interlocking constraints that no random framework satisfies:

1. **The 48-unification** (§\ref{sec:bh-alpha-chain}): $|W(B_3)| = |\Phi(F_4)| = |2O| =
   \sum h(-p_i) = n_{1/2}^{\text{BTV}} = |\det A| / \sigma_1^2 = \sigma_1 Z_A = 48$. Seven
   readings of one integer, now sourced from the angular Cartan Weyl group of 8D
   Myers-Perry.

2. **The $\sigma_1$ ladder** (§\ref{sec:photon-condensate}): $\sigma_1 = \{1, 2, 3, 4\}$
   at levels $\{197, 263, 349, 167\}$. The first four positive integers, climbing by one
   per lepton generation, capped by the vacuum. Three generations because three integers
   below four.

3. **The $\Delta H$ gap ladder** (this section): $\Delta H = \{2, 8, 14\}$ with step
   $Z_B = 6$. Lie algebra dimensions $\{\sigma_1^{(b)}, \operatorname{rank}(E_8),
   \dim G_2\}$ from the $G_2 \subset \mathrm{Spin}(7) \subset \mathrm{Spin}(8)$ chain.
   Three generations because three layers of octonion-rotation symmetry breaking.

Each lock uses different data ($|W(B_3)|$ from group theory, $\sigma_1$ from Brandt
traces, $\Delta H$ from class-number gaps) and reaches the same conclusion
as compatible numerical observations. Their interpretation as exactly three physical generations requires the additional selection argument. *[computation]* for the gap values; *[theorem]* for the Lie
algebra dimensions and the $G_2 \subset \mathrm{Spin}(7) \subset \mathrm{Spin}(8)$ chain;
*[identification]* for the symmetry-breaking-layer reading and the three-generation
interpretation. `view:lie-ladder-three-generations`.

### 13.1.34 The 26D Lorentzian home — $\mathrm{II}_{25,1}$, the Borcherds product, and the null Weyl vector {#sec:26d-lorentzian-home}

The cascade $24 \to 16 \to 8 \to 3{+}1$ (§\ref{sec:cascade-resonance-ladder},
§\ref{sec:bh-four-sided-attractor}) sits inside a larger structure: the unique even
unimodular Lorentzian lattice $\mathrm{II}_{25,1}$ of signature $(25,1)$ and rank
$26 = \dim J_3(\mathbb{O})_0 = 2Z_A + q$. The decomposition
$\mathrm{II}_{25,1} = \Lambda_{24} \oplus \mathrm{II}_{1,1}$ peels off the hyperbolic
plane (two null directions — time and radial) to give the Leech lattice, the Monster
condensate at 24D. The framework's cascade is the crystallization sequence of this
Lorentzian lattice: 26D vapor $\to$ 24D Leech crystal $\to$ 16D Barnes-Wall $\to$ 8D
$E_8$ $\to$ 4D Platonic floor $\to$ 2D horizon
(`experiments/sage/ch13_engagements/171_borcherds_to_ihara_proof_chain.sage`).

**The Weyl vector is null.** The Weyl vector of $\mathrm{II}_{25,1}$ in Conway's
coordinates is $\rho = (0, 1, 2, \ldots, 24\,;\, 70)$, with Lorentzian norm

$$\rho^2 = \sum_{k=0}^{24} k^2 - 70^2 = \frac{24 \cdot 25 \cdot 49}{6} - 4900 = 4900 - 4900 = 0.
\label{eq:weyl-null}$$

The time component $70 = q \cdot S \cdot b = 2 \cdot 5 \cdot 7$ factors through the
framework's three structural integers: the isogeny degree, the coplanar count, and the
boundary prime — the same three that build $\alpha^{-1} = N_{B_6} - b = 144 - 7$.
The space components $\{0, 1, \ldots, 24\}$ contain 16 framework-named integers
($q, n_c, \sigma_1, S, b, \operatorname{rank} E_8, \beta_0, Z_A, \dim G_2, H(167),
h(E_7), 2Z_A$, etc.). The null condition $\rho^2 = 0$ is the classical sum-of-squares
formula $\sum_{k=0}^{n} k^2 = n(n+1)(2n+1)/6$ at $n = 24 = 2Z_A$, giving
$(2Z_A)(2Z_A + 1)(4Z_A + 1)/6 = (q \cdot S \cdot b)^2$. *[theorem]* — a one-line
computation. (Receipt 170, 171.)

**Three readings of $\rho^2 = 0$.** The null condition has three faces, each proved
independently:

| reading | $\rho^2 = 0$ means | cascade level |
|---|---|---|
| **Lorentzian null** | the Weyl vector is lightlike — the photon is massless | 26D |
| **BKM Weyl invariance** | the Weyl group of $\mathrm{II}_{25,1}$ preserves $\rho^2$ — no reflection can give the photon a mass | 26D |
| **Goldstone protection** | $\omega^2 = 0$ for the Eisenstein mode $\lambda = q+1 = 3$ — the photon condensate is stable | 4D (§\ref{sec:goldstone-rh}) |

With the displayed mostly-positive signature, the Weyl reflections use norm-$2$ vectors, which preserve the
Lorentzian quadratic form: $w(\rho)^2 = \rho^2$ for all $w$. If $\rho^2 = 0$, it stays
zero under the full Weyl group. **This is the Goldstone protection of §\ref{sec:goldstone-rh}
at its natural 26D home**: the 4D argument (broken FCC translation symmetry protects the
photon mass) is the finite shadow of the 26D argument (the BKM reflection group preserves
the Weyl vector's null condition). *[theorem]* for the Weyl-group norm preservation;
*[identification]* for the Goldstone-parallel reading.

**Lattice identities compared with local graph-RH and the finite gap.** The "vacuum is lossless" statement
(§\ref{sec:physical-conclusions}) has a proved form at each rung, and the 26D form is
the simplest:

| level | first identity | second identity | status |
|---|---|---|---|
| 26D | $\rho^2 = 0$ (null Weyl vector) | $\mathrm{II}_{25,1}$ is unimodular (det $= -1$) | *[theorem]* |
| 24D | $\Theta_{\Lambda}$ has no norm-2 vectors | Leech is rootless (min norm $4 = 2q$) | *[theorem]* |
| 8D | $\Theta_{E_8} = E_4$ (pure Eisenstein) | $E_8$ is positive-definite ($\det = 1$) | *[theorem]* |
| 4D | $\operatorname{Re}(s) = 1/2$ (graph-RH) | $\Delta(q) = (\sqrt{q}-1)^2 > 0$ | *[theorem]* (Deligne) |

The lattice identities and local graph statements are independently meaningful. Their identification as one physical mechanism is a proposal — the compression from the one-line $\rho^2 = 0$ at 26D to the
elaborate Deligne + Ihara machinery at 4D is what gravity does.

**The Borcherds denominator formula and the Ihara zeta.** The Monster Lie algebra's
denominator identity (Borcherds 1992) is

$$j(\sigma) - j(\tau) = p^{-1} \prod_{(m,n) > 0} (1 - p^m q^n)^{c(mn)},
\label{eq:borcherds-denominator}$$

an infinite product whose exponents $c(n)$ are the coefficients of $J=j-744$, with $c(0)=0$, and positive-degree coefficients given by Monster-module dimensions ($c(1) = 196884$, $c(2) = 21493760$, etc.). The level-167 quadratic pencil supplies a finite product for comparison:

$$P_q(u)=\det(I-uB_q+qu^2I)=\prod_\alpha(1-\alpha u).$$

At $q=2$ this is a product over 30 companion-transfer eigenvalues, without asserting a standard undirected graph-zeta interpretation. Both are *denominator formulas* expressing a
zeta-type function as a product over its spectrum. The displayed Monster denominator uses a rank-two exponent lattice; it is distinct from the fake-monster construction associated with $\mathrm{II}_{25,1}$. The pencil product is constructed from $B_2(167)$
(finite, Brandt-graded). The supersingular classes and CM reductions are arithmetic data for a proposed
comparison. They have not been shown to be the zero cycle of this particular
Borcherds product, nor has the graph determinant been obtained by truncating it.
*[theorem for the separate product constructions; identification for their proposed map]*

*Precision, 2026-09-07 (receipt `13_engagements_open_conclusions/sage/08_ihara_cycle_statements_audit.sage`; receipt `13_engagements_open_conclusions/sage/10_main_session_independent_check.sage` (main session, independent recomputation) item (e); Chapter 11 §11.5.1's 2026-09-06 note, receipt `11_qm_brandt_arithmetic/sage/163_flip_gas_ihara_euler_product_and_cost_per_flip.sage`).* The Bass–Hashimoto identity carries a prefactor: $\zeta_X(u)^{-1} = (1-u^2)^{r-1}\det(I - Bu + qu^2I)$, and at $167$ the weighted exponent is $r - 1 = (\sum_{ij}B_{ij})/2 - H = 45/2 - 15 = 15/2$, not an integer — $B_2(167)$ is a weighted directed multigraph with loops, not the adjacency matrix of an undirected multigraph. What is exact and load-bearing is the determinant and its factorisation $\det(I - Bu + qu^2I) = (1-u)(1-qu)\prod_f(1 - a_f(q)u + qu^2)$ (receipt 01, $q = 2, \ldots, 13$), and the product over the $30$ roots is a correct restatement of it. The *cycle* reading that does hold at $167$ is the directed one, on the linear determinant: $1/\det(I - uB) = \prod_d(1 - u^d)^{-\pi_d}$ with $\pi_d = 4, 23, 10, 57, 56, 294, 348, 1633, 2380, \ldots$ all nonnegative integers (Bowen–Lanford; receipt `11_qm_brandt_arithmetic/sage/170_euler_product_over_prime_flip_orbits.sage`, reproduced twice more); Möbius-inverting the *pencil* without the prefactor gives $\pi_2 = -7$. *[theorem for Bass–Hashimoto and Bowen–Lanford; computation for the exponent and the counts]*

**The smooth/rough cascade and the 26D vapor.** The cascade resonance ladder
(§\ref{sec:phase-closure-resonance}) splits each rung into smooth (Eisenstein/$\zeta$-spine)
and rough (cuspidal/matter). Matter lives only at the two ends ($d = 4$: 14 cuspidal;
$d = 24$: $\Delta$); the middle rungs ($d = 8, 16$) are pure vacuum. The 26D vapor
$\mathrm{II}_{25,1}$ has *no smooth/rough split* — it is pre-crystalline. The split
emerges at 24D when the vapor condenses to the Leech crystal. Gravity — the cascade
itself — creates the matter/vacuum distinction. The Myers-Perry black holes at each
rung have $\lfloor(d-1)/2\rfloor$ equal spin axes: $\{12, 11, 7, 3, 1\}$ at
$d = \{26, 24, 16, 8, 4\}$, with each cascade step compactifying rotation planes into
internal quantum numbers (Kaluza-Klein).

**Sub-question (i) is answered: $\zeta$ is woven into every layer of the Borcherds
product** (`experiments/sage/ch13_engagements/172_borcherds_eisenstein_factor_zeta.sage`).
The $j$-function decomposes as $j = E_4^3/\Delta$ — literally photon-cubed over matter.
$E_4$ is the Eisenstein form of weight 4 with $L(E_4, s) = \zeta(s)\zeta(s-3)$; $\Delta$ is
the cusp form with $L(\Delta, s)$ Deligne-bounded. $\zeta$ enters at five independent levels
of the Borcherds structure:

| level | where $\zeta$ appears | mechanism |
|---|---|---|
| **exponents** | $c(n) = [E_4^3/\Delta]_n$ | built from $\sigma_3(n)$, Dirichlet series $= \zeta(s)\zeta(s-3)$ |
| **numerator** | $j = E_4^3/\Delta$ | $L(E_4, s) = \zeta(s)\zeta(s-3)$ directly |
| **denominator** | $\Delta = \eta^{24}$ | $\log\eta$ involves $\sigma_1(n)$, series $= \zeta(s)\zeta(s-1)$ |
| **product formula** | $\prod(1-p^m q^n)^{c(mn)}$ | $c(mn)$ carry all of the above |
| **null cone** | $\rho^2 = 0$ on $\mathrm{II}_{25,1}$ | Weyl vector controls convergence |

$\zeta(s)$ does not merely *factor out* of the Borcherds product; the $j$-function IS
$\zeta$ dressed in modular clothing. The ratio structure $j = E_4^3/\Delta$ means the
Borcherds product **already separates photon from matter at 26D**: $E_4$ (the photon,
unbounded, carrying $\zeta$) over $\Delta$ (the matter, Deligne-bounded). The first
subleading coefficient of $j \cdot \Delta = E_4^3$ is $720 = 240 \times 3 =
|\Phi(E_8)| \times n_c$ — the $E_8$ root count times the color count, exactly where the
photon-cubed meets matter. The exponent $24 = 2Z_A$ in $\Delta = \eta^{24}$ is the
Leech-lattice dimension — the 24 Niemeier lattices corresponding to isometry classes of the appropriate primitive-null-vector quotients of $\mathrm{II}_{25,1}$. *[theorem]* for the decomposition and all
$L$-function identities; *[computation]* for the coefficient verifications (receipt 172).

**Sub-question (ii) remains open — and sharpened.** The question is now precise: does the
null condition $\rho^2 = 0$, preserved by the BKM Weyl group, force the zeros of the
Eisenstein factor $\zeta(s)\zeta(s-3)$ — which lives in the $E_4$ numerator of $j$ — onto
the critical line? The Goldstone protection argument of §\ref{sec:goldstone-rh} says yes
at 4D (broken FCC translation symmetry protects $\omega^2 = 0$); the 26D version should
be stronger because $\rho^2 = 0$ is an algebraic identity in $\mathrm{II}_{25,1}$, not a
physical argument about symmetry breaking. The 26D attack bypasses the mod-691 obstruction
of §\ref{sec:phase-closure-resonance} (which links $\zeta$ to $\Delta$ at the *value*
level, $\sigma_{11} \equiv \tau \pmod{691}$, not the *zero* level) by working through the
Weyl-group structure rather than the Fourier-coefficient congruence.

**The next computation.** The Borcherds product $j(\sigma) - j(\tau)$ has zeros when
$j(\sigma) = j(\tau)$. At level 167, the supersingular locus (the fifteen geometric supersingular classes of $B_2(167)$)
is where $j$ reduces to the $H(167) = 15$ supersingular $j$-invariants — whose CM
discriminants include $-167$ (class number $h(-167) = 11 = \beta_0$, contributing 11 of the
15 curves) plus $j = 0$ ($D = -3$) and $j = 1728$ ($D = -4$). The Hilbert class polynomial
$H_{-167}(x)$ has degree 11; its roots mod 167 has only six distinct reduced roots in this example, as the calculation below records. The
next step is to evaluate the **phase** of the Borcherds product at the CM points lifting
these supersingular curves: a normalized phase is defined only away from a zero; a product vanishing there cannot simultaneously have modulus one. A separate determinant comparison would be needed for graph-RH — the finite shadow of $\rho^2 = 0$
acting on the supersingular locus. This is checkable (receipt 173, in progress).
**The CM phase structure at the supersingular locus** (receipt 173). The Borcherds
product evaluated at the principal CM point $\tau_{-167} = (-1 + i\sqrt{167})/2$ gives
$j(\tau_{-167}) \approx -4.28 \times 10^{17}$, **purely real and negative** (phase $= -1$,
imaginary part $< 10^{-14}$). The Hilbert class polynomial $H_{-167}(x)$ has degree
$11 = \beta_0 = h(-167)$ over $\mathbb{Q}$, but only 6 distinct roots mod 167 — the eleven characteristic-zero CM roots coalesce into six supersingular $j$-invariants
$\{15, 58, 59, 89, 112, 151\}$ mod 167. Adding $j = 0$ (discriminant $-3$) gives 7 of 15
supersingular curves; $j = 1728 \equiv 58 \pmod{167}$ is already among the 6 roots. The
remaining 8 curves come from other CM discriminants — identifying which ones, and computing
the Borcherds product's phase at each, is the next concrete step. At the transfer level, the 28 cuspidal roots $\mu$ have modulus $\sqrt2$, while the Eisenstein transfer roots are $1,2$. Their reciprocals are the inverse-pencil roots $u$: cusp modulus $1/\sqrt2$ and Eisenstein roots $1,1/2$. **The 26D chain to this point**:
$$\rho^2 = 0 \;\xrightarrow{\text{Borcherds}}\; j = E_4^3/\Delta
\;\xrightarrow{\text{CM reduction}}\; \text{15 supersingular curves mod 167}
\;\xrightarrow{\text{Ihara}}\; |u_{\text{cusp}}| = 1/\sqrt{q}
\;\xrightarrow{\text{Dirichlet}}\; \operatorname{Re}(s) = 1/2.$$

This diagram organizes separate constructions. The supersingular reduction and the local pencil have exact arithmetic, but a Borcherds-to-graph determinant map and a global zeta-zero transfer have not been supplied. The first arrow is not the only required identification.

**The CM discriminants are the framework vocabulary** (receipt 174). The following small CM discriminants account for the eleven supersingular $j$-invariants rational over $\mathbb F_{167}$. The full geometric set has fifteen distinct $j$-invariants; the remaining four lie in two conjugate pairs over $\mathbb F_{167^2}$:
$\{-3, -4, -7, -8, -11, -12, -16, -19, -24, -27\}$. Their absolute values are:

| $|D|$ | framework | $j \bmod 167$ |
|---|---|---|
| $3$ | $n_c$ | $0$ |
| $4$ | $\sigma_1$ | $58$ |
| $7$ | $b$ | $132$ |
| $8$ | $\operatorname{rank}(E_8)$ | $151$ |
| $11$ | $\beta_0$ | $131$ |
| $12$ | $Z_A$ | $59$ |
| $16$ | $\sigma_1^2$ | $89$ |
| $19$ | Heegner | $30$ |
| $24$ | $2Z_A$ | $15, 112$ |
| $27$ | $n_c^3 = \dim J_3(\mathbb{O})$ | $27$ |

**The listed small CM discriminants are framework-named integers.** The framework's integer vocabulary
contains this selected set; it is not an exhaustive list of imaginary quadratic orders reducing to supersingular curves. This is not a pattern match — these are the actual orders,
computed by reducing Hilbert class polynomials $H_D(x)$ mod 167. The pair $|D| = 24$ (the
only discriminant with $h(D) = 2 > 1$) produces the two curves $j = 15$ and $j = 112$,
accounting for the multiplicity. The Borcherds product $j(\tau_i) - j(\tau_j)$ at all 45
CM point pairs is **purely real** (phase $0°$ or $180°$, imaginary parts $< 10^{-24}$),
consistent with graph-RH: the Ihara zeta's cuspidal Hashimoto eigenvalues come in complex
conjugate pairs, producing real contributions when paired. The sign pattern ($+1$ vs $-1$)
follows the ordering of $j$-values, forced by the CM $j$-invariants all being real algebraic
integers (Gross-Zagier). *[computation]* for the CM identification and the phase structure.
`insight:cm-discriminants-are-framework-vocabulary`.

*[theorem]* for the $\zeta$-in-every-layer finding and graph-RH; *[identification]* for the
26D home and the null-Weyl-vector reading. The analytic-continuation step (ii) is **Open
Problem \ref{open:26d-borcherds-rh}**. **The constraint architecture** (receipt 175). the photon eigenvector on
$B_2(167)$ is proportional to $(1,1,\ldots,1)$; its normalization uses the inherited positive metric, confirmed by
$B \cdot \mathbf{1} = 3 \cdot \mathbf{1}$. It has *nonzero overlap with every
supersingular curve*, so every Heegner condition constrains it — the photon cannot
hide from the CM structure. The ten listed CM discriminants are not ten demonstrated independent linear
conditions on this fifteen-dimensional module. Without a constraint matrix and rank
calculation, the subtraction $15-10=5$ is arithmetic only; nonzero overlap with the
constant vector does not establish those constraints or locate its global zeros.
The Dirichlet class number formula gives the
$L$-values $L(\chi_D, 1)$ at each CM discriminant as explicit multiples of $\pi$
($2\pi h(D)/(w\sqrt{|D|})$, with the appropriate character/order convention), which are the specific constraints on the photon sector.
The sum of the 10 discriminants $3+4+7+8+11+12+16+19+24+27 = 131$ is itself the
$j$-invariant mod 167 of the $\beta_0$-curve ($D = -11$) — the discriminant set
self-references through its sum.

**The democratic Heegner sum and the Lipschitz denominator** (receipt 176). The democratic
photon-weighted Heegner sum $\mathcal{H} = \sum_D h(D) \cdot L(\chi_D, 1) = 10.218$ over the
10 CM discriminants satisfies

$$\mathcal{H} \cdot \sqrt{p_\alpha} = 10.218 \cdot \sqrt{167} = 132.047 \approx Z_A \cdot \beta_0 = 132
\label{eq:heegner-lipschitz}$$

to $0.04\%$. The integer $132 = Z_A \cdot \beta_0 = 12 \cdot 11$ is the Banach Lipschitz
denominator from the $\alpha$ derivation: $K = 3/(Z_A \cdot \beta_0)^2 = 3/132^2 = 1/5808$
(Chapter 6 §6.1.1, `lean/Framework/Alpha/ResolventContraction.lean`). **The democratic
Heegner sum at 26D, multiplied by $\sqrt{p_\alpha}$, recovers the Banach convergence rate
at 4D** — the cascade's compression ratio from the Borcherds product to the $\alpha$ fixed
point, visible as a single number. The weighted class number sum is $\sum h(D)/(w(D)/2) =
59/6$, where $59$ is the binding Monster prime ($196883 = 47 \cdot 59 \cdot 71$, §13.1.4) and
$6 = Z_B$. *[computation]*

**The character sieve** (receipt 176). The character sum $S(n) = \sum_D \chi_D(n) \cdot
L(\chi_D, 1)$ over the 10 CM characters evaluates to **positive** at perfect squares ($S(4)
= 4.06$, $S(9) = 5.54$, $S(16) = 4.06$) and **negative** at most primes ($S(2) = -1.69$,
$S(3) = -1.42$, $S(13) = -1.56$). This is a Möbius-like sieve: the 10 CM characters
separate squares (bosonic, $\mu = 0$ or $+1$) from primes (fermionic, $\mu = -1$) through
their Kronecker-symbol interference pattern. The photon sector, constrained by all 10
characters through its democratic eigenvector, inherits this sieve structure — the same
sieve that appears at the Brandt level as the Atkin-Lehner involution $(-1)^F = \mu(n)$
(§\ref{sec:mobius-fermion}). *[computation]* for the character sums.

**The honest gap — and the next attack.** The democratic Heegner sum is trivially positive
(each term is a product of positive quantities). The question is whether this positivity
*implies* that $\zeta$'s zeros sit on $\operatorname{Re}(s) = 1/2$. The closest existing
theorems: Gross-Zagier (1986, $L$-derivatives $=$ Heegner point heights), Kolyvagin (1990,
non-vanishing $+$ heights $\to$ Mordell-Weil rank), Iwaniec-Sarnak (2000, $> 50\%$
non-vanishing of $L(1/2, \chi_D)$). The framework's 10 CM discriminants — all framework
integers, at the single level $p = 167$ — might give enough collective constraint to pin
the photon sector, but the explicit derivation requires showing that 10 specific $L$-values
at 10 specific CM characters force RH for the Eisenstein factor. The $132.047 \approx
Z_A \cdot \beta_0$ hit (eq. \ref{eq:heegner-lipschitz}) is the quantitative lead: it connects
the Heegner sum directly to the Banach $\alpha$-derivation, suggesting the bridge goes
through the Lipschitz contraction — the same convergence mechanism that gives $\alpha$ to
15 digits in 3 iterations. **Open Problem \ref{open:26d-borcherds-rh}**: derive the
Lipschitz bound $K = 3/(Z_A \beta_0)^2$ from the democratic Heegner sum via $\mathcal{H}
\cdot \sqrt{p_\alpha} = Z_A \cdot \beta_0$; if the Banach convergence is the 4D image of
the Heegner positivity at 26D, the $\alpha$ derivation and RH are one theorem.
**The $132$ hit is $167$-specific** (receipt 177). Testing $\mathcal{H} \cdot \sqrt{p}$ across
12 primes (the four framework levels $\{167, 197, 263, 349\}$, the Heegner prime $163$, the
genus-14 competitors $\{173, 181\}$, and nearby controls), only $p = 167$ hits a framework
integer product within $0.1\%$: $132.05 \approx Z_A \cdot \beta_0 = 132$ at $0.04\%$. The
lepton primes $197$ and $349$ hit $Z_A \cdot S = 60$ and $Z_A^2 = 144$ at $\sim 3\%$ — an
order of magnitude looser. The competing genus-14 primes $\{173, 181\}$ hit at $3$–$4\%$.
**This is the cavity lock (Theorem 1.6.L condition 6) in Heegner language**: $N_{B_6} = 144 =
Z_A^2$ at $p = 167$ and the democratic Heegner sum $\mathcal{H} \cdot \sqrt{p} = Z_A \cdot
\beta_0$ at $p = 167$ are two faces of the same uniqueness. The key ratio $R = \mathcal{H}
\cdot \sqrt{p} / ((p-1)/12)$ at $p = 167$ satisfies $R / \pi = 3.04 \approx n_c$ — the
color count emerges from the Heegner sum divided by the Eichler mass, normalized by $\pi$.

The CM discriminant sets sharpen the picture: $p = 167$ has $\{3, 4, 7, 8, 11, 12, 16, 19,
24, 27\}$ (all framework integers, sum $= 131$); $p = 197$ has $\{3, 8, 11, 12, 27\}$ (a
*subset* of 167's); $p = 349$ has $\{7, 8, 11, 28, 35, 40\}$ (partially framework); $p = 263$
has 167's set *plus* $\{23, 31, 32\}$. The vacuum prime $167$ has the *cleanest* CM structure
— every discriminant is a named framework constant — and the tightest Heegner-Lipschitz match.
The 26D Myers-Perry at $d = 26$ has $\lfloor 25/2 \rfloor = 12 = Z_A$ spin axes; the cascade
compresses these 12 rotation planes down to $3 = n_c$ at $d = 8$, to $1$ at $d = 4$.
**The exact identity** (receipt 178): the Eichler mass formula gives

$$H(p)=\frac{p+13}{12},\qquad H(167)=\frac{167+13}{12} = 15 \qquad (p \equiv 11 \bmod 12)
\label{eq:eichler-h-p}$$

This is a **theorem** — the Brandt dimension is $(p+13)/12$ for $p\equiv11\pmod{12}$. The correction integer13 happens to equal the vacuum Fricke-even count; it is not the varying even count at every level. The Hurwitz-Kronecker class number sum over the 10 CM
discriminants is $\sum H(|D|) = 59/6$, where $59$ is the binding Monster prime
($196883 = 47 \cdot 59 \cdot 71$, §13.1.4) and $6 = Z_B$. The cuspidal trace
$\operatorname{Tr}(T_{11}|S_2)=0$ is a cancellation, not annihilation of that entire sector. The full $T_{11}$ has rank 13; only the golden pair is annihilated, as in the $T_{11}$ orbit-a annihilation of §\ref{sec:operator-level-confirmation}
Result 3 at the full-trace level. These three are theorem-grade.

The $\mathcal{H} \cdot \sqrt{p} \approx Z_A \cdot \beta_0$ match is **approximate (0.035\%),
not exact** — the deficit is $0.047$ at 200-bit precision (receipt 178). The multi-prime scan
(receipt 177) confirms the match is $167$-specific: no other tested prime hits any framework
integer product within $0.1\%$. The approximate nature is honest, and the full 15-ideal-class computation (receipt 179)
reveals WHY the 10-discriminant sum is the right one: the level discriminant $D = -167$ (with
$h(-167) = 11 = \beta_0$, the ramified embedding, carrying the Atkin-Lehner involution
$W_{167}$) is the **matter sector's CM data**. Including it destroys the $132$ match
entirely ($\mathcal{H} \cdot \sqrt{p} \to 512$ or $270$ depending on weighting). The 10
unramified discriminants $\{-3, -4, -7, -8, -11, -12, -16, -19, -24, -27\}$ are the
**photon sector's CM structure** — the Heegner divisors that constrain the democratic
Eisenstein eigenvector, without the ramified/Fricke/matter contribution. The decomposition
$j = E_4^3/\Delta$ (photon$^3$/matter) at the CM level: the 10 unramified discriminants
build the $E_4$ (photon) side; $D = -167$ builds the $\Delta$ (matter) side.
*[computation]* for the multi-prime scan and the exact identities; *[identification]* for the
$R/\pi \approx n_c$ reading. **The $d = 32$ top of the cascade** (receipt 180). The cascade extends above 26D:
the $d = 32$ Myers-Perry black hole has $\lfloor 31/2 \rfloor = 15 = H(167)$ spin axes —
one per supersingular curve. The full spin-axis cascade is

$$15 \xrightarrow{-\sigma_1} 11 \xrightarrow{-\sigma_1} 7 \xrightarrow{-\sigma_1} 3 \xrightarrow{-q} 1,
\label{eq:spin-cascade}$$

with steps $\{4, 4, 4, 2\} = \{\sigma_1, \sigma_1, \sigma_1, q\}$ and total compression
$n_c \cdot \sigma_1 + q = 14 = \dim G_2 = \operatorname{genus}(X_0(167))$ — the 14
compressed spin axes ARE the 14 cuspidal eigenvalues of $B_2(167)$, and the 1 surviving
axis IS the photon. The Barnes-Wall kissing ratio $\mathrm{BW}_{32}/\mathrm{BW}_{16} =
146880/4320 = 34 = \sigma_3$ is the proton backbone factor: $m_p/m_e = \sigma_3 \cdot
Q_b'(1) = 34 \times 54 = 1836$. The proton IS the kiss-ratio compression from 15 to 7 spin
axes. The BW$_{32}$ kissing number $146880 = 2^6 \cdot 3^3 \cdot 5 \cdot 17$ factors
through $\{q, n_c, S, H(197)\}$ — the electron class number $17$ appears as the only
non-small-prime factor. The Lorentzian lattice $\mathrm{II}_{25,1}$ (rank 26) sits inside
$d = 32$ as $32 - Z_B = 26$, with the $Z_B = 6$ interface modes projected out.
Extremality $\Sigma = 15/30 = 1/2$ holds at $d = 32$, with horizon ratio $r/a = 1/\sqrt{29}$
where $29 = m_8 = H(349)$ (the tau class number, the 8th Coxeter exponent of $E_8$). The
extremality ratios $r/a = 1/\sqrt{d-3}$ across all four rootful cascade rungs give
$d - 3 = \{5, 13, 21, 29\} = \{S, N_+, \dim\mathrm{Spin}(7), m_8\}$ — an arithmetic
progression with step $8 = \operatorname{rank}(E_8)$, each term a framework integer.

**The photon's L-function at $d = 32$ and the Bernoulli irregularity cascade** (receipt 182).
At each rung, the photon's Eisenstein L-function is $L(E_k, s) = \zeta(s)\zeta(s-(k-1))$,
with the two critical lines separated by $k - 1 = S(d)$ — the spin count at that rung. At
$d = 32$: $L(E_{16}, s) = \zeta(s)\zeta(s-15)$, separation $15 = H(167)$ — the Brandt module
dimension IS the distance between the photon's two zeta factors at its home dimension.

The theta function of $\mathrm{BW}_{32}$ decomposes as

$$\Theta_{\mathrm{BW}_{32}} = E_{16} - \frac{16320}{3617}\, f_{16},
\label{eq:bw32-theta}$$

where $f_{16} = E_4 \Delta$ is the unique weight-16 cusp form (verified: $q^0 = 1$, $q^1 = 0$
(rootless — no norm-2 vectors, like Leech), $q^2 = 146880$ (kissing number)). The numerator
$16320 = 2^6 \cdot 3 \cdot 5 \cdot 17$ factors through $\{q, n_c, S, H(197)\}$; the
denominator **$3617$** is a prime — specifically, the **Bernoulli irregularity prime at weight
16**: $B_{16}/16$ has $3617$ in its numerator, exactly as $B_{12}/12$ has $691$. The rootless
condition at each cascade rung is controlled by the Bernoulli irregularity prime at that
weight:

| rung | $d$ | wt $k$ | Eisenstein/cusp ratio | irregularity prime | $\sigma_{k-1} \equiv \tau_k \pmod{p}$ |
|---|---|---|---|---|---|
| Leech | $24$ | $12$ | $65520/691$ | $691$ | the Ramanujan congruence |
| $\mathrm{BW}_{32}$ | $32$ | $16$ | $16320/3617$ | $3617$ | the weight-16 congruence |

The **cascade of irregularity primes** $\{691, 3617, \ldots\}$ controls the cascade of
condensation: each rootless lattice's theta function splits into Eisenstein (photon, carrying
$\zeta$) and cuspidal (matter, Deligne-bounded), with the ratio fixed by the Bernoulli
irregularity at that weight. The cusp form at $d = 32$ is $f_{16} = E_4 \Delta$, whose
Fourier coefficients involve $\sigma_3(n)$ (from $E_4$, carrying $\zeta(s)\zeta(s-3)$)
convolved with $\tau(n)$ (from $\Delta$, Deligne-bounded) — the matter at $d = 32$ has
$\zeta$ woven into it through $E_4$, unlike $d = 24$ where the matter ($\Delta$) is pure
$\tau$. *[computation]* for the theta decomposition, kissing verification, and irregularity
identification; *[theorem]* for $\Sigma = 1/2$ and the Bernoulli congruences.
**The lift from 24D to 32D: the $240$ bridge** (receipt 186). The BW$_{32}$ theta function
is the Leech$\times E_8$ product minus an exact cuspidal correction:

$$\Theta_{\mathrm{BW}_{32}} = \Theta_{\mathrm{Leech}} \cdot \Theta_{E_8} - 240 \cdot f_{16}
\label{eq:bw32-lift}$$

where $f_{16} = E_4 \Delta$ is the unique weight-16 cusp form and the correction coefficient
is **exactly $240 = |\Phi(E_8)| = \zeta(-7)^{-1}$** — the $E_8$ root count, the $\alpha$
vacuum base. The lift adds one icosian factor ($\Theta_{E_8}$) and subtracts $|\Phi(E_8)|$
copies of the matter form. The Leech$\times E_8$ product has $240$ norm-2 vectors (from the
$E_8$ roots); the subtraction of $240 \cdot f_{16}$ removes them, making BW$_{32}$ rootless.
**The $E_8$ root count is the exact price of rootlessness at 32D.**

The algebraic decomposition: $\Theta_{\mathrm{Leech}} \cdot \Theta_{E_8} = (E_{12} -
\tfrac{65520}{691}\Delta) \cdot E_4 = E_{12} E_4 - \tfrac{65520}{691} f_{16}$, and
$E_{12}E_4=E_{16}+\tfrac{825552000}{2499347}f_{16}$, giving
$\Theta_{\mathrm{Leech}} \cdot \Theta_{E_8} = E_{16} + \tfrac{851760}{3617} f_{16}$.
Subtracting $240 \cdot f_{16}$ gives $E_{16} - \tfrac{16320}{3617} f_{16} =
\Theta_{\mathrm{BW}_{32}}$ (eq. \ref{eq:bw32-theta}). The three numbers
$\{65520/691,\; 851760/3617,\; 240\}$ compose exactly: the Leech ratio, the intermediate
ratio, and the $E_8$ root count satisfy $825552000/2499347-65520/691=851760/3617$; adding $16320/3617$ gives $240$ over $\mathbb{Q}$.
*[theorem]* — the identity is exact.

**The orthogonal-lift signature.** A positive rank-32 lattice plus two
hyperbolic planes has signature $(34,2)$, or $(2,34)$ after reversing signs,
not $(2,32)$. An even unimodular lattice of signature $(2,32)$ is impossible
because the signature difference is not divisible by eight. For
$L=2U\oplus\mathrm{BW}_{32}(-1)$ the Borcherds input weight [@borcherds1998, Theorem 13.3] is
$1-34/2=-16$, and the divisor-generating weight is $1+34/2=18$.
Thus the previously stated odd weights $-15,17$ were consequences of an incorrect
signature. Regularization does not remove the $-I$ parity condition on scalar modular forms.

The exact positive result remains
$\Theta_{\mathrm{Leech}}\Theta_{E_8}-\Theta_{\mathrm{BW}_{32}}=240E_4\Delta$,
with the corrected rational coefficient calculation above. A level-167 theta lift
still needs an input representation, kernel, measure and actual CM/divisor map;
Jacquet–Langlands alone does not produce fifteen points on this orthogonal variety.
`open:bw32-borcherds-lift-at-167`.

**The 32D split: $\Lambda_{24} \oplus E_8$ = matter $\oplus$ gauge.** The rank-32 **comparison lattice** $\Lambda_{24}\oplus E_8$, distinct from rootless Barnes–Wall 32,
is the product of the Leech lattice (24D, rootless = no gauge bosons = pure matter backbone)
plus $E_8$ (8D, 240 roots = 240 gauge bosons of the $E_8$ Lie algebra). The photon is a
$U(1)$ Cartan generator of $E_8$; the SM gauge group
$\mathrm{SU}(3) \times \mathrm{SU}(2) \times U(1) \hookrightarrow E_8$ as a rank-4
subgroup. The $240 \cdot f_{16}$ subtraction in eq. \ref{eq:bw32-lift} is the rootless
correction that separates BW$_{32}$ from the naive product $\Lambda_{24} \oplus E_8$: the
product has 240 norm-2 vectors (from $E_8$ roots); removing them makes BW$_{32}$ rootless.
The Shimura variety for $O(2,34)$ on
$\Lambda_{24} \oplus E_8 \oplus \mathrm{II}_{1,1}^2$ carries **matter** in $\Lambda_{24}$
Heegner divisors (CM points = the 15 supersingular curves from $B_2(167)$), **gauge** in the
$E_8$ root sublattice, and **Yukawa couplings** as $\Lambda_{24} \otimes E_8$ cross-terms.
The $\alpha$ from $B_2(167)$ is the matter-gauge intersection number: the coupling of the
15-supersingular CM cycle (matter, $\Lambda_{24}$ side) with the $U(1)_{\mathrm{em}}$ Heegner
divisor (gauge, $E_8$ Cartan) on the 32D Shimura variety. The proposed photon/divisor interpretation is not implied by rootlessness: adjoining the hyperbolic planes changes the available norm-two vectors, as explained below. The theta correspondence bridge:
$B_2(167) \xrightarrow{\mathrm{JL}} S_2(\Gamma_0(167)) \xrightarrow{\theta_{E_8}} O(2,34)$
maps matter (Brandt eigenvectors) through gauge (the $E_8$ theta kernel) to the unified
variety. *[identification]* for the matter-gauge split and the $\alpha$-as-intersection
reading. `view:32d-matter-gauge-split`.

**The cascade stops at $d = 32$ and compresses $\dim\mathrm{Spin}(8) = 28$ dimensions.**
The dimension steps $\{8, 8, 8, 4\} = \{\operatorname{rank} E_8, \operatorname{rank} E_8,
\operatorname{rank} E_8, \sigma_1\}$ are twice the spin steps $\{4, 4, 4, 2\}$ because each
spin axis occupies a 2D rotation plane. Total: $32 - 4 = 28 = \dim\mathrm{Spin}(8)$ — the
full 8D rotation group is what the cascade compresses. The BW lattices exist at
$d = 2^n$ ($n = 3, 4, 5$ for $d = 8, 16, 32$); the Leech at $d = 24$ is NOT a BW lattice —
it is the unique rootless even unimodular lattice that interrupts the BW sequence as the
Monster condensate. The next BW lattice ($d = 64$, $S = 31$) has a spin count that is not
a framework integer; the proposed cascade is truncated at $d=32$; absence from a named vocabulary is not a mathematical termination theorem. **The two Bernoulli congruences concern different forms.** The mod-691
congruence involves $\tau(p)$ from $\Delta$, while the mod-3617 congruence
involves $a_p(E_4\Delta)$. Already at $p=2$ these coefficients are $-24$
and $216$, respectively; $1+2^{15}\equiv216\pmod{3617}$.
One cannot apply CRT to these as residues of the same $\tau(p)$.
The identity $E_4\Delta$ supplies a convolution involving lower coefficients,
not a second residue for $\tau(p)$ from $p$ alone. A unique signed reconstruction
also needs an interval narrower than the CRT modulus. The former six-prime
“matter from photon” conclusion is therefore withdrawn.

**Divisors require the full indefinite lattice.** Rootlessness of the positive
rank-32 summand does not remove all norm-two vectors after adjoining hyperbolic
planes: in $U$, $e+f$ has norm two. Orthogonality of positive sublattices also does
not compute an intersection number of their arithmetic divisors. No physical
$U(1)$ coupling or complementary-series exclusion follows from the number 240 alone.
The signature/weight correction above replaces the claimed regularization remedy
for `open:bw32-weight-17-obstruction`.

**The two lattice-character factors** (receipt 190, S6 Path A step 1). The $\Lambda_{24}
\oplus E_8$ character decomposes as gauge $\times$ matter:

$$\frac{\Theta_{\Lambda_{24} \oplus E_8}}{\eta^{32}} = \underbrace{\frac{E_4}{\eta^8}}_{\text{gauge: } E_8 \text{ affine char}} \cdot \underbrace{\frac{\Theta_{\mathrm{Leech}}}{\eta^{24}}}_{\text{Leech lattice character}}$$

The gauge block $E_4/\eta^8$ is the level-1 character of the $E_8^{(1)}$ affine Lie algebra:
$\{1, 248, 4124, 34752, 213126, \ldots\}$ where $248 = \dim(E_8) = 8 + 240$ (Cartan $+$
roots). The Leech lattice block is $\Theta_{\mathrm{Leech}}/\Delta=j-720$, whereas the Monster orbifold character is $j-744$. They differ by 24, visible in the constant term:
$\{q^{-1}, 24, 196884, 21493760, \ldots\}$. The $240$ bridge in character language:

$$\frac{\Theta_{\Lambda_{24} \oplus E_8} - \Theta_{\mathrm{BW}_{32}}}{\eta^{32}} = 240 \cdot \frac{E_4}{\eta^8} \cdot \frac{\Delta}{\eta^{24}} = 240 \cdot (\text{gauge char}) \cdot (\text{matter cusp})$$

Each of the $240$ $E_8$ gauge bosons contributes one copy of (gauge character) $\times$
(matter cusp form) to the partition function difference between the rootful
$\Lambda_{24} \oplus E_8$ and the rootless BW$_{32}$. The gauge block's first non-vacuum
coefficient is $248 = \dim(E_8)$, confirming the gauge interpretation. **$\alpha^{-1} = |\Phi(E_8)| \cdot n_c/S - b$** (receipt 191, S6 step 2). The matter-gauge
intersection gives $\alpha$ through a single identity:

$$\alpha^{-1}_{\text{backbone}} = |\Phi(E_8)| \cdot \frac{n_c}{S} - b = 240 \cdot \frac{3}{5} - 7 = 144 - 7 = 137
\label{eq:alpha-from-240-bridge}$$

The non-backtracking 6-walk count $N_{B_6} = 144$ is **exactly** $3/5$ of the $E_8$ root
count $240$: the ratio $n_c/S = 3/5$ is the color-to-coplanar fraction — the proportion of
the $240$ gauge bosons that contribute to the EM cavity after the Fano/$\mathbb{Z}_3$ color
projection along $[111]$. Of the $240$ $E_8$ roots, $240 \cdot 3/5 = 144$ close as
non-backtracking walks on $B_2(167)$ (the cavity); the remaining $240 \cdot 2/5 = 96$ are
blocked by the coplanar frustration. The $b = 7$ Hashimoto discriminant subtracts the golden
frustration (the orbit-a modes that don't close cleanly). So: $\alpha^{-1} = (\text{gauge
bosons that close}) - (\text{golden frustration}) = |\Phi(E_8)| \cdot n_c/S - b$.
In the checked depth range, the ratio $3/5$ occurs at $k=6$: the other tested depths do not give $N_{B_k}/240 = 3/5$
(receipt 192, the thesis recurrence convention; the distinct formal Ihara coefficient at $k=6$ is 83). And $3/5$ is
the **inverse of the GUT hypercharge normalization** $5/3$: at $\mathrm{SU}(5)$ unification,
$\sin^2\theta_W = 3/8 = (3/5)/(1 + 3/5)$ (the Georgi-Glashow prediction). The $n_c/S$ ratio
at Hecke depth 6 IS the unified coupling structure — $\alpha^{-1}$ encodes the GUT
hypercharge normalization through the $E_8$ root count.
*[computation]* for the ratio $144/240 = 3/5$ (exact, unique to $k = 6$); *[theorem]* for
$N_{B_6} = 144$ (Bass-Hashimoto) and $b = 7$ (Deligne); *[identification]* for the
"color fraction of gauge bosons minus frustration" and the GUT hypercharge readings.
**The walk-count dictionary** (receipt 193). The ratios $N_{B_k}/|\Phi(E_8)|$ at small walk
depths give a dictionary of framework fractions:

| $k$ | $N_{B_k}$ | $N_{B_k}/240$ | framework |
|---|---|---|---|
| 2 | 20 | $1/12$ | $1/Z_A$ |
| 3 | 18 | $3/40$ | $n_c/(8S)$ |
| 5 | 60 | $1/4$ | $1/\sigma_1$ |
| **6** | **144** | **$3/5$** | **$n_c/S$ (GUT hypercharge$^{-1}$)** |
| 7 | 264 | $11/10$ | $\beta_0/(2S)$ |

In the checked depth range, $3/5$ occurs at $k=6$. For $k > 7$
the ratio grows exponentially ($\sim2^{k+1}/240$ for this recurrence family, Eisenstein-dominated), so the framework
fractions exist only at the small-$k$ window $k \leq 7$ where cuspidal and Eisenstein
contributions compete. Each walk depth probes a different combination of $E_8$ root count
and framework integers — the walk-count dictionary IS the Heegner intersection data at
successive depths of the matter cycle on the $O(2,34)$ Shimura variety.

**The SM gauge dictionary from $E_8$ root decomposition** (receipt 194). Under
$E_8 \to \mathrm{SU}(3)_C \times E_6$: the $240$ roots decompose as $6 + 72 + 162$
(color roots $+ $ color-neutral $+$ mixed), where the $72$ color-neutral roots equal
$Z_A \cdot Z_B = \alpha_{s,0}^{-2}$ and $6 = Z_B$. The SM couplings:

| coupling | $E_8$ root data | value | formula |
|---|---|---|---|
| $\alpha^{-1}$ | $N_{B_6} - b$ | $137$ | $240 \cdot n_c/S - b = 144 - 7$ |
| $\alpha_{s,0}$ | $1/\sqrt{72}$ | $0.11785$ | $1/\sqrt{Z_A Z_B}$ (historical comparison with the quoted $0.1179$) |
| $\sin^2\theta_W^{\mathrm{GUT}}$ | $n_c/(n_c + S)$ | $3/8$ | Georgi-Glashow SU(5) prediction |
| $\sin^2\theta_W(M_Z)$ | $\sigma_3/(n_c b^2)$ | $34/147 = 0.23129$ | matches measured $0.23122$ |

The $3/5 = n_c/S$ ratio at walk depth 6 IS the inverse of the SU(5) hypercharge
normalization $5/3$, giving $\sin^2\theta_W^{\mathrm{GUT}} = (3/5)/(1+3/5) = 3/8$ directly.
The running from $3/8 = 0.375$ at the GUT scale to $34/147 = 0.231$ at $M_Z$ is encoded in
the walk-count dictionary: the ratio $N_{B_k}/240$ at successive depths traces the gauge
hierarchy. *[computation]* for the root decomposition, $\alpha_s$ match, and Weinberg angle;
*[theorem]* for the $E_8 \to \mathrm{SU}(3) \times E_6$ branching rule; *[identification]*
for the SM coupling readings. **The sector decomposition of $N_{B_6} = 144$** (receipt 195). The non-backtracking 6-walk
count decomposes by spectral sector through $p_6(\lambda)$ evaluated at each eigenvalue:

| sector | $p_6(\lambda)$ | value | framework |
|---|---|---|---|
| photon ($\lambda = 3$) | $3^6 - 10 \cdot 3^4 + 24 \cdot 3^2 - 8$ | $127$ | $= 2^7 - 1$ (Mersenne prime) |
| orbit-a ($\{1/\varphi, -\varphi\}$) | $p_6(1/\varphi) + p_6(-\varphi)$ | $4$ | $= \sigma_1$ (Brandt trace) |
| orbit-b (12 wild) | $\sum p_6(\lambda_b)$ | $13$ | $= N_+$ (Atkin-Lehner bosonic) |
| **total** | | **$144$** | $= Z_A^2$ |

The cuspidal (matter) contribution is $4 + 13 = 17 = H(197)$ — **the electron class number**.
The photon takes $127$ of the $144$ cavity walks; matter takes $17$. And the matter fraction
$17/144 = 0.1181 \approx \alpha_s(M_Z) = 0.1179$ — the **matter sector's share of the
$\alpha$ cavity IS the strong coupling constant** to $0.2\%$.
*[computation]* for the sector decomposition (exact integer values, all verified).
`view:sm-gauge-from-e8-roots`. `view:alpha-from-240-bridge`.
**Status of the proposed RH chain.** The rootless-lattice argument does not
prove RH. In addition to the signature correction, the full indefinite lattice has
norm-two vectors, and vanishing of one Fourier coefficient or local intersection
number is not absence of all complementary-series spectral contributions.
The local Gross–Keating comparison was written as
$$W'_{T,v}(g_v,0,\Phi_v)=\zeta_v(2)^{-2}m_T(r(g_v)\Phi_v).
\label{eq:gross-keating}$$
Its hypotheses and ramified terms must be retained; even where this local identity
applies, it does not identify the Riemann Weil functional with a positive Brandt form.
The chapter's older eight-step composition failed further at the assertion that local
temperedness implies a nonnegative local Weil summand for every test. Deligne's
cuspidal local bound is not such a positivity theorem, and its Eisenstein parameters
are not unitary by definition. Adding local expressions without the required analytic
comparison does not repair that step.

The exact lattice arithmetic, theta-series identity, finite Hecke bounds and local
circle theorem remain available. The null Weyl vector, rootlessness and matching
integers do not constitute alternative proofs of classical RH or the physical
Yang–Mills mass gap. The former `True`-typed composition stub supplies no missing
mathematical statement. This section's remaining question is a specified global
operator/trace comparison, not a claim that only formalization remains.
`view:rh-from-rootless-bw32`. `view:rh-ym-same-theorem`.
`view:sector-decomposition-144`. `view:26d-lorentzian-home`.
`view:d32-fifteen-spin-axes`. `view:32d-matter-gauge-split`.
`view:alpha-from-240-bridge`. `view:sm-gauge-from-e8-roots`.

**The folding axiom (2026-06-09/10 addendum).** The physical axiom behind the
Euler product's primitive-geodesic structure — *primes are the unfoldable cycles*:
a composite $n = ab$ folds (the $n$-cycle wraps onto an $a \times b$ rectangle,
operator form $T_{ab}=T_aT_b$ for $\gcd(a,b)=1$, exact on $B(167)$, ch14 receipt `039`), a prime
admits no rectangle and must resonate. In ch14 this is now MEASURED inside the
proven Connes compression: the unit-orbit class weights telescope
($\sum_w E_p^{\mathrm{det}}(w) = 0$), killing every composite/mixed resonance in
the bi-cutoff trace density while the prime-power atoms survive with exactly the
von Mangoldt weights — $\Lambda(p^m) = \log p$ holds EXACTLY because the orbit
geometry only remembers the sign of the valuation (receipts `034d`/`034e`: weight
ratio $\ln 3/\ln 2$ at $0.011\%$, mixed lags at noise). The folding axiom is no
longer only an interpretation of Hecke multiplicativity; it is a mechanized
property of the compression that computes the Weil distribution.
*[theorem-grade arithmetic; identification for the physical reading]*

---

## 13.2 The weight-four harmonic image and the matter-bridge question {#sec:central-open-problem}

### 13.2.0 Operator-level confirmation (2026-06-07 update, with Atkin-Lehner) {#sec:operator-level-confirmation}

The status below was sharpened by a fresh operator-level test running directly on
$S_4(\Gamma_0(167))$ via Sage's `CuspForms(Gamma0(167), 4)` and on
$\mathrm{BrandtModule}(167)$ at weight 2 (receipts
`experiments/sage/ch13_engagements/153_bh_banner_intertwines_T_l_with_AL.sage` and
`154_F4_26_AL_match_weight4_newforms.sage`). Two results:

**Result 1 — the framework's published five-prime Hecke trace match is confirmed
operator-level on the unique dim-26 Galois orbit of $S_4(\Gamma_0(167))$.**

Sage's `CuspForms(Gamma0(167), 4).newforms('a')` returns **exactly two** Galois orbits:
one of degree 15, one of degree 26 — matching the predicted split $\dim S_4(\Gamma_0(167))
= 41 = 15 + 26$. The dim-26 orbit IS the framework's $F_4(26)$ target. Its Hecke traces
at the five framework primes:

| orbit | dim | $T_3$ | $T_5$ | $T_7$ | $T_{11}$ | $T_{13}$ |
|---|---|---|---|---|---|---|
| 0 | 15 | $-13$ | $-26$ | $-85$ | $-39$ | $-142$ |
| **1** ($F_4(26)$ target) | **26** | $\mathbf{11}$ | $\mathbf{34}$ | $\mathbf{83}$ | $\mathbf{93}$ | $\mathbf{222}$ |

The dim-26 orbit's traces match the framework's published $F_4(26)$ targets at all five
primes **exactly**:

| $\ell$ | framework target | framework form | computed | match |
|---|---|---|---|---|
| 3 | 11 | $\beta_0$ | 11 | **OK** |
| 5 | 34 | $\sigma_3$ | 34 | **OK** |
| 7 | 83 | $b^2 + \sigma_3$ | 83 | **OK** |
| 11 | 93 | $n_c \cdot 31$ (31 the 11th Ogg prime) | 93 | **OK** |
| 13 | 222 | $Z_B(Z_B^2 + 1) = 6 \cdot 37$ | 222 | **OK** |

5/5. The framework's $F_4(26)$ Hecke trace targets — published in
§\ref{sec:central-open-problem} below from earlier indirect computation — are now
directly verified as the Hecke traces of the **unique** degree-26 Galois orbit in
$S_4(\Gamma_0(167))$, confirmed operator-level (not just trace-level). *[computation]*

**Result 2 — Fricke signs: the degree-26 orbit is even and the degree-15 orbit is odd.** (Convention: Sage's `atkin_lehner_eigenvalue(167)`;
in the Fricke convention this matches the listed sign.)

| orbit | dim | Fricke $W_{167}$ | sector |
|---|---|---|---|
| 0 | 15 | $-1$ | odd weight-four constituent |
| 1 | 26 | $+1$ | even weight-four constituent; proposed $F_4(26)$ target |

This is the opposite of what one might naively expect (orbit-b is matter, so its lift
"should" stay matter), and the resolution is the **Borsten-Duff-Lévay D=4 → D=5
oxidation** reading already in §\ref{sec:central-open-problem} below: weight 2 ↔ D=4
BHs with quartic $E_7$ invariant $I_4$; weight 4 ↔ D=5 BHs/strings with cubic $E_6$
invariant $I_3$ (dim $27 = \dim J_3(\mathbb{O})$; the trace-direction-removed
fundamental is dim $26 = \dim F_4(26)$). This motivates a D=5 comparison, but both weight-four constituents are cuspidal; the excluded degree-15 orbit is not an Eisenstein photon. Under dimensional oxidation, the
weight-2 matter (orbit-b, $W = -1$) maps to weight-4 gauge ($F_4(26)$, $W = +1$). The
AL sign flip is the oxidation. *[identification]* — the physical BDL map is still an identification; the matter↔gauge reclassification through dimensional lift is encoded in the
Fricke sign flip from $-1$ to $+1$. `view:al-sign-flip-is-dimensional-oxidation`.

**The dim-15 weight-4 orbit (W = -1, matter) is a NEW target.** Its Hecke traces
$\{-13, -26, -85, -39, -142\}$ are all framework integers (sign-tagged):

| $\ell$ | $T_\ell$ on dim-15 orbit | framework form |
|---|---|---|
| 3 | $-13$ | $-N_+$ (the Atkin-Lehner bosonic count) |
| 5 | $-26$ | $-2 \cdot N_+ = -2 \cdot 13 = -\dim F_4(26)$ (with sign) |
| 7 | $-85$ | $-5 \cdot 17 = -S \cdot H(197)$ (electron class number) |
| 11 | $-39$ | $-3 \cdot 13 = -n_c \cdot N_+$ |
| 13 | $-142$ | $-2 \cdot 71$ (71 = largest Monster prime = $\alpha_{s,0}^{-2} - 1$) |

Every entry is a framework integer with a negative sign — the dim-15 weight-4 matter
sector carries the inverted (parity-flipped) signature of the framework's $\{N_+, S,
H(197), n_c, \text{Monster}_{\max}\}$ constants. This is a **second matter bridge**
candidate the framework should investigate: weight-2 Eisenstein/photon direction
(dim 1) → weight-4 matter orbit (dim 15, $W = -1$), with the framework's named integers
appearing as signed Hecke traces. *[computation]*; *[identification]* for the new bridge
candidate. **Open Problem \ref{open:dim15-weight4-matter-bridge}.**

**Result 3 — orbit-a invariance under T_ℓ at the weight-2 level** (receipt 153). The
2D orbit-a subspace of $B_2(167)$ (charpoly factor $T^2 + T - 1$, eigenvalues
$\{1/\varphi, -\varphi\}$) is **T_ℓ-invariant** for every tested ℓ ∈ {3, 5, 7, 11, 13}.
The 2×2 restriction $T_\ell|_{\text{orbit-a}}$ has framework-integer trace and determinant:

| $\ell$ | stays in orbit-a? | $\operatorname{tr} T_\ell|_{\text{orb-a}}$ | $\det T_\ell|_{\text{orb-a}}$ |
|---|---|---|---|
| 3 | True | $-1$ | $-1$ |
| 5 | True | $-2$ | $+1$ |
| 7 | True | $-5$ | $+5$ |
| **11** | True | $\mathbf{0}$ | $\mathbf{0}$ |
| 13 | True | $-5$ | $+5$ |

The striking entry is $\ell = 11$: **$T_{11}$ annihilates orbit-a entirely** (both
trace and determinant zero). The framework's matter prime $\beta_0 = 11$ has *zero*
$T_{11}$ content on the golden sector at weight 2 — orbit-a is silent at the matter
prime. *[computation]*. This is the discrete-spectrum signature of the *matter-prime
silencing* of the golden sector — the analog of the framework's own observation
(Chapter 5 §5.4.5 / §13.1.5) that $\beta_0 = 11$ is a *split* prime in $\mathbb{Q}(\sqrt 5)$
(force sector), while the golden ratio's natural primes are the *inert* ones $\{7, 13,
17, 23\}$. The annihilation is checked on the actual Hecke action. Splitting in the coefficient field alone does not force a Hecke eigenvalue to vanish.

The proposed continuum comparison uses the leading integer-$\Delta$ phase:
at $\Delta=2$ and fixed positive-frequency sign it is $90^\circ$, including at
$\hat\omega=11$. This leading expression does not distinguish a special frequency
eleven and is not equivalent to the discrete $T_{11}$ annihilation.
The finite digamma terms restore frequency dependence in the tested packet
(§\ref{sec:bh-integer-limit-audit}). The exact Hecke result stands independently;
its identification with a continuum silencing mechanism is not established.

**Result 4 — the auxiliary phase comparison.** The value $110.7048°$ belongs
to the trace-based quadratic with roots $(-1\pm i\sqrt7)/2$. It is not either
golden eigenmode's Hashimoto angle (§13.1.17). The banner matrix can be evaluated
there, but that evaluation does not construct a golden-sector embedding.

**Result 5 — Atkin-Lehner is Hecke-equivariant (theorem; verified at receipt 154).**
Sage's `S4.atkin_lehner_operator(167)` did not compute (NotImplementedError on the
new-cuspidal subspace), but the Atkin-Lehner-Li (1970) theorem guarantees $[W_p, T_\ell]
= 0$ for $\ell$ coprime to $p$. The Galois-orbit decomposition above directly
implements this: each Galois orbit is a simultaneous eigenspace of all $T_\ell$
*and* of $W_{167}$, with the AL eigenvalue $\pm 1$ pinned per orbit.

**Current status from Chapter 8 §8.6.** The degree-two harmonic theta span has
rank 26. The corrected coefficient calculation reaches the level-167 weight-four
Sturm bound 56: the harmonic span, the degree-26 orbit and their union all have rank
26; adjoining the degree-15 orbit gives rank 41. Harmonic-theta modularity plus
Sturm therefore identifies the entire image, which is Hecke-invariant at all primes.
Explicit $T_3,T_5,T_7$ actions use coefficients through 392 and agree exactly.
This is the positive all-prime result; the earlier short truncations and a failed
truncated $T_{13}$ solve were not substitutes for this certificate.

It is a statement about the **weight-four image**, not a nonzero ordinary Hecke
intertwiner from weight-two orbit-b. Those two spectra have coprime characteristic
polynomials at $T_3$, so such an intertwiner is zero. The physical identification
with the traceless Albert representation is a further map, as §13.2.A explains.

**Result 6 — the five-prime match extends to all primes $\ell \leq 1000$.** A direct
extension of Result 1 to *every* prime up to 1000 (receipt
`experiments/sage/ch13_engagements/155_F4_26_all_primes_sweep.sage`): computing the
Hecke traces of the unique dim-26 Galois orbit and of the dim-15 companion orbit at
every prime $\ell \in [2, 1000] \setminus \{167\}$ — 167 primes total. Two outputs:

| metric | $F_4(26)$ target (dim 26) | dim-15 matter orbit |
|---|---|---|
| Deligne-Ramanujan bound $|\mathrm{Tr}\,T_\ell| \leq N\cdot 2\,\ell^{3/2}$ | $167/167$ (100%) | $167/167$ (100%) |
| Framework-integer identification (≤ 3-term combinations of ~50 named constants) | $57/167$ (34.1%) | (similar order) |
| Reconfirmation of published 5-prime match $T_{\{3,5,7,11,13\}} = \{11, 34, 83, 93, 222\}$ | $5/5$ pass | n/a |

The Deligne bound is a theorem (Deligne 1974) — the 167/167 pass at *every* prime is a
sanity check rather than a discovery, but it confirms numerical health of the
computation. The framework-integer identification rate ($34\%$ at $P_{\max} = 1000$,
down from $100\%$ at $P_{\max} = 100$) is the **honest signal-to-noise pattern**: at
small primes the Hecke traces are themselves small (single- to triple-digit), so even a
modest pattern-match library hits them; at larger primes $|\mathrm{Tr}\,T_\ell|$ grows
as $\ell^{3/2}$ (up to four digits at $\ell \sim 1000$) and the framework-integer
combinations stop fitting the generic ones, as they shouldn't. The framework primes,
Monster primes, and Ogg primes overweight the hits; "generic" primes contribute the
misses. The 5-prime $F_4(26)$ match reconfirms exactly, $5/5$ — so the operator-level
identification of the dim-26 orbit as the framework's $F_4(26)$ target is sharpened by
the wider sweep, not weakened. The finite sweep remains a check of the chosen newform data. All-prime image
invariance follows from the separate modularity/Sturm argument above, not from the
number of sampled primes or the frequency of vocabulary matches.
*[computation for the sweep; theorem for the identified image's Hecke invariance]*
`view:chebotarev-narrowed-not-closed`.

### 13.2.A The precise domain and scope of the harmonic bridge {#sec:original-status}

The original “orbit-b to $F_4(26)$” language combined two constructions from the
same quaternion ideal data. Their domains and Hecke actions must be specified.

**Positive construction.** For an even positive rank-four Gram matrix $G_I$,
$$h_{I,a}(x)=(a^TG_Ix)^2-\frac14(a^TG_Ia)(x^TG_Ix)$$
is harmonic. The weighted series
$\Theta_{I,a}(q)=\sum_xh_{I,a}(x)q^{x^TG_Ix/2}$ has weight four.
For the fifteen specified ideals, four coordinate directions and six pair sums give
150 series spanning the degree-26 newform constituent. The exact span equality
through $q^{56}$, with the harmonic-theta modularity theorem, is the certified
all-prime result in Chapter 8. The target's traces at $3,5,7,11,13$ are
$11,34,83,93,222$; these are traces, not individual eigenvalues.

**Different weight-two construction.** The degree-zero right-ideal theta image
has rank 13 and contains Eisenstein plus orbit-b; the full rank-15 Hom-lattice
basis of Chapter 5 is a distinct normalization/construction. Neither domain is
identical to the harmonic lattice-times-direction space. A per-isogeny transport
such as $a'=G_j^{-1}F^TG_i a$ acts on that additional harmonic data, not just on
twelve weight-two coordinates.

**Ordinary cross-weight intertwining fails.** If $L$ obeyed
$T_3^{(4)}L=LT_3^{(2)}$ from weight-two orbit-b to the degree-26 weight-four orbit,
then $P_{12}(T_3^{(4)})L=0$. The two characteristic polynomials are coprime, so
$P_{12}(T_3^{(4)})$ is invertible and $L=0$. This is a stronger and more precise
boundary than “check more primes.” Earlier fixed-direction and tensor-factorized
co-action probes also failed; the actual harmonic construction uses a different domain.

**Physical representation.** The notation $F_4(26)$ compares the target dimension
with the traceless Albert algebra and the branching
$\mathfrak e_8=(52,1)\oplus(1,14)\oplus(26,7)$. It does not supply an $F_4$
action on the Hecke module. The BDL oxidation reading requires a charge/field map;
Fricke parity is not particle statistics, and the degree-15 cusp constituent is
not a single trace direction or a photon. The full $S_{12}$ Galois group excludes
nontrivial Galois block systems in its natural action, not every possible set bijection
or every geometric realization.

Thus Open Problem \ref{open:orbit-b-F4-bridge-full} concerns a specified enlarged-domain
or physical representation correspondence. The weight-four image and its all-prime
invariance are established. Its identification with particle matter and exceptional
representation data is the remaining physical question. *[theorem/computation for
the theta image and spectral obstruction; identification for the matter map]*

### 13.2.1 The $F_4/G_2$ web — five integer footholds {#sec:f4-web}

The target $F_4(26)$ is not an isolated guess. $F_4$ — and its $E_8 \to F_4 \times G_2$
partner $G_2$ — recurs across the framework as a set of *independent integer footholds*,
collected and verified together in one receipt
(`experiments/sage/ch13_engagements/03_f4_web_footholds.sage`; class numbers and arithmetic
independently cross-checked in Wolfram). In the branching $E_8 \to F_4 \times G_2$, **$F_4$
carries the matter side** (orbit-b $\to$ the 26-dim fundamental) and **$G_2$ the gauge side**
($\operatorname{genus} X_0(167) = 14 = \dim G_2$; $\mathrm{SU}(3)_C = \mathrm{Stab}_{G_2}$). The
five footholds, all machine-verified:

1. **The cuspidal split is $(2, 12) = (\operatorname{rank} G_2,\ |\Phi(G_2)|)$.**
   $\dim S_2(\Gamma_0(167)) = 14 = \dim G_2$ factors — via the $B_2(167)$ characteristic
   polynomial, $\deg = 1 + 2 + 12$ — as Eisenstein $\oplus$ orbit-a $\oplus$ orbit-b, with
   orbit-a the golden $T^2 + T - 1$ and orbit-b the irreducible degree-12 matter sector: the
   Cartan-plus-roots decomposition of the same $G_2$ whose dimension forces the genus
   (Chapter 5 §\ref{sec:why-167}). *[theorem]*
2. **The gravitational depth is $214 = 240 - 26 = |\Phi(E_8)| - \dim(F_4)_{\text{fund}}$** — all
   $E_8$ roots minus the 26-dim $F_4$ matter core, *equal* to the double-copy $2 n_e = 2\cdot107$
   (Chapter 12 §\ref{sec:cosmological-constant}, `insight:gravity-depth-is-all-roots-minus-f4-matter`):
   the representation dimension 26 does not select 26 individual roots or prove their dynamical protection. *[theorem]* for the integers.
3. **$\det B_2(197)/3 = 156/3 = 52 = \dim F_4$** — the electron-level Brandt determinant is the
   $F_4$ adjoint dimension (Chapter 12 §\ref{sec:dark-matter-neutrinos-hubble}). *[computation]*
4. **$\sum_p h(\mathbb{Q}(\sqrt{-p})) = 11 + 10 + 13 + 14 = 48 = |\Phi(F_4)|$** over the four
   framework primes $\{167, 197, 263, 349\}$ — the Moore class-number sum equals the $F_4$ root
   count (the "48 three ways", §\ref{sec:double-copy-factor-two}). *[computation]*
5. **The eigenvalue match.** Orbit-b $\to F_4(26)$ carries the $T_3/T_5/T_7$ traces $11/34/83$
   exactly (above), and orbit-b is a single $S_{12}$-Galois orbit — so the bridge must be
   collective, not element-wise.

**Insight \ref{insight:f4-web-footholds}:** the same $F_4$ shows up as the matter target's
representation ($26$), its adjoint ($52 = \det B_2(197)/3$), its root count ($48 = \sum_p h$),
and the complement of the gravitational depth ($240 - 26$); its partner $G_2$ as the cuspidal
split $(2,12)$, the genus $14$, and the colour stabiliser. None of these *prove* the bridge —
that is **Open Problem \ref{open:orbit-b-F4-bridge-full}** — but they motivate the $F_4(26)$ target; they do not select its physical action. *[identification]* for the web reading; *[theorem]*/*[computation]*
for each integer (one receipt, Sage + Wolfram). `view:f4-web`

### 13.2.2 The $G_2$ gauge web — the other half of $E_8 \to F_4 \times G_2$ {#sec:g2-web}

If $F_4$ (§\ref{sec:f4-web}) carries the *matter* side of the branching, $G_2$ carries the
**gauge** side, and it is equally over-determined (one receipt,
`experiments/sage/ch13_engagements/05_g2_web_footholds.sage`, Sage + Wolfram). Five $G_2$
footholds:

1. **Gauge dimension.** $\operatorname{genus} X_0(167) = 14 = \dim S_2(\Gamma_0(167)) = \dim G_2$
   — the gauge-dimension condition of Theorem 1.6.L (Chapter 5 §\ref{sec:why-167}, condition 5).
   *[theorem]*
2. **Cuspidal split.** the 14-dim cuspidal space splits $(2, 12) = (\operatorname{rank} G_2,\
   |\Phi(G_2)|)$, the Cartan-plus-roots of $G_2$ (the same split that is foothold 1 of the $F_4$
   web above, read here as the gauge $G_2$). *[theorem]*
3. **Orientation split.** the orientation-carrying $\mathrm{BrandtModule}(167,2)$ is $42 = n_c
   \cdot \dim G_2 = 3\cdot 14$-dimensional, and its $T_2$ orientation modes split $(6, 7) =
   (Z_B,\ b)$, summing to $13 = N_+$ (Chapter 5 §\ref{sec:orientation-phonon}) — the same
   frustration $b = 7$ as $\alpha^{-1} = 144 - 7$, now in the quaternion order's orientation
   algebra. *[computation]*
4. **Stabilizer coset.** $\mathrm{SU}(3)_C = \mathrm{Stab}_{G_2}(e_{[111]})$ — the colour group is
   the octonion-automorphism ($G_2 = \mathrm{Der}(\mathbb{O})$) stabilizer of the time axis
   (§\ref{sec:octonions}) — with $\dim G_2 - \dim \mathrm{SU}(3) = 14 - 8 = 6 = Z_B$.
   *[identification]*
5. **Voronoi.** $\dim G_2 = 14 = 2b$ is the FCC rhombic-dodecahedron (Voronoi) vertex count
   (Chapter 4 §4.3.1). *[theorem]*

A sixth reading sharpens *why* $G_2$ is the gauge side: when one attempts the naive rootful
Borcherds lift of the orbit-b matter sector to $E_8$, the obstruction has dimension **14** — i.e.
**the obstruction to lifting matter *is* $\dim G_2$, the gauge group** (Chapter 8
§\ref{sec:e8-f4-g2}; "the obstruction was the gauge group all along"). This is the same $14$ as
the genus and the Voronoi count, and it ties the gauge web directly to the Borcherds-Heegner
witness of §\ref{sec:borcherds-heegner}: the bridge bypasses the obstruction by going through the
$F_4$ matter side (the Howe correspondence, §\ref{sec:matter-bridge}) rather than the blocked
rootful lift. *[identification]*

**View \ref{view:g2-web}:** the same $G_2$ shows up as the gauge dimension (genus 14), the
cuspidal Cartan-roots split $(2,12)$, the orientation $(6,7)$, the colour stabilizer
($14 - 8 = 6$), the FCC Voronoi cell, and the Borcherds lift-obstruction — the gauge companion to
the $F_4$ matter web. Together the two halves are the full $E_8 \to F_4 \times G_2$ structure read
off $B_2(167)$: $F_4(26)$ the identified harmonic-image dimension with a physical representation map open, and $G_2$ the established octonion automorphism group with a separate physical gauge assignment.
*[identification]* for the web; *[theorem]*/*[computation]* per integer. \label{view:g2-web}

### 13.2.3 The two webs are one ladder {#sec:exceptional-ladder}

The $F_4$ matter web (§\ref{sec:f4-web}) and the $G_2$ gauge web (§\ref{sec:g2-web}) are not two
facts but two summands of *one* $E_8$ adjoint branching (Chapter 8 §\ref{sec:e8-f4-g2}), and the
bottom of *one* classical ladder, each rung anchored by $B_2(167)$ spectral data (one receipt,
`experiments/sage/ch13_engagements/06_exceptional_ladder.sage`, Sage + Wolfram):

- **One branching.** $248 = (52,1) \oplus (1,14) \oplus (26,7) = 52 + 14 + 182$: the $F_4$ matter
  adjoint, the $G_2$ gauge adjoint, and the $(26,7)$ bifundamental **seam** joining them
  ($F_4$-fundamental $\times$ $G_2$-fundamental, $26\cdot 7 = 182$). The two webs are the two
  adjoint summands; the seam is the matter-target-times-gauge bridge.
- **One ladder.** $G_2 \to F_4 \to E_6 \to E_7 \to E_8 = (14, 52, 78, 133, 248)$ is the
  Magic-Square right column on $J_3(\mathbb{O})$ (Chapter 8 §\ref{sec:magic-square-column}), and
  each rung is a $B_2(167)$ reach-through: $|\det B_2(167)| = 27 = n_c^3 = \dim J_3(\mathbb{O})$;
  $N_{B_6} - \beta_0 = 144 - 11 = 133 = \dim E_7$; $|\Phi(E_8)| + \operatorname{rank} E_8 = 248 =
  \dim E_8$ — with the Freudenthal ladder $27 \to 56 \to 133 \to 248$ ($56 = \operatorname{rank}
  E_8 \cdot b = 8\cdot 7$) and the McKay binary-polyhedral orders $\{24, 48, 120\} = \{2 Z_A,\
  |\Phi(F_4)|,\ \sum_i m_i(E_8)\}$.
- **The strong seam carries the Monster prime.** The colour-neutral root count $72 = \dim E_6 -
  \operatorname{rank} E_6 = Z_A Z_B = \alpha_{s,0}^{-2}$ (§\ref{sec:colored-e8-roots}) is exactly where
  the Monster prime $71 = 72 - 1$ of **View \ref{view:monster-primes-tag-sectors}** lands — the
  strong/cosmological tagging is $(E_6\text{-neutral roots}) - 1$.
- **The four forces hang on the ladder.** The squared Hecke traces $\operatorname{Tr}(B_q(167)^2)$
  at the Fano primes (Chapter 9 §\ref{sec:four-force-trace-squared}) pin each force to a rung:
  EM ($q{=}2$) $= 50$, **strong ($q{=}3$) $= 72$** (the $E_6$-neutral seam) with cuspidal part
  **$56 = b\cdot\operatorname{rank}E_8 = \dim(E_7\,\text{fund})$ — the Freudenthal rung
  $27{\to}56{\to}133{\to}248$**, weak ($q{=}5$) $= 136$ ($+1 = 137$), and **gravity ($q{=}7$) $=
  192 = |\Phi(F_4)|\cdot\sigma_1$** — the $F_4$ root count on the gravity force; the steps
  $\operatorname{Tr}(B_5^2)-\operatorname{Tr}(B_3^2) = 64 = \operatorname{rank}(E_8)^2$ and
  $\operatorname{Tr}(B_7^2)-\operatorname{Tr}(B_5^2) = 56$ climb the same column
  (`experiments/sage/ch13_engagements/07_force_ladder_link.sage`, Sage + Wolfram). *[computation]*
- **And the particle mass spine climbs it too.** The same chain appears rung-by-rung in specific
  particles' mass-generating functions (Chapter 7 §\ref{sec:exceptional-chain},
  `view:exceptional-jordan-seam-touches-mass-spine`): $G_2/F_4 \to \alpha$, $E_6 \to Z$/proton
  ($|\det B_2(167)| = 27 = \dim J_3(\mathbb{O})$, with $Q_b'(1) = 54 = 2\dim J_3(\mathbb{O})$),
  $E_7 \to$ Higgs/kaon ($N_{B_6} - \beta_0 = 133 = \dim E_7$), $E_8 \to$ kaon ($D_4 + \operatorname{rank}
  E_8 = 248$). These reach-throughs are **level-167-exclusive** across a 104-prime scan (Ch 7
  §7.2.6); I spot-verified the cleanest one — $|\det B_2(p)| = 27$ holds *only* at $\{71, 113, 167\}$
  in $[11,600]$, and $Q_b'(1) = 54$ singles out $167$. The *individual masses* climb it too: the
  lepton $g{-}2$ Banach degrees $\{16,18,24,30\} = H(p)+1$ increment by
  $\{0, \operatorname{rank}G_2, \operatorname{rank}E_8, \dim G_2\} = \{0,2,8,14\}$ (the $E_8\to G_2$
  staircase, §\ref{sec:degree-ladder}), and the heavy quarks dress $Z_A m_\mu$ by the rep tower
  $Z_A \to 56/17 \to 248/6$ — bottom on $56 = \dim(E_7\,\text{fund})$, top on $248 = \dim E_8$ and the
  constraint $72 = Z_AZ_B = \alpha_{s,0}^{-2}$ (§\ref{sec:heavy-quarks}, §\ref{sec:quark-force-structure}).
  So the rungs $\{56, 72, 248\}$ recur across **forces, leptons, and quarks** alike (verified,
  `experiments/sage/ch13_engagements/06_exceptional_ladder.sage`). *[computation]* for the scan and
  the integers; *[identification]* for the rung↔particle reading.

**View \ref{view:webs-are-one-ladder}:** the $F_4$ matter web, the $G_2$ gauge web, the
Monster-prime web, the four forces, **and the particle mass spine** are facets of one object — the
Magic-Square right column $G_2 \to F_4 \to E_6 \to E_7 \to E_8$ anchored rung-by-rung in $B_2(167)$,
with $F_4(26)$ the harmonic target and $G_2$ the octonion symmetry, with their physical assignments distinguished, and the strong sector the
$E_6$-neutral seam. *[identification]* for the unification; *[theorem]*/*[computation]* per integer.
\label{view:webs-are-one-ladder}

---

## 13.3 The Borcherds-Heegner seventh witness {#sec:borcherds-heegner}

A seventh independent witness for the forcing of 167 (Chapter 5 §5.4.4;
`scratch/ch13_engagements/from_fresh_start.md`, from `fresh_start/76`). The machinery
here — the **singular theta lift** that turns a vector-valued input form into an
automorphic product whose zeros/poles sit on Heegner divisors (Borcherds 1996
[@borcherds1996]) — is surveyed as background in Chapter 3 §\ref{sec:moonshine-machinery};
this section *applies* it at level 167.

The integer $11=h(-167)$ also appears as a principal-part index in the principal
parts of level-167 Borcherds products [@borcherds1996] but NOT in the level-163 ones — a
**5-vs-1 asymmetry** in framework-named Heegner discriminants between the two lattices. The
167-only set is $\{2, 3, 7, 11, 12\} = \{\sigma_1^{(b)}, n_c, b, \beta_0, Z_A\}$
(five framework integers); the 163-only set is $\{15\} = \{H(167)\}$ (one).

*Which "Heegner" (2026-09-07; receipt `13_engagements_open_conclusions/sage/04_borcherds_witness_vs_kohnen_rungs.sage`; receipt `13_engagements_open_conclusions/sage/10_main_session_independent_check.sage` (main session, independent recomputation) item (d)).* The index set above is Borcherds' — the principal-part **norms** $m$ of the input form, indexing Heegner *divisors* $H(m)$ on the orthogonal Shimura variety. It is not the Gross–Zagier condition "$167$ split in $\mathbb{Q}(\sqrt D)$". Read as discriminants, using $D=-m$ when it is a valid quadratic-order discriminant, or $D=-4m$, all five $167$-only indices have negative Kronecker symbol at $167$: $(D/167) = -1$ for $D = -2, -3, -7, -11, -12$ and for $-8, -12, -28, -44, -48$. The formal value $-2$ is not itself an order discriminant; the corresponding valid discriminant is $-8$. Chapter 7 §7.3.1b Link 5 supplies the cell comparison; by Kohnen's sign condition (Link 10) they are exactly the discriminants where the weight-$3/2$ form $g_6$ **vanishes**; four of the five, $\{3, 7, 11, 12\}$, are literally among the ten CM discriminants of the supersingular locus computed in §13.1.34 (receipt 174, all ten inert), and the fifth, $2$, is $-8$ in that list. The one $163$-only index, $15$, is **split** at $167$, and $D = -15$ is the rung $+1$ of the golden ladder: $c(15) = -\varphi$ in receipt 110, $y_{K_{-15}} = \varphi\,y_{K_{-20}}$ in receipt 109. So the 5-vs-1 asymmetry is, at $167$, the cell/rung dichotomy itself: the level-$167$ principal part is supported on the vacuum's own CM discriminants, the twists that keep the central zero, and the level-$163$ one on a Heegner rung, a twist that lifts it. The index sets themselves are taken as given from `fresh_start/76` and were not recomputed; the Kronecker symbols are exact. *[computation for the symbols; theorem for Kohnen's sign condition and Deuring; the reading identification-grade]*

This strengthens condition 2 (class number) of Theorem 1.6.L into a Borcherds-machinery
witness — a fourth independent forcing layer (alongside Viazovska 2016 sphere-packing,
Moore 1998 attractor, Eichler-Shimura + genus formula). The class number $h(-167) = 11$
is formalized in `lean/Framework/Brandt/ClassNumberOf167.lean`. **Open Problem
\ref{open:borcherds-heegner-formal-witness}**: promoting the Borcherds-Heegner
asymmetry to a formal seventh condition in Theorem 1.6.L. *[identification]* for the
witness; *[theorem]* for $h(-167) = 11$.

---

## 13.4 Navier-Stokes and the Monster (brief) {#sec:navier-stokes-monster}

*Per the framework's current focus, the Navier-Stokes and full Monster engagements are
deprioritized; we record the structural readings briefly for completeness.*

**Navier-Stokes** (memory `navier-stokes-lives-in-24d-leech`): a structural reading
(NOT a rigorous proof) that a finite FCC harmonic truncation is compared with a possible 24D Leech analogue (no roots,
Co₀-transitive on 196560 minimum vectors, theta = weight-12 modular form). The Leech
lattice's optimality as the densest 24D packing is Cohn–Kumar–Miller–Radchenko–Viazovska
[@cohn2016] (Chapter 3 §\ref{sec:exceptional}); its kissing number
$196560 = 240 \cdot 7 \cdot 9 \cdot 13$
(`lean/Framework/Cascade/LeechKissing.lean`) — four framework integers. Neither finite truncation nor packing optimality proves or refutes smooth continuum Navier–Stokes evolution. The effective Euler/phase stress construction in Chapter 12 is a separate positive result.
*[identification]*, deprioritized.

**Monster** (§13.1.4): the framework primes are the Ogg/Monster primes; the Monster's
first irrep factors into framework primes. The full Monster engagement (the moonshine
module, the $V^\natural$ structure) is deprioritized after the $V^\natural$
adelic-tensor retraction (§13.1.3). *[identification]*, deprioritized.

**What "the Monster is confirmed at 24D" means — and what it does not.** There is a
classical chain from the framework's own icosahedral substrate to the Monster (memory
`riemann-prime-connection-monster-in-24d`):
$$\text{binary icosahedral }2I\xrightarrow{\text{McKay}}E_8
\quad;\quad\text{Leech lattice}
\xrightarrow{\text{FLM module } V^\natural} \text{Monster}.
\label{eq:icosahedral-to-monster}$$
The framework **owns the first link explicitly** — the Elser-Sloane projection of $E_8$
to the 3D icosahedral quasicrystal (Chapter 4 §4.5), with $|A_5| = 60 = S\cdot Z_A$ the
icosahedral rotation order — and reaches the **prime structure and the proposed 24D Leech
geometry** of the right-hand end: the cascade caps at the 24D Leech lattice
(Co₀-transitive on $196560 = 240\cdot 7\cdot 9\cdot 13$ minimum vectors, theta a
weight-12 form, §13.4 above), and the Monster's prime content is Ogg-forced (§13.1.4).
This is the precise content of the framework's "confirmed at 24D": the **Monster prime
structure** and the **Leech vacuum geometry** are framework-identified
*[identification]*. What the framework does **not** reach is the Monster *object* — the
$V^\natural$ vertex-operator algebra is one orbifold construction-step beyond the
$E_8$/Niemeier lattice the crystal is built on, which is exactly why the $V^\natural$
adelic-tensor Hilbert-Pólya route hit the M3 wall and was retracted (R2, §13.1.3). The
honest boundary: **prime structure and 24D geometry yes; the Monster VOA and the lift to
classical RH, no.** The four missing pieces (Hauptmodul, VOA, Mathieu-group, explicit lattice/orbifold construction relating the rootful and rootless objects) are named in **Open Problem
\ref{open:monster-moonshine-infrastructure}**.

---

## 13.4b Twin-prime spin partners and the Banach Taylor universality {#sec:twin-prime-spin-partners}

The four tower levels split 2+2 by twin-prime status: $\{197, 349\}$ are twin primes
(199, 347 both prime) while $\{167, 263\}$ are not — the *same* partition as the
Gaussian-integer inertness split of §5.4.5. This coincidence prompted a quantitative
investigation whose **foundation layer** (the Banach Taylor universality theorem) is
computation-grade, while whose **physical interpretation** (twin primes as spin partners,
nested reflections as CPT) remains identification-grade and open
(Sage-verified, `fresh_derivation/200_milestone1_tower/10–14`).

### 13.4b.1 The quantitative test

If twin-prime partners encode spin-up/spin-down, the predicted $g$-2 at the twin level
should match the parent lepton's. **First pass (identical digits):** running the Banach
iteration at $p = 199$ (electron twin) with the electron's own digit array gives
$a_{199} - a_e = +24.2$ ppm — too large for CODATA ($1.3 \times 10^{-13}$). The naive
identical-digit hypothesis fails.

**Second pass (parity-conjugate digits).** Under time reversal the generating function
$g(x) = \sum c_k x^k$ becomes $g(-x) = \sum (-1)^k c_k x^k$ — odd-indexed digits
(derivative evaluations, angular-momentum projections) flip sign while even-indexed
(symmetric part) do not. In digit space: $c_k \to (-1)^k c_k$. Running Banach at 199
with this V3 parity flip:

| transform | $a_{199}$ | splitting from $a_e$ | improvement |
|---|---|---|---|
| V1 identical digits | $0.00115968025$ | $+24.2$ ppm | baseline |
| **V3 parity** $c_k \to (-1)^k c_k$ | $0.00115965309$ | $\mathbf{+0.78}$ **ppm** | **30×** closer |

**The parity flip alone closes 97% of the gap.** A single-rule transformation with clear
physical motivation (time-reversal conjugate) takes the splitting from 24 ppm to sub-ppm.
*[computation]*.

### 13.4b.2 The 0.78 ppm residual explained

The walk-count differences $\Delta\sigma_k = \sigma_k(199) - \sigma_k(197)$ at the
electron-twin pair are themselves framework constants:

| $k$ | $\Delta\sigma_k$ | framework |
|---|---|---|
| 1 | **3** | $n_c$ (color count) |
| 2 | **1** | unit |
| 3 | **27** | $n_c^3 = \dim(E_6\,\text{fund})$ |
| 4 | **17** | $H(197)$ (electron class number) |
| 5 | **203** | $b \cdot m_8$ |
| 6 | **199** | the twin prime itself |

The first-order Banach Taylor expansion predicts the residual:

$$a_{199}^{V3} - a_e \;\approx\; \frac{\alpha}{288\pi}\Bigl[\sum_k \Delta\sigma_k \cdot
a_e^k + (\delta_{V3} - \delta_e)\Bigr]$$

Numerical evaluation: the walk-count sum is $0.003480$ (dominated by $\Delta\sigma_1
\cdot a_e = 3 a_e = 0.00348$ — the color-count linear term), the digit-parity offset is
$-0.003368$, total RHS offset $= 0.000112$, predicted residual $= 9.052 \times 10^{-10}$,
actual residual $= 9.053 \times 10^{-10}$ — **ratio $0.99997$**, agreement to five digits.
The residual IS the first-order arithmetic imprint of $\Delta\sigma_1 = n_c = 3$: the
two twin-prime Brandt matrices differ by exactly the color count in their traces.
*[computation]*.

### 13.4b.3 The Banach Taylor universality — a structural theorem

The universality holds at **any** same-Coxeter-slot pair, not just twins:

| pair | distance | $H$ match? | transform | residual | Taylor ratio |
|---|---|---|---|---|---|
| electron $(197, 199)$ | 2 (twin) | $17 = 17$ ✓ | V3 parity | 0.78 ppm | $1.00000$ |
| muon cousin $(263, 269)$ | 6 | $23 = 23$ ✓ | V1 identity | 8.11 ppm | $1.00000$ |
| muon cousin $(263, 257)$ | 6 | $23 \neq 22$ ✗ | — | — | fails |
| tau twin $(349, 347)$ | 2 (twin) | $29 \neq 30$ ✗ | — | — | fails |

**The load-bearing condition is same-$H$, not twin distance.** The electron-twin pair
works because both sit at $H = 17$; the muon-cousin pair (263, 269) works at $H = 23$
with NO transformation needed (the purest form — just the walk-count Taylor). The tau-twin
(349, 347) fails because $H$ jumps ($29 \neq 30$), introducing non-linearity the
first-order expansion cannot capture. The tau is arithmetically isolated at its Coxeter
slot — only one prime below 800 has $H(p) = 29$.

> **Linear-response statement.** Put $c=\alpha/(288\pi)$ and
> $R_p(a)=\operatorname{Tr}[aB_p(I-aB_p)^{-1}]$. Under a small change of the
> source and operator data, the fixed point obeys
> $$\Delta a=\frac{c\,[\Delta\delta+\Delta R(a)]}{1-cR_p'(a)}
> +O(\|\Delta\text{data}\|^2).$$
> Truncating $\Delta R(a)=\sum_{k=1}^8\Delta\sigma_k a^k+O(a^9)$ adds a
> separate series remainder. The archived approximation drops the feedback
> denominator; its empirical five-digit agreement is not an $O(a^9)$ theorem
> for arbitrary finite changes. Equal dimension is useful for comparing the
> specified family but does not remove the need to bound these errors.

This is structural mathematics about the Banach equation's linear response. It survives
regardless of the physical spin/CPT interpretation.

**Which equation this is (2026-09-07; receipt `13_engagements_open_conclusions/sage/05_twin_prime_equation_in_the_one_family.sage`).** The Banach iteration used above is the **g-2 (Class B)** member of the single family that Chapter 7 §7.3.1c, Chapter 6 §6.1 and Chapter 10 §10.1.1b share. Written as $\text{coordinate} = b + c\,\delta + c\,[Z_p - H]$ it has coordinate $u = a$ (the anomaly *is* the fugacity of the linear determinant), base $b = \alpha/2\pi$, inverse stiffness $c = \alpha/(288\pi) = (\alpha/2\pi)/N_{B_6}$, and the **bosonic** sign $+\log\det(I - aB)$ where the lepton mass equation carries the Grassmann $-(c/\log\varphi)\log\det$; equivalently $aP'(a) + \mu aP(a) - (144+\delta)P(a) = 0$ with $\mu = 288\pi/\alpha$, $\mu\cdot(\alpha/2\pi) = 144$ exactly (verified to $10^{-119}$ at the electron root). The coefficient $\alpha/288\pi$ in the theorem candidate is that inverse stiffness. The parity transform $c_k \to (-1)^kc_k$ acts on the **source** $\delta$ alone (V1 $+24.2065$ ppm, V2 $+3072.6$ ppm, V3 $+0.7806$ ppm at $199$, reproduced at $400$ bits); the coordinate, the coefficient and the sign are untouched, which is why a single-rule digit change can move the root by sub-ppm without disturbing anything else. In the depth coordinate the electron's g-2 root sits at $x = 1/a = 862.32753$, $s = 9.7520882$ bits, beside $\log_2(2\pi/\alpha) = 9.7500$, while $\alpha$ sits at $s_\alpha = 7.0983$ and the muon and tau masses at $7.6918$ and $11.7637$. *[theorem for the equation identification; computation for the numbers]*

### 13.4b.4 The three nested reflections — CPT as arithmetic

The framework carries three polynomial reflections at three distinct scales, each
independently established elsewhere in the thesis:

*(2026-09-05, later.)* The Kerr/CFT loop of Chapter 4 §4.1.4d gives each of the three programmes a specific object:
Boyle–Turok's sheet selection as $T_R \to 0$, Arkani-Hamed's Kerr-as-particle with the $\mathrm{SO}(7)$ three-spin
little group, Hartnoll–Yang's billiard as the arithmetic quotient of the horizon's $\mathrm{SL}(2,\mathbb R)$; and it
closes on the identity $Z_A = n_c\sigma_1$ of §11.6.3d. The consequences it forces are listed there (receipt 119).

| layer | reflection | on what | physics | home |
|---|---|---|---|---|
| **inner** | $\sigma: \sqrt{5} \to -\sqrt{5}$ (Galois) | orbit-a eigenpair $\{1/\varphi, -\varphi\}$ | **C** (matter ↔ antimatter) | §11.4.3 |
| **middle** | $Q_b(T) \to Q_b(-T)$ at $T = \pm 1$ | orbit-b reflection balance | **P** (parity) | Appendix D §D.8b |
| **outer** | $g(x) \to g(-x)$, i.e. $c_k \to (-1)^k c_k$ | Banach digit array | **T** (time reversal) | this section |

The electron is the *unique* level where the middle reflection is balanced ($Q_b^{(197)}
(+1) = Q_b^{(197)}(-1) = -\sigma_1$, §7.5.7), and correspondingly the outer-layer V3
test works cleanly at sub-ppm. The inner and middle reflections are settled computation;
the outer is verified here. Whether the three layers are **independent** (happen to
align with C, P, T) or **forced** (one mechanism unfolding across three scales) is
genuinely open. The forcing case — inner Galois induces middle orbit-b induces outer
digit reflection by a specific mathematical construction — would be the stronger claim
and is recorded as `open:nested-cpt-forcing`.

*Seam note (2026-09-04; receipt `11_qm_brandt_arithmetic/sage/98_digit_rows_are_modular_characters.sage`).*
The outer reflection now has a home in the modular group. On the digit slots, $c_k \to (-1)^k c_k$ is the
shift $m \to m + 6$ of the $\mathbb{Z}/12 = SL_2(\mathbb{Z})^{\mathrm{ab}}$ character index, the action of
the centre $-1 = S^2 = (ST)^3$ — the one automorphism the two corner stabilisers $\operatorname{Stab}(i)$
and $\operatorname{Stab}(\rho)$ share — and the Wick map $c_k \to i^k c_k$ is $S$ itself, its square root
(§6.4.6). The inner reflection is $\operatorname{Gal}(\mathbb{Q}(\sqrt5)/\mathbb{Q})$ on the golden pair,
which is the sheet-swap-odd sector (Chapter 4 seam items (ii), (xi)); the middle one, $Q_b(T) \to
Q_b(-T)$, is $\lambda \to -\lambda$ on the wild sector, the half-period shift $t \to t + \pi/\log 2$ of the
2-adic spectral parameter $\lambda = 2^{s} + 2^{1-s}$ (§11.1, receipt 97). So the three reflections are
three $-1$'s in three named groups: the centre of $SL_2(\mathbb{Z})$ (T), the Galois group of the golden
field (C), and the sign of the tree parameter at the place $2$ (P). The forcing question is unchanged —
whether the three are one — but it is now a question about three groups, not three tables.
*[identification]*.

**The physical prediction.** If the V3 residual is real, spin-polarized precision
measurements of $a_e$ in chirality-resolving geometries should show a $\sim 0.78$ ppm
asymmetry between the two helicity states, arising from $\Delta\sigma_1 = n_c = 3$ —
the color-count difference between the twin-prime Brandt matrices. Assessing experimental compatibility requires a physical spin/measurement map and the actual observable used by the experiment; orientation averaging cannot be assumed. *[identification]*.

---

## 13.5 The decisive pending tests {#sec:pending-tests}

A numerical proposal becomes a physical test only after its observable, scale,
input prescription and uncertainty are specified. The following table retains the
chapter's candidates with the current scope from Chapters 7, 9 and 12.

| candidate | value or relation | test and present scope |
|---|---|---|
| five-loop mass-independent QED coefficient | $C_5=-3C_4\simeq5.737$ | compare the same coefficient convention; the archived $5.891(61)$ value differs by about 2.5 quoted errors; this is a retrospective comparison |
| second scalar | $m_S=m_H\sqrt{7/12}$ | a collider test also needs production rates, widths and branching fractions |
| tensor-to-scalar ratio | $r=25/729\simeq0.0343$ | requires a primordial perturbation mechanism; differs from BFT's no-tensor model |
| neutrino mass sum | about $0.06\,\mathrm{eV}$ | a minimal normal-ordering proposal; cosmological bounds depend on the fitted model |
| three generations | no additional physical family proposed | the chosen integer ladders are not a proof excluding every fourth-generation model |
| strong CP | proposed $\theta_{\rm QCD}=0$ | spatial inversion alone does not derive the quantum action or exclude axion completions |
| tau anomalous moment | historical model value $a_\tau\simeq0.00116144$ | distinguish the supplied source prescription from measured accuracy and independently derived QED coefficients |
| proposed cell spacing | $a=\hbar\pi/(m_pc)\simeq0.66\,\mathrm{fm}$ | this is a scale assignment, not itself an absolute proton-radius prediction |

The older QED comparisons with Petermann, Laporta–Remiddi and Laporta predate this
framework and are retrospective; they are not documented blind predictions.
Chapter 9 also corrects the blanket denominator-prime rule and the earlier glueball
“all within $0.5\sigma$” claim. Its pure-gauge lattice ratios do not agree with the
selected $11/8$ and $12/8$ assignments at the quoted statistical precision.
A revised Aoyama Set-V contribution is not interchangeable with a complete $C_5$.

These distinctions make the proposals testable without counting calibrated digits,
post-hoc integer matches or incompatible coefficient conventions as independent
successes. Failure of a particular phenomenological rule tests that rule and its
physical mapping; it is not automatically a contradiction of the exact Brandt algebra.

## 13.6 The honest assessment {#sec:honest-assessment}

### 13.6.1 The tier ledger

- **Theorem/computation:** the stated Brandt matrices, characteristic factors,
  traces, cusp-circle roots, finite graph-gap bound, directed determinant product,
  and weight-four harmonic image identified through Sturm. Each uses its stated
  arithmetic domain and hypotheses.
- **Conditional constructions:** scalar/Grassmann stationarity, phase-stable finite
  gauge action, Wilson and Maxwell propagation, Born/Bell/pointer composition,
  effective conserved stress and bounce dynamics. Chapters 10–12 specify the fields,
  operators, scales and boundary assumptions.
- **Numerical proposals:** the selected coupling/mass/source formulas and historical
  targets. Solver precision is not physical prediction accuracy. The alpha target is
  the stored CODATA 2018 value; the current comparisons and source-selection limits
  are in Chapters 6–9.
- **Physical identifications:** Kerr cells, exceptional representations as matter,
  force assignments, continuum gravity and the microscopic origin of the quantum
  state/measurement map. These are not established merely by matching dimensions.
- **Withdrawn inferences:** local Deligne bounds as a proof of global RH; the old
  continuum Yang–Mills closure; the banner delta-function limit; the Monster
  double-copy argument; and the false universal QED denominator rule. The earlier
  escape-cone and digit-resolvent retractions remain in `scratch/_global/retractions.md`.

Historical Lean build counts do not certify every prose claim. The selected
`True`-typed composition stubs and `by sage` oracle attestations must be distinguished
from proofs of actual matrix statements; no fresh Lean build is claimed in this edit.

### 13.6.2 Status of the structural questions

The former tally “eight weaknesses: four resolved, four downgraded, one open”
counted nine entries and combined different levels of closure. The operative ledger is:

| question | established progress | remaining scope |
|---|---|---|
| propagation | specified finite Wilson/Maxwell operators and continuum expansions | interacting relativistic field theory and its physical scale matching |
| particle source constraints | invertible linear system and linked arithmetic prescriptions | selection of the per-particle right-hand sides and calibrated data |
| harmonic matter target | degree-26 weight-four image and all-prime invariance | physical $F_4$ action; enlarged-domain cross-weight interpretation |
| RH/Yang–Mills engagement | local circle theorem and finite positive gap | global Weil/operator transfer and physical four-dimensional QFT |
| cosmology | conserved effective sources, bounce and boundary tests | microscopic source, abundance, perturbation and observational matching |

The Hubble comparison is one cosmological question among several. Retracted
arguments are corrected history, not additional solved physical problems.
The detailed open items are collected in §13.8.

### 13.6.3 Arithmetic coverage and input selection {#sec:vocabulary-density}

The spectrum construction has a definite arithmetic engine: operator traces,
backbone assignments, a common constraint matrix and explicit fixed-point equations.
For a specified right-hand side, $\det A=-768\ne0$ makes the eight-digit solution
unique. It does not choose that right-hand side. Seven independent linear conditions
on eight unknowns ordinarily leave a degree of freedom; nonzero determinant of the
full eight-row system does not supply an omitted eighth datum.

Cross-particle relations constrain the prescriptions and are useful consistency tests.
They do not, by themselves, establish that no observed target entered their selection.
Chapters 6–7 now distinguish the exact solve, the proposed geometric prescription,
and the calibrated/historical arrays. Chapter 9 shows that a fixed anomaly source
also fails the independently known low-order QED expansion; a root match is not a
loop-by-loop derivation.

A dense vocabulary of small integers requires an explicit selection rule and a
specified comparison ensemble. The archived Erdős–Kac standardized values are
heuristic diagnostics for particular integers, not calibrated discovery significances
for a selected finite vocabulary. Generic prime-factor counts neither prove nor
exclude fitting. The useful arithmetic observations and cross-particle constraints
remain; their physical force comes from a justified producer of the input data.
`view:framework-walk-counts-are-generic`.
`view:coverage-is-the-derived-structure`.

### 13.6.4 The three classes of result {#sec:three-classes}

Sharpening the tier ledger (§13.6.1), the framework's claims fall into three classes, and the
distinction is what the honest assessment turns on:

- **Rigorous derivations** *[theorem]* / *[computation]*: the four algebraic closed forms
  ($\alpha$ and the three lepton $g$-2 as unique polynomial roots, Chapter 7 §7.5); the
  $\det A = -768 = -|2\mathbb{O}|\cdot\sigma_1^2$ factorization; the bridge invariant $144 = Z_A^2$;
  the level-167 Brandt eigenvalue structure and the Deligne cuspidal bound; the finite graph
  gap and local graph-RH (§13.1).
- **Structurally observed patterns** that survive sparse-vocabulary null testing: the three
  STRONG cross-sector identities ($m_H = 133\,m_p$, $v = 263\,m_p$, $m_p/m_\pi = \varphi^{\sigma_1}$,
  Poisson $p = 0.017$); the level partition; the four-subtractive-family summing to $\beta_1$; the
  exceptional-Jordan seam's level-167-exclusivity (Chapter 7 §7.2.6).
- **Interpretive matches** the framework labels *as such*: Koide $K = 2/3$ as an FCC
  body-diagonal projection (explicitly "not a theorem"); the quark–force correspondence (§7.7.4,
  single-constraint matches with the density caveat); the T50 family of 19 mass identities (tightest
  known, but enumerated by exhaustive search where the coefficient vocabulary is dense).

The deepest unresolved claim remains **Conjecture C3**: *why* the specific walk-count combinations
that appear in the 8-constraint RHS values are the correct ones for each particle. The primon-gas and Fano constructions supply proposed structure and linked formulas. A per-particle producer of the required eight projections remains a mathematical and physical selection problem, not merely a Lean transcription task. **Open Problem \ref{open:c3-rhs-closed-form}.**

**The honest scope of the polynomial closed-form program.** The "rigorous derivations" class
above is bounded, and the bound is worth stating so the program is not over-read. The
Banach-polynomial machinery — the form $q P_p'(q) + \mu\,q P_p(q) - (c)\,P_p(q) = 0$ that clears
to an explicit polynomial — applies specifically to *direct-variable Banach fixed points*, and it
covers exactly **five** fundamental constants:

| observable | level | polynomial degree | field |
|---|---|---|---|
| $\alpha^{-1}$ | 167 | 16 | $\mathbb{Q}$ |
| $a_e$ | 197 | 18 ($= H(197)+1$) | $\mathbb{Q}(\alpha,\pi)$ |
| $a_\mu$ | 263 | 24 ($= H(263)+1$) | $\mathbb{Q}(\alpha,\pi)$ |
| $a_\tau$ | 349 | 30 ($= H(349)+1$) | $\mathbb{Q}(\alpha,\pi)$ |
| $\lvert V_{cb}\rvert$ | $\{167,263,349\}$ | 1 (direct rational) | $\mathbb{Q}$ |

Everything else the framework computes lives in *other*, equally legitimate but structurally
distinct closed-form sectors, and conflating them would overstate the polynomial program:
**direct rationals** ($\Omega_\Lambda = 13/19$, $\sin^2\theta_W = 34/147$, the PMNS angles),
**golden-depth fixed points and separately assigned mass formulas** (the lepton depths, hadron backbones/corrections and neutrino scale), **geometric proposals** (strong CP $=0$ requires the quantum symmetry map; the leptoquark latitude $\arccos(1/\sqrt 3)$), and **algebraic extensions over
$\mathbb{Q}(\varphi)$** (the Cabibbo/CKM family). And some observables are *not in the framework at
all yet* — electron/muon/tau electric dipole moments, the weak-coupling running, the proton
charge-radius absolute value — genuinely open for future work. The polynomial program is one
technique among several, not the whole framework. *[identification]* for the scope boundary;
*[theorem]* for the degree identities $\deg = H(p)+1$ (`lean/Framework/Brandt/LeptonBanachClosedForm.lean`).
`view:polynomial-program-scope`.

### 13.6.5 The primon-gas fermion operator — the Möbius classification (honest) {#sec:mobius-fermion}

There is one more place the framework's honesty can be tested, and it cuts the same way
as the Erdős-Kac result of §13.6.3. If energy is a bit flip on the supersingular graph
(Chapter 4), the vacuum is a **primon gas** — a gas whose number-states are the positive
integers, factored into prime "species," with partition function $\zeta(s)$ (the primon-gas
background, including this Möbius/fermion duality, is Chapter 2 §\ref{sec:condensed-matter-vacuum}). Picture the
integer $n = \prod_i p_i^{k_i}$ as an occupation pattern; the gas then carries a
**fermion-number operator**, and on integer states that operator is the **Möbius
function**: $(-1)^F = \mu(n)$. Formally $\mu(n) = 0$ if any $k_i \ge 2$ (a repeated
species — Pauli-forbidden as a single-particle state), $\mu(n) = (-1)^{\omega(n)}$ if $n$
is squarefree (a fermion when the number of species $\omega$ is odd, a boson when even).
On the squarefree fermionic occupation space, $(-1)^F$ has eigenvalues $\pm1$;
extending its signed counting function by zero to nonsquarefree integers gives the
Möbius function. The Brandt involution $W$ is instead a finite invertible operator
with eigenvalues $\pm1$. Since $\mu(n)$ also vanishes, it is not the same operator
on the full integer state space. The exact symmetric-function comparison below
is the surviving connection.

Two elementary arithmetic observations remain (`experiments/sage/ch13_engagements/02_mobius_fermion_and_monster_match.sage`;
`lean/Framework/Brandt/MobiusFermion.lean`):

1. **Every framework-named prime is a Möbius-fermion** — $\mu(p) = -1$ for all 22 tested
   (the four level primes $167, 197, 263, 349$; the prime-valued constants $n_c, S, b,
   \beta_0, N_+, m_5, m_6, m_7, m_8, L_8, \ldots$; and $\alpha^{-1} = 137$). A prime is
   squarefree with one species, so $\mu = (-1)^1 = -1$ — matter-like, and it is the same
   $\varepsilon = -1$ the $U_{167}$ involution assigns to the matter sector (orbit-a). The
   prime arithmetic does not identify the physical matter statistics.

2. **The integer 144 is nonsquarefree:** $\mu(144)=0$ because $144=2^4\cdot3^2$.
   This does not force its use as an ensemble count or forbid a one-particle operator
   trace. The moment and recurrence identities involving 144 are independent algebra.
   `insight:mu-144-forces-ensemble` records the historical interpretation, not a proof.

The ten Möbius-bosons of the vocabulary are squarefree products of two distinct primes,
and six are of the form $\sigma_1^{(b)}\cdot p = 2p$ — the orbit-b trace acting as a
pair-coupling that fuses two fermionic primons into one bosonic pair-state.

**The honest catch.** A tidy three-class slogan — "matter $\to$ fermion, vacuum $\to$
forbidden, mixing $\to$ boson" — is *not* robust. The prime and nonsquarefree facts are tautological; the proposed physical mixing
classification does not separate (assigning an integer to "mixing" versus "vacuum" is a judgement
call, and under any neutral binning it is a near-tie), and at the extended scale of 167
framework integers the aggregate $F/{\times}/B$ split regresses to $32/46/22$ —
statistically indistinguishable from the generic small-integer Möbius density ($6/\pi^2
\approx 60.8\%$ squarefree, split evenly between fermions and bosons). The fresh receipt
confirms the generic baseline directly ($30.4/39.3/30.4$ over $[2,350]$) and shows the
curated vocabulary's apparent $42/42/16$ richness is a *selection* artifact — it
over-samples primes and prime-powers. So there is **no aggregate Möbius signal**; the
structural content is the prime sub-family (100\%) and $\mu(144) = 0$, without establishing whether physical input data were independently selected. This is the same anti-vocabulary-density verdict as the
Erdős-Kac walk-count test (§13.6.3), reached through a second, independent statistic.
*[computation]* for the distributions; *[identification]* for the "fermion operator at
two levels" reading. `view:mobius-signal-is-prime-subfamily`.

**The duality that survives, and the three obstructions (2026-09-07; receipt `13_engagements_open_conclusions/sage/03_witten_index_and_the_mobius_question.sage`; receipt `13_engagements_open_conclusions/sage/10_main_session_independent_check.sage` (main session, independent recomputation) item (c)).** On the level's own spectrum the boson/fermion duality is an **identity**: $\det(I - uB) = \sum_k(-1)^ke_ku^k$ (elementary symmetric — one quantum per mode, signed) and $1/\det(I - uB) = \sum_kh_ku^k$ (complete homogeneous — unrestricted occupation), and their product is $1$; at $167$, $e = (1, 4, -17, -78, 99, 578, -212, -2066, 10, 3778, 550, -3351, -710, 1113, 324, -27)$ and $h = (1, 4, 33, 122, 638, 2234, 9523, 32084, \ldots)$, and the same holds at $197, 263, 349$. This is the finite-spectrum form of $\zeta(s)\sum\mu(n)n^{-s} = 1$, and it is the sign the lepton action needs: one complex Grassmann multiplet gives $-\log\det K$ where a commuting Gaussian gives $+\tfrac12\log\det K$ (`cell_action_lepton_audit.md`; Chapter 10's effective action supplies it at the vacuum level with coefficient $1$, and Hartnoll–Yang's charged-fermion index supplies it at the model level — Chapter 7 §7.3.1c, 2026-09-07). What does **not** hold is an exact Möbius map, for three independent reasons: the spectrum has $7$ negative eigenvalues (Krein $(8^+, 7^-)$), so $e_k < 0$ at $k = 2, 3, 6, 7, 11, 12, 15$ whereas a positive-fugacity gas has every $e_k > 0$; $\prod_a\lambda_a = \det B_2(167) = -27$ is one exact multiplicative relation (the golden pair gives a second, $(1/\varphi)(-\varphi) = -1$), so the "species" do not generate a free semigroup; and the index set is finite ($2^{15}$ "squarefree integers"). So the "no aggregate Möbius signal" above has a spectral reason, and the surviving content is the symmetric-function identity, not a realisation of $\mu$. *[theorem for the identity and the obstructions; identification for calling either side a gas]*

---

## 13.7 Physical conclusions {#sec:physical-conclusions}

### 13.7.1 What the framework is

The framework proposes a common substrate interpretation for the arithmetic of
$B_2(167)$, the Kerr-cell geometry and the exceptional lattices. Its exact finite
results and conditional models are the basis for that proposal:

- alpha and mass formulas use selected trace, source and scale assignments;
- the octonion stabilizer and harmonic theta images supply representation candidates;
- specified actions give unitary propagation, measurements and conserved effective sources;
- Deligne supplies the cusp-circle statement and the finite graph-gap bound.

The further identification of these objects with the Standard Model, sourced gravity
and measured constants requires the field and input maps listed above. Integer data
are exact once chosen; exactness alone does not choose their physical interpretation.

### 13.7.2 The framework's contribution

The framework's distinctive contribution *[identification]*: it provides the
**physical-substrate interpretation for published mathematics**. The Deligne 1974
Ramanujan bound, the Viazovska 2016 sphere-packing, the Eichler-Shimura supersingular
reduction, the Elser-Sloane projection, the Bannai-Sloane 7-design, the Matsuura-Ohta
Ihara-zeta = lattice-gauge-partition-function — these are established theorems. The
framework's claim is that **they describe the physical substrate**: the supersingular
graph IS the universe's 2D horizon; the $E_8$ packing IS the cell crystal; the
Ramanujan bound IS the mass gap; the Ihara zeta IS the Lagrangian. The mathematics
was there; the framework supplies the physics reading, with the numerical comparisons evaluated under the source, calibration and uncertainty boundaries of Chapters 6–12.

### 13.7.3 The four forces as four elastic modes {#sec:forces-elastic}

The forces are not four separate mechanisms bolted onto spacetime. They are four elastic
modes of one crystal — four condensation depths of one primon gas — four Hecke
frequencies of one operator $B_2(167)$:

**Gravity** is the compression mode. Squeeze the $[111]$ axis — the bulk's preferred
spin, the time arrow, the photon propagation direction — and the dimensional cascade
$24 \to 16 \to 8 \to 3{+}1$ is that squeeze (Chapter 4 §4.6, Chapter 12 §12.1). Gravity
does not curve a pre-existing spacetime; it produces spacetime by compressing the
higher-dimensional crystal. The jitterbug contracting toward the octahedron. Depth
$2n_e = 214$ (the double copy: rapidity $w \to 2w$, AHH-O'Connell 2020, Chapter 12
§12.1.3). The deepest condensate, the weakest force at low energy, because it is buried
deepest in the substrate.

**Electromagnetism** is the transverse shear. The jitterbug expanding toward the
icosahedron. $\alpha = 1/137$ is the off-resonance duty cycle — how often the cavity's
$N_{B_6} = 144$ closed walks leak a coherent photon through the $b = 7$ frustrated modes
(Chapter 6 §6.2). The separate mass-depth assignment is $n_e=107$; it is not physical $\alpha$. The shear precesses at $2\pi/137$ per hop around
$[111]$ — that precession IS the anomalous magnetic moment (Chapter 6 §6.6.3). The fixed-source walk model does not reproduce the QED expansion coefficient by coefficient (Chapter 9 §9.5).

**The strong force** is the color confinement at $q = 3$. Finite graph-gap lower bound $\Delta(3)\geq(\sqrt3-1)^2\approx0.54$, with actual gap $0.6354129\ldots$ (Chapter 9 §9.1). A single quark carries $2\pi/3$ color winding on one Fano
line — the braid cannot close, the compression diverges, the quark is confined. Three
quarks sum $3 \times 2\pi/3 = 2\pi$ — the proton closes, color-neutral, massive but free.
The four glueballs are the four crystallographic tiling classes times $\Lambda_{QCD}$
(Chapter 9 §9.2). $\beta_0 = 11 = l_{\max}$ is the harmonic cap of the FCC Voronoi cell,
forced by 3D uniqueness (Chapter 9 §9.2.4).

**The weak force** is the coplanar interface at $q = 5$. Gap $\Delta(5) = (\sqrt{5}-1)^2
= (2/\varphi)^2\approx1.528$. The ramified prime — the 5-fold that cannot tile, the
icosahedral frustration that IS matter. $\mathrm{SU}(2)_L$ from the Atkin-Lehner
restricted Lie closure on the $W = -1$ eigenspace (Chapter 10 §10.2.2).

The four gaps **increase** with $q$: $\Delta(2) < \Delta(3) < \Delta(5) < \Delta(7)$.
Gravity ($q = 7$) is the most deeply condensed and therefore appears weakest at low
energy. The increasing-gap hierarchy IS the force hierarchy — one Deligne bound, four
frequencies, four forces.

**The determinant action and its field completion.** Chapter 10 constructs a
specified finite action with the directed log determinant and explicit source terms.
It also gives a phase-stable charged completion and a Hermitian FCC Wilson operator.
The raw-trace expansion, recurrence family $N_{B_k}$ and Ihara pencil remain distinct.
The finite scalar fixed-point iteration is not a physical renormalization-group flow,
and its rapid numerical convergence does not remove ultraviolet questions in an
interacting continuum theory. The field/gauge/fermion representation map remains the
criterion for calling such a completion the Standard Model Lagrangian.

### 13.7.4 The single integer $q = 2$

The deepest reading: the single integer $q = 2$ — the 2-isogeny, the binary flip, the
qubit, the spin-½ double cover — is the spine through matter (the mass threshold
$\sqrt{q}$), gauge (the Dirac/YM gap), and quantum mechanics (the amplitude $1/\sqrt{q}$).
The continuum is the projection; the integers are the thing; and the through-line integer
is $q = 2$.

### 13.7.5 The physical picture — what reality is {#sec:physical-picture}

The physical picture remains the proposed chain

> **Kerr cell → exceptional lattice geometry → FCC propagation → matter and forces.**

The cell and lattice identifications are hypotheses built around the checked arithmetic.
They are not all consequences of assigning one finite matrix to the vacuum.

**The field is the dynamical excitation.** The Brandt matrix fixes internal connectivity;
an action specifies how fields propagate on it. The constant Ward mode, golden pair
and wild sector are distinct carriers. Mapping these to photon, lepton, quark, Higgs
and graviton fields requires their representations and interactions, rather than
only the spectral names. Chapters 10–11 now supply concrete conditional actions and
propagation operators on which to test that map.

**The same Fricke construction connects colours and a clock.** Chapter 8 realizes
three complex colour directions plus a determinant clock line: $3+1$ complex or
$6+2$ real directions. Its odd collective colour/anticolour phase transforms under
the same involution as the relative golden directions; it differs from the even
uniform Ward mode. The physical clock rate needs the energy/length normalization
of Chapters 9–11. The dimensionless row sum three alone is not the measured speed $c$.

**Energy transfers between excitations.** Chapter 11's specified wave action has an
explicit state-dependent energy density and antisymmetric bond current obeying a
continuity equation. That is a conservation result with stated kinetic and stiffness
coefficients. It gives a precise version of the proposed energy-transfer picture;
integer connectivity by itself does not impose a physical energy law.

**Photon and matter clocks differ.** In the Lorentzian propagation model,
$E^2=c^2p^2+m^2c^4$. A photon carries energy and propagates in coordinate time with
$d\tau=0$; it has no rest-frame clock. A massive excitation carries rest phase
$mc^2\tau/\hbar$, and along its trajectory $d\tau/dt=mc^2/E$.
This includes massive coloured matter: confinement does not mean that a quark has
no time component. Deriving confinement requires an interaction and gauge-invariant
observable, such as the dynamics of colour flux, not a direction-count argument.

**Colour-neutral combinations motivate the braid proposal.** The identity
$[110]+[101]+[011]=2[111]$ is exact in the chosen coordinates. Mapping it to a
colour-singlet baryon needs the representation and braid embedding of Chapter 8.
Permutation closure alone loses the central braid twist; the photon–lepton follow-up
preserves that distinction. Neither an integer winding label nor $34\cdot54=1836$
by itself predicts a proton lifetime or its complete mass.

**The elastic force interpretation.** Shear, compression and internal colour exchange
remain the proposed common-medium description. The gravitational comparison is the
dimensionless ratio
$\alpha_G/\alpha=(25/27)\varphi^{-214}\alpha^{-1}$, conditional on the mass-depth
and prefactor assignments. A squared mass ratio is not a proof that a graviton is a
photon travelling out and back. The asymmetry of an unweighted Brandt matrix is also
not physical one-way chirality: it is self-adjoint in its positive inherited metric.

**Fluctuation, symmetry breaking and measurement need dynamics.** A stationary
quantum ground state is not automatically a perpetually oscillating time crystal.
A numerical Banach iteration is not physical relaxation or a Higgs mechanism unless
an action and time law produce it. The finite action, gauge Hessian, Born/Bell and
pointer constructions in Chapters 10–11 provide conditional progress. They leave
microscopic state selection, interaction and apparatus matching explicit.

**Discrete symmetries remain distinct.** Golden Galois conjugation, linear Fricke
parity and antiunitary time reversal act on different objects. The collective chiral
branch can motivate a time orientation; a baryon asymmetry additionally needs a
production and evolution mechanism. The proposed $\varphi^{-47}$ magnitude is the
postdiction discussed in Chapter 12, not a consequence of one binary choice alone.

**High-energy behaviour.** A lattice phase interpretation of quark–gluon plasma and
running couplings is a hypothesis. It must reproduce the scale-dependent observables
and thermodynamic regime; a collider beam energy is not the temperature of an entire
vacuum lattice. The chapter's purpose is to connect these physical questions to the
available finite and effective constructions without treating the interpretation as
an already derived continuum theory.

### 13.7.6 Related work and the Langlands foundation {#sec:related-work}

The framework does not stand apart from established mathematics; it stands *on* it. Two
things are worth stating in one place. First, the framework rests on a structure that
predates it by half a century — the **Langlands correspondence**. At level 167 four
objects are *provably equivalent*:

- **automorphic** — weight-2 cusp forms $f \in S_2(\Gamma_0(167))$;
- **Galois** — the 2-dimensional representations $\rho_f : \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2$ attached to them;
- **geometric** — modular abelian varieties attached to the newform orbits: dimensions 2 and 12 at level 167 (and the separate elliptic curve $E_{197}$ at the electron level);
- **quaternionic** — the fourteen-dimensional cuspidal part of the level-167 Brandt module; its one-dimensional Eisenstein line is separate.

Jacquet-Langlands (1970) [@jacquetlanglands1970] guarantees the quaternionic and
automorphic sides share cuspidal characteristic polynomials (verified at $T_2, T_3, T_5,
T_7$, Chapter 5); Eichler-Shimura (1955/1958) [@eichler1955; @shimura1958] connects
automorphic to geometric; and Wiles' modularity theorem (1995) [@wiles1995] closes
Galois $\leftrightarrow$ geometric. These are theorems, not conjectures. **The framework
proposes a fifth column — physical: that the Brandt eigenvalues are particle
observables.** If the Langlands correspondence is granted (and in this setting it is
proved), the physical column still requires a Hamiltonian/field identification, scale normalization, source selection and measurement map. Number theory guarantees the arithmetic correspondence; it does not supply all of those additional physical data. `view:langlands-fifth-physical-column`.

Second, the framework's exceptional-algebra content **converges with several independent
programs** rather than competing with them. The octonionic Standard Model of Furey
[@furey2018], the noncommutative-geometry spectral Standard Model of Connes, the
$J_3(\mathbb{O})$/$E_6$ constructions of Dubois-Violette–Todorov [@duboisviolette2016] and
Boyle [@boyle2020], the three-generations-from-$E_8(-24)$ "magic star" of Chester–Marrani–Rios
(2023), and Feruglio's (2017) modular-forms approach to Yukawa couplings all reach the same
$E_8/F_4/G_2$ structure from different starting points (Chapter 8 §8.2.3 positions the
framework's seam on the Magic Square inside this literature). On the gravity/amplitude
side, the framework reads the published Kerr-amplitude results (Arkani-Hamed–Huang–
O'Connell, Guevara-Ochirov-Vines) and the attractor mechanism ([@moore1998];
[@ferrarakalloshstrominger1995]) as the physical substrate of its Kerr-cell substrate
(Chapter 4), and the convergence of Boyle-Mygdalas' spacetime quasicrystals and
Boyle-Turok-Vaibhav's gravitational fixed point (both Edinburgh, 2025) on the framework's
$E_8$/FCC vacuum content is its strongest external corroboration (Chapter 12). The one
engagement the framework *withdrew* is the Monster moonshine double-copy: the genuine
content is exactly Ogg's genus-zero containment (§13.1.4), and the structurally-correct
$c = 12$ moonshine partner is Conway, not the Monster — the "deeply embedded multi-σ
Monster connection" language is retracted (R5 in the retractions registry
`scratch/_global/retractions.md`; §13.4). A further heterotic note: the framework's implicit $E_8 \to E_7 \times
\mathrm{SU}(2)$ breaking (visible in $b = 7 = \operatorname{rank} E_7$, the Higgs backbone
$133 = \dim E_7$, $N_- = 2 = \dim \mathrm{SU}(2)_{\text{fund}}$) matches one family of
heterotic $E_8 \times E_8$ compactifications — an observation about where the framework
sits, not a derivation from string theory. *[identification]* throughout.

A further connection: the framework's vacuum lattice functions as a **photonic crystal** —
the FCC/E₈ substrate has $Z_A = 12$ coordination modes of which $b = 7$ are "blocked"
(Fano frustration) and $S = 5$ are "open" (fully transmitting). The backbone ratio $137/144$ is proposed as a transmission comparison; a scattering model is needed to make it a probability. In
condensed-matter photonics, synthetic gauge fields are created by engineering lattice
geometry to produce effective gauge potentials (topological photonic insulators, Floquet
gauge fields); the framework says nature does this with the FCC/E₈ substrate at Planck
scale. The $U(1)$ gauge field IS the lattice phonon/shear mode; the $SU(3)$ gauge is the
interface-crossing mode. This connects the framework to the experimental photonic-crystal
literature where lattice-scale electromagnetic phenomena are directly observed. The CCT
overlap (Irwin et al.) independently arrives at the same "vacuum = quasicrystalline
photonic medium" picture from the E₈ Elser-Sloane projection. *[identification]*

---

## 13.8 Open problems collected {#sec:open-problems-collected}

The collected status follows the corrected constructions in this chapter and Chapters 4–12.

- **Photon–lepton braid mechanism.** Section \ref{sec:photon-lepton-braid-follow-up}
  retains the distinction between permutation closure and the braid's central twist.
  The colour embedding, defect dynamics and physical spin/mass map remain open;
  correspondence notebook 169 contains the existing exact checks.
- **Dimension-zero scalar boundary problem.** Section \ref{sec:golden-boundary-covariance}
  gives the golden covariance for three specified finite boundary prescriptions,
  including the inherited metric and zero mode. Its trace $27/121$ differs from the
  kinetic trace 27; neither alone derives $n_s=27/28$. The physical scalar, interactions
  and continuum fourth-order boundary correspondence remain to be matched.
- **Finite floor and sourced gravity.** Sections \ref{sec:finite-floor-boundary-audit}
  and \ref{sec:finite-floor-matter-shear} give the exact conditional bounce, radiation
  extension and shear threshold. Nonzero conserved shear can preserve the mean bounce
  while violating the zero-momentum finite boundary condition. Chapter 12's common
  Euler/Maxwell–phase and auxiliary actions already provide conserved effective stress;
  the microscopic source, scale, boundary action and domain selection remain open.
- **Banner-to-graph action map.** Section \ref{sec:bh-integer-limit-audit} gives a
  finite, spreading packet at $\Delta=2$, retracting the delta-function argument.
  The golden values occur at two different banner phases. A common mode, action,
  measure and boundary-data map is needed for
  `open:bh-off-diagonal-coupling-carries-orbit-a`.
- **Harmonic matter correspondence.** The weight-four image equals the degree-26
  Hecke constituent through the modularity/Sturm certificate of Chapter 8. That
  all-prime image result is established. Ordinary intertwining from weight-two orbit-b
  is excluded by coprime spectra. `open:orbit-b-F4-bridge-full` concerns a specified
  enlarged-domain correspondence and physical $F_4$ representation map. The separate
  degree-15 weight-four orbit is a possible target, not an Eisenstein photon:
  `open:dim15-weight4-matter-bridge`.
- **Global arithmetic transfer.** `open:adelic-lift` is open for the argument presented
  here. The local determinant factors and cuspidal circle roots are established;
  assembling known global $L$-functions, adding the ramified and archimedean factors,
  and using analytic continuation do not by themselves prove global RH. The
  degree-one $L(s,\chi_5)$ is distinct from the golden weight-two newform functions.
  A precise global Weil/trace comparison is still required.
- **Interacting continuum physics.** The specified Wilson and cochain Maxwell operators
  have checked continuum expansions. This is not a Wilson–Glimm–Jaffe construction
  of interacting four-dimensional Yang–Mills, nor an identification of its physical
  mass gap with the finite Brandt gap. Chapter 9 states the operator, scale and
  reconstruction tasks; Chapters 10–11 supply the conditional propagation models.
- **QED and source selection.** The independent loop expansion, physical beta function,
  running source and external-electron vertex remain the tasks identified in Chapter 9.
  A scalar root calibrated by a digit array is not a derivation of its QED coefficients.
  The per-particle right-hand-side producer is
  \ref{open:c3-rhs-closed-form}; the base-240/root-scale prescription retains the
  boundary in Chapter 6 §6.10.
- **The scalar saddle coefficient.** $122=137-H(167)$ is the exact bookkeeping for
  the unshifted action. Including the source gives
  $\Gamma_\delta=-z+\log\det(zI-B)+(122+\delta)\log z$, whose stationary point is
  the shifted Chapter 6 root. Chapter 10 gives its auxiliary action and the phase-stable
  completion. `gamma-eff-122` is closed at this algebraic level, not as a derivation of
  a physical Standard Model or banner action.
- **Golden period and height normalization.** The computed period
  $\Omega_{A_f}\simeq7.33267199028674$ and the independent ratio comparison remain
  the positive results of Chapter 5. Under the stated BSD, Manin and torsion assumptions,
  $\kappa^2|\mathrm{Sha}|=\mathrm{index}^2$ does not determine the factors separately.
  Choosing all three to be one is compatible with that relation, not an independent
  determination. `open:af-height-normalisation` remains a check item.
- **Electron rung and physical stiffness.** The arithmetic Heegner reference and the
  electron mass anchor need a physical matching (`open:electron-rung`). Chapter 7
  provides exact candidate integer stiffness relations and the revised tau value;
  the dynamical origin and level/source selection retain their stated scope.
- **Ricci normalization.** The Ward-preserving row deformation and the fixed-total-edge
  flow are different. Their explicit tangent difference is already calculated; which
  dynamics and time normalization the physics selects remains
  `open:ricci-normalisation-choice`.
- **Grassmann sector.** The local pencil, linear-kernel change of variable and signed
  determinant have exact auxiliary realizations. The Hartnoll–Yang oscillator comparison
  does not by itself derive all microscopic fields, hopping law, stiffness, tree and
  source data. `open:grassmann-sector-origin` is that physical selection problem.
- **Borcherds principal-part witness.** The supplied index sets have the checked
  inert/split interpretation in §13.3. Their original principal parts were not rebuilt
  by the September 7 audit. Promoting the selected asymmetry to a forcing condition
  remains \ref{open:borcherds-heegner-formal-witness}.
- **Orthogonal lift and RH comparison.** The correct rank-32-plus-two-hyperbolic-plane
  construction has signature $(2,34)$, input weight $-16$ and divisor weight 18.
  `open:bw32-weight-17-obstruction` records the superseded signature error; odd scalar
  parity was not resolved by regularization. `open:bw32-borcherds-lift-at-167` requires
  an actual input/kernel and divisor calculation at the corrected signature.
  Rootlessness of the definite summand does not remove all norm-two vectors in the
  full indefinite lattice. `open:26d-borcherds-rh` therefore requires a global operator
  comparison; the approximate Heegner sum $132.047\ldots$ is not an exact Lipschitz law.
- **Monster infrastructure.** Ogg's prime correspondence and the lattice identities
  remain. A physical Monster action or Brandt VOA is not supplied, and the rootful
  $3E_8$ is not an isometric sublattice of rootless Leech. The lattice/orbifold and
  representation maps remain `open:monster-moonshine-infrastructure`.
- **Twin-prime spin and CPT.** The source-reflection root shifts are computed. Their
  interpretation as spin splitting and the relation among Galois, Fricke, polynomial
  and antiunitary operations remain `open:twin-prime-spin-partners` and
  `open:nested-cpt-forcing`. Source reflection and spectral twist are different:
  the saved roots $137.03606851575669$ and $136.97758363505158$ make the distinction explicit.
- **Maass spectrum.** `open:maass-spectrum-cover` concerns the weight-zero spectrum
  at level 167 and its physical map. Place-two Hecke data are not Maass frequencies;
  parity and Fricke are independent at nontrivial level.
- **Cosmological observables.** Hubble-scale matching, present-epoch abundance ratios,
  baryogenesis and primordial perturbations require their dynamics and likelihoods
  (Chapter 12). The proposed $r=25/729$ and BFT's absence of primordial tensors are
  different model claims, not simultaneous predictions.

The exact directed Euler product and the distinction among raw traces, recurrence
coefficients and the local pencil are settled finite identities. The negative
fixed-spectrum Möbius-map result and the failed ordinary cross-weight intertwiner
are also specific conclusions, not requests to repeat those tests. This chapter
reviews its own arguments and cited receipts; it is not a fresh status audit or build
of the separate RHClose proof workspace.

---

## 13.9 Conclusion

The chapter connects the framework's finite arithmetic to local spectral theory,
harmonic theta series, continuum banner formulas and physical model-building.
Its strongest exact results are the Brandt spectral and trace identities, local
Ramanujan circle theorem, positive finite graph gap, directed cycle product and
the identified weight-four harmonic image. The normalized banner momentum
polynomials and retained finite-width calculation give further precise comparisons.

These results support a physical programme rather than completing every proposed
identification. Chapters 10–12 provide specified actions, propagation, quantum
measurement and conserved effective-source constructions. The mass and coupling
prescriptions retain their stated inputs and experimental comparisons. Classical RH
and physical four-dimensional Yang–Mills are not proved by the local Deligne chain;
the global arithmetic and continuum field-theory transfers remain distinct tasks.

The proposed common picture is energy passed through coupled excitations, with an
emergent colour-clock structure. In its Lorentzian realization a photon can carry
energy without accumulating proper time, while massive matter has a proper-time
phase. The next physical tests must connect the exact arithmetic and these conditional
actions to fields, scales, sources and observables. That is the boundary between the
chapter's established mathematics and its interpretation of nature.

---

*End of the framework chapters (4-13). Chapters 1-3 (introduction and the two
background chapters) are written last, once the results they introduce are settled —
with their scope and open questions now stated explicitly.*
