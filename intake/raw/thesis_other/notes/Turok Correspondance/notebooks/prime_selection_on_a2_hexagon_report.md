# Prime selection on the $A_2$ color hexagon

**Date:** 2026-09-09

**Author of the framework:** Tom Blackburn

**Exact receipt:** `11_qm_brandt_arithmetic/sage/192_prime_selection_on_a2_hexagon.sage`

**Machine output:** `11_qm_brandt_arithmetic/sage/_out/192_prime_selection_on_a2_hexagon.json`

## 1. Question

Receipt 191 established the six $A_2$ transition nodes, their color-balance projector and
their winding energies. Tom Blackburn then identified the missing selector: the arithmetic
prime.

The exact question is not whether one may label a hexagon mode by a prime after the fact. It
is whether standard prime arithmetic already acts on the $A_2$ shell and its chirality.

It does, in two distinct ways:

1. the Eisenstein character modulo $3$ selects whether a norm-$p$ shell contains zero, one
   or two hexagons;
2. Frobenius selects whether the winding orientation is preserved or conjugated.

These operations select shell availability and chirality. They do not, by themselves, uniquely
select the vacuum or lepton level from all primes. The thesis already has those level and
generation constructions; the purpose of this receipt is to compose with them, not replace them.

## 2. Prime shell selection

For the $A_2$ norm form

$$
N(x,y)=x^2-xy+y^2,
$$

the theta-series coefficient used already in Chapter 4 is

$$
r_{A_2}(2n)=6\sum_{d\mid n}\chi_3(d),
$$

where $\chi_3$ is the nontrivial character modulo $3$. At a prime $p$ this becomes

$$
\boxed{r_{A_2}(2p)=6\bigl(1+\chi_3(p)\bigr).}
$$

Therefore

$$
\begin{array}{c|c|c}
p\text{ class}&r_{A_2}(2p)&\text{hexagonal shell}\\ \hline
p=3&6&\text{one ramified hexagon}\\
p\equiv1\pmod3&12&\text{two oriented split hexagons}\\
p\equiv2\pmod3&0&\text{inert: no norm-}p\text{ hexagon}.
\end{array}
$$

Receipt 192 checks this formula by direct enumeration at every prime below $400$.

This is the first exact meaning of prime selection in the color sheet: the prime determines
whether an $A_2$ energy shell is absent, ramified as one hexagon, or split into two oriented
hexagons.

## 3. Frobenius selects orientation

Let $\zeta_6=e^{2\pi i/6}$ and let

$$
f_k(m)=\zeta_6^{km}
$$

be the winding-$k$ pattern on the six nodes. At an odd prime $p\ne3$, Frobenius acts by

$$
\zeta_6\longmapsto\zeta_6^p,
$$

and therefore

$$
\boxed{k\longmapsto pk\pmod6.}
$$

Every odd prime away from $3$ is $1$ or $5$ modulo $6$:

$$
\begin{array}{c|c|c}
p\pmod6&\zeta_6^p&\text{winding action}\\ \hline
1&\zeta_6&k\mapsto k\quad\text{(orientation preserved)}\\
5&\zeta_6^{-1}&k\mapsto-k\quad\text{(orientation reversed)}.
\end{array}
$$

The hexagon energy

$$
E_k=2-\zeta_6^k-\zeta_6^{-k}
$$

is invariant under $k\mapsto-k$. Thus the prime preserves the energy magnitude while
selecting the member of a chiral/reflection pair. This is not a fitted particle label; it is
the standard Galois action on the cyclotomic phase.

## 4. The four framework levels

The exact table is:

| level $p$ | $p\bmod6$ | Eisenstein type | $A_2$ shell | hexagon orientation | $j=0$ corner | $j=1728$ corner | $(-7/p)$ | $(5/p)$ |
|---:|---:|---|---:|---|---|---|---:|---:|
| 167 | 5 | inert | 0 | reversed | present | present | $-1$ | $-1$ |
| 197 | 5 | inert | 0 | reversed | present | absent | $+1$ | $-1$ |
| 263 | 5 | inert | 0 | reversed | present | present | $+1$ | $-1$ |
| 349 | 1 | split | 12 | preserved | absent | absent | $-1$ | $+1$ |

Three levels therefore occupy the conjugating/inert class; the tau level occupies the
preserving/split class. The same split is independently visible in the golden symbol: the first
three levels are inert in $\mathbb Q(\sqrt5)$, while $349$ is split.

This is a sharp new discriminator among the already selected levels. It is not a unique
selection rule for those levels: many primes lie in each residue class.

The remaining corner data are exactly the arithmetic defect selectors already present in
Chapter 4:

- $p\bmod3$ controls the Eisenstein/$j=0$ corner;
- $p\bmod4$ controls the Gaussian/$j=1728$ corner;
- $(-7/p)$ controls the $\sqrt{-7}$ gravity corner;
- $(5/p)$ controls golden splitting.

Thus “prime selection” should mean the full local tuple, not only $p\bmod3$.

## 5. The four force primes

The thesis identifies the Hecke frequencies

$$
q=2,3,5,7
$$

with electromagnetic, strong, weak and gravitational dynamics. Their $A_2$ shells are:

| $q$ | force role | Eisenstein type | norm-$q$ $A_2$ nodes |
|---:|---|---|---:|
| 2 | electromagnetic | inert | 0 |
| 3 | strong | ramified | 6 |
| 5 | weak | inert | 0 |
| 7 | gravity | split | 12 |

Therefore the strong prime $3$ is the unique force prime producing one fundamental six-node
color hexagon. The gravity prime $7$ produces the split pair of oriented hexagons. The
electromagnetic and weak primes do not have a norm-$q$ $A_2$ shell.

This is exact arithmetic and agrees with the thesis assignment of $3$ to color. Interpreting
the doubled split shell at $7$ as the two gravity orientations remains a physical reading.

## 6. How this enters the existing particle selection

The combined finite labels now have a clean order:

$$
\boxed{
p
\longrightarrow
\bigl(\text{shell type},\text{Frobenius chirality},\text{corner class}\bigr)
\longrightarrow
\bigl(\text{allowed color balance and winding pattern}\bigr).}
$$

The prime can therefore restrict which energy/color pattern is admissible. The thesis already
supplies the following independent data that must be retained:

- the Brandt eigenvalue or walk-energy pattern;
- the golden-sector chirality;
- the class number and generation construction;
- the independent level-selection conditions already used by the thesis.

For the vacuum, the strongest independent selector remains the cavity lock
$N_{B_6}(B_2(p))=144$, unique at $p=167$ among all 74 primes below $400$ in the saved census,
together with the other Chapter 5 conditions. The mod-$3$ color selector is one compatible
component, not a replacement for that theorem.

For the lepton tower, Chapter 4 records the mass-free curve/point-count route and the corner
classes. Receipt 192 adds the exact hexagon-shell and Frobenius labels attached to those selected
levels; it does not replace their selection by a residue-class coincidence.

### 6.1 The electron depth $107$ was already present

The source audit changes the scope of the initial conclusion. Chapter 7 §7.3.2 and
`Framework/Brandt/LeptonPhiDepth.lean` already give the absolute electron depth by three exact
integer routes:

$$
\boxed{
n_e^{\rm abs}
=Z_A n_c^2-1
=N_{B_6}-(Z_B^2+1)
=2F_{10}-F_4
=107.}
$$

This must be distinguished from three nearby objects:

| object | exact thesis meaning |
|---|---|
| $n_e^{\rm rel}=0$ | the electron is the origin of the relative charged-lepton mass ladder |
| $n_e^{\rm abs}=107$ | the absolute electron $\varphi$-depth |
| $p=107$, $H(107)=10=T_4$ | the third golden-cascade level |
| $p_e=197$, $H(197)=17$ | the electron's Brandt particle level |

The equality of the depth integer and cascade prime is already recorded in Chapters 4, 7 and
15. It does not identify the electron particle level with $107$.

The collective-closure construction then uses the same depth without any new assignment:

$$
N_e=\sigma_1 n_e=4\cdot107=428,
\qquad
N_\gamma=\operatorname{lcm}(3,143)=429,
\qquad
N_\gamma-N_e=1.
$$

Equivalently, after the electron's 428 collective steps the pre-existing color and phase
residues are

$$
428\equiv2\pmod3,
\qquad
428\equiv142\equiv-1\pmod{143},
$$

whereas 429 closes both. This is the one-cell defect proved in
`Framework/Substrate/CollectiveClosure.lean` and independently audited in correspondence
notebook 181.

### 6.2 What the $A_2$ calculation adds at $107$

Receipt 192 adds two facts to that existing construction:

$$
107\equiv2\pmod3
\quad\Longrightarrow\quad
r_{A_2}(214)=0,
$$

so the depth/cascade prime is Eisenstein-inert and carries no norm-$107$ color shell, and

$$
107\equiv5\pmod6
\quad\Longrightarrow\quad
\zeta_6^{107}=\zeta_6^{-1},
$$

so its Frobenius action reverses the sixfold winding orientation. The first statement agrees
with the thesis's earlier sector correction: the vacuum/lepton primes are color-neutral and
therefore inert in the Eisenstein color field; the cubic color tower lives inside the node.
The second assigns the already-known depth/cascade prime to the conjugating chiral class.

This is a compatibility result, not a derivation of $107$ from the $A_2$ shell formula. In
particular, the shell formula gives zero at $107$; it does not manufacture the electron depth.
Nor should the sixfold Frobenius phase be identified with the separate period-$143$ closure
phase without an explicit dynamical map.

The revised logical order is therefore

$$
\boxed{
\text{existing depth, generation and level selection}
\;\longrightarrow\;
\text{attach the exact $A_2$ shell and chirality labels}
\;\longrightarrow\;
\text{test their coupling in the microscopic action}.}
$$

## 7. What is proved and what remains open

### Proved exactly

- $r_{A_2}(2p)=6(1+\chi_3(p))$ at primes, checked by direct enumeration below $400$.
- Split, ramified and inert primes give 12, 6 and 0 shell nodes respectively.
- Frobenius sends $k\mapsto pk\pmod6$ and preserves $E_k$.
- The framework-level and force-prime tables above.
- Prime $3$ is the unique force prime with exactly one $A_2$ hexagon.
- The pre-existing three routes to $n_e^{\rm abs}=107$, collective closure
  $4\cdot107=428=429-1$, and saved cascade datum $H(107)=10=T_4$.
- At $107$, the $A_2$ shell is absent and Frobenius reverses winding orientation.

### Interpretation

- The selected shell and Frobenius orientation are the cell's physical color/energy pattern.
- The split shell at gravity prime $7$ represents its two oriented sheets.

### Open

- Derive why the microscopic action activates or suppresses the norm-$p$ shell selected by the
  arithmetic level.
- Connect the prime-shell rule to the seven prism-cell boundary transitions dynamically.
- Determine whether the sixfold Frobenius chirality enters the existing lepton
  determinant/Banach operator, without equating it to the independent period-$143$ closure
  phase or fitting a new particle assignment.

## 8. Verdict

Tom's statement is correct in a precise restricted sense:

$$
\boxed{
\text{prime selection}
=\text{$A_2$ shell availability}
+\text{Frobenius chirality}
+\text{arithmetic corner class}.}
$$

That selector determines which color/winding patterns are arithmetically available. The thesis's
electron depth, generation construction and particle levels already supply the independent
particle data. What is not yet closed is the microscopic coupling between those data and the
$A_2$ shell/chirality selector. Receipt 192 now checks this corrected composition in **46/46**
assertions.
