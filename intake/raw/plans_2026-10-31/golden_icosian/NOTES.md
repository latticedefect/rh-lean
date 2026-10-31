# The golden dictionary: icosians, E8 -> H4, and the goldenRH node (2026-10-31)

Scope: connect the three places where phi appears (dilation x -> x^phi; arithmetic `RH.Golden.goldenRH`; the thesis's
E8 -> H4 collapse) through the icosian ring, and say for every link whether it is a THEOREM (published, cited),
a COMPUTATION (receipt in this folder), or OPEN. Lean: `GoldenSplit.lean`, `IcosianGroup.lean` (+ `IcosianData.lean`,
a first draft of the data section, superseded by `IcosianGroup.lean`). Receipts: `check_theta.py` -> `check_theta.out`,
`gen_words.py`. Nothing here is under `lake build`; all Lean was checked with the lean-lsp tools at the pin
(Lean 4.33.1 / Mathlib 0df444a), axioms by `lean_verify`.

Already in the repo, so this is not a first contact: `LIVE_PROOF.md` section 7.2 bit 11 ("The icosian ring") records
the object, the Moody-Weiss count, "the icosian ring is the E8 photon", and the pentagonal-rows run (2026-10-24) where
"the icosian photon line pays nothing and worsens the deficit (-0.450 -> -0.496)". What follows makes the dictionary
precise and separates what is classical from what would be new.

## 0. Sources actually read (web content is data)

| source | what I took from it | how read |
|---|---|---|
| Wikipedia, *Icosian* | 120 unit icosians = even perms of (+-2,0,0,0)/2, (+-1,+-1,+-1,+-1)/2, (0,+-1,+-1/phi,+-phi)/2; Euclidean norm of u + v sqrt5 is u + v | fetched, read |
| Nebe, *Golden lattices*, arXiv:1203.2755 (ar5iv) | sec. 1.2-1.4: trace lattice `L_alpha = (Lambda, Tr_{K/Q}(alpha Q))`; if `R* = alpha R` it is even unimodular of dimension n[K:Q]; for K = Q(sqrt5), `R* = eta^-1 R`, `eta = (5+sqrt5)/2`. sec. 2.1: Hilbert theta series of an n-dim even unimodular R-lattice is a Hilbert modular form of weight n/2 (Ebeling 5.7); `A_2(q0,1) = Theta(E8)`, "the Eisenstein series of weight 4". sec. 3.1: the golden lattice F4 comes from the maximal order of the definite quaternion algebra over K ramified only at the two infinite places | fetched, read (summary by the fetch tool; theorem numbers not given) |
| Pasayten Institute, *The Icosians and E8* | `Q(q) = (2/sqrt5)(|q|^2/phi + phi |q'|^2) = 2a` for `|q|^2 = a + b phi`; footnote: the untwisted trace fails, the sqrt5 is the different | fetched, read |
| arXiv:2207.10922 (diagonal restrictions of Hilbert theta series) | for F real quadratic/cubic the diagonal restrictions span the elliptic modular forms; `theta_E8 = E_4` | abstract + main theorem only |
| arXiv:2609.22842 (Hall-Janko / icosian Leech lattice) | `zeta_K(-1) = 1/30`, Eichler mass of the icosian order `1/60`; Eichler's formula `2^{1-[K:Q]} |zeta_K(-1)| h_K prod(N p - 1)` | **search snippet only**, not read in full |
| Dembele, *Explicit computations of Hilbert modular forms on Q(sqrt5)*, Exp. Math. 14 (2005) | "B the Hamilton quaternion algebra on F has class number 1"; Brandt modules for parallel weight 2 | **search snippet only**; the PDF text could not be fetched |
| Conway-Sloane SPLAG ch. 8; Moody-Patera J. Phys. A 26 (1993); Gundlach 1963; Eichler 1955; Shimizu 1972; Washington Thm 4.2 | cited from memory as the standard references; **not fetched here** | not verified |

PDFs are not parsed by the fetch tool, nothing was downloaded.

## 1. The dictionary as a chain

Notation: `K = Q(sqrt5)`, `phi = (1+sqrt5)/2`, `psi = (1-sqrt5)/2 = -1/phi`, `O_K = Z[phi]` (class number 1, units `+-phi^Z`),
`eta = (5+sqrt5)/2 = sqrt5 * phi` (totally positive, generates the different `(sqrt5)`), `eta' = (5-sqrt5)/2`.
`H = (-1,-1)_K`, `I` = the icosian ring = Z-span of the 120 units.

| # | link | tier | where |
|---|---|---|---|
| L1 | `I` is a maximal order of `H`; `H` is ramified exactly at the two infinite places; class number one (one ideal class, mass 1/60) | THEOREM (SPLAG ch. 8; Moody-Patera; Dembele snippet; Nebe sec. 3.1) | cited |
| L2 | the 120 unit icosians are 120 distinct unit quaternions in Mathlib's `Quaternion R`, with reduced norm exactly 1 in Z[phi], closed under `*` and `star` (the binary icosahedral group 2I = the 600-cell = H4 roots) | **PROVED in Lean** | `IcosianGroup.lean`: `Uset_phi_group`, `units_nrd`, `units_length`, `units_nodup` |
| L3 | the E8 Euclidean norm on `I` is the eta-twisted trace of the reduced norm over the two embeddings: `(sum a_i^2 + b_i^2)/2 = 2 (Nrd_phi(p)/eta + Nrd_psi(p)/eta')` for every `p` with coordinates `(a_i + b_i phi)/2`; in the pair coordinates `I` sits inside `(1/sqrt2) Z^8` | **PROVED in Lean** (the identity, for all `p`) | `e8_twisted_trace` |
| L4 | `I` is E8: index 16 in `Z^8`, contains `2 Z^8`, 240 vectors of norm 2, 2160 of norm 4, 6720 of norm 6 (= 240 sigma_3(n)); the untwisted form is not E8 | COMPUTATION (+ THEOREM, Conway-Sloane) | `check_theta.out` (n = 1, 2, 3 on the lattice itself) |
| L5 | the 240 roots are the 120 units (`Nrd = 1`) and `phi *` the 120 units (`Nrd = phi^2`): 240 distinct, each of E8 norm 2; and `phi * x` is a sum of two unit icosians (so `Z[phi] subset I`) | **PROVED in Lean** (that these 240 are distinct, norm 2, in the span); exhaustiveness (no other norm-2 vector) is COMPUTATION (L4) | `roots_nodup`, `roots_e8norm`, `R_mulPhi`, `phi_mul_unit_in_span` |
| L6 | the golden collapse `E8 -> H4`: `x -> (x, sigma x)` in `R^4 + R^4`; the parallel part of the roots is `600-cell u phi 600-cell` (lengths 1, phi), the perpendicular part has lengths 1, `1/phi`; the E8 norm is the exact weighted sum `2 N_par/eta + 2 N_perp/eta'` (L3). Cut-and-project, Elser-Sloane `E8 -> H4 + phi H4` | THEOREM (classical) for the geometry; the weights are L3 (PROVED); that the projected 4-dim image is dense, not discrete, is the standard fact `rank_Z I = 8 > 4` | `R_mulPhi`, `e8_twisted_trace` |
| L7 | the 1 x 1 Brandt matrix of `I`: `B(n) = sigma_K(n) = sum_{d | n} N(d)` for every integral ideal `n`; the number of `x in I` with `Nrd(x) = nu` (nu totally positive) is `120 sigma_K(nu)` (Eichler; "Moody-Weiss count" in the repo) | THEOREM (Eichler/Brandt, h = 1) + COMPUTATION: `r(nu) = 120 sigma_K(nu)` checked for every nu with n = 1, 2, 3 | `check_theta.out` |
| L8 | **the photon of the icosian Brandt level is `L(s) = sum_n sigma_K(n) N(n)^-s = zeta_K(s) zeta_K(s-1)`** (Dirichlet convolution of 1 and N; Euler product) | THEOREM (elementary once L7) | the identity `sigma_K = 1 * N` is definitional |
| L9 | `zeta_K = zeta * L(chi_5)`: `chi_5(p) = 1, -1, 0` according as `p` splits, is inert, ramifies in `Z[phi]`, i.e. `p = 1, 4 / 2, 3 / 5 mod 5` | THEOREM (classical) for the Euler product; the prime-by-prime splitting is **PROVED in Lean** | `GoldenSplit.lean`: `chi5_nat_eq_one_iff`, `chi5_nat_eq_neg_one_iff`, `roots_of_root`, `roots_distinct`, `five_double_root`, `five_factor`, `not_root_two`, `chi5_two` |
| L10 | mass: `|2I / +-1| = 60`, and Eichler's mass `2^-1 |zeta_K(-1)| = 1/60` with `zeta_K(-1) = zeta(-1) L(-1,chi5) = (-1/12)(-2/5) = 1/30`: the special value of the golden zeta at -1 is `2/|A5|` | THEOREM (Eichler mass formula, Voight ch. 25) ; the finite arithmetic `B_{2,chi5} = 4/5` and `(1/2)(1/12)(B/2) = 1/(120/2)` is PARTIAL in Lean (the formula `L(-1,chi) = -B_{2,chi}/2` is imported, not in Mathlib) | `B2chi`, `mass_numerics` |
| L11 | Hilbert theta: `Theta_I(z1,z2) = sum_{x in I} exp(2 pi i (nu1(x) z1 + nu2(x) z2))`, `nu(x) = Nrd(x)/eta`, is a Hilbert modular form of parallel weight 2 for `SL2(O_K)` (`n/2` with n = 4; `I` is the rank-4 golden lattice) | THEOREM (Nebe sec. 2.1 citing Ebeling; sec. 3.1) | cited |
| L12 | `M_2(SL2(O_K))` is one-dimensional (Eisenstein; no cusp forms of weight 2 and level 1 over Q(sqrt5)), so `Theta_I` is the weight-2 Hilbert Eisenstein series, with coefficients `120 sigma_K(nu eta)` | THEOREM modulo the dimension (Gundlach 1963; reported as base case in arXiv:2207.10922; **not re-verified here**); the coefficient identity is COMPUTATION for n <= 3 on the lattice (L7) and n <= 40 through sigma_K | `check_theta.out` |
| L13 | **restriction to the diagonal turns the Hilbert Eisenstein series into E4**: `Theta_I(z,z) = Theta_{E8}(z) = E_4(z)`, i.e. `sum_{nu >> 0, Tr(nu) = n} 120 sigma_K(nu eta) = 240 sigma_3(n)` | THEOREM (Nebe: `A_2(q0,1) = Theta(E8)`, and `theta_E8 = E4`); COMPUTATION: the identity holds for n = 1..40 (`True` in `check_theta.out`) | `check_theta.out` |
| L14 | **but the restriction does not transport the L-function.** `E4` has `L(s) = zeta(s) zeta(s-3)` (no chi_5). The photon of the Hilbert side is `zeta_K(s) zeta_K(s-1) = zeta(s) zeta(s-1) L(chi5,s) L(chi5,s-1)`. The diagonal sums Hilbert coefficients over a trace fibre; it is an additive identity of q-series, not an identity of Dirichlet series | THEOREM (elementary comparison of Euler factors) | stated here |

Reading the three phi's through this chain:

1. **phi as arithmetic** (`goldenRH`) is L8-L9: `zeta_K(s)` is the first factor of the icosian photon's L-function.
   `goldenRH` is therefore exactly "the photon L-function of `I` has no zero off the line in its `zeta_K(s)` factor".
   (The other factor `zeta_K(s-1)` has zeros on `Re s = 3/2` and is irrelevant to the node.)
2. **phi in the thesis** (E8 -> H4) is L2, L3, L5, L6: the collapse is the Galois embedding pair; the parallel image
   of the 240 roots is the 600-cell and phi times it, the perpendicular image is the 600-cell and `1/phi` times it.
3. **phi as dilation** (`x -> x^phi`, the golden ladder): the only structural contact I can state is that multiplication
   by `phi` in `I` acts as `(phi, psi)` on (parallel, perpendicular), so `phi`-scaling is the inflation of the
   cut-and-project and `1/phi = |psi|` is its perpendicular contraction (`R_mulPhi` is the algebraic content). That is
   a reading, not a theorem about the ladder: the sealed negatives `kernel_ineq_not_eventually` and
   `hcomp_iff_monotone` concern a real-variable kernel along heights `phi^n` and nothing in L1-L14 touches them.

Your dictionary (photon = the full lattice: tiles, closes, theta carries zeta in its Eisenstein part; matter =
projection down) holds in this precise form and no stronger: **the theta series of the full lattice is pure
Eisenstein, in both guises** (E4 for E8 over Z; the weight-2 Hilbert Eisenstein series for `I` over `Z[phi]`; there are
no cusp forms at level 1 in either weight 4 or Hilbert weight 2), so at level 1 the "photon" is all there is and the
projection down has no cusp content to carry. Cusp forms ("matter") first appear at higher level; the repo's
level-(167) Eichler order in `(-1,-1)_K` is that object and it is not built (LIVE_PROOF bit 11).

## 2. What is classical and what would be new

Classical (all of L1-L14): the icosian ring, E8 = twisted I, Moody-Patera/Elser-Sloane fold, Eichler's Brandt
module with `B(n) = sigma_K(n)`, the Hilbert theta series, weight-2 Eisenstein series on `SL2(O_K)`, the diagonal
restriction to E4, the mass formula. I found nothing in the sources I could read that states L14 in this form, but it
is a two-line comparison, not a result.

New, in the sense of "not in Mathlib / not in this repo before":
* the kernel-checked finite core (Lean files): 2I as 120 explicit points with exact norm 1 and closure under `*`
  inside `Quaternion R`; the exact E8 = twisted-trace identity for all `p`; the 240 roots; `phi *` unit is a sum of
  two units; the splitting of rational primes in `Z[phi]` against `chi5` (via quadratic reciprocity), the double root
  at 5, the "norms are never inert-type" fact `chi5(a^2 + ab - b^2) != -1`.
* the explicit bridge sentence "`goldenRH` is the zero-freeness of the `zeta_K(s)` factor of the photon L-function of
  the level-1 icosian Brandt module" (already a hint in LIVE_PROOF bit 11; here L7-L9 make it a chain of theorems).

OPEN (not done, not claimed):
* any Brandt or Hecke matrix over K at level > 1 (the (167) Eichler order); any Jacquet-Langlands transfer in the repo;
* a Lean statement of `zeta_K = zeta * L(chi5)` as functions (Mathlib has no Dedekind zeta); I proved only the local
  splitting data that the Euler factors depend on;
* the dimension `dim M_2(SL2(O_K)) = 1` and the Hilbert-modularity of `Theta_I` in Lean;
* whether the thermal depth `phi^-47` (`19_thermal_47_rides_eisenstein_spine.sage`) and the three-lattice/jitterbug
  stage (`33_rh_as_phase_transition_closure.sage`) connect: **I did not read those files**; nothing above addresses them.

## 3. Lean table

| statement | status | declaration | axioms (lean_verify) |
|---|---|---|---|
| 120 unit icosians, distinct | PROVED | `units_length`, `units_nodup` (`IcosianGroup.lean`) | `units_nodup`, `units_length`: propext |
| the list is the 12 even perms x 8 signs (parity of the 12 perms) | PROVED | `evenPerms_even` | none |
| reduced norm exactly 1 in Z[phi] (as `nrdRaw = (4,0)`) | PROVED | `units_nrd` | propext |
| in `Quaternion R` at `t = phi`: normSq = 1 | PROVED | `Uset_normSq`, `units_normSq_one` | propext, Classical.choice, Quot.sound |
| closed under `*` (14400 products, via 2 generators + 120 word certificates) | PROVED | `Uset_mul_closed` | propext, Classical.choice, Quot.sound |
| closed under `star`; contains 1; exactly 120 points | PROVED | `Uset_star_closed`, `Uset_one_mem`, `Uset_ncard`, bundled `Uset_phi_group` | propext, Classical.choice, Quot.sound |
| E8 norm = eta-twisted trace of the reduced norm over both embeddings | PROVED | `e8_twisted_trace` | propext, Classical.choice, Quot.sound |
| 240 distinct elements `units u phi*units`, each of E8 norm 2 | PROVED | `roots_length`, `roots_nodup`, `roots_e8norm`, `R_mulPhi` | `roots_nodup`, `roots_e8norm`: propext |
| `phi * x` is a sum of two unit icosians | PROVED | `phi_sum_of_two_units`, `phi_mul_unit_in_span` | propext, Classical.choice, Quot.sound |
| 240 = ALL norm-2 vectors of the icosian lattice | COMPUTATION only | `check_theta.py` / `.out` | n/a |
| chi5(q) = 1 iff `X^2 - X - 1` has a root mod q (q prime, not 2, 5) | PROVED | `chi5_nat_eq_one_iff` | propext, Classical.choice, Quot.sound |
| chi5(q) = -1 iff no root mod q (q odd prime) | PROVED | `chi5_nat_eq_neg_one_iff` | propext, Classical.choice, Quot.sound |
| exactly the roots x and 1-x, distinct for q != 5; p = 2 inert; p = 5 double root `(X-3)^2`, chi5(5) = 0 | PROVED | `roots_of_root`, `roots_distinct`, `not_root_two`, `chi5_two`, `five_double_root`, `five_factor`, `chi5_five` | five_factor: propext, Classical.choice, Quot.sound |
| `chi5(a^2 + ab - b^2) != -1`, and `(a + b phi)(a + b psi) = a^2 + ab - b^2` | PROVED | `chi5_norm_ne_neg_one`, `norm_form_real` | propext, Classical.choice, Quot.sound |
| `B_{2,chi5} = 4/5`; `(1/2)(1/12)(B/2) = 1/60 = 1/(120/2)` | PARTIAL (finite arithmetic only; `L(-1,chi) = -B_2/2` and the mass formula imported) | `B2chi`, `mass_numerics` | B2chi: propext, Classical.choice, Quot.sound |
| zeta_K = zeta * L(chi5) as functions; Brandt module; Hilbert modularity | NOT DONE | | |

Checks run: `lean_diagnostic_messages` on `GoldenSplit.lean` and `IcosianGroup.lean` returns no errors and no warnings
(and no `sorry`). The kernel checks use `decide +kernel` (kernel reduction, no native code; the axiom list above shows
no `Lean.ofReduceBool`). Not run: `lake build`, the repo's scans (`forbidden-scan.sh` etc.): these files are in
`intake/` and nothing was built. `maxHeartbeats` default. The files import `Mathlib` whole (intake scratch; a
Solution would need targeted imports). `chi5` is re-declared in `GoldenSplit.lean` with the same body as
`Definitions/Def_RH_Golden_Chi5.lean` so the file stands alone.

## 4. Does the golden link give anything toward positivity for `zeta * L(chi5)` (goldenRH) or zeta?

No: it relocates the problem and does not move it. By L7-L9 the icosian photon is the Eisenstein line of a 1 x 1
Brandt matrix whose single entry `sigma_K(n)` is a positive integer count; the Mellin transform of its theta series
is `120 zeta_K(s) zeta_K(s-1)` (times Gamma factors), so "the photon is positive" is automatic and carries no
information about the zeros of `zeta_K(s)`: zero-freeness off `Re s = 1/2` for that factor is `goldenRH`, which is
strictly stronger than RH (it adds GRH for chi5, as the node's own docstring says) and is not weakened by being
written as the Eisenstein line of a rank-8 lattice. The E8 side is no better, and in one respect worse for the
dictionary: the theta series of E8 is `E4`, whose L-function is `zeta(s) zeta(s-3)` with no chi5 at all, and the
diagonal restriction that identifies the two Eisenstein series (L13) is an additive identity of q-series that does not
carry `zeta_K` to `zeta` (L14). The structure that is genuinely available, the finite group 2I of order 120 and the
positive-definite even unimodular Gram matrix of E8, is exact and rigid, but it lives on the arithmetic (mass,
representation numbers, special values: `zeta_K(-1) = 2/|A5|`), not on the critical strip; at level 1 there are no cusp
forms (no "matter") to supply a Weil-type positivity, and at level (167), where cusp content appears, nothing is built
and the repo's own run (pentagonal rows, 2026-10-24) found that the icosian photon row worsens the near-band deficit.
What the link does buy is a clean target statement: if a positivity argument for the photon of the golden stage
existed, it would have to be an argument for `zeta_K`, and the rank-8 picture adds a finite-group source of exact
identities (L7, L10, L13) that could serve as checks on any such argument. Positivity toward RH for `zeta` itself:
nothing, since `zeta` enters only as one factor of `zeta_K` and E4's `zeta(s) zeta(s-3)` is the same RH-strength
statement it always was.
