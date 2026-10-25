# The involution, the six plaquettes, and the dipole wedge — 2026-09-11

Session origin: Tom's picture — "a sphere with 6 plaquettes glued on the surface, along the Miller
planes except [111]; apply Ricci flow, as you squeeze they form a hexagon; keep going and it
involutes; the rate of that involution is fundamental energy; hexagons can't tile 3D so we get
pentagonal frustration, which is where we get the spiral curve of time; the throat comes from the
involution; the tetrahedra are half spin axis in 8D Myers–Perry; but 3 colours, and that should
make the zeta function traces."

Four receipts landed: `04_substrate/sage/209`, `210`, `211`, `212`, each with `_out/`. Nothing
committed at the time of writing. Every number below was computed this session in exact arithmetic
unless marked otherwise.

---

## 0. Summary by tier

**Theorem-grade (finite, exact):**

1. The three unoriented `{110}` Miller-plane orientations in the `[111]` zone have six oriented
   reciprocal normals; these are the `A_2` roots, Gram `[2,-1,-1,2]`, det 3. `|A_2 roots| =
   |W(A_2)| = |units of Z[omega]| = 6`. (209a,b)
2. The hexagonal lattice's Epstein zeta factors, with that six as its multiplicity:
   `zeta_{A_2}(s) = 2^{-s} * 6 * zeta(s) * L(s, chi_{-3})`, verified at coefficient level as
   `r(N) = 6 * sum_{d|N} chi_{-3}(d)`, **0 mismatches for N = 1..500**. (209c)
3. The twelve FCC nearest neighbours split **3 / 6 / 3** under `p.[111] in {+2, 0, -2}`, and the
   six at level 0 are *identical* to the oriented normals of (1). (210a)
4. The reflection `p -> p - 2(p.nhat)nhat` in the `(111)` plane is involutive, commutes with the
   `[111]` axial squeeze, sends the configuration at `s` to the one at `-s`, and its **pointwise
   fixed set is exactly those six plaquettes** — nothing else is fixed; the other six swap in two
   triples. (210e)
5. On the cuboctahedral shell, **every vertex satisfies `deg p = 4` and `sum_{p'~p} p' = 2p`** (all
   twelve, exact integers). Hence for every `v`, `f_v(p) = p.v` is an adjacency eigenvector with
   eigenvalue exactly **2**. Spectrum `(x-4)(x-2)^3 x^3 (x+2)^5`; `dim span{p -> p.e_k} = 3`. (211a,b)
6. The `[111]` dipole has level sets `+2` (3 vertices), `0` (6), `-2` (3), and its **zero set is
   exactly the `A_2` hexagon of (1) = the involution's fixed set of (4)**. Ratio
   `lambda_dipole / lambda_constant = 2/4 = 1/2`. (211c,d)
7. `tr(A^k) = 4^k + 3*2^k + 5*(-2)^k` and
   `1/det(I - uA) = [(1-4u)(1-2u)^3(1+2u)^5]^{-1}` — the colour count is the **exponent of the
   dipole factor** and the coefficient of `2^k` in the trace. (211b)
8. **The frustration gap.** The dipole mode exists only at the symmetric jitterbug stages, where
   `c(t) = lambda_dipole` is: `c(0) = 0` (octahedron, deg 8), `c(1/phi) = sqrt5` (deg 5),
   `c(1) = 2` (cuboctahedron, deg 4), `c(phi) = sqrt5` (icosahedron, deg 5). At `t = 1/2` and
   `t = 3/2` the linear functions are **not** eigenvectors. And

   > `lambda_dip(phi) - lambda_dip(1) = sqrt5 - 2 = 1/phi^3 = 6*phi*(1/3 - 1/(2phi))`

   all three equalities exact in `Q(sqrt5)`; `gap/wedge = 3 + 3*sqrt5`. The middle equality **is**
   `ClassicalRH/Confluence/WedgeIdentity.lean : sqrt5_sub_two_eq_inv_phi_cubed`; the right-hand one
   ties it to `wedge_identity` by the factor `6*phi`. (212c,d)
9. Spectra at the two endpoints: cuboctahedron `(x-4)(x-2)^3x^3(x+2)^5` — **all rational
   integers**; icosahedron `(x-5)(x-sqrt5)^3(x+sqrt5)^3(x+1)^5` — **irrational**. Same
   multiplicity pattern `1, 3, 3, 5` in both. (212e)
10. The throat is the involution's fixed point: Fricke `tau -> -1/(167 tau)` fixes
    `tau = i/sqrt167`, height `0.0773823232534137`, which is *exactly* the `r_0` receipt
    `07_mass_spectrum/sage/51` uses to start the golden spiral. `167 = 3 mod 4`, so `W_p` has
    `h(-167) + h(-668)` fixed points on `X_0(167)`, and `h(-167) = h(-668) = 11`, total `22`.

**Computation-grade:**

11. Ollivier–Ricci curvature along the `[111]` squeeze (convention of `11_qm/07`,
    `kappa = 1 - W_1(mu_u, mu_v)`, nearest-neighbour edge set recomputed every step) has **three
    phases with exact rational data**:

    | `s` | `|E|` | `kappa` range | spread | mean |
    |---|---|---|---|---|
    | 1 (cuboctahedron) | 36 | `[1/3, 2/5]` | **1/15** | 17/45 |
    | `0 < s < 1` | 24 | `[-1/12, 1/3]` | 5/12 | 1/8 |
    | 0 (the disk) | 30 | `[1/12, 2/5]` | 19/60 | 19/75 |

    The interior is a single combinatorial phase — identical curvature data at
    `s = 9/10, 3/4, 1/2, 1/3, 1/4, 1/10`. `kappa_min` crosses `-1/12 -> +1/12` at the disk. (210d)
12. At `s = 0` the out-of-plane six project to a **second hexagon**, radius ratio exactly `sqrt3`,
    rotated exactly `30` degrees — the `A_2` dual. (210c)
13. Under the squeeze the dipole stays an eigenvector at every `s`, with eigenvalue running
    `2 -> 0 -> -2`: a **zero mode throughout the entire interior**, sign-flipped at the ends. (211e)
14. `h = 2` control for (2): at disc `-15`, `F1 = x^2+xy+4y^2` fails the factorisation at 54 of 200
    `N`, `F2 = 2x^2+xy+2y^2` likewise 54/200; only the class-group **sum** holds, 0/200. The
    factorisation in (2) exists *because* `h(-3) = 1`. (209d)

**Identification-grade:**

15. "Multiplicity 3 = the three colours" — Ch4's three-equal-spin reading. (5)/(7) establish the
    multiplicity is 3 and is spanned one-per-axis; the colour label is `[I]`.
16. "The tetrahedra are half spin axis": the six oriented normals are the 2:1 orientation cover of
    the three unoriented spin planes, `6 = 2 x 3` — already registered at
    `14_number_theory/rh_proof/TODO.md:2167` as "6 tetrahedral orientations = quark color/flavor,
    6 = 2*3 = (3 colors x 2 weak isospin)". Receipt 210 separates the two involutions: the `(111)`
    reflection fixes **all six**, while the antipodal map `p -> -p` fixes **none** and pairs them
    into the three planes. A free involution is where half-integer spin lives. `[I]` for the
    reading; the group theory is standard.
17. `lambda_dipole / lambda_constant = 1/2` against half-integer spin — a suggestion, not a
    derivation.

---

## 1. Registered negatives and corrections

- **The Ricci flow does not drive the squeeze.** I predicted mid-session that the flat hexagon
  would be a constant-curvature configuration and hence a flow fixed point by Ch4 §4.6.7 Lemma A.
  **Wrong**: the disk's spread is `19/60`, not zero, and the *cuboctahedron* has the smallest
  spread (`1/15`) of the three phases. The flow pulls toward the cuboctahedron; squeezing
  *increases* the spread. This is consistent with the recorded "Ricci flow -> cuboctahedron IR
  fixed point", and it means the squeeze requires the constitutive pressure of receipt
  `04/184`, which 184 itself marks as "a constitutive choice, not derived from the Brandt
  operator."
- **"The rate of the involution is energy" is not established.** `kappa_mean(s=0) = 19/75 =
  0.2533`, against `log 3 = 1.0986`, `log phi = 0.4812`, `kappa* = -0.2176`. No match — and the
  comparison is a category error: `kappa` is a curvature per step, the framework's energy is a
  **cost per flip in nats** (`-log u = n log phi`). The bridge between them is the missing step.
  What *is* in the kernel for this is `RiemannHypothesis/RicciClip.lean : flowIter_rate_gap`
  (the flow reaches the photon projection at a rate set by the spectral gap) with
  `B167R_mulVec_ones : B167R.mulVec 1 = 3` — for the isogeny operator, not for this cage.
- **This cage flow is not Ch4 §4.6.7's flow.** That one deforms the isogeny graph's edge weights;
  this one is the 12-neighbour geometric cage. Different objects, same discipline as the
  "the flow is NOT Hartnoll's RG" direction note.
- **No continuum dipole field.** (5)–(7) prove a discrete `l = 1` mode with a neutral plane. Getting
  to Maxwell needs the continuum limit, which is open (Ch15 YM continuum; Ch11 §11.6.8d sourced
  equations).
- **The shell's graph zeta is not Riemann's zeta.** It is a rational function with four
  eigenvalues. The only bridge to `zeta(s)` in this session is (2), the Epstein factorisation of
  the *hexagon* — a different zeta of a different object that happens to meet on the same six
  vectors. They must not be merged.
- **The spiral's pitch is an input, not an output.** Receipt `07/51` takes "the Elser–Sloane golden
  spiral grows as `phi` per turn from the AL fixed point `i/sqrt167`" as given, sourced to
  Ch4 §4.5 (not read this session). So in the receipt that produces the quark and hadron masses of
  Ch7 §7.7.1j, `phi`-per-turn is assumed. Tom's frustration chain is aimed exactly at this slot.
- **Ultraspinning: the colour condition forbids the pancake.** Emparan–Reall 2008, read directly:
  "as long as all spin parameters take values not too dissimilar ... all spins must remain
  parametrically O(1), i.e. there is no ultraspinning regime in which all `j_i >> 1`." Our cell has
  three *equal* spins, which is precisely what enhances `U(1)^3 -> U(3)` and gives colour
  (Ch4:348). So the sphere cannot be squeezed to a membrane in all three planes. **The gift in the
  same passage:** the limit is `S^{d-2} -> R^{2n} x S^{d-2(n+1)}` with limiting geometry the direct
  product of `R^{2n}` and a `(d-2n)`-dimensional Myers–Perry hole. At `d = 8, n = 2` that is
  `R^4 x` **four-dimensional Kerr, exactly** — the `8 -> 4` reduction, theorem-grade in a review
  already cited in Ch4, at the price of breaking the equal spins and hence colour. `n = 3` is
  doubly forbidden (the equal-spin bound, and `d - 2n = 2` carries no hole).
- **Prose correction.** The thesis says the obstruction has "Norm = 1". It is `-1`:
  `N(sqrt5 - 2) = 4 - 5 = -1`. The conclusion (it is a unit, `|N| = 1`, so no integer rescaling
  closes it) stands; the sign should be fixed where written.
- **Unchecked coincidence, flagged not claimed.** `h(-167) = 11` and the sheet-swap involution
  `U = I - 2P_g` has `trace 11` (forcing `rank P_g = 2`, the golden pair's dimension). Whether
  these are the same 11 has not been checked.

---

## 2. Does it prove RH — no

The most recent dated entry in `16_riemann_hypothesis/proof.md` (`2026-09-06i`) says so in its own
words: "This is a proved polynomial component, not either integral transform theorem or an RH
conclusion. The Lambda comparison and WaveClose RH endpoint remain open."

The wall, named once on 2026-07-02 and never moved: **RH closes when `W(g) >= 0` becomes
`W(g) = ||Tg||^2` — positivity by construction.** Status undecorated: `W_cusp = ||.||^2` **done**
(keystone: `deg = psi psihat`, Rosati, Born); pole term `= +-(sqrt2 M_0)^2` **done**, kernel-checked;
the even-sector archimedean+prime remainder as a norm **unwritten**; the operator `T` **not
constructed.**

Why (8) does not crack it, precisely:

- **Wrong space.** `T` must act on the theta sector — the even-sector archimedean-plus-prime
  remainder of the explicit formula. (8) lives on a 12-vertex geometric cage. No map between them
  is in hand.
- **A number is not an identity.** The wall is `W(g) = ||Tg||^2` *for all g*, an identity between
  quadratic forms; that is what makes positivity automatic instead of checked. (8) is a difference
  of two eigenvalues on a finite graph. It fixes a **scale**; it does not build a form.

What (8) does buy: the July entry registered `T` = the wedge map (projection onto the frustrated
direction per mode, `||Tg||^2` = the angle-deficit content of `g`) and left the scale
unspecified. It now has one — `1/phi^3` per mode, multiplicity exactly 3, sitting between a
rational and an irrational dipole eigenvalue, related to the kernel's wedge by the exact factor
`6*phi`. First time that candidate has carried a number.

Measured the only way that counts: **one new unconditional theorem (8)/(9), zero movement on the
wall.**

---

## 3. Corpus sweep (the rebuild rule), shown

Searched `lean_rh_final/{SpherePacking, ClassicalRH, RiemannHypothesis, PrimeNumberTheoremAnd}`
under mathematical names: `ollivier`, `ricci`, `coarse ricci`, `hexagonal`, `triangular lattice`,
`Eisenstein integer`, `Epstein`, `A_2 lattice`.

Files the work stands on, named:

- `ClassicalRH/Confluence/WedgeIdentity.lean` — `wedge_identity : 1/3 - 1/(2*phi) = 1/(6*phi^4)`,
  `unit_obstruction`, `sqrt5_sub_two_eq_inv_phi_cubed`, `phi_pow4_add_inv_pow4 : phi^4 + phi^-4 = 7`,
  `phi_pow8_add_inv_pow8 : = 47`.
- `ClassicalRH/RicciFlow.lean` — `flowStep (dt kappa w) = (1 - dt*kappa)*w`, `flowStep_contracts`,
  `orbitA_laplacian_sum : (3 - 1/phi) + (3 + phi) = 7`, `orbitA_laplacian_prod : = 11`.
- `RiemannHypothesis/RicciClip.lean` — `flowMap`, `flowIter`, `flowIter_tendsto_kernelProjection`,
  `flowIter_rate_gap`, `flowIter_energy_antitone`, `B167R_mulVec_ones : = 3`,
  `photon_mem_ker_M167R`, `M167R_nonneg_form`.
- `RiemannHypothesis/PhotonFlow.lean` — `flowOp_tendsto_photonProj`, `S2_167_dichotomy`,
  `S2_167_flow_gap`.
- `ClassicalRH/LeeYang/Proof.lean` — `no_zeros_outside_of_no_zeros_inside`, `zeros_on_unit_circle`
  (the self-inversive + one-sided-exclusion pair behind Ch13 §13.1.1b).
- `ClassicalRH/Confluence/BackwardChain.lean` — `comb_weight_ge`, `comb_weight_eq_iff`
  (`1/2` derived as the unique simultaneous equality point of every prime's weight).

Also in `Refs`: `ckmrv2019` (Cohn–Kumar–Miller–Radchenko–Viazovska) is the corpus paper on Epstein
zetas of lattices and is the natural home for (2) if it is ever formalised;
`emparanreall2008` carries the ultraspinning passage quoted above.

---

## 4. Where this wants to go next

1. **The map from the cage's wedge direction into the theta sector.** The only named target. Without
   it, (8) stays a theorem about polyhedra.
2. **The spiral's pitch from the frustration.** Does the accumulated `sqrt5 - 2 = 1/phi^3` defect per
   frustrated ring generate `phi` per turn around `[111]`? If yes, receipt `07/51`'s input becomes
   an output and Ch7 §7.7.1j's quark and hadron masses inherit a derivation. If no, a clean
   negative on a named target.
3. **Is `h(-167) = 11` the sheet-swap's `trace 11`?** Cheap, unchecked.
4. **Write (1)–(9) into Ch4** (§4.1.4/§4.3.3 for the dipole and the squeeze) and **(2) into Ch13 or
   Ch14** (the `h(-3) = 1` tether, alongside the Potter–Titchmarsh fence already in `proof.md`).

---

## 5. Does it crack `lean_rh_final`? No — and `WaveClose.lean` says so itself

`RHClose/WaveClose.lean` (101 lines) is where the endpoint lives:
`theorem riemann_hypothesis : RiemannHypothesis.RiemannHypothesis :=
rh_of_waveAvg_realRooted_all waveAvg_realRooted_all`. It is proved **from** Target 1, which is
`sorry`. The file's own comment on Target 1:

> "MISSING MATHEMATICS (not a Lean gap): this statement is literally **equivalent to RH**, not merely
> implied by it. ... real-rootedness at every `a > 0` holds iff `Δ₀ := sup_r |Im r| = 0`, i.e. iff
> every zero of `Xi_line` is real, i.e. RH. ... Rodgers–Tao 2018 give only `Λ ≥ 0` unconditionally,
> and no unconditional `Λ ≤ 0` ... exists in the literature — that IS the Riemann hypothesis. There
> is no route to this target that does not first prove RH; left `sorry` honestly."

Target 2 (`stripApprox_lt_half`, the weaker one that would move the threshold below `1/2`) needs a
**fixed-width unconditional zero-free strip** for `zeta` — a single `Δ < 1/2` bounding
`|Re u − 1/2|` for every zero at every height simultaneously. The file records its own shown
absence search: not in Mathlib, not in `PrimeNumberTheoremAnd`, not in any sibling corpus; even
`riemannZeta.classicalZeroFree` is itself `sorry` at `PrimeNumberTheoremAnd/ZetaSummary.lean`
(`MT_theorem_1`, `MTY_theorem`) and shrinks to width 0 as `|Im s| -> infinity`, so it could never
certify a fixed `Δ`.

**Why §0(8) does not touch either target.** Target 1 is equivalent to RH; no finite algebraic
statement about polyhedra can supply it. Target 2 needs a statement about the zeros of `zeta` at
every height; `1/phi^3 = 0.2360679...` is a fixed number below `1/2`, but it is the spectral gap of
a 12-vertex cage, and there is no map from it to `zeta`'s zero set. The missing object is the same
one named in §2: a map from the cage's wedge direction into the theta sector. Asserting any
numerical proximity between `1/phi^3` and a zero-free width would be exactly the rounding-up this
project forbids.

**Net: the wall is unchanged, and it is the same wall.** `W(g) = ||Tg||^2` with `T` unconstructed
(§2) and `WaveClose` Target 1/2 are two faces of one gap, not two gaps.

## 6. Tom's resonance/embedding hypothesis (2026-09-11, registered before any test)

> "RH is the resonance — picture one Kerr lattice point in FCC involuting; it perturbs the others,
> packs them close together, they embed. Those embedded points are the frustration points, and
> that's where the prime signatures come from."

**Already exact from 210/211, and it supports the first half.** The involution at one site fixes
**exactly** the six hexagon neighbours and moves **exactly** the other six — and those six moved
ones are precisely the dipole's poles (`f = +-2`), while the six fixed ones are precisely its nodes
(`f = 0`). So a single cell's involution perturbs half its neighbourhood, and the perturbation is
carried entirely by the dipole's pole set.

**What "prime signatures" already means in the framework, precisely.** The primes of the Euler
product are the primitive closed **directed flip-orbits** of `B_2(167)`:
`1/det(I - uB) = prod_d (1 - u^d)^{-pi_d}` with `pi_d = 4, 23, 10, 57, 56, 294, 348, ...`
(Bowen–Lanford, receipt `11_qm/170`, brute-force checked), and `tr(B^k) = sum_{d|k} d * pi_d`.

**The testable form of the hypothesis** (not yet run): `B_167` acts on the 15 cells as the
Atkin–Lehner involution (`W = B_167`, Ch4:5243). Compute its fixed cells and its swapped pairs,
then compute the primitive directed flip-orbits, and test whether the orbits **concentrate on the
moved cells and avoid the fixed ones**. This is on the right object — the isogeny graph, where the
primes actually live — rather than the geometric cage. Falsifier: orbits distributed
indifferently across fixed and moved cells.

**Boundary to hold when testing it:** "frustration point" currently has two distinct meanings in
this session — the icosahedral configuration's irrational dipole eigenvalue (§0(8)/(9), geometric
cage) and the AL-moved cells (isogeny graph). They are different objects; the hypothesis asserts
they correspond, and that assertion is what the test would examine.

---

## 7. CORRECTION to §5: it is not one wall. Door inventory, 2026-09-11

Tom: "we have many more lego blocks and routes to do." Correct, and §5's "two faces of one gap"
was too compressed. `grep -rhoE "^theorem (rh_of|riemann)[A-Za-z_0-9]*"` over
`RHClose/ ClassicalRH/ RiemannHypothesis/` returns **69 distinct RH door/endpoint theorems**.
They all funnel through `TheSwing.stability_iff_rh` / `vacuum_stability_implies_rh` to
`StabilityHypothesis`, and `stabilityHypothesis_iff_groundEnergy_nonneg` makes that
`groundEnergy x >= 0` for all `x > 1`. The doors are **different sufficient conditions for the same
positivity**, and their hypotheses are NOT equally hard. Four are materially weaker than §5 implied.

### (i) `rh_of_one_line_payment` — the best-matched door

```
OneLinePayment := ∀ x > 1, ∃ d, (∀ g, IsWindow x g → weilForm x g < 0 → ∃ t, g = t • d)
                              ∧ 0 ≤ weilForm x d
```
`stability_of_one_line_payment` is **PROVED** (pure quadratic homogeneity). Of its two halves:
- **the payment `0 ≤ weilForm x d`: DONE** — the pole term `= +-(sqrt2 M_0)^2`, kernel-checked (proof.md C3);
- **the one-relation law: MEASURED, not proved** — script 95 part C: `n_neg(A - P) = 1` at every
  `x in {3,4,5,6,8}`, with ghost/mirror-charge alignment `0.9955, 0.9987, 0.9987, 0.9994, 0.9991`.

**The named missing piece is not RH.** It is a rigorous per-window negative-eigenvalue count bound
`n_neg < 2` for the truncated symbol operator with symbol
`V(tau) = k(tau) + 2 sum_{n<=x} Lambda(n) n^{-1/2} cos(tau log n)` — i.e. a Szegő/Widom count
bound, with `V(0) ~ -0.99 < 0` giving a shallow 1D well, plus Simon 1976 (a shallow 1D well binds
exactly one state) and Sturm (the bound state of a symmetric well is nodeless, hence even).
proof.md already names this as "classical" and "what remains quantitative". **This is a
literature-shaped analysis target, not an equivalent-to-RH restatement.**

### (ii) `rh_of_eichlerApprox` — the Eichler relation is free for us

```
EichlerApprox f := ∃ n A d c, (∀k, c k ≠ 0) ∧ (∀ k i, 0 < d k i)
                  ∧ (∀ k, A k * diagonal (d k) = diagonal (d k) * (A k)ᵀ)
                  ∧ TendstoLocallyUniformly (fun k z => c k * (charpoly (A k)).eval z) f atTop
```
The file's own comment: the Eichler relation with positive weights "is exactly what `B_2(p)`
satisfies at every level." `charpoly_roots_real_of_eichler` is **proved**. So the matrices, the
weights, and the real-spectrum lemma are all in hand; **the only missing hypothesis is the locally
uniform convergence** of normalized `charpoly(B_2(p))` to `Xi_line` along a level tower. Related
assets: vertical equidistribution over levels proved with rates (Serre; Murty–Sinha), measured over
768 levels (25/26); Eichler mass measure `(p-1)/12`.

### (iii) `rh_of_kappa` — positivity at countably many rungs suffices

```
KappaNoncollapsing x₀ c := ∀ n : ℕ, 0 < groundEnergy (rung x₀ c n)
```
`stabilityHypothesis_of_kappa` is **proved**, using `groundEnergy_antitone` + `exists_rung_ge`. So
positivity is needed only at the rungs of **one geometric ladder** `x₀ c^n`, not at every real `x` —
the antitone lemma transports it. With `c = phi` this is the golden ladder. Measured so far: a
finite set `x in {3,4,5,6,8,10,13}`, all positive.

### (iv) `rh_of_norm_identity_exists` — a scalar statement, no operator

```
NormIdentityExists := ∀ x > 1, ∀ g, IsWindow x g → ∃ r : ℝ, weilForm x g = r ^ 2
```
Strictly weaker than `rh_of_norm_identity` (which needs `T : ℝ → (ℝ → ℝ) → H` into a seminormed
group, `H` and `T` both free parameters). Only "the Weil form's value is a square" is required —
no operator constructed.

### Where today's blocks do and do not fit — honestly

- §0(8) (`gap = 1/phi^3`, multiplicity 3) and §0(5)–(7) (the dipole) are statements about
  **polyhedra**. No map from them to `weilForm`, `groundEnergy`, or `Xi_line` exists. They give the
  registered wedge-map candidate a scale (§2) and nothing more. **They do not feed any door yet.**
- §0(2) (`zeta_{A_2}(s) = 2^{-s} * 6 * zeta(s) L(s, chi_{-3})`) is a statement about `zeta` itself,
  but the doors take windows/ground energy/`Xi_line` approximation, not Epstein zetas. Its role is
  the **Potter–Titchmarsh fence**: a constraint on which routes *can* work (`h = 1` or nowhere), not
  a door.
- `rh_of_goldenStepClosure` (`StepClosure phi`) is the one door whose *shape* matches §0(8)'s golden
  content; whether the `1/phi^3` defect is the step residual is unexamined and is **not** claimed.

### Ranking of the next move

1. **(i)** the Szegő/Widom `n_neg < 2` count bound — payment already proved, one-relation law
   measured at 5 windows, missing piece is classical analysis with named literature.
2. **(ii)** locally uniform convergence of normalized `charpoly(B_2(p))` to `Xi_line` — Eichler
   structure free, equidistribution already proved with rates.
3. **(iii)** positivity of `groundEnergy` at the rungs of a single golden ladder.

None of these is "equivalent to RH" in the way `WaveClose` Target 1 is. §5's verdict on `WaveClose`
stands exactly as written; §5's generalization to "one wall" is withdrawn.

---

## 8. CORRECTION to §7 — the inventory already existed, and it reclassifies my ranking

Tom: "there should be an inventory file already." There is:
**`16_riemann_hypothesis/lean_rh_final/CLOSE_RECONCILIATION_2026-09-02.md`** (167 lines, by hand,
every axiom list printed from built oleans). It supersedes `Canonical.lean` (07-09), the sorry column
of `FINAL_DEPENDENCY_MAP.json` (07-07) and the close table of `LIBRARY_MAP.md` (07-11), and states
that `PROOF_SKETCH.md` / `CORPUS_MAP.md` (07-07) are STALE. My own memory says to read it first; I
built §7 from a fresh grep instead. §7's *facts* (the door statements and hypothesis definitions) are
correct as quoted; its **ranking is withdrawn**, for the reason the inventory gives.

**The one fact that organizes everything (inventory §0), pure trio in the kernel:**
`TheSwing.stability_iff_rh : StabilityHypothesis ↔ RiemannHypothesis`, plus `towerLimit_iff_rh`,
`fourLegs_iff_rh`, and `TheSwing.the_price` — "the audit statement: all four names are one
statement." Consequence, in the inventory's words: "every 'close' in the tree is this equivalence
with RH plugged in under one of its names. ... There is no unconditional RH theorem in the tree, and
the tree itself proves why the named inputs are RH."

**Directly against §7's ranking**, the inventory's own doors list classifies as RH-strength:
`tower_limit_identity_2026` · **`StepClosure c`** · **`KappaLaw`** · `AtomicZeroSide` ·
`TransportHypothesis` · `EichlerSelbergHypothesis` · `LeeYangRepresentation` · `LineShift` · the
physics scaffolds. So §7(iii) (`rh_of_kappa`, "positivity at countably many rungs suffices") and the
golden-step door are **not** materially weaker — `the_price` is the kernel theorem that they are the
same statement. Ranking RH-strength doors against each other is exactly the price-theorem /
no-proximity-language error.

**Canonical close:** `RiemannHypothesis.Closed.riemann_hypothesis_closed_ours` (Closed.lean:147),
unconditional in type, print = trio + `tower_limit_identity_2026`, and the tree proves that axiom is
RH. **Canonical theorem** (the genuinely unconditional artifact): `TheSwing.stability_iff_rh` /
`the_price`.

### What actually moves the tree, per the inventory — and two rows have since fallen

Non-RH-strength open items as of 2026-09-02: `ThetaZerosLattice`, `KeyProposition` (one lemma),
Schwartz for `Phi`, the digamma band bound (`BandKernel` hδ/hS); plus inventory §3's four: the FKS
explicit-PNT-error program (8 sorries on one wall), the knife-converse construction (2 staged
sorries), the Hurwitz zeros-of-limits theorem + ζ-zero enumeration (Mathlib-absent), and **the
Eichler trace identity in window coordinates at the correct normalization (Sage-first)**.

**Checked today — two are now discharged:**
- `RHClose/ThetaZerosLattice.lean:1109 : theorem thetaZerosLattice_holds :
  ThetaLeeYang.ThetaZerosLattice` — proved, and carried in `RHClose/Gate.lean:150`'s
  `#print axioms` list.
- `RiemannHypothesis/PairCorrelationBessel.lean:1061 : theorem keyProposition_holds (κ : PCKernel) :
  KeyProposition κ` — proved **unconditionally**, via `tensor_bessel`; the `hBessel` hypothesis of
  `keyProposition_holds_of` is gone.

So the inventory is stale on two rows, in the good direction. It should be re-run.

### Where today's blocks could matter, per the inventory's own addendum

Inventory Addendum 2026-09-02 (late): "The physics route is the **PROGRAM for discharging the one
axiom** — a witness whose nonnegativity and convergence are both proved — and the price theorem does
not forbid it; it says the witness earns its keep by its construction. ... this addendum corrects the
framing that every route is 'RH renamed' as if nothing were to be built."

That route is `BrandtTowerWitness.rh_of_scaffolds_deep` (trio + `scaffold_stable_tower_law_deep`,
domain `x >= bathtubThreshold ~ 1.1925`) and `FiniteBornPositivity.rh_of_born_scaffold` (trio +
`scaffold_born_tower_transfer`), where **`bornWitness_nonneg` is already a theorem** — what is
missing is the **transfer**, not the positivity. That is the only place in the inventory where a
constructed geometric witness is the named missing piece rather than a renaming of RH, and it is
therefore the only place §0(8)'s wedge scale could earn anything. Not claimed — located.

---

## 9. THE SWING — `scaffold_born_tower_transfer` is FALSE as stated (receipts 16/307, 307b)

Target chosen by §8: the one axiom of `FiniteBornPositivity.rh_of_born_scaffold`, the only door in
the inventory where a **constructed** witness is the missing piece rather than a renaming of RH
(`bornWitness_nonneg` is already a theorem; only the transfer is open). Inventory §3 names this
item "the Eichler trace identity in window coordinates at the correct normalization (Sage-first)".

```
axiom scaffold_born_tower_transfer :
    ∀ x, bathtubThreshold ≤ x → ∀ g, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel,
        Tendsto (fun N => bornWitness (bl N) g) atTop (nhds (weilForm x g))
```
`bornWitness bl g = 2 Σ_i ĝ(θ_i)²`, `θ_i = arccos(t_i/(2√q))`, `q = bl.qp1 − 1 = 2`, `t_i` the
Hecke-2/Brandt spectrum. `weilForm x g = 2M₀² + (1/π)∫₀^∞ ĝ(τ)²k(τ)dτ − 2Σ_{n≤x}Λ(n)n^{−1/2}A_g(log n)`.
Windows: the standard mollifier bump on `[−L, L]`, `L = log(x)/2`. All `x` tested are in the deep
regime (`bathtubThreshold ≈ 1.1925`).

### The data (receipt 307)

| `x` | `weilForm` | pole `2M₀²` | arch | comb |
|---|---|---|---|---|
| 2 | **0.0033219973** | 0.35158068 | **−0.34825868** | 0 |
| 3 | 0.0037763375 | 0.88956381 | −0.83898651 | 0.046800955 |
| 5 | 0.0013843474 | 1.9353402 | −1.5984450 | 0.33551089 |
| 11 | **0.00020987922** | 4.4314750 | **−2.9929102** | 1.4383549 |

`weilForm` is positive at every window (consistent with Stability) and is **~1% of its own pole
term**: the archimedean term nearly cancels the pole. Meanwhile `bornWitness` ran
`4.99 … 137.58` across `p = 167, 197, 263, 349, 401, 499, 601, 701`, i.e. `1.5×10³` to `6.6×10⁵`
times `weilForm`.

### Two independent reasons the axiom fails — verified (receipt 307b)

**(1) Divergence.** `bornWitness/dim` is level-independent — vertical Sato–Tate. At `x = 2`:
`0.33277, 0.33128, 0.33152, 0.33160, 0.33065, 0.33103, 0.33107, 0.33073`, spread `0.0021` about
mean `0.33133` over eight levels. At `x = 11`: mean `2.3699`, spread `0.173`. So along any tower
with `dim → ∞`, `bornWitness → +∞`, never to the finite `weilForm`.

**(2) The floor — this kills bounded and constant towers too.** `bornWitness` is a sum of squares
containing the photon/Eisenstein term: the Eisenstein eigenvalue `t = 3` gives
`3/(2√2) = 1.0607 > 1`, which `Real.arccos` **clips to 0** (the definition is total, by design), so
that term is `2ĝ(0)²`. Hence for **every** `BrandtLevel`, `bornWitness(bl,g) ≥ 2ĝ(0)²`. Measured:

| `x` | `weilForm` | floor `2ĝ(0)²` | floor / weilForm | `floor ≤ weilForm`? |
|---|---|---|---|---|
| 2 | 0.0033219973 | 0.34991595 | **105.33** | **False** |
| 11 | 0.00020987922 | 4.1876776 | **19952.8** | **False** |

No tower of any kind — growing, bounded or constant — can converge to `weilForm`.

### My own two error routes, both closed

- **τ-truncation.** `k(τ) < 0` for `τ ≲ 6.3` and `~log(τ/2) > 0` after, so truncating discards
  positive mass and would *understate* `weilForm`. Swept `TAUMAX = 60, 120, 300, 1000, 3000`:
  `weilForm` stabilises to 11 digits by 300 (`x=2`: 0.0033219973; `x=11`: 0.00020987922),
  successive changes `4×10⁻⁷ → 10⁻¹⁰ → 10⁻¹²`. Not truncation.
- **Implementation consistency.** `ĝ(0) ≤ M₀` holds as it must (`0.34992 < 0.35158` at `x=2`;
  `4.1877 < 4.4315` at `x=11`), since `∫g e^{−w/2} = ∫g cosh(w/2) ≥ ∫g` for even `g`. The photon
  term is correctly *below* the pole term; the overshoot is not a sign or scale slip.
- Scale: `q = 2` confirmed against the tree's own `S2_167_satake_faithful`, which writes
  `satakeAngle 2` explicitly; the spectra show `max eig = 3` at all eight levels, as required.

### The diagnosis — the missing place is ∞

`weilForm` is small because the **archimedean** term nearly cancels the pole. `bornWitness` sums
only over the **finite** place's Satake angles. A sum of squares has no mechanism for cancellation —
it is bounded below by any one of its terms. The Born route bought its positivity
(`bornWitness_nonneg`, a genuine theorem) precisely by discarding the signed object; `Q5`, the
witness of `scaffold_stable_tower_law_deep`, is an *indefinite* prime/window trace and **can**
cancel, so **this negative does not touch `rh_of_scaffolds_deep`** — it is specific to the
sum-of-squares variant. The docstring's claim that the Born form is "strictly sharper" is correct
about its axiom's logical content and wrong about its realisability: the sharpening removed the term
that makes `weilForm` small.

What a working witness must therefore carry: the archimedean tower alongside the finite Satake
angles — `proof.md` 2026-07-02 already has its shape, the Matsubara modes at `s_m = 2m + ½` (the
trivial zeros' distances from the line), each mode a host–ghost pair, "per-mode anomaly pairing
renders the ∞-place finite: brackets ~ m^{−2} only when paired". That pairing is the cancellation
`bornWitness` lacks.

### Tier and scope

**[Computation-grade, and a registered negative against a named axiom.]** The refutation is at
explicit windows (mollifier bumps at `x = 2, 3, 5, 11`) with stabilised quadrature, not a proof that
no window works — but the floor argument `bornWitness ≥ 2ĝ(0)²` is **exact and level-generic**, so
the axiom fails at every window where `2ĝ(0)² > weilForm x g`, which is every window measured, by
two to four orders of magnitude. The Lean axiom should be marked accordingly; `rh_of_born_scaffold`
is not a live route in its present form.

**Today's geometric blocks (§0(5)–(9)) contributed nothing to this swing**, and that is recorded
plainly: the result came from the window/Satake computation, not from the dipole or the `1/φ³` gap.
What the swing did produce is a closed door and a named requirement for the next witness.

---

## 10. The archimedean Matsubara tower: identity CONFIRMED, termwise positivity DEAD (receipt 16/308)

Following §9's diagnosis (the Born witness omits the infinite place; a sum of squares cannot
cancel), the next object is `proof.md` 2026-07-02's claimed exact rewriting of the archimedean term:

    Arch(g) = (-gamma - log pi)|g|^2 + sum_{m>=0} [ |g|^2/(m+1) - 2 LA(2m+1/2) ],
    LA(s) = int_0^{2L} e^{-su} A(u) du,   A = autocorr,   |g|^2 = A(0) = int g^2.

### (a) The identity holds — **[Computation-grade, verified independently this session]**

Partial sums against the direct quadrature (`TAUMAX = 300`, stabilised per 307b):

| `x` | Arch direct | Matsubara `M=400` | diff | diff at `M=50 / 100 / 200` |
|---|---|---|---|---|
| 3 | −0.838986 | −0.837978 | 0.001008 | 0.00781 / 0.00398 / 0.00201 |
| 5 | −1.5984450 | −1.5969646 | 0.001480 | 0.01165 / 0.00588 / 0.00295 |
| 11 | −2.9929102 | −2.9907022 | 0.002208 | 0.01751 / 0.00880 / 0.00441 |

The difference halves exactly per doubling of `M` — `O(1/M)` tail — and `|g|^2` computed two ways
(`A(0)` and `∫g²`) agrees to 12 digits. The claim is confirmed.

### (b) The brackets decay as `m^{-2}` — the pairing claim is right

`m² b_m` converges to a constant: at `x = 5`, `−0.4824, −0.5381, −0.5832, −0.5884, −0.5910,
−0.5923` for `m = 5, 10, 50, 100, 200, 399`; at `x = 11`, `−0.8686 … −0.8843`. So proof.md's
"brackets ~ `m^{−2}` only when paired" is verified: the host–ghost pairing **does** render the
∞-place finite.

### (c) But the pairing gives finiteness, NOT positivity — **registered negative**

The hoped route was: if every bracket `b_m >= 0`, then `weilForm >= R` with
`R := 2M_0^2 + (-gamma - log pi)|g|^2 - 2 primeComb`, a finite statement with no tower.

**The brackets are negative.** Negative count among `m < 400`: **399/400 at `x = 5`** (only `m = 0`
positive, and only by `5.9e-5`), **400/400 at `x = 11`**. The route is dead.

### (d) Worse for any fixed sign assignment: R and the tower SWAP SIGN with the window

| `x` | pole `2M₀²` | `(-γ-logπ)\|g\|²` | `-2·comb` | residual `R` | bracket tower | weilForm |
|---|---|---|---|---|---|---|
| 3 | +0.889564 | −0.930156 | −0.046801 | **−0.087393** | **+0.092177** | 0.0037764 |
| 5 | +1.935340 | −1.362653 | −0.335511 | **+0.237176** | **−0.234311** | 0.0013843 |
| 11 | +4.431475 | −2.030212 | −1.438355 | **+0.962908** | **−0.960490** | 0.00020988 |

`R + tower` reproduces `weilForm` to within exactly the `M = 400` truncation error (0.001008,
0.001480, 0.002208 — the same numbers as (a)), so the split is correct. But **`R` is negative at
`x = 3` and positive at `x = 5, 11`, while the tower does the reverse**: neither piece can be "the
positive part" of a decomposition valid across windows.

### The synthesis — two sum-of-squares attempts, one obstruction, now measured twice

`weilForm` is the residue of a four-term cancellation in which every term is `O(1)` and the residue
is `O(10^{-3})`: at `x = 5`, `+1.9353 − 1.3627 − 0.2343 − 0.3355 = 0.0029`. Both attempts to make
it manifestly positive fail the same way:

* §9, the **Born witness**: bounded below by its photon term `2ĝ(0)²`, which overshoots `weilForm`
  by `105×` to `19953×`.
* §10, the **Matsubara brackets**: individually negative, and the two halves of the split swap sign
  with the window.

A sum of squares cannot produce a near-cancellation; that is now a measured structural fact, not a
suspicion. It is exactly `proof.md`'s own Theorem-2 reading (2026-07-02): the explicit-formula well
is **critically coupled**, its single bound state sits at zero energy in the limit, and "margin → 0
because critical coupling is an equality." The data confirms the critical-coupling picture and
disconfirms every manifest-positivity picture tried so far. Any working witness must control the
cancellation, not decompose it into signed pieces.

**Tier:** (a), (b) computation-grade, verified. (c), (d) registered negatives, exact in the sense
that the bracket signs and the `R`/tower signs are measured at stabilised precision far above the
differences involved. Nothing here is claimed about windows other than the mollifier bumps at
`x = 2, 3, 5, 11`.

---

## 11. CORRECTIONS, and where Tom's thread actually stands (2026-09-11, late)

**(i) Receipt 309's negative eigenvalue is RETRACTED — it was my quadrature.** The tau-grid
weights came from `np.gradient`, giving the tau = 0 node full instead of half weight; since
`k(0) = -5.372`, that dragged the `K` block negative. Receipt 309c, with Simpson weights:
Parseval rel err `8.2e-4 -> 1.6e-10`, and `n_neg(A) 1 -> 0`, `lam_min(A) -4.8e-3 -> +6.45e-4`.
weilForm is positive-definite on the window basis, as RH requires. Tail beyond `tau = 100` is
`1.4e-6`, beyond `400` is `3.7e-12` — truncation was never involved. **Receipt 309 must not be
cited; use 309c/309d.**

**(ii) What survives, with validated quadrature (309d, Parseval `1.6e-10` to `8.8e-10`).** For
`A0 = K - 2P` (the form with the rank-one pole removed), the lowest eigenvector `d` satisfies

    |cos(d, m)| = 0.99964, 0.99974, 0.99996, 0.9999998, 1.0000000, 1.0000000
                  at x = 2, 3, 5, 11, 21, 41

where `m` is the pole/mirror leg. **The form's negative direction IS the involution's mode**, to
seven digits, sharpening with the window — the same phenomenon script 95 reported
(0.9955 … 0.9991 at `x ∈ {3,4,5,6,8}`) from an unrelated code path. The payment `2(d.m)^2` covers
`d'A0d` at every window measured. `n_neg(A0)` grows past 1 for `x >= 5`, but exactly where the
comb block starts to matter and my `P` uses linear `np.interp` — **not reported as real**; a
correct `P` block needs a smooth shifted-window quadrature.

**(iii) CORRECTION to §9/§10's claim that the spiral's pitch is an input.** Ch4 §4.5.1, read now:
the Elser–Sloane projection is `R^8 = H_4 + phi H_4` — the perpendicular block is scaled by `phi`
by construction — and §4.5.2c records "the 3D inflation ratio is EXACTLY `phi`", verified on all
240 `E_8` roots (`sage/35_quasicrystal_shell_projection.sage`), with Shell 2 the golden inflation
of Shell 1. So **`phi` is derived**, as the quasicrystal inflation ratio; *[theorem]* for the
polyhedral geometry. My §9/§10 flag was too strong and is withdrawn.

What receipt `07/51` actually assumes is narrower: the **angular calibration** — that one full
`360` degree turn about `[111]` equals one inflation step. That is the remaining link, and it is
exactly colour-shaped: three `{110}` Miller planes in the `[111]` zone at `120` degrees apart, so
one turn = three crossings, and `phi` per turn <=> `phi^{1/3}` per crossing. Receipt 211 proves the
dipole multiplicity is **exactly 3** with node set the six oriented normals, so the "three
crossings per turn" is the dipole's own multiplicity, not a choice.

**(iv) Sections of Ch4 that already carry Tom's thread, for the next session:** §4.5.2d "Two-shell
states, the `[111]` Bloch direction, and entropy" (his axis); §4.5.6 "The Boyle–Turok CPT-symmetric
program — the Atkin–Lehner involution as the black mirror" (his involution; a known `kappa`
conflation there is still flagged for fixing); §4.5.1's own open problem, whether the `b = 7`
Galois multiplier `m -> 7m mod 30` that swaps the two 600-cells is *causal* for `alpha = 144 - 7`
or coincidence — untested, and it is the same `7 = phi^4 + phi^-4` that receipt 212's frustration
gap is built from.

**Drift note (Tom, 2026-09-11): three of receipts 309/309b/309c were me debugging my own
quadrature, not work on the discovery.** Recorded so the next session does not mistake them for
results. The discovery's live edge is (iii) — the angular calibration — and Tom's own untested
resonance/embedding hypothesis in §6.

---

## 12. The Fano plane IS the cell's central decomposition — proved; the spin involution is NOT a collineation (receipt 04/213)

Tom: "if the Fano plane is the central Kerr involution and then hexagonal, can we prove".

**(a)(b) PROVED, theorem-grade, finite and exact.** In `PG(2,2)`: 7 points, 7 lines, 3 points per
line, 3 lines per point. And **for every one of the 7 points `P`, the 3 lines through `P` partition
the remaining 6 points into 3 disjoint pairs** — verified at all 7 choices of `P`, no exceptions.
So `PG(2,2)` carries the decomposition

        7 = 1 + 2 + 2 + 2

which is exactly the 8D Myers–Perry cell's spatial split (Ch4:325–330): `SO(7)` has rank 3, giving
**three mutually orthogonal spin planes plus one leftover spatial line**. The identification is
then forced, slot for slot:

| Fano | cell |
|---|---|
| the central point `P` | the leftover spatial line (`[111]`) |
| the 3 lines through `P` | the 3 spin planes = the 3 `{110}` Miller planes in the `[111]` zone |
| the 6 remaining points, paired by those lines | the six oriented reciprocal normals (receipts 197/209/210/211), in 3 antipodal pairs |

The pairing **agrees** with receipt 210(b)'s measured structure: 3 antipodal pairs among the six.
*[Theorem]* for the Fano combinatorics; *[identification]* for the slot-by-slot reading.

**(c) `Aut(PG(2,2)) = PSL(3,2)` has order 168 = 167 + 1** — the framework's degree-168 cover.
Element orders `{1:1, 2:21, 3:56, 4:42, 7:48}`; cycle types on the 7 points: `(7)` x48,
`(4,2,1)` x42, `(3,3,1)` x56, `(2,2,1,1,1)` x21, identity.

**(d) All 21 involutions of `PSL(3,2)` have cycle type `(2,2,1,1,1)` — they fix 3 points and swap
4.** That is the elation structure of a projective plane in characteristic 2: centre on axis, axis
fixed pointwise. There are 21 of them, one per incident (point, line) flag.

**(e) THE NEGATIVE, and it is the informative half.** The involution Tom's picture needs — fix the
centre, swap the two points on each of the 3 lines through it, cycle type `(2,2,2,1)` — is
**absent from `PSL(3,2)`** (the type does not occur at all) and is **not a collineation for any
`P`** (checked at all 7). This is precisely the antipodal map `p -> -p` of receipt 211: free on the
six normals, 3 pairs, no fixed point.

**What that means, and it is exactly Tom's own earlier remark.** The Fano plane sees the **three
unoriented** planes and their incidence; it cannot represent the **orientation** of them. The
orientation double cover — the 2:1 that takes 3 unoriented Miller planes to 6 oriented normals,
i.e. "the tetrahedra are half spin axis" — is the one structure `PG(2,2)` does not carry. So:

> The Fano plane gives the cell's central decomposition and its colour incidence. Spin is the
> involution the Fano plane cannot see.

Receipt 211 already separated the two involutions on the six: the `(111)` reflection fixes **all
six** (and is the one whose fixed set is the hexagon), while the antipodal map fixes **none** and
pairs them into the three planes. (d)/(e) now say the second is outside `Aut(PG(2,2))` while the
first has no 7-point representation at all — the Fano plane is the quotient, not the cover.

**Tier:** (a)–(e) all theorem-grade finite verifications (exact combinatorics over `GF(2)`, full
enumeration of a group of order 168). The physics slot-matching in the table is
*[identification]*.

---

## 13. CORRECTION from reading Ch4 §4.6.2–§4.6.3 in full (2026-09-11; Tom: "you haven't read the thesis on how gravity and Ricci flow on the photon Einstein mode")

**(i) §1's registered negative "the rate of the involution is energy is not established" is WITHDRAWN.
It is established, in §4.6.3, and I was comparing the wrong object.** §4.6.3, verbatim:

> "**Energy = the cells flipping.** Each `±1` jitterbug flip is one quantum of action; the maximum
> flip rate is the Eisenstein eigenvalue `C = 3` (the lattice light-speed). This is developed
> formally in Chapter 5 §5.5.4 via the Hamiltonian `H = 3I − B_2`."

So the flip IS the jitterbug's `±1` involution, the flip RATE is energy, the ceiling is the
Eisenstein eigenvalue 3, and the Hamiltonian is `3I − B_2`. Receipt 210 compared Ollivier `kappa`
(a curvature per step on a geometric cage) against `log 3` — not the same object as a flip rate
against the spectral ceiling 3. The §1 negative was about my comparison, not about the physics.

**(ii) §4.6.2: `[111]` carries FOUR readings and they are one axis.** bulk golden chiral spin axis
= ABC stacking axis = oriented time axis = gravity compression axis — and reading 4: **`[111]` is
the Eisenstein `λ = 3` eigenvector of `B_2(167)`, simultaneously the common Hecke eigenvector, the
Perron–Frobenius top eigenvector, and the Kuramoto synchronisation vector. The photon mode.** So
the axis receipt 211's dipole is taken along is the axis that *is* photon, gravity and time.

Note the two distinct objects, kept apart: the **photon** is the *uniform* mode (`B·1 = 3·1`; on
the cuboctahedral shell graph the constant mode at `λ = 4 =` degree, receipt 211b), while receipt
211's `[111]` **dipole** is the first *odd* mode, `λ = 2`, whose node set is the six plaquettes.
Photon = even/uniform; dipole = odd, nodal on the hexagon.

**(iii) §4.6.3's `6π` colour braid is built on FANO COLOUR LINES — which is receipt 213's theorem.**
§4.6.3: "the three colours cycle chirally around `[111]` (the ABC stacking), **each Fano colour line
carrying phase `2π`**, so a full traversal of all three is a `6π` braid." Receipt 213 proves the
combinatorial skeleton of exactly that: in `PG(2,2)` the **3 lines through any point partition the
other 6 into 3 pairs** — 3 colour lines through the `[111]` point, six plaquettes paired by them.

**(iv) The braid table's rows ARE the jitterbug stages receipts 210–212 computed.** §4.6.3's table:

| braid condition | cell state | particle |
|---|---|---|
| balanced (`Σφ ≡ 0`) | **cuboctahedron** (sprung) | **photon** (`λ=3` uniform) |
| 1-colour deficit (`−2π/3`) | **golden phase** | **lepton** (point defect, `Z_6 = Z_3 × Z_2`) |
| 2-colour deficit | jitterbug-twisted | quark (confined) |
| full collapse | **octahedron → point** | black-hole singularity |

Receipt 212 measured the dipole eigenvalue at precisely those stages: `2` at the cuboctahedron
(photon row), `sqrt5` at the golden phase (lepton row), `0` through the squeeze interior and `−2`
at the octahedron (collapse row). **Therefore the frustration gap of §0(8),
`sqrt5 − 2 = 1/phi^3`, is the photon → lepton gap in the dipole spectrum** — the exact defect
between the balanced braid and the one-colour-deficient one. *[identification]*, resting on
theorem-grade numbers on both sides.

**(v) The 13-cell cluster is receipt 211's object.** §4.6.3: above threshold `V_c = (q−1)/sqrt q =
1/sqrt2` at `q = 2`, matter is "localized on the defect + its 12 kissing neighbours (a 13-cell
cluster, `N_+ = 13`)". Receipt 211's graph is exactly centre + 12 kissing neighbours.

**(vi) Spin-½ — two independent routes agreeing.** §4.6.3 derives it from the `4π` double cover
(Williamson's toroidal electron; the central-`Z` of `B_3` over `PSL(2,Z)`, Ch7 §7.2.9; the `sqrt q`
metaplectic cover, Ch11). Receipt 213 independently shows the orientation double cover is
**outside** `Aut(PG(2,2))` — cycle type `(2,2,2,1)` absent from `PSL(3,2)`. Same conclusion from
an unrelated direction: the spin cover is not internal to the colour incidence.

**(vii) §4.6.3 names the live target, and receipt 212 supplies a candidate for it.** The subsection
"Photon–lepton braid: a priority follow-up" is marked **open** (2026-09-08): "whether the
colour-labelled strand motion can close while a colour-independent twist or closure defect remains,
**carrying the lepton's trapped energy**… Status: open; return to this mechanism before promoting
the photon–lepton identification." Receipt 212's `1/phi^3` is a candidate quantity for that trapped
residue, at the photon→lepton step, with `7 = phi^4 + phi^-4` kernel-proved and the `2π/143` deficit
of §4.3.4 as the existing alternative. Not claimed equal — named as the test.

**Still unread, owed:** Ch4 §4.6.6 (Ricci flow on `B_2(167)` — gravity, EM, entropy, the arrow;
9728–9941) and §4.6.7 (structural consequences; 9942–10569), Ch11 §11.6 (emergent relativity), and
`OPENAI_NAVIER_STOKES_THESIS_RELATION_2026-09-08.md` beyond the two fragments quoted in §0.
