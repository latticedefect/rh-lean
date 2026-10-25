# One finite object, read inside the CPT-symmetric programme — for Neil Turok, Latham Boyle, Franz Herzog, Sam Bateman and Maegan Anderson

## What this is

Thank you for looking at the two signs in 2026c; nothing below depends on them.

Neil, you said not to hesitate to share the rest of what I've been doing, so I spent the long weekend sweeping
through my thesis and pulling together the parts that connect to your programme. Along the way, I followed those
connections into Sean Hartnoll's work, and a little of Nima Arkani-Hamed's. This note sets out where I think the
work meets, what I could check, and what remains a question.

I've included Latham Boyle because I leaned heavily on his quasicrystal work early on. Latham, our earlier
correspondence is included separately; your work was one of my starting points, while I've only recently dug
into Neil's in depth.

It's not perfect. I got it done over the weekend, but I haven't re-checked everything end to end. I run my own
business, and there is a limit to how much more time I can take away from it and the people who work for me.
The chemical-potential work is the newest part; it developed as I followed these connections further during the sweep.

I begin in §0 with my reading of the chain across your fifteen papers, then set out the connections to my own work.
Throughout, I distinguish theorems **[T]**, computations **[C]**, and interpretations **[I]**, with unfinished work
marked **[open]**. §9 collects the limitations and open questions; the accompanying notebooks provide the calculations.

Mostly, I'd like to know where it breaks. An error or a missing step that is obvious to you would be especially
useful to hear. I've tried to make individual claims traceable so you can examine whichever connection interests you.

I also use AI, with mixed results. It can help with calculations and exposition, but I have caught elementary
errors and summaries that lose essential distinctions. I am a former scientist, but not a trained physicist,
and may miss conventions or checks that would be routine to you. I want to be explicit about those limitations.

The underlying hypothesis has remained fairly stable through the checks and revisions, with one substantial
change. In Q1/Q2 I proposed that Kerr–Newman black holes self-assembled into the quasicrystal that creates our
dimensions. Here I take a higher-dimensional view: I could not establish the earlier picture, and the mathematics
pointed toward this one as a more tractable route to quantum mechanics. The earlier possibility remains in the
back of my mind.

## The claim

Your programme has several parts, each proved separately: a CPT-symmetric universe pair, a four-derivative scalar
quantised on a Krein space, a Ward identity that protects a perfect square, a gravitational entropy, and a count of
thirty-six scalars against forty-eight fermions.

I have one object. It is a 15 by 15 matrix of integers, `B₂(167)`. It counts the degree-2 isogenies between the
fifteen supersingular elliptic curves in characteristic 167. It is a standard object in number theory and one line
of Sage returns it. The only thing chosen about it is the level 167, and §5 is where I argue that choice.

The claim of this note is that five of your structures are five readings of one identity on that matrix.

The identity is the row sum. Every one of the fifteen curves has exactly three degree-2 isogenies, so `B·1 = 3·1`.
That one fact does five things at once.

It puts an eigenvalue at exactly 3 and protects it. That mode is the photon, and it is massless because of an
identity, not because of a cancellation. This is your Ward identity on a finite space (§2).

It makes `B/3` a stochastic matrix, so probability is conserved. Unitarity in the natural metric turns that into the
Born rule. On this object your Ward identity and your Born rule are not two results. They are one (§2c).

The metric that makes the Born rule positive has signature `(8, 7)`. That is your Krein space, with your ghost
parity realised as `sign(S)` (§2).

The same row sum makes the walk reversible, and its relative entropy then decreases by an exact identity. That is
the arrow your gravitational entropy describes (§7).

The two modes left over form one quadratic, `T² + T − 1`, whose roots are the golden ratio. That two-dimensional
sector is the only part of the object your sheet swap moves, and it is where the lepton masses live (§2, §2d).

Everything after §2 is either a check on one of those five, or a place where one of your objects and one of ours
turn out to be the same object. The sharpest of those is §4c: your two special cosmologies and the two corners of
Hartnoll's BKL billiard are the same two points, for the same reason.

## Reading path

Everything here is self-contained, with the notebooks attached. Nothing requires the repository, which is open to
you if you want what sits behind a receipt. Each item names its tier and its notebook.

**On your objects.**
1. The three-loop Ward identity checked in exact arithmetic. With the two sign corrections applied it holds, and the
   corrected constants leave the RG trajectory unchanged (§7b; attachment 1) **[C]**.
2. The two-sheeted scale factor as an elliptic curve. In your parameter `x = (3κ)²/(λr)` the j-invariant is
   `256(x − 3)³/(x − 4)`. The flat case is the lemniscatic curve, with `C` and `D` its periods, and the pole is your
   Einstein-static boundary (§4; notebooks 02, 03) **[T, C]**.
3. Uniqueness of the `E₈ → H₄` fold. Of the 35 commuting pairings of the simple reflections, one satisfies the `H₄`
   relations, and it is the pairing in Latham's Fig. 4. His Lehmer number and his App. B polynomial follow from the
   `T_{2,3,7}` Cartan matrix (§6; notebook 04) **[T]**.
4. Your `(12, 48, 36, 0)` recomputed from the coefficients as printed (§3; notebook 01) **[C]**.
5. The double-copy literature set against your §5 sentence and your Galileon question. The `(DF)² ⊗ YM` construction
   of conformal gravity, the Yang–Mills origin of gravitational symmetries, and the Galileon double copy are not
   cited in the fifteen papers (§7b) **[T for the literature; the application is a question]**.

**The finite object.**
6. The operator and its two involutions, the sheet swap `U` and the ghost parity `J`, with the two-way table showing
   they are independent (§2; notebook 05) **[C]**.
7. The five-structure map over the `φ⁴` field, Ward identity, Born rule, Krein space and entropy, and the three
   statements it supports: one law, one angle, one condition (§2c) **[T/C parts; I for the map]**.
8. The other Hecke operators. Every `T_q` is a polynomial in `T₂`, and the four-force table recomputed (§2b;
   notebook 08) **[C]**.
9. Where your 36 and 48 sit on our side, and your beta functions as the heat-kernel expansion our spectral action
   also carries (§3) **[C for the counts; I for the equations]**.

**The level, and what is under it.**
10. Your two CM cosmologies land on the two special cells. 167 is the smallest prime at which all your rational CM
    cosmologies are cells, by Deuring's theorem (§4, §5; notebooks 03, 06) **[C]**.
11. The tower: what carries across seven levels and what does not, Ogg's primes, and the ladder with its inputs
    stated (§5; notebooks 05, 06, 07) **[C, with readings marked]**.
12. `E₈` under the fold: the branching staircase, your 48 on the roots, Farnsworth–Boyle's `G₂`, and the PSLQ
    independence of `λ₀` and `φ` (§6b) **[T, C]**.
13. Loops, worked from your three backwards into ours, with the ladder's inputs printed (§7b)
    **[C, I, open; each marked]**.
14. What the operator computes — the gauge group, α in three layers with every input printed, the Lagrangian at the
    level of structure, and the spectrum with its inputs — is ours rather than a connection to your work, so it is
    left in the working document and only pointed to here (§8b; notebooks 26–31). The digit scheme is named there as
    the least-derived input, and every hadron backbone is the nearest integer to the measured `m/m_e`.
15. The cascade: the cell at 8, 16, 24 against Latham's `II_{8k+1,1}`. The lattice facts are theorems and the
    stacking is our reading (§5b; notebook 25).
16. The bang: your mirror through `a = 0` against our floor before it. Seven negative-Krein modes that never
    condense, the Deligne curvature cap, and the Galois swap of the golden pair (§4b; notebook 35)
    **[T, C, I; marked]**.
17. IR against UV: two rates on one graph, the geometric one faster at every level of the tower, and Bekenstein as a
    Boltzmann count (§7c; notebooks 32–34) **[T for the bounds; C; I for the readings]**.
18. Two of your cosmological predictions against ours. The neutrino sum, where we agree, and the tensor-to-scalar
    ratio, where we disagree at the current bound. Also the fold's split of the `E₈` exponents as the splitting of
    primes in `ℚ(√5)` (§8b, §6b; notebook 36) **[prediction; T]**.

**The seam.**
19. Your cosmologies and Hartnoll's billiard on one curve. Every real-parameter member of your family lies on the
    walls of his billiard; your flat universe has two `j`-invariants, `0` from space and `1728` from time, the two
    corners; his BKL wavefunctions vanish on all of yours; at 167 the corners are the two cells the flow sheds, with
    your `D = −7` universe, and on all 76 prime levels below 400 the flow sheds only sheet-swap-invariant sets of CM
    cells; your free boundary and his Dirichlet wall hold on the same cells; the rows of our `α` digit system are the
    characters of your two corners (§4c, §8b); the golden surface's Heegner points are rungs of our lepton ladder
    (§2); and where the seam does *not* reach — the flow is not Hartnoll's RG, and the BKL energies on the cover are
    a different spectral problem from ours — is stated (§4c, question 33) (§4c; notebooks 80–111) **[T, C; readings
    marked]**. The quaternionic rung of the Hartnoll ladder is golden (§5b; notebooks 84, 90) **[T, C]**.
20. Your CM universes are the zeros of the weight-`3/2` form whose units are our leptons' rational points: the golden
    surface has rank two, its Heegner points are `φ^k`, `√5` or `2` times one point, those multipliers are the
    coefficients of the Kohnen lift of the golden newform, and that form vanishes at every discriminant inert at 167 —
    every cell of our vacuum (§2d; notebooks 97, 103–105, 109–111) **[T (Kolyvagin–Logachev, Gross–Zagier–Zhang,
    Gross–Kohnen–Zagier, Kohnen); C for every number]**.

21. Hartnoll–Yang's charged-fermion index, evaluated on one level's modes at the prime 2, is our lepton determinant; the
    hopping law is their era map's least-expanding fixed point and the Born-rule step is the weight-two automorphy identity; what
    is exact at every place is kept apart from what a global statement would need; the Borcherds divisors at our level are your
    universes (§2d Links 16–19; notebooks 140–146) **[T, C; readings marked]**.

**The rest:** the Ward-identity candidate (§7), the growth edges (§8), the honest status in our own words (§9), and
thirty-eight questions (§10).

---

## 0. Your programme, as I read it

Take the observed early universe at face value — flat, radiation-dominated, `a ∝ τ` — and continue it analytically
through the bang. The extended spacetime acquires the isometry `τ → −τ`; the universe after the bang is the CPT
image of the universe before it, a universe/anti-universe pair emerging from nothing (2018; Annals 2022). Demanding
that fields respect this structure fixes their boundary conditions at the bang: reflecting for scalars and higher
spin, Dirac-type for fermions because the bang's normal is timelike (2021; 2022b). The same analyticity gives the
whole scale factor as an elliptic function on a torus, `a = α sn(βη, m)`, whose imaginary period is a temperature
and whose Euclidean action is a gravitational entropy `S_g ∼ S_r S_Λ^{1/4}` favouring flat, homogeneous, isotropic
universes with small positive Λ (2022a; 2022c). Conformal symmetry at the bang needs Weyl-invariant matter; thirty-six
dimension-zero scalars cancel the vacuum energy and both Weyl anomalies exactly when there are forty-eight Weyl
fermions — three generations with right-handed neutrinos and no fundamental Higgs — the nullspace ray
`(n₁ : n_{1/2} : n₀ : n'₀) = (1 : 4 : 0 : 3)` (2021b); the same counting makes every gravitational beta function vanish
at a UV fixed point, `(12, 48, 36, 0)`, with `G > 0` in the IR provided the Wick rotation is the conformal one (2025).
The dimension-zero field's vacuum has a `1/4k³` spectrum which, through the trace anomaly, seeds adiabatic scalar
perturbations with `n_s − 1 = −7α₃/π` (2023). The four-derivative scalar is quantised on a Krein space; positivity
of tree probabilities follows from a hidden ghost parity κ, which in an O(1,1) host is charge conjugation `Ω ↔ Υ`
(2026b); its renormalisation to three loops shows the perfect-square form protected by the diffeomorphism Ward
identity of the conformally flat limit of quadratic gravity, `Z_σ = Z₁ = Z₂` (2026c). The bang's boundary conditions
follow from an action principle with the singularity as a free boundary, `Kⁱ_j μ_t → 0`, which excludes Kasner/BKL,
admits conformally regular FLRW, and is compatible with the black mirror — a CPT-glued pair of exteriors with no
interior (2024; 2026a). On Latham's side: Lorentzian quasicrystals from `II₉,₁ = E₁₀`, whose Coxeter element is a
discrete boost plus irrational rotations with Lehmer's number as the Salem eigenvalue (2026d); and Kähler–Dirac
fermions on two sheets related by `i ↔ −i`, paired by a KD-Majorana condition that makes the bang a CPT mirror (2025b).



That chain is what this note is framed inside. What follows is a finite object on which five of its structures — the
four-derivative `φ⁴` field, the Ward identity, the Born rule, the Krein space, and the gravitational entropy — are
five readings of one identity (§2c), with the CPT mirror and the dimension-zero count riding on it, and with the
arithmetic keeping them apart where they must be kept apart; then, in §4c, the point on one moduli curve where your programme and Hartnoll's meet, which is the sharpest thing in the note; then the cell that carries your programme, Hartnoll's and Arkani-Hamed's on one object (§4d); then what your mechanisms would add to ours.

---

---

## 1. Where we start — the physical substrate

I owe you the honest sentence first, in our own words: *the amplitude results, the zero
extremal Hawking temperature, and the attractor arithmetic are published theorems; that the vacuum is a crystal of
extremal Kerr primons is our physical hypothesis, multiply motivated but not derived from a deeper theory. We do not
claim to have proven that nature must be this crystal; we claim the narrower, defensible statement that the unique
amplitude-consistent, thermally stable, attractor-forced spinning object at our spins is extremal Kerr, and we read
the vacuum as a lattice of them.*

*One line back to the amplitude side, from the seam (notebook 112)* **[C for the integers; I for the reading]**. The
cell's finite spin `S = 3` gives Arkani-Hamed–Huang–O'Connell's exponentiation base `2S = 6` and Gaussian scale
`4S = 12`; on the modular curve of §4c those are the orders of the isotropic corner's rotation, of its full stabiliser,
and of the abelianised modular group whose characters are our `α` digit rows (§8b). The three integers the amplitude
needs are three group orders at the corner that is your flat universe's spatial shape.

**The zeta function is a cosmological partition function.** The Ihara zeta of the level-167 supersingular
isogeny graph factors as `(1 − u)(1 − qu) · ∏_f (1 − a_f(q)u + qu²)` over the fourteen weight-2 newforms —
i.e. the Eisenstein factor times the **local Euler factor at the single prime `p = q`** of each `L(f, s)`, with
`u = q^{−s}`; the global `L(f, s)` is the product over *all* primes, which the module supplies through `T_p`
(verified at fourteen frequencies, notebook `68`) but which the zeta at one frequency does not assemble (Bass–Hashimoto; Eichler; Jacquet–Langlands),
— and that local factor is exactly the one in the Hartnoll–Yang conformal primon gas, the object they reach
top-down from the BKL billiard at the end of time (Hartnoll–Yang 2025, arXiv:2502.02661). Under `v = √q · u`
their `(1 − c_p p^{−s} + p^{−2s})` and our `(1 − a_f(q)u + qu²)` are the same polynomial, with `c = a/√q` **[C]**.
**The match is of the factor, not of the forms, and the difference runs our way.** Their waveforms are *Maass*
forms of `SL(2,ℤ)` — weight zero, non-holomorphic, and in their own words the coefficients "are not (generically)
integer or rational numbers", with the angles "believed to be essentially random"; and to obtain `|c_p| ≤ 2` they
must **assume the Ramanujan conjecture** (their eq. 12, stated as an assumption). Ours are weight-2 *holomorphic*
newforms at level 167 whose coefficients are exact algebraic integers in `ℚ(√5)` — `a₂` with minimal polynomial
`T² + T − 1`, `a₅ = −1`, `a₁₁ = 0`, `a₁₉ = 2√5` — and the corresponding bound `|a_q| ≤ 2√q` is **Deligne's
theorem**. So the structure they have to posit is, on this object, proved and exactly computable **[T for Deligne
and for the Euler-factor identity; C for the coefficients]**; composed with Matsuura–Ohta 2022 the same object is
a Kazakov–Migdal lattice-gauge partition function **[T]**. Three routes to one Euler factor: Julia 1990 from
analytic number theory, Hartnoll–Yang from the singularity, ours from the cell.

One remark on the `E₁₀` in Latham's paper, and a distinction I want to keep sharp because it is easy to lose.
Damour–Henneaux–Nicolai's `E₁₀` — the BKL billiard of *eleven-dimensional supergravity* — is the same `II₉,₁` whose
Coxeter element gives your Lehmer scale factor **[T]**. Hartnoll–Yang's billiard is a **different** one: four-dimensional
vacuum gravity, whose BKL dynamics is a billiard in half the fundamental domain of `SL(2,ℤ)` (their §1), rank two
rather than rank ten; `E₁₀` appears in their paper only as a citation. So three distinct objects are in play —
`SL(2,ℤ)` for Hartnoll, `II₉,₁ = E₁₀` for you, `E₈` for us — and I claim no common lattice among them. What is shared
is the local Euler factor (item 6) — and, as §4c develops, the moduli curve `X(1)` itself and the trace formula on
it, on which Hartnoll's billiard and your cosmologies both sit — not a lattice. The `E₁₀`/`II₉,₁` coincidence is
recorded in §6 and used for nothing.

---

**One of your standing questions, answered in our register (notebook 42).** In 2018 you defer how the flat,
radiation-dominated background itself arises. Here flatness is not a limit or an initial condition; it is an integer
cancellation. The twelve nearest-neighbour directions of the substrate satisfy the tight-frame identity
`Σᵢ n̂ᵢ ⊗ n̂ᵢ = σ₁ I₃` with `σ₁ = 4`, exactly and with zero off-diagonal part **[C]**; the frame weight forced by
coordination isotropy is `d/Z_A = 3/12`; and the product `d · σ₁ / Z_A = 3 × 4 / 12 = 1` is what makes the interval
come out `c²dt² − v²dt²` rather than something else **[C for the identity; I for the metric reading]**. Three
independently defined integers — the spatial dimension, the trace of the operator, and the kissing number — multiply
to one. Change any of them and the emergent metric is not Minkowski. That is the whole of our answer to why the
background is flat, and it is a different kind of answer from yours: yours is thermodynamic, ours is arithmetic.


## 2. One operator, four of your structures

The object is the `15 × 15` integer matrix `B = B₂(167)`, self-adjoint for the mass weights `w_i = 6/|Aut(E_i)|`
(thirteen generic cells with `|Aut| = 2`, one Gaussian cell with `|Aut| = 4`, one Eisenstein cell with `|Aut| = 6`); its
weight-symmetrised form `S = D^{−1/2} B D^{1/2}` is real-symmetric. Its characteristic polynomial factors over ℤ as
`(T − 3)(T² + T − 1) Q_b(T)` with `Q_b` irreducible of degree 12 **[C]**: the Eisenstein eigenvalue `q + 1 = 3`, the
golden pair `{1/φ, −φ}`, and twelve "wild" eigenvalues with Galois group `S₁₂`. Two involutions act on it, and they
are independent; the whole of this section is about keeping them apart, because your programme keeps them apart.

**Involution one — the sheet swap.** The level-167 Hecke matrix `U = hecke_matrix(167)` satisfies `U² = I`,
`[U, B] = 0`, `tr U = 11 = h(ℚ(√−167))` (the number of `𝔽₁₆₇`-rational supersingular curves) **[C, T]**. Its
eigenspaces have dimensions `(13, 2)`; the two-dimensional odd part is exactly the golden pair, with characteristic
polynomial `T² + T − 1` **[C]** (notebook 05). On newforms `U` is the root number ε — the sign of the functional
equation — so the golden pair has `ε = −1` (`L(f, 1) = 0` — verified directly, `A_f.lseries().vanishes_at_1() = True`,
`rational_part() = 0`; and the zero is **simple**: `L'(f, 1) = 0.8196` and `1.1167` on the two real places at 40 digits by two disjoint routes — PARI's `lfunmf` and the Brandt spectral projectors — notebook 97 and thesis receipts `05_brandt_hamiltonian/sage/32a`, `13_engagements_open_conclusions/sage/09b` — analytic rank exactly one per place, so by Kolyvagin–Logachev `A_f(ℚ)` has rank two and, the Hecke order being maximal, `A_f(ℚ)/tors ≅ ℤ[φ]·P` for one Heegner point `P`: the golden powers `φⁿP` are the rational points of the chirality sector, which is where our lepton ladder `m_e φⁿ` lives arithmetically **[T on the computed derivative; I for the masses]**) — and the height of those points is exact: any form for which `φ` is self-adjoint has
`ĥ(φⁿP) = h₁φ^{2n} + h₂φ^{−2n}`, one term per real place, so the ladder squared is the height at one place and the other place
carries a mirror ladder that decays where ours grows; the full height cannot be the mass — it needs integer rungs, and the muon–tau
spacing is `5.87` rungs, not an integer (the muon's sitting above `φ¹¹` is one face of this; notebook 103) **[T for the decomposition; C for the exclusion]**. And the two place-components are numbers: Gross–Zagier per real place, with `L′(1)`, the twisted central
values and the Petersson norms from PARI at 38 digits (notebook 104, calibrated on 37a1), gives for the first four
Heegner discriminants at 167 the same heights `(0.1769, 0.1411)` for `D = −20, −23, −35` and `(0.0676, 0.3695)` for
`D = −15` — the heights in ratio `1/φ²` and `φ²`, so the points in ratio `1/φ` and `φ`, exactly. So the Heegner points of the golden surface are one point up to sign,
and the `D = −15` point is that point times the golden unit: the Heegner points are rungs of the ladder, and the
mirror ladder at the Galois place is `0.798` of ours at the Heegner rung, the two crossing `0.117` of a rung
below it **[C to 10⁻³⁶ for the equalities; T for "rungs" on the cited theorems; I for the mirror reading]**. Pushed to every Heegner discriminant below 200 (notebook 109): six Heegner points are torsion, and of the
thirty that are not, twenty-six are `±φ^k` times that one point with `k` from `−2` to `2`, two are `√5` times
it (`D = −120, −148`) and two are `2` times it (`D = −163, −187`) — so the Heegner points of the golden surface generate
exactly the `ℤ[φ]`-line of one point, and occupy five consecutive rungs of our ladder **[C to 10⁻³⁶]**. And the table of multipliers is itself a modular form: the weight-`3/2` Kohnen eigenform attached to the golden
newform, built from the Hecke operators on the plus space at level `4·167`, has exactly those coefficients with their
signs at the Heegner discriminants, satisfies Kohnen–Zagier against the central values to `10⁻¹⁸`, and vanishes at
every inert discriminant — that is, at every one of your universes that is a cell of our vacuum, `3, 4, 7, 8, …` — by
Kohnen's sign condition (notebook 110). Your CM universes are the zeros of the chirality sector's half-integral form;
the Heegner points that generate its rational points are its units **[T (Kohnen, Gross–Kohnen–Zagier) + C]** and Atkin–Lehner/Fricke eigenvalue
`w = −ε = +1`; the twelve wild forms have `ε = +1`, `w = −1` **[C]**. I say "root number" throughout rather than
"`W = −1`" because our chapters use both signs. The Eisenstein mode has `ε = +1` at every level of the tower.
*Your objects it answers to:* the tetrad condition `e(τ) = −e(−τ)` and the odd scale factor (2018, 2021); the black
mirror's fixed-point-free involutive isometry commuting with all continuous isometries (2024 App. B) — `U` commutes
with the whole commutative Hecke algebra, which is the exact algebraic analogue of "commutes with all continuous
isometries" **[T]**; the KD-Majorana pairing of a particle on one sheet with its antiparticle on the other (2025b).
That `U` *is* the CPT mirror of the bang is our reading **[I]** — in the June note I put it as: the thirteen even modes
are the content the two glued exteriors share, the two odd golden modes are the mirror surface, and the only part
of the spectrum that flips under the mirror is that pair. What is not a reading: on this object there is
exactly one two-dimensional odd sector, it is the golden one, and at the three particle levels the odd sectors have
dimensions `6, 5, 11` with no golden content.

**And the golden pair is not two modes — it is one newform at two real places (notebooks 65–67).** The level-167
weight-2 newform whose `T₂`-eigenvalue generates `ℚ(√5)` has coefficient field of discriminant 5 and signature
`(2, 0)`; its two real embeddings send `a₂` to exactly `1/φ` and `−φ`, and the whole four-force table of §2b is
those two places read across `q` **[C]**. What it cuts out of `J₀(167)` is a **simple abelian surface `A_f` with
real multiplication by the maximal order `ℤ[φ]`** — `dim A_f = 2 = [K_f : ℚ]`, `K_f` totally real, and the Hecke
order `ℤ[a₂]` has index 1 in `O_K` **[T, Shimura 1971 Thm 7.14 + computation]**. Since `ℚ(√5)` has *narrow* class
number 1, the polarization module is the trivial class and `A_f` determines a point on the unique Hilbert modular
component `H²/SL(O_K ⊕ 𝔡⁻¹)`, `𝔡 = (√5)` **[T, Goren I.1; van der Geer IX–X]**. Two consequences I would put in
front of you. First, the Galois involution `√5 → −√5` acts there as the genuine automorphism `(τ₁, τ₂) ↦ (τ₂, τ₁)`
— the sheet swap is a symmetry of a moduli space, not an analogy. Second, the moduli dimensions differ: your
cosmology is an elliptic curve, moduli the `j`-line, **dimension 1**; the golden sector is an RM abelian surface,
moduli a Hilbert modular surface, **dimension 2**. So the golden sector is not your torus and cannot be. Two
honest limits: the polarization induced from `J₀(167)` is *not* principal (`A ∩ B = (ℤ/2)⁴`, order 16, modular
degree 4) — it is the narrow class number, not the polarization, that closes the moduli statement; and the actual
period lattice of `A_f` is computed (§2d Link 3: rank four, conjugation-stable, `c_∞ = 1`, real period `Ω = 7.33267199028673986`), but the point of the Hilbert modular surface is not located, so there is no numerical comparison to your modulus `m` and I make none **[C for the period; open for the comparison]**.

**Involution two — the ghost parity.** The energy form `[x, y] = ⟨x, S y⟩` on `ℂ¹⁵` is non-degenerate with inertia
`(8, 7)` **[C]** — a Pontryagin space `Π₇`, with fundamental symmetry `J = sign(S)`, `J² = I`, `tr J = 1`, and the
associated Hilbert metric `⟨x, |S| y⟩`. The evolution `U(t) = e^{−iSt}` is unitary for both metrics; the ghost sector
`P₋ = ½(I − J)` (rank 7) is never excited from physical data because `[U(t), J] = 0` exactly **[C]**.
*Your object it answers to:* `κK± = ±K±`, `κ² = 1`, the Krein-space quantisation of the four-derivative scalar
(2026b), whose ghost parity in the O(1,1) host is charge conjugation `Ω ↔ Υ`. `J = sign(S)` is a real, finite
instance of that structure **[C]**; but I must say the difference plainly: our `J` is a *function of the operator*,
so its commutation with the dynamics is automatic and the decoupling theorem is trivial, whereas your κ is not a
function of the Hamiltonian and your positivity theorem needs the weak ghost symmetry `A = B + C`, `B = κBκ` of the
observable. We hold your structure on a finite space; we do not hold your theorem.

**They are independent.** The two-way table at 167 is

| | `ε = +1` (13) | `ε = −1` (2) |
|---|---|---|
| `J = +1` (8) | 7 | 1 (`1/φ`) |
| `J = −1` (7) | 6 | 1 (`−φ`) |

**[C]**. The golden pair is the only place both involutions are nontrivial at once: the two modes odd under the
sheet swap straddle the ghost boundary, one physical (`[v, v] = +1/φ`), one ghost (`[v, v] = −φ`). In our chapters
this is read as "chirality is the straddling of the Krein boundary" **[I]**. Your own separation — κ is charge
conjugation, not CPT — is the same separation, and the finite table is its proof on this object.

**The third face — the Galois involution.** `√5 → −√5` on `ℚ(√5)` exchanges `1/φ ↔ −φ`; on the `E₈` root lattice it
exchanges the two shells of the Elser–Sloane fold (field norm 16, §3) and the two 600-cells of the fold (§6). It is
neither `U` nor `J`: it is a relabelling of the golden basis, and it is not `κ`: `κ = sign(S)` is a function of the operator, while the Galois map exchanges the two real places of the coefficient field **[T]**.

**The perfect square.** The four-derivative operator on this space is `H² = (3I − B)²`; the photon is its unique
zero mode by the row-sum identity (every vertex has exactly `q + 1 = 3` degree-2 isogenies), and every other mode
sits at or above `(√2 − 1)²` by Deligne's bound `|λ_cusp| ≤ 2√2` **[T]**. The golden pair is the four-derivative
carrier with perfect-square energy 27 **[C]**. The Ward identity that protects the zero mode is the row sum — an
identity, not an inequality; the gap between identity-protection and inequality-protection is the mass gap **[T]**.
How this relates to your Ward-identity ask is §7.

**What we call C, P and T on the object, and the one clause about the functional equation.** Charge conjugation is
the Galois involution `√5 → −√5` on the golden pair (it exchanges `1/φ` and `−φ`, §4b); parity is the reflection
`Q_b(T) ↔ Q_b(−T)` of the wild sector, balanced (`Q_b(1) = Q_b(−1)`) at exactly one level of the tower, the
electron's; time reversal is the parity of the digit array, `c_k → (−1)^k c_k`, which is what makes the electron's
twin prime 199 reproduce its `g − 2` to under a part per million from the electron's own digits **[C for each;
I for the letters]**. Two operations that look alike are not: the digit parity moves one constant and shifts the α fixed point by `7 × 10⁻⁵`, while the quadratic twist `B → −B` moves every resolvent term and shifts it by `6 × 10⁻²` (notebook 161) — recorded as a clean negative **[C]**. Whether the three are one mechanism unfolding across three scales or three independent
reflections that happen to line up with C, P and T is open on our side, and it is the question your CPT-symmetric
universe puts most sharply. One clause, stated here and used in §4c: on newforms the sheet swap is the Fricke involution,
which realises `s ↔ 1 − s` of the functional equation, whose fixed line is `Re s = 1/2` **[T]** — it is the sign
that Hartnoll's parity, your tetrad condition and our `U` turn out to share.

**The balance of the ghost sector, level by level (notebook 38).** Leaving the photon aside, the cuspidal spectrum
is sign-balanced at three of the four levels — `(7, 7)` at 167, `(8, 8)` at 197, `(14, 14)` at 349 — so the Krein index
`+1` is the photon and nothing else; the muon level is the exception, `(10, 12)`, index `−1` **[C]**. In your language:
the negative-norm sector is exactly as large as the positive cuspidal sector wherever the index is `+1`, and the one
mode outside the balance is the massless one. And the balance answers a question you leave open in 2018 — whether the
Standard Model survives to the Planck scale with the Higgs quartic running negative. The quartic of the effective
action at the coupling's own fixed point splits by the same sign: the eight positive modes contribute
`+2.6 × 10⁻⁷`, the seven negative ones `−1.6 × 10⁻⁷`, and the total is positive **[C]** (notebook 39). The potential
is bounded below because eight outweigh seven. On this object "no new physics" is not a hope about running; it is an
integer inequality, `rank E₈ > b` **[I for the stability reading]**. A reading we carry and do not press: the Ramanujan bound, which keeps
every cuspidal mode strictly below the photon's eigenvalue, is the graph's form of a no-ghost theorem — the ghost
sector cannot reach the massless state **[I]**.


## 2b. The other Hecke operators — one module, six frequencies

`B₂(167)` is `T₂`; the same fifteen-dimensional module carries `T_q` for every prime `q ≠ 167`, and we read
the first four, `q = 2, 3, 5, 7`, as the four forces (electromagnetism, strong, weak, gravity) **[I]**. What is not
a reading (notebook 08, all on the operator):

- **One eigenbasis.** Every `T_q` commutes with `T₂` and with the sheet swap `U` **[T, Hecke algebra; C on the
  matrices]**. Since `T₂` has simple spectrum — its characteristic polynomial `(T − 3)(T² + T − 1)Q_b(T)` is
  squarefree — every `T_q` is a polynomial in `T₂` **[T]**. This is the finite form of your "one coupling": every
  structure on the module is a function of the one operator.
- **Deligne at every frequency.** `|a_q(f)| ≤ 2√q` for each cusp form, so the gap between the identity-protected
  Eisenstein value `q + 1` and the inequality-protected cuspidal ceiling is `(√q − 1)² > 0` at every `q` **[T]**;
  the actual gaps on the matrix are larger (`0.36, 0.64, 1.79, 3.19, 5.98, 7.78` at `q = 2, 3, 5, 7, 11, 13`) **[C]**.
- **The golden eigenform across the frequencies.** With `f₆` the newform whose `T₂`-eigenvalue is `1/φ`:

| `q` | `tr T_q` | orbit-a factor | `a_q(f₆)` | `Norm(a_q)` | Hashimoto `|tr² − 4q|` | `(√q − 1)²` | Weyl `q² − 3q + 1` | `R(q)` = Weyl + Norm | Krein sig. of `T_q` |
|---|---|---|---|---|---|---|---|---|---|
| 2 | 4 | `x² + x − 1` | `1/φ` | −1 | 7 | 0.172 | −1 | −2 | (8, 7) |
| 3 | 6 | `x² + x − 1` | `−φ` | −1 | 11 | 0.536 | 1 | **0** | (9, 6) |
| 5 | 8 | `(x + 1)²` | −1 | 1 | 16 | 1.528 | 11 | 12 | (8, 7) |
| 7 | 14 | `x² + 5x + 5` | `1/φ − 2` | 5 | 3 | 2.709 | 29 | 34 | (8, 7) |
| 11 | 12 | `x²` | 0 | 0 | 44 | 5.367 | 89 | 89 | (7, 6), two zeros |
| 13 | 18 | `x² + 5x + 5` | `−φ − 2` | 5 | 27 | 6.789 | 131 | 136 | (8, 7) |

  **[C]** throughout; Hecke multiplicativity `a₆ = a₂a₃`, `a₄ = a₂² − 2` verified exactly. Three of these entries are
  theorems rather than computations: at `q = 5` the golden pair collapses to the rational `(x + 1)²` because 5
  ramifies in `ℚ(√5)` **[T]**; at `q = 11` the coefficient vanishes, the matter prime being a supersingular prime of
  `f₆` **[C]**; and the trace at `q = 7` is `14 = genus X₀(167) = dim G₂` **[C]**. At `q = 7` and `13` the golden pair is
  *shifted* (`x² + 5x + 5`, roots `1/φ − 2` and `−φ − 2`), not broken.
- **What we read into the table** — all **[I]**: `q = 5` is the weak force because the golden
  irrationality dies there (the one frequency with a rational Hashimoto phase, `16 = 4²`); `q = 7` is gravity
  because the frustration count is `7` and its discriminant `3` is the colour count; the Weyl term
  `q² − 3q + 1 = Norm(q − φ²)` is the orbit-a polynomial at `T = q − 2` and the Ricci term is the golden eigenform's
  norm, so the strong vacuum at `q = 3` is "Ricci-flat" (`1 − 1 = 0`) and so is the matter prime `q = 11`
  (`89 + 0`); the gap ladder read as a redshift, `g₀₀(q) = 1 − Δ(q)/Δ(13) = 0.975, 0.921, 0.775, 0.601, 0.209, 0`,
  is Schwarzschild with the horizon at `q = 13 = N₊` **[C for the numbers; I for the metric]**. The Krein signature
  of `T_q` is `(8, 7)` at `q = 2, 5, 7, 13` but `(9, 6)` at `q = 3` and `(7, 6)` at `q = 11` — so the Krein index
  is not a count of time dimensions.

Against your programme: your four-derivative scalar has one coupling protected by one Ward identity; our module
has one operator and every frequency is a polynomial in it. Your forces are one field's interactions; ours are one
module's Hecke operators, with the assignment of frequencies to forces a reading and everything in the table a
theorem or a computation. The only frequency where the golden sector is *broken* is the ramified prime; the only one
where it is *transparent* is the matter prime. I would not go further than that in this note.


## 2c. The five, on one object — the spine of this note

Five of your structures live in five of your papers: the four-derivative `φ⁴` field, the Ward identity, the Born
rule, the Krein space, the gravitational entropy. On the operator they are five readings of one identity, and the
table is the map. Everything else in this note hangs off it.

| yours | ours, on `B = B₂(167)` | the identity | tier |
|---|---|---|---|
| the dimension-zero field with quartic coupling; PS ↔ O(2) `φ⁴` at negative coupling (2021b, 2026c) | the golden pair as the four-derivative carrier, energy `Σ(3 − λ)² = 27`; the quartic of the effective action `Γ_eff(z) = −z + log det(zI − B) + 122 log z`, `F'''' > 0` at the saddle | `F'''' > 0`; the eight Krein-positive modes contribute `+2.6 × 10⁻⁷` and the seven negative ones `−1.6 × 10⁻⁷` at our saddle (notebook 11), and at large `β` the sign is the sign of `tr B = 4` | **[C]** for `27`, the Hessian and its split; **[I]** for "your field" |
| the Ward identity `Z_σ = Z₁ = Z₂` from diffeomorphism invariance of CFQG (2026c) | the row sum: every vertex has exactly `q + 1 = 3` degree-2 isogenies, `B·1 = 3·1`, at every level | identity-protected photon at zero; `P = B/3` is a stochastic matrix (Eichler `≥ 0`, Ward `Σ = 1`) | **[T]** |
| the generalised Born rule `tr(A†A)` on a Krein space, positive iff the observable is weakly ghost-symmetric, `A = B + C`, `B = κBκ` (2026b) | `Σ_j |⟨j|U|i⟩|² = 1` for `U = e^{−iBt}` unitary in the weight metric `⟨[i],[j]⟩ = w_i δ_ij`; the Born rule is reflection positivity, `P_s^{2k} = (P_s^k)ᵀ P_s^k ⪰ 0`, which holds for the symmetrised `P_s` and *not* for the raw `P` | Markov, Born and OS-3 positivity are one conservation law read in three metrics, all from the row sum; the pairing is what makes positivity hold | **[T]** for `AᵀA ⪰ 0` and the row sum; **[C]** for unitarity and OS-3 on the matrix; **[I]** for "one law" |
| the Krein space, ghost parity κ (2026b) | `[x, y] = ⟨x, Sy⟩` of inertia `(8, 7)`, `Π₇`, `J = sign(S)`; `U(t)` unitary in both metrics; the ghost sector never excited | your Krein Born rule and ours are the same conservation law in two metrics: the positive-definite one for the propagating sector, the indefinite one with the ghost sector included — and in both the row sum keeps the total at one | **[C]** for the structure; **[I]** for the equation with yours |
| the gravitational entropy `S_g ∼ S_r S_Λ^{1/4}`, negative `T_g`, information-theoretic (2022a, c) | the Ni-type entropy `W(t) = tI(t) + N(t)` of the heat kernel of `P`, monotone non-increasing from every vertex and at eighteen primes (a computation — the graph Li–Yau theorem needs non-negative curvature, which this graph does not have, so the general statement is open); the twenty-four root-number-odd modes across the tower as bits, carrying the `[24, 12, 8]` Golay code | the normalised Ricci flow `dw/dt = −κw` conserves the total weight, i.e. the Born/Ward normalisation, and its fixed point satisfies the discrete Einstein condition (§7) | **[C]** for the monotonicity, the counts and the code; **[T]** for the fixed-point statement; **[I]** for the entropy reading |

Three sentences the table earns. *One law.* In our chapters the Ward identity and the Born rule are not two facts:
the same row sum that fixes the photon at zero makes `P` stochastic, and unitarity in the weight metric turns
that into the Born normalisation — "time and probability are one conservation law" is our phrase, an
identification on theorem-grade parts. In your programme the Ward identity (2026c) and the positivity of the Born
rule (2026b) are separate results; on the finite object they are one identity, which is either a hint or an
artefact of finiteness, and you will know which. *One angle.* At Hecke frequency `q` the photon eigenvalue is
`c = q + 1 = sec²θ` and the Born probability is `1/q = cot²θ` for the single lattice angle `θ = arctan√q`; its
time fraction `cos²θ = 1/(q + 1)` is `1/4` at `d = 8` and `1/12` at `d = 24` — the Bekenstein coefficient and
Connes' Higgs curvature coupling `ξ₀` **[C]**. *One condition.* Your Born rule is positive only under the weak
ghost symmetry of the observable; ours is positive only in the weight metric. That the positivity condition sits
in the *pairing* rather than in the operator, on both sides, is the closest structural match in this note, and
it is the reason the note's §0 says "one structure, kept apart where you keep it apart".

**The spectral angle and the geometric angle meet, exactly.** Two angle families run through this object and I
had them as separate things until I checked. The *geometric* one is the magic angle at each frequency,
`cos²θ = 1/(q + 1)`: at `q = 2` it is `54.7356° = arccos(1/√3)`, whose double is the tetrahedral angle; at `q = 3`
it is exactly `60°`, hexagonal; at `q = 5` and `7` it is the 5- and 7-fold values that cannot tile three
dimensions. The *spectral* one is the angle on the circle of radius `√q`, where a cuspidal eigenvalue sits as
`λ = 2√q cos θ`. The identity is that the supplement of the spectral angle at frequency `q` is the geometric angle
at frequency `4q − t²`, where `t` is the sector's trace — and for the golden sector `t = −1`, so the target is
`4q − 1`, which is exactly the Hashimoto discriminant `|Δ| = |t² − 4q|` **[T; two lines, verified to `10⁻⁴⁵` at
`q = 2, 3, 5, 7, 11, 13`]**. At the electromagnetic frequency this reads: the supplement of the golden sector's
spectral angle, `69.2952°`, *is* the magic angle at `q = 7` — the gravity frequency, and the frustration count that
`α⁻¹ = 144 − 7` subtracts. The number `b = 7` is the frequency at which the electromagnetic sector's spectral
geometry becomes a shape.

**And the mass gap is the same angle.** Our chapters already read three things off the magic angle
`θ = arctan√q`: the photon eigenvalue is `sec²θ = q + 1`, the Born probability is `cot²θ = 1/q`, and the time
fraction is `cos²θ = 1/(q + 1)`. The fourth is the one I had not seen written down. The Ramanujan ceiling is
`2 tan θ = 2√q`, so the distance from the photon down to it is

`Δ(q) = sec²θ − 2 tan θ = 1 + tan²θ − 2 tan θ = (tan θ − 1)²`

which is `(√q − 1)²` — the Yang–Mills gap **[T; two lines, exact at `q = 1, 2, 3, 5, 7, 11, 13`]**. So the gap is
the squared tangent-distance of the magic angle from `45°`, and it closes exactly at `45°`, which is the `q = 1`
angle — the tree limit, where our own chapters independently find that the confinement threshold vanishes and any
charge binds. One angle now carries the speed limit, the Born rule, the time fraction, and the mass gap, with the
gap measuring how far the lattice is from the tree.

**Each sector has its own meeting map, and the photon's is the interesting one.** Setting the two angle
families equal — the Hashimoto spectral angle `λ = 2√q cos θ_H` and the magic angle `cos²θ_m = 1/(q+1)` — asks at
which frequency a sector of trace `t` at frequency `q` sits where the magic angle sits. The condition is
`q' + 1 = 4q/t²`, and the three sectors of our operator have three different traces, so they map three different
ways **[C; notebook 47]**:

| sector | dim | `t` | map | EM `q=2` | strong `q=3` | gravity `q=7` |
|---|---|---|---|---|---|---|
| golden (orbit-`a`) | 2 | `−1` | `q ↦ 4q − 1` | `7` — the gravity frequency | `11` — the matter prime | `27 = \|det B\|` |
| photon (Eisenstein) | 1 | `q + 1` | `q ↦ −(q−1)²/(q+1)²` | `−1/9` | `−1/4` | `−9/16` |

The dimension column is doing real work, and I want to be explicit about it because it is the place this
construction could be attacked. For the Eisenstein sector `t` is a one-dimensional eigenvalue, so `|t| ≤ 2√q` is
the Ramanujan bound verbatim. For the golden sector `t = −1` is the trace of a two-dimensional piece, so it is a
Frobenius trace: the associated `X² − tX + q = X² + X + 2` has discriminant `−7` and roots of absolute value
exactly `√q`, which is Weil. Those two rows are the same operation. **The third sector — the twelve-dimensional
wild one — is not, and I have left it out of the table.** Its trace `2` is a sum of twelve eigenvalues, not the
trace of a Frobenius element, so putting it in the same slot would be a different operation wearing the same
notation. Each of its twelve eigenvalues does separately obey the bound (`max |λ| = 2.639 < 2√2 = 2.828`
**[C; notebook 47]**), which is the statement that survives.

The golden sector's map carries each force to another structural constant of the same object. That is worth a
base rate, since a map landing on named integers is only interesting if most maps do not: of the 104 linear maps
`q ↦ aq + b` with `a ≤ 8` and `|b| ≤ 6`, exactly one sends `2, 3, 5, 7` to four integers that carry a fixed role
in our framework, and it is `4q − 1` **[C; notebook 47]**. The photon's target, by contrast, is negative at every
frequency, so its angle is imaginary — and that is not a defect of the construction, it is the Ramanujan bound
wearing a different coat.

The angle is real exactly when `4q/t² ≥ 1`, that is when `|t| ≤ 2√q` **[T; two lines]**. That is the Ramanujan
bound on the sector trace, so **a real angle means the sector sits on the Ramanujan circle and is Deligne-
constrained, and an imaginary angle means it sits off the circle and is identity-protected.** The photon's trace is
not a fixed number but `q + 1`, so its target has the closed form `q' = −(q − 1)²/(q + 1)²` — a negative square at
every frequency, taking `−1/9, −1/4, −4/9, −9/16` at `q = 2, 3, 5, 7` **[C; notebook 47]** — and `(q+1)² ≤ 4q`
reduces to `(q − 1)² ≤ 0`. So the photon's angle is imaginary at
every frequency above one and becomes real at exactly one place: `q = 1`. Which is where the mass gap
`(tan θ − 1)²` also vanishes, and where our own chapters independently lose the confinement threshold.

Three sectors, two angle families, and the identity-versus-inequality split of the spectrum comes out as a reality
condition on an angle. Where you separate the protected mode from the constrained ones by hand, the arithmetic
separates them by whether an arccosine has a real argument.

**One radius, to go with the one angle.** The log-derivative of each cuspidal Ihara factor `1 − λu + qu²` at the
radius `u = 1/√q` is `√q` for every cuspidal mode, independent of `λ`, and `1/√q` is the unique radius with that
property (`∂_λ` of the log-derivative has numerator `qr² − 1`); the photon, off the circle, is the one mode not at
that value **[T — two lines of algebra; verified to `10⁻¹⁶` on the fourteen modes]** (notebook 38). On the circle
every matter mode contributes equally; that is the spectral-democracy face of the Ramanujan circle, and it is a
fact about Ramanujan graphs, not about ζ.


## 2d. The golden surface's rational points, and your universes on one form

This is the sentence I would most like you to shoot at, and every part of it is a theorem or a receipt. I give it
link by link, with the mechanism of each, because a chain is only worth its links.

**The sentence.** *Your CM universes are the zeros of the weight-`3/2` form whose units are our leptons' rational
points.*

**Link 1 — one object, two places, and the places are C.** The golden pair `{1/φ, −φ}` of our operator is one Hecke
eigenvalue `a₂ ∈ ℚ(√5)` seen at the two real embeddings (Jacquet–Langlands, notebook 67); the Galois swap `√5 → −√5`
exchanges them, and it is our charge conjugation (§2). Below, "matter place" and "antimatter place" are those two
embeddings, and everything is computed at both **[T; the C reading is I]**.

**Link 2 — rank two.** The golden newform has root number `−1`, so `L(f, 1) = 0` at both places, and the derivative is
`0.8196…` and `1.1167…` with functional-equation residuals near `10⁻³⁸` (notebook 97): the central zero is simple at each
place, and Kolyvagin–Logachev give `A_f(ℚ)` rank two with finite Ш. The endomorphism order is the maximal `ℤ[φ]`, a
principal ideal domain, so the points are `ℤ[φ]·P` for one point `P`, up to finite index **[T on a computed derivative]**.

**Link 3 — the height splits over the two places exactly.** The Néron–Tate height on the modular Jacobian has a Rosati
involution fixing every Hecke operator, so `φ` is self-adjoint for it, and any such form on the basis `(P, φP)` has Gram
matrix `[[a, b], [b, a+b]]` — the third entry forced by `φ² = φ + 1`. The two idempotents of `ℤ[φ] ⊗ ℝ` are then
self-adjoint projectors, and `ĥ(φⁿP) = h₁φ^{2n} + h₂φ^{−2n}` exactly (notebook 103). Nothing enters but the golden unit
acting on a form it commutes with **[T]**. The Gram determinant is `5·N(w) = 5h₁h₂` exactly — the golden discriminant times the product of the two place-heights — so the Néron–Tate regulator of the `ℤ[φ]`-line at the Heegner rung is `5 × 0.176895 × 0.141128 = 0.124824`, against `L′(f^σ₁, 1)·L′(f^σ₂, 1) = 0.915295`; by Birch–Swinnerton-Dyer their ratio `7.3327` is the period times Ш times the Tamagawa number over the torsion of the surface and its dual and the index squared — and with the torsion proved trivial and the Tamagawa number `1` (an independent check, receipts 140–146), it is `Ω·Ш/index²`, the one number the real period of the surface would decompose (Link 12; notebook 137) **[T for the identity; C for the numbers]**. One caveat on the absolute scale, none on any ratio: the Gross–Zagier constant on elliptic curves is `deg φ/2` (verified on 36 rows across six modular degrees), the calibration curve has degree 2, and the choice-free quantity is the theta-height of the Heegner class in `J₀(167)`, half the numbers above (`h₁ = 0.0884`, `h₂ = 0.0706`, regulator `0.0312`, ratio `29.33`); the factor for the surface itself is open — and touches no ratio and no coupling: every gravitational coupling we quote is a squared mass ratio in which the place-scale cancels, and `α_G` computes to the same sixty digits under all three candidate normalisations (thesis receipt `12_cosmology_gravity/sage/25`) **[C]** **[C; the surface factor open]**. *Later the same night:* the real period of the surface is computed — Cremona's series with the coefficients embedded at each place, calibrated on four elliptic curves — `Ω = 7.33267199028673986…`, equal to the ratio to 40 digits, so `κ²·Ш = index²` and the economical solution is all ones (conditional on Birch–Swinnerton-Dyer for `A_f`, on its Manin constant being one and on the dual's torsion being one): receipt 104's heights as they stand, Ш trivial, the Heegner point a generator (thesis receipts `05_brandt_hamiltonian/sage/31`, `32`, `32a`; notebooks 148, 149, 150) **[C, 40 digits; T for the bookkeeping; I for the economical reading]**.

**Link 4 — why the mass is the height at one place.** Our ladder is `m_e φⁿ`; the matter-place component `h₁φ^{2n}` is
its square and makes sense for any real depth `n`. The full height adds `h₂φ^{−2n}`, which is not even real at the
other place for non-integer `n`, so it would force the leptons onto integer rungs — and the muon–tau spacing is
`5.87` rungs, not an integer (notebook 103). So: mass squared is the height at the place where matter lives, and the
antimatter place carries a mirror ladder that decays where ours grows — your CPT-odd sheet's share of the same height
**[C for the exclusion; I for the reading]**.

**Link 5 — where the cells and the Heegner points live.** A Heegner point on `X₀(167)` is a CM point whose ring has an
ideal of norm 167, i.e. a discriminant with `167` *split*. A cell of our vacuum is, by Deuring, the reduction of a CM
curve with `167` *inert* (or ramified). So the CM discriminants divide into two classes on the same curve: the inert
ones — `−3, −4, −7, −8, −11, −12, …`, your universes as cells (§4c) — and the split ones — `−15, −20, −23, −35, −39,
−40, −43, …` — that produce rational points on the golden surface. Vacuum where 167 is inert, matter where it splits
**[T]**.

**Link 6 — Gross–Zagier at each place.** For each Heegner `D`, the height of the Heegner point at the place `σ` is
`√|D|·L′(f^σ,1)·L(f^σ⊗χ_D,1)` over `8π²` times the index times the Petersson norm (PARI: `lfunmf`, `lfuntwist`,
`mfpetersson`; the normalisation calibrated on 37a1 at class numbers 1, 2 and 5 to `10⁻⁹`, notebooks 104, 105). Every
`D`-dependent constant is the same at both places, so the place ratio and every cross-`D` comparison need no
normalisation at all **[T + C]**.

**Link 7 — the Heegner points are one point up to units.** Points `cP` and `c′P` have heights in the ratio
`|σ(c/c′)|²` at each place; equal heights at both places force `c/c′ = ±1`, a `(1/φ², φ²)` split of the heights forces `±φ`. That is
what the numbers say, to `10⁻³⁶`, for 26 of the 30 non-torsion Heegner points below 200 (rungs `−2` to `2`; the three the first run left unfinished were completed independently and match the Kohnen coefficients), and the
four others have `|σ(c/c′)| = √5` at both places (`D = −120, −148`) or `2` (`D = −163, −187`) (notebooks 104, 109). Since
units occur, the Heegner points generate exactly the `ℤ[φ]`-line of one point **[C, with the algebra T]**.

**Link 8 — Gross–Kohnen–Zagier: the multipliers are a modular form.** GKZ: the Heegner divisors, as `D` varies, are the
Fourier coefficients of one weight-`3/2` form with values in the Mordell–Weil group; on a rank-one `ℤ[φ]`-line that
says `y_D = c(|D|)·y₀` with `c(|D|)` the coefficients of the Kohnen plus-space eigenform attached to the golden newform
(`S⁺_{3/2}(4·167) ≅ S₂(Γ₀(167))`; the plus space has dimension 14 and its `T(9)` characteristic polynomial factors
exactly as `(x² + x − 1)` times the wild factor). We built that eigenform from the Hecke operators on the plus space
(notebook 110; a PARI shortcut returns a non-eigenform at this level and was caught by a level-44 control), and with
`c(20) = 1` its coefficients at the 36 Heegner discriminants below 200 are Link 7's multipliers with their signs:
`c(15) = −φ, c(43) = −1/φ, c(52) = φ², c(120) = √5, c(148) = −√5, c(163) = 2`, zero at the six torsion discriminants
**[T (GKZ) + C]**.

**Link 9 — Kohnen–Zagier: heights are coefficients squared.** `|c(|D|)|² ∝ √|D|·L(f⊗χ_D, 1)` with one constant per
place; against the central values it holds to `5·10⁻¹⁸` on 30 discriminants below 200 and to `2·10⁻¹⁷` on 24 more
between 200 and 420, including the `√5`, `2` and norm-11 coefficients (notebooks 110, 111). The heights, the
multipliers and the form are one object **[T + C]**.

**Link 10 — the sign condition: your universes are the zeros.** Kohnen's theorem: for prime level `N` and Fricke sign
`w_N`, the coefficient `c(|D|)` vanishes unless `(D/N) = w_N`. Our golden newform has `w₁₆₇ = +1`, so `c(|D|) = 0` at
every `D` inert at 167 — and by Link 5 those are exactly the discriminants of the cells, your CM universes. The form
begins `c(3) = c(4) = c(7) = c(8) = c(11) = c(12) = 0`, first nonzero at `15`. At the split discriminants it is a golden
unit on rungs `−3` to `5`, or `√5`, `2`, `3` and a few larger elements (767 discriminants to 5000, notebook 110). The
zeros and the units are the two faces of inert and split, and the mechanism is the sign condition **[T (Kohnen)]**.

**Link 11 — how this sits on the seam.** Your universes are cells by Deuring lifting; the three our flow sheds are your
`D = −3, −4, −7`; the two corners are the space and time moduli of your flat universe (§4c). The weak force is the
ramified prime of `ℚ(√5)` and has no cell (§4c, notebook 108) — and now the reason is visible: cells are CM points,
imaginary quadratic orders, while `ℚ(√5)` is the *coefficient* field, real quadratic; it indexes the two places, not
the points. Its Galois conjugation is our C, the sector it carries is your CPT-odd sheet, and Link 4's mirror ladder is
that sheet's share of the height **[I, on theorems]**.

**Link 12 — open, with the mechanism named (item (ii) closed economically 2026-09-07; item (i) sharpened to one missing datum).** Which rung is the electron: the ladder's zero is fixed by `m_e`, the
Heegner rung by arithmetic, and nothing yet connects them; the two ladders cross `0.12` of a rung below the Heegner
point and no particle sits there. Whether the Heegner point is the generator or a multiple of it: Kolyvagin bounds the
index by Ш, and the Birch–Swinnerton-Dyer regulator would decide it given the real period of the surface, which we
have not computed. *(Computed 2026-09-07 — Link 3: the period equals the ratio, `κ²Ш = index²`, economical solution index 1.)* *(And the ambiguity made exact, 2026-09-07: `m_e` fixes only the product of the height-to-mass conversion with `φ^{2n_e}`, so a second absolute mass–height datum is needed; the Planck rung `log_φ(m_Pl/m_e) = 107.07933 ± 0.00002` is neither an integer offset from the Heegner point nor the height minimum `0.117` below it — Link 17's cosh form — and no particle sits on the rungs `φ^{±1}, φ²`; thesis receipt `07_mass_spectrum/sage/91`, notebook 155; the integer rungs `φ^{±1}, φ^{±2}` are the masses `0.195, 0.316, 0.827, 1.338` MeV, where no particle sits.)* The multipliers' growth (`|D|^{1/4}` by Kohnen–Zagier) means no closed set of primes is expected
and none is claimed.

**Link 13 — Gross–Zagier in your §6.1 variables (notebooks 137, 137a).** Our golden newform's `L(f, s)` is the partition
function of your conformal primon gas (§1: Julia's gas and yours meet on our operator by Bass–Hashimoto, Eichler and
Jacquet–Langlands), with `a_p = 2√p cos θ_p` giving the imaginary chemical potential `iθ_p/s` of the charged pair at `p` —
and every `θ_p` is a computed number here, `a_p ∈ ℤ[φ]`. In those variables Link 6 says: the height of the Heegner point
at `D` is `√|D|` times the *derivative of the partition function at its central zero*, `L′(f^σ, 1)`, times the *central value
of the partition function of the twisted gas*, `L(f^σ ⊗ χ_D, 1)`, over `8π²`, the index and the Petersson norm — and the
twist `f ⊗ χ_D` changes nothing but the chemical potentials: `θ_p → π − θ_p` at the primes inert in `ℚ(√D)` (the pair's
fugacity phases shifted by `π`), the pair removed at `p | D`, nothing else. So the discriminant enters the height *only*
through a `π`-shift of the chemical potentials at the `D`-inert primes; and by Link 9 the rung squared is `√|D|` times the
central value of the `D`-twisted gas. Nothing new is proved; it is Gross–Zagier and Kohnen–Zagier with the Euler product read
as your §6 reads it **[T on the cited theorems; the gas words I]**. Two things follow. The two place-heights are one
functional of two chemical-potential sets, ours and its Galois conjugate — at `p = 2`, `θ₂/π = 0.6939` and `0.4299`
(notebook 137) — so the mirror ratio `0.798` of Link 7 is the response of one gas to conjugating every chemical potential;
both sets are Sato–Tate generic (§1), so no closed form is expected and `algdep` finds none. And at the centre `s = 1` the
Eisenstein factor `ζ(s)` has Julia's Hagedorn pole while the golden factor has its simple zero: the photon gas condenses at
the cost per flip at which the golden gas's partition function vanishes, and the derivative there is the height — mass squared
at the matter place (Link 4). Mass is the order parameter of the golden gas at the photon's condensation point, `s = 1` **[I,
on theorems]**. The bookkeeping under this, in the arithmetic normalisation: a cuspidal pair at `p` has chemical potentials
`½ log p ± iθ_p`, the Eisenstein pair `(log p, 0)` — real, and at `s = 1` sitting exactly at the Bose–Einstein threshold
`μ = ε` — so Deligne's bound *is* the statement that both Satake parameters of a massive mode sit at the same real chemical
potential `½ log p` and differ only by `± iθ_p`, while the photon's two modes, at `log p` and `0`, are the only ones with unequal real
potentials (notebook 137, block (1)) **[T]**.

**Link 14 — the sign condition in your variables: your universes are the twists that keep the central zero (notebook
137a).** For prime level the twisted root number is `ε(f ⊗ χ_D) = ε(f)·χ_D(−N)`; with `ε(f) = −1` and `D < 0` this is
`(D/167)`. At every discriminant inert at 167 — every cell, every one of your universes on our object (Link 5) — the twisted
gas keeps the odd parity and its partition function is *forced* to vanish at the centre; at every Heegner discriminant the
parity flips and the central value is free. That is Link 10 restated as thermodynamics, and PARI confirms it at all fifteen
fundamental `D` from `−3` to `−43` at both places: root number `= (D/167)` every time; central value `0` to fifty-seven
digits at the eight inert `D` (`−3, −4, −7, −8, −11, −19, −24, −31`); nonzero at the seven Heegner `D`. And since `L′`, the
index and the Petersson norm do not depend on `D`, the rungs are visible in the twisted central values alone:
`√|D|·L(f^σ ⊗ χ_D, 1)` is one number at `D = −20, −23, −35, −39` (`11.0405` at the matter place, `4.1858` at the other),
`1/φ²` and `φ²` times it at `D = −15, −40`, and `φ²` and `1/φ²` times it at `D = −43` — Link 7's rungs `0, +1, −1`, to ten
digits, with no height computed (notebook 137, block (5)) **[T (the root-number formula); C]**. *Your CM universes are
exactly the twists of the golden gas that preserve its Lee–Yang zero at the centre; the Heegner discriminants are the twists
that lift it, and how far they lift it is the rung.*

**Link 15 — the mass equation at one place, the height at all places (notebooks 138, 139).** Our lepton masses are fixed
points: `n* = b + δ + c[Z_p(φⁿ) − H]` with `Z_p(x) = Tr[x(xI − B₂(p))⁻¹]` at the particle's own level (`263` for the muon,
`349` for the tau; `b`, `c` and eight digits are framework expressions — `b = 144/13, c = 3/13` and `b = 305/18`,
`c = 305/432`. The stiffness is a small integer over the cavity: `c = k·b/N_{B₆}` with `N_{B₆} = 144`, `k = 3` at the muon
(identically, since `b = 144/13`) and `k = 6` at the tau, which is a *prediction* — it gives `m_τ = 1776.8515` MeV,
`0.07σ` below the PDG central value, where the value we used in June, `33/46`, is `k = 6.0967` and was tuned to that
central value (thesis receipt `07_mass_spectrum/sage/92`) **[C]**;
the electron is the anchor; no measured muon or tau mass enters). Written out, `Z_p − H = −u ∂_u log det(I − uB)` at
`u = φ⁻ⁿ`, so the iteration is unit-step gradient descent on a harmonic well plus `c/log φ` times the gas's grand potential,
and interval arithmetic certifies each map as a contraction on `b ± 0.01` with one attracting root (notebook 139, 119
checks). The substitution `t = 2^{−s}`, `u = t/(1 + 2t²)`, turns each cuspidal factor `1 − λ_a t + 2t²` into your §6.1
charged-oscillator factor `1 − 2r cos θ_a + r²` with `r = √2 t = 2^{½−s}`, i.e. your `β = s − ½`, and
`λ_a = 2√2 cos θ_a`, the Eisenstein mode kept apart as `(1 − t)(1 − 2t)`; the resolvent sum becomes the total occupation of
the charged pairs, `Σ_a (2r cos θ_a − 2r²)/(1 − 2r cos θ_a + r²)`, plus a Jacobian (the identities exact; checked at both
roots to `10⁻⁵⁵`). The occupation is an exact identity, `Z_p(x) − H = Σ_a uλ_a/(1 − uλ_a) = Σ_a n_a` with `n_a` the Bose occupation of mode `a`; at `u = 1/137` the same function is the α shift `0.031875065404381` of §8b, and the three physical points sit at `u_τ = 0.000288 < u_μ = 0.004836 < α = 0.007297 < 1/3`, all below the photon's pole (thesis receipt `04_substrate/sage/67`) **[T for the identity; C]**. Regrouped by prime directed flip-orbits it is a hop sum: `n*_ℓ − b − δ = c Σ_d d π_d^{(p)}/(x^d − 1)` at the particle's level and `α⁻¹ − 137 − δ = Σ_d d π_d/(β^d − 1)` at the vacuum's, both to `10⁻⁶²`, with `π_d` the number of primitive directed 2-isogeny orbits of length `d` — `4, 23, 10, 57, 56, 294, 348, …` at 167 — so the coupling and the masses are one sum over one kind of object at two costs per flip; what is not a hop sum is `b`, `c`, `δ` and the `7` (thesis receipts `11_qm_brandt_arithmetic/sage/170`, `171`) **[T for the regrouping; C]**. And on the whole lepton domain each mode's occupation carries the sign of its eigenvalue, so the Krein-negative sector is the negative-occupation sector at every level — `11+/12−` at 263, `15+/14−` at 349 — and the muon's correction is a signed cancellation, `+0.0918` against `−0.0805` (thesis receipt `11_qm_brandt_arithmetic/sage/162`) **[T for the sign law; C]**. So the mass equation reads: *depth = base + digits + c × the occupation of the level's 2-gas at the
cost per flip the mass itself sets.* The mass variable is that `s` — your inverse temperature, for us a depth in bits, since the cell is extremal and there is no bath: `m/m_e = φⁿ = 2^s + 2^{1−s}`, symmetric
under `s → 1 − s`, minimum `2√2` at the centre — the photon (`x = 3`) at `s = 1`, the muon at `s = 7.6918`, the tau at
`s = 11.7637`, and the electron anchor (`x = 1`) inside the Deligne disc, hence on the critical line at `½ + 1.7448 i`
(notebook 138; an exact fact about the coordinate, recorded and not built on). At that anchor the level-197 determinant is `−24 = −2Z_A` and its occupation exactly `−1/6 = −1/Z_B`, a unit fraction at only two of the 63 primes below 400, the other being the cascade seed 23; and the muon and tau at `s = 7.69, 11.76` lie beyond `s = 1`, outside the tree's unitary dual, where every factor of the determinant is positive (thesis receipts `07_mass_spectrum/sage/86`, `11_qm_brandt_arithmetic/sage/160`) **[C]**. Hence `m_ℓ² = h₁ φ^{2n*_ℓ}` takes its two
factors from the two ends of the tower: the scale `h₁` from the golden gas at the vacuum level 167, *all* places, at the
centre (Links 6, 13); the rung `n*_ℓ` from the level-`p_ℓ` gas at the *one* place 2, at `s*_ℓ`. Your §6.1 oscillators are
literally the terms of our muon mass equation at one place, and your twisted traces are our height at all places. The
rung's response to one chemical potential is explicit, `∂n*/∂θ_a = −2√2 c x sin θ_a / [(x − λ_a)²(1 − F_n)]`, and under
our Ollivier–Ricci tangent at the particle's own level the root moves by `d log m/dρ = −8.3·10⁻⁶` (muon) and `−2.2·10⁻⁵`
(tau) per unit flow parameter — a local susceptibility, not a running (notebook 139) **[T for the identities; C for the
roots, the certification and the response; I for the reading]**. Held where the note holds it: one Hecke place; a
potential that is an antiderivative of the equation, not an action; the flow at the particle levels a declared extension (and the
tangent used there is the Ward-preserving variant, not the flow of §7c — the flow's own tangent moves the root `35×` and `4×` more).
*Added later the same night.* The same equation at our vacuum level is the α equation itself, `α⁻¹ = 137 + δ + Tr[B(βI − B)⁻¹]`,
with `c = 1` and the modulus equal to `s` (`s_α = 7.0983`), and our Chapter 10 effective action `−z + log det(zI − B) + 122 log z` has
exactly that saddle equation with `122 = 137 − 15` — so its descent functional `z − 137 log z − log det(I − B/z)` is the
one-Grassmann-multiplet action with coefficient one; the kernel `I − uB = (1 − 3u)I + u(3I − B)` is a Wilson fermion on the isogeny
graph with hopping `κ = m_e/m` and critical hopping `1/3` exactly at the photon (thesis receipts `06_alpha/sage/14`,
`10_sm_lagrangian/sage/11`, `12`; notebooks 151, 153, 154) **[T for the identities; C]**. And α⁻¹ is an algebraic number: the root above the
spectrum of an irreducible integer polynomial of degree 16 (`06_alpha/sage/15`, notebook 152) **[T]**, monic when `δ = 0`, with trailing coefficient `−3294 = −122·27` and subleading `−141 = −(122 + σ₁ + H)`.


**Link 16 — our lepton determinant is your charged-fermion Witten index at one place, and your ensemble average is it without the walk counts (notebook 140).** Your §6.3, eqs. (99)–(100), takes both oscillators of the charged pair at a prime to be fermionic and gets the index `W(s) = ∏_p (1 − 2r cos θ_p + r²) = 1/L(s)`, one four-state Fock space per prime with `(−1)^F = +1, −1, −1, +1`. Evaluate that index not on the primes but on the `H` Hecke modes of one of our levels at the single prime `2`, with `r = √2 t`, `t = 2^{−s}`, `λ_a = 2√2 cos θ_a` (Link 15's dictionary): it is exactly `det(I − tB₂(p) + 2t²I)`, and our lepton determinant `det(I − uB)` of Link 15 is that index divided by `(1 + 2t²)^H` — an identity in `ℚ(t)` at `167, 197, 263, 349`, the Fock-space sum rebuilt state by state agreeing to `1.5 × 10⁻⁶⁷` and the per-mode index to `10⁻⁷⁰` (notebook 164). So the fermionic sign that our mass equation carries (`−(c/log φ) log det(I − uB)`, one complex Grassmann multiplet) is your fermions', and the passage from your charged *pairs* to our single modes is the change of variable `u = t/(1 + 2t²)` itself, which removes the `2t²` (the Verschiebung). The sign is an identity about symmetric functions of the level's spectrum — `(Σ(−1)^k e_k u^k)(Σ h_k u^k) = 1`, the finite form of `ζ(s) Σ μ(n) n^{−s} = 1` — and not a realisation of the Möbius function: seven of the fifteen eigenvalues are negative, their product is `−27`, and the index set is finite (notebook 159) **[T]**. One more thing falls out. Your §6.2 averages `log L^{(p)}` over states at a fixed prime by Kesten–McKay and gets eq. (91), `⟨log L^{(p)}⟩ = ½(p − 1) log(1 − r²/p)`, so the log of our factor `1 − λ_a t + 2t²` (which is `−log L` per mode) is predicted to average to `−½ log(1 − t²)` at `p = 2`; we sum over the level's modes at the fixed prime `2` — the same direction — so your (91) is a prediction for our determinant, and the finite-level departure is *exactly the walk counts*: `(1/H_c) Σ_cusp log(1 − λ_a t + 2t²) + ½ log(1 − t²) = −(tr B − 3) t / H_c + t² [3/2 − (tr B² − 9)/(2H_c)] + O(t³)`, with `t²`-coefficients `1/28, 3/44, 4/56` at `167, 263, 349` (this is why notebook 84's Kesten–McKay test worked at large level). What your average throws away — the finite values of `tr B, tr B², …` — is the whole gas term of the mass equation; and the tau's level `349` is the level where `tr B = 3` exactly, so your `⟨c⟩ = 0` holds there at finite level and the departure begins at second order. **[T for the identities and the expansion; C for the numbers; I for reading our modes as your primes]**.

**Link 17 — the hopping law is your era map, and the Born rule is weight two (notebooks 141, 142).** Link 15's hopping strength `u = φ⁻ⁿ` — one 2-isogeny step costs `n log φ`, `n` the golden depth — had no mechanism. Your BKL billiard supplies a candidate and then an identity. The era map of BKL is the Gauss map `G(x) = 1/x − ⌊1/x⌋`, the epochs per era its continued-fraction digits; the golden Kasner parameter `φ = [1; 1, 1, …]` has one epoch per era, `1/φ` is a fixed point of `G` with `|G′(1/φ)| = φ²`, so its Lyapunov exponent is `2 log φ = 0.9624` — **the height rung** of Link 7, `ĥ(φ^{n+1}P)/ĥ(φⁿP) = φ²` — and among all periodic era sequences the all-ones word is the unique least-expanding one. The era-cylinder of `n` golden eras has Lebesgue measure `1/(F_{n+1}F_{n+2})`, and `φ^{−2n} F_{n+1}F_{n+2} → φ³/5` (notebook 141). Then the exact form. The golden branch `h(x) = 1/(1 + x)` is the Möbius action of the Fibonacci matrix `M = ((0,1),(1,1))`, `Mⁿ = ((F_{n−1}, F_n),(F_n, F_{n+1}))`, and its automorphy factor at the golden point is exact: `j(Mⁿ, 1/φ) = F_n/φ + F_{n+1} = φⁿ`, and `j(Mⁿ, −φ) = (−1/φ)ⁿ` at the other fixed point — the two fixed points of `M` being our golden pair `{1/φ, −φ}`, the two golden eigenvalues at the prime `2` (notebook 142, in `ℚ(√5)`, `n ≤ 30`). So `u = φ⁻ⁿ = j(Mⁿ, 1/φ)⁻¹`: **the hopping strength is the weight-one automorphy factor of `n` golden eras at the golden point.** Its square is the weight-two factor, and the weight-two factor *is* the Jacobian, `d(γz)/dz = det γ/(cz + d)²` — the identity under every weight-2 form, our golden newform included. On the cylinder that Jacobian is `(F_n t + F_{n+1})⁻²`, equal to `φ^{−2n}` *exactly* at `t = 1/φ` (the `φ³/5` above is only the ratio of that density to the cylinder's average). So `|u|² = measure` is not a postulate: an amplitude of weight one squares to a density of weight two because `j²` is the Jacobian — the amplitude is a half-density, which is what a Born rule says. For non-integer `n` (the muon's `11.08`, the tau's `16.94`) the same holds along the hyperbolic one-parameter subgroup through `M² = ((1,1),(1,2)) ∈ SL₂(ℤ)`, the geodesic flow along the golden closed geodesic of `X₀(1)` (trace `3`, discriminant `5`, length `4 log φ` in `PSL₂(ℤ)`, `2 log φ` in `PGL₂(ℤ)` where `M` itself acts — the geodesic that does *not* close on our cover `X₀(167)` because `(5/167) = −1`, the same inertness that makes the level golden; §5): `j(γ(n/2), 1/φ) = φⁿ` and the Jacobian is `φ^{−2n}` at both lepton depths and at `n_α = log_φ 137.036`, checked to `10⁻⁴⁰` at 200-bit precision. In those terms the cost per flip is half a geodesic length, `u = e^{−ℓ/2}` with `ℓ = 2n log φ`, and the height along the `ℤ[φ]`-line is a hyperbolic cosine of it, `ĥ(φⁿP) = h₁e^ℓ + h₂e^{−ℓ} = 2√(h₁h₂) cosh(ℓ − ℓ₀)`, minimum `2√(h₁h₂) = 2√(Reg/5) = 0.3160` at `n₀ = ¼ log_φ(h₂/h₁) = −0.11736` — Link 12's crossing rung is the ladder's closest approach to the geodesic's origin. What this settles: the Born-rule step is the automorphy identity, elementary, and the constant is gone. What it does not: *why* the hopping strength is the weight-one factor rather than the weight-two one, why the golden point, and why the prime `2` — your era map does not know our level. **[T for every identity, the geodesic-length and cosh forms; C for the values; I for hopping = half-density]**.

**Link 18 — what is exact at every place, what the assembled product would need, and the pencil in Lee–Yang form (notebooks 143, 144).** Two statements, kept apart, with no claim on the second. *Exact:* at every prime `q ≠ 167` our Brandt matrix `B_q(167)` gives the inverse local factor of `ζ(s)ζ(s−1)∏_f L(f, s)` at `q` — `charpoly(B_q) = (T − (q+1))·charpoly(T_q | S₂(Γ₀(167)))` by Jacquet–Langlands, checked against the modular-symbols Hecke matrices at `q = 2, 3, 5, 7, 11, 13`, hence `det(I − uB_q + qu²I) = (1 − u)(1 − qu)∏_f(1 − a_f(q)u + qu²)` over `ℚ[u]`, and numerically at `u = 2^{−s}` against the genuine `p = 2` Euler factors of the fourteen `L(f, s)` to `10⁻³⁷` at `s = 2, 3` (notebook 143). Each cuspidal factor `1 − λu + qu²` has `λ² < 4q` (Deligne, exact over the algebraic reals), so its two roots are conjugate with product `1/q` and sit on `|u| = 1/√q` *exactly*: `28/30, 32/34, 44/46, 56/58` roots at our four levels, the two Eisenstein roots `u = 1, 1/q` off it. That is the statement at one place, your local factor; it is a theorem about a finite matrix. *Not claimed:* anything about the zeros of the assembled product — which would need all finite places, the ramified place `167` (where `B₁₆₇` is an Atkin–Lehner involution and the factor has degree one), the archimedean factor, and the analytic continuation; none of it is in a finite determinant and none of it appears in this note. The one-place statement has a shape you will recognise: the pencil obeys `det(I − uB_q + qu²I) = q^H u^{2H} det(I − (qu)⁻¹B_q + q(qu)⁻²I)` exactly — coefficientwise `c_{2H−k} = q^{H−k} c_k` — so it is **self-inversive** about the circle `|u| = 1/√q` (seven `(p, q)` pairs, a two-line identity), and `det(I + uB_q + qu²I)` has all-nonnegative integer coefficients, `1, 4, 13, 34, 77, 162, …, 2¹⁵` at `(167, 2)`. Self-inversivity alone pairs the zeros `u ↔ 1/(q ū)` about the circle — the Eisenstein pair is exactly such a pair *off* it — and it is Deligne's bound, factor by factor, that plays the part your ferromagnetic couplings play in Lee–Yang: no zeros inside, hence all on the circle (notebook 144). So the one-place statement is a Lee–Yang theorem for a partition function whose zeros are pinned by an inversion symmetry plus a one-sided exclusion; the corpus's Ising object at the same level (`J₁₆₇ = (B + Bᵀ)/6`, notebooks 21 and 144) is a different polynomial with its own circle: degree 15, transcendental coefficients, all fifteen zeros on the unit circle, where the pencil has degree 30, integer coefficients, and 28 of its 30 zeros on `|u| = 1/√2` with the two Eisenstein zeros off it. The second ingredient has a form in our Lean corpus — `no_zeros_outside_of_no_zeros_inside` with `zeros_on_unit_circle` in `ClassicalRH/LeeYang/Proof.lean` — which is what makes 'Deligne in the ferromagnetic role' a statement rather than an analogy. **[T for the factorisation, the circle and the functional equation; C for the numbers and the coefficient census; I for the Lee–Yang reading]**.

**Link 19 — Borcherds' products at our level are supported on your universes (notebook 145).** Our earlier record (thesis Chapter 13 §13.3, from `fresh_start/76`) is that the level-167 Borcherds products carry the principal-part indices `{2, 3, 7, 11, 12}` and the level-163 ones carry `{15}` — five of our integers against one, noted as a witness without a mechanism. The mechanism is Link 5's dichotomy. Borcherds' index is a *norm* `m` indexing a Heegner divisor `H(m)`, not the Gross–Zagier condition `167` split; read as a discriminant in either convention (`D = −m` or `−4m`) every one of the five is **inert** at `167` — `(D/167) = −1` for `−2, −3, −7, −11, −12` and for `−8, −12, −28, −44, −48` — so by Deuring they are your CM universes on our object, and by Kohnen's sign condition (Link 10) exactly the discriminants where `g₆` vanishes; four of the five are literally the CM discriminants of the supersingular locus at 167 (`−3, −7, −11, −12`) and the fifth is `−8`. The one level-163 index, `15`, is **split** at `167`, and `D = −15` is the rung `+1` of the golden ladder (Link 7: `c(15) = −φ`). So the singular theta lift at our level has its divisors on your universes, the twists that keep the central zero, and at the neighbouring level on a Heegner rung, a twist that lifts it. The index sets themselves are taken from our earlier computation and not rebuilt here; the Kronecker symbols are exact and were recomputed twice. **[C for the symbols; T for Deuring and the sign condition; I for the reading]**.

I put the sentence in bold at the top because it is the first statement I know of that has your objects and ours as
the two halves of one classical theorem, with every number on the page.

## 3. The thirty-six, the forty-eight, and the dimension-zero sector

**Your numbers, reproduced from your printed coefficients (notebook 01).** Taking the anomaly-cancellation
system of 2021b (eqs. 13, 16a, 16b) and the beta-function weights of 2025 (eq. 12) as printed, the nullspace over
ℚ has rank one and is the ray `(n₁ : n_{1/2} : n₀ : n'₀) = (1 : 4 : 0 : 3)`; with `n₁ = 12` it is `(12, 48, 0, 36)`;
`β_{1/G}` evaluated on it has weight 36; `G̃* = π/3` **[C]** (`notebooks/01_btv_nullspace_from_papers.sage`). Nothing
of ours enters this paragraph; it is your fixed point, recomputed from your papers rather than from a slide.

**Where the same integers live on the operator — two computation-grade faces and one reading.**

- *Face 1 (the orientation module).* Sage's `BrandtModule(167, 2)`, the Brandt module with auxiliary level 2
  that carries the orientation data of the quaternion order, is 42-dimensional, `42 = 1 + 28 + 13`: one Eisenstein
  mode, fourteen cuspidal and fourteen mirror-cuspidal modes, and thirteen orientation modes at `λ = ±1`, which split
  `(6, 7)` at 167 (and `(8, 8), (10, 11), (15, 15)` at the three particle levels) **[C]**. Then `42 − 6 = 36`. Our own
  text says plainly that the `6 + 7` is an eigenvalue-multiplicity statement, not a geometric partition of the 42
  basis classes; the reading "36 non-interface modes" is **[I]**.
- *Face 2 (the tower of involutions).* At each of the four levels `p ∈ {167, 197, 263, 349}` the level-`p` Hecke
  matrix `U_p` is an involution commuting with `T₂`; its eigenspace dimensions are `(N₊, N₋) = (13, 2), (11, 6),
  (18, 5), (18, 11)` **[C]** (`notebooks/05_atkin_lehner_trace_split_tower.sage`, same construction as our
  receipts). The sums are `ΣN₋ = 24`, `ΣN₊ = 60`, `Σ(N₊ − N₋) = 36`. (The traces of `T₂` on the two sectors are
  `(+5, −1), (3, −2), (4, −2), (8, −5)`; the `−1` at 167 is `1/φ − φ` exactly.)
- *Face 3 (the class numbers).* `h(ℚ(√−p))` at the four levels is `11, 10, 13, 14`, sum 48; by Moore's `N(D) = h(D)`
  this is a count of U-duality-inequivalent BPS configurations across the tower **[C for the sum; I for the
  reading]**.

**Your beta functions and our spectral action are the same expansion on two operators.** Your gravitational beta
functions (2025, eq. 12) are the heat-kernel coefficients of the one-loop effective action of free conformally
coupled matter, weighted by the field content: `β_{Λ/G} = n₀ − 2n_{1/2} + 2n₁ + 2n'₀` is the `Λ⁴` (`a₀`) term,
which vanishes at `(12, 48, 0, 36)` because `24 + 72 = 96 = 2 × 48` — bosonic and fermionic degrees of freedom
balance; `β_{1/G} = n_{1/2} − 4n₁ + n'₀ = 36` is the `Λ² ∫R` (`a₂`) term; `β₁, β₂` are the Weyl² and Euler (`a₄`) terms,
the `c` and `a` anomalies **[T, your equations]**. The Chamseddine–Connes spectral action `Tr f(D/Λ)` of any
spectral geometry has the same three terms — cosmological constant, Einstein–Hilbert, `Weyl² + Euler + R²` plus
the Yang–Mills and Higgs sectors **[T]**. On our side the operator is the substrate itself, and its Seeley–DeWitt
coefficients are the non-backtracking closed-walk counts: `a₀ = 15 = H(167)`, `a₂ = 20 = σ₁S`, `a₄ = 38`,
`a₆ = 144 = Z_A²` **[C]**, with the Einstein–Hilbert
coefficient `20` and the Ricci scalar identified with the spectral gap (`r = 0.90` over 281 cells, `0.99` at 167)
**[C]** + **[I]**. So: your `36` is the `a₂` coefficient of the *matter loops* at the fixed point that kills `a₀` and
`a₄`; our `20` is the `a₂` coefficient of the *vacuum operator*, whose `a₀ = 15` and `a₄ = 38` do not vanish and
are the cosmological-constant and gauge sectors of the same expansion. Those are different quantities on the same
axis, and I do not equate them. What the axis gives you: the nine identities between our operator and Connes'
finite geometry `F` (`dim A_F = 1 + 4 + 9 = 14 = dim G₂`; sixteen Hilbert-space dimensions per
generation `= 240/15`; three generations; Yukawa traces as walk counts) **[C]** put the Weyl-invariant Standard
Model you write with a dilaton (2018, Annals) and the spectral-action Standard Model on the same finite object —
a reading **[I]**, and a place where your conformal Wick rotation and Connes' `χ ≥ 0` would meet.

The equation of Face 2's 36 with your `n'₀`, and of Face 3's 48 with your `n_{1/2}`, is a reading **[I]**. What is
not a reading: your two integers are each reached on our side by an exact count on an object that knows nothing
of gravitational renormalisation, and the ratio `n'₀/n₁ = 3` and `n_{1/2}/n₁ = 4` are, on our side, the colour count
and the trace of the operator — and, as the June note had it, the legs of the `(3, 4, 5)` triangle read off the
extremal-Kerr orbit radii `{1, 2, 4, 9}M` of the cell (§1), the same two integers by a third route **[I]**.

**The dimension-zero field.** Your `(□φ)²` scalar is, in our reading, the four-derivative sector carried by the
golden pair `{1/φ, −φ}` of `B₂(167)` — the roots of `T² + T − 1`, the only cuspidal eigenvalues in `ℚ(√5)`, with
perfect-square energy `Σ (q + 1 − λ)² = 27 = n_c³ = |det B₂(167)|` **[C]**. Our tilt is `1 − n_s = 1/(σ₁ b) = 1/28`,
i.e. `n_s = 27/28 = 0.9643` against Planck's `0.9649 ± 0.0042` **[C]**; yours is `n_s − 1 = −7α₃/π = −0.042` from the
dimension-zero field's own loop with the trace anomaly. Same field named on both sides, two different reasons for
the tilt — a mechanism on yours, a count on ours — and both inside Planck's band. I do not write "hence `n_s ≈ 1`";
the honest sentence is that the field you need for the tilt is the field our operator carries as its golden sector,
and that the number 27 is its energy on our side and `7α₃` is its loop on yours.

The Wick rotation your fixed point needs to be the *conformal* one, `a → −ia_E`, has an arithmetic face on our
side: the Elser–Sloane fold of the 240 roots of `E₈` onto two shells, norms `4` and `4φ²`, exchanged by the Galois
involution `√5 → −√5` with field norm exactly 16 **[C]** (attachment 2 of the August note). Yours is an analytic
rotation of the scale factor; ours is the Galois involution of `ℚ(√5)` on the root lattice. Both reach the Euclidean
sector by an involution; I claim nothing stronger than that sentence.

**Two of your smaller questions, one line each.** *Q7, the composite Higgs:* your `n₀ = 0` is, in our
reading, the same statement as its own — no propagating Klein–Gordon Higgs; the Higgs is a lattice rigidity and the
photon is the Goldstone mode, the kernel of `H = 3I − B` with `ω² = 3 − λ = 0` — **[I]**; nothing on our side gives the
weak scale by dimensional transmutation. *Q9, `n_s` as a scaling dimension:* on our side the tilt is a fixed rational,
`1 − n_s = 1/28`, so it is a constant scaling dimension by construction, with no running and no higher orders to
compute **[I]**; that is a limitation as much as a prediction, and your 30-decade question is one we cannot address.

**Three generations, by a second route (notebook 39).** Your anomaly conditions force `n_{1/2} = 4n₁ = 48 = 3 × 16`
— in your words, "precisely four times as many Weyl fermions, i.e. three standard model generations" (2021b) — and
in 2018 you close by saying that a deeper understanding of the quark `Z₂` and strong CP "will likely require new
insights into the origin of the three generations." Here is an insight from the other end, which arrives at three
without passing through the anomaly. Take the class number of the quaternion order at each level minus the vacuum's:
`ΔH = H(p) − H(167)` is `2, 8, 14` at the three particle levels `197, 263, 349` — an arithmetic progression of step
`Z_B = 6` whose three terms are the orbit-b trace, `rank E₈`, and `dim G₂` **[C]**. Those three integers are the
dimensions of the chain `G₂ ⊂ Spin(7) ⊂ Spin(8)` read as gaps, `14, 21, 28`; the traces of the operator at the four
levels are `4, 1, 2, 3`, the vacuum's four capping the three; and a fourth generation would need `ΔH = 20 =
dim Spin(8) − rank Spin(8)`, which exhausts the rotation algebra and leaves nothing to break **[I]**. Three
independent countings on our side reach three, and yours reaches three from the trace anomaly. That is the kind of
agreement I would want to test rather than admire, which is question 22.

**Christoph's question, which I think has a clean answer here (notebook 44).** In the 2023 paper you name the
boundary effects at the bang on the dimension-zero correlators as an open item, citing the work on boundaries in
free higher-derivative conformal field theories. Our object acquires a boundary the moment the flow acts: the
surgery cuts three edges, and the surviving core is no longer regular — three of its twelve vertices have degree two
where the cut was made **[C]**. So the question can be asked directly: does the dimension-zero sector feel that
boundary? It does not. The golden polynomial `T² + T − 1` divides the characteristic polynomial of the core as well
as of the full graph, so the four-derivative sector survives the cut with *the same two eigenvalues*, and its
four-derivative energy `Σ(q + 1 − λ)² = 27` is identical before and after **[C]**. The massless mode, by contrast,
does feel it: the photon is the constant vector with eigenvalue exactly `3` on the flat graph and the Perron vector
with eigenvalue `2.9005` on the core. On this object the dimension-zero sector is boundary-insensitive and the
massless mode is not — which is the opposite of what I would have guessed, and is a statement your boundary-CFT
machinery could check or refute in the continuum.

**Two smaller ones, in passing.** *Higher orders in the tilt (2023).* Your `n_s − 1 = −7α₃/π` is one
loop of a perturbative series in a measured coupling, and higher orders are what you would need next. We do not
have loop orders, and the reason is structural rather than a dodge. Our coupling is an integer plus a polynomial:
the backbone `137 = N_{B₆} − b` is theorem-grade, both terms produced by the single quadratic `T² + T − 1` through
two different evaluations — the Chebyshev walk recursion and the Hashimoto discriminant **[T]**; the correction is
`Tr[B(βI − B)⁻¹] = βP′(β)/P(β) − 15`, the log-derivative of the characteristic polynomial, which is *exact and
terminating* — a closed rational function, not a truncated series **[T]**; and the last term is the unique integer
solution of an eight-constraint system with `det A = −768 ≠ 0`, machine-checked, with no free parameter to tune
**[T]**. The whole thing is a Banach fixed point, contraction constant `1/5808`, converging in three iterations to
`137.035999084000` against CODATA's `137.035999084(21)` **[C]**. There is no loop order because there is no series
being truncated; the resummation is the fixed point, in closed form. Two things follow that I want to state
plainly. First, fifteen digits is where we stop quoting, not where the object stops: the iteration at 256 and at
512 bits agrees to sixty digits, so the fixed point is a definite real number computable to any precision, and we
truncate at fifteen only because that is where CODATA is **[C]**. An asymptotic loop series has no such property.
Second, and this is the sharper test of the two approaches: the same machinery gives the anomalous magnetic
moments. `a_e`, `a_μ` and `a_τ` are roots of polynomials of degree `H(p) + 1 = 18, 24, 30` at the levels
`197, 263, 349` **[C]**. The electron's `a_e` is the most precisely computed quantity in physics *by loop
expansion* — five loops, twelve thousand diagrams — and here it is the root of a degree-18 polynomial over
`ℚ(α, π)`. That is the concrete form of the difference between the two methods.

Applied to the tilt this gives `n_s = 27/28 = 0.9642857` at `0.146σ` from Planck, against your one-loop `0.9579`
at `1.67σ` **[C]** (notebook 46). I also ran the resolvent term for the tilt: it moves the value to `0.9645473`,
`0.084σ`, a shift of `2.6 × 10⁻⁴` — unmeasurable, which is what a converged quantity looks like rather than a
missing loop **[C]**. What we do not have for the tilt is the third term, the digit system; for the coupling it is
forced by that determinant, and for `n_s` nobody has solved it **[open]**.

*The trace anomaly (2018).* Your one-loop `a` and `c` brackets vanish at
`(0, 48, 12, 36)`, as recomputed in §3; the same expansion on our side has coefficients `15, 20, 38, 144` which do
not vanish, because they are the vacuum operator's rather than the matter loops' **[C]**, with the Chamseddine–Connes
gravitational coefficients coming out as `C² = n_c Z_B = 18`, `R*R* = β₀ = 11`, normalised by `h(E₈) = 30` **[C]**.
There is also an anomaly of a second kind on our side, and it carries your integers. `E₂` is quasimodular, not
modular, and its `S`-transform anomaly coefficient is exactly `12 = Z_A` — verified to `10⁻⁵⁷` at two points
**[T; C for the check]** (notebook 45). In our sphere-packing work the `S`-transform coefficients of Viazovska's
`φ₀` come out `(12, 36) = (Z_A, n_c Z_A)`, which are two of your four integers, and the same `(12, 48, 36)`
coincides with our surgery counts — twelve in the core, `3 × 16 = 48` roots on the shed, `36 = n_c Z_A` **[C for
the counts; I for reading them as one thing]**. I would not push that further than saying both sides call these
numbers anomaly-cancellation content. What I do not have is the other half of your question — back-reaction through
complex classical solutions.


## 4. The two-sheeted scale factor read as an elliptic curve, and where its j-invariant lands

**The curve.** Your scale factor `a(η) = α sn(βη, m)` (2021, eqs. 5–7) is a Jacobi elliptic function, hence a
meromorphic function on the elliptic curve `y² = (1 − x²)(1 − m x²)`. With your modulus equation
`(1 + m)²/m = x`, `x ≡ (3κ)²/(λr)`, one has `1 − m + m² = (x − 3)m` and `(1 − m)² = (x − 4)m`, so

`j(x) = 256 (x − 3)³ / (x − 4)` **[T, elementary; Gröbner-checked in notebook 03]**.

The pole `x = 4` is your Einstein-static boundary `r = r_s = 9κ²/4λ`, where the instanton's branch points annihilate
and `S_g = 0`. The three cosmological parameters with a given `j` always sum to 9. Two values are special:

- `x = 0`, the flat universe: `j = 1728`, the lemniscatic curve with complex multiplication by `ℤ[i]`. Your constants
  `C = 8K(½)/√3` and `D = 2^{1/4}Γ(¼)²/(3^{3/4}π)` (2022a, eq. 5 and fn. 26) are its periods:
  `K(−1) = Γ(¼)²/(4√(2π))`, `K(½) = Γ(¼)²/(4√π)` to 25 digits **[C]**.
- `x = 3`: `j = 0`, the hexagonal curve with CM by `ℤ[ω]`.

**Where they land.** A CM curve reduces to a supersingular curve at `p` exactly when `p` is inert in its CM field
(Deuring): `j = 1728` when `p ≡ 3 mod 4`, `j = 0` when `p ≡ 2 mod 3`, both when `p ≡ 11 mod 12`. `167 ≡ 11 mod 12`.
On `B₂(167)` these are the two cells with extra automorphisms: vertex 0 is `j = 1728` (`|Aut| = 4`, the four
Gaussian units as its lattice's minimal vectors, Gram determinant `167²`), vertex 11 is `j = 0` (`|Aut| = 6`, twelve
minimal vectors) **[C]**. So: your flat universe is our Gaussian cell and your `x = 3` universe is our Eisenstein cell. Your time is complex — the torus of the scale factor lives in complex conformal time, and the two sheets are related by `i ↔ −i` — and on the object that complex time is a lattice: the Gaussian cell *is* `ℤ[i]`, its extra automorphism `η → iη` is the Wick rotation, and `i ↔ −i` is the Galois conjugation of that cell, which on the digit rows of §4c inverts the Wick map `c_k → i^k c_k` and fixes our time reversal `c_k → (−1)^k c_k`, the Wick map squared **[T for the algebra on `ℤ/12`; I for the reading]**.
In our chapters those two cells are the ones the Ricci flow sheds from the twelve-vertex core (`15 = 12 + 3`), the
ones carrying the Wilson–Dirac kinetic term, and the Gaussian one is where the Bekenstein `1/4` is read off the
minimal-vector count — all of those are readings **[I]**; the membership is a computation.

**The class-number-one cosmologies.** Solving `j(x) = j_D` for the thirteen class-number-one discriminants gives
rational `x` at `D = −3` (`x = 3`), `−4` (`x = 0` and `9/2`), `−7` (`63/16`), `−8` (`8`), `−16` (`36`), and irrational
or unphysical `x` otherwise; the three Heegner giants `−43, −67, −163` have their real root at the pole `x ≈ 4`.
At 167, every `D` with `(D/167) = −1` — the ten with `|D| ≤ 28` — reduces to a vertex of the graph; the three giants
split and do not **[C]** (notebook 03). The residue of `j(−163)` at 167 is `60`, which is not a supersingular
value, so the attractor-modulus statement holds for the ten inert discriminants and not for the three giants.

**Across the tower** (notebook 06): both CM cells are present exactly at the levels `p ≡ 11 mod 12` — 23, 107, 167,
263; the electron level 197 loses the Gaussian cell, the tau level 349 loses both. And 167 is the smallest prime
inert in all six imaginary quadratic fields of class number one below the giants (`ℚ(√−1), ℚ(√−2), ℚ(√−3),
ℚ(√−7), ℚ(√−11), ℚ(√−19)`); the next is 887; the "all six inert, all three giants split" pattern occurs next at 12143
**[C, exhaustive to 20000]**. So 167 is the smallest prime at which every rational CM cosmology of your family
(`x = 0, 3, 63/16, 8, 36`) is a vertex of the graph. That is a characterisation of the level on your objects, not a
derivation of physics, and it is Deuring's theorem at work: which CM curves are supersingular at `p` is fixed by the
splitting of `p`, with density `1/2` per field, so "all six inert" has density `1/64` and 167 is simply the first.
I give it as the arithmetic fact it is, not as a statistical signal.

**Honest negatives.** The golden modulus `x = 5` (`m = φ^{±2}`) gives `j = 2048 → 44`, not supersingular; nothing at
`x = 1, 2, 9, 16` is. Nothing in this section touches the *dynamics* of your solution; our chapters have no
cosmological `a(η)` derived from the Brandt data (§9).

**A sentence, marked as a reading.** If the identification "the cosmological modulus `m` is the modulus of a cell"
means anything, it predicts that the special cosmologies are the CM points, and the CM points that survive
reduction at the level are the two cells our chapters have been calling the crystallographic seeds. **[I]** (The
chirality carrier itself, the golden pair, has zero amplitude on exactly those cells — §4c, notebook 89 — so
"chiral" is the wrong word for the cells and I do not use it.)


## 4b. The bang — your mirror through `a = 0`, our floor before it

**Your bang is a point the universe passes through; ours is a floor it never reaches.** Your scale factor is odd,
`a(−η) = −a(η)`, the two sheets are glued at `a = 0`, and the bang is regular because the matter is Weyl-invariant
and the singularity is a free boundary with a timelike normal (2018; 2021; 2026a). Nothing of ours passes through
zero. The operator's spectrum splits by sign into `(8, 7)` at 167 — the Krein inertia of §2 — and the two halves
behave oppositely in the resolvent `Z(q) = Π_λ 1/(1 − qλ)` — the operator's own generating function, not
Hartnoll–Yang's Euler product, which §4c keeps distinct: the eight positive modes have poles,
the first at the photon `λ = 3`, `q = 1/3`, and condense; the seven negative modes have `1/(1 + q|λ|) < 1` for every
`q > 0` and never do **[T for the inequality; C for the split and the pole]** (notebook 35). Read as cosmology
**[I]**: gravity is the condensation of the eight, and the seven are a floor that cannot collapse — a repulsion that
grows as the scale shrinks. Modelled the simplest way, as an Einstein–Cartan-type spin–torsion term `−ρ_S a⁻⁶` in
the Friedmann equation, `H² = 0` at `a_min = (ρ_S/ρ_m)^{1/3}` with `ä > 0`, and below `a_min` the contracting branch
has no real solution — a bounce **[computation, toy model]**. `ρ_S` from the operator is not derived; that is the
honest boundary, and §9 says so again.

**The curvature cannot diverge, independently of any dynamics.** On our side the Ricci scalar is read as the
spectral gap `3 − λ` (§3), and Deligne bounds the gap: `3 − λ_min ≤ 3 + 2√2 = 5.83`, with `5.55, 5.63, 5.57, 5.60`
at the four levels **[T for the bound; C for the values; I for curvature-as-gap]**. An infinite-curvature
singularity is not avoided by a mechanism here; it has no representation on the object. This is the sentence of the
June note in its proper place: the Ramanujan gap is what keeps the approach to the bang from being BKL-chaotic, and
the primon gas condenses before any singularity is reached; the ordered collapse that remains is the jitterbug of
§5b **[I]**. The dynamical turn-around
and the kinematic cap are read as one event, the bounce sitting at the lattice-scale curvature **[I]**.

**One sector, four faces — and it is your ghost sector.** The seven negative modes are, at once, the
Pontryagin-negative sector `Π₇` of §2 (the four-derivative ghost sector that `J` decouples), the frustration
`b = 7 = σ₄(orbit-a)` of the golden pair, the floor that stops the collapse, and the torsion-like repulsion of the
toy model **[I]**. In your language: the sector your hidden ghost parity keeps unitary is, on our side, the sector
that prevents the singularity. And the involution that on your side swaps the sheets through `a = 0` has an exact
arithmetic face here: the Galois conjugation `√5 → −√5` sends `1/φ` to `−φ`, carrying the golden mode from the
condensing half of the spectrum to the floor **[C]** (notebook 35). Your mirror exchanges the sheets at the point
where `a` vanishes; ours exchanges the two halves of a spectrum that never vanishes. That is the difference I would
ask you to look at (question 18).

**The scale, labelled.** With the lattice spacing read as the Planck length through `m_Pl = m_e φ¹⁰⁷ √(27/25)` (§8b, a
postdiction to 0.03%), the floor sits at the Planck epoch; the `8πG` normalisation is open **[I]**.

**Your own sentence on bounces, and where we stand against it.** Your 2018 letter says bounces with `a_min > 0`
are "misguided", and your free boundary excludes Kasner/BKL and admits conformally regular geometries (2026a). We
are on the other side of that sentence: the fifteen-cell lattice has a bounded spectrum, the curvature is capped by
Deligne, and the toy dynamics turns around at a finite `a_min` rather than passing through zero **[C for the cap;
toy for the dynamics]**. I put it in front of you as a difference, not as a claim to have settled it; question 18
asks whether your free-boundary condition can be posed at a floor.


## 4c. The singularity as a boundary — your free boundary, Hartnoll's banner, and the graph

Three programmes now put data on the singularity. Yours: the bang is a free boundary, the coframe varied there,
`Kⁱ_j μ_t → 0`, no BKL, conformally regular geometries admitted (2026a). Blacker–Hartnoll (arXiv:2604.02514): the
on-shell action of an eternal AdS black hole as a function of field data on all four boundaries — left, right, and
the *future and past singularities* — obeying Hamilton–Jacobi in each argument, with the interior dynamics BKL on the
`SL(2, ℤ)` billiard and, in the quantum version, a four-sided path integral that is Hartle–Hawking with the
singularities as boundaries **[T for their construction]**. Ours: the interior is not a continuum to be
reconstructed or removed; it is the fifteen cells, and the modes trapped inside the ergosphere are the wild sector
(§1). I put the three side by side because two things follow that neither of the other two says.

**The sharpest item first.** Hartnoll's
billiard is not an analogy for a domain — it *is* a domain. In their words, for four-dimensional gravity
"the billiard domain is half of the fundamental domain of `PSL(2,ℤ)` acting on the hyperbolic plane `ℍ²`"
(Hartnoll–Yang §1; De Clerck–Hartnoll–Yang §1.1 repeat it). That domain has exactly **two orbifold corners** —
the elliptic points `τ = i` of order 2 and `τ = ρ = e^{iπ/3}` of order 3, with `j = 1728` and `j = 0` **[T]**.

Your cosmologies are *points* of that same domain. `a(η) = α·sn(βη, m)` is a meromorphic function on an
elliptic curve, so each of your solutions is a point of `X(1)`; and solving your own modulus equation
`(1+m)²/m = x` at your two special values gives `m = −1` (flat) and `m = e^{±iπ/3}` (`x = 3`), which are
`τ = i` and `τ = ρ`, i.e. `j = 1728` and `j = 0` **[C, notebooks 03, 80]**. So:

> **your two special cosmologies sit exactly at the two corners of Hartnoll's billiard.**

I want to be careful about what kind of statement that is, because the interesting part is that it is *not* a
coincidence. `j = 0` and `j = 1728` are the only elliptic curves with **extra automorphisms**, and an elliptic
point of `X(1)` is *by definition* a point with extra automorphisms — the fixed points of the finite-order
elements of the modular group, which are exactly the corners of the fundamental domain. You single those two
out because they are the CM cosmologies; the billiard has corners there because the same automorphisms are its
symmetry group's finite-order fixed points. One condition, read twice, by two programmes that do not cite each
other **[T for the equivalence; the reading that it matters is mine]**.

Our object enters as the **cover on which those corners unfold**. `X₀(167)` is a degree-`(p+1) = 168` cover of
`X(1)`, and `Γ₀(167)` has `ν₂ = ν₃ = 0` — no elliptic points at all — because `167 ≡ 11 (mod 12)`, which is
Condition 1 of §5 arrived at independently **[T, C]**. So the two corners of the billiard become ordinary
points upstairs, and by Deuring both reduce mod 167 to **supersingular** `j`-invariants: `1728 → 58` and
`0 → 0`, the two cells of §4 **[C]**. Three programmes, three levels of one curve — you at two points of
`X(1)`, Hartnoll on the domain `X(1)`, us on the cover `X₀(167)` where those points unfold into cells.

What this does *not* give, stated so it is not read as more: no dynamics passes between the three. Hartnoll's
waveforms are weight-zero **Maaß** forms on the base with the Ramanujan bound assumed (their eq. 12); ours are
weight-2 *holomorphic* forms on the cover with Deligne's theorem; covering does not relate the two, and I make
no claim that it does. Nor do I claim that your cosmologies sitting at the billiard's *corners* — the
finite-order fixed points of a chaotic dynamics — means anything physically. That is the question this raises, and
it is question 29; what the location does mean — the walls, the two moduli of your flat universe, the boundary
condition — is taken up in the blocks that follow, and in questions 30 and 31.

Receipt `notebooks/80_three_programmes_on_one_curve.sage`: the elliptic points and their `j`-values, your
modulus equation solved, the index `168`, `ν₂ = ν₃ = 0`, and both reductions supersingular.

**Chasing that one step further, because the corners are not decoration — they carry a term in the spectrum.**
The elliptic points are the fixed points of the finite-order elements of `PSL(2,ℤ)`, and there are exactly three
such elements up to conjugacy. Explicitly **[C, notebook 81]**:

| element | order | fixed point | `j` | cone angle of the quotient |
|---|---|---|---|---|
| `S = (0 −1; 1 0)` | 2 | `τ = i` | `1728` | `π` |
| `TS` | 3 | `τ = e^{iπ/3}` | `0` | `2π/3` |
| `ST` | 3 | `τ = e^{2iπ/3}` | `0` | `2π/3` |

(`j(i) = 1728.000000` and `|j(e^{iπ/3})| = 2.4 × 10⁻¹²⁴` at 140-bit precision.) So the corners are conical
singularities of the billiard *domain* — the two places where the quotient is not a manifold.

That matters for Hartnoll's spectrum specifically, because those are exactly the points that contribute the
**elliptic term of the Selberg trace formula**. The formula that computes the eigenvalues of his billiard
decomposes as identity + elliptic + hyperbolic + parabolic, and the elliptic contribution is a sum over the
elliptic conjugacy classes — over your two cosmologies, weighted by their orders 2 and 3. Whether the term is
there at all is a congruence condition on the level: `ν₂ = 0` iff `(−1/p) = −1` iff `p ≡ 3 (mod 4)`, and
`ν₃ = 0` iff `(−3/p) = −1` iff `p ≡ 2 (mod 3)`, so both vanish exactly when `p ≡ 11 (mod 12)`. Measured
**[C, notebook 81]**:

| `p` | `p mod 12` | `ν₂` | `ν₃` | elliptic term |
|---|---|---|---|---|
| 23 | 11 | 0 | 0 | **vanishes identically** |
| 67 | 7 | 0 | 2 | present |
| 107 | 11 | 0 | 0 | **vanishes identically** |
| **167** | **11** | **0** | **0** | **vanishes identically** |
| 173 | 5 | 2 | 0 | present |
| 181 | 1 | 2 | 2 | present |
| 197 | 5 | 2 | 0 | present |
| 263 | 11 | 0 | 0 | **vanishes identically** |
| 349 | 1 | 2 | 2 | present |

> **The two points that are your cosmologies, and that supply the elliptic contribution to the spectrum of
> Hartnoll's billiard, contribute nothing at our level.** At `167` the trace formula carries identity,
> hyperbolic and parabolic terms and no elliptic term at all.

This is not a new selection condition. The congruence `p ≡ 11 (mod 12)` is our Condition 1 (§5), derived there from
Deuring — both `j = 1728` and `j = 0` must reduce to supersingular curves so that the two special cells exist.
The elliptic-term criterion is *the same Legendre symbol*: `j = 1728` is supersingular mod `p` iff
`(−1/p) = −1` iff `ν₂(Γ₀(p)) = 0`, and `j = 0` is supersingular iff `(−3/p) = −1` iff `ν₃(Γ₀(p)) = 0`. Both
columns say one thing — the CM field (`ℚ(i)`, resp. `ℚ(√−3)`) is nonsplit at `p`. Nonsplit means the extra
automorphism has no ordinary lift, so the reduction is supersingular (Deuring); nonsplit also means
`Γ₀(p)` picks up no elliptic point of that order, so that conjugacy class drops out of the trace formula
(Selberg). Verified in both directions at twelve levels, `23` through `349`, with no exceptions
**[C, notebook 82]**.

So the honest statement is sharper than "a seventh condition": **the condition that gives us our two special
cells, and the condition that removes your two cosmologies from the elliptic term of Hartnoll's spectrum, are
one condition** — arrived at by two programmes for two reasons, joined by the splitting of a single quadratic
field rather than by a coincidence of small numbers. Among our three genus-14 candidates it reads as
`173 ≡ 5` and `181 ≡ 1 (mod 12)`, so both keep an elliptic term and `167` alone kills both — which our
Condition 6 table already displays as a `mod 12` column without saying why it should matter on your side.

**The limit of the statement.** It does not follow that your cosmologies, sitting at fixed points, are non-chaotic
and that you and Hartnoll are therefore both right. An elliptic point is fixed by an element of the *modular group*, not by the *geodesic flow*; it is a conical
singularity of the domain, not a periodic orbit. Nothing above says a trajectory there behaves
non-chaotically. What is established is the location, the symmetry that puts your two solutions there, the
spectral term they carry, and the level at which that term is absent. **Question 30: does the vanishing of
the elliptic term at `p ≡ 11 (mod 12)` have a reading on your side — is there something about the CM
cosmologies that a level with no extra automorphisms is supposed to remove?**

Receipt `notebooks/81_elliptic_term_and_the_corners.sage`: the three fixed points verified with their orders
and `j`-values, the cone angles, the nine-level `ν₂`/`ν₃` table with both Legendre-symbol criteria, and the
index/genus at 167.
Receipt `notebooks/82_deuring_equals_elliptic_count.sage`: Deuring supersingularity and `ν₂`, `ν₃` computed
independently at twelve levels and shown to be the same Legendre-symbol condition in both directions.

**The corners were the first stitch. Re-reading your papers and Hartnoll's from the text, the seam runs the whole
length of the three programmes, and I want to lay it out in full with tiers, because most of it is theorem.**
One moduli space, `X(1)` and its cover; one trace formula on it; and each programme's physics is one of that
formula's four terms. Notebooks 83, 84, 85.

*Your whole real family lies on the walls of Hartnoll's billiard* **[T]**. `j` is real exactly on the fixed
set of `τ → −τ̄`, which is the boundary of the fundamental domain and is Hartnoll's parity `x → −x` (his eq. 8).
Your `j(x) = 256(x−3)³/(x−4)` is real for real `x`. So every real-parameter cosmology of your two-sheeted
family is a point on his billiard's boundary, not only the two CM ones. Notebook 83 traces it: `0 < x < 3` runs
along `|τ| = 1`, `3 < x < 4` along `Re τ = ½`, `x > 4` along `Re τ = 0`, with the corners at `x = 0, 3` and the
second `D = −4` root `x = 9/2`, and the cusp at `x = 4`, your Einstein-static boundary. In Hartnoll's own
change of variables (his eq. 3) those walls are, respectively, `β₂ = β₃`, `β₁ = β₂` and `β₁ = 0` — the two
symmetry walls and the curvature wall of BKL — and their meeting point `τ = ρ`, your `j = 0`, `x = 3`, is the
**isotropic configuration** `β₁ = β₂ = β₃`, the only one in the billiard **[T, symbolic]**.

*So Hartnoll's BKL wavefunctions vanish identically on every one of your real cosmologies* **[T, on the moduli
space]**: his modes are odd Maass forms with Dirichlet conditions on the walls, and the walls are where your
family lives. That is, I think, the reconciliation of your "the free boundary excludes BKL" with his "BKL is the
near-singularity dynamics", and it is not dynamical: your condition selects the real locus, and his sector is
odd under the reflection that fixes it. Your universes are the nodal set of his end-of-time states. The one
step that is physics rather than theorem: your `τ` is the period ratio of the torus on which `a(η)` is doubly
periodic — a modulus of complex time — and his `τ = x + iy` is the conformal shape of the spatial three-metric
at a point — a modulus of space. That both are points of `X(1)` is a theorem; that they are the *same* point
for one universe is an identification, and it is the identification our chapters make when they call the golden
fold the Wick rotation (§6). Two paragraphs down it dissolves — the two moduli are two numbers and we have both —
and what survives of it is question 31.

*Hartnoll's parity is the root number, which is our sheet swap, which is your CPT sign.* For level-1 Maass
forms the parity under `τ → −τ̄` equals the sign of `Λ(s) = ±Λ(1−s)`; Hartnoll's eq. 18 is the odd case. I read
the sign off the data rather than assuming it (notebook 85): for the first odd and first even Maass forms of
`SL(2,ℤ)` (LMFDB 1.1, `r = 9.5337…`, and 1.3, `r = 13.7798…`, a thousand rigorous coefficients each), the
completed `L`-function tested against all four `(parity, ε)` with Dokchitser's functional-equation residual at
40 digits lands on `(odd, −1)` at `10⁻¹⁸` with the next hypothesis `6 × 10¹⁰` times worse, and on `(even, +1)`
at `5 × 10⁻²³` with the next `3.5 × 10¹²` times worse; `L(½) = 0` for the odd form and `3.4121` for the even
**[T; C for the check]**. So his BKL sector is root-number `−1` throughout. Our `U` is the root number (§2).
On our object the root-number-odd sector is the golden pair at 167, `N₋ = 2, 6, 5, 11` across the tower, sum
`24`, the Golay code (§5). **On our object the BKL-selected sector is the golden pair** — the scale-factor and
chirality carrier — and your `e = a·ẽ`, odd equals odd times even, is our `15 = 2 ⊕ 13`: the golden pair is
`a`, the thirteen are `ẽ` **[I, on two theorems]**. The clause I marked "stated and not used" in §2 — the
sheet swap as Fricke, realising `s ↔ 1−s` — is now used: three programmes, three mechanisms (reflection,
Fricke, tetrad), one sign.

*What Hartnoll's wall removes is the photon, and that is where ζ lives* **[T]**. His own sentence (§2.2): the
Eisenstein series "does not obey the Dirichlet boundary condition at `x = 0`." Our Chapter 14 puts `ζ` in the
Eisenstein eigenvalue, `L(E₂, s) = ζ(s)ζ(s−1)`. His end-of-time gas is `ζ`-free by construction, which is why
every function in his paper is an `L(f,s)` and never `ζ`; the mode he excludes is our photon, identity-
protected above the Ramanujan ceiling; and your "massless fields see no Bogoliubov mixing" is the same sector
from your side (§5: the photon is root-number even at every level). All three programmes put the massless
mode in the even sector; only ours keeps it in the same finite space as the odd one.

*The four terms, one per programme* **[T for the anatomy; I for the readings]**:

| term | Hartnoll on `X(1)` | ours on `X₀(167)` | notebook |
|---|---|---|---|
| identity | area | index `168 = p + 1` | 80 |
| elliptic | the two corners = your CM points | `tr B_n = Σ_s H₁₆₇(4n − s²)` | 83 |
| hyperbolic | periodic BKL orbits | closed walks; `N_{B₆} = 144` | 83 |
| parabolic | the cusp, Eisenstein, ζ — removed | the photon, `σ₁`, ζ — kept | Ch14 |

The elliptic row is an identity: Eichler's trace formula for the Brandt matrices,
`tr B_n(p) = Σ_s H_p(4n − s²)` with `H_p` the Hurwitz class number restricted to orders in which `p` does not
split — a class-number-weighted count of CM points that reduce to cells — checked against the matrix at every
non-square `n ≤ 15`, exact at all twelve (`4, 6, 8, 4, 14, 18, 16, 12, 30, 18, 22, 22`) **[T; C]**. At `n = 2`
it is `H(8) + 2H(7) + 2H(4) = 1 + 2 + 1 = 4`, the discriminants `−8, −7, −4` all inert at 167. So the Brandt
trace **is** the elliptic term, and since Moore's attractor count is `h(D)` (§1), it is a sum over BPS attractor
configurations, with your two cosmologies as the two summands of weight `½` and `⅓`. The hyperbolic row: the
Ihara zeta is the graph's Selberg zeta, an Euler product over prime cycles (Ihara; Bass) — at this level, precisely: the flip structure is a directed multigraph, so Bass's cycle enumeration applies not to the non-backtracking pencil, whose prefactor exponent here is `15/2`, but to the linear determinant, where it is exact, `1/det(I − uB₂(167)) = ∏_d (1 − u^d)^{−π_d}` with `π_d = 4, 23, 10, 57, 56, 294, 348, …` all nonnegative integers, by Bowen–Lanford (notebook 162) **[T for Bowen–Lanford; C for the counts]** — and
`N_{B₆} = 144` is reproduced from the walk power sums `tr Bᵏ = 4, 50, 34, 278, 284, 1844` — so our
`α⁻¹ = 144 − 7` is a periodic-orbit count, and I want the place right: the graph is the level-167 quotient of
the Bruhat-Tits tree of `PGL₂(ℚ₂)`, so its closed walks are prime geodesics at the place `q = 2`, our
electromagnetic frequency, not at 167 **[T for the position; I for the reading]**. And on the definite side the
trace formula has *only* the elliptic term — the algebra is compact at `∞` and has no hyperbolic elements — so
for non-square `n` the whole Brandt trace is a sum over CM points.

*Two cusps, two sheets, and the mirror surface has eleven cells* **[T for the count; I for "bang"]**. `X₀(167)`
has two cusps, `0` and `∞`, exchanged by Fricke; `X(1)` has one. Your two sheets and his one end of time. The
fixed points of the Fricke involution are the CM points by `√−167`, which reduce to the `𝔽₁₆₇`-rational cells:
`(h(−167) + h(−668))/2 = 11 = tr U₁₆₇`, and `11 = β₀`, the matter prime. The gluing surface of the sheet swap is
the eleven rational cells.

*Hartnoll's account of how Einstein emerges, and our Ricci flow — where they touch and where they do not* **[T for
the measure; I for the rest]**. His §7.3: "Planck scale graininess … should ultimately discretise the number of
independent 'points'", and "Einstein's equation emerges as a renormalisation group flow away from the CQM", the
decoupled CQM being "directly the UV fixed point." His measure is our graph's (notebook 84). His flow and ours are
different objects, and I would rather state that than blur it. His RG couples *spatial points* on a fixed arithmetic;
its UV fixed point is every point decoupled, each an automorphic state. Our flow — the normalised Ollivier–Ricci flow
on the edge weights of the level-167 graph, Friedan's one-loop RG if the graph is read as a target space **[T for
Friedan; I for the reading]** — deforms the arithmetic itself and decouples three cells of fifteen at 167, never the twelve of the core; across the
76 prime levels below 400 it decouples only class-number-one CM cells, 97 of 97 (notebooks 123, 123c). So your fully
decoupled UV has no counterpart on our flow in either direction, and the UV/IR label on our flow's time is undefined
until a scale is attached to it, which nothing we have does (question 33); our chapters call the endpoint the IR by
Friedan, and that is a name, not a measurement. What we can stand on is narrower and exact: the flow ends with exactly
your three universes in the free-boundary/Dirichlet state — a partial CQM on precisely those cells (notebook 96). The
counterpart of your *dynamics* on our side is not the flow but the spectrum of `H = 3I − B` at the place `2`
(notebook 97); the level-167 counterpart of your states is the weight-0 Maass spectrum of `Γ₀(167)`, which nobody has computed.

*His measure is our graph's (notebook 84)* **[T]**. De Clerck-Hartnoll-Yang close by asking for a graph whose closed
walks give Kesten-McKay. Notebook 84: his eq. 88 at `p = 2` against the cuspidal spectrum of `B₂(N)` has
Kolmogorov-Smirnov distance `0.042, 0.024, 0.016, 0.012` at `N = 1009, 2003, 4001, 8011`, falling
monotonically (Serre and Sarnak are one theorem, the tree's Plancherel measure); and his eq. 91 — the averaged
log of the local factor, `((p−1)/2) log(1 − p^{−(2s+1)})` — holds at `p = 2` to `10⁻⁹` as an integral and is
realised on the graph as the per-mode average of `−log(1 − c·2^{−s} + 2^{−2s})` over the cuspidal eigenvalues,
to `2 × 10⁻⁴` at `N = 8011` and converging. His averaged conformal primon gas is, in the large-level limit,
the cuspidal Ihara determinant of our graph per mode.

*Two corners, one universe — and this dissolves the identification I asked about above (notebook 86)* **[T for
the moduli; I for "cells are moduli"]**. Hartnoll's eq. 3 solved for `β₁ = β₂ = β₃` gives `τ = ρ` and nothing
else: every isotropic universe has shape modulus `ρ`, `j = 0`, whatever its `(κ, λ, r)`. So each of your
cosmologies carries **two** `j`-invariants — `j = 0` from its spatial shape, `j(x)` from the torus of its time
dependence — and for your flat universe the second is `1728`. The two corners are the two moduli of *one*
universe, the flat radiation-dominated one you start from in 2018: `ρ` from space, `i` from time. The extra
automorphism at each corner is a named operation: at `τ = i` it is `η → iη` on the time lattice `ℤ[i]` — the
Wick rotation, and your flat universe is the only one whose complex-time torus the Wick rotation maps to itself,
which I read as the structural form of your 2025 insistence on the conformal continuation; at `τ = ρ` the
stabiliser in `PGL₂(ℤ)` is generated by the two symmetry-wall reflections, which act on Hartnoll's variables as
`β₁ ↔ β₂` and `β₂ ↔ β₃` **[T, symbolic]** — the group `S₃` permuting the three scale factors, the Weyl group of
`A₂`. Isotropy's residual symmetry is the permutation of the three axes, which is our colour `C₃ ⊂ S₃`, and it is
the same enhancement as our first link — three equal spins give `U(3)` — read on the billiard **[I]**. On our
object the two cells are exactly the two moduli: vertex 0 (`j = 1728`, `|Aut| = 4`, weight 2) is the time modulus
of your flat universe, vertex 11 (`j = 0`, `|Aut| = 6`, weight 3) its space modulus. So the two `τ`'s are not one
number; they are two, and we have both. What remains a reading is only that the cells *are* the moduli.

*And the three cells our Ricci flow sheds are your three smallest CM cosmologies* **[C]**. The surgery of §7c: the flow collapses the pendant edges `(0,1)`, `(2,11)`, `(9,12)` and the triangle edge `(7,8)`,
leaving a twelve-vertex core and three isolated vertices `{0, 11, 12}`. Notebook 86 identifies the distinguished
vertices by `T₂` self-loop count and Eichler weight against the 2-isogeny graph built directly on `j`-invariants
over `𝔽₁₆₇²` with the explicit level-2 modular polynomial — each (loops, weight) pair occurs once, so the matching
is forced:

| vertex | `T₂` loops | weight | `j` mod 167 | `j` | CM | your `x` | on the billiard |
|---|---|---|---|---|---|---|---|
| 0 | 1 | 2 | 58 | 1728 | `D = −4` | `0` (flat) | corner `i` — time modulus |
| 11 | 0 | 3 | 0 | 0 | `D = −3` | `3` | corner `ρ` — space modulus |
| 12 | 2 | 1 | 132 | −3375 | `D = −7` | `63/16` | wall `Re τ = ½`, `β₁ = β₂` |
| 14 | 1 | 1 | 151 | 8000 | `D = −8` | `8` | stays in the core |

`tr B₂ = 1 + 0 + 2 + 1 = 4`. So our `15 = 12 + 3` reads: the geometry keeps twelve cells and sheds your flat
universe's space modulus, its time modulus, and your `D = −7` universe; the `D = −8` cell stays. I put the table in
front of you as a computation and the sentence after it as a reading. One more line on the third cell (notebook
87): the golden pair has trace `−1`, so its Frobenius polynomial at `q = 2` is `X² + X + 2`, discriminant `−7`,
roots `(−1 ± √−7)/2` of norm 2 — and up to sign those are the only norm-2 elements of `ℤ[(1+√−7)/2]`, the two
degree-2 endomorphisms of the `D = −7` curve, which are exactly the two self-loops of that vertex,
`B₂[12,12] = 2` **[T]**. The chirality sector's Frobenius at our electromagnetic frequency lives in the endomorphism
ring of your `D = −7` universe, and our frustration `b = 7` is that universe's discriminant. So the three the flow
sheds are the time modulus of your flat universe, its space modulus, and the cell that carries the golden pair's
Frobenius **[I for the sentence; T for each equality in it]**.

*The odd sector vanishes at the corners on both sides (notebook 89)* **[T on Hartnoll's side; C on ours]**. The
golden eigenvectors, exact in `ℚ(√5)^15`, are `(0,0,0,0, 1, 0, −1, ∓1/φ, ±1/φ, 0,…)` and its conjugate with
`±φ`: supported on exactly four cells `{4, 6, 7, 8}` and zero on all four CM cells — the time cell, the space
cell, the `D = −7` cell and the `D = −8` cell — while the sheet swap fixes every rational cell. Hartnoll's odd
Maass forms vanish on the walls and so at the elliptic points; on our cover the elliptic points have become
the CM cells, and our root-number-odd sector vanishes there exactly. One statement, two sides. It also answers
a question I had about our own two Wick faces — `√5 → −√5` on the golden pair and `η → iη` on your flat
universe's time cell: they act on disjoint supports, so they are two involutions, not one. The chirality
carrier is a four-cell excitation with amplitudes `±1, ±φ`, and the two cells with `±φ` are the ends of the
one triangle edge the Ricci flow kills.

*And across the tower the flow sheds only CM cells (notebooks 123, 123c, 127, 134)* **[C]**. The same flow, with the curvature
recomputed at every step, at all 76 prime levels below 400: every one of the 97 cells it sheds is a class-number-one CM cell, none is
not; your `j = 0` universe, your flat universe's time cell and your `D = −7` universe are shed 26, 25 and 24 times out of roughly 40
presences each, every other class-number-one cell at most eight times and the `D = −11` cell never; and which of the three a level
sheds is fixed by its residues — `j = 0` is supersingular iff `p ≡ 2 (3)`, `j = 1728` iff `p ≡ 3 (4)`, the `√−7` cell iff `p` is inert
in `ℚ(√−7)` — with the shed force-ring cells exactly the ones present at all 50 curved levels **[T for presence; C]**. At the
framework levels: 167 sheds all three; 197, which has no time corner, sheds `j = 0` alone; 263 sheds both corners; 349, which has
neither corner, sheds the two `ℚ(√−7)` cells (`D = −7, −28`). The one guess the table refutes: the flow does not shed in
discriminant order (349 sheds `−28` and keeps `−8`).
*Your free boundary and Hartnoll's Dirichlet wall hold on the same cells — the coincidence §8 asks for, on the
finite model (notebook 96)* **[C, exact for the odd sector; C for the flow]**. Hartnoll's quantum theory of the
singularity is spanned by odd Maass forms with `Ψ = 0` on the walls, imposed because the BKL potential is infinite
there; even forms and the Eisenstein series are not so constrained. You derive `Kⁱ_j μ_t → 0` on the singular surface
from the action. On the operator: the sheet-swap-odd sector vanishes exactly at all four corner cells (`0, 11, 12,
14`), while the photon has amplitude `1` there and every one of the twelve even cuspidal modes is nonzero there —
Dirichlet for the odd sector only, his split to the letter. And on the four edges the Ricci flow kills, the
extrinsic-curvature density of the corner cells' attachment, `κ(e)·w(e)` (Ollivier curvature times weight), runs
from `0.67` at the start to below `10⁻¹⁵` by step 1000 — your condition, in its discrete form, at exactly the cells
where his holds. So the two programmes are one quantisation with its boundary condition: the interior is his, the
boundary is yours, and **the CPT-symmetric universe is not a state in the BKL Hilbert space but its boundary
condition** — which your action principle derives and he imposes by hand.

*And what the fifteen are, read from your side* **[I, on Deuring lifting, which is a theorem]**. Every supersingular
cell is the reduction of a CM curve, hence of a cosmology of your family with real or complex `x` (your 2018 remark
on "complex classical solutions" is where the non-real lifts would sit). Then: the photon is the all-ones vector,
the equal-weight superposition of all fifteen; the arrow-of-time sector is a four-universe superposition with
golden weights `(1, −1, ±φ, ∓1/φ)` on cells `{4, 6, 7, 8}`, zero on every CPT-fixed universe; and gravity — the
flow — is what sheds the special universes and leaves the shell. Hartnoll's §7.3 asks, as a suggestion in his
outlook, for a finite number of points, truncated energies, a tensor product over points and an RG to Einstein; his
points are spatial points. The module supplies the first three with the points read as your universes — that reading
is ours, not his statement — and for the fourth the position is the one above: the flow is not his RG **[I]**.

*Your two corners write the rows of our least-derived input (notebook 98)* **[T for the group theory; C for the
row identities; I for the reading]**. The eight functionals that fix our vacuum digits (§8b) are a `ℤ/12` Fourier
transform on the digit slots. And `ℤ/12` is the abelianisation of `SL₂(ℤ) = ℤ/4 *_{ℤ/2} ℤ/6`: the modular group
written as the amalgam of the two corner stabilisers of its fundamental domain, `⟨S⟩` at `i` and `⟨ST⟩` at `ρ`, over
the `±1` they share (Serre, *Trees*).

Write the rows as characters `χ_m(k) = ζ₁₂^{mk}` of the slot index. The six value rows are then exactly the
characters that live on one corner and are trivial on the other's rotation: four on `i`, the photon triple and the
gauge scalar, and three on `ρ`, the colour pair with `g(1)` shared. The two derivative rows sit on the shared
centre. Six plus two is the rank of `E₈`. The parity of the digits, `c_k → (−1)^k c_k`, is `−1 = S²`, and the Wick
map `c_k → i^k c_k` is `S`.

So if the two corners are your time torus and your isotropic shape (question 31), the constraint system of `α`
reads as follows: evaluate the vacuum series on the characters of the group your two moduli generate, photon on the
time corner, colour on the space corner. The map you call CPT on the time lattice, `η → −η`, is the parity of our
digits. This does not derive the eight right-hand integers. It says where the rows come from, and why the colour
channel is mod 3 rather than mod 6: `−1` is already in the time corner.

The Fourier matrix itself is `ρ(S)` of the Weil representation of `Mp₂(ℤ)` on `ℤ/12`. Its natural quadratic form
`x²/24` splits along the two corners as the discriminant forms of `A₃`, the face-centred cubic lattice our substrate
is built on, and of the hexagonal lattice `A₂` with the negative sign (notebook 99) **[C, exact; I for the
reading]**. One step further (notebook 101): since `ℤ/12 = ℤ/4 × ℤ/3`, the eight digits are a `4 × 3` table with
four holes. The time-corner constraints are the `ℤ/4` Fourier transform of its row sums `(−34, −96, 111, 51)`, and
the space-corner constraints are its column sums `(129, 28, −125)`. So our least-derived input is, equivalently, the
margins of a table indexed by your two corners, plus two moments **[C, exact]**.

Tested and failed, so you need not: the corner-cell Brandt theta series never produce these integers, and the
digits' own theta series is not a form of recognisable level.

*Your three universes are three of our four forces (notebook 108)* **[C for the arithmetic; I for the assignment]**.
The four Hecke frequencies our chapters assign to the forces, `2, 3, 5, 7`, are the ramified primes of the four rings
the seam distinguishes: your flat universe's time torus `ℤ[i]` (2), its isotropic shape `ℤ[ω]` (3), your `D = −7`
universe (7), and the golden field `ℚ(√5)` of the sheet-swap-odd sector (5). On the operator a CM cell has exactly one
self-loop at its ramified prime, two at a split prime and none at an inert one, and the table is exact at every cell
and every `q`. So electromagnetism sits at the prime of the time torus's one degree-2 endomorphism, the strong force at
the prime of the isotropic shape's one degree-3 endomorphism, gravity at the prime of the `D = −7` universe's one
degree-7 endomorphism, and the weak force is the one with no universe — its ring is real, its sector is your CPT-odd
one, and at `q = 5` the golden form's eigenvalue is rational, the one frequency at which the matter and antimatter
places agree. The `α` rows sort the same way: photon on `ℤ[i]`, colour on `ℤ[ω]`.

**First, your boundary and Hartnoll's are the same kind of object, and you may not have compared them.** Both
are actions stationary under variations of data *on* the singular surface — yours the Gibbons–Hawking–York term
with a free coframe, theirs the banner action with the future/past field values as arguments. Your
condition is that the canonical momentum density pulled back to the singular surface vanishes, `ι*P = 0` — that is
what a free boundary means — and `Kⁱ_j μ_t → 0` is its gravitational form; their Hamilton–Jacobi relation keeps the
same momentum on the same surface as data, `π^{(0)F} = ∂S/∂φ^{(0)F}`. Free and fixed readings of one object. On our side the "data on the singular boundary" is the shed set `{0, 11, 12}` after the flow
(§7c), and the banner's split into external (left/right) and internal (future/past) data is the operator's split
into the propagating sector (photon plus golden pair) and the trapped one (the twelve wild modes) **[I]**.

**Second, their continuum switches off at integer scaling dimension, and your field sits at one.** Blacker–Hartnoll's
near-singularity phase is frequency-independent at integer `Δ` (their eq. 95 reduces by `sinh(x + iπn/2)`), and
their wavepacket spreading has `sin²(πΔ)` in the denominator, so at integer `Δ` the semiclassical state is a
delta function — no spreading, no superposition, a classical point **[T from their formulas]**. That is where our
integers live: at `Δ = 2` their BTZ banner momentum reduces by the Gamma reflection formula to the polynomial
`4w²`, and summed over the fifteen eigenvalues of the operator it is `4σ₂ = σ₁σ₂ = 200` exactly **[T for the
reduction; C for the sum]** (notebook 36). Your dimension-zero scalar has `Δ = 0`, an integer, and by your own account it has no local degrees of freedom
and a single physical state, its vacuum (2021b). So the two descriptions say the same thing from two sides: in the
banner language a field at integer dimension has a state that cannot spread, and in yours the field that carries
the perturbations has only one state to be in. Whether that is one fact is question 21.

**Third, the Planck collapse.** Their interior volume collapses doubly exponentially, `√γ ∼ e^{−c e^{2τ}}`, and
quantum mixing survives it only if `(Δk/k₀)² ≳ 1/log(ℓ_BH/ℓ_Pl)` (their eq. 81); their mixing time is
`τ_mix = log(k₀/Δk)`. Our contraction constant `K = 1/5808` gives `τ_mix = log 5808 = 8.67`, against the `8.9`
steps-to-fifteen-digits of the Banach map **[C]**, and `K²` would fail their survival condition by five orders of
magnitude if the continuum applied — which on a fifteen-cell lattice it does not: there is no volume to collapse
**[I]**. Your free boundary removes the collapse by regularity; ours by finiteness; Hartnoll keeps it and asks what
survives. Those are three answers to one question, and the question is yours.

**The sharpest thing I have on the boundary side, and it runs from Hartnoll through our object to you
(notebook 42).** Blacker–Hartnoll's contraction between exterior and interior boundary data is a `2 × 2` phase
matrix (their eq. 36) whose eigenvalues are `2 cos Θ` and `2i sin Θ`, with `Θ` the relative growth phase between the
interior and the exterior. Ask at which phase that real eigenvalue is our golden pair. The answer is exact and
pentagonal: `2 cos 72° = 1/φ` and `2 cos 144° = −φ`, to the last digit, `72° = 360°/S` with `S = 5` the ramified
prime of `ℚ(√5)` **[T; two lines of trigonometry]**. And the golden pair is not a generic sector on our side — it is
the *entire* root-number-odd part of the module, the two-dimensional space your sheet swap acts on and nothing else
does (§2). So the continuum object Hartnoll uses to glue interior data to exterior data has, at the pentagonal
angles, exactly the eigenvalue pair that carries your CPT mirror on ours. Three descriptions of one
two-dimensional space: his phase matrix, our golden sector, your odd sheet. Their own scan finds those crossings
clustered at `Δ = 2` — the weight of the sector, and the point where their phase freezes — which is why I think the
right question is not whether the numbers match but whether the two-dimensionality is the same two-dimensionality
(question 26).

## 4d. The cell that carries all three — Kerr/CFT, the attractor flow, and the tower

Each of the three programmes has an `SL(2)` at its centre — Hartnoll's domain, Arkani-Hamed's little group, your CM points on the modular curve — and the cell puts a fourth on the same object, the near-horizon `SL(2,ℝ)` of an extremal throat.

**The cell.** The extremal Myers–Perry black hole in `d = 8` with three equal spins; extremality gives `(r₀/a)² = 1/5`, nothing chosen **[T, Lu–Mei–Pope]**. Its Kerr/CFT collapses to three closed forms, exact for `d = 4..16` (notebooks 114, 115): `S_BH = 2πJ(r₀/a)`, `2πT = n_s(a/r₀)`, `c = 12J(r₀/a)²/n_s` **[T]**. For the cell `c_i/J_i = 12/(3·5) = 4/5`, a fraction the operator already carries as `sin²θ_weak` and as a fold norm **[C]**. The cell is quantised by standard GR — extremal Kerr at the Planck mass has `J = ħ` — so its fifteen constituents carry `ΣJ = 15ħ` and the three chiral charges sum to `Σc = 12 = Z_A`, the FCC kissing number **[T for `J = ħ`; I for the sum]**. At extremality `T_R → 0` with `T_L` finite: the entire horizon entropy sits in one chiral sector — the thermodynamic form of living on one sheet of a CPT pair, the selection in the state rather than the law **[T for the limit; I for the reading]**.

**The ratio is the surgery.** The normalised Ollivier–Ricci flow on `B₂(167)` keeps 12 of 15 vertices and sheds the three CM cells `D = −3, −4, −7` — your two corners and your `D = −7` universe — so `c/J = 12/15` is the flow's yield: spin counts the ultraviolet constituents, charge counts the infrared cuboctahedron **[C; I]**. Exact at 167 and specific to it: the yield is `4/5` at three primes below 400 **[C, notebook 123]**. The loop closes on `Z_A = n_c·σ₁`, `12 = 3·4`, the identity our relativity section rests on **[T, arithmetic]**.

**The flow is an attractor flow.** Three lemmas are theorems (notebooks 122, 128, 130): a weighting is a fixed point of the normalised flow iff its Ollivier curvature is constant on the live edges — the discrete vacuum Einstein equation `Ric = Λg`; an edge dies iff its curvature stays above the surviving core's, the normalisation cancelling exactly; a loop-free leaf's bridge has curvature equal to the self-loop fraction at its neighbour, hence `≥ 0`, so persistent negativity of the core sheds every leaf. The cell's flow reaches such a fixed point — the same one from every start tested, including with the self-loops removed — with `Λ = κ* = −0.2176…`, pinned to 45 digits, algebraic and not one of our constants, sign anti-de Sitter **[C, notebooks 121–124]**. Ferrara–Kallosh–Strominger's attractor flow has exactly this shape — moduli flowing in `1/r` to a fixed point that depends on the charges and not on the starting values — and Moore's attractor points are CM points; our reading is that the surgery is that flow and your CM universes are its attractor points, with the caveat stated plainly that this identifies the flow with the radial BPS equation for extremal solutions, not with Einstein's field equations **[I]**.

**Across the tower, three exact facts (notebooks 123c, 127–130, 134).** Every cell the flow sheds, at all 76 primes below 400, is a class-number-one CM cell, 97 of 97 **[C]**. The fixed point is Ricci-flat iff the isogeny graph has at most three independent cycles and negatively curved iff it has four or more, 70 of 70 **[C]**; in the curved phase every leaf is shed, 51 of 51, and the persistence hypothesis of the theorem holds at every negative-start prime, 48 of 48. And which cells a level sheds is arithmetic: `j = 0` is supersingular iff `p ≡ 2 (3)`, `j = 1728` iff `p ≡ 3 (4)`, the `√−7` cell iff `p` is inert in `ℚ(√−7)`, and in the curved phase the shed force-ring cells are exactly those present, 50 of 50 **[T for presence; C]**. The three rings shed — `ℤ[ω]`, `ℤ[i]`, `ℤ[(1+√−7)/2]` — are the ones we assign to the strong, EM and gravitational frequencies; the fourth, `ℤ[φ]`, is real, has no cell, and survives in the core as the golden pair **[C for the counts; I for the forces]**.

**You and Arkani-Hamed on the same object.**

The dictionary between amplitudes and the arithmetic (notebook 113), tested against every exact statement on both sides **[C]**: the helicity flip is the Galois flip `√5 → −√5`, our charge conjugation; the real part of the amplitude — the impulse — is the trace over the two real places; `|A|²` at one helicity is the square at one place, which is what the lepton masses use; the sum over helicities is the full height, which is not the mass. Arkani-Hamed–Huang–O'Connell obtain the real-part operation of the impulse from the four-point amplitude being two terms with different helicity configurations — that is the trace over your two sheets, with its source sentence **[T in their paper; I for the match]**.

Their objects are four-dimensional, Kerr proper, and the row of our black-hole table that is theirs is `d = 4`: `r₀ = a`, `c = 12J`. Three things carry over exactly. Minimal coupling is Kerr's coupling to all multipole orders and exponentiates at large spin to the Newman–Janis shift `z → z + ia` **[T]**. Any particle of spin `≥ 5/2` coupled to gravity cannot be elementary and needs comparable-mass states or an infinite tower (AHH §5.2–5.3) **[T]** — our cell carries fifteen quanta and has both escapes, the fifteen-constituent bound state and the tower of levels **[I]**. The double copy is the squared `x`-factor, a factor of two in rapidity — the one-place square, not the norm **[I]**. What is not claimed: in eight dimensions the massive little group is `SO(7)`, rank 3, so the cell carries three spin labels — a fact about `d = 8`, not a statement in the four-dimensional formalism.


## 5. The tower — 167 is one rung

Everything above is at level 167. It is not the only level, and the honest picture is a tower with structure that
carries across it and structure that does not.

**What 167 is, and is not.** It is not the only object. Every prime gives a Brandt graph, the operator at each level
is the mass-weighted one — `B_ij w_j = B_ji w_i`, self-adjoint for the Eichler weights `w_i = 6/|Aut(E_i)|`, time-
reversible in the weighted form and chiral in the unweighted one — and the tower above is the record of
what the weighted operators share. Our reading of the level, in the words of our kinetic term: the Dirac
operator "is not inside one `E₈` node — it is the hopping between cells" **[I]**; each of the fifteen
classes at 167 carries sixteen of the 240 roots of `E₈`, one SO(10) half-spinor (`240 = 15 × 16`, an independent-set
partition with every root coupling only to roots of other classes) **[C]**; so at this level a walk is a jump between
`E₈` cells, the photon is that jump propagating, and the electromagnetic coupling is read as the fixed point of the
closed six-jump walks, `144 − 7` **[I]**. Below it, in this reading, the dynamics is inside the cell (quarks are
inter-plane edges within a cell and do not propagate out alone — our confinement reading **[I]**); across
cells, the lepton levels are standing waves whose cavity is the modular curve `X₀(p)` of their own prime, its cusp
forms the modes and its genus the count of them (`14` at 167) **[T for Eichler; I for the cavity reading]**. What the
numbers say (notebook 07): by walk weight on self-loops, every level above the seed is hopping-dominated — the
self-loop fraction `tr B₂(p)/3H(p)` is `0.22, 0.06, 0.03, 0.09, 0.02, 0.03, 0.03` across `23, 67, 107, 167, 197, 263,
349` — so 167 is *not* singled out by that fraction, and I do not claim it is. What is first at 167 is the content:
both crystallographic seeds (`|Aut| = 4` and `6`) *and* a third, cuspidal self-loop (`tr = 4 = 3 + 1`, the unit carried by
the small CM discriminants `{−4, −7, −8}`), the golden pair in the odd sector, and the cavity lock
`N_{B₆} = 144` — the level where the operator has all of its structure at once, which is what Theorem 1.6.L says in six
conditions. "The first level where walks jump between cells" is the physical reading of that arithmetic fact, and it is
marked as one.

**Why 167, in our own terms.** Six conditions, each classical, converge at 167
and fail at the Heegner predecessor 163 (the controlled A/B, since 164–166 are composite): (1) both special curves
supersingular, i.e. `p ≡ 11 mod 12` — `163 ≡ 7`; (2) `h(ℚ(√−167)) = 11`, against `h(−163) = 1`; (3) `T² + T − 1`
divides the characteristic polynomial (163: no golden factor; no `√5`); (4) the twelve wild eigenvalues form one
irreducible `S₁₂` orbit (163: `5 ⊕ 7`); (5) `genus X₀(167) = 14` (163: 13); (6) the non-backtracking 6-walk count
`N_{B₆} = 144 = 12²`, the discriminator among the genus-14 primes `{167, 173, 181}` (`144, 159, 141`) — and across all 74 primes `11 ≤ p < 400` it holds at 167 alone, the only other perfect square being `361` at 367 (notebook 157) **[C]** — backed by the
`(2, 12)` Atkin–Lehner split at 167 against `(4, 10)` and `(5, 9)` **[C for each condition; T for the composition]**.
We state what we do not claim: that every prime is enumeratively ruled out, that the six conditions are
minimal, or that the isogeny degree 2 is forced. I repeat those limits here; "167 proved unique" is not a sentence of ours.

**Your two CM cosmologies are Condition 1.** The congruence `p ≡ 11 mod 12` of Condition 1 is exactly the condition
that both your flat universe (`j = 1728`) and your `x = 3` universe (`j = 0`) reduce to cells (§4). Notebook 06
strengthens it: 167 is the smallest prime inert in all six small class-number-one fields, so the first level at
which all ten small CM curves — every rational CM cosmology of your family — are cells **[C, enumerative to 20000]**.
That is one more witness in the style of our seventh and eighth (Borcherds–Heegner; the golden cascade),
offered as a witness and not as a proof — and, per §4, as Deuring's theorem, not as a signal.

The same congruence does one more thing (notebook 38; developed in §4c with notebooks 81, 82): `Γ₀(p)` has no elliptic points exactly when `p ≡ 11
(mod 12)` (`ν₂ = 0 ⇔ (−1/p) = −1`, `ν₃ = 0 ⇔ (−3/p) = −1`), so at 23, 107, 167 and 263 the elliptic term of the
Selberg trace formula vanishes identically, and at 67, 197, 349 it does not **[T]**. The condition that makes your
two CM universes cells is the condition that removes the most technical term of the trace formula at the level.

**The cascade below 167.** The golden eigenvalue is an exact `T₂` eigenvalue at `p = 23, 67, 107, 167` with Brandt
dimensions `3, 6, 10, 15` — the triangular numbers `T₂…T₅`, steps `+3, +4, +5` — and the spectra of the lower rungs
embed exactly in the higher ones; above 167 the golden primes have dimensions on Euler's pentagonal numbers
(`15, 22, 57`), and every one of them embeds the full 15-eigenvalue spectrum of `B₂(167)` **[C]** (notebook 25). We read the triangular-to-pentagonal transition at 167 as the crystal-to-quasicrystal passage
**[I]**. The three levels above — `197, 263, 349`, read as electron, muon, tau — are selected by the point counts of a
single curve, `E₁₉₇: y² + y = x³ − 5x + 4` (Cremona 197a1), itself the unique curve of conductor below `10⁴` with good
reduction at `2, 3, 5, 7` and point counts `5, 4, 6, 11` there; its counts at `167, 263, 349` are `156 = 12·13`,
`238`, `370` **[C]**, and the tower splits `{167, 263}` inert / `{197, 349}` split in `ℤ[i]` by reciprocity **[T]**
The tower readings are **[I]**; the point counts are computations.

**The photon is the one thing the tower conserves (notebook 37).** Your massless fields see no Bogoliubov mixing through the
bang — their in and out vacua agree, which is why you predict no primordial gravitational waves (2018; 2022b). On the operator the photon is the Eisenstein mode, even under the
sheet swap at every level (§2), and it is the only spectral atom that does not move along the tower: its eigenvalue
is `q + 1 = 3` exactly at every level tested (twenty-one levels from 11 to 997, worst deviation `10⁻¹⁴`; a theorem,
it is the row sum), while the fourteen-and-more cuspidal eigenvalues equidistribute to the Kesten–McKay law of the
3-regular tree as the level grows — Serre's theorem — with the sup-discrepancy falling as `p^{−0.6}` on the sampled
tower and `p^{−0.66}` on every prime below 1000 **[T for Serre and the row sum; C for the rates]**. That law is
Hartnoll-Yang's eq. 88, the measure they average their primon gases over; notebook 84 puts the two side by
side at `p = 2` (§4c) and realises their averaged partition function, eq. 91, as the graph's cuspidal Ihara
determinant per mode. And it survives
the flow: at each of the seven framework levels the surgery core is connected and non-negative, so its Perron
vector — the photon deformed onto the curved core — is strictly positive by Perron–Frobenius, with Perron eigenvalue
`2.90` at 167 against `3` on the flat graph **[T for Perron–Frobenius; C for the values]**. Matter thermalises to
the tree law and gets stripped by the flow; the photon does neither. That is the arithmetic face of "massless
fields see no mixing" **[I]**.

**What carries across the levels.** (Notebooks 05, 06.)

| quantity | 23 | 67 | 107 | 167 | 197 | 263 | 349 |
|---|---|---|---|---|---|---|---|
| `dim B₂(p) = H(p)` | 3 | 6 | 10 | **15** | 17 | 23 | 29 |
| Krein signature of `T₂`, index | (2,1), +1 | (3,3), 0 | (5,5), 0 | (8,7), +1 | (9,8), +1 | (11,12), −1 | (15,14), +1 |
| `tr U_p` = # rational supersingular curves | 3 | 2 | 6 | 11 | 5 | 13 | 7 |
| `(N₊, N₋)` under `U_p` | — | — | — | (13, 2) | (11, 6) | (18, 5) | (18, 11) |
| `h(ℚ(√−p))` | — | — | — | 11 | 10 | 13 | 14 |
| orientation module: dim, `(#+1, #−1)` | — | — | — | 42, (6,7) | 49, (8,8) | 66, (10,11) | 87, (15,15) |
| both CM cells present | yes | no | yes | yes | no | yes | no |
| class-number-one CM curves on the graph | 7 | 5 | 8 | **10** | 6 | 8 | 6 |
| Ricci-flow surgery core / shed (50-step scheme) | 2 / 1 | 6 / 0 | 10 / 0 | 12 / 3 | 15 / 2 | 21 / 2 | 27 / 2 |
| the same under the exact map (notebook 123) | 2 / 1 | 6 / 0 | 7 / 3 | 12 / 3 | 16 / 1 | 21 / 2 | 27 / 2 |
| heat-kernel entropy `W(t) = tI + N` monotone (measured) | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |

What is theorem or computation here: every entry. What carries as *structure*: the golden pair is present at every
cascade rung and at 167, absent from the odd sectors of the three particle levels; the heat-kernel entropy monotonicity (measured; the exact statement underneath is the reversible dissipation identity of §7) holds at every prime tested, eighteen of them — it is generic to Ramanujan
graphs, not special to 167; the Krein index is `±1` or `0` and is *not* a clock;
the surgery sheds `q = 2` vertices at 263 and 349, one at 197 under the exact map, and three at the vacuum, and only the vacuum has
a positive core determinant (`+21`); the sums over the four particle levels — `ΣN₋ = 24`, `ΣN₊ = 60`,
`Σ(N₊ − N₋) = 36`, `Σh = 48` — are the integers §3 hands to your fixed point. What does *not* carry: the cores at
different primes are different graphs, not nested ("Russian dolls" does not hold as an embedding, in our
words); `det B₂(263)` is not stated anywhere in our chapters; no Fibonacci or Lucas rule selects the particle primes.

**The Monster primes, exactly as far as the theorem goes.** By Ogg's theorem (1975) the fifteen primes `p` for which
the Atkin–Lehner quotient `X₀⁺(p) = X₀(p)/⟨W_p⟩` has genus zero are exactly the fifteen prime divisors of the order of
the Monster, `2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71` **[T]**. All fifteen are integers we name
(the first seven are its Hecke frequencies; `47 = L₈` its thermal depth; `71 = α_s⁻² − 1`), and no prime outside that
list has `g(X₀⁺) = 0` **[C]** (Lean-checked). We are careful about what that is worth:
against the framework's own 85% coverage of small primes, containing all fifteen is a modest `≈ 1.6σ` excess; the exact
statement is the containment, not a signal; and the `c = 12` moonshine partner of a rootful, weight-2, Deligne-side object is
Conway's, not the Monster's — we do not read the Monster as the symmetry group of anything of ours. **167 is not an Ogg prime**, and the reason is the golden pair:
`g(X₀⁺(p))` is the dimension of the root-number-odd cuspidal sector, and at the four levels it is `{2, 6, 5, 11}` —
the `N₋` of §3, summing to 24 — so 167 "rings" with exactly one two-dimensional overtone, the golden one, where an
Ogg prime rings pure **[T for the genus identity; I for the resonance reading]**. We record a scan in which
the golden-in-the-even-sector condition holds at `{107, 167, 191, 251}` below 280, all `≡ 11 mod 12` — Condition 1
again, spectrally — without pinning 167 alone **[C]**. Notebook 93 extends the census: the golden factor `T² + T − 1` divides the Brandt
characteristic polynomial at exactly `23, 67, 107, 167, 191, 199, 251, 383` below 400, and `ℚ(√5)` is a weight-2
Hecke field at fifteen levels, in the four `a₂`-shapes Deligne's bound allows (§4c). The 24 appears twice more: Witten's `c = 24` holomorphic CFT
with partition function `j − 744` is our second route to the factor of two against Kerr/CFT's `c = 12`
**[T for Witten; I for the reading]**, and the twenty-four odd modes across the tower carry the `[24, 12, 8]` Golay code
— length 24, twelve information bits, minimum distance eight, three errors corrected — which we read as the
discrete face of your *information-theoretic* gravitational entropy (2022a) **[C for the parameters; I for the
reading]**. I put the Golay sentence here because it is the one place our 24 and your `S_g` meet on a mechanism
rather than a count.

**The ladder, stated and not paraded.** Our particle content is a lepton tower `m = m_e φⁿ` whose
exponents are walk-count ratios of `B₂(167)` — `n_e = Z_A n_c² − 1 = 107` by three independent routes,
`n_μ − n_e = 144/13`, `n_τ − n_μ = 305/18`, with a saturation `Z_A + Z_B − 1 = 17` we read as forcing
exactly three generations **[C for the exponents; I for the generation reading]**; a proton ratio `σ₃ · Q_b'(1) =
34 × 54`, where `Q_b'(1) = 2 dim J₃(𝕆)` holds only at 167 **[C]**; Koide's `K = 2/3` to `9 × 10⁻⁶` as an output,
which we label "explicitly not a theorem"; quarks as the inter-plane edges of the operator (all
in-plane submatrices are exactly zero) **[C]**, never as golden powers of the electron mass; four glueball masses on
integer multiples `N ∈ {7, 8, 11, 12}` of `Λ_QCD` **[C]**; and the depth hierarchy `m_Pl = m_e φ¹⁰⁷√(27/25)`,
`α_G = φ⁻²¹⁴ · 25/27`, which are postdictions and are listed last for that reason. *(2026-09-07, notebook 155.)* The Planck rung is `107.079330 ± 0.000023`, its fractional part `0.0793` being the `√(27/25)` prefactor, `½ log_φ(27/25) = 0.0800`; so `n_e = 107` as the framework integer and 'the Planck mass is the arithmetic origin of the height ladder' cannot both hold at the `10⁻⁴` level, and this note takes the integer with the prefactor as the residual **[C]**. And holding the muon equation's three inputs fixed and solving its fixed point at every prime below 400, the measured muon mass is reproduced at level 263 alone, the nearest competitor 240 PDG bars away — a consistency statement, not a derivation of 263, since the base, the stiffness and the digits are attached to that level; the tau's present error bar admits twenty levels (notebook 157) **[C]**. Each carries its own comparison
with PDG in our chapters, with a tier and a receipt; I have not reproduced the comparisons here, because this note is
about structure, and the repository is open to you if you want the numbers.

## 5b. The cascade — the cell at 8, 16, 24, and Latham's Lorentzian lattices

We are not sure the cell stacks. What we are sure of is the lattice ladder, and that Latham's even self-dual
Lorentzian lattices are its rungs with a `(1, 1)` plane added. Here is the ladder with its tiers, and then the
reading.

**The lattices [T].** Even unimodular lattices exist only in dimensions `8k`: `E₈` alone at 8; `E₈ ⊕ E₈` and `D₁₆⁺` at
16; the twenty-four Niemeier lattices at 24, of which the Leech lattice is the unique one with no roots. The even
self-dual Lorentzian lattices `II_{8k+1,1}` are unique in each dimension and split as `Λ ⊕ II₁,₁`: your `II₉,₁ =
E₈ ⊕ II₁,₁` with its ten fundamental roots (your Fig. 10), your `II₁₇,₁` with nineteen, and `II₂₅,₁`, whose reflection
subgroup Conway worked out — infinitely many fundamental roots, "a copy of the remarkable 24-dimensional Leech
lattice", your footnote 7. The laminated ladder `Λ_n` has kissing numbers `196560, 4320, 240, 24, 12, 6, 2` at
`n = 24, 16, 8, 4, 3, 2, 1` (Conway–Sloane), with `196560 = 240 · 7 · 9 · 13` and `4320 = 240 · 18` **[T]**; the three
lowest even rungs are the unit-group orders of the Eisenstein, Hurwitz and Cayley orders, `6, 24, 240`, and each
rung's theta series is a divisor sum with that order as leading coefficient, `r_{E₈}(2n) = 240 σ₃(n)` being
`Θ_{E₈} = E₄` **[T]**.

**The cell at each rung [T for the geometry; I for the physics].** The equal-spin Myers–Perry solution exists in
every dimension; at `d = 8k` it has `4k − 1` independent spins and `4k` axes, so `spins = {3, 7, 11}` and `vertices
= {4, 8, 12}` at `k = 1, 2, 3`, and the equal-spin isometry enhancement gives `dim SU(n) = n² − 1 = 8, 48, 120`, the
last two being the binary octahedral and binary icosahedral orders of the McKay correspondence **[T for the
arithmetic]**. The extremality ratio `r₊/a = 1/√(d − 3)` is golden only at `d = 8` **[T]**; at 16 and 24 it is
`1/√13`, `1/√21`. The photon-sphere and ISCO radii of the equal-spin cell are the perfect squares `(S + 1)²` and
`(2S + 1)²`: `16, 49` at 8; `64, 225` at 16; `144, 529` at 24 **[C]**, and `1/(S + 1) = 1/4, 1/8, 1/12`
is the entropy coefficient per rung, Bekenstein at 8 and Connes' `ξ₀ = 1/12` at 24 **[I for the reading]** — identically the photon's own cost per flip `1/(q + 1)` at the Hecke place `q = S_d`, which is also the Ollivier curvature quantum of a `(q + 1)`-regular graph, so the Bekenstein `1/4` is the coefficient at `q = 3`, not at the graph's own `q = 2`, where the photon's cost is `1/3` (thesis receipts `12_cosmology_gravity/sage/23`, `04_substrate/sage/62`) **[T for the identity]**. Our chapters read the
three rungs as the electromagnetic crystal (`E₈`, roots present), the heterotic two-cell rung, and the rootless
Leech top from which the descent compresses; the spins `3, 7, 11` as the colour count, the frustration and the
matter prime; and the twenty-four root-number-odd modes of the particle tower (§3) as the dimension of that top
**[I]** — a count that matches a dimension, and nothing more is claimed. The twenty-four Niemeier lattices are not
used; only `E₈³` (three generations × 240) and Leech are named.

**The jitterbug.** The cuboctahedron is one point of Fuller's one-parameter family `v(t) = {(±1, ±t, 0) and cyclic}`:
octahedron at `t = 0`, cuboctahedron at `t = 1`, icosahedron at `t = φ`, with the small icosahedron at `t = 1/φ` its
Galois conjugate — exact in `ℚ(√5)` **[T]**. The two twelve-vertex endpoints split their neighbours as `(4, 7)` and
`(5, 6)`, both summing to 11 **[T]**; the coordination cascade `12 → 6 → 2 → 0` down the laminated ladder is the same
fold continued to collapse **[T for the kissing numbers]**. We read that collapse as the BKL
decrystallisation and the cuboctahedron as the flat saddle **[I]**, and reads the triangular-to-pentagonal transition
of the golden cascade at 167 (§5) as the spectral face of the cuboctahedron-to-icosahedron passage **[I]**. Your
Lorentzian quasicrystals inflate by a Salem unit; our fold inflates by `φ` within each rung and the ladder
compresses between rungs; whether those are one motion is a question, not a claim.

**Where this touches you.** Your programme builds one Lorentzian quasicrystal per `II_{s,1}`; ours builds one
Euclidean rung per `8k`. At `k = 1` they coincide up to the `(1, 1)` plane (§6). At `k = 3` your construction would
stand on Conway's `II₂₅,₁`, whose fundamental roots are the Leech lattice itself — no finite reflection group, no
crystallographic seeds — which is exactly what our chapters mean by "the rootless top" (§10, question 15). And
your free boundary excludes BKL; our reading of the jitterbug collapse *is* BKL, with the cuboctahedron as the
regular alternative (§10, question 16).

**The rung above yours, and where matter first appears (notebooks 40, 41).** Latham, your footnote 7 records that
the fundamental roots of `II₂₅,₁` are a copy of the Leech lattice. Take that rung seriously and the cascade acquires
a top: `II₂₅,₁ = Λ₂₄ ⊕ II₁,₁`, rank `26 = 2Z_A + q`, one hyperbolic plane above the Leech crystal. Two things then
become computable.

*The Weyl vector is null, and the reflection group cannot change that.* In Conway's coordinates it is
`ρ = (0, 1, 2, …, 24 | 70)`, and `Σ_{k≤24} k² = 4900 = 70²`, so `ρ² = 0` exactly — the classical sum-of-squares
formula at `n = 24 = 2Z_A`, with the time component factoring `70 = q · S · b` **[T; the identity is one line]**.
The Weyl group of `II₂₅,₁` is generated by reflections in norm-`(−2)` vectors, and a reflection is an isometry of
the Lorentzian form, so `ρ² = 0` is preserved by the entire group — exhibited on four hundred explicitly constructed
norm-`(−2)` vectors **[T; C for the exhibition]**. On our side the massless mode is protected by the row-sum
identity at every level (§5); at 26 dimensions the same protection is a statement about a lattice and its reflection
group, with no dynamics in it at all. I offer that as the cleanest form of a masslessness argument I know how to
make, and as a question for you (question 25).

*Matter lives at the two ends of the cascade and nowhere in the middle.* Split each rung's theta series into its
Eisenstein part and its cuspidal part — vacuum and matter. At `d = 8` the `E₈` theta is `E₄` and the cuspidal space
is empty; at `d = 16` it is empty again; at `d = 24` the Leech theta carries exactly one cusp form, `Δ`; at `d = 32`
exactly one, `E₄Δ`; and at the bottom rung, the level-167 weight-2 space, fourteen **[T for the dimensions]**
(notebook 41). So the middle of the cascade is pure vacuum and matter appears only at the two ends, while `II₂₅,₁`
above it has no split at all — nothing has condensed yet. Read as physics that says the cascade itself, the
compression, is what creates the matter/vacuum distinction **[I]**. The equal-spin axis counts fall the same way:
`⌊(d − 1)/2⌋ = 12, 11, 7, 3, 1` at `d = 26, 24, 16, 8, 4`, which are the kissing number, the matter prime, the
frustration, the colour count, and one **[C]**, each step folding rotation planes into internal labels.

**Your seesaw, and where the six comes from on our side (notebooks 44, 45).** Latham, your volume argument closes
on `M_EW² ≈ M_vac M_Pl` precisely at six extra dimensions, which is the `II₉,₁` compactification. Our reading of
that is not a second derivation but an identification: our hierarchy is `G/α = φ^{−214} × 137`, a ratio of the
substrate's compression response to its shear response, and yours is the volume seesaw of an irrationally sloped
slice; we take them to be two parameterisations of one hierarchy **[I]**. What the six is on our side is
concrete. The cuboctahedron has fourteen faces, eight triangles and six squares; the eight triangles are rigid
through the jitterbug and their normals are the eight octant directions, and the six squares are the ones that
flex, their normals being the three coordinate axes with both signs **[C — Euler `12 − 24 + 14 = 2` checks]**. Six
is three axes times two orientations, and the jitterbug is the motion of exactly those six. The rank-26 Lorentzian
lattice sits inside our `d = 32` top as `32 − 6` with those six projected out **[C]**. So where your six is a count
of extra dimensions, ours is a count of flexing faces, three planes each taken twice.

**And the scale factor, which is where I think your paper and ours actually touch.** Your inflation factor is the
Salem number `λ₀ = 1.17628`, the Perron eigenvalue of the `E₁₀` Coxeter element. Ours is the golden ratio, from the
Elser–Sloane fold. They are not the same number, but `φ^{1/n_c} = φ^{1/3} = 1.17399` sits `0.20%` from yours, and
`λ₀³` sits `0.6%` from `φ` **[C]**. Our reading, which is a reading: the Euclidean fold inflates by a full golden
step, the Lorentzian one inflates by a third of it, because three colour channels partition each discrete scale
step **[I]**. That is a statement your construction could confirm or kill — whether the `E₁₀` Coxeter element's
scale factor is a colour-partitioned golden fold, or the near-agreement is a coincidence of two irrationals.

**The quaternionic rung of Hartnoll's ladder is golden, and the group was built by your colleagues (notebook
84).** De Clerck-Hartnoll-Yang name as their next step "the quaternionic modular symmetry associated to seven
dimensional cosmological billiards", with non-commutative prime factorisation as the obstacle. Latham, the
modular group of that rung is in Feingold-Kleinschmidt-Nicolai 2009 (0805.3018, Table 1), which I read today
in the relevant sections: the even Weyl group of `A₄⁺⁺`, the 7d pure-gravity billiard, is `PSL₂(𝕀)` over the
**icosians**, with "appropriate choices of field `F = ℚ(√5)`", the other rank-6 cases going to the Hurwitz
integers **[T]**. Their matrix action (5.64–5.65) is built from the pair `(a, a*)` where `*` is "the
conjugation in `√5`", which "amounts to interchanging `τ` and `σ` everywhere" and is "an involutive
automorphism of the ring of icosians … outer due to the conjugation in `√5`." That is the Galois involution
`√5 → −√5` that §2 calls the third face and §6 calls the Wick rotation, written into the modular group of the
seven-dimensional billiard. And their §5.9 realises `E₈` inside the icosians, simple roots in `𝕀 ∪ τ𝕀` with the
inner product `(a,b)_τ := x` where `a b̄ + b ā = x + τy` — "the second half of the 240 roots" in `τ𝕀`.
Notebook 84 builds it: their eight simple roots give the `E₈` Cartan matrix, reflections generate exactly 240
roots all of `(a,a)_τ = 2`, and the quaternion norms split as **120 with `N(a) = 1` and 120 with `N(a) = τ²`**,
ratio `φ²` — the two shells of our Elser-Sloane fold (§6) in their coordinates — and their `*` maps the
`N = 1` shell to itself and the `N = τ²` shell entirely out of the lattice, to `N = σ²`, exactly as our
conjugate projection does **[C]**. So the rung De Clerck-Hartnoll-Yang name as next is `ℚ(√5)`-arithmetic, its
group carries our Galois involution as an outer automorphism, and its authors' `E₈` is our fold. Two limits.
The "non-commutative prime factorisation" they name is what Brandt's groupoid was invented for and the Brandt
matrices are its Hecke operators — but our object is the ideal-class set of a definite order, Jacquet-
Langlands-dual to `GL₂(ℚ)`, i.e. to Hartnoll's `H²` rung, not to `H⁵`; the object nobody has built is
`PSL₂(O₁₆₇,∞)` on `H⁵`. And FKN build the group and the domain; the Wheeler-DeWitt quantisation on
`H⁵/PSL₂(𝕀)` — the odd Maass forms, the `L`-functions, the primon gas — is undone, and it is question 32.

Scoped from their §5.8, read in full (notebook 90): the `A₄⁺⁺` diagram is the affine pentagon with one node
hung off it — six walls in `H⁵`, five of them the 5-fold affine `A₄`; the finite Weyl group `S₅` is built
from the 120 icosian units, whose orders modulo `±1` are `{1, 2, 3, 5}` — so the rung has **corners of order
5**, which `PSL₂(ℤ)` does not, and `5` is the ramified prime of `ℚ(√5)`, our weak frequency; the `A₄` root
lattice is `{z ∈ 𝕀 : z* = z̄}`, exactly 20 units, with their (5.62) giving the `A₄` Cartan matrix **[T; C for
the checks]**. The isotropic point of the 7d billiard is the corner where the five affine walls meet, with
stabiliser containing `S₅` — the same point that gave `S₃` and colour on the `H²` rung. Whether the
elliptic term of the level-`p` cover of that rung vanishes by a Deuring-type criterion in the torsion fields
is a hypothesis I state and do not prove; the data is that `167` is inert in `ℚ(√5)`, `ℚ(ζ₃)`, `ℚ(i)` and
`ℚ(ζ₅)`, as are `23, 107, 263` — exactly the four levels of our Condition 1 in this range **[C]**.

## 6. The Boyle side — the fold, the Lehmer number, the Wick rotation

Latham, three things on your own objects, in order of how hard they are.

1. **The fold is unique [T, finite enumeration].** Take the eight simple reflections of `E₈` (Bourbaki numbering,
   chain `1–3–4–5–6–7–8`, node 2 on node 4) and pair them into four commuting pairs. There are 35 such perfect
   matchings. Exactly one satisfies the `H₄` Coxeter relations: `{1, 8}, {2, 5}, {3, 7}, {4, 6}`, i.e. along the
   `H₄` path with the 5-edge first, `ρ₁ = R₂R₅, ρ₂ = R₄R₆, ρ₃ = R₃R₇, ρ₄ = R₁R₈`. Your Fig. 4 gives
   `ρ₁ = R₄R₈, ρ₂ = R₃R₅, ρ₃ = R₂R₆, ρ₄ = R₁R₇` without a numbering; that is the same fold if your `1…7` is the long
   chain and your `8` is the branch node. So your fold, the Elser–Sloane fold whose rotation entries are the units
   of `ℤ[φ]`, and the only fold there is, coincide (`notebooks/04_coxeter_fold_e8_h4_e10.sage`).
2. **The folded Coxeter element is an `E₈` Coxeter element [C].** `ρ₁ρ₂ρ₃ρ₄` has characteristic polynomial `Φ₃₀`
   and order 30. Over `ℚ(√5)`, `Φ₃₀ = q₊ q₋` with `q₊ = x⁴ − (1/φ)(x³ + x² + x) + 1` (exponents 1, 11, 19, 29) and
   `q₋ = x⁴ + φ(x³ + x² + x) + 1` (exponents 7, 13, 17, 23); the two kernels are the two 600-cells, each stable
   under all four `ρᵢ`, exchanged by `√5 → −√5`. The traces of the Coxeter element on the two 600-cells are `1/φ`
   and `−φ`: the two roots of `T² + T − 1`, which is the golden factor of the characteristic polynomial of the
   operator I sent. I record that as a number and make nothing of it.
3. **Your Lehmer number from the Cartan matrices [T].** With `T_{2,3,r}` trees: `E₈ = T_{2,3,5}` (det 1) has Coxeter
   polynomial `Φ₃₀`; `E₉ = T_{2,3,6}` (det 0) has `(y − 1)² Φ₂ Φ₃ Φ₅`, Perron root 1; `E₁₀ = T_{2,3,7}` (det −1)
   has Lehmer's polynomial `y¹⁰ + y⁹ − y⁷ − y⁶ − y⁵ − y⁴ − y³ + y + 1`, irreducible, `λ₀ = 1.17628081825991750654…`,
   and its palindromic fold is `Q(μ) = μ⁵ + μ⁴ − 5μ³ − 5μ² + 4μ + 3` with `μ₀ = 2.02641794918696…` — your App. B,
   exactly. The step from our lattice to your scale factor is the sign of the Cartan determinant, `1 → 0 → −1`.
   I do not have `λ₀` from `φ`: `λ₀ ≈ φ^{1/3}` is a 0.2% near miss and PSLQ finds no relation (§6b).

Two smaller facts. The orthogonal projection of the 240 roots onto either 600-cell gives shells `1 ∓ 1/√5`, 120
each — the same two shells as our rotation matrix — but the plane itself is a different `H₄ ⊂ W(E₈)` embedding
from ours (conjugacy not checked). And the dimension count is the real difference between us: you cut `II₉,₁`,
ten Lorentzian dimensions, to `3 + 1`; we keep all eight Euclidean dimensions as the physics (the `d = 8` cell) and
read `ℝ⁸ = H₄ ⊕ φH₄` as parallel space plus acceptance window. Since `II₉,₁ = E₈ ⊕ II₁,₁`, our lattice is the
Euclidean summand of yours; the question I would put to you is in §10.


**Cubic, hexagonal, pentagonal — your crystallographic distinction on our cells.** Your Fig. 2 separates the
crystallographic finite Coxeter groups from the non-crystallographic ones (`I₂ⁿ` for `n ≠ 2, 3, 4, 6`; `H₃`; `H₄`).
On the operator that distinction is a theorem about self-loops. An elliptic curve's automorphism group has order
2, 4 or 6 and never 5, so the crystallographic symmetries — the square (`ℤ[i]`, `j = 1728`, `|Aut| = 4`) and the
hexagonal (`ℤ[ω]`, `j = 0`, `|Aut| = 6`) — are exactly the two cells with extra automorphisms (Eichler weights 2 and 3), present at the level
precisely because `167 ≡ 11 mod 12` — the `T₂` self-loops themselves sit at `j = 1728`, `−3375` and `8000`, not at
`j = 0` (notebook 86); the pentagonal, golden, non-crystallographic symmetry (`2cos 72° = 1/φ`)
*cannot* be a self-loop and is forced into the root-number-odd sector, the golden pair **[T for
the automorphism orders; C for the census at 167]**. The trace splits as `4 = 3 + 1`: the Eisenstein 3 plus one
cuspidal unit carried by the three small CM discriminants `{−4, −7, −8}` **[C]**. In our picture the fold
runs each cell from its cubic core (the FCC cuboctahedron, the vacuum) through the hexagonal `√−3` shell (the
Eisenstein cell, where the two-loop QED motive of §7b lives) out to the golden `√5` icosahedral edge (the matter),
and the jitterbug between cuboctahedron and icosahedron is the passage between the tiling and the non-tiling
symmetry **[I]**. Put against your objects: your two special cosmologies are the two crystallographic cells; your
Lehmer-scaled Lorentzian quasicrystal is the non-crystallographic side; the golden pair on our side is where the
non-crystallographic symmetry lives *without* being a lattice symmetry — which is why it carries the matter and
the root number −1 and nothing else does.

**A lead on Latham's object that I state as a lead.** Your Lorentzian quasicrystal's Coxeter element acts on its
`(1, 1)` block as a discrete boost by the Salem number `λ₀` of `E₁₀`, and the weighted point set is globally scale
invariant under the units of the real subfield of the Coxeter field: `ℝ^×₊` broken to a discrete group, a `q^ℤ`
realised inside an even self-dual lattice **[T for the invariance, your paper]**. That is the shape of the
object Connes' programme has wanted at the archimedean place — a Frobenius at infinity, a discrete scale where a
function field has `q^ℤ` and the real place has none. Our chapters record this as a reading and nothing more
**[I]**; it is question 19.

**Your graph question, answered in kind (notebook 39).** You ask what graph-theoretic properties spacetime
quasicrystals have and which problems they make tractable. Our object is a finite quotient of exactly that kind, and
every invariant is computable: fifteen vertices, nineteen edges, three-regular, girth three, diameter five, three
self-loops carrying the trace `4`; normalised-Laplacian gap `0.120`; the Ihara zeta inverse a degree-thirty
determinant factoring `1 + 1 + 4 + 24`; the non-backtracking closed-walk trace `Tr p_k(B)`, `4, 20, 18, 38, 60, 144` **[C]**. What it
makes tractable is the whole of this note: the partition function is a determinant, the spectrum is bounded by a
theorem, and the walk counts are integers. If your Lorentzian quasicrystals have natural finite quotients, those are
where I would compute.

## 6b. E₈ — the Lie algebra under the fold

Everything in §6 is about the root system. The Lie algebra it spans carries the counts that §3 hands to your
fixed point and the colour group the cell's three equal spins give, so here is that layer, with tiers.

**The packing and the roots.** `E₈` is the unique even unimodular lattice in dimension 8, with 240 roots; no packing
of unit balls in `ℝ⁸` is denser (Viazovska 2016) **[T]**. Projected to the Coxeter plane the 240 roots lie on eight
rings of thirty at radii `sin(πm/30)`, `m ∈ {1, 7, 11, 13, 17, 19, 23, 29}`; the Galois-conjugate 600-cell is the image
under `m ↦ 7m mod 30` (Dechant 2016) **[T]**. The 240 roots form a spherical 7-design (Bannai–Sloane 1981), so every
root sees the same fourth moment, `Σ_β (α·β)⁴ = 144` **[T]** — the number our chapters call the cavity.

**The branching staircase** (each step a theorem; the table is
carried here because you work with the same objects):

| subgroup | 240 roots split as | what appears |
|---|---|---|
| `E₈ ⊃ D₈ = SO(16)` | `112 + 128` (spinor) | the heterotic / Elser–Sloane split |
| `E₈ ⊃ E₇ × SU(2)` | `126 + 2 + 112` | the `56 = 7 × 8` of the `E₇` fundamental; the matter doublet |
| `E₈ ⊃ E₆ × SU(3)` | `72 + 6 + 162` | colour `SU(3)` appears; `162 = (27, 3) ⊕ (27̄, 3̄)` |
| `E₈ ⊃ F₄ × G₂` | `48 + 12 + 180` | `248 = (52, 1) ⊕ (1, 14) ⊕ (26, 7)`; `G₂` has 12 roots and dimension 14 |

**[T]** for every row (Lean-checked). The
readings on top: `F₄` is the matter side (its 26 is the traceless Albert algebra `J₃(𝕆)₀`), `G₂ = Aut(𝕆)` is the
gauge side with `SU(3)_C = Stab_{G₂}(e_{[111]})`, and `dim G₂ = 14 = genus X₀(167)` is the integer on which the
gauge side and the level meet **[I]**. The exceptional chain `G₂ → F₄ → E₆ → E₇ → E₈` (`14, 52, 78, 133, 248`) is the
right column of the Freudenthal–Tits magic square on `J₃(𝕆)`, and `E₈` at the `(𝕆, 𝕆)` corner is
`tri(𝕆) ⊕ tri(𝕆) ⊕ 3(𝕆 ⊗ 𝕆)` (Barton–Sudbery), `28 + 28 + 192 = 248` **[T]**; the order-3 outer automorphism of
`tri(𝕆) = so(8)` is what our chapters read as the colour permutation `C₃` — explicitly an identification and an open
problem, and one that touches Latham directly: the `SO(8)` triality route to three generations in Boyle 2020
(`e₆ = so(8) ⊕ 3(ℂ ⊗ 𝕆)`) and our `C₃` agree at the level of representation content and are *not* identified at the
algebra level in our text (§10, question 10). Two classical anchors bound the dimension: Hurwitz's theorem (the
Cayley–Dickson tower stops at `𝕆`, dimensions `1, 2, 4, 8`) as the upper forcer of `d = 8`, and the McKay
correspondence `{|2T|, |2O|, |2I|} = {24, 48, 120}` for `E₆, E₇, E₈`, with `120 = Σ mᵢ(E₈)` **[T]**.

**The SO(10) reading — where your 48 lives on the roots.** Under the `C₃` colour action the 72 neutral roots split
`72 = 40 + 16 + 16`: the 40 integer roots in coordinates 3–7 are `|Φ(D₅)|`, the SO(10) adjoint (our chapters' sterile
sector); the 32 half-integer neutral roots split by `D₅` spinor chirality into `16 (S⁺) + 16 (S⁻)`, one generation
and its anti-generation **[C, exact on the 240 roots]**. The full classification by how many of the three colour
references a root is orthogonal to gives `{40, 96, 66, 38}` **[C]**, the 96 being `3 × (16 ⊕ 16̄)`, three generations of
coloured spinors — this, and the shed set of §4.1.8b (`3 × 16 = 48` roots on the three vertices the flow strips), are
the two root-level faces of your `n_{1/2} = 48` **[C for the counts; I for the identification with your count]**.
The Brandt-sector correspondence `240 = 1 × 40 + 2 × 16 + 12 × 14` — Eisenstein on the `D₅` adjoint, the golden pair on
`S⁺ ⊕ S⁻`, each wild eigenvalue on a `G₂` fundamental — is the bridge between the root geometry and the operator
**[C for the arithmetic; I for the assignment]**. One honest negative from the same chapter: the neutral and
coloured sectors both have 72 roots, and that is *not* a duality (the axis swap maps only 60 of 72), recorded as a
coincidence **[C]**.

**A third route to the same `G₂`, and it is Latham's.** Farnsworth and Boyle (2015) extended the Chamseddine–Connes
spectral action to non-associative geometries on the octonions and found Einstein gravity coupled to a `G₂` gauge
theory with eight Dirac fermions as a singlet plus a septuplet **[T]**. The `G₂` our chapters reach as `Aut(𝕆)`, as
the genus of `X₀(167)`, and as the 14-dimensional obstruction to the naive rootful lift of the matter sector is, in
our reading, that `G₂`; the octonionic non-associativity is read as the frame-dragging non-commutativity of the
cell's three spins **[I]**.

**On λ₀ and φ, from our own earlier audit.** Before the present chapters, an audit of ours (T16, 2026-04-14) recorded
the minimal polynomial of your Salem number as the degree-10 Lehmer polynomial (as in notebook 04), verified that
it is Salem (one root outside the circle, its reciprocal inside, eight on it), and checked by PSLQ that **no
ℤ-linear relation with coefficients below `10⁶` exists among `λ₀`, `φ`, and 1**: different units of different fields,
the Euclidean `E₈` Coxeter element having all its eigenvalues on the unit circle and the real eigenvalue `λ₀ > 1`
appearing only when the time direction is added **[C]**. The audit's sentence stands: close numerically, algebraically
independent (§6). The same audit noted what §1 does: Damour–Henneaux–Nicolai's `E₁₀` of
11-dimensional supergravity and the BKL billiard on `ℋ⁹` is the `II₉,₁` of your construction **[T for DHN]**.

**Three generations and the exponents — a coincidence we record and do not use.** The three lepton class numbers
`H(197) = 17, H(263) = 23, H(349) = 29` are the three largest `E₈` Coxeter exponents, and there is no ninth exponent
because there is no exceptional algebra beyond `E₈`. We record the coincidence and take the generation count from the two
countings of §3 **[C for the numbers; I]**.

**The fold is arithmetic, in two exact senses (notebook 36).** Latham's fold sends the `E₈` Coxeter exponents
`{1, 11, 19, 29}` to the parallel space and `{7, 13, 17, 23}` to the perpendicular one. Those are exactly the
exponents `≡ ±1` and `≡ ±2 (mod 5)`: every prime in the parallel set splits in `ℚ(√5)` and every prime in the
perpendicular set is inert, and each half sums to `60 = 2h(E₈)` **[T — quadratic reciprocity on the eight
exponents]**. The golden cut of the root lattice and the splitting of primes in the golden field are the same
partition. Second: the power sums of the golden pair are the signed Lucas numbers, `(1/φ)^k + (−φ)^k = (−1)^k L_k`,
and the run `L₂ … L₈ = 3, 4, 7, 11, 18, 29, 47` is, on our side, the colour count, the trace of the operator, the
frustration `b`, the matter prime `β₀`, the Coxeter number of `E₇`, the largest `E₈` exponent, and the thermal depth
**[T for the identity; I for the names]**. Your Lehmer number plays the same role for `II₉,₁` — its power traces
are the integers of your inflation — and our golden pair is the Pisot cousin of your Salem number, one rung down.
Third, on the Albert algebra of your 2020 paper: the weight-4 cusp space at 167 splits into exactly two Galois
orbits, of dimensions `15 + 26 = 41`, and the 26 — your traceless `J₃(𝕆)` — has Fricke sign `+1` and Hecke traces
`11, 34, 83, 93, 222` at `q = 3, 5, 7, 11, 13`, all integers of ours, with the weight-2 matter sector mapping onto
it by a theta lift **[C for the orbit and the traces; I for the reading as the `D = 4 → D = 5` oxidation]**.

**A Jordan-algebra face of the wild sector, for Latham (notebook 38).** Each eigenvalue `λ` gives a rank-two
spin-factor element through the Ihara quadratic `qu² − λu + 1`, whose discriminant `λ² − 4q` is the light-cone form:
every cuspidal mode has `λ² − 4q < 0` (inside the cone, on the circle) and the photon has `9 − 8 = +1` (outside).
Inside the cone the wild sector splits again at `|λ| = q = 2`: four modes above, `{2.639, 2.412, −2.430, −2.549}`,
eight below, none on the threshold — `4 + 8 = σ₁ + rank E₈` **[C]**. The reading that the four are the modes that
flip faster than the isogeny and the eight slower is ours **[I]**; the split itself is exact.

**Latham, the octonion layer — and two of your own papers are already in our chapter.** Our gauge chapter is
built on the octonions from the lattice side, and it cites you twice, which I only registered properly on a full
re-read.

*Your `G₂`.* Colour here is the octonion stabiliser: `G₂ = Aut(𝕆)` and `Stab_{G₂}(e_{[111]}) = SU(3)`, so colour is
what survives after the time axis is pinned, with `Im 𝕆 = 1 ⊕ 3 ⊕ 3̄` **[T for the Lie theory]**. Seven independent
routes reach the same group with `dim = 8`, including the general-relativistic one where an eight-dimensional
Myers–Perry hole with three equal spins has its isometry enhanced from `U(1)³` to `U(3)` — so Cartan's 1914 theorem
and Gibbons–Lü–Page–Pope's enhancement give the same group from the same input **[T for both]**. Farnsworth and
Boyle 2015 is the third: your non-associative extension of the spectral action produces Einstein gravity coupled to
a `G₂` gauge theory with eight Dirac fermions as a singlet plus a septuplet, and that is the same `G₂` **[T, your
result]**. Our reading of why non-associativity is there at all: it is frame-dragging. Rotating about two of three
equal spin axes in the two orders differs, so `(R₁R₂)R₃ ≠ R₁(R₂R₃)`, and the non-associative triples number
`168 = |Aut(Fano)| = |PSL(2,7)|` **[T for the count; I for the frame-dragging reading]**.

*Your Albert algebra.* `F₄ = Aut(J₃(𝕆))` is the matter side of `E₈ = F₄ × G₂`, `248 = (52,1) + (1,14) + (26,7)`, and
the 26 is the traceless Albert algebra **[T]**. The framework's spectral reach-throughs climb the right column of
the Freudenthal–Tits magic square on `J₃(𝕆)`: `|det B| = 27 = dim J₃(𝕆)`, `N_{B₆} − β₀ = 133 = dim E₇`,
`|Φ(E₈)| + rank = 248` **[C]**. So our arithmetic anchor sits at a specific point of the construction your 2020
paper works in.

*Your triality, and the question.* Our chapter says this in as many words, and it is a named open problem there:
the `SO(8)` triality you use for three generations, through `e₆ = so(8) ⊕ 3(ℂ ⊗ 𝕆)`, is at the level of
representation content our `C₃` colour permutation — and identifying the two at the algebra level is open on our
side, not closed **[I; recorded as open]**. The deepest corner of the magic square is
`e₈ = tri(𝕆) ⊕ tri(𝕆) ⊕ 3(𝕆 ⊗ 𝕆)`, with `tri(𝕆) = so(8)` carrying exactly the order-three outer automorphism we
read as colour. That is question 27, and it is the one I would most like you to answer.

*Where it lands: Pati-Salam.* Chamseddine–Connes–van Suijlekom showed that the first-order condition
`[[D, a], b°] = 0` is the single axiom cutting the finite algebra from `ℍ_R ⊕ ℍ_L ⊕ M₄(ℂ)` — Pati-Salam — down to
the Standard Model **[T, JHEP 2013]**. We tested it on our operator, with the Atkin–Lehner involution as the real
structure: **it fails on every one of twenty pairs** **[C]**. So this object sits at Pati-Salam, with the Standard
Model as the broken phase and the Ricci surgery `15 = 12 + 3` as the discrete breaking **[I]**. Your Kähler–Dirac
paper with Deng gets four fields per generation, which is also Pati-Salam. Two independent arrivals, neither aimed
there — question 28.

## 7. The gravitational Ward identity you asked for, and the mirror at extremality

**The ask** (2026c §5): another example of a *gravitational* Ward identity protecting a structural property of a
theory defined in flat spacetime that does not itself involve gravity.

**Candidate A — the fixed point of the gravitational parent, offered as the example (notebooks 122, 124, 135).** The flat-space
theory is the gauge theory on the graph, `L_q = (q + 1)I − T_q`; its photon sits at exactly zero and every other state at or above
`(√q − 1)²`. The gravitational parent is the normalised Ollivier–Ricci flow on the edge weights — by Friedan the one-loop RG of a sigma
model, a diffeomorphism-covariant object **[T]**. Two things about it are theorems: a weighting is a fixed point of the flow iff its
Ollivier curvature takes one value on every live edge — the discrete vacuum Einstein equation `Ric = Λ g` — and an edge's share of the
total dies iff its curvature stays above the surviving core's, the normalisation cancelling exactly **[T, two lines each]**. The flow
on `B₂(167)` reaches such a fixed point from every start tested — Brandt weights, uniform weights, noise up to `±60%`, self-loops
scaled or moved — with `Λ = κ* = −0.2176…` pinned to 45 digits, an algebraic number and not one of our constants, sign anti-de Sitter
**[C]**. Along the way the physical gap opens — `3 − λ₂` goes `0.36 → 0.88` — while the most negative eigenvalue is driven toward the
mirror of the massless mode, `−2.55 → −2.94` **[C]**. The property protected is the identity-protected zero mode surviving the surgery
`15 = 12 + 3` with the gap to the rest of the spectrum widened, and the ghost-side mode driven to the near-mirror of the physical one.
Its honest boundary: it is non-perturbative — a fixed point and an inequality, not a relation among renormalisation constants — and
"the flow is the model's gravity" is a reading the example does not need. This is the item I would ask you to shoot at.

**Candidate B — the arrow, as a dissipation identity (thesis receipt `04_substrate/sage/64`).** The same operator
carries a second candidate, and this one is exact rather than measured. The walk on the cells is reversible —
stationary measure `2/|Aut(E_i)|`, symmetric conductances — and its relative entropy obeys
`dR/dt = −½ Σ c_{ij}(f_i − f_j)²/(f_i f_j)` exactly over `ℚ`: on this object the second law is an identity rather
than an inequality **[T]** (five trials exact). What it protects is the arrow, and the gap staying open through the
surgery `15 = 12 + 3` at every Hecke frequency, for all `t`. It is the theorem underneath the *measured*
monotonicity of the heat-kernel entropy `W(t) = tI(t) + N(t)` that §2c quotes and §7c develops; what it does not do
is compose Perelman's `W` out of Deligne, and I do not claim that it does.

**The trivial shape, for completeness.** The row-sum identity — every vertex has exactly `q + 1` degree-2
isogenies — protects the photon at zero and the speed limit `c = q + 1`; it is an identity, not an inequality, and
it is the constant eigenvector of a regular graph. It has the *shape* of your sentence and none of its depth.

**What we have not done.** Your `Z₁ = 1` rests on the cubic vertex being a Gram determinant. Our cubic walk count is
`N_{B₃} = 18 = 6 × 3` — three triangles in the graph — and its BCJ kinematic square is `Z_B² = 36`, a perfect square
but not a Gram determinant. Whether any cubic vertex on a regular graph has a Gram-determinant form is unchecked on
our side **[open]**; it is the computation this ask most directly suggests.

**The mirror at extremality — the difference to raise.** Your black mirror assumes `m > m_extr` (two real roots,
`r₋ < r₊`) and never reaches the Cauchy horizon. Our cell is the extremal equal-spin Myers–Perry hole in `d = 8`:
`a = M`, `T_H = 0` exactly, `r₊/a = 1/√5`, and it is the extremality that brings in the attractor mechanism — horizon
moduli fixed by charges, arithmetic, `N(D) = h(D)` (§1). The involution we called the sheet swap, `U`, commutes with
the whole Hecke algebra and cuts the module `13 + 2`; if it is the arithmetic face of a horizon mirror, it is a
mirror at extremality. So the question (§10): what does the black-mirror construction become when your two roots
coincide, where our cell lives? Two further leads, recorded and not built on: your `T_g < 0` for our kind of universe
against the Lee–Yang statement on the graph (`T_q ≥ 0` makes the Ising model ferromagnetic, so every partition-function
zero is on the unit circle, `30/30` at every `q` **[C]**); and your free boundary's null condition on the mirror
surface against the Hecke horizon `q = 13 = N₊`, where the last negatively curved edge of the graph disappears and
`g₀₀ = 1 − Δ(q)/Δ(13)` reaches zero **[C]** + **[I]**.

**And the information question, which the finite object dissolves rather than answers (notebook 39).** You leave
propagators in the mirror spacetime and how information leaves the horizon as future work, with the reading that
information is confined to the horizon classically and leaks off it quantumly until evaporation. On our side there is
nothing to lose it into. The operator has a real spectrum, and it is self-adjoint in the Eichler mass-weighted form
(the weights are the automorphism counts `2, 1, …, 1, 3`; symmetry defect `4 × 10⁻¹⁶`), so `U(t) = e^{iH²t}` is
unitary to `10⁻¹⁵` at every time tested **[C]**. A finite-dimensional unitary evolution cannot lose information,
there is no interior for it to hide in, and at extremality the Hawking temperature is exactly zero, so the cells
never evaporate **[T for `T_H = 0`]**. The closed-geodesic sum you would want for a propagator is the Ihara zeta,
`det(I − uB + 2u²I)`, of degree thirty. This is a difference of kind: your mirror removes the interior and keeps the
evaporation, ours removes both.

**Two more of your questions, one line each.** *Q4, the path integral over `Z₂`-symmetric configurations and whether
all saddles are time-symmetric:* on the graph the path integral is the Ihara zeta, `ζ(u)⁻¹ = det(I − uB + 2u²I) = exp(−Σ_m N_m u^m/m)`, a sum over closed-geodesic histories, and it is unitary — all 28 cuspidal poles lie on the
Ramanujan circle `|u| = 1/√2` by Deligne **[T for the identity; C on the matrix]**; its dominant saddle, the
Eisenstein mode, has root number `+1` at every level of the tower, and the only root-number-odd sector at the vacuum is
the golden pair **[C]** (notebook 05). That is the closest thing we have to "the saddles are time-symmetric except for
one chiral pair"; it is a statement about a finite operator, not about your path integral. *Q15, how information
leaves the horizon:* `B` has a real spectrum, so `U = e^{iH²t}` is unitary for the spectral inner product (verified
to `10⁻¹⁵`), the ghost sector is Krein-decoupled, and the Ihara path integral is unitary — a finite-dimensional
unitary system cannot lose information **[C]**. That answers "is it preserved" on the
finite object and says nothing about the mechanism by which it leaves, which is your question.


**The ergosphere — where the indefinite metric comes from, and what a mirror at the horizon does to it.** Our
Krein form is not postulated. Our reading: inside the ergosphere of the
extremal cell `g_tt` changes sign, frame-dragging makes the angular-momentum algebra non-commutative, and the
seven negative-norm directions of `Π₇` are read as those ergosphere directions, the eight positive ones as the
`E₈` rank; supersingularity itself is read as "orbits inside the ergosphere" (the quaternionic endomorphism ring
recording the non-commutativity) **[I]** on a computed signature **[C]**. For your Krein-space programme that is
a physical origin for the indefinite inner product, offered as a picture: the ghost sector is the region where
the Killing time is spacelike. For your black mirror it is a question with content: the mirror glues two
exteriors at the horizon `r₊`, and for a rotating hole the ergosphere `r₊ < r < r_ergo` lies *outside* the gluing
surface on both sides — so the ergosphere, and with it whatever plays the role of the ghost sector, is doubled
by the mirror rather than removed. At extremality, where our cell lives, the ergosphere and the horizon touch at
the poles. What the black-mirror construction does to the ergosphere region, and whether its two copies are the
`(8, 7)` and its mirror image, is question 14.


## 7b. Loops — from your three loops backwards into ours

**Your calculation, as I read it (2026c; 2026b; 2023).** The four-derivative scalar with cubic and quartic couplings
is the conformally flat limit of quadratic gravity; its renormalisation to three loops has field and vertex
constants `Z_σ, Z₁, Z₂, Z₃, Z₄`, and the diffeomorphism invariance of the parent theory yields the Ward identity
`Z_σ = Z₁ = Z₂`, equivalently `Z₄ = Z₃² = Z_σ⁻¹` — the statement that the only local term allowed is the perfect
square. With `λ₄ = 0` the theory is Galileon-invariant and the cubic vertex is a Gram determinant of the momenta,
which gives the enhanced momentum factorisation behind `Z₁ = 1` to all orders. The theory embeds in an O(1,1) host
and maps to O(2) `φ⁴` at negative coupling, `λ² = −g/3`, with equal beta functions to all orders (checked to three
loops); Euclidean correlators are IR finite off-shell to all orders by shift symmetry; the Euclidean action is
positive, so a lattice formulation exists and its continuum limit is named as future work. Tree-level positivity
of all probabilities follows from the hidden ghost parity (2026b). And the one loop that touches cosmology: the
dimension-zero field's `1/4k³` vacuum coupled to the trace anomaly gives `n_s − 1 = −7α₃/π` (2023).

*The double copy as a dictionary, tested (notebook 113)* **[C for the arithmetic; I for the rows]**. Writing the
amplitude/arithmetic parallel of §1 as a dictionary and checking it against every exact statement on both sides: the
helicity flip is the Galois flip `φ → −1/φ` (our C); the real part of the amplitude, which is the impulse, is the trace
`σ₁ + σ₂`; `|A|²` at one helicity is the square at one real place, which is what our lepton masses and our `G/α =
φ^{−214}` use; the sum over helicities is the full height, which is not the mass; the BCJ double copy `n·n` is the
one-place square, and the variant with the Galois-conjugate second numerator is the norm, `±1` on the ladder. No row
contradicts anything exact, and one naming collision in our own chapters was found and fixed by it. Two readings fall
out: a chiral lepton mass is a one-helicity probability, and the baryon asymmetry's exponent `47 = Tr(φ⁸)` is the
unpolarised one, so both of your sheets enter it. What does not fall out is a map from the Kerr spin parameter `q·a`
to our rung depth; nothing fixes it, and the one numerical candidate we found is not claimed.

**What we checked on your side [C].** Reproducing your three-loop tables in exact arithmetic (attachment 1 of the
August note; `2608.12210_audit.py`): with the two sign corrections to (6.12) and the (5.8)/(6.20) restatement now in your
hands, `Z_σ = Z₁ = Z₂` holds at three loops exactly, and the corrected constants preserve the RG
trajectory — the residual printed by the uncorrected tables (`20λ⁶/9`) vanishes with the corrections. That is the
whole of what we have done *on your calculation*; everything below is ours.

**Backwards, layer one — the Feynman rules are walk counts.** Our chain is
`𝕆 → Fano → G₂ = Der(𝕆) → SU(3)_C = Stab_{G₂}(e_{[111]}) → FCC → jitterbug → B₂(167) → walks → ℒ`, whose first
arrows are theorems (Hurwitz; Chevalley–Schafer; Borsten–Duff 2015) and whose last is Matsuura–Ohta 2022 (the Ihara
zeta is a Kazakov–Migdal lattice-gauge partition function) **[T]**; the dictionary in between is a reading **[I]**
on computed integers **[C]**:

| element | object on the operator | value |
|---|---|---|
| photon propagator | the Eisenstein mode, `λ = 3` | `1/(β* − 3)` |
| electron propagator | the golden pair | `(β*I − B|_{orbit-a})⁻¹` |
| quark propagator | the twelve wild eigenvalues | `(β*I − B|_{orbit-b})⁻¹` |
| gauge kinetic term | closed non-backtracking 2-walks | `N_{B₂} = 20 = σ₁ S` |
| cubic vertex | 3-walks | `N_{B₃} = 18 = n_c Z_B` |
| plaquette `F²` | 4-walks | `N_{B₄} = 38` |
| five-point | 5-walks | `N_{B₅} = 60` |
| the EM closure | 6-walks | `N_{B₆} = 144 = Z_A²`, minus `b = 7` |

The path integral is the Ihara zeta, `ζ(u)⁻¹ = det(I − uB + 2u²I) = exp(−Σ_m N_m u^m/m)` — with `N_m = 4, 5, 10, 13, 24, 83, 144, …` the Ihara counts, a different sequence from the framework's walk counts `N_{B_k} = Tr p_k(B) = 4, 20, 18, 38, 60, 144, …`, which are the Lagrangian's Taylor coefficients, the two agreeing only at `k = 1` (thesis receipt `10_sm_lagrangian/sage/14`) — a sum over closed-geodesic
histories, unitary because every cuspidal pole sits on `|u| = 1/√2` **[T for the identity; C on the matrix]**; the
Seeley–DeWitt coefficients of the spectral action are the same walk counts (`a₀ = 15, a₂ = 20, a₄ = 38, a₆ = 144`)
**[C]**, so path integral, spectral action and Lagrangian are one generating function **[I]**.

**Layer two — renormalisation is a finite iteration, and there are no `Z`'s.** Our dictionary
**[I]**: bare coupling `= 144` (the raw closed-walk count); counterterm `= −7` (the Fano-frustrated
modes that do not close); loop corrections `= the resolvent trace Tr[B(β*I − B)⁻¹] = Σ_k σ_k/β^k` over all closed
walks of all lengths; the running coupling `= the Banach iteration β₀, β₁, β₂, …`; the renormalised coupling `= the
fixed point β*`. The decisive point is a theorem and a computation, not a reading: the spectrum is bounded — the
Eisenstein value 3, everything else below `2√2` by Deligne — so the walk sum converges geometrically at rate
`≈ 2√2/137 ≈ 0.02`, three iterations to fifteen digits; **there is no infinity to subtract**, and the only subtraction
is the integer 7 **[T for the bound; C for the convergence]**. We call Deligne's bound "the analogue of
asymptotic freedom, exact rather than perturbative" **[I]**. This is the deepest contrast with your calculation and I
state it plainly: your renormalisation is a relation among divergent constants, protected by a Ward identity; ours
has no renormalisation constants at all — the phrase "`Z`-factor" does not occur in our chapters — because the
regulator is the finiteness of the module and the Ramanujan bound. Whether that is a strength or a sign that the two
calculations are about different objects is a question for you (§10, question 12).

**Layer three — the QED ladder** is in the working document (§7b there, notebook 22, with every input printed and the digit string varied); one ex-ante prediction from it, `C₅/C₄ = −n_c`, sits `2.5σ` from Volkov's five-loop value and on Volkov's side of his 5σ discrepancy with AHKN **[C]**.

**Layer four — where the two calculations touch.** (i) *The 7.* Your tilt is `−7α₃/π` with `7 = β₀` at six flavours;
our coupling is `1/(144 − 7)` with `7 = b = 11 − 4`, the counterterm of layer two; our tilt is `1/(4 · 7)`. Same
integer, three formulas; not derived as one thing, recorded as a place to look. (ii) *The Gram determinant.* Your
`Z₁ = 1` rests on the cubic vertex being a Gram determinant; our cubic is `18 = 6 × 3`, three triangles, and its BCJ
kinematic square is `6² = 36` — a perfect square, not a Gram determinant; the finite analogue of your mechanism is
unchecked **[open]**. (iii) *Finiteness.* Your IR finiteness is to all orders by shift symmetry; our finiteness is
exact by the Ramanujan bound. Your non-perturbative gap on the lattice is future work; our gap `(√2 − 1)²` is a
theorem on the graph and the continuum limit is our open problem — the two programmes are open in opposite
directions, which is the most useful thing in this section.

**The double copy — which is not in your papers, and may be the example you asked for.** None of the fifteen
papers mentions the double copy (BCJ, KLT, colour–kinematics, Kerr–Schild); checked exhaustively against the text of all fifteen. In
our chapters it is used in three places: the rapidity doubling of AHO 2020 as the depth doubling `107 → 214` **[T
for AHO; I for the depth]**; the BCJ kinematic square of the walk-count Feynman rules, which sends the gauge kinetic
`σ₁ S = 20` to `S² = 25` and the gauge cubic `n_c Z_B = 18` to `Z_B² = 36` **[I]** — and `36` is your `n'₀`, so on our
side your dimension-zero count is the graviton cubic vertex as the square of the gluon cubic; and Witten's
`c = 24` against Kerr/CFT's `c = 12` **[T for Witten; I]**. Now the point that matters for §5 of your paper.
Colour–kinematics duality (Bern–Carrasco–Johansson 2008, 2010) is precisely a gravitational statement — the
double-copy amplitude is diffeomorphism-invariant — that is equivalent to a structural property of the flat-space
gauge theory with no gravity in it: its kinematic numerators can be chosen to satisfy the Jacobi identities of the
colour factors **[T for BCJ]**. That is the shape of your sentence, in the amplitudes literature, and it is a
*perfect-square* construction of gravity from gauge numerators — the gravity amplitude is `Σ n n/D` where the gauge
amplitude is `Σ c n/D`. Whether the diffeomorphism Ward identity that protects your `(□φ)²` is the double copy's
diffeomorphism invariance seen from the gauge side is a question I cannot answer and you can (§10, question 11).
I flag it as the largest single thing our reading of your programme suggests you are not using.

**Where the double copy could do work for you — three places, with the papers.**

1. *Your parent theory has a double-copy construction.* Conformal (Weyl²) gravity amplitudes are the double copy
   of Yang–Mills with a dimension-six gauge theory, the `(DF)²` theory, whose gauge field is dimension-zero in four
   dimensions and which "contains modes with a wrong-sign propagator, echoing the behavior of conformal gravity"
   (Johansson–Nohle 2017, arXiv:1707.02965); adding scalars gives Maxwell–Weyl gravity, and quadratic gravity with
   both `R²` and Weyl² has been reached the same way from higher-derivative QCD (JHEP 03 (2022) 074) **[T]**. Your
   four-derivative scalar is the conformally flat limit of exactly that gravity. So the flat-space object you
   renormalise — dimension zero, four derivatives, a Krein-space ghost — has a gauge-theory sibling in the `(DF)²`
   factor, and the gravity theory that supplies your Ward identity may be literally the square of two flat-space
   theories, one of which looks like yours **[I; question 11]**.
2. *Gravitational symmetries are products of gauge symmetries.* General covariance, local Lorentz invariance and
   local supersymmetry of the double copy are derived from the flat-space Yang–Mills symmetries of the two factors
   (Anastasiou–Borsten–Duff–Hughes–Nagy 2014, arXiv:1408.4434), and the BRST transformations of the
   graviton–two-form–dilaton system follow from the BRST-covariant product of two Yang–Mills theories ("Gravity as
   gauge theory squared: a ghost story", 2018; Borsten's 2020 review) **[T]**. If that mechanism applies to
   quadratic gravity, then the sentence you find fascinating — a gravitational Ward identity protecting a
   flat-space structure — has a reason: the gravitational identity is itself assembled from flat-space Ward
   identities, and it protects the perfect square because the double copy *is* a perfect square **[I]**.
3. *Your Galileon question (Q13) is a double-copy question.* Galileon theories arise as double copies of the
   non-linear sigma model (the special Galileon as NLSM ⊗ NLSM: Cachazo–He–Yuan 2014; Cheung–Shen 2017), and their
   Gram-determinant vertices and enhanced soft limits are the double-copy structure seen in the interactions
   **[T for the special Galileon]**. "Derive `Z₁ = 1` from Galileon symmetry" may therefore be "derive `Z₁ = 1` from the
   double copy of a shift-symmetric theory" **[I]**.

Two smaller leads, recorded only: the Kerr–Schild double copy (Monteiro–O'Connell–White) maps your sub-extremal
black-mirror geometries to gauge fields, so the two-sided charges `2Q`, `2M` have a single-copy face; and
cosmological correlators have double-copy constructions in the recent literature, which would bear on the
dimension-zero correlator behind your `n_s`. Neither is worked here.

**Two more of your open items, in the register where our object differs from yours (notebook 42).** You leave
on-shell infrared finiteness to a Kinoshita–Lee–Nauenberg extension plus unitarity, modelled on `e⁺e⁻ → hadrons`
where the cross section is the imaginary part of an infrared-finite off-shell photon self-energy (2026c §7); and
positivity beyond tree level is blocked by collinear divergences (2026b §VI). Our self-energy is the resolvent
`Tr[B(βI − B)⁻¹]`, and it is a sum over fifteen poles at the fifteen eigenvalues, all real, all inside
`[−2.549, 3]`. At the coupling's own fixed point it is `0.0318750654…`, an exact rational, splitting photon
`+0.0224`, golden `−0.0071`, wild `+0.0166` **[C]**. There is no integral to regulate, no collinear region, and no
divergence to cancel — the object has no continuum in which one could form. That is not a solution to your problem;
it is a demonstration that the problem is a feature of the continuum rather than of the theory. The related
positivity is the Ramanujan bound: the cuspidal modes decay as `(√2/3)^k` relative to the photon and can never reach
it, which is the graph's form of "ghosts cannot propagate as massless states" **[T]**.

**The reason I think this is more than a dodge: the flow splits the self-energy into its infrared and ultraviolet
parts, geometrically (notebook 43).** Your off-shell finiteness comes from shift symmetry and holds to all orders;
the on-shell statement is the one you leave to a degenerate-state sum. Here the two scales are separated by the
Ricci flow of §7c rather than by a regulator. Split the self-energy by vertex into the flow's twelve-vertex core and
its three shed vertices: at the coupling's fixed point the core carries `29.4%` and the shed `70.6%` **[C]** — the
infrared, geometric part is the smaller one, and the correction lives mostly on the vertices the flow strips.
After the surgery the two blocks are disconnected, so those parts cannot mix at any order; the core's own spectrum
lies in `[−2.477, 2.901]` and its resolvent is finite off it. There is no soft region because the flow has already
taken the scales apart. The same split reads the coupling itself: `α⁻¹ = 144 − 7`, where the walk count `144` needs
all fifteen vertices — the shed carries eighteen of it — and the `7` is computable from the core alone, since the
golden polynomial divides the core's characteristic polynomial **[C]**. Ultraviolet count minus infrared invariant.

And the degenerate-state sum you would need is already the object: `N_{B_k}`, the non-backtracking closed-walk trace `Tr p_k(B)` at length `k`, is `4, 20, 18, 38, 60, 144`, and the generating function `Σ_k N_{B_k}u^k/k` converges
inside the Ramanujan circle `|u| = 1/√2` because the spectrum is bounded **[T for the convergence; C for the
counts]**. Summing over degenerate configurations at each order returns an integer. Finally the massless mode
survives the separation: on the flat graph it is the constant vector exactly, and on the curved core it is the
Perron vector, still strictly positive, with eigenvalue `2.9005` against `3` **[T for Perron–Frobenius; C for the
value]**.


## 7c. IR, UV, and the Boltzmann side — your fixed point and our flow, pointing opposite ways

**Your fixed point is ultraviolet; ours is infrared.** Your `(12, 48, 36, 0)` is a UV fixed point of the Wetterich
flow: `k → ∞`, all four gravitational couplings stationary, `G` softening into the IR as `1/G(k) = 1/G(0) + 3k²/π`
(2025). Our fixed point is the endpoint of a flow in the other direction: the normalised Ollivier–Ricci flow
`dw/dt = −κ w` on the graph, run to `t → ∞`, collapses the three bridge edges and the one triangle edge and leaves the twelve-vertex core — the
FCC cuboctahedron of our substrate — with the three shed vertices `{0, 11, 12}` carrying the colour trace **[C]**
(notebooks 18, 32; the reading of the core as the substrate's cuboctahedron **[I]**). By Friedan the Ricci flow is the
one-loop RG of a sigma model running toward the IR, so on our side "the geometry is the IR fixed point" is the literal
statement **[T for Friedan; I for identifying the graph flow with it]**. Your `G` runs to zero at `k → ∞` because
matter loops screen it; our electromagnetic frequency (`q = 2`, mean curvature `−0.175`, nine negative edges of
nineteen) is the one still compressing, and the gravitational frequency (`q = 7`, mean curvature `+0.167`, twenty-six
of thirty-nine edges positive) is already past its collapse **[C]** — our chapters read that sign flip as why gravity
is weak in the IR **[I]**. The two programmes meet at the integers (§3) and point in opposite directions in scale.
That is a fact about the two objects, not a contradiction, and I would rather state it than hide it. That endpoint is not only a decomposition: every surviving edge carries one curvature `κ* = −0.2176…`, which is the discrete vacuum Einstein equation with a cosmological constant, and the fixed points of the flow are exactly the weightings for which that holds **[T for the characterisation; C for the constant]**.

**Two clocks on one graph — the Boltzmann side.** The same operator carries two rates. The Ricci flow closes the
core–shed bridges exponentially at `ε = 0.655` (log-linear fit, `R² = 0.9998`; our earlier run's `0.653`) **[C]**; the
heat kernel `u(t) = e^{−tL} δ_v` thermalises at the spectral gap `λ₁ = 0.1202` **[C]**. Their ratio `ε/λ₁ = 5.45` is
what our chapters call the confinement number: geometry freezes five times faster than heat spreads **[C for the
two rates; I for the name]**. The two rates are on one clock, because both come from one random walk `P = B/3`:
Ollivier's `κ` is the Wasserstein contraction of `P` per step and `L = I − P` is its generator, so `ε/λ₁` is not a
choice of units **[T for the definitions]**. Our chapter's reading of the race is the part I would put in front of
you: if the ratio were below one, the heat would equilibrate before the geometry could form and every initial
perturbation would dissipate — no localised excitation, no confinement, a thermal bath at every scale; above one,
the cuboctahedron crystallises first and the three shed vertices are left as localised excitations on a frozen
geometry, held there not by a barrier but because the flow has removed the edges that would carry them out **[I — "the Ricci
flow outruns the heat"]**. (The rates in this section are those of the flow with curvature held fixed; with the curvature
recomputed at every step the bridge's share decays asymptotically at `|κ*| = 0.218`, the fixed point's constant curvature, so the
ratio is `1.8` rather than `5.4` and still above one **[C, notebooks 124, 130]**.)
The same chapter ties the ratio to Connes: the geometry wins because `λ₁ > 0`, which is the discrete face of
`χ ≥ 0` **[I]**. On one `t`-grid the bridge weight falls five orders of magnitude while the
Boltzmann–Shannon entropy `−Σ u log u` of the heat kernel climbs from `0.58` to `1.83` (notebook 32). That is an
adiabatic separation — a geometry that freezes first, then a Boltzmann mixture over the heat-kernel times the flow
visits — and it is the shape in which Perelman's `W` was written: he gave `W` a statistical-mechanical reading, `τ`
the temperature and `log Z` a partition function, and on the graph `N(t)` is literally the Boltzmann entropy of the
heat kernel **[T for Perelman 2002 §6]**. Its monotonicity on `B₂(167)` (a computation) is the second law of that
ensemble, and the rate at which the arrow runs, `λ₁`, is set by the Ramanujan gap. Underneath the measurement there is an identity: in the probability convention `p(t) = δ_v e^{−tL}` the walk is reversible with stationary measure `2/|Aut(E_i)|` on the cells, the conductances are symmetric, and the relative entropy obeys `dR/dt = −½ Σ c_{ij}(f_i − f_j)²/(f_i f_j)` exactly over `ℚ` — on this object the second law is an identity (thesis receipt `04_substrate/sage/64`, five trials exact) **[T]**.

**Bekenstein is a Boltzmann count, not a Shannon entropy.** Your `S_g` is information-theoretic, with negative
`T_g` (2022a, c). Our `1/4` is `log₂` of the number of fold addresses: four binary golden folds — Eisenstein against
cuspidal, the two `E₈` shells, the heterotic factor, the Leech sector — give `2⁴ = 16` states, `2⁴ − 1 = 15 = dim
B₂(167)`, and `1/σ₁ = 1/4` **[C for the counts; I for the fold reading]**. Every Shannon measure we tried — the shell
boundary `H(4/7, 3/7) = 0.985`, the older `H(6/7, 1/7)`, the spectral weight at `3.68` bits — gives something else;
only the Boltzmann count gives `1/4`, and so does the trace split after surgery, `tr(core)/tr(full) = 1/4` **[C]**
(notebook 33). The coefficient at the three cascade rungs is `1/(S + 1) = 1/4, 1/8, 1/12`, and those are the
magic-angle time fractions `cos²θ = 1/(q + 1)` at `q = 3, 7, 11` of §2c — and they are one thing: `1/(q + 1)` is the photon's cost per flip at `s = 1` and the Ollivier curvature quantum of the `(q + 1)`-regular graph **[T for the identity]**. 'Boltzmann, not Shannon' also has an exact form: the fold address is 4 bits, the largest Shannon entropy any measure on the fifteen cells can carry is `log₂ 15 = 3.9069`, and the walk's own entropy rate against its stationary measure is `1.4745` bits against the topological `log₂ 3 = 1.5850` (thesis receipt `12_cosmology_gravity/sage/28`) **[C]**.

**Where your UV-finite count sits on our side.** Your `n'₀ = 36` kills `a₀` and `a₄` at the UV fixed point. The walk
counts are our gauge Feynman rules (§7b); the cubic count `N_{B₃} = 18 = n_c · Z_B` splits as colour × kinematic, and
the BCJ replacement of the colour factor by a second kinematic factor gives `Z_B² = 36 = n_c · Z_A` for the graviton
cubic vertex, with `S² = 25` for the graviton kinetic term from `N_{B₂} = 20 = σ₁ · S` **[C for the integers; I for
the colour/kinematic split]**. And the cavity that gives `α⁻¹ = 144 − 7` factors as `144 = σ₁ × 36`, the Bekenstein
denominator times your UV-finite count **[C for the arithmetic; I for the reading]**. Both are things I would like you
to shoot at: whether a Gram-determinant form of the cubic vertex exists on a regular graph (§7) is the open piece that
would turn the `36` from a coincidence of integers into your `Z₁ = 1`.


## 8. Where your mechanisms would grow ours

Reading your fifteen papers against our chapters (an exhaustive text search, then the sections read whole), the
pattern is uniform: at every one of the four contact objects we hold a finite arithmetic instance, and you hold the
mechanism and the continuum statement. The following of your objects have no counterpart in our chapters at all,
and each is a place a reading of ours could become a derivation.

*Leptogenesis, and why our exponent is the right kind of object for your mechanism (notebooks 92, 103, 113)* **[C for
the arithmetic; I for the reading]**. Your baryon asymmetry is CPT-odd and opposite on the two sheets, so whatever
number it produces is a sum over both sheets. Our `η_B = (65/16) φ⁻⁴⁷` has exponent `47 = L₈ = φ⁸ + φ⁻⁸`, the trace
over the two real places of `ℚ(√5)` — on the golden surface it is the trace-form height of the fourth rung of the
lepton ladder, the sum of its matter-place and antimatter-place components, and on the operator it is exactly
`tr(B⁸)` on the sheet-swap-odd sector. The lepton masses, by contrast, are the height at one place only: a chiral
mass is a one-helicity quantity. So the two numbers your programme and ours meet on are of the two different types
the arithmetic distinguishes — masses one-sheet, the asymmetry two-sheet — which is the shape your mechanism
requires. That is the structural form of "your mechanism, our magnitude"; it is not a derivation of the asymmetry.

- **Thermodynamics of the bang.** The negative gravitational temperature; the de Sitter temperature and the
  imaginary-time periodicity; `S³ × S¹` against `S⁴` and the topological origin of `T_g/T_λ → 2`; the statement
  "entropy favours flat, homogeneous, isotropic, small positive Λ" and "perturbations lower the entropy". Our side
  has a torus too — the cuspidal Brandt module is the character group of the Néron torus of `J₀(167)`, and the
  Ramanujan circle `|u| = 1/√q` carries every cuspidal pole **[T]** — and its imaginary period is `2πi/log q`
  (notebook 58), Hartnoll–Yang's primon energy `ω_q = log q` per isogeny step — but no temperature reading of it.
  Read with your `T_dS = H/2π` from the imaginary period of physical time, it would make the Hubble rate at
  frequency `q` the primon energy `log q`; I record that as a reading with no check behind it **[I]**. Your period-as-temperature is the mechanism ours lacks; your `T_g/T_λ → 2` would be a fourth route to
  the factor of two our chapters reach three ways (rapidity doubling; `c = 24` against `c = 12`; the attractor RCFT).
- **The boundary at the bang.** The tetrad parity `e(τ) = −e(−τ)`; Neumann/Dirichlet reflection and the Dirac-type
  pairing for fermions; the Bogoliubov half-angle and the η-vacua; Hartle–Hawking against the free boundary; the
  Weyl curvature hypothesis; Newman–Tod isotropic singularities. One of these is already imported: our tower
  entropy counts one bit per root-number-odd mode "maximally Bogoliubov-mixed between past and future vacua (BFT
  2018)" — that sentence is yours, used as the mechanism for a count of ours **[I]**. The rest are open ground.
- **The four-derivative theory beyond the free spectrum.** The growing mode `(1 + 2i|p|t)`; the Landau pole and
  dimensional transmutation; the composite Higgs; the gauge–gravity hierarchy from a lattice mass gap; Riegert and
  Fradkin–Tseytlin gravity as such. We hold the four-derivative operator `H² = (3I − B)²` on `Π₇` and its unique zero
  mode; we do not hold its interacting dynamics. Your lattice programme for the O(N,N) model — positive Euclidean
  action, a gap generated as in QCD — is the closest thing to a continuum limit our chapters name as "the deepest
  bottleneck".
- **The mirror.** Kaplan's domain-wall fermions and the gapless boundary mode at a mass-sign flip; Stueckelberg's
  antiparticle framing; the thermofield double; 't Hooft's antipodal identification; Komar mass; Cauchy and apparent
  horizons; the two-sided action being zero; entanglement entropy as black-hole entropy. Our chapters have `T_H = 0`
  and the attractor at extremality, and a horizon at the Hecke frequency `q = 13`; they have no interior story that
  matches yours ("no interior") — one of our sections cites Popławski's regular Einstein–Rosen interior, which is a
  different picture, and I flag the tension rather than hide it.
- **The free boundary.** Extrinsic curvature and Gibbons–Hawking–York; Lovelock and Chern–Simons boundary terms; the
  open-string endpoint analogy; the vanishing canonical momentum; the conformally regular `a = t^{1/2}`; the second
  law from finite against infinite geodesic distance. Our arrow of time is the monotone entropy of the heat flow on the graph (a computation) and the
  fixed point of the weight flow (§7); yours is a statement about which boundaries the constraint can reach. Same conclusion, different mechanism; a proof that they
  coincide on some model would be worth more than either — and on the finite model they do: on the cells the flow
  sheds, your `Kⁱ_j μ_t → 0` holds as `κ(e)w(e) → 0` on the dead edges and Hartnoll's Dirichlet condition holds as
  the vanishing of the sheet-swap-odd sector, exactly (§4c; notebook 96). A finite instance, not the continuum proof.
- **Latham's quasicrystal.** The self-dual weighting scheme and Fourier invariance; global scale invariance and the
  power-law weight; the Coxeter element as a discrete boost on a Newman–Penrose null frame; the four inequivalent
  `ℝ^{3,1} ⊕ ℝ^{6,0}` splittings of `II₉,₁`; Moore's irrational slice of `T^{9,1}`. We have the Euclidean fold and its
  Galois involution (§6); the Lorentzian structure is entirely yours.


## 8b. What the operator computes — α, and pointers to the rest

The gauge group, the Lagrangian and the mass spectrum are ours rather than connections to your work, so they stay in
the working document (§8b there) and are only pointed to here. `α` is different. Its constraint rows are the
characters of your two corners (§4c), and the `137` is a term of the graph's trace formula, so it belongs here in
full, with every input printed.

**α, in three layers (notebook 26).**

*Layer one is a theorem on the operator.* The backbone is `α⁻¹_bb = N_{B₆} − b = 144 − 7 = 137`, where `144` is the
closed non-backtracking six-walk count on the matrix and `7` is the Hashimoto discriminant of the golden pair,
`|tr² − 4q| = |1 − 8|` **[T]**.

*Layer two is a computation with no input but the matrix.* The resolvent `Tr[B(βI − B)⁻¹] = βP'(β)/P(β) − 15` is an
exact rational function. At `β = 137` it is `0.0318750654…`, splitting as photon `3/134`, golden `−135/18905`, wild
`0.0166280`. Regrouped by prime directed flip-orbits it is a hop sum, `α⁻¹ − 137 − δ = Σ_d d π_d/(β^d − 1)` to
`10⁻⁶²`, the self-loops carrying 92% and the two-cycles 8% (thesis receipt `11_qm_brandt_arithmetic/sage/171`). The
map `β ↦ 137 + resolvent(β)` is a contraction, `|f'| = 2.5 × 10⁻⁴`, with fixed point `137.031867…`. So the geometry
alone gives `α⁻¹` to `3 × 10⁻⁵` relative **[C]**.

*Layer three is exact linear algebra on chosen integers.* The remaining digits are `δ = Σ c_k/240^k` with
`c = [1, −2, 16, −8, −97, 113, 35, −26]`, the unique solution of `A·c = rhs`. Here `A` is the `8 × 8` matrix of the
functionals `g(1), g(−1), g'(1), g'(−1), Re g(i), Im g(i)` and two mod-3 sums of `g(x) = Σ c_k x^k`, with
`det A = −768` and `768A⁻¹` integral; and `rhs = [32, 122, 243, −625, −145, −147, 28, −125]`, eight integers read as
`2⁵, σ₁σ₃ + 1 − H, n_c⁵, −S⁴, −(Z_A² + 1), −n_c b², σ₁ b, −S³` **[T for the algebra]**. With `δ` the fixed point is
`137.035999084000` against CODATA's `137.035999084(21)`: fifteen digits, which is where CODATA stops. On the exact
characteristic polynomial ours is a definite real number, `137.03599908399999785…`, self-consistent to sixty digits.

Two things have to be said about layer three, and I would rather say them than have you find them. The eight
right-hand integers are selected by three rules that we list as an open closed-form problem; no `α` enters the
algebra, but the choice of those eight integers is the least-derived input of the whole construction. And CODATA
tests three base-240 digits, not five: its uncertainty `2.1 × 10⁻⁸` is seventy units of the fourth digit, so digits
four to eight are predictions, and our "first five match" uses the central value beyond its uncertainty.

The rows of `A` are placed, as distinct from the right-hand integers. They are the characters of
`SL₂(ℤ)^{ab} = ℤ/12` sorted by your two corners (§4c, notebook 98), and the right-hand side is equivalently the
margins of a `4 × 3` table indexed by those corners plus two moments (notebook 101).

Read on the seam, the whole coupling has your names on it. The leading `137` is the hyperbolic term of the graph's
trace formula at length six, minus the discriminant of the `D = −7` cell's endomorphism ring — your `x = 63/16`
universe, the third cell our flow sheds (notebooks 83, 86, 87). The correction splits along the sectors we share:
photon `+0.0224`, the CPT-odd sheet `−0.0071`, the rest `+0.0166`. By cell, `70.6%` of it sits on the three shed
universes where your free boundary and Hartnoll's Dirichlet wall coincide (notebooks 43, 96). And the fixed point
contracts because the only mode near resonance is the massless one, the one you say reaches the de Sitter boundary
(notebook 97) **[C for every number; I for the readings]**.

So the derivation as it stands: a theorem, a five-digit computation, and an exact reproduction of the measured value
from eight chosen integers, of which three digits are tested.

Two numbers from it are yours rather than ours, and they belong here. *Neutrinos.* You predict one exactly massless
light neutrino with `m_tot ≈ 0.05 eV` in the normal hierarchy (2018; 2022b). We put `Σ m_ν ≈ 0.06 eV`, normal
hierarchy **[prediction]**. With `m₁ = 0` and the PDG splittings the sum is `0.059 eV`, so the two statements are one
statement to within the splittings' precision, and DESI's `< 0.072 eV` sits just above both. *Tensors.* You predict no
primordial long-wavelength gravitational waves. We put `r = S²/n_c⁶ = 25/729 = 0.034` **[prediction]**, which is at the
present bound (BICEP/Keck 2021 `r < 0.036`; with Planck and BAO `r < 0.032`). Here we disagree, sharply and testably:
LiteBIRD's target `σ_r ∼ 0.001` decides between a zero and `0.034`, and if the bound tightens below `0.03` our number
is gone. That is question 20 (notebook 36).


## 9. Honest status

In our own words, so that nothing is rounded up.

- The gravitational-sector continuum limit — `N_{B₂} = 20 → (1/16πG)∫R√g` — is "the deepest bottleneck"; the
  heat-kernel-to-walk-count identity is not proven; the order-one condition of a spectral triple fails on the lattice
  (`0/40`); the bare `8π` is the standard normalisation and is not derived on our side; the Seeley–DeWitt identity that would carry the limit is bridged by two published theorems, Jacquet–Langlands and Fan–Fathizadeh–Marcolli, but its rigorous execution is not done; the nonlinear self-coupling, a genuine matter source, the rank-2 metric and rank-4 Riemann tensor with their Bianchi identities, and the geodesic equation as a continuum ray are open **[open]**.
- At the fixed point of the weight flow the vacuum Einstein condition holds exactly (§7); the field equations with sources are
  open, because no matter density on the graph has yet been defined that is not a rewriting of the operator's diagonal; the global
  keystone (curvature tracks the gap, `r = 0.96`) holds **[C for the numbers; open for the equations]**.
- Of the questions your fifteen papers pose, six remain on which we have nothing at all beyond a reading (for the first, §4c: the cells whose
  CM lifts are non-real): back-reaction through complex classical solutions, backreaction beyond the near-bang and near-de-Sitter regimes, whether the free
  boundary selects conformal regularity beyond linear order, matter whose variation produces boundary terms and
  the stiff case `w = 1`, the transcendental suppression of the pure-quartic contributions, and higher-spin
  boundary conditions at the bang. The last is the one I would most like to have something on and do not.
- The obvious objection to a framework built from small integers is that a dense enough vocabulary hits anything.
  We ran the check against the Erdős–Kac baseline for the number of distinct prime factors: the walk counts that
  carry the physics are arithmetically **generic**, indistinguishable from random integers of their size, and the
  only arithmetically exceptional set in the framework is the fifteen Ogg primes, whose exceptionality is a theorem
  and not a choice **[C]**. A fishing expedition would leave prime-rich walk counts as its fingerprint. It does not.
- Our chapters carry a programme on the Riemann hypothesis. Nothing of it is claimed in this note. The pieces of it
  that appear here — the photon conserved along the tower, the balance of the ghost sector, the one radius, the
  vanishing elliptic term, the exact statement that `28` of the pencil's `30` roots lie on `|u| = 1/√q` by Deligne, and the
  pencil's own functional equation — are theorems or computations that stand whether or not that programme closes.
- Our lepton determinant is literally Hartnoll–Yang's charged-fermion index at one place (Link 16), and the hopping law's
  Born-rule step is an automorphy identity (Link 17). What is *not* derived from their model: the stiffness `c/log φ` (their
  only multiplicity is `(p − 1)/2 = ½` at `p = 2`, against our `0.4796` and `1.4672` — near-misses, not identities), the
  harmonic tree, the digits, `b`, `δ`, and the level primes; nothing in their model changes the level, and the prime `2` is not
  selected by anything in the billiard **[open]**.
- Which rung of the golden ladder the electron sits on is open: `m_e` fixes only one product, and no second absolute
  mass–height datum is in hand (§2d Link 12) **[open]**.
- Which normalisation of the Ollivier–Ricci tangent a joint geometry–field theory selects is open; the two candidates differ
  by a diagonal factor exactly and give susceptibilities differing by `35×` and `4×` (§2d Link 15) **[open]**.
- One open item to state plainly: the only cosmological constant the framework computes from first principles is the Einstein
  constant of the flow's fixed point, `Λ = κ* = −0.2176…` on the cell's twelve-vertex core, negative, while the `Ω_Λ = 13/19` our
  chapters quote is the positive 3+1 vacuum fraction reached by a different route. Whether they are related is open, and no
  numerical relation was found **[open]**.
- Some observables are not in our framework at all: the lepton electric dipole moments, the running of the weak
  coupling, the absolute proton charge radius **[open]**.
- There is no cosmological `a(η)` derived from the operator; the bounce of §4b is a toy Friedmann model with the
  frustration inserted as an `a⁻⁶` term, and `ρ_S` is not derived **[open]**. Your exact `a = α sn(βη, m)` is therefore
  not matched by anything of ours; §4 is about its arithmetic, not its dynamics. After §4c that arithmetic is
  sharper — the flat universe's `a(η)` is the lemniscatic function, its curve is the time cell, its Wick rotation
  that cell's automorphism — and the dynamics is still yours alone.
- The Krein index is not a count of time dimensions (it runs `1, 3, 1, 1, 1, 1` across the Hecke frequencies), and
  no such reading appears here.
- Our ghost decoupling is a theorem, but a trivial one: `J = sign(S)` is a function of the operator and commutes
  with every function of it. Your hidden ghost parity is not a function of the Hamiltonian, and your positivity
  theorem needs the weak ghost symmetry of the observable. We hold a finite `Π₇` on which your structure is
  realised; we do not hold your theorem.
- The Yang–Mills continuum limit is open; the Hubble-tension epoch mismatch is open; nothing in this note claims a
  proof of the Riemann hypothesis or a derivation of the Standard Model.
- The four force rings of notebook 108 are a property of the vacuum level: a CM discriminant has a cell only where the level is
  inert or ramified, and `(−7/263) = +1`, `(−4/349) = (−3/349) = +1`, so the gravity ring has no cell at the muon's level and the
  electromagnetic and strong rings have none at the tau's; all four of the imaginary rings — `−4, −3, −7` and the `−8` that shares the electromagnetic prime — are inert exactly at `167`, while the fourth ring of item (xvii), `ℤ[φ]`, is real and has no cell at any level (notebook 146); the two rings ramified at 2 have closed-walk generating functions agreeing to `O(u⁵)` at 167 and `O(u⁶)` at 263, so the electromagnetic prime does not separate them by walk counts alone. The self-loop
  signature that identified the rings is exact only for `q ≤ 13`; the identification rests on the Hilbert class polynomial,
  which gives the same four cells **[C; the force reading I]**.
- Every "IS" in our chapters that pairs one of our integers with one of your integers is an identification and is
  marked **[I]** here; the theorems and computations are the ones marked.


## 10. Questions back to you

1. Is the pair `(J = sign(S), U)` on the fifteen-dimensional `Π₇` of §2 — `J` a function of the operator, `U` an
   involution of the curve commuting with the Hecke algebra, independent by the two-way table — a finite model of
   what hidden ghost parity needs? If not, what is missing: is it the weak ghost symmetry of an observable that is
   *not* a function of the Hamiltonian?
2. Does the fixed point of §7 — an identity-protected zero mode, a Deligne gap, and a gravitational flow whose fixed point
   satisfies the Einstein condition and widens the gap — count as an example of your §5 sentence, given that it is non-perturbative
   and not a relation among `Z`-factors? If it does not, what is the minimal property a discrete example must have?
3. Is there a cubic vertex on a regular graph that is a Gram determinant in your sense — so that your `Z₁ = 1`
   mechanism has a finite analogue — or is the Gram-determinant form intrinsically continuum?
4. What becomes of the black mirror at extremality, where your two roots coincide and our cell lives with `T_H = 0`?
5. Latham: `II₉,₁ = E₈ ⊕ II₁,₁` has four inequivalent `ℝ^{3,1} ⊕ ℝ^{6,0}` splittings. Which of them keeps the `E₈`
   whose unique `H₄` fold is the one of §6 — and does the Lorentzian construction see the two 600-cells (the two
   quartic factors of `Φ₃₀` over `ℚ(√5)`) separately?
6. Your two-sheeted family has exactly two members with complex multiplication at rational `x ≤ 4`: the flat
   universe (`j = 1728`) and `x = 3` (`j = 0`). Does your gravitational entropy, or the free-boundary condition,
   single out either of these — the lemniscatic point in particular, whose periods are your `C` and `D`?
7. Your tilt is `n_s − 1 = −7α₃/π` with `7 = β₀` at six flavours; ours is `1 − n_s = 1/(4·7)` with `7` the
   frustration count, also `11 − 4`. Is there a formulation of your loop in which the 7 is a count rather than a
   coefficient?
8. For a universe of our kind — radiation, positive Λ, no inflation — your `T_g` is negative. On the graph the
   partition-function zeros all lie on the unit circle (Lee–Yang, because `T_q ≥ 0`). Is there a statement relating
   a negative gravitational temperature to the location of Lee–Yang zeros that we could test on the operator?
9. Your free boundary's null condition on the mirror surface: is there a discrete version — a condition on a graph
   Laplacian at a distinguished frequency — that we could compare with the Hecke horizon at `q = 13`?
10. Latham: your three generations come from `SO(8)` triality (`e₆ = so(8) ⊕ 3(ℂ ⊗ 𝕆)`); ours from the `C₃` colour
    permutation of the FCC, which agrees with yours at the level of representation content (`3 × (16 ⊕ 16̄)` on the
    roots) and is not identified with it at the algebra level in our text. Is the order-3 outer automorphism of
    `tri(𝕆) = so(8)` in the `E₈` triality corner the same `C₃`, in your construction?
11. The double copy. Colour–kinematics duality makes the diffeomorphism invariance of the gravity amplitude
    equivalent to the kinematic Jacobi identities of the gauge numerators — a gravitational invariance protecting a
    structural property of a flat-space theory, in a perfect-square construction. Is that an instance of the §5
    sentence of 2026c, and is the Ward identity that protects your `(□φ)²` the double copy's diffeomorphism invariance
    seen from the gauge side? (On our operator the kinematic square of the gluon cubic vertex is `6² = 36`.)
    And more specifically: is the conformally flat limit of quadratic gravity the conformal-factor sector of the
    `(DF)² ⊗ YM` double copy (Johansson–Nohle), so that your four-derivative scalar is one gauge factor of its own
    gravity theory?
12. Your renormalisation is a relation among divergent constants; ours has no renormalisation constants — the
    module is finite and the Ramanujan bound makes every walk sum converge, the only subtraction being the integer 7.
    Are those two descriptions of one calculation at different resolutions, or two different objects? What would
    the four-derivative scalar's `Z`-factors look like on a finite module where the propagator is a resolvent?
13. The Born rule as a double copy. On our object the Born probability is the round trip, the amplitude forward
    times the amplitude back, and our chapters put it beside the double copy and the CPT pair as three faces of one
    doubling. Your Born rule is `tr(A†A)` on a Krein space. Do you read that square — amplitude times conjugate — as
    the double copy's perfect square, and is the weak-ghost-symmetry condition that makes it positive the same
    condition, on the observable, that colour–kinematics duality puts on the numerators?
14. The ergosphere under the mirror. Your black mirror glues two exteriors at `r₊`; for a rotating hole the
    ergosphere lies outside `r₊` on both sides, so the mirror doubles it. On our side the seven negative-norm
    directions of the Krein space are read as the ergosphere directions. What does the CPT gluing do to the
    ergosphere region, and at extremality, where the ergosphere touches the horizon at the poles, is there a
    natural involution on the Krein space that your construction induces — and is it `J`, `U`, or neither?
15. Latham: at `II₂₅,₁` the fundamental roots are the Leech lattice (your footnote 7, Conway). Does the symmetric
    cut-and-project construction go through there — a Lorentzian quasicrystal with no finite reflection group and
    no crystallographic seeds, inflated by what unit? Our chapters call the 24-dimensional top "rootless" for the
    same reason; if your construction sees `II₉,₁ → II₁₇,₁ → II₂₅,₁` as one ladder, it is ours plus a `(1, 1)` plane.
16. Neil: your free boundary excludes Kasner/BKL and admits conformally regular geometries. On the FCC the
    cuboctahedron sits inside Fuller's jitterbug, whose collapse `12 → 6 → 2 → 0` our chapters read as BKL
    decrystallisation and whose `t = 1` point is the flat saddle. Is the cuboctahedral saddle in your admissible
    class, and is the jitterbug collapse what your boundary condition forbids?

17. Your `(12, 48, 36, 0)` is a UV fixed point reached as `k → ∞`; our cuboctahedron is the IR fixed point of a Ricci
    flow, which by Friedan runs toward the IR (§7c). Is there a place in your Wetterich flow where the IR endpoint is a
    *geometry* rather than a value of `G` — and does your negative `T_g` have a face in the two-rate separation, a
    frozen geometry under a Boltzmann mixture, that the graph exhibits?

18. Your bang is a mirror through `a = 0` with a timelike normal, and your free boundary selects conformally regular
    geometries. Does that condition admit a turn-around at finite `a` — `H = 0`, `ä > 0` before zero — or does
    regularity require passing through zero? And in the four-derivative theory, is the ghost sector that `κ` keeps
    unitary also what regularises the collapse? On our object those are the same seven modes (§4b).

19. Latham: your quasicrystal's discrete scale invariance `λ₀^ℤ` is a `q^ℤ` at the archimedean place. Do you read
    it as a Frobenius at infinity in Connes' sense, and is there a statement of scale invariance of `II₉,₁` that
    holds uniformly across a tower of levels rather than one prime at a time? (§6)
20. Your "no primordial long-wavelength gravitational waves": is that `r = 0` exactly, or a suppression at the scales
    LiteBIRD sees? Ours is `r = 0.034`, at the current bound, and one of us is wrong (§8b).

21. Blacker–Hartnoll's banner has no spreading and a frequency-independent phase at integer scaling dimension. Your
    dimension-zero scalar is at `Δ = 0` and has, in your words, no local degrees of freedom and a single physical
    state. Is the classicality of the primordial perturbations in your 2023 paper the same fact seen from the
    boundary side? (§4c)

22. Your anomaly conditions give three generations; our class-number gaps `2, 8, 14` give three by exhausting
    `G₂ ⊂ Spin(7) ⊂ Spin(8)` (§3). Is there a statement in your counting that a fourth generation would break the
    conformal structure rather than merely spoil the cancellation — and would you expect the two countings to be
    related, or is the agreement on three a coincidence of small numbers?
23. Your strong-CP solution is cosmological: `CT` across the bang forces hermitian Yukawas and forbids `θGG̃`. Ours
    is geometric: the cell's inversion symmetry sets `θ = 0` with no axion. The two make the same experimental
    prediction. Is there a formulation of yours in which the mirror's action on the gauge fields *is* a point-group
    inversion of a lattice?
24. Latham: Boyle–Deng lift the doubling problem with polyforms; we lift it with a Wilson term whose parameter is
    the colour count, `r = n_c = 3`, doublers gone and the light cone recovered to `10⁻⁶`. Two lattice fermion
    constructions on cell complexes with different doubler cures — is the comparison worth making directly?

25. Latham: the Weyl vector of `II₂₅,₁` is null and the Weyl group preserves that, which is a masslessness
    statement with no dynamics in it. Your Lorentzian quasicrystals are built from the Coxeter elements of exactly
    these lattices. Does the null Weyl vector survive your cut-and-project — is there a distinguished lightlike
    direction in the physical space of a spacetime quasicrystal? (§5b)

26. Blacker–Hartnoll's interior/exterior phase matrix has your golden pair as its real eigenvalue at exactly the
    pentagonal angles `72°` and `144°`, and on our object that pair is the whole root-number-odd sector — the one
    your sheet swap acts on. Is the two-dimensionality the same two-dimensionality? Put differently: is the sector
    that carries the CPT mirror the same sector that carries the interior-exterior gluing? (§4c)

27. Latham, the one I most want answered: is your `SO(8)` triality the same object as our `C₃` colour
    permutation? At the level of representation content they coincide, and `tri(𝕆) = so(8)` in the deepest corner
    of the magic square carries exactly the order-three outer automorphism we call colour — but identifying them
    at the algebra level is an open problem in our own text, not a claim. You are the person who would know
    whether it closes. (§6b)
28. Your Kähler–Dirac fermions give four fields per generation, which is Pati-Salam; our operator fails the Connes
    first-order condition on every pair tested, which puts it at Pati-Salam too. Two independent arrivals, neither
    aimed there. Do you read Pati-Salam as the gauge algebra with the Standard Model as its broken phase, and if
    so, is the breaking a flow? (§6b)

29. **The one I would ask first.** Your two special cosmologies (`j = 1728` and `j = 0`) are exactly the two
    orbifold corners of the `PSL(2,ℤ)` domain that Hartnoll–Yang's BKL billiard lives in — the same two curves
    in both cases, because they are the two with extra automorphisms. Does that mean anything to you
    physically? Your two are singled out by the entropy and boundary-condition side; the billiard's corners are
    the finite-order fixed points of its chaotic dynamics. Is the coincidence of "extra automorphisms" and
    "fixed point of the singularity dynamics" a fact about the moduli space only, or does it say your two
    solutions are the ones the BKL evolution cannot mix? (§4c)

30. The congruence that makes your two CM universes cells at 167 is the congruence that removes them from
    the elliptic term of Hartnoll's trace formula — one Legendre symbol, two readings. Does the vanishing of
    that term at `p ≡ 11 (mod 12)` have a reading on your side: is there something about the CM cosmologies
    that a level with no extra automorphisms is supposed to remove? (§4c)

31. **The one everything in §4c rests on.** Your flat universe has two `j`-invariants on one curve: `j = 0`
    from its spatial shape (every isotropic universe sits at Hartnoll's corner `ρ`, his eq. 3) and `j = 1728`
    from the torus of its time dependence (your `x = 0`, the lemniscatic case). The two corners of the BKL
    billiard are the space modulus and the time modulus of the one universe you start from, and on our object
    they are the two cells with extra automorphisms — the ones our Ricci flow sheds, together with your
    `D = −7` universe. The question is not whether the two `τ`'s coincide; they do not, and we have both. It
    is whether a supersingular cell *is* the reduction of a cosmological modulus in any sense beyond the
    arithmetic one — whether the Gaussian cell is the time torus of your flat universe and the Eisenstein cell
    its spatial shape. If yes: the Wick rotation is the extra automorphism of the time cell, `η → iη`, and the
    permutation of the three axes is the stabiliser of the space cell, and our colour is that stabiliser. Is
    there anything on your side — the free boundary, the entropy — that sees the two `j`'s separately?
    (§4c, §6)

32. Latham: Feingold-Kleinschmidt-Nicolai realise `W⁺(A₄⁺⁺)` — the 7d gravity billiard — over the icosians
    with `√5 → −√5` written into the group as an outer automorphism, and their `E₈` is `𝕀 ∪ τ𝕀`, our two shells.
    Has anyone quantised that billiard — the odd Maass forms on `H⁵/PSL₂(𝕀)`? De Clerck-Hartnoll-Yang name it
    as their next step. If the root-number-odd sector there is `√5`-odd in the same sense our golden pair is,
    the seam of §4c would extend one rung up the ladder with your Lehmer number and our `φ` on the same
    rung. (§5b)

33. Hartnoll: your UV fixed point is the tensor product of *all* points decoupled, each an automorphic state.
    Our Ricci flow ends with exactly three cells of fifteen decoupled — your `D = −3, −4, −7` universes, in the
    free-boundary/Dirichlet state of notebook 96 — and the other twelve coupled forever. Does a *partial* CQM,
    some points decoupled and the rest interacting, have a meaning in your picture, and if so is it a state on
    the way from the CQM to Einstein or the other way? (We could not attach a scale to our flow's time; one naive
    test of the flow as a wall-sharpening fails, notebook 106.) And the honest counterpart of your states at our
    level would be the weight-0 Maass spectrum of `Γ₀(167)`, not our operator's: has anyone computed it? (At index 168 it is Hejhal's algorithm; we have not run it.) And at level `N > 1` your
    parity and the Fricke sign are independent labels (notebook 107) — which of the four classes is the BKL Hilbert
    space of a cover? (§4c, §7c)


34. Your §6.1 gas with its chemical potentials twisted by a quadratic character: at a Heegner discriminant the central
    value of the twisted partition function is, by Gross–Zagier and Kohnen–Zagier, the square of the rung of a rational
    point on our golden surface, and at the discriminant of any of your CM universes it is forced to vanish by parity
    (Link 14, notebook 137a). Is the quadratic twist a natural operation on your side — the charges of the oscillators
    flipped at the inert primes, a `π`-shift of the chemical potentials — and does the forced vanishing at your own
    discriminants have a reading there? And the mass equation at one place (Link 15): the muon's `s = 7.69` and the
    tau's `s = 11.76` are your `s` for the level-263 and level-349 gases at the prime 2 (`β = s − ½` in your normalisation; on our side a depth in
    bits, the cell being extremal with no bath), fixed by a self-consistency in which the mass sets the `s` at which its own
    occupation number is read. Does a state of your CQM ever fix its own `s` by a closure of this shape? (§2d)


35. Hartnoll: your charged-fermion index, eqs. (99)–(100), evaluated on the `H` Hecke modes of one of our levels at the
    single prime `2` — with `r = √2·2^{−s}` and `λ_a = 2√2 cos θ_a` — is our pencil `det(I − tB + 2t²I)` exactly, and our
    lepton determinant is that index over `(1 + 2t²)^H` (Link 16). Is a gas whose "primes" are the eigenmodes of one level at
    one prime a meaningful object on your side — it is the direction your §6.2 average runs over — and is there a use for the
    finite-level departure from your eq. (91), `−(tr B − 3)t/H_c + t²[3/2 − (tr B² − 9)/(2H_c)]`, which for us is the whole
    mass correction? (§2d)

36. Hartnoll, Neil: the hopping strength of our mass equation is the weight-one automorphy factor of `n` golden eras of your
    era map at the golden point, `u = j(Mⁿ, 1/φ)⁻¹ = φ⁻ⁿ`, and its square is the Jacobian, i.e. the density of the era-cylinder
    there (Link 17). In the Wheeler–DeWitt quantisation of the billiard, is the amplitude of an era history a half-density on
    the Kasner circle — is there a Born rule in your picture under which `|amplitude|² = ` the cylinder's measure (Lebesgue or
    Gauss)? And the same equation's two ingredients your model does not supply: nothing in the billiard singles out the prime
    `2`, and nothing changes the level from `167` to the muon's `263`. Is there anything on your side that does either? (§2d)

37. Hartnoll: the one coefficient in our mass equation your model does not reproduce is the stiffness `c/log φ` — `0.4796` for
    the muon, `1.4672` for the tau — where your only multiplicity at a prime is `(p − 1)/2 = ½`. Since June the coefficient has
    become an integer, `c = k·b/144` with `k = 3` and `6`, so what is open is an integer rather than a real number. Is there a
    natural deformation
    of that degeneracy in the conformal primon gas — more charged flavours at a prime, or a pair with a different statistics —
    that would make it level-dependent, and would the `(p − 1)/2` at `p = 2` be its value at the vacuum? (§2d)

38. Latham, Neil: the level-167 Borcherds products are supported on the discriminants of your CM universes, and the level-163
    ones on a Heegner rung (Link 19). Is there a place in your programme where the Borcherds product itself, rather than the
    CM point, is the object — in the Lorentzian-lattice constructions, say — so that "the divisors are the universes" has a
    reading on your side? (§2d)

## 11. Notebooks and how to run them

All in `notebooks/`, Sage 10.x, `sage NN_name.sage > _out/NN_name.out.txt`; the saved outputs are included.

- `01_btv_nullspace_from_papers.sage` — your anomaly system and beta-function weights as printed; exact nullspace
  over ℚ; `(1 : 4 : 0 : 3)`; `β_{1/G}` weight 36; `G̃* = π/3`.
- `02_two_sheeted_modulus_j_invariants.sage` — `j` of `y² = (1 − x²)(1 − m x²)` as a function of your modulus;
  the fifteen supersingular `j` at 167 by direct test over `𝔽₁₆₇²`; the periods `K(−1)`, `K(½)`, your `C` and `D`.
- `03_cm_cosmologies_at_167.sage` — Brandt vertex weights; the thirteen class-number-one CM `j`-invariants mod 167,
  supersingularity, Kronecker symbols; the closed form `j = 256(x − 3)³/(x − 4)` verified by Gröbner reduction;
  exact `x` per discriminant.
- `04_coxeter_fold_e8_h4_e10.sage` — all commuting pairings of the `E₈` simple reflections; the unique `H₄` fold;
  `Φ₃₀` and its factorisation over `ℚ(√5)`; root shells on the two 600-cells vs our rotation matrix; Coxeter
  polynomials of `E₈, E₉, E₁₀`; Lehmer's number and your `Q(μ)`.
- `05_atkin_lehner_trace_split_tower.sage` — `U_p = hecke_matrix(p)` at the four levels; `W² = I`, `[W, T₂] = 0`,
  `tr W`; eigenspace dimensions; traces of `T₂` on each sector; the golden-pair charpoly on the odd sector.
- `06_cm_cells_across_the_tower.sage` — the two CM cells and the thirteen class-number-one curves across the seven
  levels `23, 67, 107, 167, 197, 263, 349`; the search for primes inert in all six small class-number-one fields.
- `07_hopping_onset_across_the_tower.sage` — per level: trace, self-loop and hopping fractions of walk weight, vertices
  with self-loops, the `|Aut|` census, edge count of the loopless graph; the data behind "what 167 is" in §5.
- `08_hecke_frequencies_q2_to_q13.sage` — `T_q` at 167 for `q = 2, 3, 5, 7, 11, 13`: commutation with `T₂` and `U`,
  charpoly factorisation, the golden eigenform's `a_q` and norm, Hashimoto discriminants, gaps, Weyl–Ricci sums, Krein
  signatures, Hecke multiplicativity, the profile `g₀₀(q)`; the data behind §2b.

**The re-verification set (09–28), each re-running one of our own computations with its numbers printed; the map from
claim to notebook is `7_verification_ledger.md`:** 09 the operator, its Galois group, the Krein form and the two
involutions; 10 the probability spine (row sums, stochastic `P`, reflection positivity in the weight metric, Born
normalisation, the magic angle); 11 the golden-sector energy 27 and the quartic; 12 the orientation module and the
class numbers; 13 walk counts in the thesis convention, the Ihara poles, the cavity lock; 14 the Connes-F identities;
15 the six conditions at 163, 167, 173, 181; 16 the golden cascade; 17 the curve `E₁₉₇` and its uniqueness; 18 the
Ricci flow, surgery and Münch entropy; 19 quotient genera and Ogg's primes; 20 the `E₈` root decompositions; 21
Lee–Yang zeros; 22 the QED ladder with inputs printed; 23 the GR probes; 24 the cell's extremality, profile and
orbits; 25 the cascade counts, jitterbug and kissing numbers; 26 α in three layers with inputs printed; 27 the lepton
tower from PDG inputs; 28 the FCC neighbours under `C₃`; 29 the hadron and boson backbones on the matrix, the
bare-backbone masses and the measured ratios, the mixing fractions; 30 the Connes mass relation at pole masses; 31 the sixteen printed per-particle digit systems round-tripped and their
masses in ppm, with the honest count; 32 IR/UV — Ollivier–Ricci curvature at `q = 2, 7`, the two rates `ε` and `λ₁`,
the heat-kernel Boltzmann entropy on the same grid, the two saddle equations solved on both graphs, `144 = 4 × 36`;
33 Bekenstein as a Boltzmann count against the Shannon measures, the trace split, `1/(S + 1)` per rung; 34 the two rates at
nineteen primes, the core/shed split across the cascade, the asymptotic rate `2/3 + κ_b` and the limit `6 + 4√2`; 35 the sign split of the spectrum at four levels, the
never-condense floor, the Deligne curvature cap, the Galois swap of the golden pair, the toy bounce. 36 the Lucas
power sums, the fold's exponent split against `ℚ(√5)`, and the neutrino sum and `r` against the published bounds; 37 the
photon exact at twenty-one levels, the Kesten–McKay discrepancy and its rate, Perron positivity on the seven surgery cores. 38 the
log-derivative identity at the critical radius, the sign balance of the cuspidal spectrum at four levels, the `4 + 8`
split at `|λ| = 2`, elliptic points and genus of `X₀(p)` at the seven levels. 39 the class-number ladder and
Brandt determinants across the four levels, the quartic's sign split, unitarity in the mass-weighted form, and the
graph invariants. 40 the `ζ(−n)` ladder, the Coxeter-plane projection of the 240 roots, the
`240 · 3/5 − 7` bridge, the exceptional ladder, the Chebyshev doubling tower; 41 the null Weyl vector of `II₂₅,₁`,
the smooth/rough split per rung, and the axis counts. 42 the golden pair as the phase matrix's
eigenvalue at `72°` and `144°`, the tight frame, the resolvent as a finite self-energy, and the vacuum fraction; 43 the
self-energy split into core and shed by the flow, `144 − 7` as ultraviolet minus infrared, and the geodesic counts; 44 the
boundary the surgery creates and what does and does not feel it, the anomaly coefficients, the saddle's distance from
the poles, and the seesaw check; 45 the quasimodular anomaly coefficient, the cuboctahedron's rigid and flexing faces,
the Miller tripartition of the core, and the coupling written as a three-term series; 46 the tilt's resolvent
correction, with the criteria registered before the run.

**The September set (58–147), cited in §§1, 2, 4c, 5, 5b, 8, 8b, each in `notebooks/` with its `_out/`:** 58 the Wick
angle and the Ihara period `2πi/log q`; 63, 65, 66 the golden newform's abelian surface, its Hilbert modular point and
the polarisation; 67 the Brandt-to-modular-to-Hartnoll–Yang map, `v = √q·u`; 68 Jacquet–Langlands at fourteen
frequencies; 69 the archimedean place, `L(f, 1) = 0`, the lattice rank; 80 the three programmes on one curve; 81 the
corners as fixed points and the elliptic term across levels; 82 Deuring and the elliptic count as one Legendre
symbol; 83 your family on the walls, Hartnoll's eq. 3, the two cusps, corner conservation, Eichler's trace formula,
the Ihara power sums; 84 Kesten–McKay against the Brandt spectra and Hartnoll–Yang's eq. 91, and the icosian `E₈` of
Feingold–Kleinschmidt–Nicolai; 85 parity = root number on LMFDB Maass forms 1.1 and 1.3 at 40 digits; 86 the two
moduli of the flat universe, `S₃` at `ρ`, the shed three identified; 87 the golden Frobenius in the `D = −7` cell;
88 the flow's shed at the seven levels; 89 the golden eigenvectors' support; 90 the icosian rung scoped; 91 the
level 47; 92 the 47 of `η_B` as `tr(B⁸|odd)`; 93, 94, 95 the scan of all 76 prime levels below 400 (weights 2, 4, 6;
the flow; the merged table); 96 your free boundary and Hartnoll's Dirichlet wall on the same cells; 97 the spectrum
of `H` in the series language and `L′(f₆, 1) ≠ 0` at both places; 98 the digit rows as characters of `SL₂(ℤ)^ab` sorted
by the two corners; 99 the Weil representation and the corner discriminant forms; 100 the sixteen per-particle
right-hand sides by corner (a negative); 101 the digit table on `ℤ/4 × ℤ/3` and `η` (with four negatives); 102 your
eq. 3 as Milne over `H²` (a check of Hartnoll's sentence); 103 the height of the golden ladder at two places; 104
Gross–Zagier per place — the Heegner points are rungs; 105 the normalisation control on 37a1; 106 the dead-edge decay
rates against DHN's wall forms (a negative); 107 the LMFDB Maass spectra at 23 and 67 against our place-2 parameters
(a negative, and the parity × Fricke tables); 108 the four force frequencies as the ramified primes of the four rings,
with the self-loop table; 109 every Heegner point below 200 as `φ^k`, `√5` or `2` times one point; 110 the Kohnen weight-3/2 eigenform
of the golden newform, whose coefficients are those multipliers with signs and which vanishes at the cells; 111 Kohnen–Zagier
at large discriminant, 29 more `D`, resumable and row-logged; 112 the finite-spin numbers `S, 2S, 4S` as the seam's
group orders; 113 the amplitude/place dictionary tested against every exact statement on both sides; 114 the cell's own Kerr/CFT:
`r₀/a = 1/√5`, `T_i = 3√5/(2π)`, `c_i = (4/5)J_i`, calibrated on `12J` and `6J`; 115 the three closed forms (entropy-per-spin, temperature, central charge) exact for d = 4..16; 116 the unit-spin charge 4/5 = σ₁/S against M(5,6), the ℤ₃ parafermion, SU(2)₃ quantum dimensions, U(1)₆ = (ℤ/12, x²/24); 117 the E₆/E₇/E₈ affine Toda spectra (Zamolodchikov triad), h(E₆) = 12, E₈ m₂/m₁ = φ; 118 the surgery yield core/H(p) at all 76 primes < 400 against 4/5 (hits: 167, 227; core = 12: 151, 167); 120 the AHH composite-theorem scale check (glueballs vs 739 MeV); 121 the attractor property of the Ricci flow (28/28 at 167) and the D = −20 / −180 arithmetic; 121b the same at 197/263/349 (14/15); 122 exact rational curvatures + automorphisms; 122b the 50-step-recompute limit cycle; 122c the exact map's constant-curvature fixed point (κ* = −0.2176) and local contraction (ρ = 0.993); 122d the make-sure checks; 122e the recompute-interval test; 123 the exact surgery at 76 primes; 123b the slow primes to 30000 steps; 123c the CM identification of the exact shed sets (97/97); 124 κ* to 45 digits with integer potentials and algdep; 125–125b the field-equation probe at the fixed point (T = 3 − S_vv identity; ambient vs intrinsic curvature; triangle scar); 126 κ*(p) across the tower (no clean law); 127 the shed rate per CM discriminant (force rings 0.59–0.67, others ≤ 0.17); 128–128b the leaf law (Lemma L exact 36/36; flat regime p ≤ 103, curved regime p ≥ 107 with every leaf shed 51/51; 2-core exceptions at 15 primes); 129–129b the onset is dynamical (static negatives from 47 flattened) and the cycle-rank criterion b₁ ≤ 3 ⟺ flat, 70/70; 130 Theorem P (rescaling identity, persistence ⇒ leaf shedding) with the hypothesis verified at the four levels and the static prediction at 70 primes; 131 the non-leaf sheds = conductor-2/3 covers of the force rings (15 of 22); 132 shed composition and the colour-trace split at every curved prime (balanced only at 167, 311, 383; lepton levels as defects; defect types not unique); 133–133b the mass-free selection chase (vacuum selected at {167, 383}; leptons reproduced by per-level criteria only); 134 the defect type = corner class (50/50); 134b golden fenceposts to 1000 (11) and the refuted mod-4 pattern. Also in the folder: 110h the Kohnen diagnostics; 111a the parallel Kohnen–Zagier driver; 130b persistence at 48/48 primes; 130c the 200 000-step runs at 131 and 71 (quoted in §1); 135, 135b the gap under the exact flow in both conventions (quoted in §5 and §7c); 136 the icosian base change at 167.

**Added 2026-09-06 (§2d Links 3b, 13–15):** 137 the Satake chemical potentials at `p = 2` for the Eisenstein and golden
sectors, the regulator `5h₁h₂` of the `ℤ[φ]`-line (exact over `ℚ(√5)`), the `[111]` Bloch odds ratio
`2 + √3 = cot(π/12)` against the regulators of `ℚ(√3)` and `ℚ(√5)`, the golden-sector trace heights `L_{2n}` with their
generating function `(2 − 3u²)/(1 − 3u² + u⁴)`, and `√|D|·L(f⊗χ_D, 1)` at the first Heegner discriminants against Link 7's
rungs; 137a (PARI) the root number and central value of `L(f₆^σ ⊗ χ_D, s)` at all fifteen fundamental `−3 ≥ D ≥ −43`, both
places; 138 the lepton Banach variable as the depth in bits at the Hecke place 2 (thesis receipt `07_mass_spectrum/sage/77`, whose file name still carries the earlier word), `m/m_e = 2^s + 2^{1−s}`, with `s` for the photon,
the electron, the muon and the tau, and the occupation-number identity; 139 the lepton Banach contraction
(interval-certified), the exact conversion to the charged-oscillator factors, and the Ollivier–Ricci response of the mass
root at levels 263 and 349 (119 checks).

**Added 2026-09-07 (§2d Links 16–19):** 140 Hartnoll–Yang's local factor (78)–(80) and charged-fermion index (99)–(100) on
the level's modes at `q = 2` — the index is the pencil at four levels, the lepton determinant is it over `(1 + 2t²)^H`, and the ensemble
average (91) against the mode sum with the walk-count departure at 167, 263, 349 and large-level controls at 1009 and 2003; 141 the BKL era map — the golden fixed point, its Lyapunov exponent against the height rung, the
least-expanding periodic word, the era-cylinder measure `1/(F_{n+1}F_{n+2})` and its ratio to `φ^{−2n}`; 142 the Fibonacci
matrix's automorphy factor at the golden pair (exact in `ℚ(√5)`), the cylinder Jacobian, the geodesic flow through `M²` at
the lepton depths, and the cosh form of the height with its minimum at the crossing rung; 143 the local factors at
`q = 2, …, 13` against modular symbols and the actual Euler factors, the linear determinant, the four levels, the ramified
place; 144 the pencil's functional equation and coefficient census at seven `(p, q)`, and the corpus's Ising object at 167
recomputed from the `2¹⁵` subsets; 145 the Borcherds indices at 167 and 163 as discriminants in both conventions, the ten
CM discriminants of the supersingular locus, the complete rung table with `(D/167)`; 146 the four rings across the tower —
the self-loop signature to `q ≤ 61` as saved (the script's log records a longer sweep to 97), the Hilbert-class-polynomial identification, and the Kronecker census at `263`, `349`; 147 the Heegner census recount from receipt 141 — 30 non-torsion, 26 unit multiples, two `√5`, two `2` — and the height ratios `φ^{∓2}` against the multipliers `φ^{∓1}`.

**Added 2026-09-07, later (copies of the thesis receipts the links cite, each run here):** 148 the real period of the golden surface by Cremona's series on the embedded coefficients; 149 the period against the BSD ratio, 40 digits; 150 the calibration control on four elliptic curves; 151 α as a depth of the 167 gas at 400 bits; 152 α⁻¹ as the root of an irreducible degree-16 integer polynomial; 153 `Γ_eff` as the Banach potential, `122 = 137 − H`; 154 the Wilson-fermion kernel and its two critical hoppings; 155 the electron's rung — what would fix it, the Planck rung, the integer rungs as masses; 156 the electromagnetic phase row as the electron anchor across the golden primes; 157 the level-selection census at 74 primes; 158 the exact Ramanujan circle at four levels; 159 the Witten index and the Möbius question; 160 the g-2 equation in the one family; 161 the digit reflection against the quadratic twist; 162 the two non-backtracking sequences, the Bass prefactor and the directed prime-orbit product; 163 the root-number partition and all fourteen central values from the Brandt matrices alone; 164 Hartnoll–Yang's Fock-basis rebuild and the occupation sums.

## 11b. Last word

That's all of it that touches your work. I've marked the readings as readings and named the open parts, and where
something of ours failed a check I've left that in.

If the whole thing rests on a coincidence I haven't seen, I'd want to know that. Anything in here that's useful to
you, take it.

Thanks for writing back, and for the room to send this.


## 12. References cited in this note

Your programme: Boyle–Finn–Turok, PRL 121 (2018) 251301, arXiv:1803.08928, and Annals Phys. 438 (2022), arXiv:1803.08930;
Boyle–Turok, arXiv:2109.06204 (2021); Boyle–Turok, arXiv:2110.06258 (2021); Turok–Boyle, arXiv:2201.07279 (PLB 2024);
Boyle–Teuscher–Turok, arXiv:2208.10396 (2022); Boyle–Turok, arXiv:2210.01142 (PLB 2024); Turok–Boyle, arXiv:2302.00344 (2023);
Tzanavaris–Boyle–Turok (black mirrors), arXiv:2412.09558 (2024); Boyle–Turok–Vaibhav, arXiv:2509.09346 (2025); Boyle–Deng,
arXiv:2511.11548 (2025); Boyle–Mygdalas, arXiv:2601.07769 (2026); Tzanavaris–Boyle–Turok, arXiv:2606.18128 (2026);
Bateman–Turok (hidden ghost parity), arXiv:2607.00096 (2026); Anderson–Bateman–Herzog–Turok, arXiv:2608.12210 (2026);
Holdom, arXiv:2408.04089.

The substrate (§1): Arkani-Hamed–Huang–Huang, JHEP 11 (2021) 070, arXiv:1709.04891; Arkani-Hamed–Huang–O'Connell, JHEP 01
(2020) 046, arXiv:1906.10100; Guevara–Ochirov–Vines, JHEP 09 (2019) 056, arXiv:1812.06895; Kosower–Maybee–O'Connell, JHEP
02 (2019) 137, arXiv:1811.10950; Monteiro–O'Connell–White, JHEP 12 (2014) 056, arXiv:1410.0239; Newman–Janis, J. Math.
Phys. 6 (1965) 915; Emparan–Reall, Living Rev. Rel. 11 (2008) 6; Gibbons–Lü–Page–Pope, J. Geom. Phys. 53 (2005) 49;
Ferrara–Kallosh–Strominger, PRD 52 (1995) R5412; Moore, arXiv:hep-th/9807087 (1998); Borsten–Duff–Lévay, CQG 29 (2012)
224008; de Freitas Pacheco–Kiritsis–Lucca–Silk 2023; Mummery–Silk 2025; Coldea et al., Science 327 (2010) 177.

The operator (§2–§5): Brandt 1943; Eichler 1955; Pizer, J. Algebra 64 (1980) 340; Pizer 1990 (Ramanujan graphs from
quaternion algebras); Yang 2009 (Weil representation, Thm 15.9); Jacquet–Langlands 1970; Shimura 1958, 1971; Deligne,
Publ. IHÉS 43 (1974) 273; Bass 1992 and Hashimoto 1989 (Ihara zeta determinant formula); Hartnoll–Yang, arXiv:2502.02661
(2025); De Clerck–Hartnoll–Yang, arXiv:2507.08788 (2025); Blacker–Hartnoll, arXiv:2604.02514 (2026); Matsuura–Ohta 2022;
Julia 1990 (the primon gas); Ogg 1975 (genus-zero primes of X₀⁺(p) and the Monster); Conway–Norton 1979 and Frenkel–Lepowsky–Meurman 1988 (moonshine; cited only to say the c = 12 partner is Conway's); Belinsky–Khalatnikov–Lifshitz, Adv. Phys. 19 (1970) 525; Damour–Henneaux–Nicolai, CQG 20
(2003) R145, and PRL 89 (2002) 221601 (E₁₀); Spector, CMP 127 (1990) 239; Chamseddine–Connes, CMP 186 (1997) 731, and
Chamseddine–Connes–Marcolli 2007; Witten, arXiv:0706.3359 (2007); Brown–Henneaux, CMP 104 (1986) 207; Maloney–Witten,
arXiv:0712.0155; Witten 2026 (area as a function; inexact entanglement-wedge reconstruction); Bekenstein, PRD 7 (1973)
2333; Hawking, CMP 43 (1975) 199; Sugiyama 2019.

Loops (§7b): Schwinger, Phys. Rev. 73 (1948) 416; Petermann, Helv. Phys. Acta 30 (1957) 407; Sommerfield 1957; Laporta–Remiddi, Phys. Lett. B 379 (1996) 283; Laporta, Phys. Lett. B 772 (2017) 232; Aoyama–Hayakawa–Kinoshita–Nio, PRL 109 (2012) 111807, and later revisions; Volkov, PRD 100 (2019) 096004, and PRD 110 (2024) 036001, arXiv:2404.00649; Kharel–Lynker–Schimmrigk 2008; Hassett, Compos. Math. 120 (2000) 1; Schimmrigk (special-Fano varieties and Picard–Fuchs operators); Bloch–Vanhove 2015; Bönisch–Klemm–de la Ossa–Kreuzer 2022; Bern–Carrasco–Johansson, PRD 78 (2008) 085011 and PRL 105 (2010) 061602; Kawai–Lewellen–Tye, Nucl. Phys. B 269 (1986) 1; Johansson–Nohle, arXiv:1707.02965 (conformal gravity from gauge theory); Johansson–Mogull–Teng, JHEP 09 (2018) 080; JHEP 03 (2022) 074 (colour–kinematics duality for higher-derivative QCD and quadratic gravity); Anastasiou–Borsten–Duff–Hughes–Nagy, PRL 113 (2014) 231606, arXiv:1408.4434; Anastasiou et al., "Gravity as gauge theory squared: a ghost story", arXiv:1807.02486; Borsten, Riv. Nuovo Cim. 43 (2020) 97 (review); Cachazo–He–Yuan 2014; Cheung–Shen 2017 (special Galileon as NLSM double copy); Kazakov–Migdal 1993; Nicolis–Rattazzi–Trincherini, PRD 79 (2009) 064036 (Galileon).

The flow and the entropy (§7): Perelman, arXiv:math/0211159 (2002); Friedan, Ann. Phys. 163 (1985) 318; Li–Yau, Acta Math.
156 (1986) 153; Bauer–Horn–Lin–Lippner–Mangoubi–Yau, J. Diff. Geom. 99 (2015) 359; Münch 2017 (Li–Yau inequality on
finite graphs); Ollivier, J. Funct. Anal. 256 (2009) 810; Tosatti–Weinkove–Yang 2014 (Chern–Ricci flow); Popławski, PRD
(2010) and PLB (2011).

E₈ (§6b): Viazovska, Ann. Math. 185 (2017) 991; Bannai–Sloane, Can. J. Math. 33 (1981) 437; Conway–Sloane, SPLAG (1999); Wybourne (exceptional-group branching); Barton–Sudbery, Adv. Math. 180 (2003) 596; Freudenthal 1954, Tits 1966, Springer–Veldkamp 2000 (the magic square); Baez, Bull. AMS 39 (2002) 145 (octonions; no bib key in our file); McKay 1980; Hurwitz 1898; Cartan 1914; Farnsworth–Boyle, JHEP 2015 (non-associative geometry and the G₂ spectral action); Boyle 2020 and Furey 2018 (octonionic Standard Model); Vogan et al. 2007 (Atlas of Lie Groups, the E₈ character table).

The fold (§6): Elser–Sloane, J. Phys. A 20 (1987) 6161; Coxeter, Regular Polytopes (1940/1973); Baake–Gähler (symmetry of
the Elser–Sloane quasicrystal); Dechant 2016 (Clifford algebra and the E₈ Coxeter element); Schmidt–Irwin–Urakhchina 2026
(Moxness fold); Lehmer 1933; Gross–Hironaka–McMullen (Coxeter elements of II₉,₁ and Salem numbers).

Krein spaces (§2): Bognár, Indefinite Inner Product Spaces (1974); Azizov–Iokhvidov, Linear Operators in Spaces with an
Indefinite Metric (1989); Pais–Uhlenbeck, Phys. Rev. 79 (1950) 145; Stelle, PRD 16 (1977) 953.

Neighbouring programmes named in our chapters and not engaged here: Dubois-Violette–Todorov 2016 and Boyle 2020
(`J₃(𝕆)/E₆`); Chester–Marrani–Rios 2023 (magic star); Feruglio 2017 (modular-form Yukawas); Ardila-Mantilla–Arkani-Hamed–
Figueiredo–Vazão, arXiv:2603.03425 (cosmohedron; a Catalan-number match our chapters record as "not a forced bridge").
