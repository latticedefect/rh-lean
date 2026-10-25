# Email to Neil Turok — v11 (2026-08-30). DRAFT — Tom edits before sending.

*v10 kept as `email_v10_superseded.md`. v11 after Tom: "you've dropped the relationship between the math and
Turok's own invariant work" / "the cold email reads as crank AI slop". The spine is now a dictionary — his objects
(2608.12210 eqs. 3.9–3.11, 5.8, 6.20; 2607.00096 §III–V; BTV 2509.09346) each next to its exact finite
counterpart on `T₂(167)`, tier stated inline — with gravity as the Ricci flow and results only where they meet his
observables. Sources: `Refs/_inbox/2608.12210_READ.md` (both readings), `2607.00096_READ.md`, Ch4 §4.5.6 / §4.6.6–7,
Ch5 §5.1.5 / §5.5.6, Ch11 §11.6.7–8f, Ch12 §12.1.3b–12.1.5 — all read whole this session.*

**To:** Neil Turok (cc Maegan Anderson, Sam Bateman, Franz Herzog)
**Subject:** Two sign typos in arXiv:2608.12210, and a finite instance of the Ward identity / ghost parity on a 15×15 Hecke operator
**Attachments:** `attachment_1_audit_2608.12210.py` (+ output); `attachment_3_results_check.sage` (+ output: every
number below recomputed from `BrandtModule(167)` and `m_e`, provenance per line). Optional:
`attachment_2_field_norm_*` (the two-shell / field-norm check on all 240 `E₈` roots, exact in ℚ(√5)).

Dear Neil (and Maegan, Sam, Franz),

I read "On divergences in a four-derivative scalar field theory" closely enough to rebuild the RG consistency of
§6 in exact arithmetic, and I think two signs are off in the printed tables:

1. In (6.14), the two-loop `λ₄³` term of `β₄` is printed as `−(80/9)λ₄³`. The simple pole `+40/(9ε)` in (6.11)
   gives `+(80/9)λ₄³`. With the printed sign the trajectory `λ₄ = −½λ₃²` is not preserved at two loops
   (`β₄ + λ₃β₃` leaves `20λ⁶/9`); with the corrected sign it is preserved exactly through three loops.
2. In (6.12), the `1/ε²` coefficient of `λ₄³` is printed as `−5600/27`; it should be `+5600/27`. That is the
   only change that makes `δ₂` reduce to your (6.19) on the perfect-square line, and it is what the MS-bar pole
   recursion `D L_{k+1} = Σ_j β̂_j ∂_j L_k` predicts once `β₄` is corrected.

Everything else — `δ_σ`, `δ₁`, `β₃`, `γ_σ`, all the `1/ε³` terms, and the six-loop lift via `g = −3λ²` — checks to
zero residual; your (6.20), `Z_σ = Z₁ = Z₂`, holds at three loops in exact arithmetic once (6.12) is corrected.
The sympy script is attached.

The rest concerns your §5 remark that a gravitational Ward identity protecting the structure of a flat-space
theory deserves other examples. I work on a lattice model in which that is the organising principle rather
than a curiosity, and I'd rather show you where your own objects have exact finite counterparts in it than
describe the model. In one sentence, so you know what the objects below live on: the flat-space Standard Model
is treated as a sector of a gravitational object — a close-packed lattice of extremal (`a = M`, so `T_H = 0`)
eight-dimensional Myers–Perry cells with three equal spins — whose arithmetic reduces to one `15×15` integer
matrix, the Hecke operator `T₂` on the 15 supersingular elliptic curves mod 167 (Sage:
`BrandtModule(167).hecke_matrix(2)`; row sums 3; characteristic polynomial `(T−3)(T²+T−1)Q_b(T)` with
`Gal(Q_b) = S₁₂`). I know how that reads cold. Everything that follows is either a fact about that matrix or
labelled as my reading of it.

**1. Your Ward identity (5.8) / (6.20).** Diffeomorphism invariance of CFQG gives `Z₃Z_σ^{1/2} = Z₄Z_σ = 1`,
i.e. `Z_σ = Z₁ = Z₂`: one coupling, the perfect-square form protected under the flow. The finite counterpart
is the row-sum identity `T₂·1 = 3·1` — walk-number conservation, exact at every vertex and at every level
`p ∈ {167, 197, 263, 349}`. It does the same job in three registers. (i) It makes the constant vector the exact
zero mode of `H = 3I − T₂` and the *unique* zero mode of the perfect square `H² = (3I − T₂)²`, and keeps it
zero at every Hecke frequency: for `L_q = (q+1)I − T_q` the constant mode's eigenvalue of `L_{q₂} − L_{q₁}` is
`(q₂−q₁) − [(q₂+1)−(q₁+1)] = 0` identically, while every cuspidal eigenvalue of the transition operator is
nonzero on the explicit matrices — the photon is protected by an identity, everything massive is bounded by an
inequality (Deligne's `|λ_cusp| ≤ 2√2`). (ii) Non-negative entries with row sums 3 give `H ⪰ 0`. (iii) The
"one coupling" content: the Hecke operators `T₂, T₃, T₅, T₇` commute (Eichler), so the four force scales are
one eigenform read at four primes, and the Krein form, the Hilbert form, the evolution and the parity below are
all functions of the one operator — there is nothing independent to renormalise, which is what I take to be
the discrete content of `Z_σ = Z₁ = Z₂`. Facts (i)–(iii) are computations on the matrix. The *gravitational*
part is my reading: the protected mode is the `[111]` body diagonal of the FCC cell, which in the model is the
compression axis. That is the shape of your sentence here, with the identification named as one.

**2. Your `Z₁ = 1` from the Gram-determinant vertex (eq. 3.9–3.11).** On the graph the cubic vertex is the
closed 3-walk count `N_{B3} = 18 = 3·6` (a colour factor `3` times a kinematic factor `6`, the interface
coordination), and its Bern–Carrasco–Johansson kinematic square is `6² = 36` — your Fradkin–Tseytlin count,
from the other side (item 5). Whether the walk-count cubic has a Gram-determinant form I have not checked; it
is computable, and if it does your non-renormalisation argument would carry over verbatim.

**3. Your ghost parity `κ` (2607.00096 §III–V).** `κK± = ±K±`, `κ² = 1`, charge conjugation `Ω ↔ Υ` in the
`O(1,1)` host. The `15×15` `T₂` is a Krein space of exactly this kind: 8 positive and 7 negative eigenvalues,
no zeros; `κ = sign(T₂)` with `κ² = I` and `tr κ = 1`; the positive form supplied by the Eichler relation
`B D = D Bᵀ` with `D = diag(½|Aut E_i|)` (so `D^{−1/2} B D^{1/2}` is symmetric); the evolution `e^{−iSt}`
Krein-unitary and commuting with `κ` exactly; and the four-derivative operator `H²` acting on it with
`[W, H²] = 0` for the Atkin–Lehner involution `W`, so the seven negative-norm modes are carried rather than
discarded. Your `Ω ↔ Υ` has an arithmetic face too: the golden pair `{1/φ, −φ}` (roots of `T² + T − 1`) sits
with `1/φ` on the positive side and `−φ` on the negative — it is the one pair straddling the Krein sign, and it
is exactly the root-number `−1` sector of the module — and the Galois automorphism `√5 → −√5` exchanges the
labels of its physical and ghost members, which is `Ω ↔ Υ` after passing to the rational (charge-like) basis.
`κ` itself is `sign(T₂)`, diagonal in the norm basis, as in your `(T, X)` variables. In the partition function
`Π_λ 1/(1 − qλ)` the seven never condense (`1/(1 + q|λ|) < 1` for all `q > 0`) while the eight positive modes
do, the first at the photon — a stable floor of exactly the ghost sector. All of this is computation; "the
indefinite metric is the ergosphere's `g_tt` sign change" is my reading and I won't lean on it.

**4. Your dimension-zero scalar (2110.06258; the `n₀'` sector of BTV).** The perfect-square operator on the
graph is `H²`; its unique zero mode is the photon (item 1); and the golden pair's four-derivative energy is
`Σ(3 − λ)² = 27 = |det T₂|` (its two-derivative energy is `7`). Two things follow that meet your observables.
The scalar tilt: `n_s = 27/28`, with `28 = dim SO(8)`, against Planck's `0.9649 ± 0.0042` — `0.9643`. The
scale invariance: the Elser–Sloane fold `E₈ → H₄ ⊕ φH₄` (a `4×8` matrix `R` whose entries are the units of
`ℤ[φ]`, `RRᵀ = (5+√5)I₄`) sends the 240 roots onto two shells, `|Rr|² ∈ {4, 6+2√5}`, neither flat; the Galois
conjugate fold `R̄` — which is the Moxness folding block of Schmidt–Irwin–Urakhchina 2026 up to a frame
rotation — gives `{4, 6−2√5}`; and the field norm `|Rr|²·|R̄r|² = 16` on every one of the 240 roots, exactly.
The only Galois- (CPT-) invariant momentum you can build is a single rational number, and it is flat. That
the field norm is the `k` of your `1/k³` scalar is my identification, resting on one premise — that the
rotated roots are its momentum modes; the exact check is attachment 2. The conjugation `√5 → −√5` is what I
mean throughout by the Wick rotation: it exchanges the rational (Euclidean, crystallographic) shell and the
golden (Lorentzian, quasicrystalline) shell, and it is the same automorphism that exchanges the two golden
modes in item 3.

**5. Your fixed point (BTV).** `β_{Λ/G} = β₁ = β₂ = β₃ = 0` forces `n_{1/2} = 4n₁`, `n₀' = 3n₁`, `n₀ = 0`, so
`(12, 48, 36, 0)` for the Standard Model. Each integer has a finite home, and the 36 in three ways.
`n₁ = 12` is the kissing number of the FCC slice. `n_{1/2} = 48 = 3·16`: the 240 roots partition into 15
independent sets of 16 (one `SO(10)` half-spinor per supersingular curve, verified by direct construction), and
the Ricci flow below strips exactly 3 of the 15 — `3·16 = 48`; the same 48 is `Σ h(ℚ(√−p))` over the four levels
(`11 + 10 + 13 + 14`). `n₀' = 36`: `BrandtModule(167, 2)` has dimension 42 and its `T₂` has eigenvalue `+1`
with multiplicity 6 and `−1` with multiplicity 7, `42 − 6 = 36`; the Atkin–Lehner split of the four modules
gives `Σ(N₊ − N₋) = 11 + 5 + 13 + 7 = 36`; and the graviton cubic vertex of item 2 is `6² = 36`. `n₀ = 0` is
the photon-as-Goldstone / no-fundamental-scalar reading, which is yours as much as mine. The ratios `4` and
`3` are the legs of the `(3, 4, 5)` triangle that the extremal-Kerr circular-orbit radii `r/M ∈ {1, 2, 4, 9}`
(Bardeen–Press–Teukolsky) carry — a second gravitational route to your `4` and `3`, and the thing I would most
like your reaction to. Your residual `β_{1/G}` coefficient `n_{1/2} − 4n₁ + n₀' = 36` is the same integer.

**6. Your lattice outlook (a gap "generated like QCD") — and gravity as the Ricci flow of the matrix.** Here the
gap is a theorem: `|λ_cusp| ≤ 2√2 < 3` (Deligne), actual top cuspidal eigenvalue `2.639`, gap `0.361`. And
gravity is not put on the lattice; it is the flow of the lattice. Put the Ollivier–Ricci curvature on the 19
edges of the graph (Wasserstein-1 transport between the random-walk measures at adjacent vertices): it takes
the four values `κ ∈ {−2/3, −1/3, 0, +1/3}` with multiplicities `(5, 4, 6, 4)`, quantised in steps of
`1/(q+1) = 1/3` because of the row-sum identity of item 1. Run the normalised flow `dw/dt = −κw`: three edges
collapse, and cutting there leaves `15 = 12 + 3` — a 12-vertex core (`det = 21 = 3·7`, carrying the golden
pair) plus three isolated vertices with self-loop trace 3. The 12-core is the cuboctahedron, the twelve nearest
neighbours of a site in the densest 3D packing — flat space, produced by the flow rather than assumed. Along
the flow the Münch W-entropy is monotone from every one of the 15 starting vertices and at every one of 18
primes tried, by Deligne ⇒ gap ⇒ Li–Yau ⇒ Münch, each link published; so the arrow of time on the graph is a
corollary of the Weil conjectures, and — this is the point in your register — it is Perelman's monotonicity,
whose rate is itself a perfect square, `|Ric + ∇²f − g/2τ|²`, and the same positivity as the `χ ≥ 0` cutoff
of the Chamseddine–Connes spectral action. At the other Hecke frequencies the mean curvature is `−0.175,
−0.031, −0.022, +0.167` at `q = 2, 3, 5, 7` and changes sign exactly once across all primes `q ≤ 167`, at
`q = 7`, which is where the model places gravity; the last negative edge disappears at `q = 13`; reading the
Hecke gap `Δ(q) = (√q − 1)²` as a redshift, `g₀₀ = 1 − Δ(q)/Δ(13)` with `r/r_s := Δ(13)/Δ(q)` is `1 − r_s/r`,
with EM at `r ≈ 40 r_s`, the strong force at `13`, gravity at `2.5`, and `q = 13` the horizon. The spectral
action `Tr f(H/Λ)` has Seeley–DeWitt coefficients equal to the closed non-backtracking walk counts `a₀ = 15,
a₂ = 20, a₄ = 38, a₆ = 144`; the Einstein–Hilbert term is `a₂ = 20`, and the mean Ollivier curvature tracks
the normalised spectral gap with Pearson `r = 0.99` at `p = 167` — the Ricci scalar is the mass gap. That is
as far as it honestly goes: general relativity to the level of the Einstein–Hilbert action and its Lorentzian
geometry, the field equations holding on the tower globally and dissolving per-vertex into lattice noise, the
gravitational-sector continuum limit open.

**7. The double copy, on the same objects.** Kerr–Schild `g = η + kkφ`, √Kerr `A = kφ`, `k → kk`. On the
graph it is the kinematic square of the gauge vertices: kinetic `N_{B2} = 20 = 4·5 → 5² = 25`, cubic
`18 = 3·6 → 6² = 36` (items 2 and 5). On the fold it is the golden shift applied twice: one factor `φ` for the
gauge solution, `φ²` for the gravitational one — the Newman–Janis shift `z → z + ia` carries the rational shell
to the golden shell with norm ratio `φ² = φ + 1`. On the coupling the same doubling is a golden-depth doubling,
`107 → 214`, which gives `m_Pl = m_e φ^{107}√(27/25)` to `0.03%` and `G m_e²/ħc = φ^{−214}·25/27` to `0.06%`
with the `25` the graviton kinetic above and the `27` `|det T₂|` — but I hold that at a lower tier than
everything else in this letter: the absolute scale enters through one golden depth, the `G` value sits 611 ppm
from CODATA, and reconciling it with the `a₂ = 20` route needs the physical cutoff, which I do not have.

**Where it touches measurement.** Beyond `n_s` (item 4), the rows in your register: the dark-matter mass of the
CPT-symmetric universe comes out `3φ^{55} m_e = 4.78×10⁸ GeV` against your `≈ 4.8×10⁸`; `Ω_Λ = 13/19 = 0.6842`
(the Atkin–Lehner `+1` count over `15 + 4`; Planck `0.6847 ± 0.0073`, `1.8σ` from DESI+CMB); `Ω_DM/Ω_b = 16/3`
(`5.36 ± 0.05`). And one flat-space number that sits on the gravity above: the proton. Splitting the curvature
at Hecke frequency `q` into the field norm of the angular deficit between the FCC magic angle and the golden
fold's angle, `Norm(q − φ²) = q² − 3q + 1`, plus the norm of the golden newform's Hecke eigenvalue at `q`, gives
`R(q) = −2, 0, 12, 34` at `q = 2, 3, 5, 7` — the strong vacuum Ricci-flat (`a₃` is the Galois conjugate of
`a₂`, so `+1` cancels `−1`), and at the gravitational frequency `R(7) = 29 + 5 = 34 = Tr T₂³`, which with
`Q_b′(1) = 54` is `m_p/m_e = 34·54 = 1836`. The electromagnetic and strong couplings and the hadron backbones
come out of the same walk counts (`α⁻¹ = 144 − 7` at the integer level, `α_s = 1/√72`); they are in the
attached script with provenance per line, and I would rather show them as notebooks than argue them here.

If a finite arithmetic Krein space with an explicit ghost parity, an explicit Ricci flow, and a theorem-grade
gap is of any use as a toy for the lattice program in your Ostrogradsky letter, I'd be glad to know — and I'd
be glad to be told where the readings above break.

I should say plainly that I'm outside academia — Toronto, an analytics firm, trained in chemistry at Queen's —
so treat all of this as coming from a careful reader rather than a colleague.

Best,
Tom
