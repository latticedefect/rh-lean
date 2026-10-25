# The email (2026-08-30, v7 — his objects first). Tom edits before sending.

Subject: two sign typos in 2608.12210, and one finite example for your §5

To: Neil Turok, Maegan Anderson, Franz Herzog
Cc: Sam Bateman

Hi Neil, Maegan, Franz — and Sam,

I went through the arXiv version of "On divergences in a four-derivative scalar field theory"
(2608.12210) carefully enough to redo the RG consistency of §6 in sympy, and I think two signs in the
tables are off. In (6.14) the two-loop λ₄³ term of β₄ is printed as −(80/9)λ₄³; the +40/(9ε) pole in
(6.11) gives +(80/9), and with the minus sign the trajectory λ₄ = −½λ₃² isn't preserved at two loops
(β₄ + λ₃β₃ leaves 20λ⁶/9 behind). In (6.12) the 1/ε² coefficient of λ₄³ is printed as −5600/27 and I get
+5600/27 — that's the one change that makes δ₂ reduce to your (6.19) on the perfect-square line, and it's
what the pole recursion gives once β₄ is fixed. Everything else checks to zero residual (δ_σ, δ₁, β₃, γ_σ,
the 1/ε³ terms, the six-loop lift through g = −3λ²), and (6.20) then holds at three loops exactly. Script
attached; apologies if this is already fixed in a later version.

Your §5 asks for other examples of a gravitational identity protecting a structural property of a
flat-space theory. I have one, and the odd thing is that it arrived carrying several of your other
objects with it — the mirror, the ghost parity, the bounce, the Fradkin–Tseytlin count — so let me put it
against them one at a time, since that's the only way you can tell whether it's any use.

The object is a 15×15 non-negative integer matrix. Take the supersingular elliptic curves mod 167 —
there are 15 — and the graph of degree-2 isogenies between them; Sage builds the adjacency matrix in one
line, B = BrandtModule(167).hecke_matrix(2), with row sums 3. Everything I say about it below is finite,
and a short check script is attached. Two facts to have in hand. By Eichler and Jacquet–Langlands its
non-trivial eigenvalues are the Hecke eigenvalues of the weight-2 newforms at level 167, so Deligne
bounds them by 2√2 and the graph is Ramanujan; and the spectrum is 3, a golden pair {1/φ, −φ}, and twelve
algebraic conjugates with Galois group S₁₂.

Your CPT mirror is on it exactly. The Atkin–Lehner involution W = T₁₆₇ is a permutation matrix, W² = I,
commuting with B, and its trace is 11 — Deuring's count of the F₁₆₇-rational curves, a class number. It
splits the fifteen modes 13 + 2, and the 2 is precisely the golden pair, which is also the unique newform
orbit with root number −1 and L(f, 1) = 0. So the CPT-odd sector isn't imposed; it's the rank-one part of
the level, an L-function fact. That is your universe / anti-universe pair on a finite object, and
Boyle–Deng's two-sheeted fermions with their reality condition are the same ±1 split with root-number
pairing doing the reality. The ℤ₂ that keeps your dark-matter neutrino stable and this W look like one
involution read two ways. And your gravitational entropy counts here: take each W = −1 mode as one bit of
past–future Bogoliubov mixing and each W = +1 mode as unmixed, and the four levels of the tower give
2 + 6 + 5 + 11 = 24 bits — which are, as pure mathematics, the genera of the quotient curves X₀⁺(p) by
Ligozat. Twenty-four is the Leech dimension, and those 24 bits carry the Golay code the Leech lattice is
built from: 12 information bits, minimum distance 8, three errors corrected. I did not go looking for
that.

Your ghost parity is the same matrix's inertia, and this is the piece I'd most like you to look at.
Weight-symmetrise B by the curves' automorphism orders and the energy form is non-degenerate with
signature (8, 7) — a Pontryagin space Π₇ with fundamental symmetry κ = sign(S), κ² = 1, seven negative
directions carried rather than discarded, and the golden pair straddling the sign, 1/φ positive and −φ
negative. The four-derivative operator on that space is H² = (3I − B)². It has exactly one zero mode, the
photon, and it commutes with W. So: a finite four-derivative theory on an indefinite metric in which the
ghost sector has a definite CPT parity and the four-derivative operator commutes with it. Its sector
energies are integers — Σ(3 − λ) over photon, golden pair, wild twelve is 0, 7, 34, and Σ(3 − λ)² is
0, 27, 134. That is either a toy of what your Ostrogradsky construction needs or it isn't, and you'll
know in an hour.

Your bounce falls out of the same 8 and 7. Write the primon-gas partition function Π 1/(1 − qλ) over the
spectrum: the eight positive modes condense, the first pole being the photon at q = 1/3, while the seven
negative ones never do, since 1/(1 + q|λ|) < 1 at every coupling. They are a stable floor at all
couplings — the collapse cannot complete. Independently the curvature is capped: read the curvature as
the spectral gap and Deligne bounds it by 3 + 2√2, so the singularity isn't avoided by a mechanism, it's
unrepresentable on the object. In one line: gravity forms because the eight condense, the universe
bounces because the seven cannot, and the theory is unitary because the seven are carried rather than
thrown away. The 8 − 7 = 1 left over is the one time direction.

Now your §5 identity, which is where I started. Treat the graph as a lattice gauge theory — by
Matsuura–Ohta its Ihara zeta is a Kazakov–Migdal partition function with the isogenies as link variables
— with Hamiltonian H = 3I − B. The row sum makes the constant vector an exact zero mode, at every vertex
and every level: the photon is massless by identity, Gershgorin gives H ⪰ 0, and everything else sits
above (√2 − 1)² by Deligne's inequality. Two kinds of protection, and the distance between them is the
mass gap. Now put Ollivier–Ricci curvature on the edges and run the Ricci flow. Perelman's entropy
monotonicity has a discrete form due to Münch, and on this graph it's monotone by Deligne ⇒ Li–Yau ⇒
Münch, every link published. Along the flow the graph splits, 15 = 12 + 3 — a twelve-vertex core that
keeps the golden pair, plus three shed vertices — and the gap does not close; it grows. That's the shape
of your sentence: the identity lives in the gravitational parent, what it protects is a property of the
flat gauge theory, and it holds for all t rather than order by order.

Your fixed point (12, 48, 36, 0) is then hard to look away from. The twelve is the core the flow leaves,
which is also the FCC coordination number and the twelve gauge bosons (8 + 3 + 1 under the colour
stabiliser). The 48 is the three shed vertices times the sixteen E₈ roots each curve type carries — one
SO(10) generation each — and it's also the sum of the four levels' class numbers. The 36 is the total CPT
asymmetry of the tower under the same W, Σ(N₊ − N₋) = 11 + 5 + 13 + 7: your Fradkin–Tseytlin count and
the mirror's asymmetry are the same integer. Your anomaly conditions have a one-dimensional nullspace and
its ray is (1 : 4 : 0 : 3); your 1 : 4 : 6, which you note is the N = 4 ratio, is here one site, four
mutual nearest neighbours, six square plaquettes — you see supersymmetry, I see close packing, and that
may be why the thing looks near-supersymmetric with nobody imposing it. And n₀ = 0, no fundamental
scalar, is what this says too: the Higgs is the order parameter of a saddle, not an input. Your
dimension-zero scalar even has an output — its tilt comes out n_s = 27/28, the golden pair's
four-derivative energy over dim SO(8), 0.9643 against Planck's 0.9649 ± 0.0042.

Where all this comes from, in two sentences, since you'll want to know: I think spacetime is a packing of
very small extremal Myers–Perry black holes with three equal spins — the extremality ratio 1/√(d − 3) is
golden only at eight dimensions, and equal spins enhance the isometry to U(1) × SU(3) — and the matrix
above is the arithmetic of that packing's orbits. Compressing the cell is gravity, letting it breathe is
electromagnetism, and the flat state sits between them as a saddle. I know how that reads cold. Nothing
above depends on it.

Where it can die. The same matrix and the electron mass give Ω_Λ = 13/19 with w = −1 and no dynamics —
0.07σ from Planck, 1.8σ high against DESI+CMB, so DESI decides it; a five-loop QED coefficient C₅ ≈ 5.74
against Volkov's 5.89 ± 0.06, where the ratio behind it is a conjecture and not a derivation; the
neutrino sum at 0.06 eV with the lightest massless, which is your prediction too; and α⁻¹ = 144 − 7,
the closed six-walks on the graph minus the modes that can't close, whose digits I compute before
comparing. There's a write-up behind all of it that I'll send if you want it rather than put it in a
cold email.

What's proved: the spectrum, the gap, the inertia, the commutations — theorems and finite computations,
all in the attached script. What's mine: that the SU(3) is colour, that the fold to four dimensions is
space, that the flow is gravity. The continuum limit is open, the same way it's open for everyone.

So, one question I think is answerable: is (κ, W) with [W, H²] = 0 on Π₇ a finite model of what your
ghost parity needs — and if not, what's missing? Your Ostrogradsky paper mentions a lattice program with
a gap "generated like QCD"; if a finite Krein space with a gap that's a theorem is any use there, the
matrix is fifteen by fifteen and the line is above.

Tom
Toronto

Attachments: attachment_1_audit_2608.12210.py (+ output); attachment_5_krein_check.sage (+ output).
