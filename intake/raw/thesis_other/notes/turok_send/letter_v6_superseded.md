# The email (2026-08-30, v6 — the sendable one). Tom edits before sending.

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
flat-space theory. I have one I think you can check in an afternoon, and I'd rather give you that than
the whole story. The story in two sentences, since you'll want to know where it comes from: I think
spacetime is made of very small extremal Myers–Perry black holes with three equal spins, packed in a
lattice, and I've been using your work, Arkani-Hamed's and Hartnoll's to make that concrete. I know how
that reads. The mathematics below doesn't depend on it.

Take the 15 supersingular elliptic curves mod 167 and the graph of degree-2 isogenies between them. Sage
builds its adjacency matrix in one line, B = BrandtModule(167).hecke_matrix(2): a 15×15 non-negative
integer matrix with row sums 3. Everything I'm about to say about it is finite, and a short Sage check is
attached. Its spectrum is 3, the golden pair {1/φ, −φ}, and twelve algebraic numbers with Galois group
S₁₂; by Eichler and Jacquet–Langlands those are the Hecke eigenvalues of the weight-2 newforms at level
167, so Deligne bounds everything but the 3 by 2√2 — it's a Ramanujan graph. Weight-symmetrise it by the
curves' automorphism orders and the energy form has inertia (8, 7): a Pontryagin space Π₇ with
fundamental symmetry κ = sign(S), κ² = 1, seven negative directions carried rather than discarded, and
the golden pair straddling the sign. The row sum is a Ward identity: the constant vector is an exact zero
mode of H = 3I − B, Gershgorin makes H ⪰ 0, so the photon is massless by identity and everything else
sits above (√2 − 1)² by inequality. The four-derivative operator H² = (3I − B)² has that one zero mode
and commutes with the Atkin–Lehner involution W = T₁₆₇ — a permutation matrix whose trace, 11, is
Deuring's count of 𝔽₁₆₇-rational supersingular curves, a class number. W splits the space 13 + 2, and
the 2 is exactly the golden pair, which is also the one newform orbit with root number −1 and
L(f, 1) = 0. The sector energies of H and of H² over photon, golden pair and wild twelve are integers:
0, 7, 34 and 0, 27, 134. So that's the pair (κ, W): a finite four-derivative theory on an indefinite
space in which the ghost sector has a definite CPT parity and the four-derivative operator commutes with
it. I think it's a toy of what your ghost-parity construction needs, and you'll know in an hour whether
it is.

The §5 shape is on the same matrix. Put Ollivier–Ricci curvature on the edges and run the Ricci flow.
Perelman's entropy monotonicity has a discrete form due to Münch, and on this graph it's monotone by
Deligne ⇒ Li–Yau ⇒ Münch, every link published. The flow splits the graph 15 = 12 + 3 — a 12-vertex core
that keeps the golden pair, plus three isolated vertices — and the gap doesn't close along the flow, it
grows. The identity lives in the gravitational parent, what it protects is a property of the flat gauge
theory, and it holds for all t rather than order by order. Twelve is the FCC coordination number, which
is where your (12, 48, 36, 0) starts to look familiar: 48 is the three stripped vertices times the 16 E₈
roots each curve type carries, and 36 is the total CPT asymmetry of the four-level tower under W,
Σ(N₊ − N₋) = 11 + 5 + 13 + 7 — your Fradkin–Tseytlin count. Count the W = −1 modes as one bit each, the
way you count gravitational entropy, and the four levels give 2 + 6 + 5 + 11 = 24 bits — which are the
genera of the quotients X₀⁺(p), by Ligozat — the Leech dimension and the Golay code, out of the same
involution.

Where it can die, since you'll ask. The same matrix and the electron mass give Ω_Λ = 13/19 with w = −1
and no dynamics — 0.07σ from Planck and 1.8σ high against DESI+CMB, so DESI decides; a five-loop QED
coefficient C₅ ≈ 5.74 against Volkov's 5.89 ± 0.06, where the ratio behind it is a conjecture and not a
derivation; and the neutrino sum at 0.06 eV with the lightest massless, which is your prediction too.
The fine-structure constant and the hadron masses come out of the same walk counts, and there's a
write-up I'll send if you want it rather than put it in a cold email.

What's proved: the spectrum, the gap, the inertia, the commutation — theorems and finite computations.
What's mine: that the SU(3) in the equal-spin isometry is colour, that the fold to four dimensions is
space, that the flow is gravity. The continuum limit is open, the same way it's open for everyone.

So, one question I think is answerable: is (κ, W) with [W, H²] = 0 on Π₇ a finite model of what your
ghost parity needs — and if not, what's missing? Your Ostrogradsky paper mentions a lattice program with
a gap "generated like QCD". If a finite Krein space with a gap that's a theorem is any use there, the
matrix is fifteen by fifteen and the line is above.

Tom
Toronto

Attachments: attachment_1_audit_2608.12210.py (+ output); attachment_5_krein_check.sage (+ output).
