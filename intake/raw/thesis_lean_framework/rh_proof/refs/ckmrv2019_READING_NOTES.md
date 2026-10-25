# CKMRV 1902.05438 (Universal optimality of E8 and Leech) — §2–7 reading notes

*Read 2026-06-10 (the §5 queue item), with the 034c/d Si-ladder density in hand.
Notes written chunk-by-chunk (compaction-proof). Line refs = the repo .md.*

## §2 Preliminaries (L424–733)

- Machinery: modular forms for Γ(1) and Γ(2); the weight-2 Γ(2) generators
  U = θ3⁴, V, W with Jacobi U = V + W; M(Γ(2)) is a free rank-6 module over
  M(SL₂(Z)) — the decomposition (2.13) M₁ ⊕ UM₁ ⊕ VM₁ ⊕ U²M₁ ⊕ V²M₁ ⊕ UVWM₁
  (used to solve the functional equations in §4.2).
- E₂ quasimodular ("just barely fails"); quasimodular = polynomial in E₂ with
  modular coefficients.
- The Hauptmodul λ = V/U and its log L (and L_S): branch-tracked logarithms with
  explicit transformation laws — the imaginary-axis dictionary to elliptic
  integrals K, E (2.18–2.22). KEY for §6: restrictions of M^!(Γ(2)) elements to
  the imaginary axis become elliptic-integral expressions in λ.
- (2.23): E(1−z), K(1−z) = (holo) + (holo)·log(z) with SIGN-DEFINITE coefficient
  functions A₁..A₄ (A₁,A₃ ≥ 0; A₂,A₄ ≤ 0) — the positivity backbone for §6.
- §2.3 radial Schwartz: S_rad(R^d) ≅ even S(R) (Lemma 2.1); complex Gaussians
  e^{πiτ|x|²} with Im τ = y fixed are DENSE (Lemma 2.2) — the reduction that
  makes interpolation provable on Gaussians only.

## §3 Functional equations and C[PSL₂(Z)] (L734–1199)

- **Theorem 3.1 (the meta-theorem)**: IF generating functions F(τ,x), F̃(τ,x)
  exist — holomorphic in τ, radial in x, with (3) polynomial-in-(Im τ)⁻¹ bounds
  on radial derivatives uniformly in the strip, (4) o(1)-type control killing the
  n=0 term, and (5) the three functional equations (the free-Hecke-style system
  F|(T−I)² = 0, F|S(T−I)² = lin-comb of Gaussians) — THEN the interpolation
  basis a_n, b_n, ã_n, b̃_n exists (radial Schwartz, polynomially growing
  seminorms) and every radial Schwartz f satisfies
  f(x) = Σ_n [a_n(x) f(√(2n)) + b_n(x) f'(√(2n)) + ã_n(x) f̂(√(2n)) + b̃_n(x) f̂'(√(2n))],
  n from n₀. The n₀ = 2 case (d = 24: Leech SKIPS the norm-2 node) ⟺ F, F̃ are
  o(e^{−2π Im τ}). Proof: q-expansion coefficient extraction + Gaussian density.
- The equations = the right ideal I = (T−I)²R + S(T−I)²R; dim(R/I) = 6 with
  basis {I, T, TS, S, ST, STS}; the 6-dim rep σ (= ρ₃ ⊕ cocycle-dressed ρ₂,
  conjugated) IS the right action on R/I (3.18).
- Eigen-split: I± = (S±I)R + (T−I)²R, dim(R/I±) = 3, basis {I, T, TS};
  I = I₊ ∩ I₋. The DUAL ideals Ĩ± = (T − 2I + T⁻¹ ∓ 2S)R + (I ∓ STS)R with
  φ±(I) = 0, φ±(T) = 1, φ±(TS) = 0 the residue functionals (Prop 3.11) —
  these describe the KERNEL residues (Thm 4.3(3)) and drive the §5 contour
  shifts.
- Lemma 3.2/3.3: Eichler word-length control — column domination, Frobenius-norm
  growth of words in Γ(2), polynomial growth of σ(γ) entries. Lemma 3.4: the
  discrete-integration solution of (xy−1)v = w (telescoping; obstruction =
  Σ_n c_{(xy)^n γ} = 0).

## §4.1–4.3 The kernels (L1200–1502, continuing)

- The class P = holomorphic functions of moderate growth (Knopp's bound (4.1)
  |F(τ)| ≤ α(Im τ^{−β} + |τ|^γ)) ⟺ moderate growth |F(g·i)| ≤ C‖g‖^N — the
  growth class everything lives in; preserved by slash (Lemma 4.1, the factor-of-
  automorphy bounds via Cauchy-Schwarz).
- Prop 4.2: (1) analytic continuation from a neighborhood of the Γ(2) fundamental
  domain D to all of H given the two functional equations; (2) moderate growth
  propagates from D to H with LINEAR dependence on the input constants (needed
  for uniform bounds in §5). Proof machinery = the σ/N⃗ cocycle decomposition
  γ = σ(γ)M⃗ + (T−I)²N⃗₁(γ) + S(T−I)²N⃗₂(γ) with Lemma 3.10's word bounds.
- The Ansatz: F̃|S = Laplace transform of a kernel,
  F(τ,x) "=" ∫ K(τ,z) e^{πiz|x|²} dz (4.19) — Viazovska's contour construction.
  K = ½(K₊ + K₋), K± eigenfunctions of |S with eigenvalue ∓1.
- **Theorem 4.3**: for d = 8, 24 there exist UNIQUE meromorphic kernels K^(d),
  K±^(d) on H × H with: (1) simple poles in τ only on the SL₂(Z)-orbit of z;
  (2) K|r = 0 for r ∈ I (K± for I±); (3) residues at τ = γz given explicitly by
  the φ± functionals applied to γ (the residue calculus that creates the
  interpolation nodes); (4) Δ(τ)K(τ,z)Δ(z)-type normalizations in class P in
  BOTH variables + explicit growth bounds. Uniqueness from Ann_k(I±, P)
  rigidity (§4.2–4.3).

## §4.2–4.4 The annihilator spaces and the explicit kernels (L1502–1805)

- Props 4.4/4.5/4.7/4.8: the four annihilator spaces Ann_k(I±, P), Ann_k(Ĩ±, P)
  are EXPLICIT free modules over M(SL₂(Z)) with three dressing functions each
  (φ-type built from E₂-quasimodular structure; ψ-type from ξ₄ = U²+W²−2V²,
  ξ₂ = U+W). Dimensions explicit. The proofs: the h₀/h₁/h₂ slash-orbit vectors
  transform by an explicit unipotent-like cocycle ⟹ quasimodular of bounded
  depth ⟹ E₂-polynomial decomposition.
- Lemma 4.6 (RIGIDITY): no nonzero element of Ann₄(I±,P) is o(1), none of
  Ann₁₂(I±,P) is o(e^{−2π Im τ}) — this is what forces kernel uniqueness AND
  (at d=24) the n₀=2 statement.
- §4.4: the kernels EXPLICITLY: K± = (bases of Props 4.4/4.5 in τ) · Υ±(τ,z) ·
  (bases of Props 4.7/4.8 in z), with denominators Δ(τ)Δ(z)(j(τ)−j(z)) [d=8],
  Δ(τ)Δ(z)²(j(τ)−j(z)) [d=24] — poles ONLY on the SL₂(Z)-orbit of z, simple.
  Residues computed from j′ = −2πi E₄²E₆/Δ. The non-decaying part G±(τ,z):
  coefficients are polynomials in τ, E₂, U, V, W, L, L_S (the λ-logarithms) —
  all in P; G has no j=2 terms.
- **The node-creation mechanism**: the residue functionals vanish except
  φ(T) = 1 — so in the contour construction the ONLY pole crossed when
  continuing F₂ past Re(τ) = 1 is z = T⁻¹τ with residue 1/(2π) (Prop 5.1's
  contour-semicircle argument, Fig 5.2). The recurrences (5.6) then propagate
  the continuation to all of H via Prop 4.2.

## §5 The interpolation proof (L1806–1981+)

- F = F₁ + F₂ with F₁ = e^{πiτr²}, F₂(τ,r) = (1/4)∫ K(τ,it)e^{−πr²t}-type
  Laplace transform along the imaginary axis; convergence: |r| > 0 (d=8),
  |r| > √2 (d=24 — the Leech/norm-2 skip already visible in the CONVERGENCE
  radius); F₂,low/high split at a parameter p (p = 1.01 reused in §6);
  F₂,high entire in r (sin²(πr²/2) compensates would-be poles at r² = −2k).
- Schwartz-seminorm control: uniform on compacta of D via (4.40)–(4.42);
  the four-cusp moderate-growth check via {T⁻¹S, S, TS, I} reduces Theorem
  3.1's hypothesis (3) to cusp asymptotics; (5.10)/(5.11) the O(e^{−2π Im τ})
  bounds give n₀ = 2 at d = 24.

## §5.2–5.4 completion (L1981–2255)

- The four-cusp moderate-growth verification: contour shifts past the ONLY pole
  (z = τ∓1, residues ∓1/(2π)) whose residues exactly CANCEL the e^{πiτr²} term —
  the Gaussian is reabsorbed into the kernel integral (5.12); then the C₁/C₂/C₃
  contour estimates with |Δ(τ)Δ(z)(j(τ)−j(z))| ≫ |e^{2πiτ} − e^{2πiz}|.
  B_τ + B_z = 2 gives (5.9); = 3 gives (5.10); = 5 gives (5.11) ⟹ n₀ = 2 at d=24.
- §5.3 (Thm 1.9): the interpolation map is a BIJECTION (radial Schwartz ↔ four
  sequences in S(N)⁴) — uniqueness from the Lemma 4.6 rigidity; F̃ = F_x F
  (the Fourier-swap symmetry of the solution pair).
- §5.4: the basis functions are integral transforms of the kernel's q-expansion
  coefficients: a_n(r), b_n(r) = ∫₁^∞ α_n(it)/β_n(it) · e^{−πr²t} dt-type
  (valid r² > 2n), with the m₀ = −2 shift at d = 24.

## §6 Positivity and universal optimality (L2256–2587) — THE KEY SECTION

- **Prop 6.1 (the whole ballgame)**: on Re(τ) = 0, F̃(τ,r) ≥ 0 with equality IFF
  r² ∈ 2Z and r² ≥ 2n₀. Lemma 6.2: f(x) = F(iα/π, x) satisfies f(x) ≤ e^{−α|x|²}
  and f̂ ≥ 0, equality exactly on the lattice lengths — BOTH inequalities are the
  same inequality through the functional equation. **Zero-slack structure: the
  certificate touches its constraints EXACTLY on Λ_d's vector lengths** — the
  same touching-zero-never-crossing signature as the framework's photon line.
- Gaussians → all completely monotonic potentials via Bernstein + monotone
  convergence; uniqueness via the even-integral-lattice argument ([12] Lemma 8.2:
  distances ⊂ √(2Z) ⟹ the config generates an even lattice ⟹ density 1 forces
  Λ_d). Cohn-Miller duality [17 §6]: f proves the p-bound ⟺ p̂ − f̂ proves the
  p̂-bound, Λ ↔ Λ* — the LP face of s ↔ 1−s.
- (6.1): F̃(τ,0) = τ·(explicit quasimodular) — special values confirm
  [17, Conj 6.1].
- **The positivity proof is a RIGOROUS COMPUTER CALCULATION** ("We have no
  simple proof of these inequalities"): reduce Prop 6.1 to K̃^(d)(τ,it) > 0
  (+ two truncation inequalities at d=24 with p = 1.01, λ(ip) < 0.49); pass to
  λ-coordinates on the UNIT SQUARE (kernels become rational in x, y, log, and
  elliptic E, K of x, 1−x, y, 1−y); the singularity curves x = y, x = 1−y +
  edges + corners (where three singular curves meet) handled by: interval
  arithmetic away from singularities; Taylor-with-interval-derivative-bounds
  near the diagonals; log-polynomial lower bounds near edges (Sturm); the
  (log y − log x)/(y − x) factorization at corners. AGM-based interval
  algorithms for E and K (§6.4); 5·0.99^{−n} Taylor-tail bounds from
  sign-definite coefficients.
- **Code published** (MIT Libraries hdl 1721.1/141226): Mathematica (~1 week,
  16 cores) AND a Sage version (< 1 HOUR, single core) — a certified-positivity
  methodology directly transplantable as a model for certifying the framework's
  kernel positivity statements.

## §7 Generalizations and open questions (L2588–2666)

- OP 7.1: derivative-order-k interpolation at √(kn) — open for k > 2 ("our
  methods cannot apply without serious modification").
- **The nodes are load-bearing**: "The special nature of the interpolation
  points √2n plays an essential role… the functional equations encode algebraic
  properties of √2n, without which we would be unable to construct the basis."
- **Conj 7.2 + OP 7.3**: for general d ≥ 3 the LP-optimal nodes are conjecturally
  α-independent and interpolation seems to hold NUMERICALLY — but with NO
  algebraic description of the nodes and no closed-form basis. d = 8, 24 are
  special both algebraically (modular structure) and geometrically (the lattices
  exist).
- Lemma 7.4 / Conj 7.5 (proved by Sardari): interpolation FAILS for d = 1 (ℤ)
  and d = 2 (hexagonal) — the node sequences are too sparse (o(N²) distances).
  Density threshold heuristic: interpolation wants ~N²/2 nodes below N.

## THE EXTRACTION (the task's question: does their machinery give
## compact-support-adapted positive bases for the window class?)

**Direct answer: NO — and the obstruction is now precise.** Their bases are
radial SCHWARTZ functions (not window-supported) at the FIXED arithmetic nodes
√(2n); the entire construction runs through the ideal I = (T−I)²R + S(T−I)²R,
i.e. the algebraic structure of the specific node set √(2n) (their own §7
statement). A Weil-LP transplant to log p^m nodes (the framework's named route
I′) is exactly their open frontier: no functional-equation structure is known
at those nodes, and their d ∉ {8,24} numerics show interpolation-without-
algebra is plausible but unproven (Conj 7.2 / OP 7.3).

**What it DOES give the ch14 program:**
1. **The meta-theorem template** (Thm 3.1): functional equations + growth ⟹
   interpolation basis. The transplant question becomes: what plays the role of
   (T−I)² for the multiplicative lattice {m log p}? The framework's answer
   candidate is already in hand: the S-unit orbit structure of the 034c/d trace
   density — the unit-orbit telescope IS an algebraic encoding of the log p^m
   node set (atoms exactly there, weights Λ(p^m) = log p exact). The structural
   rhyme is sharp: in CKMRV ONE nonvanishing residue functional (φ(T) = 1)
   creates all the nodes; in the trace density ONE class of surviving orbits
   (the prime powers, via ΣE_det = 0 telescoping) creates all the atoms.
2. **The certified-positivity methodology** (§6): λ-coordinates, interval
   arithmetic + Taylor-with-interval-derivatives, singularity-curve handling,
   published Sage code (< 1 hr) — the model for upgrading the framework's
   kernel-positivity claims (e.g. a future certified domain statement for the
   Si-ladder density's smooth part) from float-engine grade to proof grade.
3. **The zero-slack signature**: their optimal certificates touch zero exactly
   on the spectrum (lattice lengths) — same architecture as the photon line's
   touching-zero margin and CCM's μ_λ → 0: sharp LP certificates are
   zero-slack at the answer. Reinforces the 032 method point from the LP side:
   the slack carries no information; the STRUCTURE at the touching points does.
4. **n₀ = 2 at d = 24 confirmed in mechanism**: the Leech grid's norm-2 skip is
   a GROWTH-RATE statement (F, F̃ = o(e^{−2π Im τ}), eqs (5.10)/(5.11)) — the
   interpolation-side face of rootlessness, exactly as the chapter's BW₃₂
   rootless story uses it one octave up.

*Read complete 2026-06-10; every substantive section of §2–7 + §7 tail and
references. Task #5 of the close-out queue.*
