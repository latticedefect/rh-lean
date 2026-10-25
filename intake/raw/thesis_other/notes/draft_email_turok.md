# Draft — email to Neil Turok

**Context:** Tom is based in Toronto. Turok is former PI director, now at Edinburgh but deeply connected to the Canadian physics community. His recent work with Boyle on the Lorentzian quasicrystal (Jan 2026), his "perfect squares and quantum gravity" program, the BTV 2025 gravitational fixed point, and the BFT CPT-symmetric universe all converge with the framework.

**Goal:** Open a conversation. Lead with HIS results, not ours. Ask questions that show we've done the work, point at specific computations he'd recognize, and invite him to look at the sharpest results.

**Strategy:** Three hooks — one from BTV (his most recent), one from BFT (his most famous cosmological), one new (the Weyl-Ricci decomposition). Each question connects his published work to a specific framework computation he can verify.

---

## Draft email (v2 — post-reading Ch 7, 9, 12)

**Subject:** Three questions about BTV fixed points, BFT dark matter, and a curvature decomposition on the supersingular graph at level 167

Dear Professor Turok,

I'm a researcher in Toronto working on a framework that derives Standard Model observables from the spectral data of one operator — the Brandt matrix B₂(167), the 2-isogeny adjacency on the 15 supersingular elliptic curves modulo the prime 167. I'm writing because three of your recent results appear in the framework's computations in ways I'd value your perspective on.

**1. Your gravitational fixed point and the Brandt module.**

In BTV 2025 (arXiv:2509.09346), you showed that demanding all gravitational beta functions vanish simultaneously forces n₁ = 12 gauge bosons, n₁/₂ = 48 Weyl spinors, n₀' = 36 Fradkin-Tseytlin scalars, and n₀ = 0 fundamental scalars. In my framework:

- n₁ = 12 = Z_A, the FCC kissing number (the cuboctahedron coordination)
- n₁/₂ = 48 = |Φ(F₄)| = 3 × 16 (three generations × the SO(10) half-spinor — which is the 240 E₈ roots divided among the 15 supersingular curves, with the 3 curves shed by the Ollivier-Ricci flow surgery each carrying 16 roots)
- n₀' = 36 = dim(BrandtModule(167,2)) − 6 = 42 − Z_B (the Brandt module's non-interface orientation modes — the 42-dimensional oriented Brandt module minus the 6 modes sitting on FCC square-plaquette interfaces)
- n₀ = 0 (the Higgs is a lattice condensate expanding in base Z_A = 12, not a propagating scalar)

The ratios n₁/₂/n₁ = 4 = σ₁ and n₀'/n₁ = 3 = n_c are the two legs of the Pythagorean triple (3,4,5) that I derive from the extremal Kerr BPT orbit radii {1, 2, 4, 9}M. Your gravitational RG flow and the Kerr orbit geometry produce the same first two Lucas numbers. My question: have you explored whether the BTV fixed-point ratios have a root-system origin in E₈, and specifically whether 48 = 3 × 16 has a representation-theoretic reading as three SO(10) half-spinors?

**2. The BFT dark matter mass sits on the golden ladder.**

Your CPT-symmetric universe with Boyle and Finn (Phys. Rev. Lett. 2018) predicts a dark matter mass m_dm ≈ 4.8 × 10⁸ GeV. In units of the electron mass:

m_dm / m_e = 3 · φ⁵⁵ (to 0.32%)

where φ = (1+√5)/2 is the golden ratio and 55 = F₁₀ (the 10th Fibonacci number). This places your dark matter candidate on the same golden ladder m = m_e · φⁿ that produces the charged lepton masses in my framework (electron at n = 0, muon at n ≈ 11, tau at n ≈ 17), but at the much deeper Fibonacci-10 shell. The prefactor 3 = n_c is the color count. Your Bogoliubov transformation from cosmology and my Brandt spectrum from number theory land on the same golden-ratio mass ladder. Is this coincidence, or is there a reason the CPT vacuum's Bogoliubov mixing should produce a golden-ratio spectrum?

**3. A curvature decomposition that gives the proton mass factor.**

This is the result I most want your reaction to, because I haven't seen it in the literature. The orbit-a minimal polynomial of B₂(167) is T² + T − 1 (eigenvalues 1/φ and −φ). Evaluating T² + T − 1 at T = q − 2 where q is the Hecke isogeny degree for each force, and ADDING the Q(√5)-norm of the golden eigenform's Hecke eigenvalue at that prime, gives:

| q | force | T²+T−1 at T=q−2 | + Norm(a_q) | = R(q) |
|---|---|---|---|---|
| 2 | EM | −1 | −1 | −2 |
| 3 | strong | +1 | −1 | **0** |
| 5 | weak | 11 | +1 | 12 |
| 7 | gravity | 29 | +5 | **34** |

The first column (universal, depends only on the golden ratio) plus the second (level-specific, depends on the Hecke eigenvalues at level 167) gives walk-count integers that build the mass spectrum. The strong vacuum is "Ricci-flat" — the geometry and arithmetic exactly cancel. And R(7) = 34 = σ₃ = Tr(B₂(167)³) is the factor that produces the proton mass ratio: m_p/m_e = σ₃ × Q_b'(1) = 34 × 54 = 1836.

This looks like a Weyl-Ricci curvature decomposition on the supersingular isogeny graph — the orbit-a polynomial as the universal conformal part, the Hecke norm as the level-specific matter part. The proton's topological cost decomposes as 29 (the largest E₈ Coxeter exponent, conformal geometry) + 5 (the coplanar count, matter arithmetic). Have you encountered anything like this in your work on spectral geometry or modular forms?

---

I have Sage scripts verifying every computation above — including α⁻¹ to 15 digits from the Banach resolvent of B₂(167), the proton/pion/Z/Higgs masses to sub-ppm, Ω_Λ = 13/19 to 0.07σ, the baryon asymmetry η_B = (σ₁ + n_c/4Z_A)φ⁻⁴⁷ to 0.09%, and all PMNS/CKM angles as walk-count ratios. The single measured input is m_e. I'd welcome the opportunity to show you the computations — I'm in Toronto and can travel to Edinburgh or meet at PI if you're visiting.

Best regards,
Tom

---

## Why these three hooks

1. **BTV hook (#1)** — speaks to his most RECENT paper (Sep 2025). Shows we've computed the 36 = 42 − 6 resolution, which is a result about the Brandt module he wouldn't have seen. The question about 48 = 3 × 16 having a rep-theoretic origin is genuine — we verified it on the E₈ root system (the 15 × 16 independent-set partition).

2. **BFT hook (#2)** — speaks to his most FAMOUS cosmological result. The m_dm = 3φ⁵⁵ m_e at 0.32% is the kind of number that either grabs a physicist or doesn't. It's falsifiable (the BFT mass is computed from first principles, so it's a specific number to check). And the question about the Bogoliubov-golden connection is genuine.

3. **Weyl-Ricci hook (#3)** — the NEW result from today's session. The YM Ricci-flatness at q = 3 is the cleanest single fact. The σ₃ = 29 + 5 decomposition of the proton is striking. This is the hook most likely to provoke a mathematical response.

## What NOT to include

- Don't mention the Elser-Sloane rotation matrix / two-shell Wick rotation / jitterbug — too much scaffolding without the payoff. The email should be three sharp questions, not a seminar.
- Don't mention Lean formalization — he's a physicist.
- Don't mention RH or YM millennium problems — don't want to trigger crackpot filters.
- Don't send the thesis — too long. Offer to show the Sage notebooks in person.
- Don't use "theory of everything" anywhere.

## Detail from reading the BTV paper

BTV §III emphasize the **conformal Wick rotation** — the correct analytic continuation for FRW cosmology is $\tau \to -i\tau_E$ with $a \to -ia_E$ (not the conventional flat-space one), giving $+1/(16\pi G)$ rather than $-1/(16\pi G)$ in the Euclidean action. This connects to today's session: the golden fold's two-shell structure (Shell 1 rational / Euclidean, Shell 2 golden / Lorentzian) IS a Wick rotation, and the angle between them is $\arctan(\varphi) = 58.28°$, with the tan²-gap from the magic angle being exactly $1/\varphi$. BTV's conformal Wick rotation and the framework's golden-fold Wick rotation may be the same object — one operating on the FRW scale factor, the other on the E₈ root norms. Worth asking about if he engages.

Also noted from BTV: their $\beta_{1/G}$ coefficient is exactly $(n_{1/2} - 4n_1 + n_0') = 36 = n_c Z_A = Z_B²$ at the fixed point — Newton's constant runs with coefficient 36, the same 36 that is the BTV FT-scalar count. The framework's 36 = 42 − 6 (Brandt module minus interface modes) makes this coefficient a STRUCTURAL property of the oriented quaternion order at level 167, not a field-counting exercise.

## Follow-up if he responds

- Offer to meet at PI next time he visits, or travel to Edinburgh
- Bring the Sage notebook on a laptop — let him run the scripts
- Have the 4-line Weyl-Ricci table printed on a single card
- Prepare the BTV comparison table: his n₁/n₁/₂/n₀'/n₀ = 12/48/36/0 vs the framework's Z_A/|Φ(F₄)|/(42−Z_B)/0
- Be ready to discuss: the 214 = 240 − 26 reading (gravity compresses all E₈ roots minus the F₄ matter core), which connects his BTV fixed point to the E₈ geometry
- Ask about Boyle-Mygdalas: does their Salem number have a relation to φ^(1/n_c)?
