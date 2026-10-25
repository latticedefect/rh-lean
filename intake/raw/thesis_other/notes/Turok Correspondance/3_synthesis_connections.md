# Turok synthesis — the connections (living document)

*Started 2026-09-03. This is where the connections between their programme (Part 1 digest) and ours (Part 2
rows) are written as mechanisms, not as a table — the object, what it does, the number, the tier. Grows as
threads are worked. Anchors marked `[pin: …]` are to be filled with `chapter.md:line` by the locator pass.*

---

## 0. The one sentence

Their programme and ours meet on **one involution read four ways**. Their CPT mirror at the bang, their black
mirror at the horizon, their hidden ghost parity, and their two-sheeted Kähler–Dirac pairing are, on our side,
four faces of the Atkin–Lehner involution `W₁₆₇` and the Krein sign `κ = sign(S)` on one 15×15 integer matrix —
with the arithmetic keeping the faces apart where they must be kept apart (κ is not W; the Galois swap is
neither). Everything else in the correspondence hangs off that.

## 1. The spine — one involution, four faces

**Their objects.** (a) The bang as a spacelike mirror: `e^a_μ(τ) = −e^a_μ(−τ)` (2018 eq. 1), the two-sheeted
scale factor `a = α sn(βη, m)` odd under reflection (2021 eq. 5). (b) The black mirror: the unique
fixed-point-free involutive isometry commuting with all continuous isometries, `(t, σ, θ, φ) → (t, −σ, π−θ,
π+φ)` (2024 B1). (c) Ghost parity: `κK± = ±K±`, and in the O(1,1) host it is charge conjugation `Ω ↔ Υ`
(2026b eqs. 1, 14). (d) KD-Majorana: `Ψ^c = Ψ` pairing a particle on one sheet with its antiparticle on the other
(2025b eq. 7).

**Our object.** `W₁₆₇` on the Brandt module: `W² = I`, `[W, T_q] = 0` for every Hecke operator (Eichler — the
Hecke algebra is commutative; this is the exact algebraic analogue of "commutes with all continuous
isometries"), `15 = 13 + 2` with the odd sector exactly the golden pair `{1/φ, −φ}` (root number −1,
`L(f,1) = 0`), `tr W_p = ` Deuring's count of `𝔽_p`-rational supersingular curves `= (h(−p) + h(−4p))/2`, so
`tr W₁₆₇ = h(ℚ(√−167)) = 11`. `[anchors: 04_substrate/chapter.md:3157–3445 (§4.5.6; convention note 3189–3199; pt 4 at 3255–3287 with the κ-as-Galois clause at 3278; Ward paragraph 3414–3432) · 05_brandt_hamiltonian/chapter.md:1532–1560 (§5.3.7; dim(orbit-a)_p = g(X₀⁺(p)) at 1534–1536, Atkin–Lehner 1970, Ligozat 1977), 2734–2770 (§5.5.7 table; sign-convention note at 2764) · receipts 04_substrate/sage/45_turok_krein_anomaly_tests.sage, 04_substrate/sage/49_atkin_lehner_class_number_and_golden.sage (its header still says "46_" — flag), lean/Framework/Brandt/CrossLevelAtkinLehner.lean]`

**The four faces, with what is theorem and what is reading.**
- *Mirror at the bang* ↔ `W`: the odd sector is the only part of the spectrum that flips; at 167 and 107 it is
  `T² + T − 1`; at the lepton levels there is none. (C for the splits; **I** for "W is the CPT mirror".)
- *Black mirror* ↔ `W`: same involution; their eigenvalue swap across the horizon `λ₊(σ) = λ₋(−σ)` with simple
  zeros has the shape of the Galois swap `1/φ ↔ −φ` across the Krein sign. (**I**.) Their mirror is
  **sub-extremal** by assumption; our cell is **extremal** — see §7.
- *Ghost parity* ↔ `κ = sign(S)`: inertia (8,7), `κ² = I`, `tr κ = 1`, `[U(t), κ] = 0`, the seven negative modes
  carried, `[W, H²] = 0`. **κ ≠ W** (κ is a function of S; W is not). Their `Ω ↔ Υ` has the Galois automorphism
  `√5 → −√5` as its arithmetic face on the golden plane — a relabelling in the rational basis, not κ.
  (C; the thesis's §4.5.6 pt 4 last clause conflates these — Tom's fix.)
- *KD pairing* ↔ the Fricke sign `ε = −W` pairing the newforms: `ε = +1` (twelve wild, matter) and `ε = −1`
  (golden, chirality). (**I**.)

**Correction of emphasis (2026-09-03, after reading Ch12 §12.1.5 whole).** The heading above says "one
involution"; the text below it already says κ ≠ W, and the thesis proves the independence by the two-way table
at 167 (`12_cosmology_gravity/chapter.md:697–709`): `(K+, W+) = 7, (K+, W−) = 1 (1/φ), (K−, W+) = 6,
(K−, W−) = 1 (−φ)`. So there are **two** involutions — `J = sign(S)` (their ghost parity; a function of the
operator) and `W` (Atkin–Lehner; the sheet swap; our CPT-mirror reading) — and the golden pair is the only pair
on which both are nontrivial at once. Faces (a), (b), (d) belong to `W` (and `ε = −W`); face (c) belongs to `J`.
Nothing else in this section changes.

**Mechanism sentence for the letter.** A single involution of the modular curve at level 167 does, on a
finite object, the four jobs their programme assigns to four constructions; the arithmetic separates the
parity that keeps probabilities positive (κ, a function of the operator) from the mirror that swaps the sheets
(W, an isometry of the curve), and the golden pair is where the two meet: the only modes odd under W, and the
only pair straddling κ.

## 2. The gap and the entropy identity — their Ward-identity ask

**Their ask** (2026c §5): another example of a gravitational Ward identity protecting a structural property
of a flat-space theory with no gravity in it.

**Our candidate.** The flat-space theory is the gauge theory on the graph, `L_q = (q+1)I − T_q`, photon at
exactly 0 by the row-sum identity, every other state at or above `(√q − 1)²` by Deligne. The gravitational
identity is Perelman's: `dW/dτ = 2τ∫|Ric + ∇²f − g/2τ|² (4πτ)^{−n/2}e^{−f}dV ≥ 0` — the diffeomorphism-invariant
monotonicity of the Einstein–Hilbert-plus-dilaton action (Perelman's `F` is the string low-energy action; by
Friedan the Ricci flow is the one-loop RG of a sigma model) — with a rate that is itself a perfect square and
no breathers. On the matrix it is Münch's `W(t) = tI(t) + N(t)` on the heat kernel, monotone from all 15
vertices and at 18 primes by **Deligne ⇒ Ramanujan ⇒ Li–Yau (Bauer–Horn–Lin–Lippner–Mangoubi–Yau) ⇒ Münch**,
each link a published theorem; the monotone entropy *is* the convergence of the heat kernel to the Eisenstein
projector `P² = P`, i.e. the statement that the gap stays open along the entire flow — through the surgery
`15 = 12 + 3`, at every Hecke frequency, for all `t`. Two sharpenings: the gap **grows** under surgery
(×1.84 at q = 2, ×1.20 at q = 3), and the non-collapsing certificate has a discrete twin: `T_q ≥ 0` (Eichler)
makes the Ising model ferromagnetic, so Lee–Yang puts every partition-function zero on `|z| = 1` (30/30 at
every `q`). `[anchors: 15_self_energy_synthesis/chapter.md:2172–2229 (§15.10.10c; χ ≥ 0 ⇔ dW/dt ≤ 0 ⇔ Münch at 2211–2214; tiers 2224–2225) · 04_substrate/chapter.md:3888–3891 (§4.6.6: the Deligne ⇒ Ramanujan ⇒ λ₁ > 0 ⇒ Li–Yau ⇒ dW/dt ≤ 0 chain lives HERE, not in §15.10.10c), 4109 ("all 18 primes tested") · receipts 07_mass_spectrum/sage/67_ym_clay_full_chain.sage, 69_connes_ym_mass_gap.sage, 70_yukawa_bridge.sage; experiments/sage/ch04_substrate/236g_munch_W_entropy.sage, 236j_gravity_from_flow.sage, 236_ollivier_ricci_charge_quantum.sage; notebook §5–5b]`

**Why it is gravitational in their sense, without our model.** Perelman's `W` is a gravity action and the
identity is its diffeomorphism invariance at work; the spectral action `Tr f(H/Λ)` of this operator has
Seeley–DeWitt coefficients equal to the walk counts (`a₂ = 20` is EH on the Chamseddine–Connes assignment);
the flow's fixed point is the flat slice. The identity lives in the parent and is invisible from the child,
which is their p. 21 formulation.

**The honest boundary.** Non-perturbative (for all `t`), not a relation among renormalisation constants; and
"the flow is the model's gravity" is a reading the example does not need. This is the item to put in front
of them and ask them to shoot at.

**The second-order thread they might take up.** Their `Z₁ = 1` comes from the cubic vertex being a Gram
determinant. Our operator is Gram-built at three levels (Petersson/monodromy Gram of the module; Hom-lattice
Gram forms whose shell counts are the entries, 225/225; the `E₈` root Gram) and the determinants never vanish
(`167²`). Whether the walk-count cubic `N_{B₃} = 18 = 3·6` has a Gram-determinant form is unchecked — a
computation we can do. `[anchors: 03_background_modular_lattices/chapter.md:185–202 ("the monodromy pairing IS the Gram matrix of the Brandt module") · 05_brandt_hamiltonian/chapter.md:496–508 (§5.2.3, both CM Gram determinants 167²; sage/02_supersingular_j_invariants.sage) · 08_gauge_group_fcc/chapter.md:1022–1032 (§8.3.6, full E₈ Gram {60, 0} × {8, 232}; experiments/sage/ch08_gauge/06_root_sector_gram_eigenvalues.sage) · 16_riemann_hypothesis/sage/68_brandt_theta_degree_form.sage, 69_hom_lattice_packing_bench.sage, 70_poisson_dual_is_fricke.sage (the theta-shell identity; NOT the Ch7 67/69/70) · email v12.8 §1b]`

## 3. The 36 and the field content

**Theirs.** `n'₀ = 36` from three linear conditions on `(n₀, n_{1/2}, n₁, n'₀)` (vacuum energy, a, c), nullspace
ray `(1 : 4 : 0 : 3)` on `(n₁ : n_{1/2} : n₀ : n'₀)`; "why 36 — no conclusive answer"; two numerologies, `48 − 12`
and `6 × 6`; at the fixed point `β_{1/G} ∝ 36`, `G̃* = π/3`, ratio `1 : 4 : 6` "as in N = 4."

**Ours.** The same ray is `(1 : σ₁ : 0 : n_c)` and the same 36 sits in three exact places: `42 − 6` (the
oriented Brandt module `BrandtModule(167,2)` of dimension 42 = 1 + 28 + 13, minus the six `λ = +1` orientation
modes); `Σ(N₊ − N₋) = 11 + 5 + 13 + 7` over the four levels; and `6²`, the BCJ square of the kinematic factor of
the cubic walk count `18 = 3·6`. Their `6 × 6` is our `Z_B²`; their `48 − 12` is our `3 × 16 − 12`. Their
`1 : 4 : 6` is one site, four mutual nearest neighbours, six square plaquettes of the FCC coordination shell —
they see supersymmetry, we see coordination. What we supply is that all four integers of `(12, 48, 36, 0)` are
invariants of one quaternion order at 167; what we do not supply is a principle that makes 36 necessary.
`[anchors: 05_brandt_hamiltonian/chapter.md:2672–2716 (§5.5.6: 42 = 1+28+13 and (6,7); Σω² = 34 = σ₃ at 2716), 2734–2770 (§5.5.7; trace-sequence caveat at 2766) · 12_cosmology_gravity/chapter.md:526–545 (§12.1.4 BTV), 594 (β_{1/G} = (k²/6π)(n_c·Z_A)) · 11_qm_brandt_arithmetic/chapter.md:1682 (N_{B₃} = 18 = n_c Z_B), 1698 (cubic 18 → Z_B² = 36; sage 43_graviton_amplitudes_double_copy.sage) · 04_substrate/sage/45_turok_krein_anomaly_tests.sage · notebook §9b]`

## 4. The dimension-zero field, the fold, the field norm, and n_s

**Theirs.** `Δ₄ = □² + …`, flat `(□φ)²`, harmonic gauge symmetry, unique vacuum, `1/4k³`; coupled to the SM trace
anomaly with `d = −1/36` it gives `R = ¼c_χδχ`, `n_s − 1 = −7α₃/π = −0.042`, `A = 12.9 × 10⁻¹⁰` under two
assumptions (Planck-scale anchoring; `n_s` a constant scaling dimension).

**Ours, kept in two parts.** (i) A theorem about `E₈`: the Elser–Sloane fold `R` (conformal, `RRᵀ = (5+√5)I₄`,
entries the units of ℤ[φ]) puts the 240 roots on two shells `{4, 4φ²}`; the Wick rotation is the Galois map
`√5 → −√5` (`|R̄r|² = σ(|Rr|²)` on all 240 roots); the field norm `|Rr|²·|R̄r|² = 16` exactly on every root.
Neither shell is flat; the Galois-invariant observable is. One named premise, not proved: that the rotated
roots are the dim-0 momentum modes. (ii) A number: `n_s = 27/28 = 0.9643`, `27 = |det B₂(167)|` = the golden
sector's `Σ(3 − λ)²`, `28 = σ₁·b = dim SO(8)`, against Planck `0.9649 ± 0.0042` and their `0.958`. Their 7 is
`β₀(n_f = 6) = 11 − 4`; ours is `b = 7 = 11 − 4` (the harmonic cap minus the four blocked) — the same integer
in two formulas, `7α₃/π` vs `1/28`. Not derived as the same thing; noted as a place to look.
`[anchors: 04_substrate/chapter.md:2179–2192 (R), 2335 (RRᵀ = (5+√5)I₄), 2436 ("cross-shell fraction is EXACTLY n_c/b = 3/7", [theorem]), 2647 (Shell 2 row), 2911–2916 (R(q) table −2, 0, 12, 34; 26_weyl_ricci_curvature_decomposition.sage), 2327–2340 (Moxness block; 56_moxness_fold_vs_elser_sloane_R.sage), 3351–3395 (§4.5.6 pt 5 flattening and the dim-0 label; scripts 51/52/53 cited at 3360, 3372, 3378) · 12_cosmology_gravity/chapter.md:551–556 (n_s = 27/28 sits INSIDE §12.1.4, tier [identification] at 556 — not §12.5.1, which is dark matter) · 09_strong_yangmills_qed_precision/chapter.md:378 (l_max = 11), 412–413 (β₀ = 11 − 4 = 7 = b; [theorem] at 407) · receipts 04_substrate/sage/46_perfect_square_H2_dim0_scalar.sage, 51_rotation_wick_flatten.sage, 52_rotation_wick_verify.sage, 53_dim0_galois_invariant_observable.sage; 12_cosmology_gravity/sage/22_turok_dim0_ns_and_golay.sage; turok_send/attachment_2]`

## 5. The bang as a free boundary ↔ the gap ↔ the Hecke horizon

**Theirs.** `Kⁱ_j μ_t → 0` at a spacelike singularity: conformally regular data pass, Kasner/BKL fail; the
constraint reaches only boundaries at finite geodesic distance — the past is constrained, the future is not
(the second law); black-hole interiors fail, the black mirror passes.

**Ours.** The Ramanujan gap plays the excluding role: with `Δ(q) = (√q − 1)² > 0` at every frequency the
dynamics cannot reach a BKL regime (a reading of the parallel; the gap itself is Deligne's theorem). The
"finite distance" structure has a discrete echo in the Hecke profile: reading `Δ(q)` as a redshift,
`g₀₀ = 1 − Δ(q)/Δ(13)` is Schwarzschild with electromagnetism at `r ≈ 40 r_s`, the strong force at 13, gravity at
2.5, and `q = 13` the horizon; the mean Ollivier curvature changes sign once, at `q = 7`, across every prime
`q ≤ 167`, and the last negatively curved edge disappears at `q = 13`. The arrow of time on the graph is the
Münch monotonicity — a corollary of the Weil conjectures. `[anchors: 04_substrate/chapter.md:3234–3242 (§4.5.6 pt 2), 4395–4445 (§4.6.9: g₀₀(q) = 1 − Δ(q)/Δ(q_H) at 4424, profile table with Krein-index column 4432–4438, tr W_p = {3,2,6,11,5,13,7} at 4482–4489; 49_atkin_lehner_class_number_and_golden.sage) · 11_qm_brandt_arithmetic/chapter.md:1144–1159 (§11.6.7 per-force means; 07_ollivier_ricci_optimal_transport.sage, 08_ollivier_ricci_four_forces.sage), 1266 (last negative edge at q = 13 = N₊), 1400–1409 (§11.6.8b; q_max = 13; 15_horizon_from_hecke_depth.sage)]`

## 6. Their Krein space and ours

**Theirs.** Spectral condition kept, Hilbert space dropped; `W̃ = θ(p⁰)δ₁'(p²)`; Born rule `tr A†A`; positivity
from weak ghost symmetry; the O(1,1) host with `SO⁺(1,1)` = shift symmetry and `K₄ ∋` charge conjugation = κ;
the growing mode `(1 + 2i|p|t)`; the squeezing Bogoliubov map `R_t`.

**Ours.** Two inner products on the same 15 modes: the positive Brandt weight form `D = diag(w_i)` (the
Petersson Gram matrix), and the indefinite energy form `⟨x, Sy⟩` of inertia (8,7) — a Pontryagin space `Π₇`
with fundamental symmetry `J = sign(S)`; `U(t) = e^{−iSt}` is unitary for both; `[U, J] = 0` so the ghost sector
is a superselection sector never excited from physical data; the probability spine (Markov, Born, OS-3) all from
the row sum. Their "one coupling" appears as `[T_q, T_{q'}] = 0`: every structure is a function of one operator.
`[anchors: 11_qm_brandt_arithmetic/chapter.md:140–152 (§11.2.4, [theorem]; sage/21_probability_spine_ward.sage), 283–286 (§11.2.5: (8,7), Π₇; 22_generalized_krein_hilbert_space.sage), 310–313 ([U(t), J] = 0 exactly), 342 (ghost probability ~10⁻³⁰; 23_ghost_decoupling_superselection.sage) · 11_qm_brandt_arithmetic/turok_convergence_synthesis.md §1–3]`

## 7. The mirror at extremality — the difference to raise

Their black mirror assumes `m > m_extr` (two real roots, `r₋ < r₊`) and never reaches the Cauchy horizon
(`r ∈ [r₊, r_c]`). Our cell is the extremal equal-spin Myers–Perry hole in `d = 8` (`T_H = 0`, `a = M`, the
golden extremality ratio `r₊/a = 1/√5`), and it is the extremality that brings in the BPS attractor
(FKS/Moore): near-horizon moduli fixed by charges, arithmetic, `N(D) = h(D)`. The question to ask: what does
the black-mirror construction become at extremality, where their two roots coincide and our cell lives?
`[anchors: 04_substrate/chapter.md:116–302 (§4.1.2–4.1.3), 519 (U(1)³ → U(3) ⊂ SU(4)), 584 (r₊/a = 1/√(d−3) = 1/√5), 1183–1400 (§4.1.9; Moore N(D) = h(D) at 1304 and 1349) — the register sentence quoted in turok_send/README.md ("we do not claim … nature must be this crystal") was NOT found verbatim by grep; cite the section, not the sentence · Black Mirrors 2412.09558 App. A (m > m_extr; r ∈ [r₊, r_c])]`

## 8. The cell, in one paragraph (the backward step, bounded)

Eight-dimensional Myers–Perry with three equal spins because `r₊/a = 1/√(d−3)` is golden only at `d = 8`;
extremal so `T_H = 0`; equal spins enhance `U(1)³ → U(3)` (Gibbons–Lü–Page–Pope; Emparan–Reall), read as
colour and the photon; the bound orbits as elliptic curves and the ergosphere's non-commuting angular momentum
as "supersingular" (a quaternion order); hence the arithmetic of the cell's orbits is the supersingular isogeny
graph, and the matrix is `B₂(167)`. Why 167: the golden tower `23 → 67 → 107 → 167` with dimensions `3, 6, 10,
15 = dim so(6) = dim su(4)`, the cell's isometry, and six arithmetic conditions that fail at 163 — a controlled
comparison, not an enumerative proof. Stop there. `[anchors: 04_substrate/chapter.md:116–302, 519, 584, 1183–1400 (as §7) · 05_brandt_hamiltonian/chapter.md:558–727 (§5.2.4), 2029–2064 (§5.4.3 "we do NOT claim" scope), 2078–2174 (§5.4.4b golden cascade)]`

## 9. Open connections to work (leads, not claims)

1. The Gram form of the cubic walk count `N_{B₃} = 18` (their `Z₁ = 1` mechanism) — a computation.
2. Their `n_s − 1 = −7α₃/π` vs our `1/28`: is the 7 the same object (β₀ at six flavours ↔ b = 11 − 4)?
3. The black mirror at extremality (§7).
4. Their `T_g < 0` for our kind of universe vs our Lee–Yang circle and `Z(τ) > 0` — is there a statement?
5. Their Galileon question for `Z₁ = 1` vs our Euler–Noether identity at every Hecke transition.
6. Their free-boundary condition's null form on the mirror surface vs `[W, H²] = 0`.
7. The KD `U(2,2)` with `Λ = diag(1,1,−1,−1)` (signature (2,2)) vs our (8,7) and the core's (6,6).

## 10. Questions to put to them (draft)

- Is the `(κ, W)` pair on `Π₇`, with `[W, H²] = 0`, a finite model of what hidden ghost parity needs — and if
  not, what is missing?
- Does the Perelman–Münch identity, as stated in §2, count as an example of your §5 sentence, given that it is
  non-perturbative rather than a Z-factor relation?
- What becomes of the black mirror at extremality?

---

## 11. Locator flags (2026-09-03, read-only pass) — things the record says differently from where we said them

- `n_s = 27/28` lives in Ch12 **§12.1.4** (lines 551–556, tier [identification]), not §12.5.1 (dark matter). Part 2 Q9 corrected.
- The `Deligne ⇒ Ramanujan ⇒ Li–Yau ⇒ Münch` chain sentence is in Ch4 §4.6.6 (3888–3891); §15.10.10c carries the `χ ≥ 0 ⇔ dW/dt ≤ 0 ⇔ Münch` equivalence (2211–2214) with the Ch7 scripts 67/69/70.
- `g(X₀⁺(p))` / Ligozat is in Ch5 §5.3.7 (1534–1536), not §12.4.1b; §12.4.1b carries the 24 bits and the Golay code.
- `β* = 9.97` (strong Banach fixed point) is not in Ch9 prose; it exists as a comment in `lean/Framework/YangMills/StrongResolventContraction.lean:109` citing receipt 240. Cite it as a receipt, not a chapter.
- The §4.1.9 register sentence quoted in `turok_send/README.md` was not found verbatim; cite §4.1.9, quote nothing.
- `04_substrate/sage/49_atkin_lehner_class_number_and_golden.sage` has a docstring header reading "46_…" (filename/header mismatch) — for Tom.
- Two unrelated `67/69/70` triples exist (Ch7 Münch/Connes; Ch16 theta-shell); always cite by full path.

---

## 12. Going and seeing — finds of 2026-09-03 (evening)

### 12.1 Their cosmological scale factor is an elliptic curve; at the flat universe it is our j = 1728 vertex

**Theirs.** The two-sheeted universe (2109.06204 eqs. 5–7): `a(η) = α sn(βη, m)` with the Jacobi parameter `m`
a root of `(1 + m)²/m = x`, `x ≡ (3κ)²/(λr)`. A Jacobi sn with parameter m is the elliptic curve
`y² = (1 − x²)(1 − m x²)`, `j = 256(1 − m + m²)³/(m²(1 − m)²)`. Their flat limit is `x → 0` (2021 below eq. 7);
their Einstein static universe is `r = r_s = 9κ²/4λ`, i.e. `x = 4` (2201.07279); the flat-limit instanton is
`b(t) = (r/λ)^{1/4}e^{−iπ/4} sn(2K(½)e^{iπ/4}t, −1)` and the entropy coefficients are `C = 8K(½)/√3 ≈ 8.56`,
`D = 2^{1/4}Γ(¼)²/(3^{3/4}π) ≈ 2.18` (2201.07279 eq. 5, fn 26).

**Computed** (`notebooks/02_two_sheeted_modulus_j_invariants.sage`, exact in QQbar; supersingular list by the
thesis receipt's own `is_supersingular` test over `F_{167²}`, 15 curves, 11 rational = `tr W₁₆₇ = h(−167)`):

| `x = (3κ)²/(λr)` | `m` | `j(m)` | `j mod 167` | supersingular at 167? |
|---|---|---|---|---|
| 0 (flat) | −1 | **1728** (CM by ℤ[i], lemniscatic) | 58 | **yes** |
| 1 | `e^{±2πi/3}` | 2048/3 | 126 | no |
| 2 | `±i` | 128 | 128 | no |
| 3 | `e^{±iπ/3}` | **0** (CM by ℤ[ω]) | 0 | **yes** |
| 4 (ESU) | 1 (double root) | degenerate | — | — |
| 5 | `φ^{±2}` (golden modulus) | 2048 | 44 | no |
| 9 | `(7 ± 3√5)/2` | 55296/5 | 104 | no |
| 16 | `7 ± 4√3` | 140608/3 | 165 | no |

Also `K(−1) = Γ(¼)²/(4√(2π))` and `K(½) = Γ(¼)²/(4√π)` to 25 digits: **their constants C and D are the periods
of the lemniscatic curve, j = 1728.**

**What this says, at tier.** (T) The flat two-sheeted universe's scale factor is the lemniscatic elliptic
function; the curve is `j = 1728`, CM by ℤ[i]; it reduces to a supersingular curve at `p` exactly when
`p ≡ 3 mod 4` (Deuring). The `x = 3` universe's curve is `j = 0`, CM by ℤ[ω], supersingular exactly when
`p ≡ 2 mod 3`. Both at once iff `p ≡ 11 mod 12` — **the residue class the thesis already singles out** (both
enhanced-automorphism curves supersingular; the Dirac-active classes in the α resolvent scan; §5.4, email §9).
(C) On `B₂(167)` those two curves are the two chiral vertices `{0, 11}` — `w = 2` and `w = 3`, the only
asymmetric entries `B[0,1] = 2 ≠ 1`, `B[11,2] = 3 ≠ 1` — the vertices the Ricci flow sheds from the 12-core
(`15 = 12 + 3`, shed `{0, 11, 12}`, §4.6.6) and the ones carrying the Wilson–Dirac kinetic term and `Cl(1,3)`
(§10.3.3); the `j = 1728` Gram form has the four minimal vectors `±1, ±i` the thesis reads as Bekenstein's
`1/4` (§5.2.3, §12.4.1). (I) The reading: **their flat universe lives on our Gaussian vertex.** The honest
negatives, recorded: the golden modulus at `x = 5` gives `j = 2048 → 44`, *not* supersingular; nothing at
`x = 1, 2, 9, 16` is. The thesis contains no lemniscatic or Jacobi-function material at all (grep 2026-09-03), so
this is a new thread, not a restatement.

**Why it might matter to them.** Their programme's two most basic objects — the flat radiation-plus-Λ
universe and its gravitational entropy — are, arithmetically, the lemniscatic curve and its period. The cell
the thesis puts at the centre of its matter sector is that curve reduced mod 167. If the identification "the
cosmological modulus m is the modulus of a cell" means anything, it predicts that the special cosmologies are
the CM points, and the CM points that survive reduction at the vacuum prime are exactly the two the thesis has
been calling the chiral vertices. That is a sentence for the letter, marked as a reading.

### 12.2 Their conformal Wick rotation is the shape of the golden fold

**Theirs.** In cosmology the correct Euclidean continuation rotates the conformal factor, not only time:
`n = −iN` *and* `a = ib` (2201.07279 §"Two Euclidean continuations"), `τ → −iτ_E` *and* `a → −ia_E`
(2509.09346 §III); it flips the sign of the Euclidean EH term to `+1/16πG`, and a single ordinary Wick
rotation "may preclude one from describing a realistic cosmology."

**Ours.** "The golden fold IS the Wick rotation of the E₈ lattice" (Ch5 §5.3.6 line 1101; Ch4 §4.5.2c
"This IS the Wick rotation", 2666–2690; §5.5.10 line 2991 for the spectral triple): the fold is a *conformal*
map (`RRᵀ = (5+√5)I₄`), the rotation between the Euclidean shell (norm 4) and the Lorentzian shell (norm 4φ²)
is the Galois conjugation `√5 → −√5`, the Wick angle is `arctan φ = 58.28°` (Sage 22_wick_rotation_bpt_connection,
23_wick_vs_magic_angle_frustration), and the quark masses are the transition partition function at
framework-valued *complex* times (Ch7 §7.7.1h). In both programmes the Wick rotation acts on a scale (their
conformal factor; our shell norm), and in both the sign it produces is what makes the gravitational action come
out positive. (I) for the correspondence; the fold facts are C/T.

### 12.3 Their torus and ours

Their scale factor is a meromorphic function on a torus (real period = the expansion, imaginary period = the
temperature, 2210.01142 Fig. 1); their entropy is a period integral on a genus-one curve
`w² = (z² − z₋²)(z² − z₊²)` with `z₊z₋ = 1` (2201.07279 eq. 4), branch points on the unit circle. Ours: the
cuspidal Brandt module is the character group of the **Néron torus** of `J₀(167)` at 167 (Ribet; Ch3 §3.3.4,
[theorem]), and the Ramanujan circle `|u| = 1/√q` on which every cuspidal Ihara factor `1 − λu + qu²` has its
reciprocal-pair roots is read as that torus in `ℂ*` ([identification], §3.3.4). Same shape — a torus whose one
circle carries the physical spectrum and whose periods are the thermodynamics — reached from opposite ends.
Lead, not claim.

### 12.4 A fourth factor of 2

Ch12 §12.1.3 gives three published routes to the factor of 2 in the depth doubling `107 → 214` (AHO rapidity
doubling; Witten's `c = 24`; Moore's attractor RCFT). Their thermodynamic paper adds a fourth of gravitational
origin: `T_g/T_λ → 2` as matter → 0, "topological: as long as either μ̃ or r̃ are positive, the Euclidean
solution has topology S³ × S¹; it only converts to S⁴ when [they] are strictly zero" (2210.01142 fn 29). Their
black mirror has the same 2 as "charge without charge": total two-sided charge `2Q`, mass `2M`. Record as a
candidate route, [identification].

### 12.5 The same 7 in n_s

Their `n_s − 1 = −7α₃(M_P)/π = −0.042`, the 7 being `β₀ = 11 − (2/3)·6` for six-flavour QCD (2302.00344 eq. 15);
ours `1 − n_s = 1/28 = 1/(σ₁·b)`, the 7 being `b = β₀ = 11 − 4` (Ch9 §9.2.4 lines 412–413, [theorem] for the
cap). Planck's no-running fit `0.9649 ± 0.0042`: ours 0.15σ, theirs 1.7σ; against Planck's with-running fit
`0.9587 ± 0.0056` theirs is central. Equal formulas would need `α₃/π = 1/196`, i.e. `α₃ = 0.0160`, which is
above the Planck scale on the SM running. Not the same formula; the same integer; recorded, not built on.

### 12.6 The j-invariant of their universe is a rational function of one cosmological number

**Derived (elementary; `notebooks/03_cm_cosmologies_at_167.sage`, Gröbner check = 0).** With their modulus
equation `(1 + m)²/m = x`, `x ≡ (3κ)²/(λr)`, one has `1 − m + m² = (x − 3)m` and `(1 − m)² = (x − 4)m`, so the
j-invariant of the two-sheeted scale-factor curve `y² = (1 − x²)(1 − m x²)` is

`j(x) = 256 (x − 3)³ / (x − 4)`.

The pole `x = 4` is exactly their Einstein-static boundary `r = r_s = 9κ²/4λ` (where the instanton's branch points
annihilate and `S_g = 0`); `j = 0` at `x = 3`; `j = 1728` at `x = 0` (flat) and at `x = 9/2` (a double root); the
three cosmological parameters with a given j always sum to 9. **[T]** for the identity.

**The class-number-one CM cosmologies, exact** (receipt: `03_…sage`; supersingularity by the thesis receipt's
`is_supersingular` loop over `F_{167²}`; vertex weights from `BrandtModule(167).hecke_matrix(2)` via
`B_ij w_j = B_ji w_i`, giving `w = (2, 1, …, 1, 3, 1, 1, 1)` — vertex 0 is `j = 1728`, vertex 11 is `j = 0`):

| `D` | `j_D` | `j_D mod 167` | supersingular at 167 | `(D/167)` | rational `x` with `j(x) = j_D` |
|---|---|---|---|---|---|
| −3 | 0 | 0 | yes (vertex 11, `w = 3`) | −1 | **3** |
| −4 | 1728 | 58 | yes (vertex 0, `w = 2`) | −1 | **0** (flat), 9/2 |
| −7 | −3375 | 132 | yes | −1 | **63/16** |
| −8 | 8000 | 151 | yes | −1 | **8** |
| −11 | −32768 | 131 | yes | −1 | (irrational, 3.99237) |
| −12 | 54000 | 59 | yes | −1 | −12 (unphysical) |
| −16 | 287496 | 89 | yes | −1 | **36** |
| −19 | −884736 | 30 | yes | −1 | (irrational, 3.99971) |
| −27 | −12288000 | 27 | yes | −1 | (irrational, 3.99998) |
| −28 | 16581375 | 112 | yes | −1 | −252 (unphysical) |
| −43 | −884736000 | 107 | **no** | +1 | (≈ 4, at the pole) |
| −67 | −147197952000 | 121 | **no** | +1 | (≈ 4) |
| −163 | −262537412640768000 | 60 | **no** | +1 | (≈ 4) |

**What is exact here.** (T) Every class-number-one CM curve with `(D/167) = −1` reduces to one of the 15
supersingular vertices at 167, and the three Heegner giants `D = −43, −67, −163` do not — 167 splits in those
fields. (T) The map `x ↦ j(x)` above. (C) The table. The two curves at rational `x ≤ 4` with the smallest `|j|` —
the flat universe and `x = 3` — are the two chiral vertices `{0, 11}` of `B₂(167)` (the cells with extra
automorphisms, both supersingular because `167 ≡ 11 mod 12`, shed by the Ricci flow, carrying the Wilson–Dirac
term). **(I)** Any reading of "their special cosmologies are our CM cells" — including the appearance of `63/16`
at `D = −7` and `36` at `D = −16` — is a reading, and the README's anti-vocabulary-density rule applies: these
integers are recorded, not built on.

**For the letter, one sentence.** The elliptic curve that is your two-sheeted universe has
`j = 256(x − 3)³/(x − 4)` in your own parameter `x = (3κ)²/(λr)`; at the flat universe it is the lemniscatic
curve, whose periods are your constants `C` and `D`, and whose reduction modulo 167 is one of the two special
vertices of the operator I sent — the one with the Gaussian automorphisms.

---

## 13. Locator maps folded in (read-only Sonnet passes, 2026-09-03)

**STATUS OF THIS SECTION (Tom, 2026-09-03: "you might be cherry picking from the thesis").** Everything in
§13.1–13.3 is a *locator* result: single lines found by grep, and "NOT FOUND" lists that are grep-absences with
the terms listed. None of it is a reading. It is a map of *which sections to read whole*, not a source for the
letter. Rules that apply: (i) no sentence in `4_writeup_for_turok.md` may cite a §13 anchor that has not been
read whole in its section; (ii) no "the thesis does not contain X" statement goes to Turok on the strength of a
grep — it is stated only after the candidate sections are read; (iii) the "reading of the three maps together"
at the end of §13.3 is a synthesis from tidbits and is a hypothesis to test against the whole sections, not a
finding. Sections the letter stands on, to be read whole, one per pass, in this order (Ch4 §4.5.6 is already
read whole, 2026-09-03):
1. Ch12 §12.1.3–12.1.7 (levels, Krein split, BTV integers, dim-0 scalars) — Q6, Q7, Q9;
2. Ch12 §12.4.1–12.4.1c (Bekenstein, tower entropy, Golay) — Q10;
3. Ch12 §12.5.1 (BFT, n_s, dark matter) — Q3, Q9;
4. Ch11 §11.6 (Ricci flow, Ward identity is time, Krein signature) — Q11, Q12;
5. Ch11 §11.1.x around lines 270–330 (Pais–Uhlenbeck, Π₇, ghost decoupling) — Q12–Q14;
6. Ch4 §4.5.1–4.5.4 (Elser–Sloane, Boyle–Mygdalas) — Q16;
7. Ch5 §5.5.5–5.5.7 and Ch9 §9.1.2 (Hecke horizon, four-force table) — Q5;
8. Ch4 §4.6.6–4.6.9 (Münch entropy, second law) — Q10, Q11.
Each read produces a "read whole" line under the section it feeds, with what the section actually says, and
overwrites nothing above (additive).

### 13.1 Cosmology / entropy / thermodynamics (Q3, Q4–Q5, Q9, Q10)

**Where ours lives (anchors).**
- n_s: `12_cosmology_gravity/chapter.md:1691–1705` (§12.5.1, "n_s = 1 − 1/28 = 27/28 = 0.9643 vs Planck 0.9649 ± 0.0042
  (0.14σ)", **[computation]**, `12_cosmology_gravity/sage/22_turok_dim0_ns_and_golay.sage`, Lean `SpectralIndex.lean`)
  and `:549–556` (§12.1.4, "the n'₀ four-derivative Fradkin–Tseytlin scalars ARE Turok's dimension-zero (□φ)²
  scalar", **[identification]**). Both places; Part 2 Q9 cites both.
- The flattening theorem: `turok_convergence_synthesis.md:196–229`; `04_substrate/chapter.md:3316–3330` ("the bare
  arithmetic is not scale-invariant by itself"), Sage 46/47/51–53.
- Energy budget: `12_cosmology_gravity/chapter.md:1179–1206` ("Dark energy IS the zero-entropy sector";
  `{247, 96, 18}/361`; `sage/entropy_energy_budget.sage`); `:1043` Ω_Λ = 13/19 (Lean `CosmologicalConstant.lean`).
- Tower entropy and Golay: `:1397–1420` ("S_tower = Σ_p N₋(p) ln 2 = 24 ln 2 = 24 bits = dim(Leech)"), `:1423–1438`
  (the [24, 12, 8] code), Sage 22.
- Bekenstein: `:1216–1222` (1/4 = 1/σ₁; Lean `BekensteinAtVacuum.lean`; `211_bekenstein_quarter_from_sigma1.sage`).
- The second law on the graph: `04_substrate/chapter.md:3890–3899` (Münch W monotone; chain sentence),
  `:4108–4119` ("W-monotonicity is universal — the second law holds at every prime"; `238d_W_entropy_cascade.sage`).
- Néron torus / Ramanujan circle: `03_background_modular_lattices/chapter.md:229–236`.
- Lee–Yang as Hawking–Page: `03_background_modular_lattices/chapter.md:753–760` (Maloney–Witten context) — a
  second place the thesis already speaks their thermodynamic language.
- Dark matter (Q3): `12_cosmology_gravity/chapter.md:1727–1780` — BFT summary; `m_dm/m_e = 3φ⁵⁵` (0.32%,
  `experiments/sage/ch12_cosmology/boyle_turok_integration_tests.sage`) **[computation]**; "the BFT Z₂ IS the
  Atkin–Lehner eigenvalue" **[identification]**; Σm_ν = 0.058 eV.
- Free boundary / Kasner: only `04_substrate/chapter.md:3234–3246` (§4.5.6 pt 2). The framework's own BKL
  reading (`12_cosmology_gravity/chapter.md:753–785`: "the BKL chaos is the S₁₂ Galois group … algebraically
  determined, not stochastic") is adjacent, not the same claim.

**A tension the locator flagged, not yet remarked on in either chapter:** Ch13 predicts a tensor-to-scalar
ratio `r = 25/729 = 0.034` (`13_engagements_open_conclusions/chapter.md:4049`) while Ch12 §12.5.1 quotes BFT's
"no primordial tensor perturbations" as an overlap. The README already rules Ch13 out of the letter and says
"leave tensors out entirely"; the juxtaposition is for Tom.

**Their objects with NO counterpart in the thesis (grep-exhaustive; the growth edges).** Negative gravitational
temperature; the de Sitter temperature `H/2π` and `24π²/λ`; the imaginary-time periodicity / Gibbons–Hawking
method; the scale factor as a Jacobi elliptic function on a torus (now opened in §12.1, §12.6 — new ground);
the `S³ × S¹` vs `S⁴` topology and `T_g/T_λ → 2`; the conformal + Wick rotation `a = ib` as such; the tetrad
parity `e(τ) = −e(−τ)`, `a(−τ) = −a(τ)`; Neumann/Dirichlet reflecting conditions at the bang; the Bogoliubov
half-angle and the η-vacua; Hartle–Hawking vs free-boundary (only one unrelated H–H citation, Ch13:1617);
Penrose's Weyl curvature hypothesis; Newman / Tod isotropic singularities; "entropy favours flat, homogeneous,
isotropic, small positive Λ" as a statement; "perturbations lower the entropy". Each is a place ours can grow
toward theirs — and each is a place where their programme supplies a mechanism the thesis states only as a
reading (Ch4 §4.5.6 "What the convergence adds").

### 13.2 Boyle–Mygdalas spacetime quasicrystals (Q16)

**Where ours lives (anchors).**
- The Elser–Sloane fold itself: `04_substrate/chapter.md:2115–2154` (§4.5.1, `ℝ⁸ = H₄ ⊕ φH₄`; the second 600-cell
  is the Galois image `m ↦ 7m mod 30`), `:2229–2249` (§4.5.2b, the rotation entries are the units of ℤ[φ] —
  **[computation]**, `04_substrate/sage/31_elser_sloane_rotation_derivation.sage`), `:2264–2266` (Coxeter 1940:
  `h = 30` shared, `{1,11,19,29} ⊂ {1,7,11,13,17,19,23,29}` **[T]**), `:2286` (the inflation pair `{φ², 1/φ}`).
- Cross-check receipt against a published fold: `04_substrate/sage/56_moxness_fold_vs_elser_sloane_R.sage`
  (`_out/56_….json`): R conformal with `RRᵀ = (5+√5)I`, root shells `{4, 6+2√5}` (120 + 120), Galois of the
  R-shells = the Moxness shells, field norm 16 for both. **[C]**
- Boyle–Mygdalas engaged directly: `04_substrate/chapter.md:3038–3057` (§4.5.4 "the Lorentzian extension";
  `II₉,₁ = E₈ ⊕ II₁,₁`; "λ₀ ≈ 1.176, a Salem number of degree 10, the Perron eigenvalue of the E₁₀ Coxeter
  element" **[T]**; "λ₀ matches φ^{1/3} = 1.17399 to 0.20%" **[C, a near-miss reading — keep out of the letter]**),
  `:3065–3071` (the volume seesaw at n = 6 **[I]**), `:3127`; `14_number_theory/chapter.md:1062–1064` (ℝ₊^× broken
  to `λ₀^ℤ` **[I]**); `03_background_modular_lattices/chapter.md:363–374` (plain cut-and-project), `:433–435`
  (Dechant's four-plane factorisation of the E₈ Coxeter versor).
- Bib: `bibliography/refs.bib:1225–1236` (`boyle2026`).

**Their objects with NO counterpart in the thesis (grep-exhaustive).** Symmetric cut-and-project as such;
weighting schemes vs windows; the *self-dual* quasicrystal (Gaussian weighting, Fourier-invariant); global scale
invariance and the power-law weight; LIDS by name; the general families `I_{s,1}`, `II_{s,1}` (only `II₉,₁`
appears); Vinberg's root tables; the Coxeter element as discrete boost ⊕ irrational rotations on a
Newman–Penrose null frame; "no tiling / no preferred window" in the Lorentzian case; the four inequivalent
`ℝ^{3,1} ⊕ ℝ^{6,0}` splittings of `II₉,₁`; Moore's irrational slice of `T^{9,1}`; the name "Lehmer" (zero true
hits); the Coxeter-polynomial splitting-field statement of inflation factors in general (the thesis proves the
golden case only); Ammann–Beenker and the silver ratio; the Li–Boyle QEC Penrose tiling; conformal
quasicrystals / holographic foliations (note files only, never cited in a chapter). The fold pairing
`ρ₁ = R₄R₈, ρ₂ = R₃R₅, ρ₃ = R₂R₆, ρ₄ = R₁R₇` is not spelled out anywhere in the thesis (Dechant is cited instead).

**The dimension count is the real difference (Tom, 2026-09-03: "we are a little different, we are in higher
dimensions").** Boyle–Mygdalas: `II₉,₁` (ten Lorentzian dimensions) cut to a `(3+1)`-dimensional quasicrystal,
E₈ folded to H₄ as one ingredient. Ours: the eight Euclidean dimensions are the physics (the d = 8 extremal
cell with three equal spins, Ch4 §4.1), and `ℝ⁸ = H₄ ⊕ φH₄` is read as parallel space plus acceptance window,
with the Galois swap of the two 600-cells as the Wick rotation (`turok_send/attachment_2`, field norm 16). The
common ground is the E₈ → H₄ fold and `h = 30`; the difference is where the physics lives. Since
`II₉,₁ = E₈ ⊕ II₁,₁`, our lattice is the Euclidean summand of theirs — their four inequivalent `ℝ^{3,1} ⊕ ℝ^{6,0}`
splittings are a question to put to them about *which* E₈ they keep. **Notebook 04** (`notebooks/`) checks
their fold pairing against our R and derives their Lehmer number from the E₁₀ Coxeter element on our own receipts.

### 13.3 Four-derivative theory, Krein space, ghost parity, the mirror, the free boundary (Q1–Q2, Q11–Q15, Q3/Q5)

**Where ours lives (anchors).**
- The ask (Q11): `Refs/_inbox/2608.12210_READ.md:47–63` (their §5 sentence and the "we find it fascinating"
  sentence verbatim; the `Z_σ = Z₁ = Z₂` restatements), `:30–33` (Galileon, cubic vertex a Gram determinant,
  `Z₁ = 1`), `:165–169` (Galileon as the reason left open), `:234–236` (the Ward identity holds at three loops in
  exact arithmetic once (6.12) is corrected — our audit, **[C]**, `2608.12210_audit.py`);
  `04_substrate/chapter.md:3414–3417` (the perfect-square anchor, `46_perfect_square_H2_dim0_scalar.sage`);
  `11_qm_brandt_arithmetic/chapter.md:1632–1636` (Stelle gravity on a Krein space, coupling fixed by the double
  copy — **[I]**).
- **Gap the locator confirmed (was in the READ note as "checkable and unchecked"):** whether the framework's own
  walk-count cubic has a Gram-determinant form has never been computed. That is a notebook, not a sentence.
- Krein / ghost parity (Q12–Q14): `11_qm_brandt_arithmetic/chapter.md:275–277` (Pais–Uhlenbeck ⇒ Krein), `:286`
  (`(ℂ¹⁵, [·,·])` is `Π₇`, `22_generalized_krein_hilbert_space.sage`), `:326–329` (ghost decoupling is a theorem of
  the `Π₇` structure, `23_ghost_decoupling_superselection.sage`); `09_…/chapter.md:1684–1687` (14 cuspidal modes
  split 7 + 7 under the Krein sign); `04_substrate/chapter.md:3284–3286`; `Refs/_inbox/2607.00096_READ.md:17–22,
  33–35, 45–50, 60–63` (their κ is our `J = sign(S)` — "correct and a real finite instance"), `:68–77` (the
  sign(B)/Galois-swap conflation to fix before external use — Tom's §4.5.6 pt 4 item).
- CPT pair / time mirror (Q1–Q2): `12_cosmology_gravity/chapter.md:447–452, 471–473` (Connes' J as the time
  mirror; the universe/anti-universe pair as the `W = ±1` decomposition **[I]**), `:1744–1746`.
- Black mirror (Q15): `04_substrate/chapter.md:3169–3179` (W as the CPT mirror, `15 = 13 + 2`,
  `45_turok_krein_anomaly_tests.sage`, Lean `CrossLevelAtkinLehner.lean`), `:99–101` (Popławski's regular
  interior — a *different* interior story, note the tension with "no interior"), `:1254–1260` (extremal cells are
  thermally dead, `T_H = 0` exactly **[T]**; near-extremal evade evaporation bounds), `:1291–1298` (attractor
  mechanism, horizon moduli fixed by charges), `05_…/chapter.md:530` (Moore's arithmetic attractors).
- Free boundary (Q3/Q5): only `04_substrate/chapter.md:3234–3240` and `:3439`.

**Their objects with NO counterpart in the thesis (grep-exhaustive).** Kaplan domain-wall fermions, Kitaev,
gapless boundary modes, Stueckelberg, the thermofield double, annihilation at the horizon; the growing mode
`(1 + 2i|p|t)`, Landau pole, dimensional transmutation, the composite-Higgs mechanism, the gauge–gravity
hierarchy from a lattice gap; Riegert, standalone Fradkin–Tseytlin gravity, Symanzik in their sense,
"asymptotic freedom from a sign"; for the black mirror: 't Hooft's antipodal identification, Komar mass,
Cauchy/apparent horizons, NHEK, Kerr–Newman–AdS, "sub-extremal", Gibbons' elliptic interpretation, Sorkin,
Giulini, Misner–Wheeler charge-without-charge, fixed-point-free involutive isometry, the two-sided Euclidean
action being zero, entanglement entropy = black-hole entropy; for the free boundary: extrinsic curvature,
Gibbons–Hawking–York, Lovelock, Chern–Simons, the open-string endpoint analogy, Horowitz–Myers, vanishing
canonical momentum, the conformally regular `a = t^{1/2}`, the `0 ≤ w < 1` window, the second law from finite
vs infinite geodesic distance.

**Reading of the three maps together.** The thesis meets their programme at exactly four objects — the Ward
identity, the Krein/ghost-parity structure, the mirror involution, and the dimension-zero count — and at every
one of them the thesis holds the *finite arithmetic instance* while their papers hold the *mechanism and the
continuum statement*. Everything in the NOT-FOUND lists is mechanism. That is the shape of the letter: not
"we have your results", but "here is the finite object on which your four structures are one structure, and
here is what your mechanisms would add to it".

### 12.7 Their fold is the unique fold, and its Coxeter element carries the golden pair (notebook 04)

**Computed (`notebooks/04_coxeter_fold_e8_h4_e10.sage`, `_out/04_….out.txt`; stands on receipts 31 and 56).**
- **The fold is unique. [T, finite enumeration]** Of the 35 perfect matchings of the eight E₈ simple reflections
  into commuting pairs, exactly one satisfies the H₄ Coxeter relations: in Bourbaki numbering (chain
  1–3–4–5–6–7–8, node 2 on node 4) the pairs are `{1,8}, {2,5}, {3,7}, {4,6}`; along the H₄ path with the 5-edge
  first, `ρ₁ = R₂R₅, ρ₂ = R₄R₆, ρ₃ = R₃R₇, ρ₄ = R₁R₈`. Boyle–Mygdalas print `ρ₁ = R₄R₈, ρ₂ = R₃R₅, ρ₃ = R₂R₆,
  ρ₄ = R₁R₇` without a numbering; that is this same fold if their 1…7 is the long chain and their 8 is the branch
  node (their `{4,8}` = our `{5,2}`, `{3,5}` = `{4,6}`, `{2,6}` = `{3,7}`, `{1,7}` = `{1,8}`). Their Fig. 4 fold is
  the thesis's Elser–Sloane fold, and there is no other.
- **The folded Coxeter element is an E₈ Coxeter element. [C]** `ρ₁ρ₂ρ₃ρ₄` has characteristic polynomial `Φ₃₀`
  and order 30, exactly as `R₁⋯R₈` does. Over `ℚ(√5)`, `Φ₃₀ = q₊ q₋` with

  `q₊ = x⁴ − (1/φ)(x³ + x² + x) + 1` (exponents 1, 11, 19, 29), `q₋ = x⁴ + φ(x³ + x² + x) + 1` (exponents 7, 13, 17, 23),

  and the two 4-planes `ker q±(ρ₁ρ₂ρ₃ρ₄)` are each stable under all four ρᵢ: they are the two 600-cells, and
  `√5 ↦ −√5` exchanges them (script 31's Galois map `m ↦ 7m mod 30`, now checked on the fold itself).
- **The trace of the Coxeter element on the two 600-cells is `1/φ` and `−φ`. [C]** These are the roots of
  `T² + T − 1`, the orbit-a factor of the characteristic polynomial of `B₂(167)` (the golden pair, Ch5/Ch7; the
  polynomial whose lack of integer roots is the mass-gap statement of Ch15 §15.10.10c). Recorded as a number
  under the anti-vocabulary-density rule; any reading of it is **[I]** and is not in the letter unless a
  mechanism is found. (Equivalently, the folded `Q₃₀(μ) = μ⁴ + μ³ − 4μ² − 4μ + 1` factors over `ℚ(√5)` as
  `(μ² − μ/φ − φ²)(μ² + φμ − 1/φ²)`.)
- **Root shells agree with the thesis R; the plane does not. [C]** Orthogonal projection of the 240 roots onto
  either 600-cell block gives shells `{1 − 1/√5, 1 + 1/√5}`, 120 each — the same two shells as the thesis R
  (receipt 56's `{4, 6 + 2√5}` divided by `RRᵀ = 5 + √5`). But `rowspace(R)` is neither block nor a Galois image of
  one: R is a *different* H₄ ⊂ W(E₈) embedding (conjugate, presumably — conjugacy in W(E₈) not checked, 696,729,600
  elements). Open check, cheap: find `w ∈ W(E₈)` with `w·ker q₊ = rowspace(R)` by matching root-shell fibres.
- **Lehmer's number from E₁₀, on our Cartan matrices. [T]** Coxeter polynomials by `T_{2,3,r}`:
  `E₈ = T_{2,3,5}` (det 1): `Φ₃₀`, spherical; `E₉ = T_{2,3,6}` (det 0): `(y−1)² Φ₂ Φ₃ Φ₅`, affine, Perron root 1;
  `E₁₀ = T_{2,3,7}` (det −1): Lehmer's polynomial `y¹⁰ + y⁹ − y⁷ − y⁶ − y⁵ − y⁴ − y³ + y + 1`, irreducible,
  `λ₀ = 1.17628081825991750654…`; palindromic fold `Q(μ) = μ⁵ + μ⁴ − 5μ³ − 5μ² + 4μ + 3` — identical to their
  App. B — with `μ₀ = 2.02641794918696…` (their 2.02642). The spherical → affine → hyperbolic step is the sign of
  the Cartan determinant `1 → 0 → −1`; their scale factor lives one step past our lattice.
- **The φ^{1/3} reading (Ch4 §4.5.6) is a 0.20% near miss:** `λ₀/φ^{1/3} = 1.00196`. Not for the letter.

**For the letter (one paragraph).** Your fold of E₈ to H₄ is the only one: among the 35 ways to pair the simple
reflections of E₈ into commuting pairs, exactly one obeys the H₄ relations, and it is the Elser–Sloane fold whose
rotation matrix entries are the units of ℤ[φ]. Its Coxeter element is an E₈ Coxeter element; on the two
600-cells its traces are `1/φ` and `−φ`, the two roots of `T² + T − 1`, which is the golden factor of the
characteristic polynomial of the operator I sent. Your Lehmer number is what happens one node further along the
same diagram, `E₈ → E₉ → E₁₀`, where the Cartan determinant changes sign.

### 13.4 READ WHOLE — Ch12 §12.1.3–12.1.7 (`12_cosmology_gravity/chapter.md:224–933`, 2026-09-03)

**What the section actually says, in order.**
- **§12.1.3 (factor of 2).** Three published routes to `2n_e = 214`: AHH–O'Connell rapidity doubling
  `w → 2w` for extremal Kerr **[T]** + depth reading **[I]**; Witten `c = 24` vs Kerr/CFT `c = 12` **[T]** + **[I]**;
  Moore's attractor mechanism (BPS attractor varieties are products of CM elliptic curves; attractor-point
  heterotic duals are *rational* CFTs) **[T]** + **[I]**. The Guevara–Ochirov–Vines second 2 (`J = 2S`) leaves an
  open problem (one or two factors of 2). "The 48 three ways": `Σ_p h(ℚ(√−p)) = 11 + 10 + 13 + 14 = 48 = n_{1/2}`
  **[C]**. **The framework is the attractor-selected discrete sector of 3D gravity** (Maloney–Witten ensemble in
  the UV; Moore + FKS attractor flow; the 15 Heegner-CM j's at level 167 in the IR, §5.2.3) **[I]**. *The vertex
  labelling by Heegner discriminants lives in Ch5 §5.2.3 and must be read before notebook 03's CM table is used
  anywhere — the thesis already has a discriminant-per-vertex table; 03 must agree with it or the disagreement
  is the finding.* Witten 2026 on inexact reconstruction cited for why holography must live in a finite operator.
- **§12.1.3b (W as time mirror).** `[W, T₂] = 0` **[T]**; simultaneous diagonalisation at all four levels
  **[C]** (`time_mirror_projected_test.sage`); orbit-a golden pair `{1/φ, −φ}` is exactly `W = −1`, all 13 others
  `W = +1`; Eisenstein `λ = 3` is `W = +1` at every level. Tower tables: `N₋ = (2, 6, 5, 11)`, `Σ N₋ = 24`;
  `N₊ = (13, 11, 18, 18)`, `Σ N₊ = 60 = |A₅|`; `Σ(N₊ − N₋) = 11 + 5 + 13 + 7 = 36` **[C]**
  (`boyle_turok_deep_tests.sage`), read as BTV's `n'₀` **[I]**. `Σ_p Tr(T₂|_{W=+1}) = 30 = h(E₈)` **[C]**
  (`trace_split_cross_level.sage`); `Tr(T₁₁|_{W=−1}) = 0` at 167. "The BFT convergence is structural": the
  CPT-symmetric universe IS the `W = ±1` decomposition **[I]**; the double copy IS reflection back in time **[I]**;
  three scales (Born, double copy, BFT), one mirror **[I]**.
- **§12.1.4 (BTV).** The fixed point `n_{1/2} = 4n₁, n'₀ = 3n₁, n₀ = 0` quoted correctly; `(12, 48, 36, 0)`; every
  integer a framework constant **[I]**; `n'₀` FT scalars ARE the dim-0 `(□φ)²` scalar **[I]**, and this is where
  `n_s = 27/28` is hung ("numerator is the orbit-a perfect-square energy", pointer to §12.5.1); ratios `4 = σ₁`,
  `3 = n_c` as the Pythagorean legs **[I]**; the `𝒩 = 4` ratio `1 : 4 : 6 = 1 : σ₁ : Z_B` **[I]**;
  `β_{1/G} ∝ 36` read as the same physics as `φ^{−214}` **[I]**. **The 36 slot RESOLVED:**
  `dim BrandtModule(167, 2) − Z_B = 42 − 6 = 36`, with the `T₂` orientation spectrum split `(6, 7) = (Z_B, b)`
  **[C]** (`boyle_turok_integration_tests.sage`) and the non-interface reading **[I]**. Uniqueness: `n₁ = 12` forced
  as `Z_A = 8 + 3 + 1`; the only other all-framework-constant `n₁` is 14. "The Edinburgh triple": BTV (gravitational
  RG), Boyle–Mygdalas (II₉,₁ quasicrystals, *Chapter 13*), the framework (isogeny graph at 167) — **[I]**.
- **§12.1.5 (Krein).** Signature `(8⁺, 7⁻) = (rank E₈, b)` **[C]** (`krein_kerr_connection.sage`), read as the
  cell's internal/spatial split inherited from the ergosphere **[I]**; the constructed `Π₇` with
  `J = sign(S)`, `tr J = 1`, `U(t) = e^{−iSt}` Krein-unitary **[C]** (Ch11 §11.2.5, script 22); *"in which Turok's
  perfect-square quantization places its Pais–Uhlenbeck ghost sector (the b = 7 negative-norm modes)"* **[I]**.
  Cross-level Krein indices `+1, +1, −1 (muon, inverted), +1`. **The two-way table Krein × W at 167:**
  `(K+, W+) = 7, (K+, W−) = 1 (1/φ), (K−, W+) = 6, (K−, W−) = 1 (−φ)`. The golden pair straddles the Krein
  boundary. Shell fractions `4/7` intra, `3/7` cross **[C]** (receipt 35) → gravity as the cross-shell force
  **[I]**. Hartnoll–Yang primon gas: 8 condensing / 7 never-condensing modes, `Z − H(167) = 0.032` at `q = α`
  **[C]**; big bang as BEC **[I]**.
- **§12.1.6 (bounce).** Seven negative modes never condense (table at `q = 1/3`) **[C]**; ECKS torsion reading
  with a *toy* Friedmann `H² ∝ ρ_m a⁻³ − ρ_S a⁻⁶` **[C, toy model]** + **[I]**; Deligne curvature cap
  `3 − λ_min ≤ 3 + 2√2`, actual `5.549` **[T]**. **Stated open:** "the fully rigorous early-universe evolution
  equation derived from the Brandt data (rather than modelled on ECKS) is not yet constructed."
- **§12.1.7 (through-line).** One Krein sector, four faces (Stelle ghost; frustration; ECKS torsion;
  `b = 7 = σ₄`); explicitly **[identification]**; open pieces named: covariant graviton amplitude, harmonic Hecke
  co-action, Brandt-derived evolution equation.

**Consequences for the letter and for this file.**
1. **Two involutions, not one.** `J = sign(S)` (Krein fundamental symmetry; their ghost parity κ) and `W`
   (Atkin–Lehner; our CPT-mirror reading) are independent — the two-way table proves it. §1 of this file must
   say "W" where it means the time mirror and "J" where it means ghost parity, and never "the involution".
   The README's rule (κ ≠ CPT) is the same fact.
2. **The 36 has two computation-grade faces** (`42 − 6` on the orientation module; `Σ(N₊ − N₋)` on the W-split
   tower) and one identification (= BTV's `n'₀`). Both faces go in; the equality to BTV goes in as a reading
   with their derivation stated first.
3. **Notebook 03 is downstream of Ch5 §5.2.3.** Read that section whole next; reconcile vertex 0 (`j = 1728`,
   `D = −4`) and vertex 11 (`j = 0`, `D = −3`) with the thesis's own discriminant table.
4. **Growth edge, honest:** the thesis has no cosmological `a(η)` from the Brandt data; theirs is exact
   (`a = α sn(βη, m)`, radiation + Λ + curvature). The thesis's toy has matter `a⁻³` and torsion `a⁻⁶` — different
   content, not comparable yet. Do not present the bounce as a counterpart of their two-sheeted solution.
5. Ch13 carries a Boyle–Mygdalas section the locator did not surface (§12.1.4 says "Chapter 13") — locate and
   add to the read list.

### 13.5 READ WHOLE — Ch5 §5.2.3 (`05_brandt_hamiltonian/chapter.md:474–557`, 2026-09-03)

**What it says.** The 15 supersingular j's at 167: 11 in `𝔽₁₆₇` (= `h(−167) = β₀`), 4 in `𝔽₁₆₇²`; the rational
list `{0, 15, 27, 30, 58, 59, 89, 112, 131, 132, 151}` **[C]** (`sage/02_supersingular_j_invariants.sage`). Two
enhanced-automorphism cells: `j = 0` (`|Aut| = 6`, Eisenstein, `√−3`) and `j = 1728 ≡ 58` (`|Aut| = 4`, Gaussian,
`√−1`); mass weights `w_i = 6/|Aut_i|` (3 generic, 1 and 3/2 for the defects). Gram forms of the two CM defects:
`j = 0` has 12 = `Z_A` minimal vectors, `j = 1728` has 4 = `σ₁` (the Gaussian units), both `det = 167²` **[C]**;
the Gaussian Gram carries 84 = `Z_A·b` **[C]**; Bekenstein `1/4 = 1/σ₁` read as the inverse minimal-vector count
of the Gaussian defect **[I]**. **The BPS attractor table** (Moore 1998): `D = −3 → 0, −4 → 58, −7 → 132,
−19 → 30, −163 → 60` mod 167, "six of nine class-number-1 CM j-values reduce to named framework constants";
"the framework's supersingular j-spectrum at level 167 **contains** the canonical CM attractor points"
**[C for the reductions; I for the reading]**. Also `j(E₁₉₇) ≡ 47` mod 167.

**Reconciliation with notebook 03 (`_out/03_cm_cosmologies_at_167.out.txt`).**
- Reductions agree exactly: `−3 → 0, −4 → 58, −7 → 132, −19 → 30, −163 → 60`. Vertex 0 is `j = 1728`, vertex 11
  is `j = 0` (03 line 3), matching §5.2.3's two defects. **Convention note:** 03's printed "weights"
  `(2, 1, …, 3, …)` are `|Aut|/2` (the ratio `B_ij/B_ji`), i.e. the *inverse* of the thesis's `w = 6/|Aut|` up
  to scale; §12.6 above should be read with that.
- **Thesis-fix flag for Tom (new, 2026-09-03).** `60` is not on the supersingular list. Notebook 03 (lines
  16–18): `D = −43 → 107`, `−67 → 121`, `−163 → 60`, all **not supersingular** at 167, Kronecker `(D/167) = +1`
  for all three — 167 *splits* in `ℚ(√−43)`, `ℚ(√−67)`, `ℚ(√−163)`, so by Deuring their CM curves reduce to
  *ordinary* curves. §5.2.3's sentence "the supersingular j-spectrum at level 167 contains the canonical CM
  attractor points" holds for the ten class-number-one discriminants with `(D/167) = −1` (−3, −4, −7, −8, −11,
  −12, −16, −19, −27, −28) and fails for the three Heegner giants. The `−163 → 60 = |A₅|` row is a reduction to
  a named integer, not a vertex of the graph. Suggested fix: keep the table, add the Kronecker column, and
  restrict the "contains" sentence to the inert discriminants. (Not applied — Tom's call.)
- **For the letter (I).** The flat universe of their family (`x = 0`, `j = 1728`) is the Gaussian defect: the
  cell whose lattice has exactly four minimal vectors, the four Gaussian units, and whose Gram form carries
  84 = `Z_A·b`. Their `x = 3` universe (`j = 0`) is the Eisenstein defect with twelve. The thesis reads
  Bekenstein's `1/4` off the first count; that reading and the cosmological reading are both **[I]**, and the
  letter states them as readings.

**Pointer note.** Ch12 §12.1.4's "(Chapter 13)" for Boyle–Mygdalas resolves to a single sentence at
`13_engagements_open_conclusions/chapter.md:4608–4610` ("strongest external corroboration"); there is no
Boyle–Mygdalas section in Ch13. Nothing further to read there.

### 13.6 READ WHOLE — Ch12 §12.4.1–12.4.1c (`12_cosmology_gravity/chapter.md:1216–1551`, 2026-09-03)

**What it says.** `1/4 = 1/σ₁` with an eight-reading table (Brandt trace; 3 + 1 directions; Fano matter lines;
BDL qutrits; jitterbug phases; Wilson–Dirac vertices; tight-frame scalar; Gaussian Gram minimal vectors) — all
**[I]** on one **[C]** integer; Witten 2026 "area is a function, not an operator" as the continuum reason the
Bekenstein coefficient can be a trace on a finite matrix **[T]** + **[I]**; AHH finite-spin reading **[I]**; Krein
`(8⁺, 7⁻)` (`connes_gravity_krein_test.sage`) with `8 × 7 = 56` **[C]**; `144 = σ₁ × Z_B² = 4 × 36`
"Bekenstein × BTV" **[C]** for the arithmetic, **[I]** for the reading; cross-level Krein products
`56, 72, 132, 210`, sum `470 = 2·5·47` **[C]**; vacuum stability `F'''' > 0` from `8 > 7`
(`krein_phi4_jacobi.sage`, ratio of sector contributions ≈ −φ) **[C]** + **[I]**; three-colour Gaussian
`e^{−x²/σ₁}` **[I]**; `det A = −768 = −48·16` link **[I]**.

**§12.4.1b.** Each `W = −1` mode is "maximally Bogoliubov-mixed between the past and future vacua (BFT 2018)" →
one bit; `S_p = N₋(p) ln 2`; `S_tower = 24 ln 2` **[C for the counts; I for the bit reading — and this is a
place where THEIR mechanism (the BFT Bogoliubov mixing) is imported into ours]**; the Golay `[24, 12, 8]`
parameters as framework constants **[C]**, holographic-QEC reading **[I]**; `24 = n_c × rank E₈` cross-shell
neighbours per root **[C]** (receipt 35); `δZ = Z(α) − 15 = 0.032` = the resolvent correction **[C]**.

**§12.4.1c.** `1 + 2 + 4 + 8 = 15 = 2^{σ₁} − 1` fold count **[C]** (receipts 36, 37); orbit-b `12 = 4 + 8` on the
eigenvalues **[C]**; Boltzmann-not-Shannon test **[C]**; `1/(S+1)` at each rung (`1/4, 1/8, 1/12`) **[C]**;
`σ₁ = 3 + 1 = colour + Wick` **[I]**.

**A contradiction inside the thesis, found by reading whole — pre-check 2 of the plan.** §12.4.1
(`:1379–1395`, eq. `trace-split-under-W`, receipt `entropy_from_time_mirror.sage`) states
`Tr(T₂|_{W=+1}) = +6, Tr(T₂|_{W=−1}) = −2`, and derives `1/σ₁ = 1/(2·|Tr₋|) = 1/4` from it; §12.1.3b
(`:514–515`, `trace_split_cross_level.sage`) uses `Tr₊(167) = 6` in the chord `6 + 5 + 6 + 13 = 30 = h(E₈)`.
But §12.1.3b's own table (`:379–385`) says the `W = −1` sector at 167 is *exactly* the golden pair
`{1/φ, −φ}`, and `1/φ − φ = −1` exactly **[T, one line of arithmetic]**, so `Tr₋ = −1`, `Tr₊ = 4 − (−1) = 5`,
`tr(WT₂) = 6`. The August receipt (`turok_send`, `one_object.ipynb` v4 / attachment 3) found `tr(WB) = 6`,
i.e. `(5, −1)`, which is what the README flagged. Two of the three statements (the table; the +6/−2 split; the
chord 30) cannot all hold. **Settled by notebook 05** (all four levels, W constructed as in the August receipt),
not by this paragraph. Until then: no "+6/−2", no "1/4 = 1/(2|Tr₋|)", no "chord 30" in the letter.

### 13.7 READ WHOLE — Ch12 §12.5.1 (`12_cosmology_gravity/chapter.md:1572–1793`, 2026-09-03)

**What it says.** Dark matter = the 40 sterile E₈ roots (the `D₅` root system in coords 3–7), `72 = 40 + 16 + 16`,
`Ω_DM/Ω_b = 16/3` (0.5σ) **[C]** + **[I]**; five Sage-verified coupling properties (scripts 76–84). Cross-level
determinants `det B₂(p) = −27, 156, 57, 48` **[C]**. `Σm_ν ≈ 0.06 eV` **[prediction]**, DESI bound 0.072.
`η_B = (65/16)φ⁻⁴⁷` (0.09%) **[C, postdiction-tier]**; Popławski torsion baryogenesis as prior art with the
freeze-out cross-check **[I]**, open problem stated. **`n_s = 27/28 = 0.9643` (0.14σ) [C]**; the numerator is the
orbit-a perfect-square energy `Σ_{orbit-a}(q + 1 − λ)² = 27 = n_c³ = |det B₂(167)|` **[C]** (script 22), so
`1 − n_s = 1/(σ₁ b)`; "the field whose scale-invariant spectrum sets n_s is Turok's dimension-zero scalar" **[I]**.
`r = S²/n_c⁶ = 25/729` cited from Ch13 §13.5 **[C]**. Hubble tension: open, stated honestly. **BFT convergence:**
sterile dark matter, neutrino structure, arrow from a discrete symmetry — three structural convergences **[I]**;
`m_dm/m_e = 3φ⁵⁵` to 0.32% **[C]** with the Fibonacci-depth reading **[I]**; "BFT's ℤ₂ and W are the same
order-2 involution" **[I]**; `Σm_ν = 0.058 eV` with `m₁ = 0` **[C]**; "the programs differ in mechanism: global CPT
on the full spacetime vs the local C₃ chirality of the FCC."

**Thesis-fix flag for Tom (new).** Line 1694 cites the framework's tensor-to-scalar ratio `r = 25/729 = 0.034`;
line 1782 lists BFT's "no primordial tensors" among the predictions that "overlap substantially". Both cannot be
overlaps. The README already keeps tensors out of the letter; the chapter should say which it means.

**For the letter.** The n_s row is the cleanest computation-grade contact with their perturbation paper
(2302.00344: `n_s − 1 = −7α₃/π` from the dim-0 field's own loop — a *mechanism*, theirs), against ours,
`1 − n_s = 1/(σ₁ b) = 1/28` (a *count*, ours). Same field named on both sides; two different reasons for the
tilt; the numbers `0.958` (theirs) and `0.9643` (ours) both within Planck's band. That contrast is the honest
sentence — not "hence n_s ≈ 1".

### 13.8 Notebook 05 settles pre-check 2 — the W-split traces (`notebooks/05_atkin_lehner_trace_split_tower.sage`)

**Construction identical to the thesis receipts** (`time_mirror_projected_test.sage`, `entropy_from_time_mirror.sage`):
`W = BrandtModule(p).hecke_matrix(p)`. At every level `W² = I`, `[W, T₂] = 0` **[C]**, and `tr W_p = 11, 5, 13, 7`
= the number of `𝔽_p`-rational supersingular curves (Deuring; 11 = h(−167)) **[T + C]**.

| p | dim | N₊ | N₋ | Tr(T₂ on W=+1) | Tr(T₂ on W=−1) | tr(W·T₂) = Tr₊ − Tr₋ | charpoly on W = −1 |
|---|---|---|---|---|---|---|---|
| 167 | 15 | 13 | 2 | **5** | **−1** | 6 | `x² + x − 1` (the golden pair) |
| 197 | 17 | 11 | 6 | 3 | −2 | 5 | `(x+2)(x⁵ − 5x³ + x² + 3x − 1)` |
| 263 | 23 | 18 | 5 | 4 | −2 | 6 | `x⁵ + 2x⁴ − 3x³ − 6x² + 1` |
| 349 | 29 | 18 | 11 | 8 | −5 | 13 | degree 11 |
| **Σ** | | **60** | **24** | 20 | −10 | **30** | |

**What this settles.**
- `ΣN₋ = 24`, `ΣN₊ = 60`, `Σ(N₊ − N₋) = 36` are **confirmed** (dimensions; unaffected).
- The thesis's `Tr(T₂|_{W=+1}) = 6, 5, 6, 13` (§12.1.3b eq. `tower-trace-chord-30`) are exactly the **signed
  traces `tr(W·T₂)`**, mislabeled. `Σ tr(W T₂) = 30 = h(E₈)` is a correct computation of that quantity.
- §12.4.1's `(+6, −2)` (eq. `trace-split-under-W`) is `tr(WT₂)` and `4 − tr(WT₂)`; the true split is `(+5, −1)`,
  and `Tr₋ = −1 = 1/φ − φ` exactly. The line "`1/σ₁ = 1/(2|Tr₋|) = 1/4`" does not survive (it would read 1/2).
- The August README flag ("tr(WB) = 6 ⇒ (5, −1)") was right.

**Thesis-fix flags for Tom (new, 2026-09-03):** (i) §12.4.1 `:1379–1395` — replace `(+6, −2)` by `(+5, −1)` and
drop the "half the time-antisymmetric trace" derivation of 1/4, or restate it on `tr(WT₂) = 6` if a reading
survives; (ii) §12.1.3b `:511–515` — relabel the chord as `Σ_p tr(W_p T₂) = 30`; (iii) the receipt
`entropy_from_time_mirror.sage:241–267` prints `tr(W T₂)` under the name `Tr(T₂|W=+1)` — the label in the script
is the root cause. Nothing applied; Tom's call.

**For the letter.** Use the mode counts (24, 60, 36) and the golden-pair charpoly `x² + x − 1` on the odd sector;
never the trace chord.

### 13.10 READ WHOLE — Ch5 §5.5.5–5.5.7 (`05_brandt_hamiltonian/chapter.md:2501–2773`, 2026-09-03)

**What it says.** *Weil-representation anchoring* **[T]**: Brandt 1943 / Eichler 1955 / Pizer 1980 (`B₂(167)` =
`BrandtModule(167).hecke_matrix(2)`); Yang 2009 Thm 15.9 (theta series of the rank-4 norm form is weight 2 on
`Γ₀(167)`; Gram block `[[84, 167], [167, 334]]`, det 167); Eichler basis theorem (15 theta series span
`M₂(Γ₀(167))`); Jacquet–Langlands (cuspidal `T₂` = `B₂(167)` on the 14-dim cuspidal part). "The mathematical
half is a theorem, only the interpretive half is hypothesis." Chamseddine–Connes spectral action as the
continuum cousin **[I]**. **Theorem 1.6.K [T]:** Ihara zeta of the level-167 graph = `∏_f L(f, s)` = the
Hartnoll–Yang conformal primon gas (`[@hartnoll2025]`), by Bass–Hashimoto + Eichler/JL + HY; composed with
Matsuura–Ohta 2022 (`[@matsuuraohta2022]`, Ihara zeta = Kazakov–Migdal lattice gauge partition function).
Graph-RH corollary at 167 **[T]** (14 poles on `|u| = 1/√2`, Deligne; classical RH explicitly *not* claimed
here). Hecke multiplicativity exact; **root numbers `ε = −1` for the golden pair (`L(f,1) = 0`, rank 1),
`ε = +1` for the twelve wild forms** **[C]** (receipts 159, 121). *§5.5.6*: `BrandtModule(167, 2)` is 42-dim
`= 1 + 28 + 13`, orientation modes at `λ = ±1` split `(6, 7) = (Z_B, b)` at 167, `(8,8), (10,11), (15,15)` at
the other levels **[C]**; **caveat in the thesis's own words: "the 6+7 is an eigenvalue-multiplicity statement,
not a geometric partition of the 42 basis classes"**; phonon polynomial `Q_b(3 − W)`, Vieta sums 34 and 8217
**[C]**; the triple coincidence (automorphic / graph-gauge / Frobenius) **[I]**. *§5.5.7*: `U_p =
BrandtModule(p).hecke_matrix(p)` is an involution at every level; `N₊, N₋ = (13,2), (11,6), (18,5), (18,11)`,
`tr U_p = 11, 5, 13, 7` **[C]** — identical to notebook 05's `tr W`; **the convention catch:** "Sage's Fricke
involution gives `ε_Fricke = −U_p` on cuspidal newforms, and the thesis prefers the Fricke reading
(`W = −1` = orbit-b = matter)"; honest caveat that the Fibonacci/Lucas look of `{11, 5, 13, 7}` is
density-driven (63% baseline) and not leaned on.

**Pre-check 3 of the plan — RESOLVED by reading, no computation needed.** One involution, two signs:
`U_p` (Ch12's "W", `hecke_matrix(p)`) equals the **root number** `ε` of the newform (sign of the functional
equation; for weight 2 on `Γ₀(p)`, `a_p = −w_p` and `ε = −w_p`, so `U_p = ε`), and the Atkin–Lehner/Fricke
eigenvalue is `w_p = −U_p`. The golden pair has `ε = −1` (so `U_p = −1`, `L(f,1) = 0`) and `w_p = +1`; the
twelve wild forms have `ε = +1`, `w_p = −1`. Ch12 §12.1.3b ("`W = −1` sector = golden pair") and Ch5 §5.5.7
("Fricke `W = −1` = orbit-b") are the same fact in the two signs. **Convention for this file and the letter:**
say "root number −1" for the golden pair and "Atkin–Lehner eigenvalue +1", never a bare "W = −1"; the
dimensions `N±` and all sums are sign-independent.

**For the letter.** `36 = 42 − 6` is a dimension minus an eigenvalue multiplicity **[C]**; "non-interface
modes" is **[I]**. Theorem 1.6.K is the one place the thesis's operator is *identified by theorem* with a
published cosmological object (Hartnoll–Yang's end-of-time primon gas), and it is the natural bridge to their
BKL / free-boundary discussion: the same BKL dynamics they exclude by the free boundary is the dynamics whose
partition function is our zeta. State it as a theorem plus a question.

## 14. Citation ledger for the write-up (Tom, 2026-09-03: "ensure we are citing other works and similar connections")

**External results the write-up stands on, with the thesis's bib key where one exists (`bibliography/refs.bib`,
checked 2026-09-03) and the role each plays. Cite by arXiv/DOI in the letter where no key exists.**

| work | key | role in the write-up | where read |
|---|---|---|---|
| Arkani-Hamed–Huang–O'Connell 2020, 1906.10100 | `aho2020` ✓ | rapidity doubling `w → 2w` for Kerr; the factor-of-2 route 1 | Ch12 §12.1.3 |
| Guevara–Ochirov–Vines 2018, 1812.06895 | `gov2018` ✓ | the second factor of 2, `J = 2S`; open one-vs-two | Ch12 §12.1.3 |
| Witten 2007, three-dimensional gravity revisited | `witten2007` ✓ | `c = 24` moonshine vs Kerr/CFT `c = 12`; route 2 | Ch12 §12.1.3 |
| Brown–Henneaux 1986 | `brownhenneaux1986` ✓ | `c = 3ℓ/2G` | Ch12 §12.1.3 |
| Maloney–Witten 0712.0155; Chandra–Collier–Hartman–Maloney 2022 | — (add) | ensemble average vs attractor-selected discrete sector | Ch12 §12.1.3 |
| Moore 1998, hep-th/9807087 (Arithmetic and attractors) | `moore1998` ✓ | BPS attractor varieties are CM curves; `N(D) = h(D)`; the 48 | Ch12 §12.1.3, Ch5 §5.2.3 |
| Ferrara–Kallosh–Strominger 1995 | `ferrarakalloshstrominger1995` ✓ | attractor mechanism; horizon moduli fixed by charges | Ch4 §4.1.9, Ch12 |
| Witten 2026 (area as a function, inexact EWR) | `witten2026` ✓ | why a Bekenstein coefficient can be a trace on a finite matrix | Ch12 §12.4.1 |
| Hartnoll–Yang 2025 (conformal primon gas / BKL) | `hartnoll2025` ✓ | Theorem 1.6.K; the bridge to their BKL/free-boundary | Ch5 §5.5.5, Ch12 §12.1.5 |
| Matsuura–Ohta 2022 | `matsuuraohta2022` ✓ | Ihara zeta = lattice gauge partition function | Ch5 §5.5.5 |
| Bass–Hashimoto 1989/92 | `hashimoto1989` ✓ | Ihara determinant formula | Ch5 §5.5.5 |
| Brandt 1943; Eichler 1955; Pizer 1980; Yang 2009; Jacquet–Langlands 1970 | `brandt1943`, `eichler1955`, `pizer1980`, `yang2009`, `jacquetlanglands1970` ✓ | the operator's canonical home (theorem chain) | Ch5 §5.5.5 |
| Deligne 1974 | `deligne1974` ✓ | Ramanujan bound; the gap; the curvature cap | Ch5 §5.5.2, Ch12 §12.1.6 |
| Chamseddine–Connes 1996 / 2007 | `chamseddineconnes1996`, `chamseddineconnes2007` ✓ | spectral action parallel; `J` as the time mirror | Ch5 §5.5.5, Ch12 §12.1.3b |
| Bekenstein 1973; Hawking 1975 | `bekenstein1973`, `hawking1975` ✓ | the 1/4 | Ch12 §12.4.1 |
| Popławski 2010b, 2011 | `poplawski2010b`, `poplawski2011` ✓ | ECKS torsion bounce (toy); torsion baryogenesis (prior art) | Ch12 §12.1.6, §12.5.1 |
| Elser–Sloane 1987 | `elser1987` ✓ | the fold | Ch4 §4.5 |
| Dechant (E₈ Coxeter versor factorisation) | `dechant2016` ✓ | four-plane factorisation of the Coxeter element | Ch3 §3.5 |
| Monteiro–O'Connell–White 2014 (classical double copy) | `mow2014` ✓ | Kerr–Schild double copy squares the golden shift | Ch4 §4.5.2c |
| Tosatti–Weinkove–Yang 2014 (Chern–Ricci flow) | `tosatti2014` ✓ | continuum analogue of the surgery, `R² = 0.9997` | Ch4 §4.6.6 |
| Coxeter 1940 (`h = 30` shared) | — (add) | exponents `{1,11,19,29} ⊂ E₈` | Ch4 §4.5.2b |
| Baake–Gähler (symmetry of the Elser–Sloane quasicrystal) | — (add) | `H₄`, inflation `τ` | `Refs/notes` |
| Lehmer / Gross–Hironaka–McMullen (Salem numbers, E₁₀) | — (add) | their scale factor; notebook 04 | Boyle–Mygdalas App. B |
| Schmidt–Irwin–Urakhchina 2026 (Moxness fold) | `schmidt2026` ✓ | independent fold cross-check | receipt 56 |
| Bognár 1974; Azizov–Iokhvidov 1989 | — (add) | Krein/Pontryagin space theory | Ch11 §11.2.5 |
| Pais–Uhlenbeck 1950; Stelle 1977 | — (add) | four-derivative theory; renormalisable gravity | Ch11 §11.2.5, §11.6.8e |
| Holdom 2408.04089 | — (add; theirs) | "ghost parity" terminology | their 2607.00096 |
| Perelman 2002; Münch 2017; Bauer–Horn–Lin–Lippner–Mangoubi–Yau 2015; Li–Yau 1986; Pizer 1990; Friedan | — (add; none keyed) | the W-entropy candidate for the Ward-identity ask | Ch4 §4.6.6, synthesis §2 |
| Sugiyama 2019 | `sugiyama2019` ✓ | monodromy/Gram reading of `σ₁` | Ch12 §12.4.1 |
| Arkani-Hamed–Huang–Huang 2017, 1709.04891 | `ahh2017` ✓ | massive-spin formalism; minimal-coupling no-go | Ch4 §4.1.2, Ch8 |
| Kosower–Maybee–O'Connell 2018 | `kmoc2018` ✓ | classical impulse from amplitudes | Ch2, Ch4 §4.1.6 |
| Newman–Janis 1965 | `newmanjanis1965` ✓ | the complex shift | Ch4 §4.1.6, §4.5.2c |
| De Clerck–Hartnoll–Yang 2025, 2507.08788 | `dchy2507` ✓ | BKL billiards over Bianchi groups | Ch4 §4.5.5 |
| Blacker–Hartnoll 2026, 2604.02514 | `blacker2026` ✓ | holographic banners (Ch13 raw; identification only) | Ch11 §11.6.8f, Ch13 §13.1.21 |
| BKL 1970; Damour–Henneaux–Nicolai 2003; Damour–Henneaux–Nicolai 2002 (E₁₀) | `bkl1970`, `damourhenneaux2003`, `damour2002` ✓ | the billiard; E₁₀ — the same E₁₀ as Boyle–Mygdalas's Lehmer number (notebook 04) | Ch2 §2.10, Ch4 |
| Spector 1990 (Möbius as fermions) | `spector1990` ✓ | `μ(n)` as `(−1)^F` | Ch13 |
| Ardila-Mantilla–Arkani-Hamed–Figueiredo–Vazão 2026, 2603.03425 (cosmohedron) | — (**no key**; flag 12) | Catalan matches, "not a forced bridge" | Ch4 §4.1 `:430–459` |
| DESI 2024 VI | `desi2024` ✓ | `Σm_ν < 0.072` | Ch12 §12.5.1 |
| Boyle–Finn–Turok 2018; BTV 2025; Boyle–Mygdalas 2026; Tzanavaris–Boyle–Turok 2026; Boyle 2020; Dubois-Violette–Todorov 2016 | `boylefinnturok2018`, `btv2025`, `boyle2026`, `tzanavarisboyleturok2026`, `boyle2020`, `duboisviolette2016` ✓ | their programme; the `J₃(𝕆)/E₆` neighbours | Part 1; Ch13:4600 |

**Similar-connection programmes the thesis already positions itself among (Ch13 `:4600–4610`, read):**
Dubois-Violette–Todorov and Boyle's `J₃(𝕆)/E₆`; Chester–Marrani–Rios "magic star" (three generations from
`E₈(−24)`); Feruglio's modular-forms Yukawas; the Kerr-amplitude programme (AHH-O'C, GOV); the attractor
programme (Moore, FKS). The write-up's "where this sits" paragraph names these, one line each, and says which
the framework *engages* (Kerr amplitudes, attractors, Hartnoll–Yang) versus *sits beside* (magic star, modular
Yukawas). The retracted Monster double-copy (R5) is not mentioned except as "withdrawn".

### 13.9 READ WHOLE — Ch11 §11.2.5–11.2.6 (`11_qm_brandt_arithmetic/chapter.md:271–357`, 2026-09-03) — placed after 13.10 in the file; read before it

**What it says.** `S = D^{−1/2} B₂ D^{1/2}`; Krein form `[x, y] = ⟨x, S y⟩`, inertia `(8, 7)`, non-degenerate;
`Π₇`; `J = sign(S)`, `J² = I`, `tr J = 1`; `⟨x,y⟩_J = ⟨x, |S| y⟩` **[C]** (script 22). `U(t) = e^{−iSt}` both
Hilbert-unitary and Krein-unitary **[C]**. "The Turok frame": 8 physical / 7 Pais–Uhlenbeck ghost; golden pair a
mini-`Π₁` with Krein norms `+1/φ` and `−φ`; photon `+3` **[C]** + **[I]**. §11.2.6: `P± = ½(I ± J)`;
`[U(t), J] = 0` *exactly because both are functions of `S`*; block-diagonal; ghost never excited **[C]**; "this
is the Pais–Uhlenbeck / Turok resolution" **[I]**; the superselection identified with the Atkin–Lehner collapse,
DTC sectors, Connes' `ℂ ⊕ ℂ` **[I]**.

**The honest contrast for the letter (register).** Our ghost decoupling is a theorem, but a *trivial* one: `J`
is a function of `S`, so it commutes with every function of `S`. Their hidden ghost parity `κ` is not a function
of the Hamiltonian — in the `O(1,1)` host it is charge conjugation `Ω ↔ Υ`, and their unitarity statement
needs the *weak ghost symmetry* `A = B + C`, `B = κBκ` of the observable, which is content. So: we hold a finite
`Π₇` on which their structure is realised with `κ = sign(S)`; we do not hold their theorem. Say exactly that.

### 13.11 READ WHOLE — Ch11 §11.6.8–11.6.8f (`11_qm_brandt_arithmetic/chapter.md:1286–1817`, 2026-09-03)

**What it says.** *Pillar 1:* the row sum `q + 1 = 3` is exact at every vertex and level ("the Ward identity IS
time"); identity-protection (Ward, exact) vs inequality-protection (Deligne, bounded); the gap
`(√2 − 1)²` between them; "the speed of light is a Ward identity" **[T]**. *Pillar 2:* `(8⁺, 7⁻)`, golden pair
straddles; vacuum stability `8 > 7` **[C]** + **[I]**. *Pillar 3:* Myers–Perry photon-sphere `(S+1)²` and ISCO
`(2S+1)²` at `d = 8, 16, 24` — `16, 49; 64, 225; 144, 529` **[C]**; `α⁻¹ = 144 − 7` as an inter-rung
subtraction **[C]**; `1/(S+1)`: Bekenstein `1/4` and Connes `1/12` one formula **[C]**; Hawking `T_H` as
interface energy over orbit radius **[I]**; `J = ħ` at extremal Planck mass **[T]**; tower entropy 24 **[C]**.
**"What we claim and what we do not"**: full nonlinear Einstein equation, geodesic equation, rigorous
gravitational continuum limit — **open**. *§11.6.8b:* Schwarzschild profile from the gap ladder,
`g₀₀(q) = 1 − Δ(q)/Δ(13)`, horizon at `q = 13 = N₊` **[C]** + **[I]**; **and the thesis's own downgrade:** the
Krein index of `B_q` is `[1, 3, 1, 1, 1, 1]` at `q = 2, 3, 5, 7, 11, 13`, "**not** the spacetime time-count …
the earlier 'Krein index = one time dimension' reading at §11.2/§11.6 is the `q = 2` special case; it does not
generalize." *§11.6.8c:* Seeley–DeWitt = walk counts `15, 20, 38, 144` **[C]**; curvature = gap, `r = 0.96`
**[C]**; `R(q) = {−2, 0, 12, 34}` with the Weyl term a *posited* polynomial; the `8π` is **not** derived
(the `2σ₁π` reading flagged as numerology); order-one condition **fails** discretely (`0/40`) — not a spectral
triple on the lattice; heat-kernel ↔ walk theorem **not proven**; gravitational continuum limit "the deepest
bottleneck". *§11.6.8d:* local field equation fails (`−0.26`), gap-variation link weak (`−0.34`), two graviton
polarisations, Kesten–McKay convergence, geodesic negative, `g_rr` closed at weak field — "strong globally,
absent locally"; JL + Fan–Fathizadeh–Marcolli as the modular bridge **[T]** + **[I]**. *§11.6.8e:* `a₄ = 38 =
27 + 11` Stelle term; Connes coefficients `C² = 18, R*R* = 11, 30`; `H² = (3I − B₂)²` on the Krein space;
`α_G = φ⁻²¹⁴·25/27` to 0.06% **[C, postdiction]**; path integral = Ihara zeta, unitary **[T]**; finite
unitarity **[C]**; "the Turok mechanism" for unitarity **[I]**. *§11.6.8f:* BCJ kinematic-square of the walk
counts: graviton kinetic `S² = 25`, cubic `Z_B² = 36 = n_c Z_A` "= BTV's count" **[I]**; Blacker–Hartnoll banner
(2604.02514) with the Gram block `[[84,167],[167,334]]`, `det = 167`, Pauli decomposition **[I, flagged raw]**;
unitarity triad: **Bell-is-Deligne** (Tsirelson `2√2` = Ramanujan `2√2` at `q = 2`), mixing time = Banach `K`
(2.6%), decoherence = gap **[C for the numbers; I for the readings]**; open: covariant amplitude, Hecke co-action.

**Consequences.**
1. **No "Krein index = one time dimension" in the letter.** The thesis withdrew it in §11.6.8b; §12.1.5 and
   §11.2.5 still say it. (Flag.)
2. **§11.6.8e conflates W and J again:** "`[W, H²] = 0` (W the Atkin–Lehner real structure) decouples the
   ghost (Π₇)". §11.2.6 proves the decoupling with `J = sign(S)`; `[W, H²] = 0` is true but is the Hecke
   commutativity, not the ghost decoupling. (Flag.)
3. **The Ward identity of Pillar 1 is the row sum of a regular graph.** It is exact and it protects the photon
   at zero and the speed limit, so it *is* an identity protecting a structural property of a theory with no
   gravity in it — the same *shape* as their ask — but it is the trivial eigenvector of a regular graph. Part
   2's verdict stands: state it as the shape, and put the non-trivial candidate (Perelman–Münch W-entropy,
   candidate A) first.
4. **The graviton cubic `Z_B² = 36` is a kinematic square, not a Gram determinant.** Their `Z₁ = 1` rests on
   the cubic vertex being a Gram determinant. The finite analogue remains unchecked (Q11 gap). The thesis's
   walk-count cubic is `N_{B₃} = 18 = 6 × 3`: exactly `n_c = 3` triangles in the 167 graph — a number, recorded.
5. **Bell-is-Deligne**: the thesis says "a theorem about the graph"; the README's pre-check 5 keeps it at
   identification in anything sent (the Tsirelson bound and the Ramanujan bound share the number `2√2`;
   the bound on correlations is not derived from the bound on eigenvalues). Unchanged.
6. **Honest status lines for the letter, in the thesis's own words:** the gravitational continuum limit is
   "the deepest bottleneck"; the order-one condition fails discretely; `8π` is not derived. These go in.

### 13.12 READ WHOLE — Ch4 §4.6.6–4.6.7 (`04_substrate/chapter.md:3857–4310`, 2026-09-03)

**What it says.** Ollivier–Ricci curvature on `B₂(167)`: `κ ∈ {−2/3, −1/3, 0, +1/3}`, multiplicities
`(5, 4, 6, 4)` on 19 edges **[C]** (receipt 236); quantisation `1/(q+1)` and bound `2/3` are cubic-graph theorems
**[T]**, and the thesis says plainly the quantum "does NOT carry independent physics". **The Münch W-entropy is
monotone from all 15 vertices [C]**, by the chain Deligne ⇒ Ramanujan (Pizer 1990) ⇒ `λ₁ > 0` ⇒ Li–Yau
(Bauer–Horn–Lin–Lippner–Mangoubi–Yau 2015) ⇒ `dW/dt ≤ 0` (Münch 2017) **[T per link]**; Friedan (Ricci = RG)
makes `W` a Zamolodchikov c-function **[I]**; universal at 18 primes **[C]** (238d). Connes `χ ≥ 0` ⇔ Perelman
`dW/dt ≤ 0` ⇔ Münch **[I]**. **Surgery `15 = 12 + 3` [C]** (236i): core `{1,…,10, 13, 14}`, shed `{0, 11, 12}`;
core carries 100% of the golden weight, 80% of the photon, `det = 21 = n_c·b`, zero triangles; shed trace
`1 + 0 + 2 = 3`. **Bekenstein `1/4 = Tr(core)/Tr(full) = 1/4` [C for the split; I for the reading]** — a second,
surviving route to 1/4 (the §12.4.1 trace-split route is the one notebook 05 broke). `25/27 = (25/21)(21/27)`
**[I]**. Cascade surgery table (cores `2, 6, 10, 12, 15, 21, 27`; 167 the unique positive core determinant)
**[C]** (236j) with the thesis's own caveat that "Russian dolls" is not a graph embedding, and the 2026-06-21
note withdrawing "the electron IS the vacuum geometry". TWY Chern–Ricci flow as the continuum analogue,
`R² = 0.9997` **[C]** + **[I]**. §4.6.7: golden polynomial survives into the core **[C]** (238b); `α⁻¹ = 144 − 7`
as UV walks minus IR forcing **[I]**; vertex 14 orbit-a-blind **[C]** (238e); Witten 2026 again **[I]**; core
resolvent saddle at `≈ Z_A` **[C]** + **[I]**; the photon deforms on the non-regular core (Perron 2.833)
**[C]** + **[I]**; two phases, compression then breathing, at every prime **[C]** (238) + **[I]**; confinement
number `ε/λ₁ = 0.653/0.120 = 5.4` **[C]** (241), with `15/23` (0.08%) vs `30/47` (2.2%) both **[I]** pending an
analytic `ε`.

**Confirmed by the read (was from memory in §12.6):** the three shed vertices `{0, 11, 12}` contain exactly the
two enhanced-automorphism cells — vertex 0 (`j = 1728`, Gaussian) and vertex 11 (`j = 0`, Eisenstein) — i.e.
the two CM cosmologies of their family (`x = 0` and `x = 3`, §12.6) are two of the three "colour markers" the
Ricci flow strips from the cuboctahedral core. Vertex 12 is a generic cell. **[C]** for the membership; any
reading **[I]**.

**For the ask (Q11), the thesis's actual statement, in its words:** a diffeomorphism-type monotonicity
(Perelman's W, via Friedan the RG flow) holds on the flat-space graph theory because of an arithmetic
inequality (Deligne), and every link is a published theorem. That is candidate A, and it is the one to lead
with — with the honest line that it is a *monotonicity* (an inequality protecting an arrow), not a Z-factor
identity.

### 13.13 READ WHOLE — Ch9 §9.1.2–9.1.2d (`09_…/chapter.md:77–260`, 2026-09-03)

**What it says.** The mass gap as a corollary of Deligne 1974 once the gauge theory is identified with the
`q`-isogeny operator **[I for the identification; T for the bound]**; "one Deligne theorem, six outputs"
(amplitude `1/√2`, Born rule, walk bounds, trapping threshold, Tsirelson `2√2`, graph-RH line) **[T each; I
for "six faces"]**. §9.1.2c: `Δ(5) = (√5 − 1)² = 4/φ² = σ₁/φ²` **[T]**; at `q = 5` the orbit-a factor collapses
to `(T + 1)²` because 5 ramifies in `ℚ(√5)` **[T]**; Hashimoto discriminants `{7, 11, 16, 3}` at
`q = 2, 3, 5, 7`, only `q = 5` a perfect square **[C]**; `α_weak = 1/√136`, `sin²θ_W = 34/147` **[C]**;
crystallographic restriction = golden ramification **[I]**; strong/weak tiling table **[I]**. §9.1.2d: gravity
at `q = b = 7`, `|Δ₇| = 3 = n_c` **[C]**; the inter-rung subtraction `16 − 23 = −7` as attraction **[C]** + **[I]**;
orbit-a at `q = 7` is `T² + 5T + 5` (shifted, not collapsed) **[C]**; `σ₁(B₇) = 14 = dim G₂` **[C]**; `2cos(π/7)`
inert in `ℚ(√5)` **[I]**; the two tiling pairs `{4, 6}` vs `{5, 7}` **[I]**.

**For the letter.** The four-force table is a Hecke-frequency table: `q = 2, 3, 5, 7`. Its one theorem-grade
content is Deligne's bound and the ramification of 5; everything assigning forces to `q` is a reading. Their
free-boundary paper's "conformally regular vs Kasner" is a statement about which spacetimes survive; ours is
which Hecke frequencies carry a rational Hashimoto phase. Not the same question; do not pair them beyond
the Ramanujan-gap sentence already in Ch4 §4.5.6.

### 13.14 READ WHOLE — Ch4 §4.5.2c–4.5.4 (`04_substrate/chapter.md:2639–3072`, 2026-09-03)

**What it says.** Two shells `4` and `4φ²` (120 + 120) **[C]** (script 21); combinatorially isomorphic shells;
golden content flips by `√q` **[C]**; **"This IS the Wick rotation"**: Shell 1 Euclidean/crystallographic,
Shell 2 Lorentzian/quasicrystalline, Newman–Janis real/imaginary parts **[I]**; projected distances in
`ℚ(φ)` with `b ≡ 0 mod 4` **[C]** (script 22); inflation norms `{σ₁, S, β₀} = {4, 5, 11}` **[C]**;
`θ_Wick = arctan φ`, `cos² = (3 − φ)/S`, gap to the magic angle `tan² = 1/φ` **[C]** (script 23); `α⁻¹ = 144 − 7`
as crystallographic minus quasicrystalline modes **[I]**; golden section of the EM→YM step **[C]**;
`Norm(q − φ²) = q² − 3q + 1 = (T² + T − 1)|_{T = q − 2}` **[T]** with the force table `{−1, 1, 11, 29, 89}`
**[C]**; Newman–Janis shift `σ₁φ`, double copy squares it (`[@gov2018]`, `[@mow2014]`) **[I]**; jitterbug
states on/below/beyond the shells **[C]** + **[I]**; **Weyl–Ricci decomposition `R(q) = (q² − 3q + 1) +
Norm(a_q(f₆))`**, YM Ricci-flat at `q = 3` (Galois conjugation) and at `q = 11` (`a₁₁ = 0`) **[C]** (scripts
26, 29); Ricci sums to `σ₁` over the four forces **[C]**. §4.5.3: space/time/hidden dimensions as the `H₄`
shadow and the `φH₄` phason sector **[I]**. §4.5.4 Boyle–Mygdalas: `II₉,₁ = E₈ ⊕ II₁,₁` cut to `(3+1)`
Lorentzian quasicrystals **[T]**; `λ₀ ≈ 1.176` Salem, Perron root of the `E₁₀` Coxeter element **[T]**;
`λ₀ ≈ φ^{1/3}` to 0.20%, `λ₀^{n_c} ≈ φ` to 0.6% **[C, near miss — flag 11]**; the volume seesaw at `n = 6`
as the same hierarchy as `G/α = φ⁻²¹⁴ × 137` **[I]**.

**Consequences.** (i) Synthesis §12.2 (conformal Wick ↔ golden fold) now has its anchors: `:2666–2686` and
`:2744–2780`; their `a → −ia_E` is a rotation of the *scale factor*, ours is the Galois involution of
`ℚ(√5)` on the *root lattice* — the honest sentence is "both programmes reach the Euclidean sector by an
involution, theirs analytic, ours arithmetic", nothing stronger. (ii) The Weyl term `q² − 3q + 1` is the
polynomial their App. B would call the fold of `Φ₃₀`? — **no**: `Q₃₀(μ) = μ⁴ + μ³ − 4μ² − 4μ + 1` (notebook 04),
not `q² − 3q + 1`. Checked; no coincidence to report. (iii) Bib keys used in this section that the ledger
must carry: `gov2018` (Guevara–Ochirov–Vines), `mow2014` (Monteiro–O'Connell–White).

## 15. The Boyle side — what to lead with (Tom, 2026-09-03: "Boyle seems onboard with quasicrystal and stuff")

Lead with what is *theorem or computation on his own objects*, in this order:
1. **The fold is unique** (notebook 04): of the 35 commuting pairings of the E₈ simple reflections, one folds
   to H₄, and it is his Fig. 4 and Elser–Sloane at once **[T]**. Its Coxeter element is an E₈ Coxeter element;
   the two 600-cells are the two quartic factors of `Φ₃₀` over `ℚ(√5)`, exchanged by `√5 → −√5` **[C]**.
2. **His Lehmer number from our Cartan matrices** (notebook 04): `E₈ → E₉ → E₁₀` is `det = 1 → 0 → −1`; his
   App. B polynomial `Q(μ)` reproduced exactly **[T]**. State that we do *not* have `λ₀` from `φ`; the 0.2%
   is a near miss and we say so.
3. **The Wick rotation as the Galois involution** (Ch4 §4.5.2c; attachment 2 of the August send): the 240
   roots on two shells, field norm 16, the units of `ℤ[φ]` as the rotation entries **[C]**; then, as a
   reading, the Euclidean/Lorentzian split **[I]**.
4. **Dimension count** (his II₉,₁ vs our E₈ as its Euclidean summand): the question to him — which of the
   four inequivalent `ℝ^{3,1} ⊕ ℝ^{6,0}` splittings keeps the E₈ whose fold is the physics? **[question]**
5. **The seesaw at `n = 6`** — one sentence, **[I]**, last.
Not in: the per-colour `φ^{1/3}` reading; "the Salem number IS the golden fold".

### 12.9 The CM cells across the tower, and a characterisation of 167 (notebook 06)

**Computed (`notebooks/06_cm_cells_across_the_tower.sage`, `_out/06_….out.txt`; extends 03).**

| p | p mod 12 | H(p) | j = 0 cell (their x = 3) | j = 1728 cell (their flat universe) | class-number-one CM curves supersingular |
|---|---|---|---|---|---|
| 23 | 11 | 3 | vertex 2 | vertex 0 | 7/13 |
| 67 | 7 | 6 | absent | vertex 0 | 5/13 |
| 107 | 11 | 10 | vertex 8 | vertex 0 | 8/13 |
| **167** | 11 | 15 | vertex 11 | vertex 0 | **10/13** |
| 197 | 5 | 17 | vertex 16 | absent | 6/13 |
| 263 | 11 | 23 | vertex 19 | vertex 0 | 8/13 |
| 349 | 1 | 29 | absent | absent | 6/13 |

- Both CM cells are present exactly at `p ≡ 11 mod 12` (23, 107, 167, 263) **[T, Deuring]**; the electron level
  loses the Gaussian cell, the tau level loses both.
- **167 is the smallest prime inert in all six imaginary quadratic fields of class number one below the
  Heegner giants** — `ℚ(√−1), ℚ(√−2), ℚ(√−3), ℚ(√−7), ℚ(√−11), ℚ(√−19)` — and it splits in all three giant
  fields (`−43, −67, −163`). Exhaustive search to 20000: the all-six primes are `167, 887, 1319, 1823, …`
  (33 of 2261, observed density 0.0146 against the expected `1/64 = 0.0156`); the pattern "all six inert,
  all three giants split" occurs first at 167 and next at 12143; the first prime with all thirteen
  class-number-one CM curves supersingular is 3167. **[C, exhaustive; the "smallest" is exact.]**
- Consequently the ten CM curves with `|D| ≤ 28` all reduce to cells at 167, and no other level of the tower
  carries more than eight. In their language: **167 is the smallest prime at which every rational CM
  cosmology of their two-sheeted family (`x = 0, 3, 63/16, 8, 36`, i.e. `D = −4, −3, −7, −8, −16`) is a
  vertex of the graph.** **[C]** for the statement on their objects.

**Tier discipline.** This is a characterisation of 167, not a derivation of physics: 167 is the first member of
a density-1/64 set — and **retraction R5** (`scratch/_global/retractions.md:86–103`, read 2026-09-03) withdrew a
σ-dressed version of this very observation ("Heegner preferential landing 7.27σ") as a Deuring tautology, noting
that 167's 6/9 is matched by 17.2% of primes; the statement here is the tautology stated as a tautology, with its
density, and the word "smallest" is an exhaustive count, not evidence — and "first prime with property X" is exactly the kind of statement the README's "never
'167 proved unique'" rule guards. It goes in the letter only as an arithmetic fact about which level their
CM cosmologies live on, beside the thesis's own selection (the golden cascade `23 → 67 → 107 → 167`, Theorem
1.6.L — to be quoted from the tower locator's map, not from memory), and never as "why 167". Any link to the
"first-motion level" reading is **[I]** and waits for that map.

## 16. Where we start — the physical substrate and the published work under it (locator map, 2026-09-03; pointers, not reads)

**STATUS: locator anchors. The four Ch4 §4.1 sections below are to be read whole before the write-up's
"where we start" page is written; §5.5.5 and §12.1.3 are already read whole (§13.10, §13.4).**

**The starting chain, in the thesis's order (section header → first claim → tier → receipt).**
1. `04_substrate/chapter.md:116` §4.1.2 "The formal anchor — why d = 8": `r₊/a = 1/√(d−3)`; "only at d = 8 is
   the extremality ratio the golden 1/√5" **[T]** (`lean/Framework/Substrate/KerrExtremalityGolden.lean`).
2. `:170` "The finite-spin mechanism" and `:817` §4.1.6 (Kerr–Schild profile at the BPT radii): AHH-O'Connell
   2020 — the minimally coupled spinning amplitude exponentiates, `(1 + q·a/2S)^{2S} → e^{q·a}`; the
   framework reads `Z_B = 6`, `Z_A = 12`, and the Gaussian correction `e^{−x²/Z_A}` off the finite-spin
   expansion **[T for AHO; I for the readings]** (`02_ahh_finite_spin.sage`, `06_kerr_schild_profile.sage`).
3. `:969` §4.1.8 "The cell's 2D shadow — the Fano fingerprint and the orbital origin of the curves": ordinary
   curves have commutative endomorphism rings, supersingular ones non-commutative; "supersingular orbits
   are the orbits inside the ergosphere" **[I]**; continues at `05_…/chapter.md:558` §5.2.4.
4. `:1183` §4.1.9, "The cells are BPS attractors — the mechanism behind the arithmetic" (~`:1280`): Moore 1998
   — attractor varieties are arithmetic (CM) **[T]**; FKS 1995 **[T]**; `12_…/chapter.md:281` Route 3.
5. `05_brandt_hamiltonian/chapter.md:93` §5.1 the Brandt matrix as "a lookup table of arithmetic neighbours"
   **[C]**; formal anchor §5.1.2 `:116`.
6. `05_…/chapter.md:2501` §5.5.5 Theorem 1.6.K (read whole, §13.10); background is **Ch2 §2.10**
   (`02_…/chapter.md:846`, subsection `:930` "The conformal primon gas, reached top-down from the Big Bang"),
   not "§2.5" as the prose at `05_…:2596` says (flag 13).

**Arkani-Hamed, three papers, what is used and what is derived.**
- AHH 2017 (`ahh2017`, 1709.04891): the massive-spin little-group formalism and the no-go bound on
  minimally coupled spins; `04_…:1196–1214` "the no-hair theorem IS minimal coupling" **[T + I]**;
  `08_…:1259` Jacobi-identity forcing on `f^{abc}` **[T]**; `11_…:485` spin-statistics sign **[T]**.
- AHO 2020 (`aho2020`, 1906.10100): Kerr IS the minimally coupled amplitude; exponentiation; Newman–Janis
  as the Fourier image; rapidity doubling `w → 2w`. Used at `04_…:116–192, 817–895, 1183–1443`,
  `12_…:231–282` (Route 1), `10_…:961–965` (UV-cutoff row). Derived on top: `Z_B, Z_A, α⁻¹ = 144 − 7` **[I]**,
  gauge depth `107 → 214` **[I]** (`GoldenSpectrumGravity.lean`).
- GOV 2018 (`gov2018`, 1812.06895): `e^{k·a}` truncation at order `2s`; `J = 2S`; `04_…:1214–1230, 2854–2857`
  (Newman–Janis shift `= σ₁φ` **[I]**), `12_…:251–257` (the second factor of 2, open problem).
- Cosmohedron (Ardila-Mantilla–Arkani-Hamed–Figueiredo–Vazão 2026, 2603.03425): `04_…:430–459`, Catalan
  matches `C₃ = 5, C₄ = 14, C₇ = 429` **[C]**; the READ note says "NOT a forced bridge". **No bib key** (flag 12).
- Adjacent apparatus: `mow2014` (Kerr–Schild double copy), `kmoc2018` (classical impulse from amplitudes),
  `newmanjanis1965`.
- NOT in the thesis: amplituhedron, cosmological collider (grep-exhaustive).

**Hartnoll, three papers, what is used and what is derived.**
- Hartnoll–Yang 2025 (`hartnoll2025`, 2502.02661): the conformal primon gas `∏_p L(f, s)` from the BKL
  billiard quantised à la Wheeler–DeWitt. Used: Ch1 `:17`; Ch2 §2.10 `:930–1117` (background); Ch4 `:419,
  1274–1278, 3769–3811` (vacuum as a Fock space of 15 oscillator modes **[I]**); **Ch5 §5.5.5 Theorem 1.6.K
  [T]**; Ch6 `:775–800` (level-197 gas **[I]**); Ch7 `:3214–3262` (Dirac two-block split = condensing/frozen
  **[I]**); Ch12 `:751–799` (the Krein split of the gas **[C]**, `hartnoll_yang_krein.sage`); Ch13
  `:1063–1272` (Möbius `μ(n)` as `(−1)^F` with `U₁₆₇` **[I]**); Ch15 `:472–481`. **Falsified sub-claim, recorded:**
  the naive mapping `ω_p = log p` fails at 100% relative error (`11_…:1811`, `13_…:1503–1668`) — the
  discrete→continuum dictionary is non-trivial and unbuilt.
- De Clerck–Hartnoll–Yang 2025 (`dchy2507`, 2507.08788): BKL billiards over Bianchi groups; `04_…:3077–3093`
  Stage-2 hexagonal-sheet match **[I]**.
- Blacker–Hartnoll 2026 (`blacker2026`, 2604.02514): holographic banners; `11_…:1711–1719` and Ch13 §13.1.21
  `:1134–1153` "the Gram block IS the banner matrix" **[I, Ch13 raw]**; `13_…:1249–2612` mixing time.
- BKL apparatus keyed: `bkl1970`, `damourhenneaux2003`, `damour2002` (E₁₀!), `spector1990` (Möbius as
  fermions).

**What this gives the write-up.** The opening page can be written as: *extremal Kerr in d = 8 is the golden
cell (theorem); AHH-O'Connell make it the minimally coupled amplitude (theorem); the ergosphere makes its
orbits supersingular (reading); Moore/FKS make its horizon moduli arithmetic (theorem); the Brandt matrix is
the resulting operator (computation); Hartnoll–Yang's end-of-time gas is its zeta (theorem).* Six sentences,
four theorems, one reading, one computation — and the reading is where their programme's mechanisms
(the mirror at the bang, the free boundary, the BKL exclusion) could take over.

### 13.15 READ WHOLE — Ch4 §4.1.2 and §4.1.9 (`04_substrate/chapter.md:116–192, 1183–1439`, 2026-09-03)

**§4.1.2.** Equal-spin Myers–Perry extremality `r₊/a = 1/√(d−3)`; golden (`1/√5 = 1/(φ + 1/φ)`) iff `d = 8`
**[T, elementary]** (`KerrExtremalityGolden.lean`, `golden_only_at_d8`); the table `d = 5, 8, 16, 24, 32` with
`D = 2, 5, 13, 21, 29`; spin-axis counts `{3, 7, 11, 15}` (`spin_axis_tower`). "The golden ratio enters the
framework at the substrate level … *before* any arithmetic." The finite-spin mechanism: AHO exponentiation
`(1 + q·a/2S)^{2S} → e^{q·a}` **[T]**; at `S = n_c = 3`, `Z_B = 2S = 6`, `Z_A = 4S = 12`, the Gaussian
`e^{−x²/Z_A}`, and `α⁻¹ = Z_A² − S₁₆ = 144 − 7` **[I]** (receipts 01, 02). §4.1.3 (first lines): SO(7) rank 3 —
three spins **[T]**; `U(1)³ → U(3)` isometry enhancement at equal spins (Emparan–Reall 2008 §4.3;
Gibbons–Lü–Page–Pope 2005) **[T]**; "three spins = three colours" **[I]**.

**§4.1.9.** AHH 2017 no-go: spin `> 1` unitarity forces minimal coupling; only spins `0, ½, 1, 3/2, 2` couple to
gravitons **[T]**. AHO 2020: the minimally coupled amplitude is the Kerr amplitude **[T]**; "cell = elementary
particle is AHH + AHO read backwards" **[I]**. GOV 2018 exponentiation, Newman–Janis as spin exponentiation
**[T]**; the E₈ structure factor `Σ e^{q·α/m}` with isotropic quadratic coefficient `240/8 = 30 = h(E₈)`
**[T for the sum; I for the isotropy reading]** (`CellAmplitudeAnchors.lean`). KMOC 2018 **[T]**. MOW 2014
Kerr–Schild double copy `k_μ → k_μ k_ν` = rapidity doubling **[T]**; depth `107 → 214` **[I]**; the profile's
polar value `8/17` at the retrograde photon sphere **[C]** + Breit reading **[I]**. **Cells do not evaporate:**
`T_H = 0` exactly at extremality **[T]**; near-extremal evade evaporation bounds (Pacheco–Kiritsis–Lucca–Silk
2023) **[T]**. Mummery–Silk 2025 retrograde-disk accelerator at the BPT radii, `ΩM = 1/26 = 1/(2N₊)` **[T + I]**.
**The primon gas has three independent routes:** Julia 1990 (analytic number theory), Hartnoll–Yang 2025
(top-down from the BKL singularity), ours (bottom-up from the cell) — one object by Theorem 1.6.K. **BPS
attractors:** FKS 1995 (horizon moduli fixed by charges) **[T]**; Moore 1998 (attractor varieties arithmetic;
`N(D) = h(D)`) **[T]**; BDL distillation to GHZ **[T]**; "primons are BPS attractor configurations" **[I]**.
Three consequences: (1) "each vertex of `B₂(167)` carries a Heegner-discriminant label (Ch5 §5.2) — the
supersingular j's ARE Moore's CM attractor moduli reduced mod 167" **[I]** (the −43/−67/−163 caveat of flag 6
applies here too); (2) `Σ h_p = 48` **[C]**; (3) Kerr/CFT at `c = 12` is an RCFT by Moore §10 **[I]**. BDL
qubit dictionary (`56 = 7 × 8`, seven qutrit sectors) **[I]**; Bekenstein `√n` mass test negative **[C]**; Coldea
2010 `E₈` in CoNb₂O₆ (experiment). **"What we claim and what we do not"** (`:1430–1439`): the amplitude
results, `T_H = 0`, and Mummery–Silk are theorems; "that the vacuum is a crystal of extremal Kerr primons is
the framework's physical hypothesis, multiply motivated … but not derived from a deeper theory. We do not
claim to have proven that nature must be this crystal."

**For the write-up's opening page.** Quote `:1430–1439` nearly verbatim as the first paragraph. Then the
six-sentence chain of §16 with its tiers. The one place their programme enters this chain is the reading at
step 3 (ergosphere → supersingular), which is the one step that is not a theorem — the mirror at the horizon
(their black mirror; our W) is what a mechanism there would look like.

### 13.16 READ WHOLE — Ch4 §4.1.6, §4.1.8, §4.1.8b (`04_substrate/chapter.md:817–895, 969–1182`, 2026-09-03)

**§4.1.6.** Kerr–Schild profile `φ = 2r̃/(r̃² + cos²θ)` at the BPT radii `{1, 2, 4, 9}` **[C]** (receipt 06);
`φ(4M, pole) = 8/17 = rank E₈ / H(197)` **[C]**, reciprocal read as the Breit correction **[I]**; the AHH
two-term amplitude `e^{w}e^{−q·a} + e^{−w}e^{+q·a}` as prograde/retrograde **[I]**; the double copy `k → kk`,
`w → 2w`, depth `107 → 214` **[I]**.

**§4.1.8.** The Fano drawing as the `[111]` shadow of the cell **[I]**; element-by-element table **[I]**; the
curved seventh line as the frame-dragging non-commutativity **[I]**. **"The orbital origin of the supersingular
curves"** — equatorial Kerr orbits are genus-one curves; the 15 supersingular curves are "the cell's 15 stable
orbital topologies", a 2-isogeny an orbital period-doubling, `B_ij` the number of period-doubling paths
**[I]**; *"supersingular orbits are the orbits inside the ergosphere, where frame-dragging forces the
angular-momentum algebra to be non-commutative — exactly the quaternionic structure the supersingular
endomorphism ring records"* **[I]**; the split `1 + 2 + 12` as photon orbit / chirality pair (Galois swap =
`[111] → −[111]`) / trapped matter orbits **[I]**. Two half-ellipsoids: prograde ISCO `M`, retrograde `9M`
(BPT 1972), gap `8 = rank E₈` **[C]** (`KerrOrbitStructure.lean`); honest note that the ISCO surfaces are only
leading-order ellipses; **open:** realising `|Aut(Fano)| = 168` as the cell-projection symmetry group. Tower in
Fano language **[I]**; equivalence principle as Bannai–Sloane 7-design uniformity **[T + I]**.

**§4.1.8b.** `240 = 15 × 16` **[C]** (script 17); the surgery distributes roots: shed `{0, 11, 12} × 16 = 48`
"three generations", core `12 × 16 = 192` **[I]**; the shed vertices have `|Aut| = {4, 6, 2}`, product 48
**[C]**; independent-set partition of the 240 roots into 15 blocks of 16 with zero internal edges **[C]**
(script 19); per-type neighbour count `56/14 = σ₁` **[C]**; inter-block coupling exactly `σ₁(J − I)` — "the
substrate is the stage; `B₂(167)` is the play": the specific Brandt pattern is arithmetic, not root geometry
**[C]** (script 20); the Bekenstein chain `240/15 = 16 → 4 bits → 1/4 → 24 → 47` **[I]**, called the "fourth
route to 1/4".

**Consequences.** (i) In the thesis's own reading, their flat universe (vertex 0, `|Aut| = 4`) and their `x = 3`
universe (vertex 11, `|Aut| = 6`) are two of the three "generation" vertices the flow sheds — record beside
§12.6/§12.9; **[I]** throughout. (ii) The step "orbits inside the ergosphere are supersingular" is the single
non-theorem link in the starting chain, and the thesis says so; the letter offers it as the place where a
horizon mechanism (their black mirror; our `W`) would enter. (iii) Flag 14: §4.1.8b's table writes the core as
`{1,…,14}`; the core is the 12-vertex set `{1,…,10, 13, 14}` (§4.6.6).

## 17. The tower and the ladder — 167 is one rung (locator map, 2026-09-03; pointers, not reads, except where marked)

**Tower.** Golden cascade `23 → 67 → 107 → 167` with `dim B₂(p) = H(p) = 3, 6, 10, 15` = triangular numbers `T₂…T₅`,
steps `+3, +4, +5 = (n_c, σ₁, S)`, 167 the `T₅` apex; after 167 the cascade "transitions to generalized pentagonal
numbers" (`05_…/chapter.md:2078–2106`, §5.4.4b **[C]**, receipt 160). Readings seed / spacetime / `n_e` / vacuum
(`04_…:4433–4441`). Particle levels `197, 263, 349` selected by the point counts of `E₁₉₇` (Cremona 197a1) at
`167, 263, 349` (§5.4.5 `:2175–2212` **[C]** + **[I]**); Dirac-resonance residues `{11, 5, 11, 1} mod 12` (§7.4
`:1071–1098`, `DiracResonance.lean`); `{167, 263} ≡ 3 mod 4` inert, `{197, 349} ≡ 1 mod 4` split — "a reciprocity
theorem" (`:2213–2227`, `LevelSignatureTower.lean` **[T]**). **No Lucas/Fibonacci selection rule exists** for the
particle primes (locator, exhaustive). **What 167 is:** the `T₅` apex **[C]**; "the most Lorentzian level of the
tower" (exterior length 6, `04_…:4403, 4450–4454` **[C]** + **[I]**). **Retraction R3** (`retractions.md:49–63`):
the genus-14-alone selector for 167 is withdrawn; the composite six-condition selector of §5.4.2 replaces it.

**Ladder (register: exists, structured, not paraded).** `n_e = Z_A n_c² − 1 = 107` by three routes; `n_μ − n_e =
144/13`, `n_τ − n_μ = 305/18`; saturation `n_τ^{sat} = Z_A + Z_B − 1 = 17` read as forcing three generations
(`07_…:835–865`, `LeptonPhiDepth.lean`); proton `σ₃ Q_b'(1) = 34 × 54`, `Q_b'(1) = 2 dim J₃(𝕆)` only at 167
(`:407` **[C]**); Koide `K = 2/3` to `9 × 10⁻⁶` "as an output, not fitted" (`:888–899` **[C]**; Ch13 §13.6.4
"explicitly not a theorem"); **quarks are inter-plane edges** — all in-plane submatrices exactly zero
(`:1621–1670` **[C]** + **[I]**); the `φⁿ m_e` quark reading is superseded and lives only in a receipt never cited
by the chapter — its prohibition is in `turok_send/README.md:121`, **not** in `retractions.md` (flag 17); glueballs
`N ∈ {7, 8, 11, 12}` (`09_…:304–323` **[C]**); `α_G = φ⁻²¹⁴·25/27` 0.06% and `m_Pl = m_e φ¹⁰⁷√(27/25)` 0.03%
(`12_…:104–122` **[C, postdiction]**; README: "never lead with them"); PMNS `θ₁₂ = arcsin√(4/13)`,
`θ₂₃ = arcsin√(11/20)` (`07_…:1418–1440` **[C]**); `Ω_DM/Ω_b = 16/3`; `g_A = 65/51`.

**What carries across levels (the letter's table; sources in the locator report, receipts as named there).**

| quantity | 23 | 67 | 107 | 167 | 197 | 263 | 349 |
|---|---|---|---|---|---|---|---|
| `dim B₂(p) = H(p)` | 3 | 6 | 10 | **15** | 17 | 23 | 29 |
| genus `g(X₀(p))` | — | — | — | 14 | 16 | 22 | 28 |
| Krein signature of `T₂`, index | (2,1), +1 | (3,3), 0 | (5,5), 0 | (8,7), +1 | (9,8), +1 | (11,12), −1 | (15,14), +1 |
| horizon `q_H` / exterior length | 11 / 4 | 2 / 0 | 2 / 0 | **17 / 6** | 7 / 3 | 2 / 0 | 13 / 5 |
| `tr W_p` (= #𝔽_p-rational ss curves) | 3 | 2 | 6 | 11 | 5 | 13 | 7 |
| `(N₊, N₋)` of `U_p` | — | — | — | (13, 2) | (11, 6) | (18, 5) | (18, 11) |
| `h(ℚ(√−p))` | — | — | — | 11 | 10 | 13 | 14 |
| orientation module dim, `(#+1, #−1)` | — | — | — | 42, (6,7) | 49, (8,8) | 66, (10,11) | 87, (15,15) |
| `det B₂(p)` | — | — | — | −27 | 156 | (not stated) | 48 |
| both CM cells present (nb 06) | yes | no (j=0 absent) | yes | yes | no (1728 absent) | yes | no (both absent) |
| class-number-one CM curves ss (nb 06) | 7 | 5 | 8 | **10** | 6 | 8 | 6 |
| Ricci-flow surgery core / shed | 2 / 1 | 6 / 0 | 10 / 0 | 12 / 3 | 15 / 2 | 21 / 2 | 27 / 2 |
| Münch W monotone | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ | ✓ |

(The surgery row is from §4.6.6 `:3988–3996`, read whole in §13.12; the CM rows from notebook 06; the rest from
the locator's anchors, to be re-read at their lines before the letter quotes them.)

**Honest-status anchors (Ch13):** `:4072–4091` tier ledger ("computation-grade: the mass spectrum to ppb";
"retracted: all in retractions.md"); `:4116–4123` "no integer is fitted; the constants are outputs"; `:4179–4198`
three classes, Koide "explicitly not a theorem", Conjecture C3 open.

**Flags:** 15 — `05_…:2211` and `07_…:868` cite "§5.4.7", no such header exists (content at `07_…:867–886`);
16 — `det B₂(263)` is never stated; 17 — the `φⁿ m_e` quark prohibition is a README rule, not a registry entry.

### 13.17 READ WHOLE — Ch5 §5.4 (`05_brandt_hamiltonian/chapter.md:1842–2294`, 2026-09-03)

**What it says.** §5.4.1 the question ("why specifically 167?"). §5.4.2 the six conditions with the 163 A/B:
(1) `p ≡ 11 mod 12` — both special curves supersingular (`Prime167Forced.lean`); (2) `h(−167) = 11 = β₀` vs
`h(−163) = 1`; (3) `T² + T − 1 | charpoly`; (4) wild `S₁₂` orbit vs `5 ⊕ 7`; (5) genus 14 = dim G₂ vs 13; (6) cavity
lock `N_{B₆} = 144` among `{167, 173, 181}` = `{144, 159, 141}`, plus the `(2, 12)` vs `(4, 10)`, `(5, 9)` split
**[C each; the "strongest single argument" is marked I for the strength]**. §5.4.2b: CM/wild split `11 + 4` at
167 vs `2 + 12` at 163, the golden factor on the four wild strings; automorphism census `{6: 1, 4: 1, 2: 13}`; trace
`4 = 3 + 1` with the cuspidal 1 on the `ℓ = 2` CM discriminants `{−4, −7, −8}` **[T for the integers; I for the
crystal/self-loop reading]**. §5.4.3 Theorem 1.6.L as the composition, with the explicit "we do NOT claim" list
(no enumerative survey; conditions not shown minimal; degree 2 not forced). §5.4.4 Borcherds–Heegner (seventh
witness, open). §5.4.4b the golden cascade `23, 67, 107, 167` (dims `T₂…T₅`), pentagonal transition, tunnelling,
the φ-closure primes `{5, 11, 47}` with `a₄₇(f₆) = 7 = b` **[C]** and its cross-chapter reading **[I]**. §5.4.5 the
`E₁₉₇` curve route: FCC point counts select 197a1 uniquely (good reduction at 2, 3, 5, 7); its counts select the
tower; mod-4 reciprocity split **[T]**; Euler-product mass/mixing split, Coxeter-pair products
`{7, 9, −12, 16}`, Sym² values ten for ten **[C]** + **[I]**; the "§5.4.7" pointer is dangling (flag 15).

**Consequences.** (i) Condition 1 *is* the CM-cells congruence of notebooks 03/06; §12.9's "smallest prime inert
in six fields" is a strengthening of Condition 1 to the six small class-number-one fields, enumerative to 20000 —
which is exactly the kind of statement §5.4.3 says the thesis has not made for the six conditions. Written into
the write-up §5 as a witness, not a proof. (ii) The write-up quotes the "we do NOT claim" list. (iii) Retraction R3
(genus-only selector) is acknowledged in §5.

### 13.18 READ WHOLE — Ch13 §13.1.4 (`13_engagements_open_conclusions/chapter.md:90–224`, 2026-09-03)

**What it says.** Framework primes `{2,…,17}` are the first seven Ogg/Monster primes; all 15 Ogg primes are
framework-identified (`AllFifteenOggPrimes.lean`); `196883 = 47·59·71`; the `ζ(−n)⁻¹` ladder hitting framework
integers at `n = 1, 3, 5, 7, 9` and breaking at `n = 11` via 691 **[T for ζ-values; I for readings; register: out]**.
**Ogg's theorem [T]:** `g(X₀⁺(p)) = 0` ⇔ `p | |𝕄|`; contingency 15/15 framework-identified, 0 non-framework
genus-0 (`46_T2_seventyone_knee.sage`); the four levels have `g(X₀⁺) = {2, 6, 5, 11}` = `{σ₁^{(b)}, Z_B, S, β₀}`
(= `N₋` of notebook 05, sum 24). "Rings pure" cavity reading **[I]** (`09_cavity_resonance_ogg_primes.sage`); the
golden-even-sector scan `{107, 167, 191, 251}`, all `≡ 11 mod 12`, necessary not sufficient **[C]**; open problem
"derive the Ogg spectrum from a resonance principle". **σ caveats stated by the thesis itself:** the Monster's
own `ω = 15` is 4.64σ (the Monster's property), the framework–Monster match is `≈ 1.6σ` against 85% density
(`02_mobius_fermion_and_monster_match.sage`) — "the exact statement remains the Ogg genus-0 containment, not the
binomial excess". Three Monster primes tag sectors (`47` thermal, `59` binding, `71` strong) **[C]** + **[I]**,
explicitly "not a Monster-symmetry claim (R5)".

**Used in the write-up (§5, v0.3):** Ogg's theorem, the 15/15 containment with the 1.6σ caveat, R5's Conway-not-Monster
sentence, `g(X₀⁺(p)) = N₋(p)` at the four levels (167 not an Ogg prime *because of* the golden pair), the
`{107, 167, 191, 251}` scan, Witten's `c = 24` (Route 2, §13.4), the Golay `[24, 12, 8]` (§13.6). **Not used:** the
`ζ(−n)` ladder, the sector-tagging of 47/59/71 (vocabulary density; register). Bib: `ogg1975` — see grep result.

### 13.19 READ WHOLE — Ch10 §10.3.1–10.3.3 (`10_sm_lagrangian/chapter.md:817–884`, 2026-09-03); notebook 07

**What it says.** §10.3.1 "the Dirac operator is not inside one E₈ node — it is the hopping between cells" **[I]**;
`E(0) = 12 = Z_A`, `E ≈ Z_A − 4|k|²` **[C]**. §10.3.2 Wilson–Dirac `a → 0`: light cone to `10⁻⁶`, doublers lift,
`κ_c = 1/24` **[C]**; "the Minkowski (1,3) is in the invariants, not the eigenvalues" (memory: do not re-open).
§10.3.3 `Cl(1,3)` from the four chiral vertices `{0, 1, 2, 11}`: `B[0,1] = 2 ≠ B[1,0] = 1`, `B[11,2] = 3 ≠ B[2,11] = 1`;
`B_ij w_j = B_ji w_i` makes the weighted operator self-adjoint while the unweighted one is chiral **[C]**;
`A = (B − Bᵀ)/2`, `A²` diagonal with `{−1, −1, −¼, −¼, 0¹¹}`; weight ratios `2:1` and `1:3`, product `2/3` **[C]**;
Kerr prograde/retrograde origin **[I]**.

**Notebook 07 (`_out/07_….out.txt`) — a clean negative for the "first hopping level" framing as a walk-weight
statement.** Self-loop fraction `tr/3H` = `0.222, 0.056, 0.033, 0.089, 0.020, 0.029, 0.034` at
`23, 67, 107, 167, 197, 263, 349`; vertices with loops `2, 1, 1, 3, 1, 2, 2`; `|Aut|` census `{2:1, 4:1, 6:1}`,
`{2:5, 4:1}`, `{2:8, 4:1, 6:1}`, `{2:13, 4:1, 6:1}`, `{2:16, 6:1}`, `{2:21, 4:1, 6:1}`, `{2:29}`; loopless edges
`2, 7, 13, 19, 24, 32, 42`. Only the seed 23 is loop-heavy; 67 and 107 are *more* hopping-dominated than 167.
So Tom's 2026-08-31 framing ("self-loop-dominated below 167; first sparse, almost-free level at 167") is not
borne out by this measure; what *is* first at 167 is the full content (both seeds + the cuspidal loop, trace
`4 = 3 + 1`; the golden pair; the cavity lock). Written into the write-up §5 with the numbers and the mechanism
reading attributed as a reading. (A closed-walk column was removed from the script: its convention disagreed
with the thesis's `N_{B₆} = 144`; the receipt for that number is `11_…/sage/41`, not this notebook.)

### 13.20 Notebook 08 — the Hecke operators `T_q`, `q = 2…13`, at 167 (`_out/08_….out.txt`)

Every `T_q` commutes with `T₂` and `U` **[C]**; `T₂` has simple spectrum so each `T_q` is a polynomial in `T₂`
**[T]** — the finite form of their "one coupling" (synthesis §6). Table reproduced exactly against the thesis (Ch9
§9.1.2c–d, Ch4 §4.5.2c, Ch11 §11.6.8b, all read whole): orbit-a factor `x² + x − 1` (q = 2, 3), `(x+1)²` (5),
`x² + 5x + 5` (7 and 13), `x²` (11); `a_q(f₆) = 1/φ, −φ, −1, 1/φ − 2, 0, −φ − 2`; norms `−1, −1, 1, 5, 0, 5`
(sum over the four forces `= 4 = σ₁`); Hashimoto `7, 11, 16, 3, 44, 27`; gaps `(√q−1)²` and actual gaps
`0.36, 0.64, 1.79, 3.19, 5.98, 7.78`; Weyl `−1, 1, 11, 29, 89, 131`; `R(q) = −2, 0, 12, 34, 89, 136`; Krein
signatures `(8,7), (9,6), (8,7), (8,7), (7,6)+2 zeros, (8,7)` (index `1, 3, 1, 1, 1, 1` as §11.6.8b);
`tr T_q = 4, 6, 8, 14, 12, 18`; multiplicativity exact; profile `g₀₀ = 0.975, 0.921, 0.775, 0.601, 0.209, 0`.
New datum (not in the thesis text read): the orbit-a factor at `q = 13` is again `x² + 5x + 5` with the *other*
root pairing (`a₁₃ = −φ − 2`), i.e. `a₁₃ = σ(a₇)` — the Galois conjugate; recorded, not built on. Written into the
write-up as §2b (v0.5).

## 18. E₈ — the Lie algebra layer (locator map + reads, 2026-09-03)

**Read whole:** Ch8 §8.2.1–8.3.4 (`08_gauge_group_fcc/chapter.md:600–933`), Ch3 §3.4.1–3.4.2 (`:255–292`),
old `thesis/chapters/ch1_vacuum_part1.md:1288–1302` (T16 audit: Lehmer polynomial, PSLQ independence of λ₀, φ, 1;
DHN E₁₀ = Boyle's II₉,₁), `fresh_derivation/30_dimensional_reduction/FINDINGS_dimensional_reduction.md:70–90` (the
branching staircase, gates G1–G6 THEOREM), old `thesis/chapters/ch1_vacuum_part2.md:325–345` ("no 9th Coxeter
exponent" three-generations reading, with its refined selection rule).

**What thesis_final says (tiers as written).** `248 = (52,1) ⊕ (1,14) ⊕ (26,7)` **[T, Lean]**; `248 = 144 + 104`
cavity decomposition with the Singh comparison **[C]** + **[I]** (register: the "15-digit α" sentence there is
excluded from the letter); `F₄` matter / `G₂` gauge **[I]**; the Borcherds obstruction = `G₂` **[I]**;
**Farnsworth–Boyle 2015** octonionic spectral action → `G₂` gauge theory **[T]** (a Boyle contact not previously in
the letter); magic-square right column **[T dims; I positioning]**; Barton–Sudbery triality corner **[T]**; `C₃` vs
`SO(8)` triality — **Open Problem** (`open:c3-as-so8-triality`), directly against Boyle 2020's three-generation
route; Cayley–Dickson/Hurwitz and McKay `{24, 48, 120}` **[T]**; `240 = 72 + 6 + 162` **[Lean]**; `27 = 11 + 16`
**[T for the CM span; I]**; **72/72 is not a duality** (honest negative, `01_seventytwo_not_a_duality.sage`);
SO(10) reading `72 = 40 + 16 + 16`, the three-`E₇` classification `{40, 96, 66, 38}`, the Brandt-sector
correspondence `240 = 1·40 + 2·16 + 12·14`, the particle table **[C counts; I assignments]**; Viazovska **[T]**;
Coxeter rings and `m ↦ 7m` **[T]**.

**Old-but-not-carried, now in the write-up §6b:** the four-step staircase as one table; the Lehmer polynomial with
the PSLQ non-relation (the arithmetic ground for withdrawing `φ^{1/3}`); the "no ninth exponent" reading (marked as
earlier text). **Bib:** `viazovska2016`, `bannai1981`, `conwaysloane1999`, `coxeter1973`, `dechant2013/2016/2016b`,
`damour2002`, `damourhenneaux2003`, `borsten2012/2015`, `duboisviolette2016`, `marrani2020`, `lisi2007`,
`farnsworthboyle2015` (check), `wybourne` (check); **no key** for Baez 2002, Adams, Bourbaki (flag 18).

## 19. Loops — their three loops and our ladder (locator map + reads, 2026-09-03)

**Read whole:** Ch9 §9.5.1–9.5.7 (`09_…/chapter.md:947–1229`), Ch10 §10.1.5 (`:391–412`) and the Feynman-rules table
(`:118–140`); the Banach receipt header (`fresh_derivation/220_continuum_derivative/151_discrete_qed_via_banach.sage`:
`δ_{e,g2} = Σ c_k/240^{k+1}`, the vacuum-digit scheme). **Web-verified:** Volkov 2024, arXiv:2404.00649 / PRD 110
(2024) 036001, `A₁^{(10)} = 5.891(61)`, "5σ discrepancy with AHKN" in the abstract. **Grep-exhaustive on the 15
paper text layers:** no "double copy", "BCJ", "Carrasco", "KLT", "color-kinematics", "Kerr-Schild" (the only
"Kawai" hits are unrelated bibliography entries).

**What the thesis says (tiers as written):** the Banach polynomial `qP' + μqP − (144 + δ_e)P = 0` at `B₂(197)`,
`a_e` to 15 digits **[C]** — inputs `α`, `288`, `δ_e` (vacuum digits); `C₁ = 1/N₋` **[C]**; `C₂` to `10⁻¹⁶`, backbone
`197/144`, the cubic-fourfold/Hassett/KKS level-27 CM motive with the source's own correction (√−3, not √5) **[T/C/I]**;
`C₃`: four CLEAN (17101 = 49·349; 139; 298; 83/72), two open (43, 239), the `{2,3,5}` denominator rule, full `C₃`
to `2.7e−16` **[C/I/open]**; `C₄` direct 91% with the 9% attributed to non-QED content **[C/I/open]**;
`C₄/C₃ = −φ` 0.05% and the ℙ⁷[4] Picard–Fuchs reading **[C/I]**; `C₅ = −n_c C₄ ≈ 5.74` **[prediction]**, "excludes
Aoyama 2012 at 42.8σ" (superseded comparison — flag 22), "sharpened 5.8906" **[retracted]**; polylog-argument test
8/8 **[I]**; loop hierarchy **[I]**; §10.1.5 "renormalisation is the Banach cycle — no infinities" **[I]** with the
Deligne-bound convergence **[T/C]**; the Feynman-rules table **[C/I]**; Matsuura–Ohta **[T]**.

**Written into the write-up §7b (v0.7), per Tom ("backwards from his work to mine, go deeper"):** their calculation
→ our audit → layer 1 Feynman rules → layer 2 the Banach cycle (no `Z`'s) → layer 3 the ladder with inputs stated
and tiers → layer 4 the contacts (the 7; the Gram determinant; finiteness in opposite directions) → the double copy
(absent from their papers; BCJ as the shape of their §5 sentence; `Z_B² = 36 = n'₀`). Questions 11–12 added.

### 19.1 The double copy on their side — three literature-grounded leads (2026-09-03, web-verified)

Tom: "I'm wondering if the double copy in their work helps them." (1) Conformal gravity = `(DF)² ⊗ YM`
(Johansson–Nohle 2017, arXiv:1707.02965; the `(DF)²` field is dimension-zero with wrong-sign-propagator modes);
quadratic gravity via higher-derivative QCD double copy (JHEP 03 (2022) 074). Their CFQG scalar = conformal-factor
sector of that gravity → their flat-space theory may be one gauge factor of its own gravity **[I]**. (2)
Gravitational symmetries from YM symmetries (ABDHN 2014, arXiv:1408.4434; "ghost story" 2018; Borsten review
2020) → their "gravitational Ward identity protects flat-space structure" would have a mechanism **[I]**.
(3) Galileons as NLSM double copies (CHY 2014; Cheung–Shen 2017) → Q13 **[I]**. Written into write-up §7b;
question 11 sharpened with the `(DF)²` sub-question.

### 13.21 READ WHOLE — Ch11 §11.2.4 (`11_qm_brandt_arithmetic/chapter.md:140–270`, 2026-09-03)

**What it says.** Ward = row sum `B·1 = (q+1)·1` at every vertex and level; `P = B/(q+1)` stochastic (Eichler ≥ 0,
Ward Σ = 1) **[T]**; (a) Markov **[T]**, (b) Born: unitarity in the weight metric, `Σ|⟨j|U|i⟩|² = 1` **[C]**, (c)
OS-3: `P_s^{2k} = (P_s^k)ᵀP_s^k ⪰ 0` for the *symmetrised* `P_s`, not the raw `P` **[C/T]**; "time and probability
are one conservation law" **[I]**; **the Krein generalisation (Turok):** `p = tr(S†P_f S P_i)` positive iff `S` is
Krein-symmetric — "the same conservation law in two metrics" **[I]**; the magic angle: `c = sec²θ`, Born `1/q = cot²θ`,
time fraction `cos²θ = 1/(q+1) = {1/4, 1/12}` at `q = 3, 11` = Bekenstein and Connes `ξ₀` **[C]** (script 50); the
normalised Ricci flow conserves the Born/Ward normalisation **[C/I]**; the Krein split of the two laws (photon
Krein-positive; golden pair straddles) **[C]**, with the withdrawn "index = time" reading still used (flag 9
extended); `W = J` (Connes real structure) fixes the photon and swaps the golden pair **[I]**; Viazovska's magic
function as "plausibly" the sphere-packing face of the same positivity **[I, explicitly not reconstructed]**.

**Used in the write-up (§2c, v0.8):** the five-structure spine table (φ⁴ / Ward / Born / Krein / entropy) with
the three sentences: one law (Ward = Born on the finite object vs two separate results on theirs); one angle
(`sec²`, `cot²`, `cos²` = 1/4, 1/12); one condition (positivity sits in the pairing on both sides: weak ghost
symmetry ↔ the weight metric). Question 13 (the Born rule as a double copy). Not used: "index = time";
the Viazovska sentence (RH/YM-adjacent; register).

### 13.22 READ WHOLE — `11_qm_brandt_arithmetic/gr_derivation.md` (123 lines; 2026-06-29 status sheet; Tom pointed to it 2026-09-03)

**What it says.** I. The spectral-action route: nine identities to Connes' F (Ch15 §15.10.10c) **[C]**; spectral
action = SM + gravity (Chamseddine–Connes 1997) **[T]**; discrete Seeley–DeWitt = walk counts `15, 20, 38, 144`
(receipt 24) **[C]**; EH = `a₂` term with coefficient 20; **R = spectral gap, r = 0.90 over 281 cells** (receipt
25) **[C]**; Lorentzian via Krein `(8,7)`, "index +1 = one time direction" (pre-withdrawal; flag 9c), 167 the most
Lorentzian (exterior length 6, receipt 27) **[C]**; Newtonian `1/r` from the lattice Green's function **[C]**. II.
`α_G = φ⁻²¹⁴·25/27` via the double copy **[established Ch12]**; bare `8π` open, gated on the cutoff Λ (script 09
renamed: it computed `reg × trace = 112`, not `8π`). III. Spectral triple: the nine matches; Krein `κ = sign(B₂)`
(the sheet uses Turok's letter κ for our J), Hilbert form `D = diag(½|Aut|)`; positivity chain `χ ≥ 0 ⟺ dW/dt ≤ 0
⟺ gap` **[T]**; open: order-one and first-order conditions, real structure, heat-kernel ↔ walk theorem. IV.
Continuum limit closed at Wilson–Dirac, open for the gravitational sector; geodesic selection rule but not the
equation; tensor structure scalar only; nonlinearity open. V. Honest status (matches write-up §9).

**Used in the write-up (§3, v0.9):** the bridge "your β-functions are the matter heat-kernel coefficients
`a₀, a₂, a₄`; our spectral-action coefficients are the substrate's, and they are walk counts" — checked on their
eq. 12: `β_{Λ/G}(12, 48, 0, 36) = 0 − 96 + 24 + 72 = 0`, `β_{1/G} = 48 − 48 + 36 = 36` (notebook 01 has the exact
nullspace). Explicitly *not* equated: their 36 (matter `a₂` at the fixed point) with our 20 (vacuum `a₂`).

### 13.23 READ WHOLE — Ch4 §4.4 and §4.3.2 (`04_substrate/chapter.md:1896–2114, 1537–1605`, 2026-09-03)

**§4.4.** Three rungs `8 → 16 → 24` = the even-unimodular dimensions (`E₈`; `E₈²`/`D₁₆⁺`; 24 Niemeier incl. Leech,
the unique rootless one) **[T]**; rootful/rootless reading **[I]**; spins `4k − 1 = {3, 7, 11}`, vertices `4k = {4,
8, 12}` (`DimensionalTower.lean`) **[T arithmetic; I identification]**; isometry enhancement `dim SU(n) = 8, 48, 120`
= McKay `|2O|, |2I|` **[T]** + **[I]**; `SU(n+1)` adjoints `15, 63, 143` **[C]**; 24D matter face `E₈³` vs Leech;
Leech kissing `196560 = 240·7·9·13` (`LeechKissing.lean`) **[T]**; laminated ladder `196560, 4320, 240, 24, 12, 6, 2`
(Conway–Sloane; `LaminatedLadder.lean`) **[T]**, "gravity reduces dimensionality" **[I]**; Castro Perelman Hopf
factorisation **[T]** + triality-3 reading **[I]**; division-algebra unit groups `6, 24, 240` and theta divisor sums
`6Σχ₃`, `24σ₁(n_odd)`, `240σ₃` (`Θ_{E₈} = E₄`) **[T]**; "the jitterbug is this descent" **[I]**.
**§4.3.2.** Fuller jitterbug `v(t) = (±1, ±t, 0)` cyclic; `t = 0, 1/φ, 1, φ` **[T]**; coordination `12 → 6 → 2 → 0`
read as BKL decrystallisation **[I]**; NN/non-NN splits `(4,7)` and `(5,6)`, `cos² = 6/7, 5/8` **[T]**; the golden
angle `360°/φ² = 137.508°` "rehabilitated on geometric grounds" but identification-grade (register: out);
spectral jitterbug triangular → pentagonal **[C]** + **[I]**.
**Boyle–Mygdalas** (`.txt:1128–1146`, footnote 7 at `:1169–1172`): fundamental roots of `II₉,₁` (10) and `II₁₇,₁`
(19) in Cartesian coordinates, Fig. 10; Conway's `II₂₅,₁`: infinitely many fundamental roots, "a copy of the
remarkable 24-dimensional Leech lattice".
**Used:** write-up §5b (v0.13) and questions 15–16. **Not used:** the golden-angle sentence; the `143 = 429/3`
photon-closure reading; the Castro triality reading.

### 13.24 READ WHOLE — Ch6 §6.1, §6.2.1, §6.2.4, §6.3, §6.4.1–6.4.5 (`06_alpha/chapter.md:74–176, 484–771`, 2026-09-03)

**What it says.** `α⁻¹` = the Banach fixed point of `β ↦ 137 + Tr[B(βI − B)⁻¹] + δ` **[T for existence/uniqueness
(Lean, `K = 3/132² = 1/5808` photon sector; full map `|f'| = 2.5e−4`); C for the value 137.035999084 in
RealField(400)]**; "α does not appear on the right-hand side". Backbone `137 = N_{B₆} − b = 144 − 7` **[T]**
(`nb6_is_144` on the matrix; `b = |Δ_orbit-a| = |1 − 8| = 7` forced by `T² + T − 1` and Deligne's sign); "137 IS
α⁻¹'s leading integer" **[I]**. Resolvent `Tr[B(βI − B)⁻¹] = βP'(β)/P(β) − 15`, exact rational; at `β = 137`:
`0.031875065404` = photon `3/134` + golden `−135/18905` + wild `0.0166280` **[C]**; first hop `4/137` is 92%;
geometry alone `137.0319` (5 digits, no fitted input) **[C]**. Vacuum digits `δ = Σ c_k/240^k`,
`c = [1, −2, 16, −8, −97, 113, 35, −26]`, the unique solution of `A·c = rhs` with `A` the `ℤ/12` DFT functional
matrix (`det A = −768 = −48·16`) and `rhs = [32, 122, 243, −625, −145, −147, 28, −125]` = `g(1), g(−1), g'(1),
g'(−1), Re g(i), Im g(i), mod3₁, mod3₂` of `g(x) = Σ c_k x^k`, each "a framework-constant constraint value"
(`DetAForcedMatrix.lean`, `alpha_digits_forced`, `alpha_digits_unique`) **[T for the linear algebra]**; the
**selection of the eight rhs values** by three rules (R1 dimensionality → `N_{B₆}`; R2 `g(1) = 2^S`; R3 frustration
conservation) is "structurally solved" with "the closed-form formalization … the residual (`open:c3-rhs-closed-form`)"
— Ch13's Conjecture C3; `137 = H + 77 + 45` second route via `E₈ → F₄ × G₂` dimensions **[I]**; `c` is an `E₈`
lattice vector **[C]**; each `c_k` a walk-count polynomial **[C]**; **non-circular cross-check:** CODATA `α⁻¹` minus
backbone minus resolvent, read in base 240, reproduces the first five forced digits; digits 6–8 are predictions
**[C + prediction]**; "no free parameters" **[T as stated]**.

**Honest reading for the write-up (§8b).** Three layers with three tiers: the backbone is a theorem on the
operator; the resolvent is an exact computation with no input beyond the matrix and reaches five digits; the
digit layer is exact linear algebra whose eight right-hand-side integers are chosen by rules that the thesis
itself lists as an open closed-form problem — that choice is the least-derived input, and the note says so; the
non-circular cross-check (five base-240 digits of the CODATA remainder) is the evidence the thesis offers for it.
Notebook 26 re-runs all three layers with inputs printed and δ = 0 as the control.

### 13.25 READ WHOLE — Ch10 §10.1.1–10.1.3, §10.2.1–10.2.2; Ch7 §7.3.1–7.3.4; Ch8 §8.1.5 (2026-09-03)

**Ch10 §10.1.** `Γ_eff(z) = −z + log P(z) + 122 log z`, `122 = 2·61` "related to the layer count" (no derivation
given); saddle `Γ' = 0` ⇔ the Banach map ⇒ `z* = α⁻¹` **[C for the location; I for "the saddle IS α"]**; BPS
attractor reading **[I]**; "the Taylor expansion IS the SM Lagrangian" **[I]** with the walk-count dictionary
**[C values]**; the Feynman-rules chain (Hurwitz; Chevalley–Schafer; Borsten–Duff; Matsuura–Ohta) **[T arrows; I
dictionary]**. **§10.2.1** Higgs as the condensate: photon = Laplacian kernel (Goldstone) **[T for the kernel]**,
phonon polynomial `Q_b(3 − W)` **[C]**, base-`Z_A` digits reading **[I]**, Higgs mechanism as IR unification (AHH)
**[I]**. **§10.2.2** `SU(2)_L` from the Atkin–Lehner split: Lie closure of the three colour-restricted operators
is `gl(15)` (225) on the full space, `gl(13)` on `V₊`, `sl(2)` (dim 3) on `V₋` **[C]** (`120/121_*.sage`);
`End(V₋) = gl(2) = sl(2) ⊕ u(1) = 3 + 1 = σ₁`; `12 = 8 + 4 = rank + σ₁` **[I]**; block decomposition `225 = 169 + 26
+ 26 + 4`, `52 = dim F₄` **[C]**; caveat: only `B_G` preserves `V±` exactly.
**Ch7 §7.3.** Mass as the remainder of `charpoly mod (T² + T − 1)`: `0`, `−93T + 59`, `−392T − 419`, `−59456T +
36688` at 167/197/263/349 **[C]**; the icosian fundamental unit reading **[T for the ring; I]**; the golden ladder
`n = 0, 144/13, 305/18` with `n_e = 107` three ways **[C arithmetic]**; saturation 17 ⇒ three generations **[I]**;
the three-Jacobian-pieces "why three" (`R₄` empty) **[C + I]**; Koide `K = 2/3` to `9e−6` "as an output" **[C]** —
**but** the source's masses are "Banach pole masses" at levels 197/263/349 (receipt `07_lepton_tower.sage`), i.e.
they carry level-specific digit inputs like the ladder (§7b), so "output" needs the inputs printed (notebook 27
does the PDG-side arithmetic; the Banach-level machinery is not re-run); `κ = 1/486` to 0.28% **[C]**; Koide's 2/3
as the `[111]` projection **[I]**; the tau four-way table (Koide, Kosinov, Wilson, framework at PDG centre) **[C]**.
**Ch8 §8.1.5.** `Z_A = 12 = 8 + 3 + 1` under `C₃` **[T for the arithmetic]**, blocks → `SU(3)_C, SU(2)_L, U(1)_Y`
**[I]**; the octonion route `SU(3) = Stab_{G₂}(e_{[111]})` (Borsten–Duff) **[T]**; the two routes as one `C₃`
**[I]**; the 12 neighbours sit in the coloured 168 **[C]**.

### 13.26 READ WHOLE — `07_mass_spectrum/SPECTRUM_DERIVATION.md` (1145 lines; Tom asked 2026-09-03 whether the Sonnet had checked it — it had not; read by me)

**What it is.** The working sheet behind Ch7's scoreboard: for sixteen particles (α, π, p, n, Λ, K, J/ψ, Ξ⁰, Ω⁻, Z, H,
u, d, s, b, Σ⁺) the backbone, the eight constraint values with their framework-constant formulas, the digit vector,
and the mass; plus the (3,4,5)/Lucas/Fibonacci scaffold, the heavy-quark Freudenthal tower (c, b, t), the W from
Sirlin, the leptons and g−2 by level, glueballs, mixing angles, "the honest seam — Conjecture C3" (twice), the quark
cascade in φ-powers, the E₈/magic-square/gauge-group section, the four forces as condensates (`tr T_q² = 50, 72, 136,
192`; cross traces 22, 22, 16, 16), the RH/YM "one theorem two readings" section (register: out), the (r, Δφ, ω)
coordinates and the quark-as-Kerr-orbit picture (u φ³, d φ⁴, s φ⁹), the meson/baryon family combinatorics, the quark
fraction ladder (15/5, 23/5, 54/5, 144/9, 56/3, 133/5), the Coxeter-exponent skeleton, the compression ladder
(in-plane edges per q; M₁ traces; Krein per q).

**Its own caveats, verbatim in spirit.** "The RHS values themselves — the 8 per-particle constraint values — are the
Conjecture C3 input"; "the quark digit arrays are from the old thesis ch2 and have NOT been independently derived
from the genuine engine"; Ξ, Ω, bottom backbones "are expressed as mod-144 decompositions whose derivation … is
[identification]"; the up quark's `g'(1) = 809` "has no clean 2-term decomposition"; the Σ⁺ digits were obtained
"from 3 known constraints … + mass constraint (PDG 1189.37)"; the g−2 sub-leading digits "are not det-A-forced";
charm needs `Z_A m_μ`, bottom and top need the Freudenthal tower or the Higgs anchor (fractions alone 2.6%, 7.3%
off). **Four quark routes coexist in the sheet** (backbone + digits; Freudenthal tower; φ-power orbits; fraction
ladder) — the README/memory rule "never φⁿ m_e" is contradicted by the sheet's own orbital and fraction sections
(flag 29).

**What is checkable and now checked (notebook 31):** the sixteen round-trips `A·c = rhs` with the same A as α's; the
masses `(backbone + Σc_k/240^k) × m_e` (Z, H on `m_p`; H in base 12) against PDG in ppm; `50/13 + δ = φ³`; the
condensate traces on the matrix. **The count a reader will make:** 16 backbones + 128 rhs integers → 16 masses.
