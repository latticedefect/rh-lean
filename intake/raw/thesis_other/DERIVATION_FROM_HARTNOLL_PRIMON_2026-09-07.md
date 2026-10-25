# Deriving the mass closure from Hartnoll–Yang's primon gas — an attempt, step by step

Date: 2026-09-07. Agent: Opus, dispatched to attempt the derivation of the framework's charged-lepton
closure from the primon-gas model of the black-hole / Big-Bang interior, with the primons taken in
groups. Nothing in this file has been applied to any chapter, note or write-up. No chapter was edited.
No commit. Nothing under `16_riemann_hypothesis/` was touched.

Terminology, per the standing steer: `s` is **cost per flip / depth in bits**, not a temperature — the
extremal-Kerr cell has zero Hawking temperature and there is no bath; `−log u = n log φ` is the cost of
one 2-isogeny step. The words "inverse temperature", "chemical potential", "Hagedorn" appear below only
inside quotations of Hartnoll–Yang, or where the framework has already adopted them with that caveat
(Chapter 4 §4.5.2d, Chapter 6 §6.1.3, Chapter 7 §7.3.1c).

**Sources read in full for this dispatch.** `Refs/papers/hartnoll2025_READ.md`; the paper
`Refs/papers/hartnoll2025.pdf` (arXiv:2502.02661v2, 7 Jun 2025; JHEP 07(2025)281) — every section,
extracted with `pdftotext -layout` and read from §1 through §7.4 and the reference list;
`Refs/papers/clerck2025_READ.md` and the primon-gas sections §5.1–§5.5, §6 and Appendix A of
`Refs/papers/clerck2025.pdf` (**arXiv:2507.08788v1**, 11 Jul 2025, De Clerck–Hartnoll–Yang, *Wheeler-DeWitt
wavefunctions for 5d BKL dynamics, automorphic L-functions and complex primon gases* — already filed,
no web fetch needed); `02_background_sm_precision/chapter.md` §§ *primon gas*, *chemical potentials*,
*conformal primon gas*, *two routes*; `05_brandt_hamiltonian/chapter.md` §5.5.5 (Theorem 1.6.K);
`THE_PICTURE_2026-09-06.md` whole; `07_mass_spectrum/chapter.md` §7.3.1 → §7.3.2 (Links 1–14, §7.3.1c);
`cell_action_lepton_audit.md` whole incl. addendum; `LEPTON_BANACH_CHEMICAL_RICCI_2026-09-06.md` whole;
`CONNECT_CH10_OPUS_2026-09-06.md` (B1, C1, C2, C4, D2); `06_alpha/chapter.md` §6.1.3;
`CHECK_CHEMICAL_HEIGHTS_OPUS_2026-09-06.md` (C-iii, C-v, E1–E12); `CONNECT_CH11_OPUS_2026-09-06.md`
(main-session correction, C(d)); `04_substrate/chapter.md` seam item (xvii);
`11_qm_brandt_arithmetic/sage/108_four_forces_four_ramified_primes.sage` + `_out`; receipt outputs
`11_qm/_out/137`, `_out/143`, `_out/170`, `07/_out/77`, `_out/77b`, `10_sm_lagrangian/_out/11`;
`11_qm/sage/84_seam_numerics.sage` (the receipt this dispatch extends).

**Corpus search before building** (the rebuild rule). The Sage corpora were searched under mathematical
names before any script was written: `Kesten`/`McKay` (12 files; the live one is
`11_qm_brandt_arithmetic/sage/84_seam_numerics.sage` (1), which tests HY (88) and (90)→(91) at large
level), `Witten` (9 files; `experiments/sage/cell_action_lepton_audit_opus_1_identities.sage`,
`06_alpha/sage/14`), `Möbius/mobius` (11 files; `11_qm/163`, `11_qm/170`), `primon` (12 files;
`experiments/sage/ch12_cosmology/hartnoll_yang_krein.sage`,
`experiments/sage/ch13_engagements/63_lock_in_zeta_is_the_photon_primon_gas.sage`), `occupation`
(12 files; `experiments/sage/hartnoll_occupation_ricci_test.sage`, `10_sm_lagrangian/sage/11`),
`Sato` (12 files; `experiments/sage/ch02_background/01`, `02`), `Spector` (1 file), `twisted_trace`
(1 file, under `16_riemann_hypothesis/`, not touched), `BKL` (11 files; `11_qm/62`), `Kasner` (2 files;
`11_qm/62_bkl_bridge_curvature_cap.sage`, `experiments/sage/ch12_cosmology/hartnoll_yang_krein.sage`),
`billiard` (10 files), `stiffness` (5 sage files, none about `c`; `06_alpha/sage/17` registers the
integer-relation negative for `3/13`, `33/46`). **Shown absences** in the Sage corpora: no file contains
`Gauss map`/`gauss_map`, `Kuzmin`, `quadratic irrational`; `Farey` occurs once
(`ch14_number_theory/078_price_tag.sage`, about Diophantine gaps, not BKL); `continued_fraction(` occurs
in eight `ch14_number_theory` files, all in Ostrowski / musical-comma / Diophantine contexts, none in a
BKL or Kasner context. So the BKL era/epoch test of (C)(ii) below is new; everything else extends a
named receipt, stated per block in each script's header.

---

## (A) Hartnoll–Yang's model, stated exactly, with their equation numbers

Every statement here is from the PDF, cited to its equation or section. Nothing is paraphrased from
memory or from the read-note.

### A.1 The gravitational input and the Hilbert space

* **The three-metric.** Iwasawa decomposition, eq. **(1)**:
  `ds²₃ = e^{−2β₁}θ₁² + e^{−2β₂}θ₂² + e^{−2β₃}θ₃²`, with `θ₁ = dx₁ + n₁dx₂ + n₂dx₃`, `θ₂ = dx₂ + n₃dx₃`,
  `θ₃ = dx₃`. Near a spacelike singularity the `n_a` freeze and the dynamics is in the `β_a` (§2.1, p. 6).
* **The Hamiltonian constraint**, eq. **(2)**:
  `π₁² + π₂² + π₃² − ½(π₁+π₂+π₃)² + Θ(β₁−β₂) + Θ(β₂−β₃) + Θ(−β₁) = 0`, `Θ` the infinite step function.
  HY note explicitly: "while different points in space decouple, spatial gradients are important to obtain
  all of the walls" (p. 6). Footnote 1 records that BKL-like decoupling in the fully nonlinear inhomogeneous
  case "is yet to be established".
* **The scale variable.** Change of variables, eq. **(3)**:
  `β₁ = (e^τ/√2)(x/y)`, `β₂ = (e^τ/√2)((1−x)/y)`, `β₃ = (e^τ/√2)((x(x−1)+y²)/y)`.
  The constraint becomes eq. **(4)**: `π_τ² = y²(π_x² + π_y²)` with `0 ≤ x ≤ ½` and `x² + y² ≥ 1` — a
  particle on the hyperbolic upper half-plane confined to **half the fundamental domain of SL(2,ℤ)**.
  `π_τ` is conserved only in the near-singularity limit; "as τ → ∞ the local volume element (1) collapses,
  doubly exponentially, towards the singularity" (p. 6, below (4)).
* **Wheeler–DeWitt quantisation**, eq. **(5)**: `−y²(∂²_x + ∂²_y)Ψ_k = (¼ + ε_k²)Ψ_k` with Dirichlet
  conditions on `x = 0`, `x = ½` and `x² + y² = 1`; the full wavefunction eq. **(6)**:
  `Ψ(τ,x,y) = Σ_k α_k Ψ_k(x,y) e^{−τ/2} e^{iε_k τ}`. The `ε_k` are the superspace "energies".
* **The states**, eq. **(7)**: `Ψ_k(x,y) = Σ_{n≥1} c_n^k √y K_{iε_k}(2πny) sin(2πnx)` — **odd Maaß cusp
  forms of SL(2,ℤ)**, via eqs. **(8)** `Ψ(−x,y) = −Ψ(x,y)` and **(9)** `Ψ(γ(x,y)) = Ψ(x,y)`. The
  continuum (Eisenstein) spectrum fails the Dirichlet condition at `x = 0` (p. 7).
* **Hecke structure**, eqs. **(10)** `c^k_{mn} = c^k_m c^k_n` for `(m,n) = 1`, **(11)**
  `c^k_{p^{n+1}} = c^k_p c^k_{p^n} − c^k_{p^{n−1}}`, **(12)** `c_p^k ≡ 2cos θ_p^k` (assuming Ramanujan,
  `0 ≤ θ_p ≤ π`), **(13)** `c_{p^n} = sin([n+1]θ_p)/sin θ_p`. HY stress: "the `c_p^k` are not (generically)
  integer or rational numbers" and "the waveforms are automorphic but are not holomorphic" (p. 8).
  The Hecke operators are given in eqs. **(33)**–**(35)** in terms of the SL(2,ℝ) generators **(25)**.
* **Conformal weight**, eqs. **(28)**–**(29)**: `C₂Ψ_k = −(¼ + ε_k²)Ψ_k = Δ_k(Δ_k − 1)Ψ_k`,
  `Δ_k = ½ + iε_k` — a **principal series** representation, below the Breitenlohner–Freedman bound but
  unitary. Modular invariance is the algebraic condition eq. **(30)**:
  `e^{iH}Ψ_k = Ψ_k` and `e^{i(π/2)(H+K)}Ψ_k = Ψ_k`.

### A.2 The L-function of a state

* **Definition**, eqs. **(14)**–**(15)**:
  `L_k(s) ≡ Σ_n c_n^k n^{−s} = ∏_p Σ_m c^k_{p^m} p^{−ms} = ∏_p (1 − c_p^k p^{−s} + p^{−2s})^{−1} ≡ ∏_p L_k^{(p)}(s)`.
* **Chirality factorisation**, eq. **(16)**: `L_k = L_{k+}L_{k−}`, `L_{k±} = ∏_p (1 − e^{±iθ_p}p^{−s})^{−1}`.
* **Completed function**, eq. **(17)**: `ξ_k(s) = ½ π^{−s} Γ((s+1+iε_k)/2) Γ((s+1−iε_k)/2) L_k(s)`.
* **Reflection**, eq. **(18)**: `ξ_k(s) = −ξ_k(1−s)` — **odd**, hence `ξ_k(½) = 0`. Zeros eq. **(19)**
  `s_n^k = ½ + it_n^k`; Hadamard product eq. **(20)**; `ξ_k(½+it)` is pure imaginary; the `{t_n^k}` have
  random-matrix statistics.
* **The CQM realisation**, §4: the state in the dilatation basis has wavefunction eq. **(53)**
  `φ(t) = π^{½−iε} ξ(½+it) / [Γ((3−2it−2iε)/4) Γ((3+2it−2iε)/4)]`, so eq. **(54)** `φ(t_n) = 0` — the
  zeros are an absorption spectrum in Connes' sense, on the spectrum of the dilatation operator
  (Berry–Keating), in a conformal quantum mechanics (Okazaki). Along the *real* axis the same state
  gives, eqs. **(59)**–**(60)**: `L(s) = ⟨ψ_s|ψ⟩` with `ψ_s(x) ≡ 2 Im Li_s(e^{2πix}) Θ(x)Θ(1−x)`, and
  eq. **(62)** `⟨ψ_s|ψ_{s'}⟩ = 2ζ(s+s')`.

### A.3 The conformal primon gas (§6) — the object this dispatch works with

* **The charged-boson Euler product**, eq. **(78)**:
  `L_k^{(p)}(s) = Σ_{m,n≥0} e^{−s(m+n)log p + iθ_p^k(m−n)} = Tr e^{−sH^{(p)} + iθ_p^k Q^{(p)}}`,
  with eq. **(79)** `H^{(p)} = ω_p(a_p†a_p + b_p†b_p)`, `Q^{(p)} = a_p†a_p − b_p†b_p` and eq. **(80)**
  `ω_p = log p`. HY's sentence, verbatim (p. 21): "The conformal primon gas is at inverse temperature `s`
  and chemical potential `iθ_p^k/s`." Path-integral form eqs. **(81)**–**(84)**, assembled over primes in
  eqs. **(86)**–**(87)**.
* **Averaging over states**, §6.2. For **fixed p**, the coefficients `c_p^k` over `k` follow the
  **Kesten–McKay** law, eq. **(88)**:
  `μ_p(x) = (1+p)√(4−x²) / {2π[(√p + 1/√p)² − x²]}` — "a p-adic Plancherel measure … appears in several
  other contexts including random graph and random matrix theory" (p. 22). HY are explicit that this
  distribution "is for a fixed p and does not capture the correlations between different prime
  coefficients", and that the average is taken term by term in `log L` (p. 22). The result, eqs.
  **(89)**–**(91)**:
  `⟨log L_k(s)⟩_k = Σ_p ((p−1)/2) log(1 − p^{−(2s+1)})`.
  "the sign in front of the logarithm has changed … the averaging, therefore, seems to reveal that the
  chemical potentials impart a fermionic nature to the system" (p. 22).
* **The Witten index**, eqs. **(92)**–**(94)**:
  `W^{(p)}(s) = 1 − p^{−(2s+1)} = Tr((−1)^F e^{−(2s+1)H̃^{(p)}})`, `H̃^{(p)} = ω_p c_p†c_p`;
  "for every prime `p` there is an unoccupied and an occupied fermionic state" and "the `p`-th fermion
  appears with degeneracy `(p−1)/2`". Footnote 3 gives eq. **(95)** `1/ζ(s) = Σ_n μ(n)/n^s` with the
  sentence: "This function might be thought of as the mathematical discovery of fermions in 1832!"
  (Spector, ref. [55]; Julia's primon gas is ref. [19]; Bakas–Bowick's arithmetic gases ref. [54].)
* **The `s → ½` divergence**, eq. **(96)**: `Σ_{p≫2} ((p−1)/2) log(1−p^{−(2s+1)}) ≈ ½ log(s − ½)`.
  Individual `L_k` vanish **linearly** at `s = ½` (forced by eq. 18); the average vanishes as `√(s−½)`,
  because averaging does not commute with the limit (Fig. 5, p. 23). Angular measure eq. **(97)**:
  `ν_p(θ) = (2/π) p(1+p) sin²θ / (1 + p² − 2p cos 2θ)`, rewritten in unit vectors in eq. **(98)**.
* **Charged fermions**, §6.3, eqs. **(99)**–**(100)**:
  `W_k(s) ≡ Tr((−1)^F e^{Σ_p[−sH^{(p)}+iθ_p^k Q^{(p)}]}) = ∏_p (1 − e^{−s log p + iθ_p} − e^{−s log p − iθ_p} + e^{−2s log p}) = 1/L_k(s)`.
  So **each individual L-function is the reciprocal of the Witten index of a gas of charged fermions**,
  one 4-state Fock space per prime. Averaging *these* gives back a bosonic partition function, eqs.
  **(101)**–**(102)**: `Z(s) = ∏_p (1 − p^{−(2s+1)})^{−(p−1)/2}`; energy eq. **(103)**
  `⟨E⟩ ≈ ½ (s−½)^{−1}`; **Hagedorn** growth eq. **(104)** `ρ(E) ∝ e^{E/2 − ½ log E}`. The averaged action
  is eq. **(105)**, `S = Σ_p Σ_l Σ_{m=1}^{(p−1)/2} φ_{lpm}[(2πl)² + (2s+1)²ω_p²]φ_{lpm}`, with the
  verbatim caveat "The `p = 2` term should strictly be treated separately, as `(2−1)/2 = ½` is not
  integer"; the large-`p` continuum limit is the 2+1-dimensional action eq. **(106)**.
* **The explicit formula**, §6.4: eq. **(107)** `d/ds log L = −Σ_p Σ_n 2cos(nθ_p) log p · p^{−ns}` ("If
  `L(s)` is thought of as a partition function, this derivative is the internal energy"); Bromwich
  eq. **(108)**; eq. **(109)** `Σ_{s_*} x^{s_*−1} = −Σ_{p^n} 2cos(nθ_p) log p · δ(x − p^n)`; eq. **(110)**;
  the averaged moments eq. **(111)** `∫₀^π 2cos(nθ_p) ν_p dθ = 0` (n odd), `(1−p)p^{−n/2}` (n even);
  eqs. **(112)**–**(113)**; the sum rule eq. **(114)** `lim_{x→∞} ⟨Σ_n x^{it_n}⟩_k = ½`.

### A.4 The black-hole / Big-Bang reading, and what HY say is open

* **Where the gas lives.** §1, p. 5, verbatim: "In a similar vein, it is tempting to think of the
  conformal primon gas as a partition function living on the black hole singularity." The singularities
  in question are "the big bang and in the interior of black holes" (§1, p. 3).
* **Gravity as an RG flow.** §7.3, p. 30, verbatim: "These interactions are governed by the Einstein
  equation. This picture suggests that **Einstein's equation emerges as a renormalisation group flow away
  from the CQM.** Unlike in holographic dictionaries anchored at a boundary, there is no UV/IR
  correspondence here. The non-interacting many-body CQM pertains in the regions of strong curvature and
  would therefore directly be the UV fixed point of the bulk dynamics."
* **Many-body / amalgamation.** §7.3: states at different `ε` are to be combined into one theory
  ("It is possible that an uplift … should truncate the allowed 'energies' ε"), and each spatial point
  carries its own CQM, so the full theory tensors them — "The conformal primon gas picture of §6 also
  admits a many-body generalisation in which distinct primon gas partition functions are tensored
  together."
* **The global adelic character, named open by HY**, §7.1, eq. **(117)** `χ_∞(x) = sgn(x)|x|_∞^{s+iε}`, `χ_p(x) = |x|_p^s e^{iθ_p ord_p(x)}`,
  with the verbatim sentence: "**We do not understand at this point how the expressions in (117) should be
  combined into a 'global' adelic character.**" Local gamma factors eq. **(119)**; the reflection formula
  is the adelic product eq. **(120)** `∏_ν Γ_ν Γ̄_ν = 1`.
* **Period function**, §7.2, eqs. **(121)**–**(122)** (Lewis–Zagier three-term relation).
* **Relational time**, §7.4: "The relational time could be, for example, the spatial volume or the
  conjugate York time."

### A.5 What HY do **not** contain (shown absence, two extraction methods)

Searched in the layout-preserving and the raw `pdftotext` extractions of the whole paper, and in the
flattened single-line form: **"Kasner"** occurs once, only in the title of reference [31]
(Fournodavlos–Luk); **"continued fraction"**, **"Gauss map"**, **"Farey"**, **"epoch"**, **"era"**,
**"golden"**, **"stiffness"**, **"Gauss-Kuzmin"** occur **zero** times in the body; **"entropy"** occurs
once, in the title of a reference. There is no volume-weighted or Gamma/Schwinger measure, no integer
playing the role of a charge conjugate to a scale, and no per-state stiffness other than the Maaß
energy `ε_k` and the fixed normalisation `c_1 = 1` (below eq. 9). The `(p−1)/2` of eqs. (92)/(105) is the
only multiplicity in the model.

### A.6 The sequel (De Clerck–Hartnoll–Yang, arXiv:2507.08788)

Read for the primon-gas content. The 5d/complex case: `L_n(s) = A_n tr exp{Σ_{p∈𝒫_𝒪}(−sH_p + iθ_p Q_p − inL_p)}`,
their eq. **(101)**, with `H_p = log|p|(b†b + c†c)`, `Q_p = b†b − c†c`, `L_p = arg(p)(b†b + c†c)`, eqs.
**(98)**–**(100)**; the single-prime factor `z_p = tr((1/p)^{A^p_{s+n}}(1/p̄)^{A^p_{s−n}})`, eqs.
**(102)**–**(104)**, "has a certain resemblance to a torus CFT partition function `∝ tr(q^{L₀}q̄^{L̄₀})`".
The billiard lattices are **the Gaussian integers ℤ[i]** (4d Einstein–Maxwell–axion–dilaton, eq. (25), root
system C₂) and **the Eisenstein integers ℤ[ω]** (5d gravity, eq. (16), A₂; 5d Einstein–Maxwell, G₂) — two of
the framework's four rings, arrived at from the field content. Their **eq. (105)**–**(112)** treat the
Dedekind zeta of ℤ[i] and ℤ[ω] as "the simplest complex primon gas", split by **inert / split / ramified**
primes, giving `ζ_𝒪(s)/ζ(s/2) = n_u L(s/2, χ_𝒪)` with `χ_{ℤ[i]} = χ_{−4}`, `χ_{ℤ[ω]} = χ_{−3}` (eq. 110).
Their verbatim caveat about the general automorphic case (p. 24): "**It is not clear to us that this
structure [inert, split and ramified] will be useful in (101) as we do not have enough control over
arg(p) and θ_p.**" The averaged complex gas is eqs. **(114)**–**(118)**, Kesten–McKay with `p → |p|²`,
degeneracy `(|p|²−1)/2`, and the divergence structure `¼log(s−½) + (δ_{n0}/2)log(s−1)`.

---

## (B) The dictionary, item by item, with tiers

Legend for the last column: **T-HY** = a theorem *in Hartnoll–Yang's paper*; **T** = an exact identity
proved here or already in the thesis; **I** = identification (a defensible structural reading); **N** =
not in HY at all.

| # | object | Hartnoll–Yang | framework | status |
|---|---|---|---|---|
| B1 | one gas per state | `L_k(s) = ∏_p (1 − c_p^k p^{−s} + p^{−2s})^{−1}`, eqs. (14)–(15), one Maaß state `k` | `Z_I^{B₂(167)} = ∏_{f} L(f,s)` over the fourteen weight-2 newforms, Theorem 1.6.K | **T-HY** for the gas reading of an Euler product; **T** for the Ihara factorisation; **I** for "our fourteen are fourteen of their gases" |
| B2 | the index sets are transposed | product over primes `p` at fixed state `k`; average over states `k` at fixed `p` (§6.2) | product over the `H` **modes** of one level at the fixed place `q = 2` | **T** (below): the framework's mode sum is HY's *ensemble* direction, not their gas direction |
| B3 | chemical potential | `c_p = 2cos θ_p`, eq. (12); "chemical potential `iθ_p/s`", below eq. (80) | `λ_a = 2√2 cos θ_a` at `q = 2`; `μ_a = ½log2 ± iθ_a`; `θ_2/π = 0.693856106095`, `0.429881019551` at the two golden places (receipt 137 (1)) | **T** for the parametrisation (Deligne where HY assume Ramanujan); **I** for the word |
| B4 | fugacity | `r = p^{−s}` | `r = √2 t = 2^{1/2−s}`, so HY's `s` is `β = s − ½` | **T**, a change of variable; checked to `2×10⁻⁸⁰` (receipt 2 (1)) |
| B5 | fermionic determinant | charged-fermion Witten index `W_k(s) = 1/L_k(s) = ∏_p (1 − 2r cos θ_p + r²)`, eqs. (99)–(100) | `∏_a (1 − λ_a t + 2t²) = det(I − tB + 2t²I)`, the Bass–Hashimoto pencil; and `det(I − uB) = W/(1+2t²)^H` under `u = t/(1+2t²)` | **T** exactly in `ℚ[t]` at 167, 197, 263, 349 (receipt 1 (2)); **I** for "our modes are their primes" |
| B6 | `(−1)^F = μ` | footnote 3, eq. (95): `1/ζ = Σ μ(n)n^{−s}`; Spector [55] | two different index sets — see the decision below | **T** for both products; the decision is theorem-grade |
| B7 | groups at one prime | one charged pair `(a_p, b_p)` per prime, eq. (79) | one charged pair per mode: the Satake pair `(α_a, β_a)`, `α_aβ_a = 2` | **T** |
| B8 | the four rings | absent at level 1; **present in the sequel**: ℤ[i] and ℤ[ω] are the billiard lattices of 4d EMAD (C₂) and 5d gravity / 5d Einstein–Maxwell (A₂ / G₂), arXiv:2507.08788 eqs. (16), (25), and their Dedekind zetas are "the simplest complex primon gas", their eqs. (105)–(112) | ℤ[i], ℤ[ω], ℤ[(1+√−7)/2], ℤ[φ] with ramified primes 2, 3, 7, 5 = EM, strong, gravity, weak (receipt 108) | **T-HY** (sequel) for the two lattices; **I** for the identification with our four rings |
| B9 | the Eisenstein mode | *excluded*: "While (5) also admits a continuum spectrum, given by the Eisenstein series, this does not obey the Dirichlet boundary condition at `x = 0`" (p. 7) | the photon, `λ = 3`, non-tempered, Satake pair `(2,1)`, `μ = (log 2, 0)`; factor `(1−t)(1−2t)`; Ward factor `1 − 3u = (1−t)(1−2t)/(1+2t²)` | **T** for both; the framework's massless mode is exactly the mode HY's boundary condition removes |
| B10 | the central zero | `ξ_k(s) = −ξ_k(1−s)`, eq. (18), so `L_k(½) = 0` and the gas vanishes there; the average vanishes as `√(s−½)`, eq. (96) | `L(f₆,1) = 0` (weight-2 centre) and, separately, the *local* golden Ihara factor's zeros on `Re s = ½` | **T** for both; they are different objects (CHECK C-iii) |
| B11 | Hagedorn / divergence | at `s → ½` from the prime counting, eqs. (96), (103)–(104) | at `u = 1/3`, `s = 1`: the Perron point, the graph's entropy per flip `log 3` | **T** for both; different points, because one place with a finite spectrum has a Perron radius, not a prime-counting divergence |
| B12 | the tree, the hopping law, the stiffness, the `z^{122}e^{−z}` measure, the heights | — | Chapter 7 §7.3.1c, Chapter 10 §10.1 | **N** |

### B6 decided, with the formula

The question was whether the framework's `(−1)^F` is *the same object* as HY's Möbius sign or only its
image under averaging. The answer is: **it is the same object on the orbit index set, and only the same
identity on the spectral index set; it is not an image of HY's under averaging.** The three products are

```
Spector / HY (eq. 95):     ∏_p (1 − p^{−s})       = Σ_n μ(n) n^{−s}          index set: the primes
framework, spectral:       ∏_a (1 − u λ_a)        = Σ_k (−1)^k e_k u^k       index set: the H eigenvalues at q = 2
framework, orbits:         ∏_d (1 − u^d)^{π_d}    = det(I − uB)              index set: the prime directed flip-orbits
```

The first and the third are the same construction — an Euler product over a set of "primes" whose
reciprocal is a Möbius-signed Dirichlet-type series — with the orbit lengths `d` in the role of `log p`
and `π_d = (1/d) Σ_{e|d} μ(d/e) tr(B^e)` the number of prime orbits of that length. Receipt 1 (4)
verifies `π_d ∈ ℤ_{≥0}` and the identity `∏_d (1 − u^d)^{π_d} = det(I − uB)` (log-series to `O(u^{14})`,
direct product to `O(u^9)`) at 167, 197, 263, 349, with `π_d = 4, 23, 10, 57, 56, 294, 348, …` at 167,
reproducing receipt 170. The second product is the *same algebraic identity* (elementary vs complete
symmetric functions, `(Σ(−1)^k e_k u^k)(Σ h_k u^k) = 1`, receipt 1 (4) at all three levels) applied to a
different, finite index set; nothing in HY maps their primes onto the `H` eigenvalues, and their averaging
(§6.2) produces the *scalar* `1 − p^{−(2s+1)}`, not a spectrum. So the honest statement is: the sign the
cell-action audit needed is HY's/Spector's sign **on the flip-orbits**, theorem-grade; calling the
`H` spectral modes "primons" remains identification-grade, exactly as `CHECK_CHEMICAL_HEIGHTS` C-v said.

### B2 made quantitative — the finding this dispatch adds to the dictionary

HY average `log L^{(p)}` over states at fixed `p` (their §6.2). The framework sums over modes at fixed
`q = 2`. These are the same direction, so **HY's eq. (91) is a prediction for the framework's own
determinant**, and the framework's departure from it is computable. At `p = 2`, HY's (91) reads

```
⟨ log(1 − c r + r²) ⟩  =  −((p−1)/2) log(1 − r²/p)  =  −½ log(1 − t²),      r = √2 t,  t = 2^{−s}.
```

The framework's finite-level mode average is `(1/H_c) log[det(I − tB + 2t²I)/((1−t)(1−2t))]`. Receipt 1 (3)
computes both, and the Kesten–McKay integral (HY eq. 88/90) as a control — the integral and the closed
form (91) agree to `≤ 7×10⁻¹⁰` at every point tested, confirming HY's (90)→(91) at `p = 2` at the lepton
points (extending receipt 84 (1), which did it at fixed `s` and large level). The **deviation** has the
exact two-term expansion

```
dev(t) = (1/H_c) Σ_{a cusp} log(1 − λ_a t + 2t²) + ½ log(1 − t²)
       = −(tr B − 3) t / H_c  +  t² [ 3/2 − (tr B² − 9)/(2 H_c) ]  +  O(t³),
```

verified as a ratio dev/two-term of

| level | `tr B` | `tr B²` | `H_c` | `t²`-coefficient | at `s*_μ` | at `s*_τ` | at `s_α` |
|---|---|---|---|---|---|---|---|
| 167 | 4 | 50 | 14 | `1/28` | 1.000007673588 | 1.000000027543 | 1.000017326514 |
| 263 | 2 | 72 | 22 | `3/44` | 0.999961492518 | 0.999999862259 | 0.999912874914 |
| 349 | 3 | 89 | 28 | `1/14` | 1.004812828068 | 1.000287502647 | 1.007243710421 |

The coefficients are exactly `(3H_c − tr B² + 9)/(2H_c) = 1/28, 3/44, 4/56` — the numerators `1, 3, 4`
are the failure of the cuspidal second trace to equal its Kesten–McKay value `3H_c`, and the first-order
coefficient is the failure of the cuspidal first trace `tr B − 3` to vanish. **Level 349 — the tau's
level — is the level at which `tr B = 3` exactly, so HY's `⟨c⟩ = 0` holds there at finite level and the
deviation starts at second order** (dev `= 1.68×10⁻⁶` at the muon point against `−0` for the leading
term). *[theorem for the expansion; computation for the numbers; identification for the sentence]*

So, in one line: **the framework's determinant is HY's ensemble average plus the walk counts.** What
Hartnoll and Yang throw away when they average — the finite-level values of `tr B`, `tr B²`, … — is
exactly what the lepton equation keeps, and it is the whole of the gas term
(`c(Z_p − H) = 2.62×10⁻³` at the muon, `6.24×10⁻⁴` at the tau, receipt 77b).

---

## (C) The derivation attempt

### C.0 The target, rewritten in Hartnoll–Yang's variables

The equation to derive is Chapter 7 §7.3.1c: with `B = B₂(p)`, `H = dim B`, `x = φⁿ = m/m_e`, `u = 1/x`,

```
n* = b + δ + c [ Tr(x(xI − B)^{-1}) − H ] ,
A_eff(n) = (log φ / 2c)(n − b − δ)²  −  log det(I − uB) .
```

Substituting the framework's own change of variable `t = 2^{−s}`, `u = t/(1+2t²)` (receipt 77) and
Hartnoll–Yang's fugacity `r = √2 t = 2^{1/2−s}` (so HY's inverse temperature is `β = s − ½`, the Deligne
half-shift), the determinant sector becomes **exactly** HY's:

```
A_eff(n) = (log φ / 2c)(n − b − δ)²  −  log W_HY^{(2)}(s)  +  H log(1 + 2t²) ,

W_HY^{(2)}(s) ≡ ∏_a ( 1 − 2 r cos θ_a + r² )  =  det(I − tB + 2t²I) ,
```

with `W_HY^{(2)}` **the charged-fermion Witten index of HY's eqs. (99)–(100)** evaluated on the level's
`H` modes at the single place `q = 2`. Receipt 1 (2) proves the middle equality exactly in `ℚ[t]` at
167, 197, 263, 349, and receipt 1 (5) checks the whole rewrite at both lepton roots to `1.4×10⁻⁹⁰`
(muon) and `3.4×10⁻⁸⁸` (tau), with `Z₂^{(263)}(s*_μ) = 1/W = 1.0094844140179264347` and
`Z₂^{(349)}(s*_τ) = 1.0008620110892445521`, reproducing receipt 143 (iii) digit for digit.

So the attempt reduces to four questions, one per remaining ingredient. Each is answered below as
**derived** / **identified** / **missing**, and where it is missing the exact statement of what is
missing is given *in HY's language*.

---

### C(i) The tree term — **identified for the Chapter 10 member, missing for the lepton member**

**What is needed.** Either `(log φ/2c)(n − b − δ)²` (the lepton) or, equivalently at the vacuum level,
Chapter 10's `e^ν − 137ν` in `ν = log z` — before taking logs, the Gamma/Schwinger measure

```
e^{Γ_eff(z)} = z^{122} e^{−z} det(zI − B) ,      ∫₀^∞ = Γ(123) · 49 236 337 454 724 545 874 032 077 556 403 = 4.8621×10²³⁴
```

(receipt 3 (8), recomputed independently from the exact integer charpoly; it reproduces
`10_sm_lagrangian/sage/11` (7) exactly).

**The candidate tested.** Is there a volume or proper-time variable in HY's interior whose measure is
`z^k e^{−z}`? **Yes for `e^{−z}`, and it is the volume.** HY's eq. (3) writes the three scale factors as
`β_a = (e^τ/√2) f_a(x,y)`, so with `z ≡ e^τ` (the superspace radial variable; HY's τ is the time whose
`τ → ∞` limit is the singularity, and `π_τ` its conjugate momentum in eq. (4)),

```
Σ_a β_a = (z/√2) g(x,y) ,     g(x,y) = (x² − x + 1 + y²)/y ,
local 3-volume of eq. (1) = √det g₃ = e^{−Σβ} = exp( − z g(x,y)/√2 ) .
```

`g` is a pure function of the shape moduli and is constant along the `τ`-flow. On the half fundamental
domain `{0 ≤ x ≤ ½, x² + y² ≥ 1}` its minimum is **exactly `√3`, attained at the corner
`ρ = (½, √3/2)`**, and `g(i) = 2` at the other corner (receipt 3 (8): numerical minimum
`1.732050807568877` at `(0.5000, 0.8660)`, against `√3 = 1.732050807568877`). So

```
e^{−z}  =  (BKL local volume)^{√2/g}  ,     g/√2 ∈ [ √(3/2), ∞ ) = [1.224744871391589, ∞) ,
```

and with `dτ = dz/z` the Chapter 10 measure is `z^{123} e^{−z} det(zI−B) dτ` — a power of the scale times
the volume, integrated over superspace time.

**Verdict: identified, not derived.** Three things have to be added, and each is stated in HY's language:

1. **HY never integrate over `τ`.** Their `τ` is a time; the states are `e^{−τ/2}e^{iε_kτ}` (eq. 6) with a
   conserved DeWitt norm. There is no measure `dτ` and no partition function over the scale in the paper.
   To get Chapter 10's integral one must *add* a `τ`-integration with the volume as weight.
2. **The shape factor.** `g/√2 ≥ √(3/2) > 1` everywhere on the domain, so `e^{−z}` is the volume only
   after a shape-dependent rescaling of the scale variable. Setting `g = √2` has no solution in the
   domain. The rescaling is the corner-dependent number `√2/g`, which is `√(2/3) = 0.8165` at `ρ` and
   `1/√2 = 0.7071` at `i` — the two corners the framework reads as the space and time moduli (Chapter 4
   seam items (x), (xvi)).
3. **The exponent 122 has no HY reading.** `122 = 137 − H(167)` is forced on the framework side
   (`CONNECT_CH10` C4, an identity, not a coincidence). In HY the only Archimedean structure is the
   Γ-factor of eq. (17), `π^{−s}Γ((s+1+iε)/2)Γ((s+1−iε)/2)` — two Γ's whose arguments depend on the Maaß
   energy `ε`, with **no integer shift and no charge conjugate to the scale**. Shown absence: no integer
   of that kind appears anywhere in the paper (§A.5 above).

For the lepton member the gap is wider: nothing in HY is harmonic in a *modulus*. The nearest object is
their averaged action eq. (105), `S = Σ_p Σ_l Σ_{m≤(p−1)/2} φ_{lpm}[(2πl)² + (2s+1)²ω_p²]φ_{lpm}`, which
is harmonic in the *field* `φ_p(τ)`, not in a modulus, and whose quadratic form is the primon's own mass
term. **Missing.**

---

### C(ii) The hopping law `u = φ^{−n} = 2^{−s}/(1 + 2^{1−2s})` — **one half identified (new), one half missing**

**The exact statement in the framework** is a change of variable, `n log φ / log 2 = s + log₂(1 + 2^{1−2s})`
(receipt 77; reproduced to `2×10⁻¹⁸⁰` in receipt 143 (i)). It is theorem-grade and carries no content
beyond the coordinate. The question is *why the depth in golden folds is the depth in bits at the place 2*.

**Shown absence first.** Hartnoll–Yang contain no Kasner epochs, no eras, no continued fractions, no
Gauss map, no Farey map and no golden ratio (§A.5, two extraction methods). The era/epoch description is
classical BKL (their ref. [1]) and Damour–Henneaux–Nicolai's cosmological billiards, which HY cite but do
not use. Everything below therefore stands on that literature, not on HY.

**Hypotheses were written into the receipt header before the run** (H1–H7 of receipt 3). Results:

* **H1, H2 — TRUE (theorem).** In BKL the epoch bounce is `u → u − 1` and the era change is `u → 1/u`, so
  the era map is the Gauss map `G(x) = 1/x − ⌊1/x⌋` and the number of epochs in successive eras is the
  continued-fraction expansion of `u`. The golden Kasner parameter `u = φ = [1;1,1,…]` therefore has
  **exactly one epoch per era**, and `1/φ` is a fixed point of `G` (receipt 3 (2), residual `1.9×10⁻⁶⁰`).
  *Correction made in the course of this dispatch:* `G` has **one fixed point for every `n ≥ 1`**,
  `x_n = (√(n²+4) − n)/2`, the reciprocal of the `n`-th metallic mean — `1/φ`, `√2−1`, `(√13−3)/2`,
  `√5−2`, `(√29−5)/2` — with `log|G′(x_n)| = 0.962423650119206942, 1.762747174039086095,
  2.389526434574218428, 2.887270950357620602, 3.294462292742191600` (receipt 3 (2), residuals
  `≤ 2.5×10⁻⁵⁹`). `1/φ` is the `n = 1` member: the one with one epoch per era, and the one with the
  **smallest** exponent. Its Lyapunov exponent is
  `log|G′(1/φ)| = log φ² = 2 log φ = 0.96242365011920694151`, which is **the framework's height rung per
  ladder rung** `ĥ(φⁿP) = h₁φ^{2n}` (Chapter 7 §7.3.1, THE_PICTURE §5) — the mass rung being
  `log φ = 0.48121182505960347076`, the regulator of `ℚ(√5)`. Both sides are the logarithm of the square
  of the fundamental unit, so this is an identity about the golden unit, not a numerical coincidence.
* **H3 — TRUE (theorem for the measure; the reading needs one added assumption).** The era-cylinder of
  `n` golden eras, `C_n = {x : a₁ = … = a_n = 1}`, has Lebesgue measure `|C_n| = 1/(F_{n+1}F_{n+2})`
  (continuants). Receipt 3 (3) tabulates `u² = φ^{−2n}` against it for `n = 1…12`:
  `u²/|C_n| = 0.7639, 0.8754, 0.8359, 0.8514, …, 0.847215524470702`, converging to
  `φ³/5 = (2+√5)/5 = 0.84721359549995789440` exactly. So

  ```
  u = φ^{−n}  is the amplitude whose square is, up to (2+√5)/5, the Lebesgue measure
  of the BKL era-cylinder of n golden eras;  and −log|C_n| = (2n+3)log φ − log 5,
  the same slope 2 log φ as log ĥ(φⁿP) = 2n log φ + log h₁.
  ```

  **What has to be added:** the Born rule. The framework's `u` is a fugacity/hopping amplitude; the
  cylinder measure is a probability. Identifying `|u|²` with the measure is exactly the pairing the
  project already calls Born–Krein; it is *not* supplied by BKL, by HY, or by the framework's own
  Chapter 7. This is the one candidate mechanism found for audit item 2.
* **H4 — FALSE (clean negative).** No framework quadratic irrational has era-epoch counts `1, 2, 4, 8`
  (the cascade of Chapter 4). The purely periodic continued fraction `[1;2,4,8]` has continuant matrix of
  trace 116, determinant 1, characteristic polynomial `x² − 116x + 1`, discriminant 13452 with squarefree
  part **3363 = 3·19·59** — not 5, 2, 3 or 7 (receipt 3 (4)). Second method: the metallic means
  `[a;a,a,…] = (a+√(a²+4))/2` are the period-1 points of the era map, and only `a = 1` gives one epoch per
  era, in `ℚ(√5)`;
  `a = 2` gives `ℚ(√2)` (Lyapunov 1.7627), `a = 3` gives `ℚ(√13)`, `a = 4` gives `ℚ(√5)` again with
  `φ³ = 2+√5` (Lyapunov `6 log φ = 2.8873`), `a = 5` gives `ℚ(√29)`. So the cascade `1+2+4+8` is not a
  BKL epoch sequence of any framework field.
* **H5 — FALSE (clean negative).** BKL epoch and era counts are integers; the framework's depths are not:
  `n*_μ = 11.079525650466536035` (0.0795 from an integer), `n*_τ = 16.944701601623343379` (0.0553 from an
  integer), spacing `5.865175951156809120` (receipt 3 (5)). This is the same obstruction Chapter 7
  §7.3.1 Link 4 already records for the full-height reading.
* **H6 — FALSE (clean negative).** The era statistics of the four rings' real surrogates give no framework
  ratio (receipt 3 (6)):

  | `q` | CF of `√q` | period | mean `a_i` | Lyapunov / era | condensation depth (77b) | Ihara period (77b) |
  |---|---|---|---|---|---|---|
  | 2 | `[1;2]` | 1 | 2.000 | 1.7627471740 | 0.0849625007 | 9.0647202837 |
  | 3 | `[1;1,2]` | 2 | 1.500 | 1.3169578969 | 0.2075187496 | 5.7192017348 |
  | 5 | `[2;4]` | 1 | 4.000 | 2.8872709504 | 0.4239984533 | 3.9039625317 |
  | 7 | `[2;1,1,1,4]` | 4 | 1.750 | 1.3843296917 | 0.5963225390 | 3.2289185142 |
  | φ | `[1;1]` | 1 | 1.000 | 0.9624236501 | — | — |

  Lyapunov/depth = 20.75, 6.35, 6.81, 2.32; Lyapunov/(2π/log q) = 0.194, 0.230, 0.740, 0.429;
  Lyapunov/log q = 2.543, 1.199, 1.794, 0.711. None is a framework constant. **Second method**
  (receipt 3 (6b)): `lindep` at 200 bits on `[Lyap/era, condensation depth, 2π/log q, log q, log φ, 1]`
  returns coefficients of size `1.3×10¹⁰`, `1.3×10¹⁰`, `1.5×10¹⁰` at `q = 2, 3, 7` — the noise floor,
  rejected — and **one exact relation at `q = 5`**, coefficients `[−1, 0, 0, 0, 6, 0]`, i.e.
  `Lyap(√5)/era = 6 log φ`. That is a statement about `ℚ(√5)` alone (`2+√5 = φ³`, so the `[2;4,4,…]`
  surrogate is three golden rungs), not a relation between the era statistics and the four frequencies.
* **A minimality theorem, worth recording.** For a periodic continued fraction of period `k` with partial
  quotients `a_i ≥ 1` the continuant matrix `M = ∏ [[a_i,1],[1,0]]` has `|λ_max| ≥ φ^k`, with equality iff
  every `a_i = 1`, so the era Lyapunov exponent `(2/k) log|λ_max| ≥ 2 log φ`. Checked over all words of
  length `≤ 5` with `a_i ≤ 5`: the minimum is `0.962423650119206942` at `a = [1]`, exactly `2 log φ`
  (receipt 3 (6b)). **So the golden ladder is not merely a fixed point of the BKL era map — it is the
  unique least-expanding era sequence there is**, and its expansion rate is the framework's height rung.
  *[theorem; the reading is an identification]*
* **H7 — FALSE (clean negative, second method = Deligne's theorem).** BKL needs unbounded oscillation of
  the Kasner exponents; on this object `max |λ_cusp| = 2.639326679, 2.629111662, 2.570767676, 2.797426876`
  at 167, 197, 263, 349, all strictly below `2√2 = 2.828427125` (margins `0.1891, 0.1993, 0.2577, 0.0310`),
  and `max(3 − λ) = 5.5489, 5.6291, 5.5708, 5.6007` (receipt 3 (7)). This re-checks `11_qm/62`'s
  curvature-cap finding at four levels.

**Verdict for C(ii): the golden half is identified (with a theorem underneath), the place-2 half is
missing.** What is missing, in HY's language: HY's model has one frequency `log p` per prime and no
mechanism that would single out `p = 2`; the framework's `q = 2` comes from the 2-isogeny structure of the
cell (Chapter 4/5), which has no counterpart in HY. The coordinate identity
`n log φ = s log 2 + log(1 + 2^{1−2s})` therefore joins two independently motivated numbers — the golden
unit (BKL era fixed point / the icosian unit of Chapter 7) and the place-2 spherical parameter of the
3-regular tree (Chapter 11 §11.1) — and no derivation of one from the other exists on either side.

---

### C(iii) The stiffness `c` — **missing, and HY has no object of that type**

HY's model carries exactly one multiplicity: the oscillator degeneracy `(p−1)/2` of eqs. (92) and (105),
which at `p = 2` is `½` and which HY themselves flag ("The `p = 2` term should strictly be treated
separately, as `(2−1)/2 = ½` is not integer", below eq. 105). The framework's coefficient of
`−log det K` is `c/log φ`:

| member | `c` | `c/log φ` | HY's `(p−1)/2` at `p = 2` | ratio |
|---|---|---|---|---|
| muon (level 263) | `3/13` | 0.479558520285006340 | 0.5 | 0.959117040570013 |
| tau (level 349) | `33/46` | 1.490801486972954448 | 0.5 | 2.981602973945909 |
| α / Chapter 10 (level 167) | `log φ` | 1 exactly | 0.5 | 2 |

(receipt 2 (5)). The muon's value sits `4.1%` from `½` and the tau's `0.6%` from `3/2`; **neither is an
identity**, and they are recorded here as near-misses, not findings. The framework's own integer-relation
search for `3/13` and `33/46` against the depths is already a registered negative
(`06_alpha/sage/17_three_temperatures_integer_relations.sage`, and receipt 143 (i) at 140 and 560 bits).

HY's per-*state* data are the Maaß energies `ε_k` (eq. 5) and the normalisation `c_1 = 1` (below eq. 9);
neither is level-dependent in the required way, and the `ε_k` enter only the Archimedean Γ-factor (eq. 17),
not the Euler product. **What is missing, in HY's language: a multiplicity attached to the automorphic
state rather than to the prime.** HY have none, and their `(p−1)/2` is attached to the prime.

---

### C(iv) The fermionic sign — **DERIVED**

This is the item that moves. The audit (`cell_action_lepton_audit.md`, item 3) had to *postulate* "one
complex Grassmann multiplet with kernel `K = I − uB`" to get `−Tr log K` rather than the boson's
`+½ Tr log K`. Hartnoll–Yang supply exactly that object, and the derivation is three exact steps:

1. **HY's eqs. (99)–(100)**: taking both oscillators of the charged pair to be *fermionic* gives the
   Witten index `W_k(s) = Tr((−1)^F e^{Σ_p[−sH^{(p)}+iθ_pQ^{(p)}]}) = ∏_p (1 − re^{iθ_p} − re^{−iθ_p} + r²) = 1/L_k(s)`
   — one four-state Fock space `{|00⟩, |a⟩, |b⟩, |ab⟩}` per index, with `(−1)^F = +1, −1, −1, +1`.
   Receipt 2 (2) rebuilds this state by state on the framework's mode set at `q = 2`: the per-mode index
   matches `1 − λ_a t + 2t²` to `1.08×10⁻⁷⁸` (263) and exactly (349), and the product over modes equals
   `det(I − tB + 2t²I)` to `1.7×10⁻⁷²` and `1.0×10⁻⁷⁰`.
2. **The product over the level's modes is the Bass–Hashimoto pencil**, exactly in `ℚ[t]` at 167, 197,
   263, 349 (receipt 1 (2)) — `W == ∏_a (1 − λ_a t + 2t²) : True` at all four levels.
3. **The linear determinant is that index divided by the Jacobian**, `det(I − uB) = W/(1+2t²)^H` under
   `u = t/(1+2t²)`, exactly in `ℚ(t)` at all four levels (receipt 1 (2)), so

   ```
   A_eff = tree − log det(I − uB) = tree − log W_HY^{(2)} + H log(1 + 2t²) .
   ```

   Chapter 10's own effective action already carries this with coefficient **1** — one complex Grassmann
   multiplet — verified to `3.966×10⁻¹¹⁸` (`10_sm_lagrangian/sage/11` (4)).

**So the sign, the coefficient and the kernel are Hartnoll–Yang's charged fermions, not an assumption.**
One clause keeps it honest: HY's index runs over charged *pairs* (Frobenius pairs `(α_a, β_a)` with
`α_aβ_a = 2`), while `det(I − uB)` runs over single Grassmann modes with the Frobenius *trace* `λ_a`; the
passage between them is the Verschiebung, i.e. the change of variable itself (`CONNECT_CH11` C(d)).

**And the averaging question, decided.** Does HY's Kesten–McKay average reproduce the framework's
finite-spectrum boson/fermion duality when the average is replaced by the actual level-167 spectrum?
**No — and the failure is the mass term.** Receipt 1 (3) shows the Kesten–McKay integral (HY eq. 88/90)
and the closed form (91) agree at `p = 2` to `≤ 7×10⁻¹⁰` at every point tested, so HY's step (90)→(91) is
confirmed at the lepton points (extending receipt 84 (1)). But the framework's finite mode average
departs from it by exactly the amount computed in §B2 above — the walk counts `tr B`, `tr B²`, … minus
their Kesten–McKay values — and that departure *is* the gas term of the lepton equation. The averaged HY
gas has no mass; the un-averaged finite gas does. See §B6 for the decided answer to the `(−1)^F` index-set
question.

---

## (D) Groups of primons

The mandate asks which grouping makes the lepton levels' gases natural: the fourteen gases of level 167
versus the 22 and 28 cuspidal gases of 263 and 349; the charged pairs at one prime; the four rings.
Receipt 4 is the census; hypotheses G1–G5 were written into its header before the run.

### D.1 The levels — a structural mismatch with HY, stated plainly

The lepton equation's index set is the `H` modes of the **particle's own level** at `q = 2`: 23 at 263,
29 at 349. In Hartnoll–Yang's language those are *different automorphic states altogether* — the fourteen
newforms of level 167 are not among the 22 of level 263. HY's amalgamation step (§7.3) combines states of
different `ε` **at the same level** (level 1), and their many-body step tensors distinct spatial points;
**there is no operation in HY that changes the level.** The framework's "one gas per particle level" is
therefore not a grouping inside HY's model but a construction outside it, and the levels come from the
framework's own arithmetic selection (Chapter 5 §5.4.5). *[identification of the mismatch; theorem that
the state sets are disjoint]*

### D.2 The charged pairs at one prime — the grouping that is HY's, exactly

HY's group is the pair `(a_p, b_p)` of eq. (79), one 4-state Fock space per index. On the framework's mode
set at `q = 2` the pair is the Satake pair `(α_a, β_a)` with `α_aβ_a = 2`, and the occupation is
`N_a = (2r cos θ_a − 2r²)/(1 − 2r cos θ_a + r²) = (λ_a t − 4t²)/(1 − λ_a t + 2t²)`. Receipt 2 (3):

```
sum_a N_a = 0.00920684747048104886 (muon), 0.00086052329603984300 (tau)
Z_p − H   = 0.01135990062831822821 (muon), 0.00087011740588586930 (tau)
[sum_a N_a + 4 H t²/(1+2t²)] / [(1−2t²)/(1+2t²)] matches Z_p − H to 7.0e−78 and 5.5e−77
```

and the Krein statement holds: `sign N_a = sign λ_a` at both roots, with 11 positive of 23 (muon level)
and 15 of 29 (tau level), reproducing receipt 162. *[theorem for the identity; computation for the values]*

### D.3 The four rings — present at the vacuum, **not** present at the lepton levels

Two methods were used, because the first is the one the thesis currently rests on.

**Method 1 (receipt 108's loop signature).** For a class-number-one imaginary quadratic order the number
of ideals of norm `q` is 1 (ramified), 2 (split), 0 (inert), so the Brandt self-loop vector would be the
Kronecker symbol. At `q ≤ 13` this reproduces receipt 108 exactly: at 167 the Brandt cells 0, 11, 12, 14
match `D = −4, −3, −7, −8`. **It does not survive.** Extending the same test to `q ≤ 61` leaves only
cells 0 and 19 at 263 and nothing at 167 or 349; extending to `q ≤ 97` leaves **nothing at any level**
(receipt 4, method-1 second check; the `q ≤ 97` run is recorded in the run log of the same script). The
reason is structural, not numerical: `B_q[v,v]` counts norm-`q` elements of the *maximal quaternion order*
`End(E_v)`, which strictly contains the CM order, and the two counts coincide only while the quaternion
order has no extra small-norm elements. **The identification of a cell with a ring must not rest on the
loop counts**; receipt 108's table is correct as printed (`q ≤ 13`) and its ring reading needs the second
method. *[computation; a correction to the method, not to the identification]*

**Method 2 (Deuring, via the Hilbert class polynomial).** A supersingular cell is the reduction of a CM
curve of discriminant `D` iff `j(E_v)` is a root of `H_D(X)` over `𝔽_{p²}`, which requires `(D/p) ≠ 1`.
This identifies the cells exactly (receipt 4, method 2; the Brandt and supersingular-module Hecke matrices
have the same characteristic polynomial at all three levels, checked). The census:

| level | class-number-one `D` with a cell | of the four rings, present | four-ring occupation share at the level's own root | all-CM share |
|---|---|---|---|---|
| **167** (`u = α`) | −3, −4, −7, −8, −11, −12, −16, −19, −27, −28 (all ten) | **all four** (`−4, −3, −7, −8`) | **0.939675865971193236** | 0.974865398812193695 |
| **263** (`u = u_μ`) | −3, −4, −8, −11, −12, −16, −27, −43 | only `−4, −3, −8` (**no `−7`**: `(−7/263) = +1`) | 0.870107112666874016 | 0.907203968331542931 |
| **349** (`u = u_τ`) | −7, −8, −11, −28, −43, −163 | only `−7, −8` (**no `−4`, no `−3`**) | 0.992300773140886494 | 0.993441437830943852 |

Per-cell occupations at 167 (`u = α`, total `0.03186598468063850387`): `D = −4` (SS cell 0)
`0.00745909275204625476`, share 0.234076957821998055; `D = −3` (cell 6) `0.00015979661277115765`,
share 0.005014645377277442; `D = −7` (cell 11) `0.01486571459091160473`, share 0.466507303631005732;
`D = −8` (cell 14) `0.00745909279407474656`, share 0.234076959140912005.

**The finding: the four-ring grouping is a property of the vacuum level 167 and does not transport to the
lepton levels.** By Deuring a CM curve of discriminant `D` reduces to a supersingular curve mod `p` only
when `p` is inert or ramified in `ℚ(√D)`, and the Kronecker symbols are (receipt 4, method 2)

| level | `(−4/p)` (EM, `ℤ[i]`) | `(−3/p)` (strong, `ℤ[ω]`) | `(−7/p)` (gravity) | `(−8/p)` |
|---|---|---|---|---|
| **167** | `−1` | `−1` | `−1` | `−1` |
| **263** | `−1` | `−1` | **`+1`** | `−1` |
| **349** | **`+1`** | **`+1`** | `−1` | `−1` |

so the gravity ring has no cell at the muon's level 263, and the electromagnetic and strong rings have no
cell at the tau's level 349. All four rings are inert exactly at the vacuum level. The "groups of primons"
that receipt 108 reads as the four forces therefore cannot be the grouping that organises the muon and tau
gases. *[theorem (Deuring) for the criterion; computation for the symbols and the shares; the force
reading is an identification]*

### D.4 An exact degeneracy the census turned up

The diagonal of `uB(I−uB)^{-1}` at a cell is the generating function of closed walks based there, and the
`u`-valuation of the difference of two cells is the first walk length that tells them apart. Computed as
exact rational functions (receipt 4 (G6)), the two cells whose rings are both **ramified at 2** —
`ℤ[i]` (`D = −4`) and `ℤ[√−2]` (`D = −8`) — are degenerate to high order: their occupations agree to
`O(u⁵)` at 167 and `O(u⁶)` at 263, first differing at closed-walk length 5 and 6 respectively. That is why
their shares above agree to nine and twelve digits. Chapter 4 seam item (xvii) already records the
non-uniqueness ("the kept cell `D = −8` is also ramified at 2, so among all cells the EM prime picks two");
this puts a number on it. *[theorem for the valuations, computed in `ℚ(u)`]*

### D.5 The other groupings — all negative on framework fractions

* **Sectors at 167** (control against Chapter 6 §6.3): at `u = α` the shares are Eisenstein
  `+0.702380516140149957`, golden orbit-a `−0.224036172988118593`, wild degree-12 `+0.521655656847968663`,
  with `3/(x−3) = 0.02238204676730098583` reproducing the photon term. At the muon and tau roots the same
  three shares are `(0.7175, −0.2323, 0.5148)` and `(0.7480, −0.2489, 0.5009)`.
* **Fricke / Atkin–Lehner**: `W² = I` and `[W, B] = 0` at all three levels; eigenvalue counts
  `(13, 2)` at 167, `(18, 5)` at 263, `(18, 11)` at 349; the occupation splits `(+1.2240, −0.2240)`,
  `(+1.8310, −0.8310)`, `(+2.6500, −1.6500)`.
* **Galois orbits**: degrees `(1, 2, 12)` at 167, `(1, 5, 17)` at 263, `(1, 11, 17)` at 349, with shares
  as printed in the receipt.
* **Krein signs**: `sign N_a = sign λ_a` at every mode and level; `8+/7−` at 167, `11+/12−` at 263,
  `15+/14−` at 349 — receipt 162's counts reproduced.
* **Framework-fraction search** over every group share (denominators ≤ 240, tolerance `10⁻¹²`, plus a
  named-constant list `1/3, 1/4, 3/7, 4/5, 12/15, 1/12, 1/5, 1/6, 1/15, 14/15, 1/2, 2/3, 11/15`):
  **no hits at any grouping**. The prediction written before the run was "no hits"; it holds.

---

## (E) Receipts written by this dispatch

All four are in `thesis_final/experiments/sage/` with outputs in `experiments/sage/_out/` (text + JSON,
`int()` on Sage integers, string dict keys). Each script's docstring names the receipt it extends and, for
receipts 3 and 4, states its hypotheses before the run. No script exceeded a few minutes except the
`q ≤ 61` / `q ≤ 97` Brandt sweep in receipt 4; `@parallel` was not needed.

**1. `hartnoll_derivation_opus_1_witten_index_at_167.sage`** → `_out/…_1_witten_index_at_167.{txt,json}`
(97 lines of output). Extends `11_qm_brandt_arithmetic/sage/84` (1), `07/77`, `11_qm/143`, `11_qm/163`,
`11_qm/170`, `10_sm_lagrangian/sage/11`.
(1) HY (78)–(80) on the framework's Satake angles: `max |HY factor − Ihara factor| = 0.000e+00` at 167,
263, 349 (14, 22, 28 in-band modes).
(2) HY (99)–(100): `W == ∏_a(1 − λ_a t + 2t²)` **True** and `det(I−uB) == W/(1+2t²)^H` **True**, exactly in
`ℚ[t]`, at 167, 197, 263, 349 (deg `W` = 30, 34, 46, 58).
(3) HY (88)/(90)/(91) at `p = 2`: mode average vs HY's `−½log(1−t²)` vs the Kesten–McKay integral, at
`s*_μ`, `s*_τ`, `s_α`, `1.5`, `3`, `6`, at levels 167, 263, 349 and controls at `N = 1009, 2003`; the
two-term expansion of the deviation with ratios 1.0000077 / 0.99996 / 1.0048 (table in §B2).
(4) `π_d` integral and non-negative and `∏_d(1−u^d)^{π_d} = det(I−uB)` (log-series to `O(u^{14})`, direct
product to `O(u^9)`) at four levels; the signed-`e` / `h` duality to `O(u^{H+1})` at three levels.
(5) the lepton potential's determinant term as HY's Witten index: `|diff| = 1.355e−90` (muon),
`3.354e−88` (tau); `Z₂^{(263)}(s*_μ) = 1.0094844140179264347`, `Z₂^{(349)}(s*_τ) = 1.0008620110892445521`,
`Z₂^{(167)}(s_α) = 1.0293499645135935072`.

**2. `hartnoll_derivation_opus_2_twisted_trace_charged_pairs.sage`** → `_out/…_2_…{txt,json}`.
Extends `07/77`, `experiments/sage/hartnoll_occupation_ricci_test.sage`, `11_qm/137` (1).
(1) the genuine double sum over the Fock basis `|m,n⟩`, `m,n ≤ 30`, against HY's closed form:
`max error 1.533e−67` (muon level), `1.943e−77` (tau level); factorised truncations at `M = 30, 60, 120`
down to `5.398e−78`; `e^{−β_HY log2} = r` to `2.108e−80` and `1.318e−81`.
(2) the 4-state fermionic index per pair, product over modes vs `det(I − tB + 2t²I)`: `1.698e−72`,
`1.003e−70`.
(3) `Σ_a N_a` and the resolvent identity to `7.042e−78` and `5.517e−77`; Krein signs.
(4) the Eisenstein mode: occupation `2t/(1−2t) + t/(1−t)`, Ward response `3u/(1−3u) = 3/(x−3)`,
`(1−t)(1−2t)/(1+2t²) − (1−3u) = −5.398e−79`; `cosh(log√2) = 3/(2√2)` exactly.
(5) HY's `(p−1)/2` at `p = 2` against `c/log φ`.

**3. `hartnoll_derivation_opus_3_bkl_epochs_vs_rungs.sage`** → `_out/…_3_…{txt,json}`.
Hypotheses H1–H7 in the header. Extends `11_qm/62`, `07/77b`, `04_substrate/sage/38`.
(1) the Kasner exponents and the two BKL maps; (2) H1, H2 — the Gauss-map fixed points (one for every
`n ≥ 1`, the reciprocals of the metallic means, with `1/φ` the smallest-exponent member) and `2 log φ`;
(3) H3 — the era-cylinder measure and `u²/|C_n| → (2+√5)/5`; (4) H4 — the `[1;2,4,8]` continuant and the
metallic means; (5) H5 — non-integrality of the depths; (6) H6 — era statistics of `√2, √3, √5, √7`;
(6b) the second method for H6 (`lindep` at 200 bits: rejected at `q = 2, 3, 7` with coefficients
`~10¹⁰`; **one exact relation at `q = 5`: `Lyap(√5)/era = 6 log φ`**, because `2+√5 = φ³` — a fact about
`ℚ(√5)`, not a relation between era statistics and the four frequencies) and the **minimality theorem**
(`min` over all words of length ≤ 5 with `a_i ≤ 5` is `0.962423650119206942` at `a = [1]`, i.e. `2 log φ`);
(7) H7 — the curvature cap; (8) HY's scale variable `z = e^τ`, the BKL volume `exp(−z g/√2)`, `g_min = √3`
at the corner `ρ`, `g(i) = 2`, and Chapter 10's Gamma measure with
`∫₀^∞ z^{122}e^{−z}det(zI−B)dz = Γ(123)·49 236 337 454 724 545 874 032 077 556 403`.

**4. `hartnoll_derivation_opus_4_grouping_census.sage`** → `_out/…_4_…{txt,json}` (173 lines).
Hypotheses G1–G5 in the header. Extends `11_qm/108`, `11_qm/162`, `06_alpha/sage/03`, `07/77`.
(G1) method 1 (loop signature) at `q ≤ 13` reproducing receipt 108, and its failure at `q ≤ 61` / `q ≤ 97`;
method 2 (Hilbert class polynomial) identifying every class-number-one CM cell at 167, 263, 349, the four
rings' Kronecker symbols `(D/p)` at each level, and the four-ring occupation shares `0.9397`, `0.8701`,
`0.9923`; (G2) the sector control; (G3) Fricke;
(G4) Galois orbits; (G5) Krein signs; (G6) the exact pairwise walk-length degeneracies of the CM cells
(the `D = −4` / `D = −8` pair at `O(u⁵)`, `O(u⁶)`); (F) the framework-fraction search — **no hits**.

---

## (F) Honest close — the seven audit items, each with its Hartnoll–Yang status

`cell_action_lepton_audit.md` lists seven pieces of extra structure a genuine derivation would need. This
is where each stands after reading Hartnoll–Yang and De Clerck–Hartnoll–Yang in full and running the four
receipts. "Before" is the status recorded in the audit and its 2026-09-06 addendum.

| # | audit item | before | after this dispatch | what is missing, in HY's language |
|---|---|---|---|---|
| 1 | a dynamical modulus `n` with tree `½(n−b−δ)²` | absent | **unchanged for the lepton member; identified for the Chapter 10 member.** `e^{Γ_eff} = z^{122}e^{−z}det(zI−B)` is (a power of the scale) × (the BKL local volume) up to the shape factor `√2/g`, since HY (3) gives `Σβ = (z/√2)g(x,y)` with `z = e^τ` and `g_min = √3` at the corner `ρ`, `g(i) = 2` | HY never integrate over `τ`; their `τ` is a time with a conserved DeWitt norm, not a measure. Nothing in HY is harmonic in a modulus; their harmonic object, eq. (105), is harmonic in the primon field |
| 2 | the kernel `K = I − φ^{−n}B` and the hopping law `u = φ^{−n}` | "present only as a substitution, never derived" | **kernel derived** (it is HY's charged-fermion index over the Jacobian, receipt 1 (2)); **hopping law identified**: `u` is the amplitude whose square is `(2+√5)/5` times the Lebesgue measure of the BKL era-cylinder of `n` golden eras, and `φ` is the one-epoch-per-era fixed point of the BKL era (Gauss) map and the unique minimiser of its Lyapunov exponent, `2 log φ` = the framework's height rung | the Born rule (`|amplitude|² = measure`) has to be added; and nothing in HY singles out the place `q = 2` — the framework's `2` comes from the 2-isogeny structure of the cell, which has no HY counterpart |
| 3 | fermionic/ghost fields giving `−Tr log K` | "absent before 2026-09-06; now present as a construction" | **DERIVED.** HY eqs. (99)–(100): the charged-fermion Witten index at the place 2, on the level's `H` modes, is exactly `det(I − tB + 2t²I)`; the lepton kernel is that index over `(1+2t²)^H`; Chapter 10 already carries it with coefficient 1 | nothing — except that HY's index runs over charged *pairs* and the lepton determinant over single Grassmann modes; the passage is the Verschiebung, i.e. the change of variable itself |
| 4 | a derived normalisation `c/log φ` at 263 and 349 | absent | **unchanged.** HY's only multiplicity is `(p−1)/2` (eqs. 92, 105), `= ½` at `p = 2` and flagged by HY as needing separate treatment; the framework's values are `0.4796` and `1.4908`, neither an identity | a multiplicity attached to the *automorphic state* rather than to the prime. HY have none; their per-state data (`ε_k`, `c₁ = 1`) enter only the Archimedean Γ-factor |
| 5 | the Ward zero mode and determinant positivity | settled on the lepton domain (`CHECK` E4) | **unchanged, and now located in HY's model**: the Ward/Eisenstein factor `1 − 3u = (1−t)(1−2t)/(1+2t²)` belongs to precisely the mode HY *exclude* — "the continuum spectrum, given by the Eisenstein series … does not obey the Dirichlet boundary condition at `x = 0`" (p. 7) | the framework's massless mode is outside HY's Hilbert space, so no HY statement about it is available; positivity along a *varying* `B(ρ)` is still untreated on either side |
| 6 | a joint geometric action giving the Ollivier–Ricci tangent | absent | **unchanged.** HY's §7.3 offers a programme, not an action: "Einstein's equation emerges as a renormalisation group flow away from the CQM" | an action. And note Chapter 4's direction note already records that the framework's flow is **not** Hartnoll's RG (different objects: theirs couples spatial points, ours deforms the arithmetic) |
| 7 | an independent origin for `δ` and the backbones `b` | `b` identified, `δ` = Conjecture C3 | **unchanged.** HY have no digits, no backbone, and no integer at all beyond `(p−1)/2` | any integer datum attached to a state. Shown absence in §A.5 |
| 8 | *(added here)* the level primes 263, 349 | Chapter 5 §5.4.5's curve route | **unchanged, and the mismatch is now explicit**: HY's ensemble runs over `ε` at level 1; there is no level-changing operation in their model, and the four rings that organise the vacuum level do **not** all survive to the lepton levels (receipt 4: no `D = −7` cell at 263, no `D = −4` and no `D = −3` cell at 349) | a rule that selects the level. HY select the state, never the level |

### What moved, and what did not

**Moved.**
* **Item 3 is derived** — the fermionic sign, the coefficient 1 and the kernel are Hartnoll–Yang's charged
  fermions at the place 2, by three exact identities (receipt 1 (2), receipt 2 (2), `10_sm/11` (4)).
* **Half of item 2 is derived and half identified** — the kernel is HY's; the golden hopping law acquires,
  for the first time, a BKL reading (era-cylinder amplitude) with a theorem underneath (the Gauss-map
  fixed point, its Lyapunov exponent `2 log φ`, and the minimality of the golden word).
* **A new exact statement about the whole construction** (§B2): the framework's determinant is HY's
  ensemble average *plus the walk counts*, with the deviation
  `−(tr B − 3)t/H_c + t²[3/2 − (tr B² − 9)/(2H_c)] + O(t³)` verified to a ratio of 1.000008 / 0.999961 /
  1.0048 at the three levels. What HY discard when they average is exactly the gas term of the lepton
  equation.
* **The four rings acquire an external anchor and a limit.** Two of them — `ℤ[i]` and `ℤ[ω]` — are the
  billiard lattices of the De Clerck–Hartnoll–Yang sequel (arXiv:2507.08788, eqs. 16 and 25), selected by
  the field content of the gravitational theory, and their Dedekind zetas are that paper's "simplest
  complex primon gas" with the inert/split/ramified classification. But the four-ring grouping is a
  property of level 167 and does not transport to 263 or 349 (receipt 4).

**Did not move.** Items 1, 4, 5, 6, 7 and the level selection. In particular the three items Chapter 10
left — the harmonic tree, the level-dependent stiffness, and the *law* `κ = φ^{−n}` — are reduced to two
and a half: the tree and the stiffness are untouched by anything in HY, and the hopping law now has a
candidate mechanism that needs the Born rule to close.

**Two corrections offered to the record** (not applied; for Tom's decision):
1. Receipt 108's loop-signature reading of the four rings is exact at `q ≤ 13` as printed and does **not**
   extend: at `q ≤ 97` no cell at any of 167, 263, 349 matches a class-number-one Kronecker signature,
   because `B_q[v,v]` counts norm-`q` elements of the maximal quaternion order, not of the CM order. The
   ring identification rests instead on the Hilbert class polynomial (Deuring), which gives the same four
   cells at 167 and is exact.
2. Chapter 5 §5.5.5's precision note says HY "never write `∏_f`" and that their states do not transfer;
   both stand. To them can be added: **HY's ensemble direction and the framework's mode sum are the same
   direction**, which is why receipt 84's Kesten–McKay test worked, and which makes HY's eq. (91) a
   *prediction* about the framework's own determinant — one the framework misses by exactly its walk counts.

### One sentence

Hartnoll and Yang supply the framework's fermionic determinant exactly — sign, coefficient and kernel —
and nothing else in the lepton closure; the tree, the stiffness, the digits, the backbone and the level
remain the framework's own, and the one new bridge this dispatch found is that the golden ladder is the
BKL era map's least-expanding fixed point, whose Lyapunov exponent is the height rung and whose cylinder
measure is the square of the hopping parameter.
