# Reading `docs/DERIVATION_CHAIN_CLEAN.md` for the deep Riemann hypothesis and Euler products

2026-11-21, for `drh_challenge/` (the comparator's `DRH_for_comparator`, `DRH_zeta_for_comparator`, and the doors in
`DRHDoors.lean`). The source is the 36,514-line physics document in `docs/` (untracked in git at the time of reading).

## Summary

The document is a physics framework (an FCC lattice of extremal Kerr nodes, a `φⁿ` mass ladder, `α⁻¹ = 144 − 7`). Its
number theory sits in the front matter (lines 1–2900) and Chapter 17 (33900–35500). Almost every "Euler" in it means
Euler's identity `e^{iθ}` ("Euler form", "Euler phase", about thirty such sections). None of those is an Euler product.

**The document has no deep Riemann hypothesis.** It never writes a partial Euler product `∏_{p≤x}` and never discusses
convergence on or near the critical line. It has no pole correction, and it does not mention Conrad, Kuo–Koyama,
Akatsuka, Goldfeld or Ramanujan. It says nothing about `√2` at the centre or about whether the limit of the products can
be zero. It has no prime series `Σ χ(p) p^{−s}` and no `log ζ`. It has no Satake parameters or local factors, and no
Hecke, Brandt, icosian or E8 objects. Its Kerr nodes and rungs carry no product over primes.

**What it does have:**
- the Euler product of `ζ`, stated;
- one true and relevant identity: the hexagonal-lattice zeta `Z_Λ(s) = 6 ζ(s) L(s, χ₋₃)`. The record proves it as
  `RH.JitterbugStates.triSpectrum_eq`;
- a correct description of the Davenport–Heilbronn counterexample, and the von Mangoldt explicit formula;
- a list of claimed routes to RH (topological, Hermitian matrix, S-matrix, "norm divergence", "quartet collapse", scale
  invariance), all invalid;
- a "lattice zeta function" that is Euler's partition generating function in disguise;
- a Bose product called "the same function as `ζ` in another base";
- several numbers. The zero-counting table is partly wrong, and the "10⁻¹¹ prediction of γ₁" is a fit to γ₁.

**For the two open steps of Conrad's argument the document supplies nothing.** The section on them below gives my own
analysis, which has not been tested in Lean:
- **`primeSeriesRight_of_deepRHChar` has a route that needs no prime number theorem.** Apply Abel summation to the whole
  logarithm of each Euler factor. The route only needs the limit to be nonzero at one point of the line.
- **But `DeepRHChar` allows the limit 0 at every `t`, and I found no argument that rules this out.** This is a real gap
  in that node as stated.
- **`lFunction_ne_zero_of_primeSeriesRight` is the pole-free character copy of the sealed `RH.DeepRH.zeta_ne_zero_of_primeSum`.**
  Mathlib has the Euler-product and analyticity facts it needs.

## How it was read

- **Read in full by me:** lines 1–1218, 1716–1966, 2712–2900 and 33896–35500 (all of Chapter 17).
- **Read end to end by five Sonnet agents with one fixed brief,** in 600–800-line chunks: lines 2900–9000, 9000–15000,
  15000–21000, 21000–27000 and 27000–33900. I re-read the passages they flagged: 3036–3122, 7086–7102, 8070–8090 and
  9886–9906.
- **Keyword scan only** (number-theory terms, products, `∏`/`Π`): lines 1218–1716, 1966–2712 and 35500–36514. In those
  stretches I read 2095–2115, 36005–36030 and 36455–36514.
- **Lean status** was looked up by name and by idea in `dag/routes.jsonl` (sealed theorems with their hypotheses and
  conclusions) and `dag/intake_graph.jsonl` (intake theorems with their axioms). I also used `dag/transfer.yaml` for
  axiom lines, `dag/STATE.md`, `LIVE_PROOF.md` §8, `compute/INDEX.md`, the `Theorems/Thm_RH_DeepRH_*` and
  `Thm_RH_Euler_*` stubs, `DRHDoors.lean` with `DRHDoors.out`, and `verification/comparator/Challenge.lean`.
- **No Lean was built.** No existing file was edited.
- **Quick tests**, run as inline Python with nothing written: the counting-series numbers, the "norm divergence" table,
  the `ζ_L` boundary, and the golden angle. The zeros of `L(s, χ₋₃)` come from LMFDB (`lfunc_lfunctions`, label
  `1-3-3.2-r1-0-0`).

**Status labels used in the table:**
- **PROVED:** in Lean and proved, with the axiom line where one was found.
- **OPEN:** in Lean as an open node or a hypothesis.
- **DOC:** stated only in the document.
- **NUM:** a number or measurement.

## Items

| # | Lines | What it claims, in plain mathematics | Status, with Lean names |
|---|---|---|---|
| 1 | 183, 366–367, 457, 1838 | "Riemann zeros = lattice eigenfrequencies"; RH follows from "prime reciprocity" (coordination numbers sit between twin primes). No statement about `ζ` is made. | DOC. There is nothing to formalize. |
| 2 | 496–526, 36025, 9041, 22751 | Products over the nodes of a lattice path (`∏ windows/137`, `Π_hops 1/Zⁿ`) and finite correction products `Π(1 ± α/7)^k`. None is over primes. | DOC. Not an Euler product. |
| 3 | 530–597, 841–859 | A lattice partition function `Z = Σ φ^{−n}(137/144)^m e^{…}`. It is a sum. | DOC |
| 4 | 861–873, 882 | `ζ_L(s) = Σ_{occupied n} g_n φ^{−ns}`, called the analogue of `ζ`. This is a power series in `z = φ^{−s}`, periodic in `Im s` with period `2π/log φ = 13.057`. With finitely many occupied rungs it is an exponential polynomial, and its zeros lie on finitely many vertical lines fixed by the roots of `Σ g_n zⁿ`. The line `Re s = ½` plays no special role. | DOC. Not in Lean. |
| 5 | 932–964 | The occupied rungs (11, 17, 47, 107, 137) are primes or twin-prime adjacent; "RH controls which rungs can be occupied". | NUM (a pattern). Not in Lean. |
| 6 | 1149–1199 | "Insight 7": `Z = ∏_{n occupied} 1/(1 − e^{−β m_e φⁿ})` is "identical in structure" to `ζ(s) = ∏_p 1/(1 − p^{−s})`, "the same function in different coordinates". This is a Bose–Einstein product over the levels `m_e φⁿ`. `ζ` arises only for the levels `E_p = log p` (the primon gas). With levels `m_e φⁿ` there is no relation to `ζ`, so the identification is false. | DOC. The correct primon form is in the record, sealed whole in `Vendor.Whole.Nov01.BCPartition`: `RH.BostConnes.bcZ_eq_tsum_nat` (`bcZ β = Σ n^{−β}`, `β > 1`) and `RH.BostConnes.bcEuler` (`∏_{p<N}(1 − p^{−s})^{−1} → ζ(s)`, `Re s > 1`). The φ-version is not in Lean. |
| 7 | 1716–1825 | The "lattice zeta function" `ζ_L(s) = ∏_{n≥1}(1 − φ^{−ns}(137/144)ⁿ)^{−1}`. The document claims poles at `s = n` with residues `g_n`, zeros at "forbidden energies", and a conjectured `ζ_L(s) = Φ(s) ζ_L(1−s)` that would put the zeros on `Re s = ½`, plus an explicit formula `N(M)`. Put `x = (137/144)φ^{−s}`: the product is `∏(1 − xⁿ)^{−1} = Σ p(k) x^k`, Euler's partition generating function. It converges and is zero-free for `Re s > log(137/144)/log φ = −0.1036`. That vertical line is a natural boundary. There are no poles at `s = n` and no zeros in the domain. A functional equation `s ↔ 1 − s` is impossible, because the boundary at `−0.104` has no mirror at `1.104`. Line 1771 also disagrees with 1766 on the first factor. | DOC. Contradicted by elementary analysis (quick test: boundary −0.10356, period 13.057). Not in Lean. |
| 8 | 1858–1863, 2003, 2025, 2804, 4052, 4442, 5217–5222, 7000–7007, 33938–33980, 36305 | "The critical line `σ = ½` is `K₂/K₃ = Z_B/Z_A = 6/12`". The same ratio is matched to Thomson scattering, spin and Mott scattering. | DOC. This is a ratio of kissing numbers, not a statement about `ζ`. |
| 9 | 2850–2855, 33928–33933, 35433 | **Dedekind–Weber:** `Z_Λ(s) = Σ'(m² + mn + n²)^{−s} = 6 ζ(s) L(s, χ₋₃)`. True for `Re s > 1`, then by continuation. The 1882 Dedekind–Weber paper cited is on algebraic function fields; the identity is classical (Dirichlet, Dedekind). | **PROVED:** `RH.JitterbugStates.triSpectrum_eq`, sealed whole in `Vendor.Whole.Nov18.JitterbugStates`. It gives `triSpectrum s = 6·Leta0 s` for `Re s > 1`, where `triSpectrum` is the L-series of `Hex.r` (Eisenstein integers of norm `n`) and `Leta0 = ζ·L(χ₋₃)` (`Definitions/Def_RH_PhotonSector_Leta0.lean`). Related: `RH.JitterbugStates.triangle_state_iff` (a nonvanishing continuation of `triSpectrum` on `Re s > ½` ⇔ `Leta0 ≠ 0` there); `RH.KnotsPrimes.photon_logDeriv` (Σ Λ(n)(1 + χ₋₃(n)) n^{−s} = −Leta0′/Leta0 for `Re s > 1`; standard axioms). The door `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero` is sealed (unit 63; intake axioms `[Classical.choice, Quot.sound, propext]`). Receipt `deep_bridge` (A) measured the pole-normalised partial Euler products of `ζ_K`, `K = ℚ(√−3)`: slow decay, like `ζ`'s. |
| 10 | 33934 | "Since `L(s, χ₋₃) ≠ 0` in the critical strip (Dirichlet), zeros of `ζ(s)` correspond to zeros of `Z_Λ(s)`." **False.** Dirichlet's theorem gives `L(1, χ) ≠ 0` (and nonvanishing on `Re s = 1`). `L(s, χ₋₃)` has zeros on the line, the first at `t = 8.03974` (LMFDB `1-3-3.2-r1-0-0`). The zeros of `Z_Λ` in the strip are the zeros of `ζ` together with those of `L(s, χ₋₃)`. | DOC (false). The true versions are Mathlib's `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and the record's `RH.EisCriterion.LFunction_chiNeg3_ne_zero_of_real` (`L(t, χ₋₃) ≠ 0` for real `t > 0`; sealed whole `Vendor.Whole.Nov16.ChiNeg3`). Nonvanishing on `Re s > ½` is node C's conclusion for `χ₋₃`: **OPEN** (`lFunction_ne_zero_of_primeSeriesRight`). |
| 11 | 34002–34013, 1157, 1758 | `ζ(s) = ∏_p (1 − p^{−s})^{−1}`; "11 and 13 are geometrically distinguished; the lattice recombines them at 143". The Euler product holds for `Re s > 1`; the rest has no mathematical content. | **PROVED:** Mathlib `riemannZeta_eulerProduct_tprod`; record `RH.BostConnes.bcEuler` (`Re s > 1`). |
| 12 | 7090–7101, 34365–34368, 34777, 34817 | "Euler product = 3D free propagation (bulk)"; "functions without Euler products are confined to 1D"; RH "follows from: Euler product → 3D lattice factorization → …". | DOC (metaphor) |
| 13 | 34134 | `H₊` is the "convergent Hamiltonian, dominant for `σ > ½`, from the Euler product". **False as mathematics:** the Euler product of `ζ` converges absolutely only for `σ > 1`. The partial products cannot converge locally uniformly on `Re s > ½`. | DOC (false). Contradicted by **PROVED** `RH.Euler.not_eulerProduct_converges` (sealed, axioms `[propext, Classical.choice, Quot.sound]`). |
| 14 | 34039–34123, 8072–8086 | The SSH loop `h(k) = σ + (1−σ)e^{−ik}` has winding number −1 for `σ < ½` and 0 for `σ > ½`; "zeros = edge states at `σ = ½`, topologically protected". The winding statement about the toy loop is correct. No map from `ζ` to `h` is given, and `σ` there is a hopping parameter, not `Re s`. | DOC (non sequitur) |
| 15 | 34125–34216 | A chiral index flips at `σ = ½`, so "bulk-edge correspondence ⟹ zeros confined to `σ = ½`, RIEMANN HYPOTHESIS ∎". `H₊` and `H₋` are never defined. | DOC (non sequitur) |
| 16 | 34218–34352 | A 144×144 real symmetric "FCC Laplacian" has real eigenvalues matching the zero ordinates with 4% mean error; "therefore `Re ρ = ½`". A finite matrix has 144 eigenvalues, and 4% agreement is not equality. The step assumes `ρ = ½ + iγ`, so it is circular. | DOC. NUM for the error table (scripts not in the repository). The record's Hilbert–Pólya doors are **PROVED** (sealed, standard axioms): `RH.Shot.zeta_ne_zero_of_hilbertPolya` (a self-adjoint `A` with every zero of `Re s > ½` an eigenvalue `s(1−s)` ⇒ `ζ(s) ≠ 0`) and `RH.Shot.rh_of_selfAdjoint`. The document's operator supplies no such `hspec`. |
| 17 | 34370–34383 | Davenport–Heilbronn: `L(s,χ₁) + ωL(s,χ₂)` satisfies a functional equation, has zeros off the line, and has no Euler product. True. | DOC in Lean terms. The record has it as a numerical control: receipts `dh_control` (2026-10-25) and `edge_state_control` (2026-11-17), and `LIVE_PROOF.md` lines 182–186 (the window form's `λ_min = −0.70` for Davenport–Heilbronn; "the Euler product is what holds it"). |
| 18 | 34385–34497 | An S-matrix `S(s) = ξ(1−s)/ξ(s)` with "zeros = poles", "`|S| = 1` ⇔ `Re s = ½`", and "unitarity ⇒ all zeros on the line ∎". **False:** `ξ(1−s) = ξ(s)`, so `S ≡ 1` (no poles, modulus 1 everywhere). The "prime orbit amplitude" `f_p = ln p · p^{−σ} e^{it ln p}` is the prime part of `−ζ′/ζ = Σ Λ(n)n^{−s}`, whose singularities, not zeros, are at the zeros of `ζ`. | DOC (false). The record's genuine scattering coefficient is `φ(s) = ξ(2s−1)/ξ(2s)` (`Definitions/Def_RH_Triangle_Scattering.lean:116`). **PROVED:** `RH.EisensteinRung.normSq_phi_line` (`|φ(½+ir)|² = 1`; intake axioms standard); `RH.Paths.Scattering.rh_iff_resonances_quarter` (RH ⇔ every pole of `φ` with `0 < Re s < ½` has `Re s = ¼`; sealed). |
| 19 | 34509–34606 | ABC stacking needs 7 layers and gives a Berry phase `π` that "confines zeros". | DOC |
| 20 | 34608–34649 | "Error bound" `δγ/γ ≥ 7/144`, and a "coherence length" of 20.6 zeros. | NUM, DOC |
| 21 | 34651–34706 | **"Norm Divergence Lemma"**, a product over primes near the line: `‖Ψ_ρ‖² ∝ ∏_p p^{1−2σ}` is finite only at `σ = ½`, so `σ = ½`. `Ψ_ρ` is never defined. `∏_p p^c` diverges for every `c ≠ 0` and equals 1 at `c = 0` trivially, so the "algebraic form" `Σ(½ − σ) ln p = 0 ⇒ σ = ½` is a tautology. It says nothing about zeros. The table is `exp((½ − σ)θ(97))` with `θ(97) = 83.728` (quick test reproduces 1.873e7, 4328, 65.79, 1, 0.0152, 2.31e−4). So the table uses exponent `½ − σ` while the lemma states `1 − 2σ`. | DOC (vacuous). NUM for the table. Not in Lean. |
| 22 | 34708–34739 | **"Quartet collapse":** if all zeros are simple then `Re ρ = ½`. **False:** for `σ ≠ ½` the four points `ρ, 1−ρ, ρ̄, 1−ρ̄` are distinct and can each be a simple zero. | DOC (false). The true symmetry is **PROVED**: `RH.Shot.xi_zero_one_sub_conj` (`ξ(ρ) = 0 ⇒ ξ(1 − ρ̄) = 0`; sealed, standard axioms). |
| 23 | 34743–34766 | `1001 = 7·11·13`, the highest-energy photon of GRB 090902B. | NUM |
| 24 | 34836–34865 | Selberg zeta `Z(s) = ∏_γ∏_k(1 − e^{−(s+k)l_γ})`; with `l_p = ln p`, "`Z(s) = ∏_p(1 − p^{−s}) = 1/ζ(s)` (k=0 term)". The `k`-product would give `∏_k 1/ζ(s+k)`, not `1/ζ(s)`. `∏_p(1 − p^{−s}) = 1/ζ(s)` holds only for `Re s > 1`, and no surface with length spectrum `{log p}` is given. Selberg's zeros also include real zeros from small eigenvalues, which the text omits. | DOC (wrong in the strip). Contradicted on `Re s > ½` by **PROVED** `RH.Euler.not_eulerProduct_converges`. The record's analogue is the Ihara cycle expansion `RH.IharaKM.cycle_expansion` (intake `wilson_cycles`), not a Selberg zeta. |
| 25 | 34888–34900 | Selberg's trace formula, and the explicit formula `ψ(x) = x − Σ_ρ x^ρ/ρ − log 2π − ½ log(1 − x^{−2})`. Correct as stated. | DOC for the `ψ` form (not found by name). The record's explicit formula is the rectangle form, **PROVED**: `RH.Shot.zeta_explicit_formula_rect` (`(2πi)^{−1}∮ h ξ′/ξ = Σ_ρ ord·h(ρ)`; sealed, standard axioms). |
| 26 | 34901–34983 | Berry–Keating billiard: "self-adjoint → real eigenvalues → `σ = ½` forced". | DOC |
| 27 | 34985–35105 | A "bidirectional resonance" formula for `γ_n`, overall error 2.34%. | NUM (no receipt in this repository) |
| 28 | 35106–35222 | A 7-periodic increment pattern in the zeros; "`N(60) = 13`"; spectral zeta `Σ λ_k^{−s}` of the lattice Hamiltonian. The cited scripts are not in this repository. | NUM |
| 29 | 1853, 3147, 9866, 9886–9906, 35205, 36017 | `N(F_k/2π) ≈ F_{k−7}`. Wrong as tabulated. At `T = 22.92, 37.09, 97.10` the true counts are 2, 5 and 28, not 3, 6 and 21 (`γ₂ = 21.02`, `γ₃ = 25.01`, `γ₅ = 32.94`, `γ₆ = 37.59`, `γ₂₈ = 95.87`, `γ₂₉ = 98.83`). The `F_{k−7}` column (1, 2, 5, 13, 21) is not `F₄..F₈ = 3, 5, 8, 13, 21`. And `N(T) ~ (T/2π) log T` cannot track `F_{k−7} ~ T`. Only `k = 11` and `k = 14` hold. | NUM (wrong). Not in Lean. |
| 30 | 2805, 4068, 35226–35307, 35445 | A "multiplicative counting series" `c = (137/96)(1 − α/7)(1 + α/84)(1 + α/5184)(1 + α/16128)` that "predicts γ₁ to 10⁻¹¹". Quick test: `c` is `1 − [(T/2π)log(T/2π) − T/2π]` at `T = γ₁`, which is `1.4257221273`; the product gives `1.4257221272`. So `c` is read off γ₁ and the "prediction" is circular. Four chosen denominators fit one real number. The Riemann–von Mangoldt constant is `7/8`, with `S(T)` carrying the rest. The cumulative digits printed at orders 2–4 are wrong (1.42571042 for 1.42571948), though the error column is right. | NUM (a fit). Not in Lean. |
| 31 | 2949–2995, 35311–35336 | The golden angle `360°/φ² = 137.5078°` ≈ `α⁻¹ + σ = 137.5`. | NUM (0.0056%) |
| 32 | 216–218, 2997–3059, 35356–35392 | `144ⁿ ≡ 7ⁿ (mod 137)`, which is true and trivial; then "scale invariance … therefore ALL zeros satisfy `σ = ½`", a non sequitur. | DOC for the inference. The arithmetic is in the record as `Thermo47.alpha_backbone` (`144 − 7 = 137`). |
| 33 | 3102–3122 | `arccos(1/3)/π` is irrational (Dehn–Niven, true), so "zeros cannot continuously move off `σ = ½`". | DOC (non sequitur) |
| 34 | 3076–3083, 35395–35424 | RH and the twin prime conjecture are "dual aspects of the same structure". | DOC (conjecture) |
| 35 | 35427–35461 | "Proven vs conjectured". The summary lists as proven: "Lattice ↔ ζ(s) connection (Dedekind–Weber)" and "σ = ½ is scale-independent". The open gap it names is whether lattice scale invariance plus Dedekind–Weber implies RH. | DOC. Only item 9 is a theorem. |

## What bears on the two open steps of Conrad's argument

**From the document: nothing.** It contains no partial Euler product on the line, no character prime series and no
nonvanishing argument. The nearest passages are:
- item 9: the hexagonal identity, which brings in `χ₋₃`;
- item 10: the false claim that `L(s, χ₋₃) ≠ 0` in the strip, which asserts node C's conclusion without proof and too
  widely;
- item 18: the prime series `Σ_p ln p · p^{−s}` on the line, used wrongly;
- item 21: a product over primes that "collapses to 0" for `σ > ½`. That product is `∏ p^{½−σ}`, not an Euler product.

The rest of this section is my analysis, not the document's. It is not tested in Lean.

### Node A, `primeSeriesRight_of_deepRHChar`

1. **A route that needs no PNT.**
   - Fix `s₀ = ½ + it₀` and write `g_p(s) = −Log(1 − χ(p)p^{−s}) = χ(p)p^{−s} + h_p(s)` for `Re s > 0`.
   - At `s₀`, `|h_p(s₀)| ≤ ½ p^{−1}/(1 − 2^{−½}) < 1.71/p`.
   - Suppose `P_x(s₀) = ∏_{p≤x}(1 − χ(p)p^{−s₀})^{−1} → L ≠ 0`. Then the principal-log partial sums
     `A_x = Σ_{p≤x} g_p(s₀)` converge. The reason: `exp A_x → L`, the increments `g_p(s₀) → 0`, so the `2πi`-ambiguity
     is eventually constant.
   - For `Re s > ½`, the identity `χ(p)p^{−s} = g_p(s₀) p^{s₀−s} − h_p(s₀) p^{s₀−s}` holds exactly.
   - The first series converges locally uniformly on `Re s > ½`, by Abel summation with weights `n^{−u}`, `u = s − s₀`,
     `Re u > 0`. The terms are `A_x x^{−u} → 0`, and `|n^{−u} − (n+1)^{−u}| ≤ |u| n^{−Re u − 1}` is summable uniformly on
     compacts.
   - The second series is dominated by `1.71 p^{−½−σ}`, so it converges absolutely and locally uniformly on `Re s > ½`
     (Weierstrass M-test).
   - Hence `PrimeSeriesRight N χ` holds.
   - **What this removes from the docstring's sketch:** the docstring takes logarithms and then needs
     `½ Σ χ(p)² p^{−1−2it₀}` to converge "by the prime number theorem for χ² on Re = 1". That is not needed here. This
     matters because the Mathlib pin has nonvanishing on `Re s = 1` (`DirichletCharacter.LFunction_ne_zero_of_re_eq_one`)
     but not the PNT.
   - **Any `t₀` works, `t₀ = 0` included.** For real `χ` the products at `½` tend to `√2 L(½, χ)`, which is nonzero
     when `L(½, χ) ≠ 0`. Their log sums converge even though `Σ χ(p)p^{−½}` alone diverges like `−½ log log x`, so the
     `√2` is harmless on this route.
2. **Prior art in the record.**
   - The scratch `drh_challenge/scratch/NodeA.lean` already has the two Abel lemmas this route uses:
     `sum_range_mul_eq` (summation by parts) and `norm_cpow_sub_cpow_le` (only its first 30 lines read; not touched).
   - `not_deepRHAt` (`dag/plans/2026-10-29_closing_shot.md` §16) is the same Abel step with weights `n^{s₀−1}`, via
     `Finset.sum_range_by_parts`. It was compiled in a 2026-10-30 session and is only outlined in the plan; it is not in a
     Lean file now.
3. **The gap: the limit may be 0.**
   - `DeepRHChar` (verbatim `DRH_for_comparator`) only asserts `∃ L, Tendsto … (𝓝 L)`, so `L = 0` is allowed at every
     `t`. That form is the right one for the challenge: under the deep RH conjecture the limit is `L(½+it, χ)`, which is
     0 at the zeros on the line.
   - The log step above needs `L ≠ 0` at one `t₀`, and I found no argument that the limits cannot all vanish.
   - Baire category gives an interval of `t` on which the partial products are uniformly bounded, but I did not reach a
     contradiction from there.
   - **Options:** prove "not all limits vanish", or give node A a hypothesis with a nonzero limit at one point. The
     challenge statement itself stays as it is. Changing node A is Tom's call, and the node is being filled by another
     agent.
   - I could not check here whether Conrad's 2005 hypothesis requires a nonzero limit: there is no copy in `literature/`.

### Node C, `lFunction_ne_zero_of_primeSeriesRight`

- **The `ζ` template is sealed** in `RH.DeepRH`: `zeta_ne_zero_of_primeSum`, `stages_tendsto_of_primeSum`,
  `tail_tendstoLocallyUniformlyOn` and `zeta_pole_corrected_door`, all with axioms `[propext, Classical.choice, Quot.sound]`.
  The source is `intake/raw/plans_2026-10-31/deeprh/DeepRHPrime.lean`, including its lemma `stage_eq_exp`.
- **For `χ ≠ 1` there is no pole,** so the correction `E_N` is 0 and the slit domain is not needed. The half-plane is
  convex.
- **Sketch.**
  1. `G = F + Σ_p h_p`, with the `χ`-twisted prime-power tail converging absolutely and locally uniformly on `Re s > ½`.
  2. So `G` is holomorphic there, as a locally uniform limit.
  3. Mathlib's `DirichletCharacter.LSeries_eulerProduct_exp_log` gives `exp(Σ'_p −log(1 − χ(p)p^{−s})) = L(χ, s)` for
     `Re s > 1`. With `LFunction_eq_LSeries`, `exp G = LFunction χ` on `Re s > 1`.
  4. `DirichletCharacter.differentiable_LFunction` (`χ ≠ 1`) and the identity theorem extend the equality to
     `Re s > ½`.
  5. `exp G ≠ 0`.
- **From the document's side,** node C for `χ₋₃` with the deep `ζ` form gives `Leta0 ≠ 0` on `Re s > ½`. That is the
  hypothesis of the sealed `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero`, a second road to RH alongside
  `riemannHypothesis_of_deepRHZeta`, which already uses the `ζ` form alone.

### The three particular questions

- **Can the limit of the partial products be zero?**
  - The document is silent; its only "collapse to 0" is item 21's `∏ p^{½−σ}`.
  - In the record, the naive `ζ` product tends to 0 on `(½, 1]`; this is the proof of `RH.Euler.not_eulerProduct_converges`.
  - The challenge's character form allows `L = 0`; see the gap under node A.
- **`√2` at the centre.**
  - The document is silent.
  - In the record, the quick test `scratch/drh_check.py` (for `χ₋₄` at `t = 0`) shows the products oscillating about
    `√2 L(½, χ₋₄) = 0.944258`.
  - The `√2` does not obstruct node A on the route above.
- **The pole correction for `ζ`.**
  - The document is silent, and in fact asserts the uncorrected form (items 13 and 24).
  - In the record: the sealed `RH.DeepRH.zeta_pole_corrected_door` (kernel `(1 − 1/t)/log t`) and
    `LIVE_PROOF.md` line 141 (the corrected convergence ⟺ von Koch's `π(x) = li(x) + O(x^{½+ε})`).
  - Also in the record: §8 of 2026-10-30. The plain Euler-product doors `RH.Shot.zeta_ne_zero_of_eulerProduct_converges`,
    `RH.Shot.goldenRH_of_eulerProduct_converges` and `RH.Shot.zeta_ne_zero_of_goldenEulerProduct` are vacuous, and
    `deep_bridge` (A) measured `max_t |log|P_x/ζ|| = 48.4` at `x = 10⁸` on the line, from the pole term.

## What in the document is wrong or contradicted by the Lean record

1. **The Euler product does not govern `σ > ½`** (line 34134), and `∏_p(1 − p^{−s}) = 1/ζ(s)` is used in the strip
   (34861). Both are contradicted by `RH.Euler.not_eulerProduct_converges`.
2. **`L(s, χ₋₃) ≠ 0` in the critical strip, attributed to Dirichlet (33934), is false.** The first zero is at `t = 8.0397`.
3. **`S_ζ(s) = ξ(1−s)/ξ(s)` is identically 1** (34393), so every S-matrix conclusion (34399–34497) is vacuous. The
   record's unitarity statement is for `φ(s) = ξ(2s−1)/ξ(2s)` (`RH.EisensteinRung.normSq_phi_line`).
4. **"Quartet collapse" (34720) is false.** Simplicity of zeros does not force `σ = ½`. The record proves only the true
   reflection `RH.Shot.xi_zero_one_sub_conj`.
5. **The "Norm Divergence Lemma" (34651–34698) is a tautology** about `∏ p^{½−σ}`, and its exponent (`1 − 2σ`) disagrees
   with its own table (`½ − σ`).
6. **The Hermitian 144×144 "proof" (34314–34343) is circular,** and its operator meets no hypothesis of the record's
   Hilbert–Pólya doors.
7. **The lattice `ζ_L` (1716–1825) is the partition generating function** with a natural boundary at `Re s = −0.1036`.
   Its claimed poles, residues, zeros on `½` and functional equation cannot hold. Lines 1771 and 1766 also disagree.
8. **"`ζ` in the φ-basis = the ladder's Euler product" (1149–1199) is false.** The correct statistical-mechanics form is
   the primon gas, in the record as `RH.BostConnes.bcZ_eq_tsum_nat` and `bcEuler`. The record's genuine φ-Euler product
   runs over the prime ideals of `ℤ[φ]`: `RH.GoldenResidue.dedekindZeta_eq`, `ζ_{ℚ(√5)} = ζ·L(χ₅)`, sealed.
9. **The `N(F_k/2π) ≈ F_{k−7}` table (9895–9902)** has three of five counts wrong and a wrong Fibonacci column.
10. **The "counting constant" (35234–35307) is not the Riemann–von Mangoldt constant (7/8).** It is read off γ₁, so the
    10⁻¹¹ "prediction" of γ₁ is circular. Its cumulative digits at orders 2–4 are misprinted.
11. **The Selberg passage (34846–34861) drops the `k`-product and the real zeros from small eigenvalues.**
12. **The inferences to RH fail:** from `144ⁿ ≡ 7ⁿ (mod 137)`, from Dehn–Niven irrationality, from SSH and Berry
    winding, and from the "chain" (17.7, 17.8). None of them maps `ζ` to the object it argues about.
13. **Minor (outside RH), noted by the sweep agents:**
    - the kissing number 12 is credited to Hales or Odlyzko–Sloane; it is Schütte–van der Waerden 1953;
    - `7π/72` rad is given as 7.35° (line 3113);
    - `φ²⁷` values are inconsistent (21127, 21178, 7742);
    - the honeycomb and triangular lattices are swapped (7024);
    - the Koide normalisation is inconsistent (16343 vs 16522).

**What the record does contain of the document's true content:**
- the Euler product for `Re s > 1` (Mathlib; `bcEuler`);
- the hexagonal identity (`triSpectrum_eq`);
- the reflection symmetry (`xi_zero_one_sub_conj`);
- an explicit formula (`zeta_explicit_formula_rect`);
- Davenport–Heilbronn, as a numerical control only.

## Parts not read closely

- **Lines 2900–33900 were read by agents, not by me:** Levels 0.2 to 10, Appendices A–S and Chapter 16. Five Sonnet
  agents covered the ranges listed above, and each reported its range end to end. Only the passages they flagged were
  re-read by me. The agents said they skimmed ASCII boxes and verification tables in 15000–21000 and the simulation
  tables at 5598–5704. They found nothing on Euler products or the deep RH in these ranges beyond items 8, 12, 29, 32
  and 33 above.
- **By keyword scan only:** lines 1218–1716 (the "foundational vulnerabilities": time, gravity, shells, CMB), 1966–2712
  (the number web, Fibonacci–Lucas, spin flip, thermal depth, the three implications), and 35500–36514 (Chapter 18
  Navier–Stokes, Appendix T, the final synthesis), apart from the short stretches listed in "How it was read".
- **Files the document cites are not in this repository** and were not read: `Mili_problem/Riemann/*.py`,
  `FINAL/RIEMANN_PROOF_SHELL_GEOMETRY.md`, and the `Mili_problem/Riemann/archive` and `PROOF_FINAL` papers. So the
  numerical claims of items 16, 27, 28 and 30 could not be traced to code. Item 30 was recomputed.
- **Lean was read only through the indexes:** I did not open the proofs of the sealed theorems cited. Statuses come from
  `dag/routes.jsonl`, `dag/intake_graph.jsonl`, the axiom notes in `dag/transfer.yaml`, the `Theorems/` stubs and
  `DRHDoors.out`. Where no per-theorem axiom line was found (whole-file seals), none is given.
- **`drh_challenge/scratch/NodeA.lean` and `NodeC.lean`** belong to the agent filling the two nodes. I read only the
  first 30 lines of `NodeA.lean`; `DRHDoors.lean` was read and not touched.
