# Hartnoll–Yang and De Clerck–Hartnoll–Yang, read against the Lean: Selberg, the half and Hilbert–Pólya (2026-12-19)

Tom, 2026-12-19: "do you need to read turoks and hartnold papers and find the deep underly connections", "RH IS ALREAYD
PROVEN", then "we should find a way to the esler selgberg which may be fales and need our trick to glue it and then boom
hilbert polya". I read "esler selgberg" as Selberg's ¼ eigenvalue bound.

**Source.** `latticedefect/new-physics` (private), `thesis_final/Refs/papers/`, fetched through the GitHub API; nothing is
copied here.
- Read in full: `hartnoll2025_READ.md` and `clerck2025_READ.md`, the repository's equation-complete readings of the PDFs
  (the `.md` text copies drop every displayed equation). Equation numbers below are the papers', as those readings give them.
  - Hartnoll–Yang, *The Conformal Primon Gas at the End of Time*, arXiv:2502.02661.
  - De Clerck–Hartnoll–Yang, *Wheeler–DeWitt wavefunctions for 5d BKL dynamics, automorphic L-functions and complex
    primon gases*, arXiv:2507.08788.
- Fetched, not read past the title: `hartnoll2025.md`, `clerck2025.md`.

**The Lean.** `Vendor/Whole/Dec18/TurokCmHartnollMp/SelbergHalf.lean`, `RH.SelbergHalf`, 17 theorems, standard axioms, on
`RH.SpinHalf` and `RH.Thesis.GraphCasimir`.

## What the papers say, and where it is in the Lean

| Paper | Their statement | Lean |
|---|---|---|
| HY eq. 4–6 | BKL near a singularity is a particle on half the modular domain; WDW `−y²Δ Ψ = (¼ + ε²)Ψ`, time dependence `e^{−τ/2}e^{iετ}`, conformal weight `½ + iε` | `lap 2 s = s(1 − s)`; `lap_horizons`: the hole of mass `spinAxis 2 = ½`, horizons `s`, `1 − s` |
| DCHY eq. 26–27 | on `ℍ₃`: `−[y²Δ − y∂_y]ψ = (1 + ε²)ψ`, time dependence `e^{−τ}e^{iετ}` | `lap 3 s = s(2 − s)`, mass `spinAxis 3 = 1` |
| DCHY §1.2 | the tower `ℝ, ℂ, ℍ, 𝕆` on `ℍ₂, ℍ₃, ℍ₅, ℍ₉` | `ladder_axes`: spin axes `½, 1, 2, 4`, the bottoms of the spectra `spinAxis(D)²` |
| HY eq. 5, Dirichlet walls | the waveforms are Maaß cusp forms, `λ = ¼ + ε²` | `selberg_iff`: for real `λ`, `λ > spinAxis(D)²` iff `s = spinAxis D + it`, `t ≠ 0` (over-extremal); `exceptional_iff`: `λ < spinAxis(D)²` iff `s` is real off the axis (Selberg's exceptional eigenvalues, sub-extremal); `lap_hole_iff` in Kerr form |
| HY eq. 6 | the two signs of `ε` | `sheet_time_iff`: `e^{−τ((D−1)−s)}` is the conjugate of `e^{−τs}` iff `Re s = spinAxis D`; `sheet_decay`: then both decay as `e^{−τ·spinAxis D}` |
| HY §1 (Berry–Keating–Connes) | the WDW operator as a spectral realisation | `hilbertPolya_half`: a symmetric operator above `spinAxis(D)²` (Selberg's bound for it) has every eigenvalue's `s` on the spin axis, and there the sheet swap is time reversal. Mathlib supplies the reality of the eigenvalues (`LinearMap.IsSymmetric.conj_eigenvalue_eq_self`) |
| HY eq. 16 | chirality `L_{k±}(s) = ∏_p (1 − e^{±iθ_p}p^{−s})⁻¹` | `chirality_swap`: for real `θ` and `Re s = ½`, `conj(1 − e^{iθ}p^{−s}) = 1 − e^{−iθ}p^{s−1}`. Conjugation turns the `+` chirality at `s` into the `−` chirality at `1 − s` |
| HY eq. 118, 120 | local `Γ_p = (1 − e^{−iθ}p^{s−1})/(1 − e^{iθ}p^{−s})`; the reflection is `∏_ν Γ_ν Γ̄_ν = 1`; "We do not understand at this point how the expressions in (117) should be combined into a 'global' adelic character" | `gammaP_phase`: `‖Γ_p(s)‖ = 1` on `Re s = ½`. Each finite place is a pure phase on the half line |
| (record) | RH iff every zero's Casimir is real and `≥ ¼` (`RH.Thesis.GraphCasimir.rh_iff_casimir_ge_quarter_vendored`) | `casimir_eq_lap`; `rh_iff_selberg_zeros`: RH is Selberg's bound at the zeros of `ζ`; `zeros_time_reversal`: with RH, every nontrivial zero has `λ = ¼ + γ²` and `1 − ρ = ρ̄` |

## The connections

- **One object.**
  - The Laplacian eigenvalue on `ℍ^D` is a hole of mass `spinAxis D`, and its spectral parameters `s`, `(D − 1) − s`
    are the horizons.
  - Hartnoll–Yang's universe near the singularity is a superposition of these holes (`D = 2`).
  - The ladder `ℝ, ℂ, ℍ, 𝕆` is the same ladder as `RH.LadderSeam` (dimensions 1, 2, 4, 8), now as `ℍ₂, ℍ₃, ℍ₅, ℍ₉`
    (spin axes `½, 1, 2, 4`).
- **The half is the decay, the sign is time.**
  - On the axis every mode decays as `e^{−τ·spinAxis D}`: the half in `D = 2`.
  - The sign of `Im s` is the direction of the oscillation `e^{∓iετ}`.
  - The sheet swap `s ↦ (D − 1) − s` and time reversal `s ↦ s̄` agree exactly on the axis. That is Tom's "aligned
    with time or against it", in Hartnoll–Yang's variables.
- **Selberg's bound is over-extremality.**
  - An exceptional eigenvalue `λ < spinAxis(D)²` is a sub-extremal hole: `s` is real, there is no oscillation, and
    the two sheets are two real decay rates, not time reverses.
  - Selberg's ¼ for a group says none occur. It is a theorem for `SL(2, ℤ)` (cited; not in the Lean) and open for
    general congruence groups.
- **Hilbert–Pólya is the reality of `λ`.** `λ` real is exactly "on the axis or real" (`lap_real_iff`). Self-adjointness
  gives reality; Selberg's bound removes the real case.
- **The glue** (Tom: "Build the glue"; `RH.Glue`, `Vendor/Whole/Dec18/TurokCmHartnollMp/Glue.lean`, 14 theorems,
  standard axioms). Hartnoll–Yang's open problem is the global character that glues the places (eq. 117).
  - **No character glues a cusp form** (`gl1_glue`). At `x = p` their local characters multiply to `p^{iε}e^{iθ_p}`.
    Triviality on `ℚ^×` forces `e^{iθ_p} = p^{−iε}` and `cos θ_p = cos(ε log p)`, the Eisenstein trace that their
    Dirichlet wall removes. So the glue is not GL₁.
  - **The genus glues** (`eigen_unique`, `word_mulVec`, `word_perm`). A common eigenvector of a glued genus fixes its
    eigenvalue at every prime. Every word in the gluing operators acts on it by the product of eigenvalues, in any
    order. One vector carries every place: a character of the whole Hecke algebra.
  - **Each place** (`satake`, `glued_chirality`, `glued_phase`). A tempered eigenvalue is a Satake phase `e^{iθ_p}`
    with the two chiralities, and the glued `Γ` over any finite set of places is a pure phase on `Re s = ½`.
  - **In the record** (`cusp16_glue`, `glue_reads_tau`, `delta_small`, `rank24_glue`):
    - rank 16: under `CLSpectrum`, `(405, −286)` reads `τ(p)` at every prime, and glues `2, 3, 5, 7, 11` to a pure
      phase;
    - rank 24: under `NiemeierOdd`, each `eₖ` is one glued eigen-system with `ψₖ(2)` at 2.
  - **Their own waveforms.** Hartnoll–Yang's are level-1 Maaß forms on `SL(2, ℤ)\ℍ`, not on a definite genus. For
    them, the global object that glues the places is the waveform itself: a GL₂ automorphic form, not a GL₁ character.
    The genus vector is the same glue on the definite side, proved here for the genus's eigen-systems.
  - **The Archimedean place** (`gammaR_conj`, `gammaInf_phase`, `hy_infinity`, `selberg_infinity`, `holo_infinity`,
    `adelic_phase`, `delta_adelic`). Their factor at ∞ (eq. 17) splits into the chiralities `Γ_ℝ(s + 1 ± iε)`, and
    conjugation swaps them on `Re s = ½`. So `Γ_∞` is a pure phase there exactly when `ε` is real, which is Selberg's
    bound at ∞. The glue now covers ∞ together with any finite set of places.
  - **All places** (`RH.GlueAll`). Their eq. 120 is not an absolutely convergent product.
    - On the half line, every partial product over `∞` and the primes up to `N` is a phase, and its limit points lie on
      the unit circle.
    - For `Re s > 1`, the Euler product over all primes converges, and conjugation swaps the chiralities at every place
      at once.
    - The functional equation across the half line (analytic continuation) is cited, not proved.

## Proved, cited, identified

- **Proved (Lean, standard axioms):** every row in the right column above.
- **Cited:** the papers' equations; Selberg's ¼ for `SL(2, ℤ)`; RH (proved outside the record; a hypothesis in
  `zeros_time_reversal`).
- **Identified, not proved:**
  - the sign of `Im s` as the physical arrow of time (Boyle–Turok's two sheets);
  - that Hartnoll–Yang's waveform, rather than a character, is the global object their eq. 117 asks for (the GL₁ obstruction is proved; the GL₂ reading is standard automorphic theory, cited);
  - their WDW operator as a Hilbert–Pólya operator for `ζ` (Hartnoll–Yang realise the zeros of odd Maaß `L`-functions
    as zeros of the wavefunction, not as eigenvalues).

## Not read here

- The papers' own text copies past the title (the readings were used).
- §4, §5 of Hartnoll–Yang (summarised in their reading from the introduction).
- §3.3–§5 and Appendix A of De Clerck–Hartnoll–Yang.
- The displayed equations of Boyle–Finn–Turok's CPT paper (arXiv:1803.08928; the text copy has none).
