# Ours against one CM type: what the Lean record supplies (2026-11-20)

A lookup from Lean statements (the `theorem`/`def` lines and their hypotheses), not from docstrings or notes. Nothing was
built or run for this file; axioms are quoted only from stored `.out` files. "Sealed" = the file sits under `Vendor/` or is a
`Theorems/` statement closed by `p2m_exact_reverting`; "intake" = under `intake/`, not in the DAG; "untracked" = an intake
file another session is writing now (not committed).

Kinds: (a) inequality/asymptotic at every large x for a Λ-weighted sum over one class / one type / one odd character;
(b) exact at each prime only; (c) a constant; (d) a door from an (a)-type inequality; (e) none.

Notation: `Sz(x) = Σ_{n≤x} Λ(n)(x/n − 1)`, `Gz(x) = Sz(x) − x log x + (1+γ)x`, `Schi χ x = Σ_{n≤x} Λ(n)χ(n)(x/n − 1)`.

## The table

| piece | file:line | Lean statement, in plain mathematics | kind | status | axioms (stored) |
|---|---|---|---|---|---|
| `RH.ForcedSums.classSum_add_le` | intake/raw/plans_2026-11-20/forced_sums/ForcedSums.lean:136 | prime-free: for `l ≥ 3`, a CM type `Φ ∋ 1`, `b > 0`, every `a`: `classSum Φ + classSum Φ* ≤ b·Sz(a/b)` | (a), but for the PAIR `Φ, Φ*` only | intake | standard (ForcedSums.out) |
| `RH.ForcedSums.forcedSumCM` | ForcedSums.lean:448 | `l` prime ≥ 3, `b ≤ a`: `0 ≤ b·Sz(a/b) − (classSum Φ + classSum Φ*) ≤ 3a/l·log(a/b)(1+log(a/b)) + a log l/(l−1)` | (a) for the pair (unconditional, every x) | intake | standard |
| `RH.ForcedSums.riemannHypothesis_of_classSum_lower` | ForcedSums.lean:161 | if ∀ε>0 ∃C,X0 ∀x≥X0 ∃ l≥3, Φ∋1 CM: `x log x − (1+γ)x − C x^{1/2+ε} ≤ classSum Φ x 1 + classSum Φ* x 1`, then RH | (d), hypothesis on the pair sum (lower side) | intake | standard |
| `RH.ForcedSums.twoTypes`, `forcedSumIdentity` | ForcedSums.lean:61, 148 | the dual of a CM type is CM with 1; `b·Sz(a/b) = a(log(a/b) − 1 − γ) + b·Gz(a/b)` | (e) (identities) | intake | standard |
| `RH.GzDoor.riemannHypothesis_of_Gz_bound` | Vendor/Whole/Nov20/GzDoor.lean:364 | σ = ±1; ∀ε>0 ∃C,X0 ∀x≥X0 `σ·Gz(x) ≤ C x^{1/2+ε}` ⇒ RH | (d), ζ alone | sealed | (not in a stored .out read) |
| `RH.UpperLandau.riemannHypothesis_of_Gz_upper`, `ne_zero_of_upper`, `real_zero_free_of_upper` | intake/raw/plans_2026-11-20/real_zeros/UpperLandau.lean:330, 279, 152 | σ = +1 case of the Gz door; general: entire Z, E, R with `(s−1)R = −Z′ + E Z`, `s·Z·M[r] = R`, `Z(t) ≠ 0` for real t ≥ 1, and `r(x) ≤ C x^ε` ⇒ Z has no zero (real ones included) on Re s > ½+ε | (d); the upper sign removes the real-zero hypothesis | intake | standard (real_zeros/scratch/axioms.out) |
| `RH.Remark.riemannHypothesis_of_oneSided_remark`, `zeta_ne_zero_of_oneSided_remark_exponent` | intake/raw/plans_2026-11-20/alpo_remark/RemarkReader.lean:473, 422 | `remarkErr = Gz` written out; same shape as the Gz door; the exponent version: one e>0, `σ·remarkErr x ≤ C x^{1/2+e}` for x ≥ X0 ⇒ ζ(s) ≠ 0 on Re s > ½+e | (d), ζ alone | intake | standard (RemarkReader.out) |
| `RH.OneSided.landau_core` | Theorems/Thm_RH_OneSided_landau_core.lean:48 | `D·zetaReg·M[r] = R` (D, R entire, D(t) ≠ 0 real t>½), `σ r(x) ≤ C x^ε` ⇒ a holomorphic T on Re>½+ε with `(z−b)·D·zetaReg·T = C·D·zetaReg − σ(z−b)R` | (d)-core, ζ-specific | sealed (frozen, closed) | — |
| `RH.OneSided.zetaReg_ne_zero_of_oneSided_general` | Theorems/Thm_RH_OneSided_zetaReg_ne_zero_of_oneSided_general.lean:48 | `D·zetaReg·M[r] = −N·zetaReg′ + E·zetaReg`, one-sided bound ⇒ zetaReg(s₀) ≠ 0 where N(s₀) ≠ 0 | (d), ζ | sealed | — |
| `RH.OneSided.ne_zero_of_oneSided_general_Z` | Theorems/Thm_RH_OneSided_ne_zero_of_oneSided_general_Z.lean:47 | any entire Z with `Z(t) ≠ 0` real t>½: `D·Z·M[r] = −N·Z′ + E·Z`, `σ·r(x) ≤ C x^ε` (x>1) ⇒ Z(s₀) ≠ 0 on Re s₀ > ½+ε, N(s₀) ≠ 0 | (d), general Z: the closest general lemma | sealed | — |
| `RH.FamilyDoor.ne_zero_of_coeff_bound` | intake/raw/plans_2026-11-20/family_door/FamilyDoor.lean:379 | real c with `|c n| ≤ M`; entire Z, `Z(t) ≠ 0` real t>½, `LSeries(Λc) = −Z′/Z + a/(s−1)` on Re>2, `−Z′(1) + (A−a)Z(1) = 0`; ∀ε `σ(Σ Λ(n)c(n)(x/n−1) − a x log x + A x) ≤ C x^{1/2+ε}` ⇒ Z ≠ 0 on Re>½ | (d), any bounded real weight, but Z must be an entire function whose −Z′/Z is the weight's L-series | untracked (another session; err.txt: no errors) | not stored |
| `RH.FamilyDoor.riemannHypothesis_of_Gm_bound` | FamilyDoor.lean:752 | χᵢ ≠ 1, `a₀ ≥ 1`, `aᵢ ∈ ℕ`; `Gm = a₀ Gz + Σ aᵢ·2 Re(Schi χᵢ x + x L′/L(1,χᵢ))`; ∀ε `σ·Gm ≤ C x^{1/2+ε}`; `L(t,χᵢ) ≠ 0` on (½,1) ⇒ RH and each L(χᵢ) with aᵢ ≠ 0 zero-free on Re>½ | (d), ζ PLUS characters, natural weights | untracked | not stored |
| `RH.FamilyDoor.riemannHypothesis_of_one_char_bound` | FamilyDoor.lean:788 | the same for one ψ: `σ(a₀ Gz + a₁·2 Re gChi ψ) ≤ C x^{1/2+ε}`, a₀ ≥ 1 | (d), ζ + one character | untracked | not stored |
| `RH.LettersCharacters.re_Schi_le`, `neg_Sz_le_re_Schi`, `inertCount_nonneg`, `splitCount_nonneg` | intake/raw/plans_2026-11-20/letters_characters/LettersCharacters.lean:84, 97, 113, 118 | every x, every χ: `−Sz x ≤ Re Schi χ x ≤ Sz x` | (a), one character, trivial size only (no x^{1/2} term) | intake | standard (scratch/axioms.out, per NOTES; not re-read) |
| `RH.LettersCharacters.classCount_eq`, `weightCount_eq`, `subgroupCount_eq_re` | LettersCharacters.lean:308, 378, 490 | one residue class: `classCount a x = (1/φ(N)) Σ_χ χ(a⁻¹) Schi χ x`; any class weight w: `Σ Λ w (x/n−1) = Σ_χ ŵ(χ) Schi χ x`; subgroup H: `(|H|/φ(N)) Σ_{χ|H=1} Re Schi χ x` | (a) as an exact identity at every x (no bound) | intake | standard |
| `RH.LettersCharacters.Sz_sub_re_Schi` etc. | LettersCharacters.lean:194 | for a real (±1) χ: `Sz − Re Schi = 2·tails + ramified` | (a) identity | intake | standard |
| `RH.ChiGen.psiGen`, `transform_psiGen`, `LFunction_ne_zero_of_real` | Vendor/Whole/Nov16/ChiGen.lean:186, 252, 141 | `psiGen c t = Σ_{k≤t} Λ(k)c(k)`; its Mellin transform; `L(t,χ) ≠ 0` real t>0 for a real χ ≠ 1 with partial sums in [0,B] and c(1)=1 | (e) / support for the real-zero hypothesis | sealed | — |
| `RH.ChiGen.ne_zero_of_oneSided_dilAvgGenZ`, `…PGenZ` | Vendor/Whole/Nov16/GenDoor.lean:201, 335 | real χ ≠ 1 (values c, |c| ≤ 1), `L(t,χ) ≠ 0` real t>½, weight k on [1,w], 1<w<2, one e>0: ∃C,X0 ∀x≥X0 `σ(dilAvg k w x + dilAvgGen c k w x) ≤ C x^{1/2+e}` ⇒ ζ(s)L(s,χ) ≠ 0 on Re>½+e where dilMult ≠ 0 | (d), ζ + χ with EQUAL weight, dilation-averaged ψ not the Riesz sum | sealed | — |
| `RH.QiCriterion.ne_zero_of_oneSided_dilAvgK`, `…PK` | Vendor/Whole/Nov16/QiDoor.lean:138, 271 | the GenDoor shape for χ₋₄ (no real-zero hypothesis: discharged) ⇒ ζ·L(χ₋₄) ≠ 0 | (d), ζ + χ₋₄ | sealed | — |
| `RH.QiCriterion.riemannHypothesis_of_pfLevelK(_ge_four)` | Vendor/Whole/Nov16/QiCriterion.lean:130, 135 | `PFLevelK x` (∀ pole-free window g at level x, `0 ≤ weilFormK x g`) at every level ⇒ RH | (d) from Weil-form positivity, not an (a)-sum | sealed | — |
| `RH.EisCriterion.riemannHypothesis_of_pfLevelE(_ge_three)`, `leta0_ne_zero_of_pfLevelE` | Vendor/Whole/Nov16/ECriterion.lean:131, 136, 26 | the same for `weilFormE = weilForm + weilFormChi3` (ℚ(√−3)); gives ζ·L(χ₋₃) ≠ 0 on Re>½ | (d) from Weil-form positivity | sealed | — |
| `RH.EisCriterion.LFunction_chiNeg3_ne_zero_of_real`; `RH.QiCriterion.LFunction_chiL_ne_zero_of_real` | Vendor/Whole/Nov16/ChiNeg3.lean:113; ChiL.lean:173 | `L(t,χ₋₃) ≠ 0`, `L(t,χ₋₄) ≠ 0` at real t>0 | (e), feeds the real-zero hypothesis (odd characters) | sealed | — |
| `RH.Bootstrap.GoldenChain.riemannHypothesis_of_pfLevelG(_ge_three)`, `LFunction_chi5_ne_zero_of_real` | Vendor/Whole/Nov16/GoldenChain.lean:260, 267, 563 | `WeilCriterionG` (a stated hypothesis) and `PFLevelG` at every level ⇒ RH; χ₅ is EVEN (ℚ(√5) real) | (d) from Weil-form positivity, with an extra open hypothesis | sealed | — |
| `zeta_ne_zero_of_oneSided_dilAvg` (DilationDoor) | Vendor/Nov15/DilationDoor.lean:283 | one-sided bound on the dilation average of `err0 = Σ(Λ−1)` ⇒ ζ ≠ 0 right of ½+e | (d), ζ alone | sealed | — |
| `RH.KnotsPrimes.LSeries_vonMangoldt_one_add_char` | Vendor/Whole/Nov08/KnotsPrimes.lean:237 | `LSeries(Λ(1+χ)) = −(ζL(χ))′/(ζL(χ))` on Re>1 | (e) (the Mellin identity a ζ+χ door needs) | sealed | — |
| `WeakPNT_character` | intake/raw/thesis_rh/lean_rh_final/PrimeNumberTheoremAnd/Wiener.lean:3920 | `LSeries(Λ·1_{n≡a}) = −(1/φ(q)) Σ_χ χ̄(a) L′/L(χ)` on Re s > 1 | (e) (identity of Dirichlet series, Re s > 1) | intake, third-party copy (PNT+) | — |
| `RH.Stepanov.Auxiliary`, `weilForm_nonneg_of_auxiliary`, `riemannHypothesis_of_auxiliaries`, `nonempty_auxiliary_of_margin` | Vendor/Whole/Nov20/StepanovM5.lean:60, 73, 80, 97 | an auxiliary nonzero integer N with `2·primeComb ≤ Σ mult·log p` and `log|N| ≤ 2M₀² + (1/π)∫ĝ²k` ⇒ `weilForm x g ≥ 0`; auxiliaries on every pole-free window ⇒ RH; an auxiliary exists iff (up to log 2) positivity holds with margin | (d) from per-window data, ζ only, no characters | sealed | — |
| `riemannHypothesis_of_stepanov_windows`, `size_bound` | intake/raw/plans_2026-11-20/stepanov_windows/StepanovWindows.lean:226, 132 | data satisfying `SizeWindows` and `nT·m·b·(nT2/n)/2·(Gz x − 4x^{1/2+ε}) ≤ Err + 2nT m b/x` at every large x ⇒ RH (through the Gz door, σ = +1) | (d), ζ alone | intake | (not read) |
| `RH.AlpoClose.EveryCharacter`, `riemannHypothesis_of_everyCharacter` | Vendor/Whole/Nov20/AlpoClose.lean:25, 40 | GRH for every Dirichlet L right of ½ ⇒ RH | (e) as a door (its input is zero-freeness, not an inequality) | sealed | — |
| `RH.Connect.SheetIdentity.*` | Vendor/Whole/Nov18/SheetIdentity.lean:27–133 | see "The mechanism" §1 | (e) identity + (d) door from Weil-form positivity | sealed | — |
| `RH.LevelJoin.*` | intake/raw/plans_2026-11-20/level_join/LevelJoin.lean | see "The mechanism" §3–4 | (b) at each prime + identity + (d) | untracked (another session) | standard (LevelJoin.out) |
| `RH.BoundGivesHeat.riemannHypothesis_of_ramanujanAt`, `rh_iff_ramanujanAt` | Vendor/Whole/Nov19/BoundGivesHeat.lean:477, 485 | see "The mechanism" §2 | (d) from a one-prime window inequality | sealed | — |
| `RH.BrandtLatch.*`, `RH.PinnedLatch.*`, `RH.PinnedReading.stein_cusp_nonneg` | Vendor/Whole/Nov19/BrandtLatch.lean, PinnedLatch.lean, PinnedReading.lean:79 | see "The mechanism" §2 | (d) with a limit hypothesis | sealed | — |
| `YangMills.HalfStepFamily`, `.Ramanujan` | intake/raw/plans_2026-11-17/ym_gap_newer/LatticeClasses.lean:299, 323 | see §2 | (e) a structure; `Ramanujan` is a finite-dimensional spectral bound | intake | — |
| `RH.FLTRamanujan.Levels.ramanujan_every_level` | intake/raw/plans_2026-11-19/flt_ramanujan/FLTRamanujanLevels.lean:151 | see §2 | (b)-like: Ramanujan at every level p and Hecke prime ℓ ≠ p, from 20 FLT statements as hypotheses | intake | standard with the 20 as hypotheses (AxiomsCheckInputs.out); `sorryAx` when they are filled by FLT's open statements (AxiomsCheckFLT.out) |
| `YangMills.HalfStepOperators.*` | ym_gap_newer/HalfStepOperators.lean:145–190 | Hurwitz half steps of norm 1, 2, 3: `opSum n p = 0` for n = 1..5 and 10 (`design`, `spin_five_zero`); units' sum `= 2ⁿ·24·projection` at n = 6, 8, 12, 14, rank 1,1,2,1; at spin 3, 4, 7 the norm-2, norm-3 operators are −8, 12 / 16, −156 / −128, 6252 times it; spin 6 quadratic relations; trace link | (b)/(c): finite `decide +kernel` facts at p = 2, 3 | intake | HalfStepOperators.out is empty (0 bytes) |
| `YangMills.HalfStepLetters.*` | ym_gap_newer/HalfStepLetters.lean:154–206 | `heckeTr n p` (sum over half steps of Sym^n trace) at p = 1, 2, 3: counts 24, 24, 96; zero at n ≤ 5, odd n, n = 10; `= 24·a_p` at n = 6, 8, 14; `letter_values`; `ramanujan_checked`: `(heckeTr n 3/24)² ≤ 4·3^{n+1}` at n = 6, 8, 14 | (b) at p = 2, 3 only | intake | `propext` / standard (HalfStepLetters.out) |
| `IcosianOperators` (`design` to n = 11, `hecke_two`, `hecke_sqrt5`, `hecke_eleven`) | outside this repository: new-physics/ym_gap/YMGap/IcosianOperators.lean:304, 3223–3232 (theorem lines only read) | icosian half steps vanish up to spin 11/2; at spin 6 the norm-2, √5, 11 sums act by `t_π` on the rank-1 projection | (b) at π = 2, √5, 11 | not in rh-lean; only intake/raw/plans_2026-11-19/icosian_operators/scratch/ym_gap_run1.out (an out-of-memory run, exit 134) | — |
| `YangMills.SupersingularCounts.points_ofJ1728`, `points_ofJ0`, `trace_zero` | ym_gap_newer/SupersingularCounts.lean:127, 136, 145 | over any finite field with q ≡ 3 mod 4 (resp. q ≡ 2 mod 3), `j = 1728` (resp. `j = 0`) has q + 1 points: trace 0 | (b) at each inert prime of ℚ(i) / ℚ(√−3) | intake | standard |
| `RH.Thesis.Ricci.CMFrob.*` (CMFrobFixed) | Vendor/Nov01/CMFrobFixed.lean:65, 76, 139, 186 | at p = 3k+2 (resp. 4k+3), the ([1],[1]) entry of FLT's p-Hecke matrix on the class set of the hexagonal (resp. square) order is 1, and Frobenius fixes the supersingular place e[1] at level p | (b) at each inert prime, AT LEVEL p | sealed | — |
| `MassFormula` (`eichler41/83/167`) | Vendor/Nov01/MassFormula.lean:89–91 | Σ 1/|Aut Eᵢ| = (p−1)/24 at p = 41, 83, 167 | (c) | sealed | — |
| `MotiveLocal.gauss_cube`, `jacobi_norm_sq`, `motive_roots_on_circle` | intake/raw/openai_bridge/lean/OAI/Bridge/MotiveLocal.lean:75, 85, 172 | cubic χ ≠ 1 on a finite field F, ψ primitive: `g(χ,ψ)³ = |F|·J(χ,χ)`; `|J(χ,χ)|² = |F|`; roots u of `(1−Ju)(1−J̄u)` have `|u| = 1/√|F|` | (b) at each finite field | intake (third-party bridge copy) | (no .out read) |
| `GrossKeatingHeight.pointCount_nonneg` | Vendor/Whole/Nov17/GrossKeatingHeight.lean:236 | `1 ≤ a ≤ q` ⇒ `0 ≤ qⁿ + 1 − aⁿ − (q/a)ⁿ` | (b) real algebra at one q | sealed | — |
| `BrandtSeries` (`photon_hasSum`, `rowSum_hasSum`, `eisEigen_eq`) | Vendor/Whole/Nov16/BrandtSeries.lean:216–257 | Dirichlet series of a `BrandtTower`'s Hecke eigenvalues on Re s > 2 | (e) | sealed | — |

Not found as a Lean statement anywhere searched: a class number, `L(1,χ)` as a value (it enters only as `L′/L(1,χ)` inside `gChi`/`Afam` of FamilyDoor), Stickelberger, Bernoulli numbers, Chowla–Selberg, a CM height, a Brandt or theta statement summed over primes.

## The three questions

### 1. A door from a one-sided bound on ONE odd character's twisted sum
No door takes one odd character's sum alone. Every character door also carries ζ:

- `GenDoor` (sealed, real χ only) asks `σ(dilAvg k w x + dilAvgGen c k w x) ≤ C x^{1/2+e}`, i.e. ζ and χ with equal weight, and
  concludes `riemannZeta s * DirichletCharacter.LFunction χ s ≠ 0`.
- `FamilyDoor.riemannHypothesis_of_one_char_bound` (untracked) asks
  `σ * (a0 * Gz x + a1 * (2 * (gChi ψ x).re)) ≤ C * x ^ (1 / 2 + ε)` with `1 ≤ a0`, plus
  `∀ t : ℝ, 1 / 2 < t → t < 1 → DirichletCharacter.LFunction ψ (t : ℂ) ≠ 0`.

The general lemma that covers one character with no ζ is `RH.FamilyDoor.ne_zero_of_coeff_bound` with `c n = 2 Re ψ(n)`,
`a = 0`, `Z = L(ψ)·L(ψ⁻¹)`; it is not instantiated that way in Lean, and it keeps
`hZreal : ∀ t : ℝ, 1 / 2 < t → Z (t : ℂ) ≠ 0`. That real-zero hypothesis is discharged in Lean for χ₋₃ and χ₋₄ (`ChiNeg3`, `ChiL`)
and in general only for the upper sign σ = +1, through `RH.UpperLandau.ne_zero_of_upper` (intake). That lemma needs
`(s − 1) R(s) = −Z′(s) + E(s) Z(s)` and `Z(t) ≠ 0` for t ≥ 1.

### 2. A door for ζ's sum plus or minus character sums (one CM type)
No. The doors that exist:
- the pair `Φ + Φ*` (`riemannHypothesis_of_classSum_lower`, a lower bound, which only reads Gz);
- ζ + χ with equal weight (`GenDoor`, `QiDoor`);
- `Gm = a₀ Gz + Σ aᵢ·2 Re gChi(χᵢ)` with `a₀ ≥ 1` and `aᵢ : ℕ` (`riemannHypothesis_of_Gm_bound`). Every weight is a natural number on `χ + χ̄`. One type's odd part has coefficients `ŵ(χ)`, which are complex and not in ℕ, and the sign is `±`. `Gm` does not cover it.

The closest lemmas are the general one-sided Landau statements, quoted here:

```
theorem ne_zero_of_oneSided_general_Z (Z : ℂ → ℂ) (hZ : Differentiable ℂ Z) (hZreal : ∀ t : ℝ, 1 / 2 < t → Z (t : ℂ) ≠ 0)
    (r : ℝ → ℝ) (D N E : ℂ → ℂ) (hD : Differentiable ℂ D) (hN : Differentiable ℂ N) (hE : Differentiable ℂ E)
    (hDreal : ∀ t : ℝ, 1 / 2 < t → D (t : ℂ) ≠ 0) (hloc : LocallyIntegrableOn r (Ioi 1)) (r1 : ℝ)
    (hinit : IntegrableOn (tailFun r (r1 : ℂ)) (Ioi 1))
    (hrel : ∀ s : ℂ, r1 < s.re → D s * Z s * tailMellin r s = -(N s * deriv Z s) + E s * Z s)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) (ε C : ℝ) (hε : 0 < ε) (hone : ∀ x : ℝ, 1 < x → σ * r x ≤ C * x ^ ε)
    (s₀ : ℂ) (hs₀ : 1 / 2 + ε < s₀.re) (hN₀ : N s₀ ≠ 0) : Z s₀ ≠ 0
```
and `RH.FamilyDoor.ne_zero_of_coeff_bound` (above: any bounded real `c`, provided `LSeries (gC c) s = -deriv Z s / Z s + a / (s - 1)`
for an entire `Z`). Both need the transform to be `−Z′/Z` of ONE entire function. A single type's transform is
`½(−ζ′/ζ) ± Σ ŵ(χ)(−L′/L(χ))` with non-integer `ŵ`. That is not such a log-derivative. So no existing hypothesis shape fits
without a new Landau step for a weighted sum of log-derivatives.

### 3. What the half steps prove
They prove finite kernel computations (`decide +kernel`) at the norms p = 1, 2, 3 (Hurwitz), and π = 2, √5, 11 (icosian,
outside the repo), on Sym^n for n ≤ 14:
- the operators vanish up to spin 5/2 (Hurwitz) and 11/2 (icosian);
- from spin 3 the operators are multiples of the units' projection, with eigenvalues −8, 12 / 16, −156 / −128, 6252;
- `heckeTr n p = 24·a_p` at n = 6, 8, 14;
- `ramanujan_checked`: `(heckeTr n 3 / 24)^2 ≤ 4 * 3^(n+1)` at n = 6, 8, 14.

None of them involves an odd character, a class number or L(1,χ), a sum over primes, or an inequality at every x. They are
kind (b)/(c) at two or three primes.

## The mechanism

### 1. The ℚ(i) sheet identity (sealed, Vendor/Whole/Nov18/SheetIdentity.lean)
Confirmed from the Lean:
```
theorem weilFormK_eq_sheets (x : ℝ) (g : ℝ → ℝ)
    (hA : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Ioi 0))
    (h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0)) :
    weilFormK x g = 2 * weilForm x g - 2 * poleMoment g ^ 2 + flipFormChi g
      + Real.log 4 * ((1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) + 2 * swapComb x g
noncomputable def swapComb (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (1 - chi4 n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))
noncomputable def flipFormChi (g : ℝ → ℝ) : ℝ :=
  (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))
theorem flipFormChi_nonneg (g : ℝ → ℝ) : 0 ≤ flipFormChi g
def SheetExcess (x : ℝ) : Prop := ∀ g, IsWindow x g → poleMoment g = 0 →
    flipFormChi g + Real.log 4 * ((1 / Real.pi) * ∫ τ in Ioi 0, cosTransform g τ ^ 2) + 2 * swapComb x g ≤ weilFormK x g
theorem pfLevel_iff_sheetExcess (x : ℝ) : RH.Thesis.Transfer.PFLevel x ↔ SheetExcess x
theorem riemannHypothesis_of_sheetExcess (h : ∀ n : ℕ, 4 ≤ n → SheetExcess (n : ℝ)) : _root_.RiemannHypothesis
```
Three corrections to the reading:
- `swapComb` weights `n` by `1 − χ₋₄(n)`. That is 0 on n ≡ 1 mod 4 (prime powers included, so p² for p ≡ 3 counts 0), 2 on
  n ≡ 3 mod 4 and 1 on even n. It is the coefficient of LettersCharacters' `Sz − Re Schi χ₋₄ = 2·tails + ramified`, with the window weight
  `n^{−1/2} A_g(log n)` in place of the Riesz weight.
- It is not ForcedSums' `classSum`. For l = 3 or 4 a CM type counts no class, so `classSum` is 0 there, and ForcedSums needs
  l prime.
- `1 − χ ≥ 0` termwise, but `autocorr g` takes both signs, so `swapComb` has no proved sign. The sign in the identity is
  `flipFormChi_nonneg` only.

`PFLevel x` ⇔ `SheetExcess x` is an equivalence. It moves the open input and does not close it.

Definitions: `weilForm x g = 2 M₀(g)² + (1/π)∫₀^∞ ĝ² k − 2 Σ_{n≤x} Λ(n) n^{−1/2} A_g(log n)`, with `k(τ) = Re ψ(¼ + iτ/2) − log π`
(Definitions/Def_RH_Thesis_WeilForm.lean:79, 70, 74). `poleMoment g = ∫ g(w) e^{−w/2} dw` (same file :60). `IsWindow x g`: smooth, even and supported in
`[−(log x)/2, (log x)/2]` (same file :50). `weilFormChi x g = (1/π)∫ ĝ² (archOdd + log 4) − 2 Σ Λ(n)χ₋₄(n) n^{−1/2} A_g(log n)`, and
`weilFormK = weilForm + weilFormChi` (Definitions/Def_U63_DedekindGaussian.lean:106, 120, 79, 92). `PFLevel x`: `0 ≤ weilForm x g`
on every pole-free window (Definitions/Def_RH_Thesis_Transfer.lean:13).

### 2. The one-prime mechanism (sealed, Vendor/Whole/Nov19)
```
def RamanujanAt (q : ℕ) : Prop := ∀ y : ℝ, 1 < y → ∀ v : ℝ → ℝ, IsWindow y v → IsWindow y (RH.NaturalHodge.heckeW q v) →
    poleMoment v = 0 → weilForm y (RH.NaturalHodge.heckeW q v) ≤ 4 * q * weilForm y v
theorem riemannHypothesis_of_ramanujanAt {q : ℕ} (hq : q.Prime) (h : RamanujanAt q) : _root_.RiemannHypothesis
theorem rh_iff_ramanujanAt {q : ℕ} (hq : q.Prime) : _root_.RiemannHypothesis ↔ RamanujanAt q
```
The open hypothesis is `RamanujanAt q` itself. It is an inequality for every window at every level. It is not a limit. It is
RH-equivalent (`rh_iff_ramanujanAt`). `heckeW q g = √q(g(·+log q) + g(·−log q))` (PinnedLatch.lean:75).

```
def zetaDeficit (q : ℕ) (y : ℝ) (v : ℝ → ℝ) : ℝ := 4 * q * weilForm y v - weilForm y (RH.NaturalHodge.heckeW q v)
theorem riemannHypothesis_of_deficit_limit {q} (hq : q.Prime) (D : ℕ → ℝ → (ℝ → ℝ) → ℝ)
    (hD : ∀ k y v, 1 < y → IsWindow y v → IsWindow y (heckeW q v) → poleMoment v = 0 → 0 ≤ D k y v)
    (hconv : ∀ y v, … → Tendsto (fun k => D k y v) atTop (𝓝 (zetaDeficit q y v))) : RiemannHypothesis
theorem riemannHypothesis_of_pencil_limit {q} (hq : q.Prime) (p : ℕ → ℕ) (B : ∀ k, RH.BrandtTower (p k))
    (hcop : ∀ k, Nat.Coprime q (p k)) (Φ : ∀ k, ℝ → (ℝ → ℝ) → Fin (B k).H → ℂ)
    (hcusp : ∀ k y v, 1 < y → IsWindow y v → poleMoment v = 0 → (B k).ip (photon (B k).H) (Φ k y v) = 0)
    (hconv : ∀ y v, … → Tendsto (fun k => ((B k).pen q (Φ k y v) (Φ k y v)).re) atTop (𝓝 (zetaDeficit q y v))) :
    RiemannHypothesis
```
- **Deficit limit.** The open hypothesis is `hconv`, asked as a `Tendsto`. The proof uses only `ge_of_tendsto'`, i.e.
  `0 ≤ lim`. A one-sided statement would serve: `zetaDeficit ≥ D k − o(1)`, or `liminf ≥ 0`. The Lean asks for the limit.
- **Pencil limit.** Positivity `hD` comes from the tower's `ramanujan` field (`pen_cusp_nonneg`). The open hypotheses are
  `hconv` (a limit) and `hcusp`. `riemannHypothesis_of_intertwining_limit` (BrandtLatch.lean:82) asks
  `Tendsto (Re⟪Φ v, Φ v⟫) → weilForm y v` plus `Φ(T_q v) = T_q Φ(v)`.
- **Pinned latch** (`RH.PinnedLatch`, PinnedLatch.lean:100). It is the same with `Pinned` maps, which are linear and
  intertwining: `hconv : Tendsto (4q·form v − form(T_q v)) → zetaDeficit q y v`, again a limit.
  - `free_pencil_limit_iff_rh` (:59): with Φ left free, the hypotheses are equivalent to RH.
  - `pinned_kills` (:129): a pinned map vanishes on `minpoly(T_q)(heckeL q) v`, so it reads finitely many Hecke values.
- **`stein_cusp_nonneg`** (PinnedReading.lean:79). On a Brandt tower, at q prime to the level:
  `c‖x‖² ≤ 4q·G(x) − G(T_q x)` and `|G x| ≤ K‖x‖²` on the cusp space, `c > 0` ⇒ `G ≥ 0` there. It is finite-dimensional and has
  no limit. Its deficit hypothesis is a one-sided inequality.
- **`HalfStepFamily`** (LatticeClasses.lean:299). The fields are `q`, `count`, `mass`, `ward` (row sums q+1) and `balance`
  (Eichler symmetry). `Ramanujan`: for `Σ mᵢuᵢ = 0`, `Σ mᵢ(Σⱼ countᵢⱼ uⱼ)² ≤ 4q Σ mᵢuᵢ²`.
- **`ramanujan_every_level`** (FLTRamanujanLevels.lean:151). At every prime p, every valuation ring over p, and every prime
  ℓ ≠ p, there is a `HalfStepFamily` on the supersingular places with
  - count = the transposed supersingular Hecke matrix `B(ℓ)`;
  - mass `1/placeWidthChar`;
  - `F.Ramanujan`.

  It holds given twenty FLT statements as hypotheses. Their open part is FLT's (sorryAx when they are filled from FLT's
  statements, AxiomsCheckFLT.out).

### 3. Sheet identities for other CM fields
- **ℚ(√−3).** Yes: `RH.LevelJoin.weilFormE_eq_sheets` (LevelJoin.lean:180). It is in an untracked file being written by
  another session; LevelJoin.out shows standard axioms. It has the same shape with `χ₋₃`, `log 3`, `swapComb3` and the same
  `flipFormChi`.
- **Golden ℚ(√5).** No. `weilFormG = weilForm + weilFormChi5` (GoldenChain.lean:73) has no sheet identity, and χ₅ is even, so
  it is not CM.
- **Icosian, general imaginary quadratic, abelian CM.** No sheet identity, no general `weilFormChi` for an arbitrary
  character, and no `swapComb` for another field. The only general-character objects are `ChiGen` (real χ, ψ-type readers),
  `LettersCharacters.Schi` and `FamilyDoor` (Riesz weight, not the window weight).

### 4. A prime p's term against the Brandt / supersingular module at level p
Something exists, but only as COUNTS, not as the module's Hecke action:
- `RH.LevelJoin.ssCount_sub_mass_prime` (untracked, LevelJoin.lean:64):
  `(RH.FillM8.ssCount p : ℝ) - ((p : ℝ) - 1) / 12 = (1 - chi4 p) / 4 + (1 - chi3 p) / 3`.

  `ssCount` is a closed formula, `q/12 + (0 | 1 | 2 by q mod 12)` (Definitions/Def_RH_Tower_FillM8.lean:140). Nothing in Lean
  proves it is the number of supersingular classes. `dim_sub_mass_of_good` reads the same weights off a `BrandtCert` that is
  `Good` at q, i.e. `n = ssCount q` and `2Σ mass = q − 1` (certificates exist at the listed levels ≤ 293 and a few more).
- `levelComb_dimSubMass` and `weilForm_eq_level` rewrite the prime parts of `swapComb` and `swapComb3` as
  `Σ_p (dim − mass)(p)·log p/√p·A_g(log p)`.
- `LevelExcess` ⇔ `PFLevel` (`pfLevel_iff_levelExcess`): again an equivalence.

At level p as a single prime (kind (b)), the following exist, and none is connected in Lean to a Weil-form or `swapComb` term:
- `CMFrobFixed` (sealed): at p ≡ 2 mod 3 (resp. 3 mod 4), the class-set p-Hecke matrix has ([1],[1]) entry 1, and Frobenius
  fixes the supersingular place e[1] at level p. Its header says "Not proved here: that `e [1]` is the place of `j = 0`
  (resp. `j = 1728`)" (the Deuring step).
- `SupersingularCounts` (intake): `j = 1728` and `j = 0` have trace 0 over fields with q ≡ 3 mod 4 and q ≡ 2 mod 3.
- `ramanujan_every_level`: Hecke at ℓ ≠ p on the level-p supersingular family.

No Lean statement relates the Hecke action or the Deuring correspondence at level p to p's term. The Brandt mechanism
(§2) uses T_q at a fixed q on a tower of levels p_k, and the level join uses only the dimension minus mass of level p.
alpo_links/NOTES.md (notes, unverified) says the missing link is "never build a Stepanov auxiliary with multiplicity, and
have no nonnegative count over ℚ". Its Deuring row ("the supersingular reductions of a CM curve at `p` are the Brandt module
at `p`") is stated in prose there, not in Lean.

## Not read
- The proofs of the doors (statements only).
- `StepanovWindows` axioms.
- FamilyDoor axioms: none are stored, and the file is untracked, being written by another session.
- `RH.FLTRamanujan.Levels` other files (`FLTDeficitLatch`, `FLTCascadeLevels`).
- `IcosianOperators` beyond its theorem lines: it is outside rh-lean.
- `HeckeReality`, `EisensteinIndex`, `KValues`, `Bootstrap`, `TwelveFold`, `EFarPairing`, `OddSectorThree`, `Metaplectic`.
- `dag/` indexes were not queried. Pieces were found by name and grep in `Vendor/`, `Definitions/`, `Theorems/` and
  `intake/raw/plans_2026-11-1[5-9]`, `-20`.
