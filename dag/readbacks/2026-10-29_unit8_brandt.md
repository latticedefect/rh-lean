# Blind read-back — `replan/unit8-brandt`, 31 bundles and 191 statements (2026-10-29)

Auditors: two fresh Claude Opus agents, run in parallel, each seeing only Lean read with `git show replan/unit8-brandt:<path>`
(@ a7b7bc6) plus Mathlib through lean-lsp. Part A: the 31 new definition bundles and the 90 stubs of WeilParity, KreinLanger,
ScatteringChannel, LocalWeil, WeilWindow, HilbertPolya, DigammaSeries, Hurwitz, Ostmann. Part B: the other 101 stubs
(CMStrip, PencilGaps, BrandtTower, PhotonSector, PhotonRenorm, DualCancel, FreeItems, BrandtProbe, SymmetricLevels) and the
bundles they use. No plan, registry, ledger, intake (in particular not the brandt_bridge sources), receipts, notes or commit
messages. Nothing written in the repository. Their reports are reproduced verbatim in §1 (A) and §2 (B); the orchestrator's
comparison with the port's intent (dag/plans/2026-10-29_unit8_brandt_rest.md) and the decisions for Tom in §3.

## 1. Part A, the auditor's report, verbatim

# Gate A blind read-back: `replan/unit8-brandt` @ a7b7bc6 — part A

Scope: the 31 definition bundles and 90 statement stubs listed in `unit8_A.txt`. I also read the existing definitions they
import (`Def_RH_Target`, `Theta`, `CMWindow_Level`, `CMStrip_StripTarget/StripLevel/StripTendsto/DualR`,
`BrandtTower_Tower/Metric/Euclid/Pencil/NegPlane(G)/GramForm`, `BrandtProbe_RowFamily/DualRow`,
`WeilWindow_VonMangoldt/EtaCoeff`, `KreinLanger_Ham/Kernel/Realisation`, `PhotonRenorm_HeckePoly`, and the theorem stubs
`StripTarget.a_zero` and `Op_isSymmetric`). I checked these Mathlib facts in Lean:
- `Complex.digamma` is defined as `logDeriv Gamma`.
- `selfAdjoint.expUnitary a` is `⟨NormedSpace.exp (I • a), _⟩`.
- `Complex.GammaSeq s n` is `n^s · n! / ∏_{j≤n} (s+j)`.
- `ContDiff ℝ ∞` under `open scoped ContDiff`, which `Def_RH_WeilParity_Sectors` opens, means C^∞ (`(⊤ : ℕ∞)`), not
  analytic (`ω`). So `IsTest` is the usual C_c^∞ test class and is not vacuous.

Background from the existing `BrandtTower p` structure, which every Brandt statement relies on:
- `T n` are real matrices that are self-adjoint for the weighted product `ip u v = Σ conj(u_i) v_i / w_i` with
  `w_i > 0` (Eichler).
- `T` is multiplicative on coprime arguments and satisfies the Hecke recursion at primes `ℓ ∤ p`.
- The photon `𝟙` is an eigenvector with eigenvalue `σ₁(n)` for `(n,p)=1`.
- Ramanujan holds as a numerical-radius bound `|⟪w,T_ℓ w⟫| ≤ 2√ℓ⟪w,w⟫` on `𝟙^⊥`.
- `p` is prime, `T p` is an involution that commutes with every `T n`, `T(p·m) = T p · T m`, and `T p 𝟙 = 𝟙`.
- The structure is inhabited trivially (`H = 0`), so the universally quantified statements below are not vacuous for that
  reason. They hold for every tower.

## Definitions

**Def_RH_BrandtProbe_ShortSum**
- `RowFamily.shortSum r a K = Σ_{1≤n<K} a n · ip(cusp P_r, T n (cusp P_r))`: a plain finite sum of the row's cusp
  coefficients against `a`. Inhabited, nothing assumed.

**Def_RH_BrandtProbe_RowSieve**
- `RowSieve F C ε` (Prop) says: for all `K` and `a`,
  `Σ_r ‖shortSum r a K‖² ≤ C (p+K)^{1+ε} (Σ_{1≤n<K} ‖a n‖²) Σ_r cuspMass_r²`. `C` and `ε` are fixed before `K`.
- The docstring says `Σ_{n<K}|a_n|²`, while the Lean sums over `Ico 1 K`. That matches `shortSum`, so it is harmless.
- **Normalization problem.** The coefficients are in arithmetic normalization: `ip(c, T n c) = Σ_f |c_f|² λ_f(n)` with
  `|λ_f(n)|` of size `√n`. At a fixed genuine level with a row of nonzero cusp mass, take `a_n = conj(x_n)`. Then the
  left side grows like `(Σ_{n<K}|x_n|²)² ≍ K⁴`, while the right side grows like `K^{1+ε}·K²`. So the inequality fails for
  every `ε < 1` as `K → ∞`. The Deshouillers–Iwaniec large sieve is stated for unitarily normalized coefficients
  (`λ_f(n)/√n`). The docstring itself admits the normalization "still has to be matched". As a hypothesis with `ε < 1`
  it is unsatisfiable at real levels (vacuous). See Flags.

**Def_RH_BrandtProbe_ProbeClauses**
- `ProbeClauses θ c ω σ T J` (Prop structure) has two fields: `J = O(x^{θ+c+ω})` at `+∞`, and
  `J − T.signal c = O(x^{T.beta + c − σ})` at `+∞`. It is only a shape. The three `Target` fields are unrelated, as
  `Def_RH_Target` says. Not vacuous.

**Def_RH_CMStrip_HBDominant**
- `HBDominant L θ` says: for all `s` with `Re s > θ`, `‖completed D S q s‖ < ‖completed S D q s‖`.
- `HBDominantOn L K` is the same inequality on a set `K`.
- The file's own correction note says `HBDominant` is false for every `θ < 1` on a level with real coefficients. Any
  hypothesis `HBDominant L θ` with `θ < 1` is therefore vacuous. No statement in part A uses it. Recorded only.

**Def_RH_DigammaSeries_LogGammaSeq**
- `logGammaSeq z n = z·log n + log(n!) − Σ_{m=0}^{n} Log(z+m)`, using the principal complex `Log`.
- At `n = 0` it equals `−Log z`, because `Real.log 0 = 0`.
- The docstring's convergence claims are not asserted here.
- The bundle imports many unrelated WeilParity/CMStrip definitions. Harmless.

**Def_RH_DualCancel_Coeffs**
- Over a finite additive group `G`:
  - `mainCoeff c R = Σ_{x,y} conj(c x) c y R(y−x)`
  - `dualCoeff c R = Σ_{x,y} conj(c x) c(−y) R(y−x)`
  - `A c g = Σ_x conj(c x) c(x+g)`
  - `B c g = Σ_x conj(c x) c(−(x+g))`
- Plain finite sums.

**Def_RH_HilbertPolya_Tower**
- `Tower E` is a sequence of bounded self-adjoint operators `A k` on a complex Hilbert space.
- `Tower.evolution k t := expUnitary(t • A k)`, which is `exp(i t A_k)`.
- Despite the name "Brandt tower" it is any self-adjoint family. Inhabited (`A = 0`).

**Def_RH_HilbertPolya_LemmaA**
- `LemmaA Tw T c` says: there are norm-bounded sequences `u k, v k` (bound `B`, independent of `x`) such that, for all
  large `x`, `x^{½+c} ⟪u k, U_k(log x) v k⟫ → T.signal c x` as `k → ∞`.
- A genuine constraint: it implies `|signal c x| ≤ B² x^{½+c}` eventually.

**Def_RH_KreinLanger_OpM**
- `opM M = toE ∘ M ∘ fromE` carries a Brandt matrix into the Euclidean model. `Op n = opM (T n)` by definition.

**Def_RH_LocalWeil_FrickeParityGram**
- `orbitVec B ℓ M coef v = Σ_{j<M} coef j · T(ℓ^j) v`.
- `FrickeParityGram a' k F ℓ N` asserts that there exist:
  - a row `r` with `T p P_r = −P_r` (Fricke-odd);
  - a real `c > 0`;
  - a number `M` with `ℓ^j < N` for all `j < M`;
  - an arbitrary map `coef : (ℝ→ℝ) → ℕ → ℂ`, with no linearity required;
  such that for all odd test `g, h` supported in `|u| < (log N)/2`:
  `weilOf (etaCoeff T) a' k (conv g h) = c · pen ℓ (orbitVec (coef g) P_r) (orbitVec (coef h) P_r)`.
- It is a recipe and is not asserted. The docstring calls it untested and "expected false".
- **Degenerate witnesses.** `M = 0`, or `coef ≡ 0`, makes the right side `0`. A zero row also counts as Fricke-odd. So
  the predicate is satisfied whenever the odd windowed Weil form vanishes identically and some row is Fricke-odd (for
  example `P_r = 0`). For `N ≤ 1` the window is empty: only `g = 0` qualifies, and `weilOf … 0 = 0`. The conclusion
  drawn from it (odd window positivity) is then also trivially true, so this is a weakness, not a soundness hole.

**Def_RH_LocalWeil_OddWindowPositive**
- `OddWindowPositive a a' k N` says: for every odd test `g` supported in `|u| < (log N)/2`,
  `Re weilOf(conv g g) ≥ 0` and `Im = 0`.

**Def_RH_Ostmann_DensityDigammaTerm**
- `densityDigammaTerm z n = (n+1)⁻¹ − (z+n)⁻¹`. This is the same summand as the DigammaSeries lemmas.

**Def_RH_PencilGaps_BrandtTower**
- `brandtTower B n` is the `HilbertPolya.Tower` on `EuclideanSpace ℂ (Fin H)` with `A k = Op (n k)`.
- Self-adjointness comes from the existing `Op_isSymmetric`. Well formed.

**Def_RH_PhotonRenorm_E / Ward / Lstar**
- `E s = heckePoly 0 2 s · heckePoly 1 3 s = (1 + 2(2^{−s})²)(1 − 3^{−s} + 3(3^{−s})²)`. This matches the docstring's
  `(1+2·4^{−s})(1−3^{−s}+3·9^{−s})`, since the bases are positive reals.
- `ward a p s = photonPoly p s / heckePoly a p s`. This is Lean division, so it is `0` where the denominator vanishes.
  The docstring's "`W_ℓ(1) = 0`" is commentary, not asserted.
- `Lstar s = Leta0 s · E s`. At `s = 1` this uses Mathlib's junk value `riemannZeta 1`. Minor, and not used in part A.

**Def_RH_PhotonSector_Leta0**
- `chiNeg3` is Mathlib's quadratic character of `ZMod 3`, cast to `ℂ`. It sends `1 ↦ 1` and `2 ↦ −1`, which is
  `(−3/·)`. Correct.
- `Leta0 s = ζ(s) · L(χ₋₃, s)`.
- `regularizedL s` is `L(χ₋₃,1)` at `s = 1` and `(s−1)Leta0 s` otherwise. This is consistent with `Res_{s=1} ζ = 1`.

**Def_RH_PhotonSector_PhotonTower**
- `U = {Re s > ½}`.
- `PhotonTower`: functions `Φ k` differentiable on `U`, converging locally uniformly on `U` to `regularizedL`. Inhabited
  by the constant sequence.
- `LocallyZeroFree` says each compact `K ⊆ U` is eventually zero-free.

**Def_RH_PhotonRenorm_RenormalizedTower**
- Fields `R` and `Rreg` with `Rreg k s = (s−1) R k s` on `U \ {1}`. `Rreg k` is differentiable on `U`, and
  `Rreg → regularizedL · E` locally uniformly on `U`.
- Inhabited by the constant sequence.
- `LocallyZeroFree` is defined as for `PhotonTower`.

**Def_RH_ScatteringChannel_Delta**
- `Dscat p r = p² − 2p cos(2r log p) + 1`.
- `delta p r sgn = log p/(2π Dscat) · (sgn·2√p(p−1)cos(r log p) − 2p(p − cos(2r log p)))`.
- When `Dscat = 0`, which only happens if `p = 1`, Lean division gives `0`. Every theorem below assumes `p > 1`.

**Def_RH_SymmetricLevels_SymmetricLevelTower**
- Fields:
  - `Ξ k`, differentiable on `U`;
  - for all `s ∈ ℂ`: `Ξ k (1−s) = Ξ k s` and `Ξ k (s̄) = conj(Ξ k s)`;
  - `g`, analytic and nonvanishing on `U`;
  - `Ξ k → g · regularizedL · E` locally uniformly on `U`;
  - `H k → ∞`;
  - `visible_on_line`: for all `s ∈ ℂ`, if `|Im s| < H k` and `Ξ k s = 0`, then `Re s = ½`.
- **Existence is RH-strength.**
  - `visible_on_line` forbids zeros of `Ξ k` in `U` with `|Im s| < H k`.
  - By Hurwitz, the limit `g · regularizedL · E` is then zero-free on `U`.
  - `E` has no zeros in `U`: its factors vanish only on `Re s = ½`.
  - So an inhabitant of this structure yields `ζ(s)L(χ₋₃,s) ≠ 0` on `Re s > ½`, which is RH together with GRH for
    `χ₋₃`.
- It is a definition, not a theorem, and no part-A stub uses it. Any downstream "`SymmetricLevelTower → RH`" would
  restate RH through its hypothesis.

**Def_RH_WeilParity_Weil**
- `poleTerm g = ∫ g(u)(e^{u/2}+e^{−u/2}) du`.
- `primeTerm g = Σ' Λ(n)/√n (g(log n)+g(−log n))`.
- `cosTransform g r = ∫ g(u) cos(ru) du`.
- `archWeight r = Re ψ(1/4 + ir/2)`, where `digammaC = Γ'/Γ`.
- `archTerm g = (1/2π)∫ cosTransform g · archWeight − g(0) log π`.
- `weil = poleTerm − primeTerm + archTerm`.
- This matches the standard explicit formula `Σ_ρ h(γ_ρ)` with `h(r) = ∫ g e^{iru}`, in signs, the pole terms
  `h(±i/2)`, and the archimedean normalization. The integrals are Bochner integrals, so they are `0` when the integrand is
  not integrable.

**Def_RH_WeilParity_Conv**
- `conv g k u = ∫ g(y) k(y−u) dy`. For real `g`, `conv g g = g ⋆ g̃`.

**Def_RH_WeilParity_ParityZ**
- `parityZ ge go z = weil(conv(ge + z·go)(ge + z·go))`.

**Def_RH_WeilParity_Sectors**
- `IsTest g` means C^∞ with compact support (checked above).
- `WeilPositive` says `weil(conv g g) ≥ 0` for every test `g`.
- `EvenSectorPositive` is the same restricted to even `g`; `OddSectorPositive` restricted to odd `g`.

**Def_RH_WeilParity_WeilCriterion**
- `WeilCriterion := WeilPositive → RiemannHypothesis`. It is a named Prop, not assumed globally.
- For this `weil` it is Weil's (true) classical criterion. Real-valued `g` suffices because `weil` is even.

**Def_RH_WeilParity_ArchIntegrable**
- `ArchIntegrable f` says `r ↦ cosTransform f r · archWeight r` is integrable.

**Def_RH_WeilWindow_WeilOf**
- `primeTermOf a a' g = Σ' Λ_{a,a'}(n)/√n · (g(log n)+g(−log n))`, where `Λ_{a,a'} = (a·log) ⋆ a'`.
- `archTermOf k g = (1/2π)∫ cosTransform g · k`.
- `weilOf a a' k g = −primeTermOf + archTermOf`. This is pole-free, and the weight `k` is free.

**Def_RH_WeilWindow_WeilCriterionOf**
- `WeilCriterionOf T a' k` says: if `weilOf (etaCoeff T) a' k (conv g g)` is real and `≥ 0` for every test `g`, then
  `T.L s ≠ 0` on `Re s > ½`.
- The docstring calls this "classical". **That is true only for the correct choices**: `a'` the Dirichlet inverse of
  `etaCoeff T`, and `k` the correct archimedean weight of `T.L`, including the conductor constant. In the Lean, `a'` and
  `k` are free parameters with no constraint. See Flags.

**Def_RH_WeilWindow_WindowPositive**
- `WindowPositive a a' k N` says: for every test `g` supported in `|u| < (log N)/2`, `weilOf(conv g g)` is real and
  `≥ 0`.

**Def_RH_WeilWindow_RowCoeff**
- `rowCoeff F hN` is the arithmetic function `n ↦ ip(P_principal, T n P_principal)`.
- The `f 0 = 0` proof obligation is discharged from the window at `n = 0` (requires `0 < N`) and `T.a 0 = 0`. Well formed.

## Statements

### DigammaSeries
- `Thm_RH_DigammaSeries_cauchySeq_logGammaSeq`: if `Re z > 0`, then `n ↦ logGammaSeq z n` is Cauchy. True: the
  increments are `O(|z|²/n²)`. **OK**
- `Thm_RH_DigammaSeries_exp_logGammaSeq`: if `Re z > 0` and `n ≠ 0`, then `exp(logGammaSeq z n) = GammaSeq z n`
  (Mathlib's `n^z n!/∏_{j≤n}(z+j)`). True, since `z + m ≠ 0`. **OK**
- `Thm_RH_DigammaSeries_hasSum_digamma_of_re_pos`: if `Re z₀ > 0`, then
  `Σ_{m≥0} (1/(m+1) − 1/(z₀+m)) = ψ(z₀) + γ`. Here `digamma` resolves to `Complex.digamma = logDeriv Γ`. This is the
  classical series. **OK**
- `Thm_RH_DigammaSeries_hasSum_sub_succ_of_tendsto_zero`: in a Hausdorff topological additive group, if `a_n → 0` and
  `Σ(a_n − a_{n+1})` is summable, the sum is `a_0`. True. **OK**
- `Thm_RH_DigammaSeries_inv_add_one_sub_inv_eq`: if `z + m ≠ 0`, then
  `1/(m+1) − 1/(z+m) = (z−1)/((m+1)(z+m))`. Algebra. **OK**
- `Thm_RH_DigammaSeries_logGammaSeq_succ_sub`: if `Re z > 0`, then
  `logGammaSeq z (n+1) − logGammaSeq z n = z(log(n+1) − log n) − Log(1 + z/(n+1))`. True for every `n`, including
  `n = 0` with `log 0 = 0`. It uses `Log(c·w) = log c + Log w` for `c > 0`. **OK**
- `Thm_RH_DigammaSeries_norm_inv_add_one_sub_inv_le`: if `0 < a ≤ 1`, `a ≤ Re z` and `‖z‖ ≤ R`, then
  `|1/(m+1) − 1/(z+m)| ≤ (R+1)/(a(m+1)²)`. True, because `|z+m| ≥ a + m ≥ a(m+1)`. **OK**
- `Thm_RH_DigammaSeries_norm_inv_add_one_sub_inv_le_linear`: under the same conditions without `R`, the same quantity is
  `≤ 2/(a(m+1))`. True. **OK**
- `Thm_RH_DigammaSeries_norm_natCast_add_one`: `‖(n:ℂ)+1‖ = n+1`. Trivial. **OK**
- `Thm_RH_DigammaSeries_sum_inv_natCast_add_one`: `Σ_{m<n} 1/(m+1) = harmonic n` in `ℂ`. **OK**
- `Thm_RH_DigammaSeries_sum_inv_natCast_add_one_real`: the same identity in `ℝ`. **OK**
- `Thm_RH_DigammaSeries_summable_one_div_natCast_add_one_sq`: `Σ 1/(m+1)²` is summable. **OK**
- `Thm_RH_DigammaSeries_tsum_one_div_natCast_add_add_one_sq_le`: if `N ≥ 1`, then `Σ_{i≥0} 1/(i+N+1)² ≤ 1/N`. True by
  integral comparison. **OK**

### HilbertPolya
- `Thm_RH_HilbertPolya_Tower_evolution_coe`: the operator underlying `evolution k t` is `exp(I • (t • A_k))`. Holds by
  unfolding `expUnitary`. **OK**
- `Thm_RH_HilbertPolya_coefficient_bound`: `|⟪u, U_k(t) v⟫| ≤ ‖u‖‖v‖`. True (unitary operator plus Cauchy–Schwarz).
  **OK**
- `Thm_RH_HilbertPolya_signal_isBigO_of_lemmaA`: `LemmaA Tw T c` implies `T.signal c = O(x^{½+c})` at `+∞`. True:
  limits of terms bounded by `B² x^{½+c}`. **OK**

### Hurwitz
- `Thm_RH_Hurwitz_hurwitz_ne_zero`:
  - Hypotheses: `U` open and preconnected; each `F_k` differentiable and zero-free on `U`; `F_k → f` locally uniformly
    on `U`; `f(z₁) ≠ 0` at some `z₁ ∈ U`.
  - Conclusion: `f` is zero-free on `U`.
  - This is Hurwitz's theorem. **OK**
- `Thm_RH_Hurwitz_ne_zero_of_locally_zeroFree_limit`:
  - Hypotheses: `L` analytic on `Re s > ½` with `L 2 ≠ 0`; each `F_k` differentiable there; every compact `K` in the
    half-plane is eventually zero-free for `F_k`; `F_k → L` locally uniformly.
  - Conclusion: `L s ≠ 0` on the half-plane.
  - True (local Hurwitz). **OK**
- `Thm_RH_Hurwitz_ne_zero_of_zeroFree_limit`: the same with each `F_k` zero-free on the whole half-plane. **OK**
- `Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit`:
  - Hypotheses: as in the previous item, plus `L s = 0` wherever `ζ s = 0` on `Re s > ½`, `s ≠ 1`.
  - Conclusion: Mathlib's `RiemannHypothesis`.
  - Conditional: the existence of such `F_k` is RH-strength. It is true through the functional equation, which reflects
    zeros in `0 < Re s < ½`. Not unconditional. **OK**

### KreinLanger
- `Thm_RH_KreinLanger_W_ip_isometry`: `ip(T_p u, T_p v) = ip(u, v)`. True (Eichler self-adjointness plus `T_p² = 1`).
  **OK**
- `Thm_RH_KreinLanger_W_pen_isometry`: `pen ℓ (T_p u)(T_p v) = pen ℓ u v` for every `ℓ`. True (uses
  `T_level_comm`). **OK**
- `Thm_RH_KreinLanger_W_sq`: `T p · T p = 1`. This is the structure field `T_level_sq` restated. **OK** (trivial)
- `Thm_RH_KreinLanger_exp_apply_of_ker`: for a bounded operator `X` on a Banach space, `X x = 0` implies
  `exp(X) x = x`. True. The variable `B` is unused. **OK**
- `Thm_RH_KreinLanger_ham_comm_T`: if `ℓ` is a prime with `ℓ ∤ p` and `n > 0`, then `(ℓ+1)I − T_ℓ` commutes with
  `T_n`. True: it follows from multiplicativity, the Hecke recursion and the level axioms. `n > 0` is needed because
  `T 0` is unconstrained. **OK**
- `Thm_RH_KreinLanger_ham_comm_W`: `(ℓ+1)I − T_ℓ` commutes with `T_p` for every `ℓ`. Field `T_level_comm`. **OK**
- `Thm_RH_KreinLanger_opM_T`: `opM (T n) = Op n`. Holds by definition. **OK**
- `Thm_RH_KreinLanger_opM_commute`: if matrices `M, N` commute, so do `opM M` and `opM N`. True, since
  `fromE ∘ toE = id` because `w_i > 0`. **OK**
- `Thm_RH_KreinLanger_opM_isSymmetric`: if `ip(Mu, v) = ip(u, Mv)` for all `u, v`, then `opM M` is symmetric for the
  Euclidean inner product. True: `toE` is an isometry from `ip` to the Euclidean product. **OK**
- `Thm_RH_KreinLanger_opM_mul`: `opM(MN) = opM M · opM N`. True. **OK**
- `Thm_RH_KreinLanger_opM_toE`: `opM M (toE v) = toE(M v)`. True. **OK**
- `Thm_RH_KreinLanger_windowPositive_of_eichlerRealisation`:
  - Hypotheses: `Q g h = ip(v g, v h)` for some map `v`; `weilOf a a' k (conv g h) = Q g h` for all windowed test
    `g, h`.
  - Conclusion: `WindowPositive a a' k N`.
  - True, since `ip(x, x) = Σ|x_i|²/w_i` is real and `≥ 0`. **OK**

### LocalWeil
- `Thm_RH_LocalWeil_oddSectorPositive_windows_of_frickeParityGram`: if `ℓ` is a prime with `ℓ ∤ p`, then
  `FrickeParityGram B a' k F ℓ N` implies `OddWindowPositive (etaCoeff T) a' k N`.
  - Why it holds:
    - A Fricke-odd vector is photon-free: `T_p` fixes `𝟙` and preserves `ip`.
    - Photon-free vectors have real `pen ℓ ≥ 0`, by Ramanujan plus self-adjointness.
    - The orbit vector is Fricke-odd.
  - Conditional on the recipe, which can be satisfied by degenerate witnesses (see Definitions). Sound. **OK**
- `Thm_RH_LocalWeil_orbitVec_frickeOdd`: if `T_p v = −v`, then `T_p(orbitVec … v) = −orbitVec … v`. True:
  `T_p` commutes with every `T n`. **OK**
- `Thm_RH_LocalWeil_pen_photonFree_nonneg`: if `ℓ` is a prime with `ℓ ∤ p` and `ip(𝟙, u) = 0`, then
  `Re pen ℓ u u ≥ 0`, i.e. `‖T_ℓ u‖² ≤ 4ℓ‖u‖²`. True: the numerical radius of a self-adjoint operator on the invariant
  space `𝟙^⊥` equals its norm. **OK**
- `Thm_RH_LocalWeil_pen_row_hecke_nonneg`: for a nonprincipal row `r` and `(n,p) = 1`,
  `Re pen ℓ (T_n P_r)(T_n P_r) ≥ 0`. True: `ip(𝟙, T_n P_r) = σ₁(n) · ip(𝟙, P_r) = 0`. **OK**
- `Thm_RH_LocalWeil_pen_row_nonneg`: for a nonprincipal row `r`, `Re pen ℓ P_r P_r ≥ 0`. True (`photon_free`).
  **OK**

### Ostmann
- `Thm_RH_Ostmann_density_digamma_hasSum`: if `Re z > 0`, then `Σ densityDigammaTerm z = ψ(z) + γ`. This is the same
  statement as `hasSum_digamma_of_re_pos` once `densityDigammaTerm` is unfolded (a duplicate). **OK**
- `Thm_RH_Ostmann_density_digamma_tail_bound`: if `Re z ≥ 1/8` and `N ≥ 1`, then
  `‖Σ_{i≥0} densityDigammaTerm z (i+N)‖ ≤ 8(‖z‖+1)/N`. True: `|z+m| ≥ (m+1)/8` and the tail `Σ_{m≥N} (m+1)^{−2}` is
  `≤ 1/N`. **OK**
- `Thm_RH_Ostmann_sharp_digamma_strip`: if `1/8 ≤ Re z ≤ 3`, then `|ψ(z) − log(|Im z| + 2)| ≤ 59 + |γ|`. Plausible
  with a large margin: about 9.1 at `z = 1/8`, and `ψ(z) = log z + O(1/|z|)` for large `|Im z|`. **OK**

### ScatteringChannel (`p : ℝ`)
- `Thm_RH_ScatteringChannel_Dscat_ge`: if `p ≥ 1`, then `(p−1)² ≤ Dscat p r`. True. **OK**
- `Thm_RH_ScatteringChannel_Dscat_pos`: if `p > 1`, then `Dscat p r > 0`. True. **OK**
- `Thm_RH_ScatteringChannel_delta_add_eq`: if `p > 1`, then
  `delta + log p/π = log p/(2πD) · (sgn·2√p(p−1)cos(r log p) − 2p cos(2r log p) + 2)`. Algebra checked. **OK**
- `Thm_RH_ScatteringChannel_delta_diff`: `delta(+1) − delta(−1) = 2 log p √p (p−1) cos(r log p)/(πD)`. Checked. **OK**
- `Thm_RH_ScatteringChannel_delta_diff_le`: `|delta(+1) − delta(−1)| ≤ 2 log p √p/(π(p−1))`. True, using
  `D ≥ (p−1)²`. **OK**
- `Thm_RH_ScatteringChannel_delta_residual_le`: if `p ≥ 4` and `|sgn| = 1`, then
  `|delta + log p/π| ≤ 3 log p/(π√p)`. This reduces to `key_ineq`. True. **OK**
- `Thm_RH_ScatteringChannel_delta_sum`: `delta(+1) + delta(−1) = −2 log p · p(p − cos(2r log p))/(πD)`. Checked. **OK**
- `Thm_RH_ScatteringChannel_delta_sum_residual_le`:
  `|delta(+1) + delta(−1) + 2 log p/π| ≤ 2 log p (p+1)/(π(p−1)²)`. True. **OK**
- `Thm_RH_ScatteringChannel_delta_tendsto`: for fixed `r` and `|sgn| = 1`, `delta p r sgn + log p/π → 0` as
  `p → ∞` through the reals. True. **OK**
- `Thm_RH_ScatteringChannel_key_ineq`: if `p ≥ 4`, then `√p(2√p(p−1) + 2p + 2) ≤ 6(p−1)²`. True. With `s = √p ≥ 2`,
  the difference is `4s⁴ − 2s³ − 10s² − 2s + 6`, which is `10` at `s = 2` and increasing. **OK**

### WeilParity
- `Thm_RH_WeilParity_archTerm_comp_neg`: `archTerm(g∘neg) = archTerm g`. Holds unconditionally (reflection invariance
  of Lebesgue measure). **OK**
- `Thm_RH_WeilParity_archTerm_neg`: `archTerm(−g) = −archTerm g`. Unconditional (`integral_neg`). **OK**
- `Thm_RH_WeilParity_blaschke_identity`: `|ā+z|² − |1+az|² = (|a|²−1)(1−|z|²)`. Checked by expansion. **OK**
- `Thm_RH_WeilParity_blaschke_norm_le`: if `|a|² ≤ 1` and `|z|² ≤ 1`, then `‖ā+z‖ ≤ ‖1+az‖`. True. **OK**
- `Thm_RH_WeilParity_conv_add_left`: `conv` is additive in its first argument when `g₁, g₂` are continuous with compact
  support and `k` is continuous. True. **OK**
- `Thm_RH_WeilParity_conv_add_right`: `conv` is additive in its second argument when `g` is continuous with compact
  support and `k₁, k₂` are continuous. True. **OK**
- `Thm_RH_WeilParity_conv_continuous`: if `g` is continuous with compact support and `k` is continuous, then `conv g k`
  is continuous. True. **OK**
- `Thm_RH_WeilParity_conv_eq_convolution`: `conv g k = g ⋆ (k∘neg)`, Mathlib's convolution with `lsmul`. Holds by
  unfolding: `∫ g(t) k(−(u−t)) dt`. **OK**
- `Thm_RH_WeilParity_conv_even_odd`: if `g` is even and `k` is odd, then `conv g k` is odd. Unconditional. **OK**
- `Thm_RH_WeilParity_conv_hasCompactSupport`: if `g` and `k` have compact support, so does `conv g k`. True; no
  continuity is needed. **OK**
- `Thm_RH_WeilParity_conv_odd_even`: if `g` is odd and `k` is even, then `conv g k` is odd. **OK**
- `Thm_RH_WeilParity_conv_smul_smul`: `conv(zg)(zg) = z² conv g g`. Unconditional. **OK**
- `Thm_RH_WeilParity_conv_square_blocks`: for continuous compactly supported `ge, go`,
  `conv(ge+go)(ge+go) = conv ge ge + conv go go + conv ge go + conv go ge`. **OK**
- `Thm_RH_WeilParity_cosTransform_comp_neg`: `cosTransform(g∘neg) = cosTransform g`. **OK**
- `Thm_RH_WeilParity_cosTransform_neg`: `cosTransform(−g) = −cosTransform g`. **OK**
- `Thm_RH_WeilParity_hasCompactSupport_comp_neg`: compact support is preserved under `t ↦ k(−t)`. **OK**
- `Thm_RH_WeilParity_integral_odd`: the integral of an odd function over `ℝ` is `0`. True unconditionally (Bochner `0`
  if not integrable). **OK**
- `Thm_RH_WeilParity_isTest_parts`: the even and odd parts of a test function are test functions. **OK**
- `Thm_RH_WeilParity_ne_zero_of_norm_lt`: if `‖a‖ < ‖b‖`, then `b + a ≠ 0`. **OK**
- `Thm_RH_WeilParity_nonvanishing_of_ratio_bound`: if `g ≠ 0`, `‖w‖ < 1` and `‖h‖ ≤ ‖g‖`, then `g + wh ≠ 0`. True.
  **OK**
- `Thm_RH_WeilParity_parity_nonvanishing`:
  - Hypotheses: `ge` even and `go` odd, both continuous with compact support; `‖w‖ < 1`; `(Z(1) + Z(−1))/2 ≠ 0`.
  - Conclusion: `(Z(1) + Z(−1))/2 + w · (Z(1) − Z(−1))/2 ≠ 0`.
  - True, but content-free: `Z(1) = Z(−1)` (next item), so the conclusion is literally the hypothesis `hg`. The docstring
    says so (`h = 0`). **FLAG(trivial: conclusion = hypothesis; not a mechanism)**
- `Thm_RH_WeilParity_parity_oddPart_zero`: under the same parity hypotheses, `Z(z) = Z(−z)`. True: the cross terms are
  odd and `weil_add_odd` needs no integrability side conditions. **OK**
- `Thm_RH_WeilParity_poleTerm_comp_neg`: `poleTerm(g∘neg) = poleTerm g`. **OK**
- `Thm_RH_WeilParity_poleTerm_neg`: `poleTerm(−g) = −poleTerm g`. **OK**
- `Thm_RH_WeilParity_primeSummable`: if `f` has compact support, the prime series is summable. True: finitely many
  nonzero terms. **OK**
- `Thm_RH_WeilParity_primeTerm_comp_neg`: `primeTerm(g∘neg) = primeTerm g`. The terms are equal pointwise. **OK**
- `Thm_RH_WeilParity_primeTerm_neg`: `primeTerm(−g) = −primeTerm g`. `tsum_neg` is unconditional. **OK**
- `Thm_RH_WeilParity_riemannHypothesis_of_sectors`: `WeilCriterion` plus `ArchIntegrable(conv g g)` for every test
  `g`, plus `EvenSectorPositive`, plus `OddSectorPositive`, gives `RiemannHypothesis`.
  - Conditional. The two sector hypotheses together are Weil positivity (RH-strength), and `WeilCriterion` is a named
    classical input. Not unconditional RH. **OK**
- `Thm_RH_WeilParity_sectors_of_weilPositive`: `WeilPositive` implies both sector positivities. Trivial specialization.
  **OK**
- `Thm_RH_WeilParity_weilPositive_of_sectors`: if `ArchIntegrable(conv g g)` holds for test `g`, then `Even ∧ Odd`
  implies `WeilPositive`. True (parity split plus additivity). **OK**
- `Thm_RH_WeilParity_weil_add`: `weil(f + k) = weil f + weil k` when `f, k` are continuous with compact support, both
  are `ArchIntegrable`, and the prime sums are summable. True. The summability hypotheses are redundant. **OK**
- `Thm_RH_WeilParity_weil_add_odd`: if `f, k` are continuous with compact support and `k` is odd, then
  `weil(f + k) = weil f`. True without `ArchIntegrable`, since `cosTransform(f+k) = cosTransform f` pointwise. **OK**
- `Thm_RH_WeilParity_weil_comp_neg`: `weil(g∘neg) = weil g`. Unconditional. **OK**
- `Thm_RH_WeilParity_weil_lee_yang_partition`: under the parity hypotheses,
  `Z(z) = weil(conv ge ge + z² conv go go)`. True. **OK**
- `Thm_RH_WeilParity_weil_neg`: `weil(−g) = −weil g`. Unconditional. **OK**
- `Thm_RH_WeilParity_weil_odd`: if `g` is odd, then `weil g = 0`. Unconditional. **OK**
- `Thm_RH_WeilParity_weil_parity_split`: `weil(conv(ge+go)(ge+go)) = weil(conv ge ge + conv go go)`. True. **OK**

### WeilWindow
- `Thm_RH_WeilWindow_L_ne_zero_of_windows`: `WeilCriterionOf T a' k` plus `WindowPositive (etaCoeff T) a' k N` for
  every `N` gives `T.L s ≠ 0` on `Re s > ½`.
  - Logically trivial: every test function lies in some window, so the windows together give full positivity, and the
    criterion hypothesis finishes.
  - All the content is in `hW`, whose `a'` and `k` are unconstrained.
  - **FLAG(named criterion with free `a'`, `k`; theorem is logic)**
- `Thm_RH_WeilWindow_brandt_primeTerm_window`:
  - Hypotheses: `F` a row family of `T` with `0 < N` and `F.c = 6`; `a'` and `r'` Dirichlet inverses of `etaCoeff T`
    and `rowCoeff F`; `g` supported in `|u| < log N`.
  - Conclusion: the two prime combs agree.
  - True: `rowCoeff = 6 · T.a` on `[0, N)`. `Λ` is scale-invariant and, below `N`, depends only on values below `N`.
    `hc` is superfluous, since any `c ≠ 0` works. **OK**
- `Thm_RH_WeilWindow_primeTermOf_window`: if `a = c·b` on `[0, N)` with `c ≠ 0`, `a*a' = 1`, `b*b' = 1`, and `g` is
  supported in `|u| < log N`, then `primeTermOf a a' g = primeTermOf b b' g`. True: `a' = c⁻¹ b'` below `N`. **OK**

## Flags (most serious first)

1. **`RowSieve` (definition) is probably unsatisfiable for `ε < 1` at genuine levels.** The coefficients
   `ip(cusp P_r, T n cusp P_r)` are in arithmetic normalization (`|λ_f(n)| ≈ √n`). With `a_n = conj(x_n)` the left side
   grows like `K⁴` and the right side like `C K^{3+ε}`. The Deshouillers–Iwaniec large sieve is for `λ_f(n)/√n`. As a
   hypothesis it would make any theorem using it vacuous. Fix: normalize by `n^{−1/2}`, or add a factor `K`. The
   docstring itself says the normalization is unmatched.
2. **`SymmetricLevelTower` (definition): inhabiting it is RH-strength.** `visible_on_line` plus Hurwitz force
   `g·regularizedL·E`, and hence `ζ·L(χ₋₃)`, to be zero-free on `Re s > ½`. Any downstream theorem with it as a
   hypothesis is a restatement of RH (plus GRH for `χ₋₃`), not a reduction. No part-A statement uses it.
3. **`WeilCriterionOf T a' k` (definition) and `L_ne_zero_of_windows` (statement).** The definition is labelled
   "classical (Weil 1952)", but `a'` and `k` are free. It is Weil's criterion only for `a'` the Dirichlet inverse of
   `etaCoeff T` and `k` the true archimedean weight of `T.L`, including the conductor constant. If it is ever accepted as
   an assumed input for whatever `(a', k)` makes `WindowPositive` provable, it would smuggle in the conclusion.
   `L_ne_zero_of_windows` itself is sound but pure logic.
4. **`HBDominant` (definition) is false for `θ < 1`.** The file's own correction note says so: real coefficients give
   `‖Λ_D‖ = ‖Λ_S‖` on `Re s = 1`. Any use with `θ < 1` is vacuous. Kept "for the record"; unused in part A.
5. **`FrickeParityGram` (definition) admits degenerate witnesses.** `M = 0` or `coef ≡ 0` makes the right side `0`, and
   a zero row counts as Fricke-odd. So the recipe holds whenever the odd windowed form vanishes identically and some row
   is Fricke-odd (e.g. `P_r = 0`), and trivially for `N ≤ 1`. The implication to `OddWindowPositive` is still sound.
   The recipe does not force a nontrivial realization.
6. **`parity_nonvanishing` is content-free.** Its conclusion equals its hypothesis `hg`, because the odd part is
   identically zero. Fine as a lemma, but the name "engine" overstates it.
7. Minor and informational:
   - `density_digamma_hasSum` duplicates `hasSum_digamma_of_re_pos` (same summand, same sum, same hypothesis).
   - `ward` uses division by zero as `0`.
   - `Lstar` and `Leta0` at `s = 1` use Mathlib's junk `ζ(1)`. `regularizedL` handles `s = 1` correctly.
   - `HilbertPolya.Tower` is called "the Brandt tower" but is any self-adjoint family.
   - `W_sq` and `opM_T` are restatements (a field, and a definition by `rfl`).
   - `brandt_primeTerm_window`'s `hc : F.c = 6` is unneeded.
   - The `DigammaSeries` and `Ostmann` bundles import unrelated WeilParity/CMStrip definitions.

Checked with nothing found:
- No unconditional `RiemannHypothesis`. The three RH conclusions (`riemannHypothesis_of_zeroFree_limit`,
  `riemannHypothesis_of_sectors`, and `L_ne_zero_of_windows` for `T.L`) all carry RH-strength hypotheses.
- No ℕ-subtraction traps.
- The cpow/Log branch uses in `logGammaSeq` are correct where `Re z > 0` is assumed.
- No `∀ s` without a domain in the statements. `SymmetricLevelTower`'s `sym` and `visible_on_line` range over all of
  `ℂ`; this is intended and is what makes flag 2 bite.
- `IsTest` really is C^∞ (`ContDiff` scope opened), not analytic.

## Summary

- Definitions: 31 bundles read. 5 carry flags: `RowSieve`, `SymmetricLevelTower`, `WeilCriterionOf`, `HBDominant`,
  `FrickeParityGram`. Minor notes on `ward` and `Lstar`.
- Statements: 90 stubs. **88 OK, 2 FLAG** (`L_ne_zero_of_windows`, `parity_nonvanishing`). Both are sound and true. The
  flags concern hidden strength (free parameters in a named criterion) or the absence of content. No statement looks
  false, and none asserts RH unconditionally.


## 2. Part B, the auditor's report, verbatim

# Gate A blind read-back: `replan/unit8-brandt` @ a7b7bc6 — part B

Scope: the 101 stubs in `unit8_B.txt`, plus every `Definitions/` and `Theorems/` file they import, followed transitively (64 files, all read with `git show replan/unit8-brandt:<path>`). I checked the meaning of Mathlib names with lean-lsp: `Complex.digamma = logDeriv Complex.Gamma`; `mellin f s = ∫_{Ioi 0} t^(s-1) • f t`; `MellinConvergent` = integrability of that integrand; `(ψ * ψ) x = ψ x * ψ x` for `AddChar` (holds by `rfl`); `analyticOrderNatAt : (𝕜 → E) → 𝕜 → ℕ`. `LSeries` is a `tsum`, so it equals 0 when the series is not summable.

## Definitions used

**`BrandtTower p`** (structure; all fields are assumed, none proved):
- A size `H`, real symmetric-type matrices `T n` with `T 1 = 1`, real entries, `T(mn) = T m T n` for coprime `m, n`, and the Hecke recursion at primes `ℓ ∤ p`.
- Positive weights, with Eichler self-adjointness `T_ij w_j = T_ji w_i`. This is exactly self-adjointness for `ip u v = Σ conj(u_i) v_i / w_i`.
- Photon eigenvalue `σ₁(n)` for `(n, p) = 1`.
- **Ramanujan at primes on the cusp space, assumed as a field:** `‖⟪w, T ℓ w⟫‖ ≤ 2√ℓ Re⟪w, w⟫` for `w ⊥ 𝟙`.
- `p` prime; `T p` an involution that commutes with every `T n`, fixes the photon, and satisfies `T(p m) = T p · T m`.
- The structure is inhabited, for example with `H = 1`, `T p = 1`, `T(p^a m) = σ₁(m)` (the cusp space is then trivial). It is consistent. `T 0` is essentially unconstrained.

Derived definitions: `mass = Σ 1/w_i > 0` when `H > 0`. `cusp v = v − (⟪𝟙, v⟫/mass)•𝟙` is orthogonal to `𝟙` when `H > 0`. `sigma n` resolves to `BrandtTower.sigma : ℕ → ℝ`, i.e. σ₁. `Op n` is `T n` in the Euclidean model.

**`RowFamily B T`:**
- A finite set of rows `R`, each with a vector `rowVec r` and a target `rowChar r`, and a principal row with target `T`.
- Assumed fields: the window `⟪P_r, T n P_r⟫ = c·a_r(n)` for `n < N`; orthogonality of distinct rows; nonprincipal rows orthogonal to the photon.
- Derived: `cuspMass r = Re⟪P_r^c, P_r^c⟫`; `coeff r n = ⟪P_r, T n P_r⟫`; `shortSum r a K = Σ_{1≤n<K} a_n ⟪P_r^c, T n P_r^c⟫`.

**`DualRow F`:** per-row dual coefficients `D r` and a level `q > 0`, with assumed fields: vanishing below `N`, the bound `‖D r n‖ ≤ 6 n^{3/2}`, and the Fricke identity `θ_{S_r}(1/y) = −y² θ_{D_r}(y)`.

**`RowSieve F C ε`** (a `Prop`, used only as a hypothesis): a large-sieve inequality for the rows' short sums. **`ProbeClauses`** is not used by any part-B stub.

**`CMWindow.Level`:** finite spectral data with weights `w_f ≥ 0` summing to 6, `λ_f(1) = 1`, and Deligne `|λ_f(n)| ≤ d(n)√n` assumed for every `n` (this forces `λ_f(0) = 0`). `coeff n = Σ w_f λ_f(n)` is real, and `coeff 1 = 6`.

**`StripTarget`:**
- A `Target` (coefficients `a`, an unrelated `signal`, an unrelated `beta`), plus a strong `WeakFEPair`.
- Assumed: `Σ a(n) e^{−πnτ} = f(τ)/6`, and `L(s) = π^s Γ(s)^{-1} Λ(s)/6` on `Re s > 0`.

**`StripLevel T`:**
- A `Level` with the CM window `coeff n = c·a(n)` for `n < N`.
- Dual coefficients `D` vanishing below `N`, the bound `‖D n‖ ≤ 6 n^{3/2}`, and Fricke `θ_S(1/y) = −y² θ_D(y)`.
- Because `coeff` is real, Fricke forces `θ_D` to be real on `y > 0`, so `D` is real.
- `Lam = completed coeff D q`, where `completed S D q s = ∫_1^∞ θ_S t^{s−1} − ∫_1^∞ θ_D t^{1−s}`. By definition `completed D S q (2 − s) = −completed S D q s`.
- `F s = Λ(s) / ((√q/2π)^s Γ(s)) / c`.

**`HBDominant L θ`:** `‖Λ_D(s)‖ < ‖Λ_S(s)‖` for every `Re s > θ`. `HBDominantOn L K` is the same condition on a set `K`. The file's own "Correction" note says `HBDominant` is false for every `θ < 1`. **I confirm this.** Since `S` and `D` are real, `‖Λ_D(s)‖ = ‖Λ_D(s̄)‖ = ‖Λ_D(2 − s)‖ = ‖Λ_S(s)‖` on `Re s = 1`, so the strict inequality fails at every point of that line, for every `StripLevel`.

**`levelArith`, `levelInv`, `vonMangoldtOf a a' = (a·log) ⋆ a'`:** `levelInv` is a genuine Dirichlet inverse, valid because `coeff 1 = 6 ≠ 0`.

**`WeilParity`:**
- `weil g = poleTerm − primeTerm + archTerm`, with `archTerm = (1/2π)∫ cosTransform g · Re ψ(1/4 + ir/2) − g(0) log π`. This matches the standard Weil explicit-formula normalisation.
- `conv g g` is `g ⋆ g̃` for real `g`. `IsTest` means C_c^∞, real-valued.
- `EvenSectorPositive` / `OddSectorPositive` restrict positivity to even / odd tests.
- `WeilCriterion := WeilPositive → RiemannHypothesis` is a `Prop`, used only as a hypothesis. It restricts Weil positivity to *real-valued* tests; whether that suffices for RH is not checked here, and it does not matter because it is assumed.

**`WeilWindow`:**
- `weilOf a a' k g = −primeTermOf + archTermOf` (pole-free).
- `WindowPositive a a' k N`: positivity (real part ≥ 0 and imaginary part = 0) for tests supported in `|u| < log N / 2`.
- `WeilCriterionOf T a' k`: positivity of `weilOf (etaCoeff T) a' k` implies `T.L ≠ 0` on `Re s > 1/2`. It is a hypothesis and takes **arbitrary** `a'` and `k`; it is "classical" only for the true inverse and weight.

**`PhotonSector`:**
- `chiNeg3` is the quadratic character of `ZMod 3` mapped into `ℂ`, which is the Kronecker symbol `(−3/·)`.
- `Leta0 = ζ · L(χ₋₃)`.
- `regularizedL = (s − 1)·Leta0`, with value `L(1, χ₋₃)` at `s = 1`.
- `U = {Re s > 1/2}`.
- `PhotonTower`: analytic `Φ_k` converging locally uniformly to `regularizedL` on `U`. `LocallyZeroFree`: every compact subset of `U` is eventually zero-free.

**`PhotonRenorm`:** `heckePoly a p s = 1 − a p^{−s} + p p^{−2s}`; `photonPoly p = heckePoly (p+1) p`; `E = heckePoly 0 2 · heckePoly 1 3`; `ward = photonPoly / heckePoly`; `Lstar = Leta0 · E`. `RenormalizedTower` is the photon tower with limit `regularizedL · E`.

**`SymmetricLevelTower`:**
- `Ξ_k` analytic on `U`, with `Ξ(1 − s) = Ξ(s)` and `Ξ(s̄) = conj Ξ(s)` for all `s`.
- `Ξ_k → g · regularizedL · E` locally uniformly on `U`, with `g` analytic and nonvanishing on `U`.
- Heights `H_k → ∞`.
- **The field `visible_on_line` (zeros with `|Im| < H_k` have `Re = 1/2`) is assumed.** It carries all of the RH content.

**`HilbertPolya.Tower` / `brandtTower`:** self-adjoint operators `A_k = Op(n k)`. `evolution` is `exp(itA_k)`, which is unitary.

## Statements

### BrandtProbe
- `Thm_RH_BrandtProbe_RowFamily_cuspMass_nonneg`: every row's cusp mass `Re⟪P_r^c, P_r^c⟫` is ≥ 0. — OK
- `Thm_RH_BrandtProbe_Window_inverse_window_bound_poly`:
  - Says: if `a ⋆ a' = 1` (Dirichlet convolution), `‖a n‖ ≤ C n^k` with `C ≥ 0`, and `0 < m ≤ ‖a 1‖`, then `a'` has polynomial growth: there are `K` and `C' ≥ 0` with `‖a' n‖ ≤ C' n^K` for all `n`.
  - True: the ordered-factorisation majorant has finite abscissa. `n = 0` is harmless because `a' 0 = 0`. — OK
- `Thm_RH_BrandtProbe_row_coeff_bound`: for `H > 0`, a nonprincipal row with `cuspMass ≤ 6`, and `n ≥ 1` coprime to `p`, `‖coeff r n‖ ≤ 6 n^{3/2}`. It follows from `d(n)√n · 6 ≤ 6 n^{3/2}`. — OK
- `Thm_RH_BrandtProbe_row_mellin_eq_completed`:
  - Says: given `n^{3/2}` bounds on the row coefficients and on `D_r`, for **every** `s ∈ ℂ` the row theta `θ_{S_r}` (at level `Dl.q`) is Mellin-convergent, and its Mellin transform equals `completed S_r D_r q s`.
  - True: Fricke gives exponential decay at both ends, and splitting at `t = 1` gives exactly the two integrals.
  - `hD` repeats the `Dl.dual_bound` field. — OK
- `Thm_RH_BrandtProbe_row_pairing_bound_nonprincipal`: for `H > 0`, `n ≥ 1` coprime to `p`, and a nonprincipal row, `‖⟪P_r, T n P_r⟫‖ ≤ d(n)√n · cuspMass r`. The row is photon-free, so it is pure cusp. — OK
- `Thm_RH_BrandtProbe_rows_pairing_bound`: summed over rows, `Σ‖⟪P_r, T n P_r⟫‖ ≤ Σ (σ₁(n)‖⟪𝟙, P_r⟫‖²/mass + d(n)√n · cuspMass r)` for `n ≥ 1` coprime to `p`. — OK
- `Thm_RH_BrandtProbe_rows_pairing_total`: exact identity `Σ_r ⟪P_r, T n P_r⟫ = σ₁(n)‖⟪𝟙, P_principal⟫‖²/mass + Σ_r ⟪P_r^c, T n P_r^c⟫`. Only the principal row carries photon mass. — OK
- `Thm_RH_BrandtProbe_rows_short_sum_of_sieve`:
  - Says: `RowSieve F C ε` implies `Σ_r ‖shortSum r a K‖ ≤ √(|R| · (sieve right-hand side))` (Cauchy–Schwarz).
  - The right-hand side is nonnegative because the sieve hypothesis bounds a sum of squares by it. — OK
- `Thm_RH_BrandtProbe_rows_short_sum_trivial`: for `H > 0` and all `1 ≤ n < K` coprime to `p`, `Σ_r ‖shortSum‖ ≤ (Σ_{1≤n<K} ‖a_n‖ d(n)√n) · Σ_r cuspMass r`. — OK

### BrandtTower
- `Thm_RH_BrandtTower_cusp_bound_all`:
  - Says: for `n ≥ 1` coprime to `p` and `w ⊥ 𝟙`, `‖⟪w, T n w⟫‖ ≤ d(n)√n Re⟪w, w⟫`.
  - True from `ramanujan` + `T_rec` + `T_mul`: the restricted operator norm satisfies `≤ (k+1)ℓ^{k/2}` at prime powers, and that bound is multiplicative.
  - The docstring still describes an `n = 0` gap and a "named sorry whose statement is false". That is stale: the stub already has `hn0 : 0 < n`. — FLAG(low: stale docstring)
- `Thm_RH_BrandtTower_cusp_bound_all_pos`: word-for-word the same statement as `cusp_bound_all`. — FLAG(low: duplicate)
- `Thm_RH_BrandtTower_exists_cusp_spectral_data`:
  - Says: for `H > 0` and `P ⊥ 𝟙`, there are finitely many weights `w_f ≥ 0` with `Σ w_f = Re⟪P, P⟫` and real `λ_f` with `λ_f(1) = 1`, satisfying Deligne for `n ≥ 1` coprime to `p`, and `⟪P, T n P⟫ = Σ w_f λ_f(n)` for those `n`.
  - True: the `T n` with `(n, p) = 1` commute and are self-adjoint on the invariant cusp space. — OK
- `Thm_RH_BrandtTower_exists_level`: for `H > 0`, `P ⊥ 𝟙` and `Re⟪P, P⟫ = 6`, there is a `CMWindow.Level` whose `coeff n = ⟪P, T n P⟫` for `n ≥ 1` coprime to `p`. Eigenvalues at other indices are set to 0. — OK
- `Thm_RH_BrandtTower_ip_mulVec_photon`: `⟪v, T n 𝟙⟫ = σ₁(n)⟪v, 𝟙⟫` for `(n, p) = 1`. — OK
- `Thm_RH_BrandtTower_ip_mulVec_split`: for `H > 0` and `(n, p) = 1`, `⟪v, T n v⟫ = σ₁(n)‖⟪𝟙, v⟫‖²/mass + ⟪v^c, T n v^c⟫` (exact; checked). — OK
- `Thm_RH_BrandtTower_ip_mulVec_split_of_eigen`: the same split for any `n` with `T n 𝟙 = c𝟙`, `c` real. It uses Eichler self-adjointness, which holds for all `n`. — OK
- `Thm_RH_BrandtTower_ip_self_eq_re`: `⟪v, v⟫ = Σ ‖v_i‖²/w_i` as a real number cast to `ℂ`. — OK
- `Thm_RH_BrandtTower_ip_self_im`: `Im⟪v, v⟫ = 0`. — OK
- `Thm_RH_BrandtTower_ip_self_re_nonneg`: `Re⟪v, v⟫ ≥ 0`. — OK
- `Thm_RH_BrandtTower_pairing_bound`: for `H > 0`, `n ≥ 1`, `(n, p) = 1`, `‖⟪v, T n v⟫‖ ≤ σ₁(n)‖⟪𝟙, v⟫‖²/mass + d(n)√n Re⟪v^c, v^c⟫`. — OK
- `Thm_RH_BrandtTower_pairing_bound_full`:
  - Says: the same bound for every `n ≥ 1`, with no coprimality.
  - Checked: write `n = p^a m` with `(m, p) = 1`. Then `T n = (T p)^a T m`; `T p` is a self-adjoint involution, hence unitary; it fixes `𝟙` and preserves the cusp space; `σ₁(m) ≤ σ₁(n)` and `d(m)√m ≤ d(n)√n`. So it is true. — OK
- `Thm_RH_BrandtTower_pairing_bound_prime`: for a prime `ℓ ∤ p`, `‖⟪v, T ℓ v⟫ − σ₁(ℓ)‖⟪𝟙, v⟫‖²/mass‖ ≤ 2√ℓ Re⟪v^c, v^c⟫`. This is the split plus the `ramanujan` field. — OK

### CMStrip
- `Thm_RH_CMStrip_L_ne_zero_of_HB`:
  - Says: suppose `T.L 2 ≠ 0`, the levels have `c = 6`, `q → ∞`, `N/(√q log q) → ∞`, `θ ≥ 1/2`, and `HBDominant (levels k) θ` eventually. Then `T.L s ≠ 0` for `Re s > θ`.
  - **For `θ ∈ [1/2, 1)` the hypothesis is unsatisfiable** (see Definitions), so the statement is vacuous exactly in the range that matters. For `θ ≥ 1` it only gives zero-freeness right of `Re s = 1`.
  - The file's own correction note says this. — FLAG(high: vacuous in the RH-relevant range)
- `Thm_RH_CMStrip_L_ne_zero_of_HBOn`:
  - Says: the same, with domination required on every compact `K ⊆ {Re s > θ}`.
  - Still vacuous for `θ < 1`: a single point on `Re s = 1` is a compact subset of `{Re s > θ}`, and strict domination fails there.
  - The docstring calls it "the open input in Hermite–Biehler form", which contradicts the correction note in the same file. — FLAG(high: vacuous for θ<1; misleading docstring)
- `Thm_RH_CMStrip_StripLevel_F_ne_zero_of_HB`:
  - Says: `θ ≥ 0`, `HBDominant L θ` and `Re s > θ` imply `F s ≠ 0`.
  - True: Γ has no zeros off the nonpositive integers, `c ≠ 0`, and a positive real base raised to a complex power is nonzero.
  - The hypothesis is false for `θ < 1`. — FLAG(low: hypothesis unsatisfiable below θ = 1)
- `Thm_RH_CMStrip_StripLevel_F_ne_zero_of_lt`: `Re s > 0` and pointwise `‖Λ_D(s)‖ < ‖Λ_S(s)‖` imply `F s ≠ 0`. — OK
- `Thm_RH_CMStrip_StripLevel_Lam_ne_zero_of_small_re`: there is `A` with `Λ ≠ 0` on `Re s ≤ A`. It is a weaker copy of the already sealed `exists_A_le`. — OK (redundant)
- `Thm_RH_CMStrip_StripLevel_completed_ne_zero_of_lt`: `‖x‖ < ‖y‖` implies `y ≠ 0`, with `y = Λ(s)`. Trivial. — OK
- `Thm_RH_CMStrip_StripLevel_continuousOn_logDeriv_Lam_horizontal`: if `Λ` has no zero on the horizontal segment `[a, b] + iT`, then `Λ'/Λ` is continuous on it. — OK
- `Thm_RH_CMStrip_StripLevel_hEdge_integrable_of_boundary_zero_free`: if `a ≤ b`, `Λ ≠ 0` on `Im s = ±T`, `|T'| = T`, and `h` is continuous along `Im s = T'`, then `h · Λ'/Λ` is interval-integrable along that edge. — OK
- `Thm_RH_CMStrip_StripLevel_hEdge_intervalIntegrable`: the same, for an arbitrary zero-free segment. — OK
- `Thm_RH_CMStrip_StripLevel_level_explicit_formula_edges_simple`:
  - Says: with `a ≤ b`, `b > 9/2`, `T ≥ 0`, `Λ ≠ 0` on the horizontal edges and on the left edge, `h` holomorphic at each point of the closed rectangle, and all zeros in the rectangle simple:
    `2πi Σ_{ρ∈zerosIn} h(ρ) = hEdge(−T) − hEdge(T) + i∫_{−T}^{T} h(b+iy)[log(√q/2π) + ψ(b+iy) − LSeries(Λ_a)(b+iy)] dy − i∫_{−T}^{T} h(a+iy)[−(Λ_D'/Λ_D)(2−a−iy)] dy`.
  - Checked: the orientation matches `rectIntegral`; the left-edge identity follows from `Λ(s) = −Λ_D(2 − s)`, which holds by definition.
  - On the right edge, `1/L_S` converges absolutely for σ > ≈3.23, so the `LSeries` is summable at `b > 9/2`, and `Λ ≠ 0` there. — OK
- `Thm_RH_CMStrip_StripLevel_level_explicit_formula_simple`: argument principle with simple zeros: `2πi Σ h(ρ) = ∮_∂R h Λ'/Λ`, assuming no zeros on the boundary. — OK
- `Thm_RH_CMStrip_StripLevel_logDeriv_Lam_right_real`: for `Re s > 9/2`, `Λ'/Λ(s) = log(√q/2π) + ψ(s) − LSeries(vonMangoldtOf levelArith levelInv)(s)`. It is the right-edge identity on its own. — OK
- `Thm_RH_CMStrip_gamma_pair_shift`: `Γ(2 − s) = (1 − s)Γ(1 − s)`. The hypotheses are stronger than needed (only `1 − s ≠ 0` is required). — OK
- `Thm_RH_CMStrip_strip_limit_of_zeros`:
  - Says: suppose `c = 6`, `q → ∞`, `N/(√q log q) → ∞`, `φ → ∞`, `z_n → ρ` with `Re ρ > 1/2`, and `F_{φ(n)}(z_n) = 0` eventually. Then `T.L ρ = 0`.
  - This is a Hurwitz-type limit, and it carries the substantive analytic content: convergence `F_k → T.L` on `Re s > 1/2`. The statement is not vacuous. — OK
- `Thm_RH_CMStrip_strip_zeroFree_iff`: under the same tower hypotheses and `T.L 2 ≠ 0`, `T.L` is zero-free on `Re s > 1/2` if and only if the `F_k` are eventually zero-free on every compact subset of that half-plane. It is an RH-type equivalence for `L(η)`, not for ζ, and it is conditional on the tower. — OK
- `Thm_RH_CMStrip_window_le_N0`: `D N₀ ≠ 0` implies `N ≤ N₀` (contrapositive of `dual_window`). — OK

### DualCancel (finite abelian group `G`, `c : G → ℂ`)
- `Thm_RH_DualCancel_B_char_eq_zero`: for an additive character `ψ` with `ψ² ≠ 1`, `B(ψ)(g) = 0` for every `g`. Indeed `B = ψ(−g) Σ_x ψ(−2x) = 0`. — OK
- `Thm_RH_DualCancel_dualCoeff_char_eq_zero`: `dualCoeff ψ R = 0` for every `R`, when `ψ² ≠ 1`. — OK
- `Thm_RH_DualCancel_dualCoeff_eq`: `dualCoeff c R = Σ_g B(g) R(g)` (reindexing). — OK
- `Thm_RH_DualCancel_dualCoeff_eq_zero_of_antisymm`: `R` even and `B` odd imply `dualCoeff = 0`. — OK
- `Thm_RH_DualCancel_mainCoeff_char`: `mainCoeff ψ R = |G| Σ_g ψ(g) R(g)`. — OK
- `Thm_RH_DualCancel_mainCoeff_eq`: `mainCoeff c R = Σ_g A(g) R(g)`. — OK
- `Thm_RH_DualCancel_main_weight_real_char_eq_zero`: `B` odd and `χ` even (hence ±1-valued) imply `Σ A(g)χ(g) = 0`. — OK
- `Thm_RH_DualCancel_sum_A_mul_char`: for even `χ`, `Σ A χ = |Σ c χ|²` (checked). — OK
- `Thm_RH_DualCancel_sum_B_mul_char`: for even `χ`, `Σ B χ = |Σ c χ|²` (checked). — OK
- `Thm_RH_DualCancel_sum_eq_zero_of_antisymm`: `B` odd implies `Σ c = 0`. — OK
- `Thm_RH_DualCancel_sum_mul_char_eq_zero_of_antisymm`: `B` odd and `χ` even imply `Σ c χ = 0`. — OK

### FreeItems
- `Thm_RH_FreeItems_archIntegrable_conv`: for a test function `g`, `cosTransform(g⋆g̃) · archWeight` is integrable. — OK
- `Thm_RH_FreeItems_archIntegrable_of_isTest`: the same for any test function `f`. — OK
- `Thm_RH_FreeItems_archWeight_abs_le`: `|Re ψ(1/4 + ir/2)| ≤ 59 + γ + log(|r|/2 + 2)` for all real `r`. True with a large margin (`|ψ(1/4)| ≈ 4.2`). — OK
- `Thm_RH_FreeItems_archWeight_abs_le_linear`: `|archWeight r| ≤ (60 + γ)(1 + |r|)`. — OK
- `Thm_RH_FreeItems_archWeight_eq_digamma`: `archWeight r = Re Complex.digamma(1/4 + ir/2)`. Mathlib's `digamma` is `logDeriv Gamma`, which is the same quotient. — OK
- `Thm_RH_FreeItems_continuous_archWeight`: `archWeight` is continuous. — OK
- `Thm_RH_FreeItems_cosTransform_decay`: for smooth, compactly supported `g`, `cosTransform g` is continuous and `|ĝ(r)|(1 + |r|)³` is bounded by some `C ≥ 0`. — OK
- `Thm_RH_FreeItems_cosTransform_eq_fourier`: for continuous, compactly supported `g`, `cosTransform g r = Re 𝓕g(r/2π)` (Mathlib's `e^{−2πi⟨v,w⟩}` convention). — OK
- `Thm_RH_FreeItems_integrable_of_bounds`: if `a, b` are continuous, `|a|(1 + |r|)³ ≤ C` and `|b| ≤ K(1 + |r|)`, then `a·b` is integrable. — OK
- `Thm_RH_FreeItems_isTest_conv`: the convolution square of a test function is a test function. — OK

### PencilGaps
- `Thm_RH_PencilGaps_L_ne_zero_of_windows_of_eichlerGram`:
  - Says: given `WeilCriterionOf T a' k`, Brandt towers `B N`, and vectors `v N g` such that `weilOf(etaCoeff T) a' k (g⋆g̃) = ⟪v N g, v N g⟫` for every test `g` supported in `|u| < log N / 2`, it follows that `T.L s ≠ 0` on `Re s > 1/2`.
  - Correct composition: every test function falls into some window.
  - The Gram hypothesis amounts to just positivity (see `windowPositive_iff`), so the Brandt data carries no information. `a'` and `k` are arbitrary, so `hW` is only "Weil's criterion" for the true inverse and weight. — FLAG(low: hypothesis ≡ positivity; Brandt data inert)
- `Thm_RH_PencilGaps_brandt_coefficient_bound`: `|⟪u, e^{itA_k} v⟫| ≤ ‖u‖‖v‖` (unitarity). — OK
- `Thm_RH_PencilGaps_evenSectorPositive_iff_exists_eichlerGram`: for `H > 0`, `EvenSectorPositive` holds if and only if some `v` gives `weil(g⋆g̃) = Re⟪v g, v g⟫` for every even test. True by `exists_vec_ip_self`. — OK
- `Thm_RH_PencilGaps_evenSectorPositive_of_eichlerGram`: such a diagonal Gram identity implies `EvenSectorPositive`. — OK
- `Thm_RH_PencilGaps_evenSectorPositive_of_eichlerGram_pol`: a polarised Gram identity implies `EvenSectorPositive` (take `h = g`). — OK
- `Thm_RH_PencilGaps_exists_vec_ip_self`: for `H > 0`, every `x ≥ 0` equals `⟪w, w⟫` for some `w`. — OK
- `Thm_RH_PencilGaps_oddSectorPositive_iff_exists_eichlerGram`: the odd analogue of the even iff. — OK
- `Thm_RH_PencilGaps_oddSectorPositive_of_eichlerGram`: odd analogue. — OK
- `Thm_RH_PencilGaps_oddSectorPositive_of_eichlerGram_pol`: odd analogue. — OK
- `Thm_RH_PencilGaps_riemannHypothesis_of_eichlerGram_sectors`:
  - Says: `WeilCriterion`, arch-integrability of convolution squares, and diagonal Gram identities on the even sector (in `B`) and the odd sector (in `B'`) together imply `RiemannHypothesis`.
  - Logic checked: even/odd cross terms vanish because `weil` of an odd function is 0, and `harch` supplies the linearity of the arch integral.
  - Conditional, not unconditional RH. The Gram hypotheses are exactly sector positivity, i.e. RH-strength, and the Brandt structure plays no role. — FLAG(low: hypotheses are disguised positivity)
- `Thm_RH_PencilGaps_windowPositive_iff_exists_eichlerGram`: for `H > 0`, `WindowPositive a a' k N` holds if and only if a diagonal Gram `v` exists on the window class. — OK
- `Thm_RH_PencilGaps_windowPositive_of_eichlerGram`: a diagonal Gram identity implies `WindowPositive`. — OK
- `Thm_RH_PencilGaps_windowPositive_of_eichlerGram_pol`: a polarised Gram identity implies `WindowPositive`. — OK

### PhotonRenorm
- `Thm_RH_PhotonRenorm_E_differentiable`: `E` is entire. — OK
- `Thm_RH_PhotonRenorm_E_eq_photon_div_ward`: for `Re s > 1/2` with both Ward factors nonzero, `E = (photon₂/ward₂)(photon₃/ward₃)`. Algebraic: `ward ≠ 0` forces both the numerator and the denominator to be nonzero. The `hs` hypothesis is unused. — OK
- `Thm_RH_PhotonRenorm_E_ne_zero`: `E s ≠ 0` for `Re s > 1/2`. Checked: the roots of both local factors lie on `|p^{−s}| = p^{−1/2}`, i.e. `Re s = 1/2`. — OK
- `Thm_RH_PhotonRenorm_E_zero`: `E 0 = 3·3 = 9`. Checked. — OK
- `Thm_RH_PhotonRenorm_heckePoly_differentiable`: for `p ≠ 0`, `heckePoly a p` is entire. — OK
- `Thm_RH_PhotonRenorm_heckePoly_three`: `heckePoly 1 3 = photonPoly 3 + 3·3^{−s}`. Checked. — OK
- `Thm_RH_PhotonRenorm_heckePoly_two`: `heckePoly 0 2 = photonPoly 2 + 3·2^{−s}`. Checked. — OK
- `Thm_RH_PhotonRenorm_renormalizedTower_exists`:
  - Says, **unconditionally**: there exists a `RenormalizedTower` that is `LocallyZeroFree`.
  - By Hurwitz, plus the constant tower `R̃_k = regularizedL · E`, this is equivalent to `regularizedL` having no zeros on `Re s > 1/2`, i.e. **RH ∧ GRH(χ₋₃) on Re s > 1/2**. It is strictly stronger than RH.
  - The docstring says "RH-strength", which is accurate in spirit. — FLAG(high: unconditional RH-strength target, stronger than RH)
- `Thm_RH_PhotonRenorm_riemannHypothesis_of_renormalized`: any locally zero-free `RenormalizedTower` gives `RiemannHypothesis`. True via Hurwitz on `U`, `E ≠ 0` on `U`, and the functional equation for `Re s < 1/2`. — OK
- `Thm_RH_PhotonRenorm_ward_one`: for `p ≠ 0`, `ward a p 1 = 0` (`photonPoly p 1 = 0`; Lean's `0/x = 0`). — OK
- `Thm_RH_PhotonRenorm_ward_three`: for `Re s > 1/2`, `ward 1 3 s = 1 − 3·3^{−s}/heckePoly 1 3 s`. Valid because `heckePoly ≠ 0` there. — OK
- `Thm_RH_PhotonRenorm_ward_two`: the analogue at 2. — OK

### PhotonSector
- `Thm_RH_PhotonSector_Leta0_differentiableAt`: `ζ · L(χ₋₃)` is differentiable at every `s ≠ 1`. — OK
- `Thm_RH_PhotonSector_Leta0_ne_zero_of_one_lt_re`: `Leta0 ≠ 0` on `Re s > 1`. — OK
- `Thm_RH_PhotonSector_chiNeg3_ne_one`: `χ₋₃` is nontrivial. — OK
- `Thm_RH_PhotonSector_chiNeg3_two`: `χ₋₃(2) = −1`. — OK
- `Thm_RH_PhotonSector_cm_char_cusp`: for `ψ² ≠ 1`, `dualCoeff ψ R = 0`, `mainCoeff ψ R = |G| Σ ψ R`, and `Σ ψ = 0` (since `ψ ≠ 1`). — OK
- `Thm_RH_PhotonSector_cm_dual_cancel_orthogonal_photon`: `B` odd implies `Σ c = 0` and `Σ_g A(g) = |Σ c|² = 0`. — OK
- `Thm_RH_PhotonSector_photonTower_exists`:
  - Says, **unconditionally**: there exists a locally zero-free `PhotonTower`.
  - This is equivalent to `regularizedL` being zero-free on `Re s > 1/2`, i.e. **RH ∧ GRH(χ₋₃)**.
  - The docstring says "equivalent to RH", which understates it: the statement is strictly stronger than RH. — FLAG(high: unconditional RH-strength target; docstring understates)
- `Thm_RH_PhotonSector_photon_LSeries`: `Σ σ₁(n) n^{−s} = ζ(s)ζ(s−1)` for `Re s > 2`. — OK
- `Thm_RH_PhotonSector_regularizedL_differentiable`: `regularizedL` is entire (removable singularity at 1; residue of ζ is 1). — OK
- `Thm_RH_PhotonSector_regularizedL_eq`: for `s ≠ 1`, `regularizedL s = (s − 1) Leta0 s` (unfolds the definition). — OK
- `Thm_RH_PhotonSector_regularizedL_one`: `regularizedL 1 = L(1, χ₋₃)` (unfolds the definition). — OK
- `Thm_RH_PhotonSector_riemannHypothesis_of_photonTower`: any locally zero-free `PhotonTower` gives `RiemannHypothesis` (Hurwitz). — OK

### SymmetricLevels
- `Thm_RH_SymmetricLevels_SymmetricLevelTower_locallyZeroFree`: every compact `K ⊆ U` is eventually zero-free for `Ξ_k`. It follows from `visible_on_line` and `H_k → ∞` alone, because `K` has bounded imaginary part and `Re > 1/2`. — OK
- `Thm_RH_SymmetricLevels_SymmetricLevelTower_real_on_line`: `Ξ_k(1/2 + it)` is real, by `sym` and `real_coeffs`. — OK
- `Thm_RH_SymmetricLevels_SymmetricLevelTower_zero_quadruple`: a zero `s` gives zeros at `1 − s`, `s̄` and `1 − s̄`. — OK
- `Thm_RH_SymmetricLevels_riemannHypothesis_of_symmetricLevels`: any `SymmetricLevelTower` gives `RiemannHypothesis` (via `locallyZeroFree` and Hurwitz). True. All of the content sits in the assumed field `visible_on_line`. — OK
- `Thm_RH_SymmetricLevels_symmetricLevelTower_exists`:
  - Says, **unconditionally**: `Nonempty SymmetricLevelTower`.
  - Together with the previous stub this is unconditional RH. It is equivalent to RH ∧ GRH(χ₋₃): if both hold, a constant tower works, namely `Ξ = ξ(s)·Λ(s, χ₋₃)` with `g = (completion factors)/E` and `H_k = k`.
  - The structure field `visible_on_line` simply assumes the RH content. — FLAG(high: unconditional RH-strength target)

## Flags (most serious first)
1. **Unconditional RH-strength targets, each strictly stronger than RH (RH ∧ GRH for χ₋₃ on Re s > 1/2):** `photonTower_exists`, `renormalizedTower_exists`, `symmetricLevelTower_exists`.
   - Each is trivially satisfied by a constant tower *if* RH and GRH(χ₋₃) hold, so the existence statements do not force any construction from Brandt or CM data.
   - `photonTower_exists`'s docstring says "equivalent to RH"; it is stronger.
   - For `SymmetricLevelTower`, the assumed field `visible_on_line` carries all the content.
   - Presumably these are intended as the open roots; Tom should confirm they are meant to be frozen in this form.
2. **Vacuous in the RH-relevant range:** `CMStrip.L_ne_zero_of_HB` and `CMStrip.L_ne_zero_of_HBOn`.
   - For every `StripLevel` the coefficients `coeff` and `D` are real (`D` via Fricke), so `‖Λ_D‖ = ‖Λ_S‖` on `Re s = 1`, and `HBDominant` / `HBDominantOn` fail for any `θ < 1`. For `HBOn`, a single point on `Re s = 1` is a compact subset of `{Re s > θ}`.
   - The only non-vacuous range, `θ ≥ 1`, says nothing new about zeros.
   - The files' own correction note admits this. `L_ne_zero_of_HBOn`'s docstring ("the open input") contradicts it.
   - Recommendation: do not freeze these as live inputs.
3. `StripLevel.F_ne_zero_of_HB`: a true lemma, but its `HBDominant` hypothesis is unsatisfiable for `θ < 1`, the only range where it would matter.
4. `PencilGaps.riemannHypothesis_of_eichlerGram_sectors` and `PencilGaps.L_ne_zero_of_windows_of_eichlerGram`: the diagonal Gram hypotheses are equivalent to positivity (by the sibling `*_iff_exists_eichlerGram` lemmas), so the Brandt levels carry no information. In the second, `WeilCriterionOf` takes an arbitrary `a'` and `k`. Both are conditional, not unconditional RH.
5. `BrandtTower.cusp_bound_all_pos` repeats `cusp_bound_all` word for word. `cusp_bound_all`'s docstring is stale: it describes an `n = 0` false case that the `hn0` hypothesis already excludes.

Minor, untagged:
- `Lam_ne_zero_of_small_re` is a weaker copy of sealed `exists_A_le`.
- `row_mellin_eq_completed`'s `hD` repeats a structure field.
- `E_eq_photon_div_ward`'s `hs` is unused.
- `gamma_pair_shift`'s hypotheses are stronger than needed.
- No ℕ-subtraction, division-by-zero or cpow-branch problems found. Every `cpow` has a positive real base (`(t:ℂ)^s` with `t > 0`, `(p:ℂ)^(-s)` with `p ≥ 2`, `(√q/2π)^s`). The `x/0 = 0` convention only appears where it is harmless (`ward_one`) or where the stub's hypotheses exclude the zero denominator (`E_eq_photon_div_ward`).
- `LSeries` (a `tsum`, 0 if not summable) is used only at `Re s > 9/2`, which lies inside the region of absolute convergence.

## Summary
101 statements: **91 OK, 10 FLAG**.
- High (5): `photonTower_exists`, `renormalizedTower_exists`, `symmetricLevelTower_exists` (unconditional RH+), `L_ne_zero_of_HB`, `L_ne_zero_of_HBOn` (vacuous).
- Low (5): `F_ne_zero_of_HB`, `riemannHypothesis_of_eichlerGram_sectors`, `L_ne_zero_of_windows_of_eichlerGram`, `cusp_bound_all` (stale docstring), `cusp_bound_all_pos` (duplicate).


## 3. Comparison with the port's intent and decisions for Tom (orchestrator, 2026-10-29)

The intent is the brandt_bridge statements verbatim under the rename `BrandtBridge.` → `RH.` (plan §2), built at our pin, with
the scope the plan states: nothing reaches the root; most of it extends the L(η) component; WeilParity adds the Weil distribution
of ζ; the conditional statements conclude RH from inputs nothing proves. Read blind, 179 of 191 statements are OK (A 88/90,
B 91/101) and the 31 bundles are read as what the plan says they are. No statement is false; no ℕ-subtraction, division-by-zero
or `cpow` branch problem was found.

The flags, against the plan:

**(1) The three "open in source" statements are unconditional RH-strength targets** (B, high): N55
`RH.PhotonRenorm.renormalizedTower_exists`, N67 `RH.PhotonSector.photonTower_exists`, N74
`RH.SymmetricLevels.symmetricLevelTower_exists`. The auditor finds each equivalent to RH together with RH for L(χ₋₃) on
Re s > ½, i.e. strictly stronger than RH, satisfiable by a constant tower if those hold (so they force no construction from
Brandt or CM data). Auditor A independently flags the bundle `SymmetricLevelTower` for the same reason. Frozen, they would be
three new open leaves each stronger than the root. This is the same reason the plan set aside `riemannHypothesis_of_photon`
and `riemannHypothesis_of_symmetric`. **Recommendation: drop N55, N67, N74** (ledger rows → `dropped`, reason "unconditional
RH-strength target, open in source; read-back unit 8"). The bundles they quantify over may stay (they are used by other,
conditional statements).

**(2) Two statements are vacuous in the range that matters** (B, high): `RH.CMStrip.L_ne_zero_of_HB`,
`RH.CMStrip.L_ne_zero_of_HBOn` (and, low, `RH.CMStrip.StripLevel.F_ne_zero_of_HB`): their Hermite–Biehler domination
hypothesis fails for every θ < 1 because the coefficients are real, as the source file's own correction note says. They are
true; frozen and sealed they would say nothing. **Recommendation: drop the three** (reason "hypothesis unsatisfiable for
θ < 1; read-back unit 8"), or keep them with that sentence in their registry entries. The bundle `HBDominant` (A, item 4) goes
with them if nothing else uses it.

**(3) Low, no action proposed:** `cusp_bound_all_pos` duplicates `cusp_bound_all` (keep: both are in the source and the ledger
maps each); stale docstrings (`cusp_bound_all`, `photonTower_exists`, `L_ne_zero_of_HBOn`); `L_ne_zero_of_windows` /
`WeilCriterionOf` named "Weil's criterion" with free `a'`, `k` (the theorem is logic); `parity_nonvanishing` has conclusion =
hypothesis; the two PencilGaps Gram statements carry positivity as their hypothesis; `RowSieve` uses the arithmetic
normalisation, so as a hypothesis it is unsatisfiable at a real level for ε < 1 (A, item 1); `FrickeParityGram` has degenerate
witnesses (A, item 5). Docstrings are part of the frozen source text and are not edited.

If Tom accepts (1) and (2), unit 8 freezes 185 statements, none open in source; in the dry run 183 of those 185 build (the same
two still wait for the held `toPhotonTower` bundles). The statement set changes only by removal, so the rest needs no second
read-back.
