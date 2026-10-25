# Blind read-back — unit 2b, the 29 shared helpers promoted to nodes (2026-10-25)

Auditor: a fresh Claude Opus agent that saw only the 29 `Theorems/Thm_RH_*.lean` stubs named below and the 11
`Definitions/Def_RH_*.lean` bundles (and Mathlib sources), no prose, no plan, no registry. Its report is reproduced verbatim
in §1; the planner's comparison against `dag/nodes.yaml` follows in §2. Branch `replan/unit2-helpers`.

## 1. The auditor's report, verbatim

# Blind read-back, unit 2 (batch b): 29 statements

Auditor: blind (Opus). Read: the 29 listed `Theorems/` files, the 11 `Definitions/Def_RH_*.lean`, and three Mathlib
declarations (`LinearMap.IsSymmetric`, the `CoeFun` instance on `PiLp`, `Submodule.mem_orthogonal_singleton_iff_inner_right`).
No build was run and no file in the repository was modified.

**Disclosure.** I printed the BrandtTower statements with a shell glob (`Thm_RH_BrandtTower_*.lean`). It also printed
eight Theorems files that are not on my list (`cusp_bound_full`, `cusp_norm_bound`, `eigen_all`,
`exists_cusp_spectral_data_full`, `exists_level_full`, `ip_eq_inner`, `ip_mulVec_left`, `prime_pow_norm_bound`). I did
not use them for any reading below. Each reading comes only from the statement and the Def files.

## Preamble: the definitions

**`RH.BrandtTower p`** (structure, `Def_RH_BrandtTower_Tower`). It holds a size `H`, a family of complex `H×H` matrices `T n`
(`n : ℕ`) and weights `weight i`, subject to these conditions:
`T 1 = 1`; every entry is real (`conj (T n i j) = T n i j`); `T (m n) = T m · T n` for coprime `m, n`; the Hecke recursion
`T(ℓ^{k+2}) = T ℓ · T(ℓ^{k+1}) − ℓ·T(ℓ^k)` for primes `ℓ ∤ p`; `weight i > 0`; Eichler's relation
`T n i j · w_j = T n j i · w_i` for **every** `n`; the photon law `T n 𝟙 = σ₁(n) 𝟙` for `n` coprime to `p`; a Ramanujan
input at primes `ℓ ∤ p` on vectors with `⟪𝟙, w⟫ = 0`, namely `‖⟪w, T ℓ w⟫‖ ≤ 2√ℓ · Re⟪w, w⟫`; `p` is prime;
`T p · T p = 1`; `T p` commutes with every `T n`; `T (p m) = T p · T m` for **every** `m`; and `T p 𝟙 = 𝟙`.
`T 0` is left unconstrained apart from what these force.

- `eip wt u v = Σ_i conj(u_i) · v_i · (wt_i)⁻¹`, the weighted Hermitian form. It is conjugate-linear in the first argument.
- `photon H` is the all-ones vector `𝟙`.
- `B.ip u v = eip B.weight u v`, so `⟪u, v⟫ = Σ_i conj(u_i) v_i / w_i`.
- `sigma n = σ₁(n)` (the sum of divisors) as a real. The body does not mention `B`, so the declaration takes no `B`
  argument: `RH.BrandtTower.sigma : ℕ → ℝ`.
- `B.sq i = √(w_i)` (`Real.sqrt`).
- `B.toE : (Fin H → ℂ) →ₗ[ℂ] EuclideanSpace ℂ (Fin H)`, `v ↦ (v_i / √w_i)_i`.
- `B.fromE : EuclideanSpace ℂ (Fin H) →ₗ[ℂ] (Fin H → ℂ)`, `x ↦ (√w_i · x_i)_i`.
- `B.Op n = toE ∘ (v ↦ T n v) ∘ fromE`, i.e. `T n` conjugated into the standard Euclidean (`ℓ²`) model:
  `D⁻¹ T(n) D` with `D = diag(√w)`.
- `B.K = (span_ℂ {toE 𝟙})ᗮ`, the orthogonal complement of the photon's image in Euclidean space.
- `mass`, `photonCoeff` and `cusp` exist but none of the 29 statements uses them.

**`CMWindow.Level`**. It holds a finite type `iota` of forms, weights `w_f ≥ 0` with `Σ_f w_f = 6`, and real "eigenvalues"
`lam f n` with `lam f 1 = 1`. It also has the Deligne input `|lam f n| ≤ d(n)·√n`, where `d(n) = n.divisors.card`. At
`n = 0` this forces `lam f 0 = 0`, since `Nat.divisors 0 = ∅`. Its coefficient is `L.coeff n = S(n) = Σ_f w_f · lam f n`
(a complex number).

**`Target`** has three unrelated fields: `a : ℕ → ℂ`, `signal` and `beta`. **`StripTarget`** extends `Target` with a
Mathlib `WeakFEPair ℂ` called `pair`, the assumption that the pair is strong, and the identity
`theta_eq : Σ_n a(n) e^{−π n τ}` has sum `f(τ)/6` for every `τ > 0`. It also has `L` and `L_eq`.

**`CMStrip.LevelOf T`** extends `Level` with `c ≠ 0`, `N`, and the window `S(n) = c · a(n)` for `n < N`.
**`StripLevel T`** extends `LevelOf T` with dual coefficients `D`, a level `q > 0`, `D n = 0` for `n < N`, the bound
`‖D n‖ ≤ 6 n^{3/2}`, and a Fricke identity.

**`Theta.theta a q t = Σ'_n a(n) · e^{−2π n t / √q}`**, a `tsum`, which equals 0 if the series is not summable.

**`scale q = √q / (2π)`**, written `X`.

**`diffCoeff Lv n = S(n) − 6·a(n)`**, where `S = Lv.coeff` is the Level coefficient and `a = T.a`. The constant **6 is hard-coded**:
`diffCoeff` uses 6 where one might expect `Lv.c`.

**Section variables.** The Brandt files declare `variable {p : ℕ} (B : BrandtTower p)`. Under Lean 4's rule, a theorem
takes a variable only when its statement mentions it. So every Brandt statement takes `{p}` and an explicit `B`, except
`exists_level_decomp`, which never mentions `B` (see below). The CMStrip files declare `variable {T : StripTarget}`. It
enters a statement only through `Lv : StripLevel T` (`diffCoeff_*`). `theta_a_eq` rebinds `T` explicitly, and the other
CMStrip lemmas do not involve `T` at all. The Level files declare `variable (L : Level)`. No section variable adds a
hidden hypothesis.

## BrandtTower

1. **`RH.BrandtTower.Op_isSymmetric`**. For every tower `B` and every `n : ℕ`, with no coprimality condition, `Op n` is
   symmetric for the standard Euclidean inner product: `⟪Op n x, y⟫ = ⟪x, Op n y⟫` for all `x, y`.
   This holds because Eichler's relation is assumed for all `n` and the entries are real.
   Docstring ("Eichler self-adjointness, in Mathlib's `IsSymmetric` form") matches. No flags.

2. **`RH.BrandtTower.Op_mapsTo_K`**. If `n` is coprime to `p`, then `Op n` maps `K` into `K`. In other words, the
   Euclidean orthogonal complement of `toE 𝟙` is invariant under `T n`. True (photon law plus self-adjointness). No flags.

3. **`RH.BrandtTower.Op_mul`**. If `m, n` are coprime, then for every Euclidean vector `x`,
   `Op (m n) x = Op m (Op n x)`. True from `T_mul` and `fromE ∘ toE = id`. No flags.

4. **`RH.BrandtTower.Op_one`**. `Op 1 x = x` for every `x`. True from `T 1 = 1`. No flags.

5. **`RH.BrandtTower.Op_toE`**. For every `n` and every `v`, `Op n (toE v) = toE (T n v)`. The Euclidean operator
   intertwines with the original matrix through `toE`. True. No flags.

6. **`RH.BrandtTower.T_level_pow_mul`**. For all `k, m : ℕ` (including `m = 0` and `m` divisible by `p`),
   `T (p^k · m) = (T p)^k · T m`, where `^` is the matrix power. True by induction on `k` from `T_level_mul`, which the
   structure assumes for every `m`. No flags.

7. **`RH.BrandtTower.exists_level_decomp`**. For a natural number `p` with `p` prime and every `n > 0`, there exist
   `k, m` with `m > 0`, `m` coprime to `p`, and `n = p^k · m`. This is a pure arithmetic fact (split off the `p`-part).
   **Flag (cosmetic).** The statement never mentions `B`, so Lean drops it. The full signature is
   `exists_level_decomp {p : ℕ} (hp : p.Prime) (n : ℕ) (hn0 : 0 < n)`, which is not a statement about a tower.
   `hp` duplicates `B.level_prime`, so any caller must supply primality separately (for example
   `B.level_prime`). True.

8. **`RH.BrandtTower.fromE_apply`**. `(fromE x)_i = √w_i · x_i` (with `√w_i` cast to ℂ). This is a definitional
   unfolding and trivially true. No flags.

9. **`RH.BrandtTower.fromE_toE`**. `fromE (toE v) = v` for every `v : Fin H → ℂ`. True because `√w_i ≠ 0`. No flags.

10. **`RH.BrandtTower.ip_def`**. `B.ip u v = Σ_i conj(u_i) · v_i · (w_i)⁻¹`. This is a definitional unfolding (`rfl`) and
    trivially true. It confirms the form is conjugate-linear in the first slot (Mathlib's convention). No flags.

11. **`RH.BrandtTower.ip_photon_mulVec`**. If `n` is coprime to `p`, then for every `v`,
    `⟪𝟙, T n v⟫ = σ₁(n) · ⟪𝟙, v⟫`, with `σ₁(n)` real and cast to ℂ. `sigma` here resolves to `RH.BrandtTower.sigma`,
    which takes no `B`. True: move `T n` across by Eichler, apply the photon law, and use that `σ₁(n)` is real.
    No flags.

12. **`RH.BrandtTower.ip_photon_mulVec_cusp`**. If `n` is coprime to `p` and `⟪𝟙, w⟫ = 0`, then `⟪𝟙, T n w⟫ = 0`.
    Docstring ("cusp space invariant under every `T n`, `n` coprime to the level") matches. True. No flags.

13. **`RH.BrandtTower.ip_self_re_eq`**. For every `v`, `Re⟪v, v⟫ = ‖toE v‖²`, where the norm is the Euclidean
    `ℓ²` norm. In coordinates, `Re Σ|v_i|²/w_i = Σ|v_i/√w_i|²`. True. No flags.

14. **`RH.BrandtTower.ip_smul_left`**. For every scalar `a`, `⟪a·u, v⟫ = conj(a) · ⟪u, v⟫`. True. No flags.

15. **`RH.BrandtTower.mem_K`**. For a Euclidean vector `x`, `x ∈ K ↔ ⟪𝟙, fromE x⟫ = 0`. Both sides equal
    `Σ_i x_i/√w_i = 0`. True. No flags.

16. **`RH.BrandtTower.mem_K_toE`**. For `w : Fin H → ℂ`, `toE w ∈ K ↔ ⟪𝟙, w⟫ = 0`. The cusp condition in the
    Eichler form is the same as membership in `K` after transport. True. No flags.

17. **`RH.BrandtTower.sq_pos`**. `0 < √(w_i)` for every `i`. True from `weight_pos`. No flags.

18. **`RH.BrandtTower.toE_apply`**. `(toE v)_i = v_i / √w_i`, read through the `PiLp` coercion to functions. This is a
    definitional unfolding and trivially true. No flags.

19. **`RH.BrandtTower.toE_fromE`**. `toE (fromE x) = x` for every Euclidean `x`. True. No flags.

## CMStrip

20. **`RH.CMStrip.diffCoeff_bound`**. Take a strip target `T` (implicit), a `StripLevel T` called `Lv`, the hypothesis
    `ha : ∀ n, ‖a(n)‖ ≤ 1 · n²`, and `n : ℕ`. Then `‖S(n) − 6 a(n)‖ ≤ 12 n²`.
    True: `‖S(n)‖ ≤ 6 n^{3/2} ≤ 6 n²` (items 26 and 28) and `‖6a(n)‖ ≤ 6 n²`.
    **Flag (hypothesis to record).** `ha` is an extra assumption on the target that `StripTarget` does not supply, a
    polynomial bound on `a`. At `n = 0` it forces `a(0) = 0`. Registry prose should state `ha` explicitly.

21. **`RH.CMStrip.diffCoeff_window`**. Take `Lv : StripLevel T` with the hypothesis `hc : Lv.c = 6` and `n < Lv.N`.
    Then `S(n) − 6 a(n) = 0`. True directly from `cm_window` (`S(n) = c · a(n)`) and `c = 6`.
    **Flag (hypothesis to record).** `diffCoeff` hard-codes 6 rather than `Lv.c`. The lemma therefore needs, and
    has, the normalisation `hc : Lv.c = 6`. Without `hc` it is false in general. Registry prose must carry `c = 6`.

22. **`RH.CMStrip.exp_theta_eq`**. For `q > 0`, `n : ℕ` and `t : ℝ`,
    `exp(−2π n t / √q) = exp(−n t / X)` with `X = scale q = √q/(2π)`. This is algebra and true.
    Minor: `hq` is redundant. For `q ≤ 0` both sides equal `exp 0 = 1`, because Lean sets `√q = 0` and `x/0 = 0`.

23. **`RH.CMStrip.integrableOn_rpow_mul_exp`**. For real `m > −1` and `b > 0`, the function `t ↦ t^m · e^{−bt}`
    (real power) is Lebesgue integrable on `(1, ∞)`. True. Minor: `m > −1` is unnecessary on `(1, ∞)`, where any real
    `m` works.

24. **`RH.CMStrip.norm_theta_cpow_le`**. Let `b : ℕ → ℂ`, `B ≥ 0`, `N : ℕ`, `q > 0` with `X = scale q ≥ 1`, `t ≥ 1`,
    and `w ∈ ℂ` with `Re w ≤ m`. Assume `b(n) = 0` for `n < N` and `‖b(n)‖ ≤ B n²` for all `n`. Then
    `‖θ_b(q, t) · t^w‖ ≤ 160 · B · X³ · t^m · e^{−(N/(2X)) t}`, where `t^w` is the complex power.
    I checked plausibility. The sum is at most `B e^{−Nt/(2X)} Σ_n n² e^{−n/(2X)}`, and that sum is at most about
    `2e^{1/4}·8X³ ≈ 21 X³`. Also `|t^w| = t^{Re w} ≤ t^m` for `t ≥ 1`. So the statement is true with room to spare.
    The section docstring ("160·B·X³·e^{−Nt/(2X)}") matches. Minor: `hq` follows from `hX`. No flags.

25. **`RH.CMStrip.rpow_three_halves_le_sq`**. For every natural `n`, `n^{3/2} ≤ n²` (real powers). True (equality
    at 0 and 1). No flags.

26. **`RH.CMStrip.scale_pos`**. If `q > 0` then `√q/(2π) > 0`. True. No flags.

27. **`RH.CMStrip.theta_a_eq`**. For an explicit strip target `T`, `q > 0` and `t > 0`,
    `θ_a(q, t) = Σ'_n a(n) e^{−2π n t/√q} = (1/6) · f(2t/√q)`, where `f = T.pair.f`. True: it is the field `theta_eq`
    at `τ = 2t/√q`, and that `HasSum` identifies the `tsum`. Docstring matches. The explicit `T` shadows the section
    variable, which is not otherwise used. No flags.

## CMWindow.Level

28. **`RH.CMWindow.Level.norm_coeff_le`**. For every `Level L` and `n : ℕ`, `‖S(n)‖ ≤ 6 n^{3/2}`.
    True: `|S(n)| ≤ Σ w_f d(n)√n = 6 d(n)√n`, and `d(n) ≤ n`, with `d(0) = 0` in Mathlib. Docstring matches. No flags.

29. **`RH.CMWindow.Level.norm_coeff_le_deligne`**. For every `Level L` and `n : ℕ`, `‖S(n)‖ ≤ 6 · (d(n) · √n)`, where
    `d(n) = #divisors(n)`. True from `w_f ≥ 0`, `Σ w_f = 6` and the Deligne field. Docstring matches. No flags.

## Red flags (summary)

1. `diffCoeff_window`: `diffCoeff` hard-codes 6 in place of `Lv.c`, so the lemma depends on the hypothesis
   `hc : Lv.c = 6`. Without it the lemma is false. The prose must carry it.
2. `diffCoeff_bound`: the extra hypothesis `ha : ‖a(n)‖ ≤ n²` (written `1 * n^2`) is a bound on the target that
   `StripTarget` does not provide. It forces `a(0) = 0`. The prose must carry it.
3. `exists_level_decomp`: `B` is dropped from the signature because the statement never mentions it. The lemma is pure
   arithmetic about a prime `p`, and its `hp : p.Prime` duplicates `B.level_prime`. Harmless, but it is not a
   statement about the tower.
4. Trivially true, definitional unfoldings: `ip_def`, `toE_apply`, `fromE_apply`. These are expected API lemmas.
5. Redundant hypotheses, harmless: `exp_theta_eq` (`hq`), `integrableOn_rpow_mul_exp` (`hm : −1 < m`),
   `norm_theta_cpow_le` (`hq`, implied by `hX`).
6. Structure-level note, not a statement defect: `Op_isSymmetric` and `T_level_pow_mul` hold for all `n` / all `m`
   (including 0 and multiples of `p`). That is because `eichler` and `T_level_mul` are assumed unconditionally in
   `BrandtTower`. Registry prose should not add a coprimality condition these lemmas do not have.

## 2. Planner's comparison with the registry prose (`dag/nodes.yaml`)

| auditor's flag | registry prose | action |
|---|---|---|
| `diffCoeff_window` needs `hc : Lv.c = 6` (the 6 is written into `diffCoeff`) | states "with $Lv.c=6$ and $n<Lv.N$" | none |
| `diffCoeff_bound` carries the extra bound `‖T.a n‖ ≤ 1·n²`, which `StripTarget` does not give | states "with $\|T.a(n)\|\le n^2$ for all $n$" | none |
| `exists_level_decomp` never mentions `B`: plain arithmetic about a prime `p`, `hp` repeats `level_prime` | stated as arithmetic ("for $p$ prime and $0<n$"), no tower | none; kept in `RH.BrandtTower` because the source puts it there |
| `ip_def`, `toE_apply`, `fromE_apply` are true by unfolding | stated as the unfolding lemmas | none |
| unneeded hypotheses in `exp_theta_eq` (`hq`), `integrableOn_rpow_mul_exp` (`hm`), `norm_theta_cpow_le` (`hq`) | statements quoted verbatim from the source; hypotheses stay | none (statements are not edited; noted for a later `ForMathlib/` cleanup) |
| `Op_isSymmetric` and `T_level_pow_mul` hold for every `n`/`m`, no coprimality | prose says "every $n$" / "for all $k,m$" | none |

The auditor also reports that a glob it used printed eight unit-2 stubs outside its list; it states it did not use them. All
29 statements read back as true and non-vacuous; every docstring matches its Lean; the `variable` lines add nothing hidden.
Verdict: Gate A read-back passed for the 29; Tom's confirmation pending.
