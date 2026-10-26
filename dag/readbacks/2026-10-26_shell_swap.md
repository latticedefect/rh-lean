# Blind read-back — `replan/shell-swap`, 6 statements (2026-10-26)

Auditor: a fresh Claude Opus agent that saw only the six `Theorems/Thm_RH_*.lean` stubs of the branch (read with `git show
replan/shell-swap:<path>`), the sealed `Thm_RH_BrandtTower_exists_cusp_spectral_data_full.lean` for the diff, the Definitions they
import (`Def_RH_BrandtTower_Tower`, `Def_RH_BrandtTower_Metric`, `Def_RH_Theta`, `Def_RH_CMStrip_StripLevel`, `Def_RH_CMStrip_Lam`,
`Def_RH_CMWindow_Level`, `Def_RH_CMStrip_StripTarget`, `Def_RH_Target` in full; seven transitive imports skimmed for declaration
names) and Mathlib's `MellinTransform.lean`; no prose, no plan, no registry, no receipts, no `.md`, no `dag/`, `intake/`, `compute/`,
`Solutions/` or commit messages. It proved the two Mellin statements in a scratch `lean_run_code` snippet (nothing written to the
repository). Its report is reproduced verbatim in §1; the orchestrator's comparison against the author's intent
(`dag/plans/2026-10-26_lean_candidates.md` items 1, 3, 2, 4) follows in §2. Statements: `RH_Mellin_inv_eq`,
`RH_Mellin_im_eq_zero_of_inv_fixed`, `RH_CMPoints_fricke_pairing_eq_zero`, `RH_CMPoints_fricke_mass_eq_half`,
`RH_BrandtTower_exists_cusp_spectral_data_signed`, `RH_CMStrip_StripLevel_Lam_re_im_on_line`.

## 1. The auditor's report, verbatim

# Blind read-back: Gate A, `replan/shell-swap`

**What I read (all with `git show replan/shell-swap:<path>`; the working tree is on this branch and `git diff --quiet replan/shell-swap -- Theorems Definitions` is clean).**

- Stubs: `Theorems/Thm_RH_Mellin_inv_eq.lean`, `Thm_RH_Mellin_im_eq_zero_of_inv_fixed.lean`, `Thm_RH_CMPoints_fricke_pairing_eq_zero.lean`, `Thm_RH_CMPoints_fricke_mass_eq_half.lean`, `Thm_RH_BrandtTower_exists_cusp_spectral_data_signed.lean`, `Thm_RH_CMStrip_StripLevel_Lam_re_im_on_line.lean`. For comparison I also read `Thm_RH_BrandtTower_exists_cusp_spectral_data_full.lean`, which is byte-identical on `main` and on the branch.
- Definitions I read in full: `Def_RH_BrandtTower_Tower`, `Def_RH_BrandtTower_Metric`, `Def_RH_Theta`, `Def_RH_CMStrip_StripLevel`, `Def_RH_CMStrip_Lam`, `Def_RH_CMWindow_Level`, `Def_RH_CMStrip_StripTarget`, `Def_RH_Target`.
- Definitions I only skimmed for their declaration lines. These are imported transitively by `Def_RH_CMStrip_Lam`, and none of them enters `Lam`: `Def_RH_BrandtTower_Euclid`, `Def_RH_BrandtProbe_RowFamily`, `Def_RH_BrandtProbe_DualRow`, `Def_RH_CMStrip_StripTendsto`, `Def_RH_CMStrip_DualR`, `Def_RH_WeilWindow_VonMangoldt`, `Def_RH_WeilWindow_EtaCoeff`.
- Mathlib source: `Mathlib/Analysis/MellinTransform.lean` (`mellin`, `MellinConvergent`, `mellin_cpow_smul`, `mellin_comp_rpow`, `mellin_comp_inv`) and `MeasureTheory.integral_undef`.
- I did not follow any receipt or plan cited in the stub headers or docstrings.
- All six stubs have built `.olean` files in `.lake/build`, so they elaborate.
- I proved both Mellin statements in a scratch `lean_run_code` snippet that imports only `Mathlib.Analysis.MellinTransform`. Both compiled with no `sorry`. Nothing was written to the repository.

---

## 1. `RH.Mellin.inv_eq`

**(a) Statement**
```lean
theorem inv_eq (g : ℝ → ℂ) (s : ℂ) :
    mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * g u⁻¹) s = mellin g (2 - s)
```

**(b) Hypotheses.** None. `g` is any function `ℝ → ℂ`: it need not be measurable or integrable. `s` is any complex number.

**(c) Objects.**
- `mellin f s := ∫ t in Ioi 0, (t:ℂ)^(s-1) • f t`. This is a Bochner integral over `(0,∞)` with Lebesgue measure, and `•` is `*` on `ℂ`.
- When the integrand is not integrable on `(0,∞)`, `mellin f s = 0`. This comes from `integral_undef`, and it covers non-measurable `f` too. There is no "undefined" value.
- `(u:ℂ)⁻¹ ^ 2` is a natural-number power of the inverse. For `u > 0` it equals `(u:ℂ)^(-2:ℂ)`.
- The values of the integrand at `u ≤ 0` never enter.

**(d) Paraphrase.** Define `(ιg)(u) = u⁻² g(1/u)` on `(0,∞)`. For every function `g` and every `s ∈ ℂ`, the Mellin transform of `ιg` at `s` equals the Mellin transform of `g` at `2 − s`, as Bochner integrals. That includes the case where both are 0 by convention.

**(e) Plausibility: true, and trivially so for all `g` with no hypotheses.**
- Rewrite the integrand pointwise on `Ioi 0` as `u^(-2) • g(u⁻¹)`.
- Apply `mellin_cpow_smul` with `a = -2`; it is unconditional.
- Apply `mellin_comp_inv`; it is unconditional, because `mellin_comp_rpow` handles the non-integrable case.
- This gives `mellin g (-(s-2)) = mellin g (2-s)`.
- I checked the proof in Lean; it is about six lines.
- Divergence is harmless: the change of variables preserves integrability, so both sides are 0 together. Even without that fact, the Mathlib lemmas are equalities of Bochner integrals with no side conditions.

**(f) What it does not say.**
- Nothing about convergence of either side, or a strip where it converges.
- That `ι` is an involution. It is, but that is not stated.
- Anything about `u ≤ 0`.
- Anything about `mellinInv` or analytic continuation. The equality is between two possibly-zero Bochner integrals, not between continued meromorphic functions.

---

## 2. `RH.Mellin.im_eq_zero_of_inv_fixed`

**(a) Statement**
```lean
theorem im_eq_zero_of_inv_fixed (g : ℝ → ℝ) (hg : ∀ u : ℝ, 0 < u → u⁻¹ ^ 2 * g u⁻¹ = g u) (t : ℝ) :
    (mellin (fun u : ℝ => (g u : ℂ)) (1 + t * I)).im = 0
```

**(b) Hypotheses.**
- `g` is real-valued, with no measurability or integrability assumed.
- `hg`: for every `u > 0`, `u⁻² g(1/u) = g(u)` in ℝ. So `g` is fixed by `ι` pointwise on `(0,∞)`; this is not an a.e. condition.
- `t` is any real number.

**(c) Objects.** `mellin` is as in §1. It is applied to `ofReal ∘ g` at `s = 1 + i t`, so `Re s = 1`. `.im` is the imaginary part.

**(d) Paraphrase.** If a real function on `(0,∞)` satisfies `g(u) = u⁻² g(1/u)`, then its Mellin transform is real at every point of the line `Re s = 1`. When the transform diverges it is 0, which is also real.

**(e) Plausibility: true with no further hypotheses.** I proved it in Lean as follows:
- From `hg` and §1, `M(s) = M(2−s)`.
- By `integral_conj` (unconditional) and `cpow_conj` for `t > 0` (`arg t = 0 ≠ π`), `conj M(s) = M(conj s)` because `g` is real.
- On `Re s = 1`, `conj s = 2 − s`. So `M(s) = conj M(s)`, which forces `Im = 0`.

The hypothesis is not vacuous. For example, `g(u) = u⁻¹ e^{−(u+1/u)}` is ι-fixed and integrable, and its transform on the line is `2K_{it}(2)`, which is real and not zero.

What would make it false: a complex-valued `g`, or the line `Re s = 1/2` (where `2 − s ≠ s̄`). Neither occurs as written.

**(f) What it does not say.**
- That the transform is non-zero, or anything about its sign.
- The companion fact for ι-anti-fixed `g` (`ιg = −g` gives a purely imaginary transform on the line).
- Anything about convergence. "Real" includes the conventional 0.
- Anything for complex `g`.

---

## 3. `RH.CMPoints.fricke_pairing_eq_zero`

**(a) Statement**
```lean
theorem fricke_pairing_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, (starRingEnd ℂ) (ω ^ k.val) * ω ^ (σ k).val = 0
```

**(b) Hypotheses.**
- `IsPrimitiveRoot ω 3`: `ω³ = 1`, and `ωᵏ = 1` implies `3 ∣ k`. So `ω` is `e^{±2πi/3}`.
- `σ.IsSwap`: there exist `x ≠ y` in `ZMod 3` with `σ = swap x y`, so `σ` is one of the three transpositions of the three-element set.

**(c) Objects.**
- `ZMod 3` is `Fin 3`, and `k.val ∈ {0,1,2}` is a natural number.
- `starRingEnd ℂ` is complex conjugation, applied to the first factor.
- `k ↦ ω^{k.val}` is a non-trivial additive character of `ZMod 3`. It is well defined because `ω³ = 1`.

**(d) Paraphrase.** Let `σ` swap `a ↔ b` and fix `c`. Then `Σ_k conj(η(k)) η(σk) = 1 + ω^{b−a} + ω^{a−b} = 1 + ω + ω² = 0`, where `η(k) = ωᵏ`.

**(e) Plausibility: true.** It is a finite computation, essentially `1 + ω + ω² = 0`.
- The swap hypothesis is essential. If `σ` is the identity the sum is 3; if `σ` is a 3-cycle it is `3ω^{±1}`.
- The conjugation convention does not matter, because the sum is real.
- No CM, Fricke, Brandt or Gross content enters.

**(f) What it does not say.**
- Nothing about CM points, a Fricke or Atkin–Lehner operator, a Brandt module, or the `BrandtTower` inner product `eip`, which has weights `1/w_i`. The three points carry equal unit weight here.
- That `σ` is the action of any particular involution. Every transposition is allowed.
- Anything about `D(n)` for `n ≠ 1`.

---

## 4. `RH.CMPoints.fricke_mass_eq_half`

**(a) Statement**
```lean
theorem fricke_mass_eq_half {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, ‖(ω ^ k.val + ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 ∧
      ∑ k : ZMod 3, ‖(ω ^ k.val - ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2
```

**(b) Hypotheses.** The same as §3.

**(c) Objects.** `‖·‖` is the complex modulus, `^2` is a natural-number square in ℝ, and `3/2 : ℝ`. Write `(WP)(k) = P(σk)`. Then the summands are `|e₊(k)|²` and `|e₋(k)|²`, where `e± = (P ± WP)/2` and `P = η`.

**(d) Paraphrase.** Split `η` into its `σ`-even and `σ`-odd parts. Each part has squared ℓ²-norm `3/2`, with unit weights; this is half of `‖η‖² = 3`.

**(e) Plausibility: true.** Let `σ` swap `a, b` and fix `c`.
- Even part: the point `c` contributes `1`. The points `a` and `b` each contribute `|ω^a+ω^b|²/4 = |−ω^c|²/4 = 1/4`. Total `3/2`.
- Odd part: the point `c` contributes `0`. The points `a` and `b` each contribute `|1−ω^{±1}|²/4 = 3/4`. Total `3/2`.

It is equivalent to §3 in the form `Re⟨η, Wη⟩ = 0`. The pairing in §3 is real, so the two statements are equivalent outright.

**(f) What it does not say.**
- The totals are `3` and `3/2`. The docstring's "3 / 3 with ‖P_η‖² = 6" would need weight 2 per point, which is not in the Lean; only the docstring mentions it.
- Nothing about CM points, Fricke or Brandt.
- Nothing about weighted masses.

---

## 5. `RH.BrandtTower.exists_cusp_spectral_data_signed`

**(a) Statement**
```lean
variable {p : ℕ} (B : BrandtTower p)
theorem exists_cusp_spectral_data_signed (hH : 0 < B.H) (P : Fin B.H → ℂ)
    (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ) (ε : Fin m → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ)) ∧
      (∀ f, ε f = 1 ∨ ε f = -1) ∧
      (∀ f, lam f p = ε f) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ (B.T p *ᵥ P)) = ((∑ f, w f * ε f * lam f n : ℝ) : ℂ))
```

**(b) Hypotheses.** `B : BrandtTower p` is a structure with these fields:
- `H : ℕ` cells, and `T : ℕ → Matrix (Fin H) (Fin H) ℂ`.
- `T_one : T 1 = 1`.
- `T_star`: every entry of every `T n` is real.
- `T_mul`: `T(mn) = T m · T n` when `m` and `n` are coprime.
- `T_rec`: the Hecke recursion `T(ℓ^{k+2}) = T ℓ · T(ℓ^{k+1}) − ℓ · T(ℓ^k)` for primes `ℓ ∤ p`.
- `weight : Fin H → ℝ` with `weight_pos`: all weights are positive.
- `eichler`: `T n i j · w_j = T n j i · w_i`. This makes each `T n` self-adjoint for `eip`.
- `photon_eigen`: `T n 𝟙 = σ₁(n) 𝟙` for `n` coprime to `p`.
- `ramanujan`: for primes `ℓ ∤ p` and `w ⊥ 𝟙`, `|⟨w, T ℓ w⟩| ≤ 2√ℓ ⟨w,w⟩`.
- The level fields: `level_prime : p.Prime`; `T_level_sq : T p · T p = 1`; `T_level_comm`: `T p` commutes with every `T n`; `T_level_mul : T(p·m) = T p · T m` for all `m`; `photon_level : T p 𝟙 = 𝟙`.

The explicit hypotheses:
- `hH`: `H > 0`.
- `P` is any complex vector.
- `hP`: `⟨𝟙, P⟩ = 0`, so `P` lies in the cusp part.

**(c) Objects.**
- `photon H` is the all-ones vector.
- `B.ip u v = eip B.weight u v = Σ_i conj(u_i) v_i / w_i`. It is conjugate-linear in the first argument, linear in the second, and weighted by `1/w_i`.
- `*ᵥ` is matrix–vector multiplication.
- `n.divisors.card` is `d(n)`.
- `lam f p` evaluates `lam f` at the tower's level `p`.

**(d) Paraphrase.** For a cusp vector `P` there is a finite family `f = 1..m` with:
- weights `w_f ≥ 0` summing to `⟨P,P⟩`,
- real sequences `λ_f` with `λ_f(1) = 1` and `|λ_f(n)| ≤ d(n)√n`,
- `⟨P, T(n)P⟩ = Σ w_f λ_f(n)` for `n ≥ 1`,
- signs `ε_f = ±1` with `λ_f(p) = ε_f`,
- `⟨P, T(n) T(p) P⟩ = Σ w_f ε_f λ_f(n)` for `n ≥ 1`.

**(e) Plausibility: true.** The following argument uses only the structure fields:
- All `T n` commute. Coprime factors commute by `T_mul`. Prime powers are polynomials in `T ℓ` (by `T_rec`) or powers of `T p` (by `T_level_mul`), and `T_level_comm` covers `T p`.
- All `T n` are `eip`-self-adjoint, by `eichler` and `T_star`.
- All `T n` preserve `𝟙⊥`. The photon is a common eigenvector: use `photon_eigen` for `p ∤ n`, and `T(p^a m) = (T p)^a T m` with `photon_level` otherwise.
- So there is a joint `eip`-orthonormal eigenbasis of `𝟙⊥` with real eigenvalues.
- Take `w_f = |⟨f,P⟩|²` and `λ_f(n)` the eigenvalue of `T n` on `f`.
- `T_level_sq` gives `λ_f(p)² = 1`.
- The last conjunct is `Σ |c_f|² λ_f(n) λ_f(p)`.
- The Deligne bound at `p`-powers is `|(±1)^k| = 1 ≤ d(p^k)√(p^k)`.

The hypotheses are not vacuous. For example, `H = 1` with `T p = 1`, `T n = σ₁(n')` (where `n'` is the part of `n` prime to `p`) satisfies every field, but there `P = 0` and `m = 0`. Genuine towers presumably exist.

**Convention risk (name, not logic).** Inside the Lean, `ε_f` is defined to be the eigenvalue of `T p`, so the statement is self-consistent. The docstring calls `ε_f` "the Fricke sign". Classically, for weight-2 newforms of prime level `p`, the Hecke eigenvalue at `p` (`a_p`, the eigenvalue of the quaternion-side `T_p`/`B(p)`) is `a_p = −w_p`, where `w_p` is the Atkin–Lehner/Fricke eigenvalue; `a_p` also equals the root number. So if a downstream user reads `ε_f` as the Atkin–Lehner eigenvalue `w_p(f)`, they are off by a sign. As written, `ε_f = λ_f(p)` is whatever `T p` does. The question to answer is whether `T p` models `W` or `−W`. The Lean cannot tell, because it only knows `T p² = 1`.

**(f) What it does not say.**
- That the `f` are eigenvectors, or that `λ_f` is multiplicative. Neither `λ_f(pn) = λ_f(p)λ_f(n)` nor a Hecke recursion for `λ_f` is stated.
- That the `λ_f` are distinct, or that both signs occur.
- Anything about how `Σ w_f` splits between `ε = +1` and `ε = −1` (the "`S = s₊ + s₋`, `D = s₊ − s₋`" split is not stated as a conclusion).
- Anything at `n = 0`.
- That the witness is the same family as the one in the sealed `_full` theorem. It is a fresh existential.

**Differences from the sealed `RH.BrandtTower.exists_cusp_spectral_data_full`.** I diffed the `theorem … := by` spans. The `_full` stub is identical on `main` and on the branch.
1. The name is `_signed` instead of `_full`.
2. The existential gains `(ε : Fin m → ℝ)`.
3. Conjuncts 1–5 are character-for-character identical: weights nonnegative, `Σ w = Re⟨P,P⟩`, `λ(1) = 1`, the Deligne bound for `n > 0`, and the moment identity for `n > 0`. So are the binders `hH`, `P` and `hP`.
4. Three conjuncts are added: `ε f = ±1`, `lam f p = ε f`, and the signed dual moment identity.
5. Consequently `_signed` implies `_full`, but not conversely. The added conjuncts constrain the same witness `(m, w, lam)`.
6. Proof: `by sorry` instead of `p2m_exact_reverting @P2MW.S_…full.solution`.
7. Imports: `_signed` drops `P2M.Util`, the `_full` solution, `Def_RH_CMWindow_Level`, `Def_RH_BrandtTower_Euclid`, `Finset.Card`, `Fintype.Defs` and `Matrix.Basic`. It elaborates, so this does not change meaning.
8. The docstring and blueprint label differ.

There are no differences in the hypotheses, the coercions, or the `n > 0` guards.

---

## 6. `RH.CMStrip.StripLevel.Lam_re_im_on_line`

**(a) Statement**
```lean
variable {Tg : StripTarget} (L : StripLevel Tg)
theorem Lam_re_im_on_line (t : ℝ) :
    (L.Lam (1 + t * I) - completed L.D L.coeff L.q (1 + t * I)) / 2 = ((L.Lam (1 + t * I)).re : ℂ) ∧
      (L.Lam (1 + t * I) + completed L.D L.coeff L.q (1 + t * I)) / 2 =
        I * ((L.Lam (1 + t * I)).im : ℂ)
```

**(b) Hypotheses.** `L : StripLevel Tg` carries these fields:
- From `Level`:
  - a finite index type `iota`;
  - `w : iota → ℝ` with `w ≥ 0` and `Σ w = 6`;
  - `lam : iota → ℕ → ℝ` with `lam f 1 = 1` and `|lam f n| ≤ d(n)√n` for all `n`, including `n = 0`, where it reads `|lam f 0| ≤ 0`.
- From `LevelOf Tg`:
  - `c : ℂ` with `c ≠ 0`, and `N : ℕ`;
  - `cm_window`: `coeff n = c · Tg.a n` for `n < N`.
- From `StripLevel`:
  - `D : ℕ → ℂ`. It is complex-valued with no realness field.
  - `q : ℝ` with `q > 0`.
  - `dual_window`: `D n = 0` for `n < N`.
  - `dual_bound`: `‖D n‖ ≤ 6 n^{3/2}`.
  - `fricke`: `θ_coeff(q, 1/y) = −y² θ_D(q, y)` for all `y > 0`.

`Tg : StripTarget` is a `Target` (`a`, `signal`, `beta`) plus a strong `WeakFEPair`, a theta identity, and `L` with `L_eq`. Nothing in `Tg` enters this statement.

**(c) Objects.**
- `L.coeff n = Σ_f (w_f : ℂ)(lam_f(n) : ℂ)`, the casts of real numbers. So `coeff n` is real.
- `theta a q t = ∑' n, a n · exp(−2πnt/√q)`. This is a `tsum`, which is 0 if not summable.
- `completed S D q s = ∫_{(1,∞)} θ_S(t) t^{s−1} dt − ∫_{(1,∞)} θ_D(t) t^{1−s} dt`. Both are Bochner integrals, each 0 when not integrable.
- `L.Lam = completed L.coeff L.D L.q` is an `abbrev`.
- `completed L.D L.coeff L.q` is the same expression with the roles of `S` and `D` exchanged. Write it `Λ_D`.
- `.re` and `.im` are the real and imaginary parts, cast back to `ℂ`.

**(d) Paraphrase.** On the line `s = 1 + it`: `(Λ_S − Λ_D)/2 = Re Λ_S` and `(Λ_S + Λ_D)/2 = i·Im Λ_S`. Equivalently, `Λ_D(s) = −conj Λ_S(s)` on `Re s = 1`.

**(e) Is `L.Lam (conj s) = conj (L.Lam s)` forced, and do the signs hold?** Derivation from the Definitions alone:
1. **Swap identity.** `completed D S q (2−s) = ∫θ_D t^{1−s} − ∫θ_S t^{s−1} = −completed S D q s`. This is pure algebra on exponents and holds for every `s` with no hypotheses; the zero conventions are consistent. So `Λ_D(s) = −Λ_S(2−s)`.
2. **`θ_S` is real on `(0,∞)`.** This is forced by the fields `Level.w : iota → ℝ` and `Level.lam : iota → ℕ → ℝ`. Each summand is the cast of a real number, and `Complex.summable_ofReal` puts the `tsum` in ℝ. A non-summable `tsum` gives 0.
3. **`θ_D` is real on `(0,∞)`.** This is forced by the field `fricke`, since `θ_D(y) = −θ_S(1/y)/y²`. Note that `D n` itself is not assumed real; only its theta function on `(0,∞)` is forced real. That is all the argument needs.
4. With `θ_S` and `θ_D` real on `(1,∞)`, `integral_conj` and `cpow_conj` (`arg t = 0` for `t > 0`) give `Λ_S(s̄) = conj Λ_S(s)` for all `s`. **Yes, this is forced**, by `w`, `lam` (real) and `fricke` together.
5. On `Re s = 1`, `2 − s = s̄`. So `Λ_D(s) = −Λ_S(s̄) = −conj Λ_S(s)`.
6. Then `(Λ_S − Λ_D)/2 = (Λ_S + conj Λ_S)/2 = Re Λ_S` and `(Λ_S + Λ_D)/2 = (Λ_S − conj Λ_S)/2 = i Im Λ_S`. **The signs as written are correct.** With the opposite signs, `(Λ_S + Λ_D)/2 = Re Λ_S` would be false in general: it would require `Im Λ_S = 0`.

**Plausibility: true, with no hidden hypothesis.**
- The only fields used are `w`, `lam` (real-valued) and `fricke`. `q > 0` matters only for `√q`, and even that is harmless.
- `c`, `N`, `cm_window`, `dual_window`, `dual_bound`, `mass`, `deligne` and all of `Tg` are unused.
- The statement is not vacuous in its hypotheses, by a paper sketch I did not build in Lean: take `N = 0`, `q = p`, and `coeff` a positive multiple of a real-coefficient weight-2 Fricke eigenform; then `D = (Fricke sign) × coeff` satisfies `fricke`. In any case the truth of the statement does not depend on this.

**(f) What it does not say.**
- That `Λ_D = ±Λ_S`, or any functional equation beyond the built-in swap.
- Anything about zeros, analytic continuation, or convergence. All three quantities may be the conventional 0.
- That `D n` is real.
- Anything off the line `Re s = 1`.
- The docstring's remark "`D_Sage = −L.D`" is a claim about external data. It is not in the Lean and cannot be checked here.

---

## Summary table

| id | reads as | plausibility | the one issue to raise |
|---|---|---|---|
| `RH_Mellin_inv_eq` | `M[u⁻²g(1/u)](s) = M[g](2−s)` for every `g : ℝ → ℂ` and `s ∈ ℂ`, as Bochner integrals (both 0 when divergent) | **true** (I proved it in scratch Lean from `mellin_cpow_smul` and `mellin_comp_inv`) | It holds for all `g` with no hypotheses because Mathlib's `mellin` is 0 when the integrand is not integrable. It is a change-of-variables identity with no content about convergence. |
| `RH_Mellin_im_eq_zero_of_inv_fixed` | a real ι-fixed `g` has a real Mellin transform on `Re s = 1` | **true** (proved in scratch Lean) | "Real" includes the divergent value 0. It says nothing about the transform being non-zero, or about the ι-anti-fixed (imaginary) case. |
| `RH_CMPoints_fricke_pairing_eq_zero` | `Σ_{k∈ℤ/3} conj(ωᵏ) ω^{σk} = 0` for `ω` a primitive cube root and `σ` any transposition | **true** (it is `1 + ω + ω² = 0`) | Pure character arithmetic with unit weights. Nothing ties `σ` to a Fricke operator, or the sum to the `BrandtTower` `ip` (weights `1/w_i`). |
| `RH_CMPoints_fricke_mass_eq_half` | the σ-even and σ-odd parts of `η = ωᵏ` each have squared norm `3/2` | **true** | The total mass is 3 (unit weights), not 6. The docstring's "3 / 3, ‖P_η‖² = 6" is not what the Lean states. |
| `RH_BrandtTower_exists_cusp_spectral_data_signed` | `_full` plus `ε_f = ±1`, `λ_f(p) = ε_f`, and `⟨P, T(n)T(p)P⟩ = Σ w_f ε_f λ_f(n)` | **true** (joint diagonalization from the structure fields) | `ε_f` is the eigenvalue of `T p` by definition. If `T p` models the Atkin–Lehner `W`, then classically `λ_f(p) = a_p = −w_p`, so calling `ε_f` "the Fricke sign" risks a sign error downstream. Otherwise it is a strict strengthening of `_full`, and its first five conjuncts and binders are verbatim. |
| `RH_CMStrip_StripLevel_Lam_re_im_on_line` | on `Re s = 1`: `(Λ_S − Λ_D)/2 = Re Λ_S` and `(Λ_S + Λ_D)/2 = i Im Λ_S`, with `Λ_D = completed D coeff q` | **true** (the signs as written are correct; the opposite signs would be false) | It is forced by real `w`, `lam` and by `fricke` (which makes `θ_D` real on `(0,∞)`; `D n` itself is not assumed real). It is pure conjugation symmetry plus the built-in swap, with no functional-equation content. The `D_Sage = −L.D` convention is outside the Lean. |

## 2. Comparison with the author's intent (orchestrator, 2026-10-26)

| id | author's intent (plan item) | auditor's reading | match |
|---|---|---|---|
| `RH_Mellin_inv_eq` | item 1: Mellin of `u ↦ u⁻²g(1/u)` at `s` is Mellin of `g` at `2 − s`; no hypotheses because Mathlib's `mellin` is 0 when divergent | the same, true for all `g`, proved in scratch Lean; "no convergence content" | yes |
| `RH_Mellin_im_eq_zero_of_inv_fixed` | item 1: a real ι-fixed edge has `Im = 0` on `Re s = 1` (why one shell gives no `Λ⁻` front) | the same, proved in scratch Lean; non-vacuous (`u⁻¹e^{−(u+1/u)}` gives `2K_{it}(2) ≠ 0`) | yes |
| `RH_CMPoints_fricke_pairing_eq_zero` | item 3: the 3/3 split is character orthogonality (`1 + ω + ω² = 0`), stated on `ZMod 3` because `levelCoeff_fricke` is not in `Definitions/` | the same; not tied to Fricke or `B.ip` as written | yes (the untied reading is the author's stated choice) |
| `RH_CMPoints_fricke_mass_eq_half` | item 3: even and odd halves carry equal mass | the same; total 3, not the docstring's 6 | yes; docstring clarified before the merge (total 3 = 3/2 + 3/2; the receipts' 3/3 is weight 2 per point) |
| `RH_BrandtTower_exists_cusp_spectral_data_signed` | item 2: `_full` plus `ε_f = ±1`, `λ_f(p) = ε_f`, `D(n) = Σ w_f ε_f λ_f(n)`, with `W = T p` | the same, a strict strengthening with binders and five conjuncts verbatim; names `ε_f` as the `T p` eigenvalue, `a_p = −w_p` | yes; the sign-naming note is exactly the `sector_split` finding (`T p` eigenvalue `= a_p = −w_p = +root number`); docstring made explicit before the merge |
| `RH_CMStrip_StripLevel_Lam_re_im_on_line` | item 4: `Λ⁺ = Re Λ_S`, `Λ⁻ = i·Im Λ_S` on the line, signs from the Lean's `D` convention | the same; signs as written correct, opposite signs false; forced by real `w`, `lam` and `fricke`; `D_Sage = −L.D` outside the Lean | yes |

No statement changed after the read-back; two docstrings gained a convention clause. Gate B note (author): these statements have no
source declaration, so their solutions cannot be generated by skeleton subtraction; how they are produced is to be settled before Gate B.
