# Blind read-back — `replan/unit7-pencil`, 3 bundles and 21 statements (2026-10-27)

Auditor: a fresh Claude Opus agent that saw only the three new bundles (`Def_RH_PhotonRenorm_HeckePoly`, `Def_RH_LeeYangPrimes_Sites`,
`Def_RH_WilsonPencil_Pencil`), the frozen `Def_RH_CMWindow_Level` they reuse, and the 21 stubs, all read with `git show
replan/unit7-pencil:<path>`, plus Mathlib through lean-lsp (one coercion checked on `deligne_sq_le`). No plan, registry, intake (in
particular not the OpenAI sources the stubs were generated from), receipts, notes or commit messages. Nothing written in the repository.
Its report is reproduced verbatim in §1; the orchestrator's comparison with the port's intent (dag/plans/2026-10-27_unit7_pencil.md) in §2.

## 1. The auditor's report, verbatim

# Gate A blind read-back: `replan/unit7-pencil` @ 5c73cc2

I read only the Lean: three new definition bundles, the frozen `Def_RH_CMWindow_Level`, and the 21 stubs, all via `git show replan/unit7-pencil:<path>`. I used the LSP to check one coercion (`deligne_sq_le`). The goal it printed was `L.lam f ℓ ^ 2 ≤ 4 * ↑ℓ`, with `ℓ` cast to ℝ. The working tree is at the same commit and I did not change it. Every stub imports the bundle it needs. `Def_RH_CMWindow_Level` is the same on this branch as on `main`.

## Definitions

**`Def_RH_PhotonRenorm_HeckePoly`** (namespace `RH.PhotonRenorm`)
- `heckePoly (a : ℝ) (p : ℕ) (s : ℂ) : ℂ := 1 - a·p^(-s) + p·(p^(-s))^2`, using complex `cpow` on `(p : ℂ)`. For `p ≥ 1` this is the weight-2 Hecke local factor in arithmetic normalisation, `1 − a p^{−s} + p^{1−2s}`, a quadratic in `X = p^{−s}`. Junk values: at `p = 0`, `0^(-s)` is 0 for `s ≠ 0` and 1 for `s = 0`. The definition says nothing about `a`, and `p` is not required to be prime.
- `photonPoly (p : ℕ) (s : ℂ) := heckePoly ((p : ℝ) + 1) p s`, i.e. `1 − (p+1)p^{−s} + p·p^{−2s}`. This is the Eisenstein / `σ₁` local factor.

**`Def_RH_LeeYangPrimes_Sites`** (namespace `RH.LeeYangPrimes`)
- `LeeYang {ι} (P : (ι → ℂ) → ℂ) : Prop := ∀ z, (∀ i, ‖z i‖ < 1) → P z ≠ 0`. In words: P has no zero in the open unit polydisc. Every coordinate in ι must be small, not only the ones P depends on.
- `fugacity (p : ℕ) (s : ℂ) : ℂ := (p : ℂ) ^ ((1/2 : ℂ) − s)`, i.e. `z_p = p^{1/2−s}`.

**`Def_RH_WilsonPencil_Pencil`** (namespace `RH.WilsonPencil`)
- `pencil (l z : ℂ) := 1 − l z + 2 z²`. This is `heckePoly` at `p = 2` written in `z = 2^{−s}`.
- `T (l : ℝ) := !![l, -2; 1, 0]`, a real 2×2 matrix. It is the companion matrix of `x² − l x + 2`, so its determinant is 2. The reversed polynomial of `x² − l x + 2` is `pencil l`.
- `M (l : ℝ) := !![1, -l/2; -l/2, 2]`, a symmetric real 2×2 matrix. Its quadratic form is `x² − l x y + 2 y²`.

**`Def_RH_CMWindow_Level`** (frozen, reused)
- `Level` is a structure with these fields:
  - a finite type `iota`;
  - weights `w ≥ 0` with `∑ w = 6`;
  - `lam : iota → ℕ → ℝ` with `lam f 1 = 1`;
  - a field `deligne : |lam f n| ≤ d(n)·√n`, where `d(n) = n.divisors.card`.
- Nothing else is imposed: no multiplicativity, no Hecke recursion, no link to actual modular forms. "Deligne" is an assumed field, not a proved theorem.
- The structure has an instance: `iota = Unit`, `w = 6`, `lam 1 = 1`, `lam n = 0` otherwise. So Level-quantified statements are not vacuous.
- `coeff` is not used by any of these stubs.

## The 21 statements

### PhotonRenorm

**1. `PhotonRenorm.quad_ne_zero`**
- (a) `theorem quad_ne_zero {a p : ℝ} (_hp : 0 < p) (ha : a ^ 2 ≤ 4 * p) {T : ℂ} (hT : p * ‖T‖ ^ 2 < 1) : 1 - (a : ℂ) * T + (p : ℂ) * T ^ 2 ≠ 0`
- (b) Hypotheses: p is a positive real; `a² ≤ 4p` (the discriminant of `pT² − aT + 1` is ≤ 0); T is a complex number with `p|T|² < 1`.
- (c) Conclusion: the quadratic `1 − aT + pT²` is not 0.
- (d) Classical fact: if `a² ≤ 4p`, both roots of `pT² − aT + 1` have `|T|² = 1/p`. They are conjugate (or a double real root `a/2p`) and their product is `1/p`. So there is no root strictly inside the circle `|T| = p^{−1/2}`.
- (e) True. `_hp` is needed: if `p ≤ 0`, then `a² ≤ 4p` forces `p = 0, a = 0`, and the quadratic is the constant 1 anyway. The hypothesis is harmless.
- (f) It does not say anything about roots on or outside the circle, and it does not tie p or T to any arithmetic.

**2. `PhotonRenorm.heckePoly_ne_zero`**
- (a) `theorem heckePoly_ne_zero {a : ℝ} {p : ℕ} (hp : 1 < p) (ha : a ^ 2 ≤ 4 * p) {s : ℂ} (hs : 1 / 2 < s.re) : heckePoly a p s ≠ 0`
- (b) Hypotheses: p is a natural number ≥ 2 (not necessarily prime); `a² ≤ 4p` in ℝ, i.e. the Ramanujan bound; `Re s > 1/2`.
- (c) Conclusion: `1 − a p^{−s} + p (p^{−s})² ≠ 0`.
- (d) Classical fact: a local factor satisfying Ramanujan has its zeros on `Re s = 1/2`. Taking `T = p^{−s}` gives `p|T|² = p^{1−2 Re s} < 1`, so this follows from statement 1.
- (e) True.
- (f) It is about one Euler factor only. It says nothing about the L-function itself, whose centre in this normalisation is `Re s = 1`. It does not say anything about ζ.

**3. `PhotonRenorm.photonPoly_eq`**
- (a) `theorem photonPoly_eq (p : ℕ) (s : ℂ) : photonPoly p s = (1 - (p : ℂ) ^ (-s)) * (1 - (p : ℂ) * (p : ℂ) ^ (-s))`
- (b) No hypotheses.
- (c) Conclusion: `1 − (p+1)X + pX² = (1 − X)(1 − pX)` with `X = p^{−s}`.
- (d) This is the local factor of `1/(ζ(s)ζ(s−1))`, the Eisenstein photon factor.
- (e) True for every p, including 0 and 1, because it is a polynomial identity in X. The only cast is `((p : ℝ) + 1 : ℂ) = (p : ℂ) + 1`.
- (f) It does not mention zeros. Note that `a = p+1` breaks Ramanujan, since `(p+1)² > 4p` for `p ≥ 2`. The factor `1 − p·p^{−s}` vanishes on `Re s = 1 > 1/2`, so statement 2 does not apply to photonPoly.

### GraphRH

**4. `GraphRH.deligne_sq_le`**
- (a) `theorem deligne_sq_le (L : Level) (f : L.iota) {ℓ : ℕ} (hℓ : ℓ.Prime) : (L.lam f ℓ) ^ 2 ≤ 4 * ℓ`
- (b) Hypotheses: a Level L, an index f in it, and a prime ℓ.
- (c) Conclusion: `λ_f(ℓ)² ≤ 4ℓ` in ℝ. The LSP confirms the goal is `L.lam f ℓ ^ 2 ≤ 4 * ↑ℓ`.
- (d) Classical fact: Deligne / Ramanujan–Petersson at a prime, `|a_p| ≤ 2√p`. Here it follows from the structure field, using `d(ℓ) = 2` and `(2√ℓ)² = 4ℓ`.
- (e) True.
- (f) It does not prove Deligne. The bound is an input field of `Level`, so the statement holds for any real array bounded by `d(n)√n`, not only for Hecke eigenvalues. The name "GraphRH" suggests more than the content, which is a one-line consequence of a hypothesis.

### LeeYangPrimes

**5. `LeeYangPrimes.norm_fugacity`**
- (a) `theorem norm_fugacity {p : ℕ} (hp : 0 < p) (s : ℂ) : ‖fugacity p s‖ = (p : ℝ) ^ ((1 / 2 : ℝ) - s.re)`
- (b) Hypothesis: `p ≥ 1`.
- (c) Conclusion: `|p^{1/2−s}| = p^{1/2 − Re s}`, using real `rpow` on the right.
- (d) Standard: for `x > 0`, `|x^w| = x^{Re w}`.
- (e) True. `hp` is needed: at `p = 0, s = 1/2` the left side is `0^0 = 1` and the right side is `0^0 = 1`, but at `p = 0`, `Re s = 1/2`, `Im s ≠ 0` the left side is 0 and the right side is 1.
- (f) Nothing beyond the norm.

**6. `LeeYangPrimes.norm_fugacity_lt_one`**
- (a) `theorem norm_fugacity_lt_one {p : ℕ} (hp : 1 < p) {s : ℂ} (hs : 1 / 2 < s.re) : ‖fugacity p s‖ < 1`
- (b) Hypotheses: `p ≥ 2` and `Re s > 1/2`.
- (c) Conclusion: `|p^{1/2−s}| < 1`.
- (d) This is `|p^{1/2−s}| = p^{1/2−Re s} < 1` for `Re s > 1/2`.
- (e) True.
- (f) Nothing further.

**7. `LeeYangPrimes.site`**
- (a) `theorem site (c : ℝ) (hc : c ^ 2 ≤ 4) {w : ℂ} (hw : ‖w‖ < 1) : 1 - (c : ℂ) * w + w ^ 2 ≠ 0`
- (b) Hypotheses: c is real with `|c| ≤ 2`; w is a complex number with `|w| < 1`.
- (c) Conclusion: `1 − cw + w² ≠ 0`.
- (d) Classical fact: the roots of `w² − cw + 1` with `c² ≤ 4` are `e^{±iθ}` with `c = 2cos θ`, so they lie on the unit circle. This is statement 1 with `p = 1`.
- (e) True.
- (f) It is a one-variable fact.

**8. `LeeYangPrimes.prod_sites`**
- (a) `theorem prod_sites {ι : Type*} [DecidableEq ι] (F : Finset ι) (c : ι → ℝ) (hc : ∀ i ∈ F, c i ^ 2 ≤ 4) : LeeYang (fun z : ι → ℂ => ∏ i ∈ F, (1 - (c i : ℂ) * z i + z i ^ 2))`
- (b) Hypotheses: a finite set F of sites, and real `c_i` with `c_i² ≤ 4` on F.
- (c) Conclusion: for every `z : ι → ℂ` with all `|z_i| < 1`, `∏_{i∈F}(1 − c_i z_i + z_i²) ≠ 0`.
- (d) Fact: a product of one-variable site polynomials with no zeros in the disc has no zeros in the polydisc.
- (e) True, but trivially. Each factor depends on its own variable only, so the result is statement 7 applied factor by factor plus "a product of nonzero complex numbers is nonzero". There is no interaction between sites. The real Lee–Yang theorem, about multi-affine polynomials with ferromagnetic couplings, is not involved.
- (f) It does not involve any coupling, edge or multi-affine structure, despite the docstring "induction over sites". The `DecidableEq ι` instance is unused by the statement.

**9. `LeeYangPrimes.site_eq_heckePoly`**
- (a) `theorem site_eq_heckePoly (a : ℝ) {p : ℕ} (hp : 0 < p) (s : ℂ) : 1 - ((a / Real.sqrt p : ℝ) : ℂ) * fugacity p s + fugacity p s ^ 2 = heckePoly a p s`
- (b) Hypothesis: `p ≥ 1`. a is any real number.
- (c) Conclusion: with `z = p^{1/2−s}` and `c = a/√p`, `1 − cz + z² = heckePoly a p s`.
- (d) This is the usual renormalisation `X = p^{−s} = z/√p`, under which `1 − aX + pX²` becomes `1 − (a/√p) z + z²`. The Ramanujan condition `a² ≤ 4p` becomes `c² ≤ 4`.
- (e) True. It uses `p^{1/2} = √p` as a complex `cpow` and `p^{1/2−s} = p^{1/2}p^{−s}`, which needs `p ≠ 0`. `hp` is needed: at `p = 0, s = 0, a ≠ 0` the left side is 1 and the right side is `1 − a`.
- (f) Nothing further.

**10. `LeeYangPrimes.euler_sites_nonzero`**
- (a) `theorem euler_sites_nonzero (F : Finset ℕ) (a : ℕ → ℝ) (hF : ∀ p ∈ F, 1 < p) (ha : ∀ p ∈ F, a p ^ 2 ≤ 4 * p) {s : ℂ} (hs : 1 / 2 < s.re) : ∏ p ∈ F, heckePoly (a p) p s ≠ 0`
- (b) Hypotheses: a finite set F of naturals ≥ 2 (primes not required); any real `a(p)` with `a(p)² ≤ 4p` on F; `Re s > 1/2`.
- (c) Conclusion: the finite product of the local factors is nonzero.
- (d) This is statement 2 applied factor by factor (or statements 6, 8 and 9).
- (e) True.
- (f) It says nothing about the infinite Euler product: no convergence, no analytic continuation, and no limit as F grows. A finite product of zero-free factors carries no information about the zeros of an L-function in `1/2 < Re s ≤ 1`, where the Euler product does not converge. The docstring says "prime factors", but F need not consist of primes.

**11. `LeeYangPrimes.level_sites_nonzero`**
- (a) `theorem level_sites_nonzero (L : CMWindow.Level) (f : L.iota) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {s : ℂ} (hs : 1 / 2 < s.re) : ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0`
- (b) Hypotheses: a Level L, an index f, a finite set F of primes, and `Re s > 1/2`.
- (c) Conclusion: `∏_{p∈F}(1 − λ_f(p)p^{−s} + p·p^{−2s}) ≠ 0`.
- (d) This is statement 4 combined with statement 10.
- (e) True.
- (f) Same limits as statement 10. It is a finite product, and the Ramanujan input is the assumed `deligne` field.

**12. `LeeYangPrimes.level_euler_sites_nonzero`**
- (a) `theorem level_euler_sites_nonzero (L : CMWindow.Level) (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime) {s : ℂ} (hs : 1 / 2 < s.re) : ∏ f, ∏ p ∈ F, heckePoly (L.lam f p) p s ≠ 0`
- (b) Hypotheses: as in statement 11, without fixing f.
- (c) Conclusion: the double finite product over all f in `L.iota` (a Fintype) and all p in F is nonzero.
- (d) This is statement 11 combined with the fact that a finite product of nonzero numbers is nonzero.
- (e) True.
- (f) Same as statement 11. The weights `w` and the mass 6 play no part.

### WilsonPencil

**13. `WilsonPencil.det_metric`**
- (a) `theorem det_metric (l : ℝ) : (M l).det = (8 - l ^ 2) / 4`
- (b) No hypotheses.
- (c) Conclusion: `det M_λ = 2 − λ²/4`.
- (d) Arithmetic: `1·2 − (λ/2)²`.
- (e) True.
- (f) It does not mention positivity as such. Note that `M_λ ⪰ 0 ⇔ λ² ≤ 8`, because the top-left entry is 1 > 0.

**14. `WilsonPencil.transfer_metric`**
- (a) `theorem transfer_metric (l : ℝ) : (T l).transpose * M l * T l = (2 : ℝ) • M l`
- (b) No hypotheses.
- (c) Conclusion: `T_λᵀ M_λ T_λ = 2 M_λ`.
- (d) The companion matrix scales the form `x² − λxy + 2y²` by `det T = 2`.
- (e) True. Checked by hand: `M T = [[λ/2, −2],[2 − λ²/2, λ]]`, and `Tᵀ(MT) = [[2, −λ],[−λ, 4]]`, which equals `2M`.
- (f) It does not say M is positive. It does not say M is the unique invariant form. It does not mention eigenvalues of T.

**15. `WilsonPencil.photon_metric_indefinite`**
- (a) `theorem photon_metric_indefinite : (M 3).det = -1 / 4 ∧ (M 3).det < 0`
- (b) No hypotheses.
- (c) Conclusion: `det M_3 = −1/4` (the LSP shows the goal as written, which is `(−1)/4` in ℝ), and it is negative.
- (d) Arithmetic: `(8 − 9)/4`. At `λ = 3 = p+1` (the photon at p = 2) the form is indefinite.
- (e) True. The second conjunct follows from the first.
- (f) Nothing further.

**16. `WilsonPencil.ramanujan_of_metric`**
- (a) `theorem ramanujan_of_metric {l : ℝ} (h : 0 ≤ (M l).det) {s : ℂ} (hs : 1 / 2 < s.re) : heckePoly l 2 s ≠ 0`
- (b) Hypotheses: `det M_λ ≥ 0`, i.e. `λ² ≤ 8 = 4·2`, which is Ramanujan at 2; `Re s > 1/2`.
- (c) Conclusion: the local factor at 2 with coefficient λ is nonzero.
- (d) This is statements 13 and 2 with `p = 2`.
- (e) True. It uses only `det ≥ 0` (semidefinite), which is enough.
- (f) It concerns the prime 2 only, and it is a finite statement.

**17. `WilsonPencil.kernel_minus`**
- (a) `theorem kernel_minus (μ z : ℂ) (hz : z ≠ 0) : μ + 3 - 2 * z - z⁻¹ = -z⁻¹ * pencil (3 + μ) z`
- (b) Hypothesis: `z ≠ 0`. μ is any complex number.
- (c) Conclusion: `μ + 3 − 2z − 1/z = −(1/z)(1 − (3+μ)z + 2z²)`.
- (d) This is an algebraic identity: the "K₋" time kernel written as `−z⁻¹ p_{3+μ}(z)`.
- (e) True. `hz` is needed: at `z = 0`, Lean's `0⁻¹ = 0` gives `μ + 3` on the left and 0 on the right.
- (f) It says nothing about where the kernel came from or any physics. It is just algebra.

**18. `WilsonPencil.kernel_plus`**
- (a) `theorem kernel_plus (μ z : ℂ) (hz : z ≠ 0) : μ + 3 - z - 2 * z⁻¹ = -z * pencil (3 + μ) z⁻¹`
- (b) Hypothesis: `z ≠ 0`.
- (c) Conclusion: `μ + 3 − z − 2/z = −z(1 − (3+μ)/z + 2/z²)`.
- (d) Algebraic identity, the reflected kernel. Note the asymmetry with statement 17: K₋ has the 2 on z, K₊ has the 2 on z⁻¹.
- (e) True. `hz` is needed, as in statement 17.
- (f) Same as statement 17.

**19. `WilsonPencil.pencil_eq_heckePoly`**
- (a) `theorem pencil_eq_heckePoly (l : ℝ) (s : ℂ) : pencil l ((2 : ℂ) ^ (-s)) = heckePoly l 2 s`
- (b) No hypotheses (l real, cast to ℂ).
- (c) Conclusion: `1 − λ2^{−s} + 2(2^{−s})² = heckePoly λ 2 s`.
- (d) Definitional unfolding plus `((2 : ℕ) : ℂ) = 2`.
- (e) True.
- (f) Nothing further.

**20. `WilsonPencil.pencil_massless`**
- (a) `theorem pencil_massless (s : ℂ) : pencil 3 ((2 : ℂ) ^ (-s)) = (1 - (2 : ℂ) ^ (-s)) * (1 - 2 * (2 : ℂ) ^ (-s))`
- (b) No hypotheses.
- (c) Conclusion: `1 − 3X + 2X² = (1 − X)(1 − 2X)` with `X = 2^{−s}`.
- (d) This is the photon factor at 2, `(1 − 2^{−s})(1 − 2·2^{−s})`.
- (e) True.
- (f) Nothing further.

**21. `WilsonPencil.pencil_massless_photonPoly`**
- (a) `theorem pencil_massless_photonPoly (s : ℂ) : pencil 3 ((2 : ℂ) ^ (-s)) = photonPoly 2 s`
- (b) No hypotheses.
- (c) Conclusion: `pencil 3 (2^{−s}) = heckePoly ((2 : ℝ) + 1) 2 s`.
- (d) This is statement 19 at `λ = 3`, together with `2 + 1 = 3`.
- (e) True.
- (f) Nothing further.

## Overall observations
1. **All 21 are true as stated and none is vacuous.** `Level` is inhabited, and no hypothesis set is contradictory. Every division, inverse and power junk case I checked is excluded by an explicit hypothesis (`0 < p`, `1 < p`, `z ≠ 0`).
2. **The mathematical content is light.** It consists of:
   - one fact about the roots of a quadratic (statements 1 and 7);
   - `|p^w| = p^{Re w}`;
   - polynomial identities (3, 9, 17–21);
   - 2×2 matrix arithmetic (13–15);
   - "a finite product of nonzero numbers is nonzero" (8, 10–12).
3. **The Ramanujan input is assumed, not proved.** `deligne_sq_le` reads the bound off the `Level` structure field.
4. **Nothing touches an infinite Euler product, an L-function or ζ.** All products are finite. Zero-freeness of finitely many local factors on `Re s > 1/2` says nothing about RH: the Euler product diverges in `1/2 < Re s ≤ 1`, and zeros of L or ζ are not zeros of any local factor.
5. **The "Lee–Yang" naming is stronger than the content.** `prod_sites` is a product of decoupled one-variable factors with no interaction terms.
6. **Docstrings say "prime" where the hypotheses do not need it.** `euler_sites_nonzero` asks only `1 < p`, and `heckePoly_ne_zero` likewise. This is harmless because it is more general.

## Summary table

| id | reads as | plausibility | issue to raise |
|---|---|---|---|
| PhotonRenorm_quad_ne_zero | `a² ≤ 4p`, `p\|T\|² < 1` ⇒ `1 − aT + pT² ≠ 0` (roots on `\|T\| = p^{−1/2}`) | true | none (`_hp` essentially redundant) |
| PhotonRenorm_heckePoly_ne_zero | Ramanujan local factor zero-free on `Re s > 1/2` | true | p need not be prime; one factor only |
| PhotonRenorm_photonPoly_eq | `1 − (p+1)X + pX² = (1 − X)(1 − pX)` | true | none; note the photon violates Ramanujan |
| GraphRH_deligne_sq_le | `λ_f(ℓ)² ≤ 4ℓ` at primes | true | Deligne is an assumed `Level` field, not proved |
| LeeYangPrimes_norm_fugacity | `\|p^{1/2−s}\| = p^{1/2−Re s}` | true | none |
| LeeYangPrimes_norm_fugacity_lt_one | `\|p^{1/2−s}\| < 1` for `Re s > 1/2`, `p ≥ 2` | true | none |
| LeeYangPrimes_site | `c² ≤ 4`, `\|w\| < 1` ⇒ `1 − cw + w² ≠ 0` | true | none |
| LeeYangPrimes_prod_sites | product of decoupled site polynomials has no zero in the polydisc | true | "Lee–Yang induction" is only a product of nonzero factors; no coupling |
| LeeYangPrimes_site_eq_heckePoly | `1 − (a/√p)z_p + z_p² = heckePoly a p s` | true | none (`0 < p` needed and present) |
| LeeYangPrimes_euler_sites_nonzero | finite product of Ramanujan local factors ≠ 0 on `Re s > 1/2` | true | finite product only; says nothing about the Euler product or L |
| LeeYangPrimes_level_sites_nonzero | finite product over primes of a Level form's local factors ≠ 0 | true | relies on the assumed Deligne field; finite |
| LeeYangPrimes_level_euler_sites_nonzero | double finite product over forms and primes ≠ 0 | true | same; weights and mass unused |
| WilsonPencil_det_metric | `det M_λ = (8 − λ²)/4` | true | none |
| WilsonPencil_transfer_metric | `T_λᵀ M_λ T_λ = 2 M_λ` | true | none (checked by hand) |
| WilsonPencil_photon_metric_indefinite | `det M_3 = −1/4 < 0` | true | second conjunct redundant |
| WilsonPencil_ramanujan_of_metric | `det M_λ ≥ 0` (λ² ≤ 8) ⇒ local factor at 2 zero-free on `Re s > 1/2` | true | prime 2 only |
| WilsonPencil_kernel_minus | `μ + 3 − 2z − z⁻¹ = −z⁻¹ p_{3+μ}(z)` | true | none (`z ≠ 0` needed and present) |
| WilsonPencil_kernel_plus | `μ + 3 − z − 2z⁻¹ = −z p_{3+μ}(z⁻¹)` | true | none (`z ≠ 0` needed and present) |
| WilsonPencil_pencil_eq_heckePoly | `pencil λ (2^{−s}) = heckePoly λ 2 s` | true | none |
| WilsonPencil_pencil_massless | `pencil 3 (2^{−s}) = (1 − 2^{−s})(1 − 2·2^{−s})` | true | none |
| WilsonPencil_pencil_massless_photonPoly | `pencil 3 (2^{−s}) = photonPoly 2 s` | true | none |

## 2. Comparison with the port's intent (orchestrator, 2026-10-27)

The intent is the bridge's statements verbatim under the rename `OAI.Bridge.` → `RH.` (unit 7 plan): the Hecke local factor and its
zero-freeness under Ramanujan; the photon factor; the fugacity lemmas; the per-site and finite-product Lee–Yang statements; the
finite products of squeezed Euler factors zero-free on Re s > ½, for any Ramanujan coefficients and for a `Level`'s eigenvalues; the
Wilson kernels as the pencil; the transfer metric, its determinant, metric positivity ⇒ zero-freeness at 2, and the photon as the
indefinite direction. The auditor reads all 21 as exactly that: true as stated, none vacuous, every junk case of division, inverse or
power excluded by an explicit hypothesis.

Its issues are about scope, and they match the unit's stated scope (LIVE_PROOF §0.1, unit 7: "not on any route to the root"):
nothing reaches an infinite Euler product, an L-function or ζ; Ramanujan enters as the `Level` field, not proved; `prod_sites` is a
product of decoupled factors (the name "Lee–Yang" is the bridge's, kept as ported); "prime" in two docstrings where `1 < p` suffices;
one redundant conjunct. None is a defect of a statement; statements are frozen as ported. No statement changed after the read-back.
