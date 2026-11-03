# RH for curves: the (2,3,n) ladder in Lean (2026-11-02)

Files here (neither is built by `lake`; checked with the lean-lsp tools, one file at a time, no `lake build`):

* `PointCounts.lean`: point counts of the Klein quartic and the Bolza curve over `ZMod p`, Hasse-Weil, and the genus-2 Weil condition from `N1, N2`.
* `TriangleGroups.lean`: orders of `SL(2, ZMod n)` / `PSL`, the `(2,3,n)` relations, generation, the order-48 Bolza quotient, Riemann-Hurwitz arithmetic.

## 1. Instantiating `weil_conjectures_curves`

Statement (`Vendor/P2M/Theorems/Thm_WeilConjectures_weil_conjectures_curves.lean`; node `RH_P2M_WeilConjectures_weil_conjectures_curves`,
`Theorems/Thm_RH_P2M_WeilConjectures_weil_conjectures_curves.lean`). It is stated **scheme-theoretically**, not through function fields or places:

```
(p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
(X : Scheme.{0}) (f : X ⟶ Spec (.of k))
[SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f] (hproj : IsProjectiveOver k f)
⊢ ∃ P α, zetaFunction p f * P0·P2 = P1 ∧ P0 = 1-X ∧ P2 = 1-|k|X ∧ (P1 = ∏(1-aX), a ∈ α1) ∧ functional equation with ε = ±1
         ∧ α_{2-i} = |k|/α_i ∧ ‖a‖ = |k|^{i/2}    -- (the last conjunct is RH)
```
`zetaFunction p f = exp(Σ N_m T^m/m)` with `N_m = pointsOver f (FiniteField.Extension k p m)` = `Nat.card` of `Spec L ⟶ X` over `Spec k`.
`IsProjectiveOver k f := ∃ N i, IsClosedImmersion i ∧ i ≫ projectiveSpace.toSpec k N = f`, `projectiveSpace k N = Proj (MvPolynomial.homogeneousSubmodule (Fin (N+1)) k)`.
Genus does not appear: it is `deg P1 / 2`.

What an instance on a concrete curve needs, for `k = ZMod 5` (or `ZMod 3`) and e.g. the Klein quartic `X = Proj (k[x,y,z]/(F))`
(Bolza additionally needs a projective embedding of the genus-2 curve, e.g. the sextic-Veronese image of `y² = x⁵ - x` in weighted `ℙ(1,3,1)`,
since no smooth plane model exists in genus 2):

1. a `Scheme` `X` and `f : X ⟶ Spec (.of k)`: `Proj` of the quotient graded ring (needs the homogeneous ideal's quotient as a `GradedAlgebra`);
2. `IsClosedImmersion i` for `i : X ⟶ ℙ^N_k` (from `Proj.map` of the surjection `k[x,y,z] → k[x,y,z]/(F)`);
3. `SmoothOfRelativeDimension 1 f`: on each affine chart a *standard-smooth presentation of relative dimension 1* of the chart ring over `k`
   (`Algebra.IsStandardSmoothOfRelativeDimension`), i.e. the Jacobian criterion with an explicit invertible minor, uniformly on three charts (plus the
   dehomogenisation identification `Proj` chart ≃ `Spec`);
4. `GeometricallyIrreducible f`: irreducibility of the base change to the algebraic closure, e.g. irreducibility of `F` over `k̄` (Eisenstein-type argument or
   absolute irreducibility of the quartic).

**Blocked (one line):** Mathlib at `0df444a` has `Proj.map` but no `IsClosedImmersion (Proj.map _)` for a quotient, no identification of `Proj` charts with `Spec` of the
dehomogenisation compatible with `SmoothOfRelativeDimension`, and no Jacobian criterion for `SmoothOfRelativeDimension` of a hypersurface; so steps 2-3 (and the Bolza embedding)
are each a separate sealed-theorem-sized job, and I did not attempt them. The theorem is also unusable *as a check* of counts here: its conclusion is existential in `P, α`, and
the link `zetaFunction p f = exp(Σ N_m T^m / m)` goes through `pointsOver` of `Spec L ⟶ X` morphisms, not through the affine point sets counted in `PointCounts.lean`
(that identification, `Spec L ⟶ X` over `k` ↔ `L`-solutions of the equations, is another missing piece).

What the two sides give once connected: for the Bolza curve over `𝔽_p` the theorem would assert `Z(T) = L(T)/((1-T)(1-pT))` with `L = ∏_{i=1}^4 (1 - α_i T)`, `|α_i| = √p`;
`PointCounts.lean` computes `N_1, N_2` and checks the exact consequence of that for the two first power sums (section "Genus 2" below).

## 2. `PointCounts.lean` (compiles, no diagnostics; all by `decide +kernel`)

Point sets, stated carefully:
* Klein `x³y + y³z + z³x = 0`: projective points via the normal-form representatives `[1:y:z]`, `[0:1:z]`, `[0:0:1]` (`kleinCount`). Cross-check `kleinCone_eq_*`: the number of
  nonzero solutions in `𝔽_p³` equals `(p-1)·kleinCount p` for `p = 2, 3, 5, 11, 13`.
* Bolza `y² = x⁵ - x`: `bolzaCount p` = affine solutions + 1 (the unique point at infinity of the smooth model: odd degree, rational). Good for odd `p` (`disc = -2⁸`).
* `bolzaCount2 p n`: same over `𝔽_{p²} = 𝔽_p[i]/(i² - n)`, pairs with explicit multiplication; `nonres_*` prove `n` is a non-residue (so the pair ring is the field).

| p | Klein N1 (g=3) | Bolza N1 (g=2) | Bolza N2 (over F_{p²}) |
|---|---|---|---|
| 2 | 3 | bad | - |
| 3 | 4 | 4 | 6 (n=2) |
| 5 | 6 | 6 | 6 (n=2) |
| 7 | 8 (bad prime, record only) | 8 | 78 (n=3) |
| 11 | 12 | 12 | 150 (n=2) |
| 13 | 14 | 14 | 118 (n=2) |
| 17 | 18 | 30 | - |
| 19 | 20 | 20 | - |
| 23 | 24 | 24 | - |
| 29 | 24 | 30 | - |
| 31 | 32 | 32 | - |

Theorems: `kleinCount_*`, `bolzaCount_*`, `bolzaCount2_*`; `klein_hasse_weil_counts` (`(p+1-N)² ≤ 4·3²·p`, all ten good primes `p ≤ 31`);
`bolza_hasse_weil` (`(p+1-N)² ≤ 4·2²·p`, odd `p ≤ 31`).

**Genus 2.** With `s₁ = p+1-N₁`, `s₂ = p²+1-N₂`: `e₁ = s₁`, `e₂ = (s₁² - s₂)/2`, `L(T) = 1 - e₁T + e₂T² - p e₁T³ + p²T⁴`. `weil2_ok p e1 e2` is the exact integer
condition (no square roots) that the real quadratic `h(x) = x² - e₁x + (e₂ - 2p)` has both roots in `[-2√p, 2√p]`, equivalent to `|α_i| = √p` for all four inverse roots.
`bolza_weil2_{3,5,7,11,13}` prove `parityOk ∧ weil2_ok` from the computed `N₁, N₂`. For example `p = 3`: `L = 1 - 2T² + 9T⁴`.
These are *consequences* of RH for the curve, checked from data; they are not a proof that `Z` has the form `L/((1-T)(1-pT))` (that is rationality, which is the
other half of what `weil_conjectures_curves` supplies and which I did not connect).

## 3. `TriangleGroups.lean` (compiles, no diagnostics)

`S = [[0,-1],[1,0]]`, `T = [[1,1],[0,1]]`.
* Orders (`Nat.card`): `SL(2,ZMod 5) = 120`, `SL(2,ZMod 7) = 336`, `SL(2,ZMod 8) = 384`. Centre of order 2 for `n = 5, 7` (`card_center_*`), hence Mathlib's
  `ProjectiveSpecialLinearGroup (Fin 2) (ZMod n)` has `card_PSL2_5 = 60` (A5) and `card_PSL2_7 = 168`.
* `TriRel n` for `n = 5, 7, 8`: `S² = -1`, `(ST)³ = -1`, `Tⁿ = 1`, `T^m ≠ ±1` for `0 < m < n`. This is the statement in `SL₂(ℤ/n)/{±1}`, i.e. `S² = (ST)³ = 1`, `T` of order exactly `n`.
  **n = 8 caveat:** the centre of `SL(2, ℤ/8)` is the four scalars `{1,3,5,7}` (all have `a² = 1`), so Mathlib's `PSL₂(ZMod 8)` has order 96; the quotient by `±1` alone has order 192.
  That is why the relations are stated modulo `±1` and not in Mathlib's `PSL` for `n = 8`.
* `psl5_tri`, `psl7_tri`: the same relations in Mathlib's `PSL`, with `orderOf (mk T) = n`.
* `gen_SL2_{5,7,8}`: `closure {S, T} = ⊤` (breadth-first closure of `{1}` under right multiplication by `S, T`, 15 steps, finished by `decide +kernel`;
  the lemma `closure_eq_top_of_iter` is proved generally). `gen_PSL2_{5,7}` push this through the quotient.
* Bolza rung: `GL(2, 𝔽₃)` (`card_GL23 = 48`), `s = [[0,1],[1,0]]`, `t = [[0,1],[1,1]]`: `s² = (st)³ = 1`, `t` of order 8 (`bolza_tri`), and `⟨s,t⟩ = ⊤` (`bolza_gen`): a `(2,3,8)` quotient of order 48.
  That `GL(2,𝔽₃)` is Aut(Bolza) is classical (Bolza; Broughton's genus-2 table) and is *not* proved here.
* `riemann_hurwitz`: `|G|(1 - 1/2 - 1/3 - 1/n) = 2g - 2` for `(60, 5, g=0)`, `(168, 7, g=3)`, `(48, 8, g=2)`: the areas match.
  Note `Δ(2,3,7)` and `Δ(2,3,8)` are infinite; `PSL₂(7)` and `GL₂(3)` are finite quotients whose kernels are the torsion-free surface groups of genus 3 and 2.
  (The normal closure of `T⁷` in `PSL₂(ℤ)` has infinite index, so `PSL₂(ℤ/7)` is a quotient of `Δ(2,3,7)` but not equal to it.)

## 4. Axiom check

`#print axioms` on every theorem in both files (appended temporarily, then removed): **every one** prints `[propext, Classical.choice, Quot.sound]`.
`lean_verify` on `bolza_weil2_13` and `klein_hasse_weil_counts`: same, `trust: standard`, no non-standard axioms. No `native_decide`, `sorry`, `axiom`, `partial def`, `#eval`
(grep clean, after removing the words from docstrings). `decide +kernel` is the only heavy tactic; no `Lean.ofReduceBool`.

## 5. Where a Kravchuk-Mazac-Pal certificate would sit (statement level only, not attempted)

Their linear-programming bound for the first nonzero Laplace eigenvalue `λ₁` of the Bolza surface (as I recall, `λ₁ ≈ 3.8388872588`, reported to many digits; not checked here)
is a positivity argument on the **Selberg trace formula**: for an admissible even test function `h` (with Fourier transform `ĥ = g`),

`Σ_j h(r_j) = (Area/4π) ∫ h(r) r tanh(π r) dr + Σ_{γ primitive, m ≥ 1} ℓ(γ) / (2 sinh(mℓ(γ)/2)) · g(mℓ(γ))`,

with `λ_j = 1/4 + r_j²`. A certificate is a function `h` with `h(r) ≥ 0` on the real and imaginary spectral line segments allowed by the assumed gap `λ₁ ≥ λ*` and a
geometric side whose sign contradicts `h(0) ≥ 0` (the constant eigenfunction, `r = i/2`, contributes `h(i/2)`); the linear functional is checked against the length spectrum.
For Bolza the length spectrum is explicit (arithmetic group from the `(2,3,8)` triangle group, i.e. `GL₂(3)`-quotient, systole `2 arccosh(1+√2)`), and the multiplicities
come from the same finite-group data as `TriangleGroups.lean` (word lengths in `⟨s,t⟩`).
Next to this rung: it is the *analytic* twin of `PointCounts.lean`. Weil's explicit formula expresses `N_m = p^m + 1 - Σ α_i^m` (Frobenius eigenvalues = "spectrum")
against point counts (= "prime geodesics"), and RH for the curve is the positivity `|α_i| = √p`; in the Selberg picture the corresponding positivity is `λ_j ≥ 1/4`
(Ramanujan-type) or an LP gap. The Lean statement would be: `∀ h, Admissible h → (∀ r ∈ R ∪ [gap region], 0 ≤ h r) → geometric side(h) < spectral term at the constant eigenfunction → λ₁ ≥ λ*`,
with the length-spectrum data a finite computation (`decide +kernel`) like the point counts here; the analytic part (the trace formula itself) is not in Mathlib.
