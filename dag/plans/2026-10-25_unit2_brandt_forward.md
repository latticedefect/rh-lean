> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 2 — the forward Brandt route: planning document (Gate A draft)

Date 2026-10-25 · Source `intake/raw/brandt_bridge` (new-physics @ 677706748, Lean v4.34.1, Mathlib-only) · Target pin
Lean v4.33.1 / Mathlib 0df444a · Graph `dag/graphs/unit2_brandt_forward.svg` (180 declarations reachable from the endpoint) ·
Planner: Claude Opus (read-only, from the Stage 1 graph and the source Lean; claims checked by the planner session against
the Lean and the axiom census). Every Lean statement below is quoted from the source, binders and conclusion unchanged;
only the names are proposals. Nothing here is frozen until Tom confirms and the blind read-back is done.

## 0. The decision this unit forces

**The forward Brandt route does not connect to the root.** Its endpoint is stated for an abstract `StripTarget`, whose
L-function comes from a *strong* functional-equation pair (`IsStrongFEPair`: `f₀ = g₀ = 0`, Mathlib
`AbstractFuncEq.lean:100`), hence is entire. Mathlib's `riemannZeta` has a pole, so no `StripTarget` has `L = ζ`. The
live proof says the same (§7.10 C3 scope note; §7.12.16): this route proves zero-freeness for the cubic `L(η)`, not ζ.

Consequences:
- Merged as planned, these 22 nodes form a **second connected component** of the DAG, below nothing. `FinalCheck` and the
  root are unaffected either way.
- The unit has **no open leaf** in the repository's sense. The endpoint is an equivalence; neither side is assumed. Every
  input enters as a field of a structure that is never constructed (`BrandtTower`, `RowFamily`, `DualRow`,
  `StripTarget`) or as a hypothesis of the endpoint. The RH-strength item ("the forward levels are eventually
  zero-free", §7.9) is the right-hand side of the iff and exists nowhere as a Prop; as a ∀-statement over abstract
  targets it would be false.
- What the unit does deliver: 22 theorems on standard axioms (axiom census: 166 declarations print
  `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`), among them three reusable, ζ-independent results that are
  candidates for `ForMathlib/`: Hurwitz's theorem in local form (N5), a joint orthonormal eigenbasis for commuting
  symmetric operators (N1), and Deligne at every index from Ramanujan at the primes on a Brandt tower (N12, N14).

**Options for Tom.** (a) Include the unit as the L(η) component, honestly labelled, because units 3 and 4 reuse its
machinery (`StripLevel`, `strip_tendsto`, the tower) and the κ route's levels are built on the same shapes; (b) take only
the three reusable results now into `ForMathlib/`-style nodes and defer the rest; (c) reorder: do unit 4 (the spine to
ζ) first and let it pull in what it needs. The planner session recommends (c) with (b): the spine decides which of these
22 are load-bearing for ζ, and the three reusable theorems are worth having regardless.

## 1. The route in one picture

```
RH.brandt_rows_zeroFree_iff  (N22)           L(η) zero-free on Re s > θ  ⟺  forward Brandt levels eventually zero-free on compacts
 ├─ N20 exists_stripLevel_principal           a row family's principal row is a StripLevel of the target
 │   ├─ N18 exists_level_full                 a photon-orthogonal cusp vector of mass 6 is a spectral Level
 │   │   └─ N16 exists_cusp_spectral_data_full   joint eigenbasis on the cusp space, weights ≥ 0, |λ_f(n)| ≤ d(n)√n
 │   │       ├─ N1 exists_joint_basis          (Mathlib-level: commuting symmetric operators, orthonormal eigenbasis)
 │   │       ├─ N4 eigen_all                   eigenvector at the primes ⇒ eigenvector at every n coprime to p
 │   │       └─ N14 cusp_bound_full            Deligne at every n ≥ 1 on the cusp space
 │   │           └─ N12 cusp_norm_bound        ‖T(n)w‖ ≤ d(n)√n‖w‖, from
 │   │               └─ N10 prime_pow_norm_bound   ‖T(ℓ^k)w‖ ≤ (k+1)ℓ^{k/2}‖w‖ (Chebyshev recursion)
 │   │                   ├─ N2 ip_mulVec_left      T(n) self-adjoint for the Eichler product
 │   │                   └─ N3 ip_eq_inner         Eichler product = Euclidean inner product after rescaling
 │   └─ N9 StripTarget.a_zero                 a(0) = 0 for a strong pair
 └─ N21 strip_zeroFree_iff_at                 Hurwitz both ways on the half-plane Re s > θ
     ├─ N5 hurwitz_ne_zero_local              Hurwitz's theorem, local form (Mathlib lacks it)
     ├─ N17 strip_tendsto                     F_k → L locally uniformly on Re s > 1/2
     │   └─ N15 strip_tendsto_of_log          under the logarithmic window
     │       └─ N13 norm_F_sub_L_le           the explicit bound on |F_k − L|
     │           ├─ N11 F_sub_L_eq            the exact identity for F_k − L (three Mellin integrals)
     │           └─ N6 norm_theta_le          the theta tail bound 160·B·X³·e^{−Nt/2X}
     ├─ N19 strip_zeros_light_up              every zero of L right of 1/2 is lit by level zeros (Hurwitz)
     ├─ N7 StripTarget.L_differentiableOn     L holomorphic on Re s > 0
     └─ N8 StripLevel.F_differentiableOn      F_k holomorphic on Re s > 0
```
Definitions below everything: `Target`, `Theta`, `Level`, `BrandtTower`, `RowFamily`/`DualRow`, `StripTarget`/`StripLevel`,
`scale`/`diffCoeff`/`tailConst`/`LogWindow`.

## 2. Definitions: 7 bundles (proposal: split finer, one bundle per concept)

The planner grouped by source module (the playbook default). The planner session proposes one bundle per concept so each
freezes on its own; the split is marked ▸.

| bundle (module default) | contents | ▸ per-concept split |
|---|---|---|
| `Def_Target` (Target.lean:13-23) | `structure Target` (`a`, `signal`, `beta`) | as is |
| `Def_Theta` (Theta.lean:23-29) | `Theta.theta`, `Theta.completed` | as is |
| `Def_Level` (Level.lean:18-40) | `structure CMWindow.Level` (`ι` ▸ rename `iota`, `fin`, `w`, `w_nonneg`, `mass`, `lam`, `lam_one`, `deligne`), instance, `Level.coeff` | as is |
| `Def_BrandtTower` (BrandtTower.lean) | `eip`, `photon`, `structure BrandtTower p` (16 fields), `ip`, `mass`, `sigma`, `photonCoeff`, `cusp`, `sq`, `toE`, `fromE`, `Op`, `K` | ▸ `Def_Brandt_Tower` (eip, photon, the structure) · `Def_Brandt_Metric` (ip, mass, sigma, photonCoeff, cusp, sq) · `Def_Brandt_Euclid` (toE, fromE, Op, K) |
| `Def_BrandtProbe` (BrandtProbe.lean) | `structure RowFamily` (12 fields), instance, `cuspRow`, `cuspMass`, `structure DualRow` (6 fields), `RowFamily.coeff` | ▸ `Def_Brandt_RowFamily` · `Def_Brandt_DualRow` |
| `Def_StripLevel` (StripLevel.lean:68-127) | `structure StripTarget extends Target`, `structure LevelOf`, `structure StripLevel`, `StripLevel.F` | ▸ `Def_Strip_Target` · `Def_Strip_Level` (LevelOf, StripLevel, F) |
| `Def_StripTendsto` (StripTendsto.lean) | `scale`, `diffCoeff`, `tailConst`, `LogWindow` | as is |

No Def-embedded theorems (no def body cites a theorem). Source namespaces are kept inside the bundles so dot notation
(`B.ip`, `T.L`, `L.coeff`) keeps resolving in generated solutions.

## 3. The nodes, in processing order (all tier Theorem)

Section context used by the statements: `StripRow`: `variable {p : ℕ} {B : BrandtTower p} {T : StripTarget}`;
`ForwardZeros`, `StripTendsto`: `variable {T : StripTarget}`; `BrandtTower`, `LevelFull`, `Spectral`:
`variable {p : ℕ} (B : BrandtTower p)`; `StripLevel` (namespace `StripLevel`): `variable {T : StripTarget} (L : StripLevel T)`.
Notation in prose: ⟨u,v⟩ the Eichler inner product Σ conj(u_i) v_i / w_i; "photon-orthogonal" ⟨𝟙, w⟩ = 0; d(n) the divisor
count; X = scale q = √q/(2π); θ_b(t) = Σ b(n) e^{−2πnt/√q}; F_k the level's normalised completed function.
Proposed namespaces (▸ decision): `RH.Brandt.*` for the tower and rows, `RH.Strip.*` for strip levels and the forward
limit, `RH.Hurwitz.*`; the planner's flat `RH.*` names are given in brackets.

### Level 0

**N1 `RH.Hurwitz.exists_joint_basis`** [`RH.exists_joint_basis`] — Spectral:28-50 (preceded by `open Module in`) · 14 lines,
cross-file · edges: none · ForMathlib candidate.
```lean
theorem exists_joint_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] {I : Type*} (T : I → V →ₗ[ℂ] V) (hs : ∀ i, (T i).IsSymmetric)
    (hc : Pairwise (Function.onFun Commute T)) :
    ∃ b : OrthonormalBasis (Fin (finrank ℂ V)) ℂ V, ∀ a i, ∃ c : ℂ, T i (b a) = c • b a
```
Let V be a finite-dimensional complex inner-product space and (T_i) a family of linear operators on V. If each T_i is
symmetric and any two commute, V has an orthonormal basis in which every basis vector is an eigenvector of every T_i.

**N2 `RH.Brandt.ip_mulVec_left`** [`RH.BrandtTower.ip_mulVec_left`] — BrandtTower:134-150 · 14 lines, cross-file, 5 consumers ·
edges: Def_Brandt_Tower, Def_Brandt_Metric; inline `ip_def` (a graph miss, see §5).
```lean
theorem ip_mulVec_left (n : ℕ) (u v : Fin B.H → ℂ) :
    B.ip (B.T n *ᵥ u) v = B.ip u (B.T n *ᵥ v)
```
For a Brandt tower B at level p (H cells, Hecke matrices T(n), positive weights), every T(n) is self-adjoint for the
Eichler inner product.

**N3 `RH.Brandt.ip_eq_inner`** [`RH.BrandtTower.ip_eq_inner`] — BrandtTower:379-391 · 12 lines, cross-file · edges:
Def_Brandt_Tower, Def_Brandt_Metric, Def_Brandt_Euclid; inline `ip_def`, `sq_pos`, `sq_mul_sq`, `toE_apply`.
```lean
lemma ip_eq_inner (u v : Fin B.H → ℂ) : B.ip u v = inner ℂ (B.toE u) (B.toE v)
```
With toE sending v to (v_i/√w_i), the Eichler product of u and v is the standard inner product of toE u and toE v.

**N4 `RH.Brandt.eigen_all`** [`RH.BrandtTower.eigen_all`] — Spectral:73-107 · 30 lines, cross-file · edges: Def_Brandt_*; inline
`Op_one`, `Op_mul`, `Op_rec`, `Op_toE`, `toE_fromE`, `fromE_toE`, `sq_pos`, `toE_apply`, `fromE_apply`.
```lean
lemma eigen_all (x : EuclideanSpace ℂ (Fin B.H))
    (hx : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∃ c : ℂ, B.Op ℓ x = c • x) :
    ∀ n, 0 < n → Nat.Coprime n p → ∃ c : ℂ, B.Op n x = c • x
```
If x is an eigenvector of Op ℓ (T(ℓ) in the Euclidean model) for every prime ℓ not dividing p, then x is an eigenvector of
Op n for every n ≥ 1 coprime to p.

**N5 `RH.Hurwitz.hurwitz_ne_zero_local`** [`RH.hurwitz_ne_zero_local`] — Hurwitz:28-101 · 65 lines · edges: none · classical
Hurwitz, not in Mathlib; ForMathlib candidate.
```lean
theorem hurwitz_ne_zero_local {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hF : ∀ k, DifferentiableOn ℂ (F k) U)
    (hFne : ∀ K ⊆ U, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, F k z ≠ 0)
    (hconv : TendstoLocallyUniformlyOn F f atTop U)
    {z₁ : ℂ} (hz₁ : z₁ ∈ U) (hf₁ : f z₁ ≠ 0) :
    ∀ z ∈ U, f z ≠ 0
```
Let U be open and connected, F_k holomorphic on U converging locally uniformly to f. If every compact K ⊆ U is free of
zeros of F_k for all large k, and f(z₁) ≠ 0 for some z₁ ∈ U, then f has no zero in U.

**N6 `RH.Strip.norm_theta_le`** [`RH.norm_theta_le`] — StripTendsto:102-152 · 45 lines · edges: Def_Theta, Def_StripTendsto;
inline `exp_theta_eq`, `sq_mul_exp_le`, `inv_one_sub_exp_le`.
```lean
lemma norm_theta_le {b : ℕ → ℂ} {B : ℝ} {N : ℕ} {q t : ℝ} (hq : 0 < q) (hX : 1 ≤ scale q)
    (ht : 1 ≤ t) (hB : 0 ≤ B) (hbN : ∀ n, n < N → b n = 0)
    (hb : ∀ n, ‖b n‖ ≤ B * (n : ℝ) ^ 2) :
    ‖theta b q t‖ ≤ 160 * B * scale q ^ 3 * Real.exp (-((N : ℝ) * t / (2 * scale q)))
```
For q > 0 with X ≥ 1, t ≥ 1, and coefficients b vanishing below N with |b(n)| ≤ B n²: |θ_b(t)| ≤ 160 B X³ e^{−Nt/(2X)}.

**N7 `RH.Strip.L_differentiableOn`** [`RH.StripTarget.L_differentiableOn`] — StripLevel:86-98 · 11 lines, cross-file, 2 consumers ·
edges: Def_Strip_Target.
```lean
theorem StripTarget.L_differentiableOn (T : StripTarget) : DifferentiableOn ℂ T.L {s : ℂ | 0 < s.re}
```
Every strip target's L-function is holomorphic on Re s > 0.

**N8 `RH.Strip.F_differentiableOn`** [`RH.StripLevel.F_differentiableOn`] — StripLevel:129-154 · 23 lines, cross-file · edges:
Def_Level, Def_Theta, Def_Strip_*; inline `norm_coeff_le_deligne`, `norm_coeff_le`, and from Theta: `a_zero`, `norm_le_sq`,
`rate_pos`, `exp_term`, `theta_bound`, `theta_continuousOn`, `tail_mellin`, `mellin_indicator_Ioi_one`,
`completed_eq_mellin`, `completed_differentiable`.
```lean
theorem F_differentiableOn : DifferentiableOn ℂ L.F {s : ℂ | 0 < s.re}
```
For every strip level L of T, F(s) = completed(S,D,q)(s) / ((√q/2π)^s Γ(s)) / c is holomorphic on Re s > 0.

**N9 `RH.Strip.a_zero`** [`RH.StripTarget.a_zero`] — StripRow:35-78 · 42 lines · edges: Def_Target, Def_Strip_Target.
```lean
lemma StripTarget.a_zero (T : StripTarget) : T.a 0 = 0
```
For every strip target, a(0) = 0 (the theta sum tends to a(0) and, the pair being strong, to 0).

### Level 1

**N10 `RH.Brandt.prime_pow_norm_bound`** [`RH.BrandtTower.prime_pow_norm_bound`] — BrandtTower:437-483 · 42 lines · edges: N2, N3,
Def_Brandt_*; inline `abs_T_le`, `abs_U_le`, `seq_eq`, `chebyshev_vec_bound`, `Op_isSymmetric`, `Op_mapsTo_K`, `Op_toE`,
`mem_K`, `mem_K_toE`, `ip_photon_mulVec`, `ip_photon_mulVec_cusp`, `ip_self_re_eq`, `ip_smul_left`, `sq_pos`, `toE_fromE`,
`fromE_toE`, `toE_apply`, `fromE_apply`, `ip_def`.
```lean
theorem prime_pow_norm_bound {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) (k : ℕ) :
    ‖B.toE (B.T (ℓ ^ k) *ᵥ w)‖ ≤ (k + 1) * Real.sqrt ℓ ^ k * ‖B.toE w‖
```
For a prime ℓ not dividing p, a photon-orthogonal w and k ∈ ℕ: ‖T(ℓ^k) w‖ ≤ (k+1) ℓ^{k/2} ‖w‖ in the Eichler norm.

**N11 `RH.Strip.F_sub_L_eq`** [`RH.F_sub_L_eq`] — StripTendsto:439-489 · 39 lines, promoted (the assembled consumer would exceed
250 lines otherwise) · edges: N6, Def_Target, Def_Level, Def_Theta, Def_Strip_*, Def_StripTendsto; inline `mellin_theta_a`,
`integral_Ioi_one_theta_a`, `theta_a_eq`, `continuousOn_theta`, `integrableOn_theta_cpow`, `norm_theta_cpow_le`,
`integrableOn_rpow_mul_exp`, `summable_theta_term`, `theta_decomp`, `cpow_two_div_sqrt`, `diffCoeff_window`,
`diffCoeff_bound`, `rpow_three_halves_le_sq`, `scale_pos`, `exp_theta_eq`, `norm_coeff_le`, `norm_coeff_le_deligne`.
```lean
lemma F_sub_L_eq (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hN1 : 1 ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {s : ℂ} (hs : 0 < s.re) :
    Lv.F s - T.L s =
      (-(∫ t in Set.Ioc (0 : ℝ) 1, theta (T.a) Lv.q t *
          (t : ℂ) ^ (s - 1)) +
        ((∫ t in Set.Ioi (1 : ℝ), theta (diffCoeff Lv) Lv.q t * (t : ℂ) ^ (s - 1)) -
          ∫ t in Set.Ioi (1 : ℝ), theta Lv.D Lv.q t * (t : ℂ) ^ (1 - s)) / 6) /
      (((scale Lv.q : ℝ) : ℂ) ^ s * Complex.Gamma s)
```
For a strip level with c = 6, X ≥ 1, N ≥ 1 and |a(n)| ≤ n²: on Re s > 0,
F(s) − L(s) = [−∫₀¹ θ_a t^{s−1} + (∫₁^∞ θ_{S−6a} t^{s−1} − ∫₁^∞ θ_D t^{1−s})/6] / (X^s Γ(s)).

### Level 2

**N12 `RH.Brandt.cusp_norm_bound`** [`RH.BrandtTower.cusp_norm_bound`] — BrandtTower:492-521 · 24 lines, cross-file · edges: N10, N2,
Def_Brandt_*; inline `ip_photon_mulVec_cusp`, `ip_photon_mulVec`, `ip_smul_left`, `sqrt_natCast_pow`, `ip_def`.
```lean
theorem cusp_norm_bound (n : ℕ) (hn0 : 0 < n) (hn : Nat.Coprime n p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.toE (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * ‖B.toE w‖
```
For n ≥ 1 coprime to p and w photon-orthogonal: ‖T(n) w‖ ≤ d(n) √n ‖w‖.

**N13 `RH.Strip.norm_F_sub_L_le`** [`RH.norm_F_sub_L_le`] — StripTendsto:494-562 · 57 lines · edges: N11, N6, Def_*; inline
`norm_integral_theta_le`, `norm_integral_Ioc_theta_a_le`, `norm_theta_cpow_le`, `theta_a_eq`, `integrableOn_rpow_mul_exp`,
`diffCoeff_window`, `diffCoeff_bound`, `dual_bound_sq`, `rpow_three_halves_le_sq`, `norm_coeff_le`, `norm_coeff_le_deligne`.
```lean
lemma norm_F_sub_L_le (Lv : StripLevel T) (hc : Lv.c = 6)
    (hX : 1 ≤ scale Lv.q) (hy : scale Lv.q ≤ Lv.N)
    (ha : ∀ n, ‖T.a n‖ ≤ 1 * (n : ℝ) ^ 2)
    {C τ₀ : ℝ} (hC : 0 ≤ C)
    (hf : ∀ x : ℝ, 0 < x → x ≤ τ₀ → ‖(T.pair).f x‖ ≤ C * x)
    (hτ : 2 / Real.sqrt Lv.q ≤ τ₀)
    {s : ℂ} (hs : 0 < s.re) {R G : ℝ} (hR : 1 ≤ R) (hsR : s.re ≤ R + 1)
    (hG : ‖(Complex.Gamma s)⁻¹‖ ≤ G) :
    ‖Lv.F s - T.L s‖ ≤
      G * (C * (2 / Real.sqrt Lv.q) / 6 +
        480 * (scale Lv.q ^ 3 * Real.exp (-((Lv.N : ℝ) / (4 * scale Lv.q))) * tailConst R))
```
With c = 6, 1 ≤ X ≤ N, |a(n)| ≤ n², |f(x)| ≤ Cx on (0, τ₀] with 2/√q ≤ τ₀, Re s > 0, Re s ≤ R + 1, G ≥ |1/Γ(s)|:
|F(s) − L(s)| ≤ G·(C(2/√q)/6 + 480 X³ e^{−N/(4X)} J(R)), J(R) = ∫₁^∞ t^R e^{−t/4} dt.

### Level 3

**N14 `RH.Brandt.cusp_bound_full`** [`RH.BrandtTower.cusp_bound_full`] — LevelFull:67-88 · 19 lines, item O0.6 · edges: N12, N3, N2,
Def_Brandt_*; inline `exists_level_decomp`, `T_level_pow_mul`, `ip_level_pow_self`, `ip_level_self`, `ip_self_re_eq`.
```lean
theorem cusp_bound_full (n : ℕ) (hn0 : 0 < n) (w : Fin B.H → ℂ) (hw : B.ip (photon B.H) w = 0) :
    ‖B.ip w (B.T n *ᵥ w)‖ ≤ (n.divisors.card : ℝ) * Real.sqrt n * (B.ip w w).re
```
For every n ≥ 1 and w photon-orthogonal: |⟨w, T(n)w⟩| ≤ d(n) √n Re⟨w,w⟩ (Deligne at every index, the level included).

**N15 `RH.Strip.strip_tendsto_of_log`** [`RH.strip_tendsto_of_log`] — StripTendsto:666-743 · 63 lines · edges: N13, Def_*; inline
`lattice_theta_small`, `normFiber_bound`, `eventually_N_gt`, `tail_term_le`, `scale_pos`, `rpow_three_halves_le_sq`,
`norm_coeff_le`, `norm_coeff_le_deligne`.
```lean
theorem strip_tendsto_of_log (levels : ℕ → StripLevel T)
    (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hN : Tendsto (fun k => ((levels k).N : ℝ) / Real.sqrt (levels k).q) atTop atTop)
    (hlog : LogWindow levels) :
    TendstoLocallyUniformlyOn (fun k => (levels k).F) (T.L) atTop {s : ℂ | 1 / 2 < s.re}
```
Strip levels with c_k = 6, q_k → ∞, N_k/√q_k → ∞ and q_k^m e^{−N_k/√q_k} → 0 for every m: F_k → L locally uniformly on Re s > 1/2.

### Level 4

**N16 `RH.Brandt.exists_cusp_spectral_data_full`** [`RH.BrandtTower.exists_cusp_spectral_data_full`] — LevelFull:201-298 · 87 lines ·
edges: N1, N4, N14, N3, N2, Def_Brandt_*; inline `eigen_all_full`, `Op_level_mul`, `Op_mapsTo_K`, `Op_mapsTo_K_prime`,
`Op_mapsTo_K_pos`, `photon_eigen_full`, `level_pow_photon`, `ip_photon_level_mulVec`, `T_level_pow_mul`, `exists_level_decomp`,
`Op_one`, `Op_mul`, `Op_toE`, `Op_isSymmetric`, `mem_K`, `mem_K_toE`, `ip_photon_mulVec`, `ip_photon_mulVec_cusp`,
`ip_self_re_eq`, `ip_smul_left`, `sq_pos`, `toE_fromE`, `fromE_toE`, `toE_apply`, `fromE_apply`, `ip_def`.
```lean
theorem exists_cusp_spectral_data_full (hH : 0 < B.H) (P : Fin B.H → ℂ)
    (hP : B.ip (photon B.H) P = 0) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (lam : Fin m → ℕ → ℝ),
      (∀ f, 0 ≤ w f) ∧
      (∑ f, w f = (B.ip P P).re) ∧
      (∀ f, lam f 1 = 1) ∧
      (∀ f n, 0 < n → |lam f n| ≤ (n.divisors.card : ℝ) * Real.sqrt n) ∧
      (∀ n, 0 < n → B.ip P (B.T n *ᵥ P) = ((∑ f, w f * lam f n : ℝ) : ℂ))
```
For H > 0 and P photon-orthogonal: there are m, weights w_f ≥ 0 with Σ w_f = Re⟨P,P⟩, and real λ_f with λ_f(1) = 1,
|λ_f(n)| ≤ d(n)√n, and ⟨P, T(n)P⟩ = Σ_f w_f λ_f(n) for every n ≥ 1.

**N17 `RH.Strip.strip_tendsto`** [`RH.strip_tendsto`] — StripTendsto:745-762 · 9 lines, promoted (≥2 consumers, cross-file, named in
§7.9/§7.14) · edges: N15, Def_Strip_*, Def_StripTendsto; inline `logWindow_of_div_log`.
```lean
theorem strip_tendsto (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) :
    TendstoLocallyUniformlyOn (fun k => (levels k).F) (T.L) atTop {s : ℂ | 1 / 2 < s.re}
```
Strip levels with c_k = 6, q_k → ∞ and N_k/(√q_k log q_k) → ∞: F_k → L locally uniformly on Re s > 1/2.

### Level 5

**N18 `RH.Brandt.exists_level_full`** [`RH.BrandtTower.exists_level_full`] — LevelFull:300-329 · 25 lines, item O0.8, cross-file ·
edges: N16, Def_Brandt_*, Def_Level.
```lean
theorem exists_level_full (hH : 0 < B.H) (P : Fin B.H → ℂ) (hP : B.ip (photon B.H) P = 0)
    (hmass : (B.ip P P).re = 6) :
    ∃ L : Bridge.CMWindow.Level, L.coeff 0 = 0 ∧ ∀ n, 0 < n → L.coeff n = B.ip P (B.T n *ᵥ P)
```
For H > 0 and P photon-orthogonal with Re⟨P,P⟩ = 6, there is a spectral level L (finitely many weights ≥ 0 summing to 6,
eigenvalues with λ_f(1) = 1 and |λ_f(n)| ≤ d(n)√n) with coefficients S(0) = 0 and S(n) = ⟨P, T(n)P⟩ for n ≥ 1.

**N19 `RH.Strip.strip_zeros_light_up`** [`RH.strip_zeros_light_up`] — ForwardZeros:73-125 · 44 lines, item O5.2 · edges: N5, N17,
N8, N7, Def_Strip_*; inline the private `isOpen_re_pos`.
```lean
theorem strip_zeros_light_up (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop)
    {ρ : ℂ} (hρ : 1 / 2 < ρ.re) (hLρ : T.L ρ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ k in atTop, ∃ z, dist z ρ < ε ∧ (levels k).F z = 0
```
If L(2) ≠ 0, the levels are as in N17, and L(ρ) = 0 with Re ρ > 1/2, then for every ε > 0 infinitely many F_k have a zero
within ε of ρ.

### Level 6

**N20 `RH.Brandt.exists_stripLevel_principal`** [`RH.exists_stripLevel_principal`] — StripRow:87-129 · 36 lines, item O2.3 ·
edges: N18, N9, Def_Brandt_*, Def_Level, Def_Strip_*, Def_Target, Def_Theta.
```lean
theorem exists_stripLevel_principal (F : RowFamily B T.toTarget) (Dl : DualRow F) (hH : 0 < B.H)
    (hP : B.ip (photon B.H) (F.rowVec F.principal) = 0)
    (hmass : F.cuspMass F.principal = 6) (hc : F.c = 6) (hN : 0 < F.N) :
    ∃ L : StripLevel T, L.c = 6 ∧ L.N = F.N ∧ L.q = Dl.q ∧ L.D = Dl.D F.principal ∧
      ∀ n, L.coeff n = F.coeff F.principal n
```
For a Brandt tower B, a strip target T, a row family F of B whose principal row has target T, and a Fricke dual Dl of F,
with H > 0, the principal row vector photon-orthogonal, cusp mass 6, c = 6 and N > 0: some strip level L of T has c = 6,
window N, level Dl.q, duals equal to Dl's principal-row duals, and coefficients ⟨P, T(n)P⟩ for every n.

**N21 `RH.Strip.strip_zeroFree_iff_at`** [`RH.strip_zeroFree_iff_at`] — ForwardZeros:186-194 · 1-line wrapper carrying the 40-line
`strip_zeroFree_iff_aux` (identical statement) · edges: N17, N19, N7, Def_Strip_*; inline `strip_zeroFree_iff_aux`, private
`L_continuousOn`.
```lean
theorem strip_zeroFree_iff_at (hL2 : T.L 2 ≠ 0) (levels : ℕ → StripLevel T) (hc : ∀ k, (levels k).c = 6)
    (hq : Tendsto (fun k => (levels k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop) {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    (∀ s : ℂ, θ < s.re → T.L s ≠ 0) ↔
      ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0
```
With L(2) ≠ 0, levels as in N17 and θ ≥ 1/2: L has no zero on Re s > θ iff every compact K ⊆ {Re s > θ} is free of zeros
of F_k for all large k.

### Level 7

**N22 `RH.Brandt.brandt_rows_zeroFree_iff`** [`RH.brandt_rows_zeroFree_iff`] — StripRow:131-157 · the endpoint · edges: N20, N21,
Def_Brandt_*, Def_Level, Def_Strip_*.
```lean
theorem brandt_rows_zeroFree_iff (hL2 : T.L 2 ≠ 0) {pk : ℕ → ℕ} (Bk : ∀ k, BrandtTower (pk k))
    (Fk : ∀ k, RowFamily (Bk k) T.toTarget) (Dk : ∀ k, DualRow (Fk k)) (hH : ∀ k, 0 < (Bk k).H)
    (hP : ∀ k, (Bk k).ip (photon (Bk k).H) ((Fk k).rowVec (Fk k).principal) = 0)
    (hmass : ∀ k, (Fk k).cuspMass (Fk k).principal = 6) (hc : ∀ k, (Fk k).c = 6) (hN : ∀ k, 0 < (Fk k).N)
    (hq : Tendsto (fun k => (Dk k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((Fk k).N : ℝ) / (Real.sqrt (Dk k).q * Real.log (Dk k).q)) atTop atTop)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    ∃ levels : ℕ → StripLevel T,
      (∀ k, (levels k).c = 6 ∧ (levels k).N = (Fk k).N ∧ (levels k).q = (Dk k).q ∧
        ∀ n, (levels k).coeff n = (Fk k).coeff (Fk k).principal n) ∧
      ((∀ s : ℂ, θ < s.re → T.L s ≠ 0) ↔
        ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0)
```
Let T be a strip target (an abstract L-function from a strong functional-equation pair) with L(2) ≠ 0. For each k take a
Brandt tower B_k at level p_k with H_k > 0, a row family F_k whose principal row has target T, and a Fricke dual D_k of
level q_k; assume each principal row vector is photon-orthogonal with cusp mass 6, c_k = 6, N_k > 0, q_k → ∞ and
N_k/(√q_k log q_k) → ∞. For θ ≥ 1/2 there are strip levels L_k of T with c = 6, window N_k, level q_k and coefficients
⟨P_k, T_k(n)P_k⟩, such that L has no zero on Re s > θ iff every compact K ⊆ {Re s > θ} is free of zeros of F_k for all
large k. **For the read-back:** the exported equalities do not include `(levels k).D = (Dk k).D (Fk k).principal`, though
N20 proves it; the duals are pinned only implicitly through the `fricke` field.

## 4. Open inputs (no leaf proposed; all are fields of structures never constructed, or hypotheses of N22)

- `BrandtTower.ramanujan` (classical: weight-2 Ramanujan at the primes, Eichler–Shimura + Deligne):
  `ramanujan : ∀ ℓ, ℓ.Prime → Nat.Coprime ℓ p → ∀ w : Fin H → ℂ, eip weight (photon H) w = 0 → ‖eip weight w (T ℓ *ᵥ w)‖ ≤ 2 * Real.sqrt ℓ * (eip weight w w).re`
- the other `BrandtTower` fields (Brandt-matrix structure): `T_one`, `T_star`, `T_mul`, `T_rec`, `weight_pos`, `eichler`,
  `photon_eigen`, `level_prime`, `T_level_sq`, `T_level_mul`, `photon_level` (`T_level_comm` unused on this route).
- `Level.deligne` is not an input here: `exists_level_full` proves it from `ramanujan`.
- `RowFamily.window` (Deuring/Gross; measured exactly in Sage, not proved):
  `window : ∀ r n, n < N → B.ip (rowVec r) (B.T n *ᵥ rowVec r) = c * (rowChar r).a n`
  (`orth`, `photon_free` unused on this route).
- `DualRow.fricke`, `dual_window`, `dual_bound` (Fricke/Atkin–Lehner; measured, not proved):
  `fricke : ∀ r (y : ℝ), 0 < y → Theta.theta (fun n => B.ip (F.rowVec r) (B.T n *ᵥ F.rowVec r)) q (1 / y) = -((y : ℂ) ^ 2) * Theta.theta (D r) q y`
  `dual_window : ∀ r n, n < F.N → D r n = 0` · `dual_bound : ∀ r n, ‖D r n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)`
- `StripTarget` fields (Hecke theory for η; nothing constructs one): `strong : IsStrongFEPair pair`,
  `theta_eq : ∀ τ : ℝ, 0 < τ → HasSum (fun n : ℕ => a n * ((Real.exp (-π * n * τ) : ℝ) : ℂ)) ((6 : ℂ)⁻¹ * pair.f τ)`,
  `L_eq : ∀ s : ℂ, 0 < s.re → L s = (π : ℂ) ^ s * (Complex.Gamma s)⁻¹ * pair.Λ s / 6`
- endpoint hypotheses: `hL2` (holds classically, Euler product at 2); `hP`, `hmass`, `hc`, `hN` (data conditions; `hP` is an
  extra hypothesis versus the OpenAI-side original, as the source notes); `hq`, `hNlog` (growth of the family).
- the RH-strength item is the right-hand side of the iff; not a Prop anywhere.

## 5. Forbidden constructs, non-ASCII, pipeline traps

- None of the 12 unit modules uses `axiom`, `native_decide`, `unsafe`, `partial def`, `#eval`, `extern`, `implemented_by`,
  `set_option` or `maxHeartbeats` (the only `maxHeartbeats` in the tree is `KreinLanger.lean:253`, outside the unit).
- Every module ends in `#print axioms` lines (dropped by generation) and uses `import Mathlib` (replaced by targeted imports).
- One non-ASCII declaration name: `CMWindow.Level.ι` (Level.lean:20) → `iota`; use sites Level.lean:20-21, LevelFull:308.
- Non-ASCII binders in statements (`θ`, `ρ`, `ε`, `ℓ`, `z₁`, `τ₀` and their h-names) are alpha-equivalent; the platform rule
  covers names only. ▸ Tom decides whether statement text is ASCII-only here.
- **Graph misses, must be inlined by text:** `BrandtTower.toE_apply` (362), `fromE_apply` (364-365), `ip_def` (89-90) are
  rfl lemmas cited only inside `simp only [...]`, absent from `valueDeps`. Consumers: N2, N3, N4, N10, N12, N16. Stage 2
  `ref` facts should catch them; the generator asserts it.
- Stale text, not code: `BrandtTower.lean:32` and `:542` speak of a named sorry `cusp_bound_zero_index`; no such
  declaration exists, `cusp_bound_all` is proved with `0 < n`. Drop with the docstrings.
- Drift: ~20 Mathlib names spot-checked at 0df444a, all present; the rest is a Gate B matter.

## 6. Judgement calls (Tom may flip any)

- Promoted against the ≤10-line rule: N17 (9 lines; ≥2 consumers, cross-file, the theorem §7.9 names), N21 (1 line + 40-line aux).
- Promoted on cross-file/≥2-consumer signals only: N1, N2, N3, N7.
- Inlined despite docstrings: `theta_bound` (23), `mellin_theta_a` (24), `eigen_all_full` (12), `tail_mellin` (23),
  `norm_integral_Ioc_theta_a_le` (23), `logWindow_of_div_log` (24), `strip_zeroFree_iff_aux` (40). The planner did not
  count docstrings as a promotion signal (≈85% of declarations carry one).
- Naming: cluster namespaces `RH.Brandt`, `RH.Strip`, `RH.Hurwitz` (proposed above) or the planner's flat `RH.*`; either
  way Stage 2 ref rewrites at the dot-notation use sites (`T.a_zero` StripRow:110, `B.exists_level_full` StripRow:101,
  `T.L_differentiableOn` ForwardZeros:47,114, `(levels k).F_differentiableOn` ForwardZeros:104,
  `B.exists_cusp_spectral_data_full` LevelFull:306, `B.cusp_norm_bound` LevelFull:76, `B.cusp_bound_full` LevelFull:270,
  `B.eigen_all` LevelFull:191, `B.prime_pow_norm_bound` BrandtTower:501, `B.ip_mulVec_left` BrandtTower:408).
- Largest assembled solutions: ~150–190 lines (N16, N10, N11, N13, N8, N15).

## 7. Left in intake (53 declarations)

Window.lean (6, not reached); Hurwitz.lean (4: `hurwitz_ne_zero`, `ne_zero_of_zeroFree_limit`, `ne_zero_of_locally_zeroFree_limit`,
`riemannHypothesis_of_zeroFree_limit`, the only forcing statement ending at `RiemannHypothesis`, which no `StripTarget` can
feed); BrandtTower.lean (20: the `ip_*` algebra, `mass_pos`, `ip_mulVec_split`, `pairing_bound_prime`, `cusp_bound_all_pos`,
`cusp_bound_all`, `pairing_bound`); BrandtProbe.lean (11: the inverse-probe material, `RowSieve`, `ProbeClauses`, …);
LevelFull.lean (2); Spectral.lean (2, superseded by `_full`); Theta.lean (4); StripLevel.lean (1: `F_eq_LSeries`);
ForwardZeros.lean (3: private `L_continuousAt`, `strip_limit_of_zeros`, `strip_zeroFree_iff`).

## 8. Order, files, gates

Processing order: Def bundles (Target, Theta, Level; Brandt_*; RowFamily, DualRow, Strip_*; StripTendsto) → N1–N9 → N10, N11
→ N12, N13 → N14, N15 → N16, N17 → N18, N19 → N20, N21 → N22. One `replan/brandt-forward` branch for all statements and
bundles (Gate A, one blind read-back covering them), then one `node/` branch per N (Gate B).
Files that move `raw/ → processed/` after the unit: `StripRow.lean`, `StripTendsto.lean`, `Target.lean`, `Level.lean`.
The other eight unit files stay (their leftovers are live or must be recorded as `dropped`); `Window.lean` untouched.

## 9. Count

22 nodes, all tier Theorem · 0 leaves · 7 Def bundles (▸ 11 after the per-concept split; 31 definitions and structures,
2 instances, 0 Def-embedded theorems) · 75 inlined helpers (incl. the three graph misses) · 53 declarations left in intake.
