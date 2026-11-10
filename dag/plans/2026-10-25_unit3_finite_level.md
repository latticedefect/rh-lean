> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Unit 3 — the finite-level theorems of the brandt_bridge tree: planning document

**Gate A draft; nothing frozen until Tom confirms and the blind read-back is done.**

Date 2026-10-25 · Source `intake/raw/brandt_bridge/BrandtBridge/` (byte-identical to `new-physics/brandt_bridge` at HEAD
406163015, Lean v4.34.1, Mathlib d13f23b7, Mathlib-only). Files that already existed at 677706748 are cited at that commit
(ArgumentPrinciple, DualConductor, PontryaginPencil, WeilWindow, WeilParity, Theta, StripLevel, BrandtTower, Window: the
diff 677706748..406163015 only adds files); files added in 406163015 are cited there (LevelExplicitEdges, LevelExplicit,
LeftEdge, LevelLogDeriv, PencilGaps, KreinLanger, LocalWeil, TowerEvolution, FreeItems). Target pin Lean v4.33.1 /
Mathlib 0df444a. Stage 1 graph: `unit2/decl_graph.jsonl` (913 declarations, all 32 modules; it covers every unit-3 module,
nothing had to be read around it). Planner: Claude Opus, read-only; every axiom line below was printed by Lean on the built
source tree; every drift claim was checked by compiling `#check` against the pinned Mathlib oleans (read-only, outside the
repository). Every Lean statement is quoted from the source, binders and conclusion unchanged; only names are proposals
(prefix `BrandtBridge.Bridge.` / `BrandtBridge.` → `RH.`, id = name with dots → underscores, two renames in §5). The prose
readings are the planner's and are not machine-checked. Where the plan had to guess, it says so (§6, §9).

## 0. The decision, and what the unit delivers

**Scope, as decided by the planner session.** The finite-level theorems of the brandt_bridge tree that stand on standard
axioms and are reusable: (a) the argument principle on a rectangle for an entire function (`ArgumentPrinciple.lean`);
(b) the level's finite-height explicit formula (`LevelExplicitEdges`, `LevelExplicit` (the window form equals the zero
sum), `LeftEdge`, `LevelLogDeriv`); (c) the dual conductor (`DualConductor`, `F_eq_conductor_form`: the level's conductor
is q/N₀); (d) the Brandt positivity layer (`PontryaginPencil`, `PencilGaps`, `KreinLanger`, `LocalWeil`: pole-paid
positivity, the Hecke relation at ℓ ∤ p, the orbit Gram with at most one negative eigenvalue), with `WeilWindow`,
`WeilParity`, `TowerEvolution` only as far as these statements need their definitions. Out of scope by Tom's ruling of
2026-10-25 and `dag/plans/2026-10-25_kappa_to_rh_assessment.md` (branch `plan/unit4-zeta-spine`): the κ-certificate layer
(`VisibleZeros`, `PhotonLevelExplicit`, `KappaRH`, OpenAI tree only), anything concluding `RiemannHypothesis` or ζ ≠ 0, and
`FrickeParityGram` (a definition marked untested). The unit-3 row of `LIVE_PROOF.md` §0.2 (endpoint `visible_on_line_of_κ`,
sources incl. VisibleZeros/PhotonLevelExplicit) predates the ruling and no longer describes this unit; this plan does not
edit it.

**What the Lean gives.**
- **A separate component, no open leaf.** None of the 126 proposed nodes mentions `riemannZeta`, `RiemannHypothesis` or
  `RH.zeta_ne_zero_of_half_lt_re`; none is used by the root's chain. The unit hangs *below unit 2*: its edges go into five
  sealed unit-2 nodes (`cusp_norm_bound`, `ip_mulVec_left`, `ip_eq_inner`, `StripLevel.F_differentiableOn`,
  `StripTarget.a_zero`) and five unit-2b helper statements (`ip_def`, `ip_smul_left`, `ip_self_re_eq`,
  `ip_photon_mulVec_cusp`, `CMWindow.Level.norm_coeff_le`). Merged, it enlarges the second (L(η)/Brandt) component of the DAG;
  `FinalCheck` and the root are unaffected either way. Every input is a field of a structure that is never constructed
  (`StripLevel`, `Level`, `BrandtTower`) or an explicit hypothesis of a node (§4); nothing becomes a leaf.
- **Axioms, printed:** `#print axioms` on the built source tree for all 321 non-auxiliary declarations of the twelve unit
  modules plus the out-of-module declarations promoted to nodes (FreeItems, Theta, StripLevel, BrandtTower) and two Window
  helpers: **321 × `[propext, Classical.choice, Quot.sound]`, zero `sorryAx`**, nothing else. `#print axioms` is transitive,
  so every inlined helper is covered by its consumer's line; all 126 nodes are among the 321. No declaration in scope is excluded for
  `sorryAx`.
- **126 nodes, all tier Theorem:** 72 primary nodes (endpoints and named results) and 54 helper nodes forced by the unit-2b
  rule (a lemma inlined in two or more solutions becomes a node; computed to a fixed point on the Stage 1 graph, §6 J1).
- **ForMathlib candidates** (no reference to towers, levels or targets): the whole argument-principle cluster
  (N2 `rectIntegral_inv_sub`, N72 `rectIntegral_mul_inv_sub` (Cauchy's formula on a rectangle), N84
  `rectIntegral_mul_logDeriv_of_factor`, N47 `finite_zeros_of_isCompact`, N1 `exists_factor_of_finite_divisor`, N71
  `finite_zeros_rect`, N94 `rectIntegral_mul_logDeriv_entire`, N100 `two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire`,
  with the API helpers N15–N22, N58, N59 and the `Rect` bundle; Mathlib has Cauchy–Goursat on rectangles but no residue
  theorem or argument principle there); the Dirichlet-series pair N52 `logDeriv_LSeries_eq_neg_vonMangoldtOf`
  (log-derivative of an L-series is minus the series of Λ_a = (a·log) ⋆ a⁻¹) and N14 `vonMangoldtOf_window` (Λ_a is local
  below a window), with N35, N64, N34; and the linear algebra N5 `le_one_negEigen_of_noNegPlane`, N48 `card_negEigen_le_one`
  (a Hermitian matrix whose form has no negative-definite plane has at most one negative eigenvalue) and N4 `gram_noNegPlane`
  (Gram forms inherit "no negative plane"). Possibly also the Mellin-tail helpers N43, N46.

**Options for Tom.** (a) Take the unit as planned, 126 nodes, in three Gate-A waves forced by J2 (§8). (b) Take the
argument-principle cluster now (18 nodes, levels 0–5 of §3, no dependency on unit 2 or 2b, and the two prerequisites P1 =
N71, P2 = N100 that unit 4's plan names), and the rest after J1/J2/J3 are decided. (c) Take (b) plus cluster (d) (the Brandt
positivity layer, 46 nodes, which needs only unit 2b's merge and none of the J2 bundles). The planner recommends (c): it
delivers every ForMathlib candidate and the whole positivity layer with only two policy questions open (J1, and the
Thm → Thm statement import of N94/N100, which is part of J2), and leaves the explicit-formula cluster, which carries all
five Def → Thm imports, for after J2.

## 1. The unit in one picture

```
(a) argument principle (ForMathlib)
N100 two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire      (2πi)⁻¹∮ h·f′/f = Σ_ρ ord_ρ f · h(ρ)        [unit 4: P2]
 └─ N94 rectIntegral_mul_logDeriv_entire
     ├─ N84 rectIntegral_mul_logDeriv_of_factor            factorised form
     │   └─ N72 rectIntegral_mul_inv_sub  ── N2 rectIntegral_inv_sub        Cauchy's formula; ∮ 1/(s−ρ) = 2πi
     ├─ N1  exists_factor_of_finite_divisor                f = ∏(s−u)^{ord}·g, g zero-free     (drift: §5)
     └─ N71 finite_zeros_rect ── N47 finite_zeros_of_isCompact                                          [unit 4: P1]

(b) the level's finite-height explicit formula        Λ = completed(S, D, q), the level's completed function
N126 exists_level_explicit_formula                    for a ≤ A_L, b > 9/2: ∃T∈[T₀,T₀+1], 2πi Σ ord·h(ρ) = four edges
 ├─ N124 level_explicit_formula_edges_unconditional
 │   ├─ N117 level_explicit_formula_edges
 │   │   ├─ N112 level_explicit_formula ── N94, N85 Λ entire, N101 Λ ≢ 0          (statement via ZerosIn: J2)
 │   │   ├─ N102 boundary_zero_free ── N96 Λ ≠ 0 on Re s ≥ 7/2 ── N53 |ΣS(n)n^{-s} − 6| < 6
 │   │   ├─ N114 logDeriv_Lam_right ── N104 F′/F = −ΣΛ_a n^{-s} ── N97, N52, N75
 │   │   └─ N87 logDeriv_Lam_left_swap ── N7 completed_swap
 │   └─ N119 hleft_of_le ── N110 exists_A_le ── N86 R → 0, N88 dual series, N76 dual factor
 └─ N111 exists_rect_boundary_zero_free
N123 level_explicit_formula_edges_conductor ── N113 logDeriv_Lam_left ── N106 logDeriv_F_conductor, N95
N116 Qlevel_eq_zero_sum ── N121 (zeros on Re = 1) ── N125 Qlevel_self_re_nonneg;   N120 Qlevel_edges
N105 logDeriv_F_eq_vonMangoldt_window ── N14;   N103 logDeriv_F_add_eta_eq;   N89 logDeriv_LSeries_dual

(c) the dual conductor
N95 F_eq_conductor_form   F(s) = −(D(N₀)/cN₀)·((q/N₀)/4π²)^{1−s}·Γ(2−s)/Γ(s)·(1+R(2−s))  ── N88, N76, N63

(d) the Brandt positivity layer                     pen ℓ u v = 4ℓ⟨u,v⟩ − ⟨T(ℓ)u, T(ℓ)v⟩, ℓ prime, ℓ ∤ p
N78 pen_add_photon_nonneg (pole-paid)  ── N6 pen ≥ 0 on the cusp hyperplane (Deligne via sealed cusp_norm_bound), N50
N109 orbitGram_card_negEigen_le_one ── N98 pencilGram_card_negEigen_le_one ── N92 ── N48, N73 ── N49 pen_noNegPlane, N4
N90 orbitGram_posSemidef_of_photonFree;   N91 pen_orbit_eq ── N77 T_pow_mul_T_pow (Hecke relation at ℓ ∤ p)
N57 pen_frickeOdd_nonneg;   N74 pen_photon_neg;   N13 cusp_hecke_contraction
KreinLanger: N54 ham_cusp_bounds (mass gap), N55, N56, N8 T_comm_prime, N11/N10 kernel stationarity,
             N107 kernel κ ≤ 1, N12 Eichler kernel ⪰ 0, N108 pencil realisation ⇒ κ ≤ 1, N9 Eichler realisation ⇒ ⪰ 0
```
Definitions below everything: reused unit-2 bundles (Target, Theta, CMWindow_Level, CMStrip_StripTarget,
CMStrip_StripLevel, BrandtTower_{Tower,Metric,Euclid}) and the 18 new bundles of §2.

## 2. Definitions: 18 new bundles (one per concept); 8 reused

**Reused, never restated:** `Def_RH_Target`, `Def_RH_Theta` (`theta`, `completed`), `Def_RH_CMWindow_Level` (`Level`,
`coeff`), `Def_RH_CMStrip_StripTarget`, `Def_RH_CMStrip_StripLevel` (`LevelOf`, `StripLevel`, `F`),
`Def_RH_BrandtTower_Tower` (`eip`, `photon`, `BrandtTower`), `Def_RH_BrandtTower_Metric` (`ip`, `mass`, `photonCoeff`,
`cusp`, …), `Def_RH_BrandtTower_Euclid` (`toE`, …). Not needed: `BrandtProbe_RowFamily`/`DualRow` (the only users,
`pen_row_nonneg`/`pen_row_hecke_nonneg`, stay in intake, §7), `CMStrip_StripTendsto`.

| new bundle | contents (source lines) | namespace | notes |
|---|---|---|---|
| `Def_RH_ArgumentPrinciple_Rect` | `rectIntegral`, `rect`, `openRect`, `bdry` (ArgumentPrinciple:48-62) | `RH.ArgumentPrinciple` | = unit 4's D5 (shared; whichever unit runs first creates it) |
| `Def_RH_CMStrip_Window` | `llc`, `urc` (LevelExplicit:63-67), the rfl simp lemmas `llc_re`, `llc_im`, `urc_re`, `urc_im` (69-72), `reflectFn` (232-233) | `RH.CMStrip.StripLevel` | = unit 4's D6 (shared). The four simp lemmas are cited by 4 nodes each inside `simp only`; they live here, not as nodes |
| `Def_RH_CMStrip_Lam` | `abbrev Lam` (LevelExplicitEdges:113-114), `hEdge` (356-358) | `RH.CMStrip.StripLevel` | |
| `Def_RH_CMStrip_Qlevel` | `hPair` (LevelExplicit:241-245), `Qlevel` (266-285) | `RH.CMStrip.StripLevel` | imports Rect, Window, Lam |
| `Def_RH_CMStrip_DualTail` | `R` (DualConductor:121-123), `Rmaj` (LeftEdge:74-76) | `RH.CMStrip`, `RH.CMStrip.StripLevel` | `Rmaj` appears in no node statement (only inside N86's inline helpers); it could instead be a solution-local def (unit 4's J3) |
| `Def_RH_WeilWindow_VonMangoldt` | `logC`, `vonMangoldtOf` (WeilWindow:39-43) | `RH.WeilWindow` | the rest of WeilWindow (primeTermOf, weilOf, WindowPositive, …) is not needed |
| `Def_RH_WeilWindow_EtaCoeff` | `etaCoeff` (WeilWindow:94-95) | `RH.WeilWindow` | **J2:** body cites the sealed `RH.CMStrip.StripTarget.a_zero` |
| `Def_RH_CMStrip_LevelArith` | `levelArith` (LevelLogDeriv:103-104), `@[simp] levelArith_apply` (106, rfl) | `RH.CMStrip.StripLevel` | **J2:** body cites N41 `Theta.ThetaAux.a_zero` and the 2b node `CMWindow.Level.norm_coeff_le` |
| `Def_RH_CMStrip_LevelInv` | `levelInv` (LevelLogDeriv:113-115) | `RH.CMStrip.StripLevel` | **J2:** body cites N80 `levelArith_one_ne` (which itself needs LevelArith, hence a separate bundle) |
| `Def_RH_CMStrip_ZerosIn` | `zerosIn` (LevelExplicit:74-76) | `RH.CMStrip.StripLevel` | **J2:** body cites N71 `finite_zeros_rect`, N85 `Lam_differentiable`, N101 `Lam_not_identically_zero` |
| `Def_RH_CMStrip_Aleft` | `Aleft` (LeftEdge:214-215) | `RH.CMStrip.StripLevel` | **J2:** body is `Classical.choose (exists_A_le L)`, cites N110 |
| `Def_RH_BrandtTower_Pencil` | `pen` (PontryaginPencil:42-44) | `RH.BrandtTower` | |
| `Def_RH_BrandtTower_NegPlaneG` | `NegPlaneG` (PontryaginPencil:150-152) | `RH.BrandtTower` | = unit 4's D7 (shared). Generic (any ℂ-module) though in namespace `BrandtTower` (unit 4 J5) |
| `Def_RH_BrandtTower_NegPlane` | `NegPlane`, `NoNegPlane` (154-159) | `RH.BrandtTower` | Brandt-module versions |
| `Def_RH_BrandtTower_GramForm` | `gramForm` (188-191), `matForm` (244-246) | `RH.BrandtTower` | generic linear algebra |
| `Def_RH_KreinLanger_Ham` | `ham` (KreinLanger:72-73) | `RH.KreinLanger` | |
| `Def_RH_KreinLanger_Kernel` | `kernelMat`, `kernelMatIp` (382-390) | `RH.KreinLanger` | section variable `{m : ℕ}` |
| `Def_RH_KreinLanger_Realisation` | `EichlerRealisation`, `PencilRealisation` (439-445) | `RH.KreinLanger` | |

31 definitions/abbrevs, 5 rfl simp lemmas, 0 instances. Five bundles (EtaCoeff, LevelArith, LevelInv, ZerosIn, Aleft) have
bodies that cite theorems: the same question as unit 4's J2, here five times (§6 J2). The statements of 22 nodes use them.

## 3. The nodes, in processing order (all tier Theorem)

**Section context the statements are quoted in** (the stubs keep it, as unit 2's did):
- ArgumentPrinciple: `open Complex Set Filter Topology MeasureTheory intervalIntegral`, `open scoped Interval Real`;
  section `linear`: `variable {z w : ℂ}` (N20, N58, N59).
- DualConductor, LevelLogDeriv: namespace `CMStrip`, `open CMWindow Theta` (+ `WeilWindow` in LevelLogDeriv),
  `open scoped Real`, `variable {T : StripTarget}`; namespace `StripLevel`: `variable (L : StripLevel T)`.
  `CMWindow.Level.coeff_one` (N36) is in namespace `CMWindow.Level`.
- LevelExplicitEdges, LevelExplicit, LeftEdge: namespace `CMStrip`, `variable {Tg : StripTarget}` (the name `T` is the
  box height), namespace `StripLevel`, `variable (L : StripLevel Tg)`; `CMWindow.Level.LSeries_ne_zero` (N53) has
  `variable (L : Level)`. LeftEdge section `RBound`: `variable {N₀ : ℕ} (hN₀ : L.D N₀ ≠ 0)` with `include hN₀ in` before
  N86 and N79, so `hN₀` is an explicit hypothesis of both although it is not in the quoted signature.
- FreeItems (N106): namespace `FreeItems`, `open Bridge.CMStrip Bridge.CMWindow Theta`, `variable {T : StripTarget}`.
- Theta (N41–N46, N68–N70, N82, N83): namespace `Theta.ThetaAux`, `open Filter Topology MeasureTheory Complex Set`,
  `open scoped Real`. StripLevel (N93): namespace `CMStrip.StripLevel`, `variable {T : StripTarget} (L : StripLevel T)`.
- PontryaginPencil, BrandtTower (ip helpers): namespace `BrandtTower`, `variable {p : ℕ} (B : BrandtTower p)`.
- PencilGaps, LocalWeil, KreinLanger: their namespaces, `variable {p : ℕ} (B : BrandtTower p)`; LocalWeil sections
  `Hecke`/`Orbit`: `variable {ℓ : ℕ}` (N38–N40, N67, N77); KreinLanger section `Kernel`: `variable {m : ℕ}` (N10–N12, N107).

**Notation in the prose.** S = L.coeff (S(n) = Σ_f w_f λ_f(n)), D the duals, q the level, c the normalising constant,
N the window; Λ = L.Lam = completed(S, D, q); F = Λ/((√q/2π)^s Γ(s))/c; Λ_D = completed(D, S, q); ψ = Γ′/Γ;
R(w) = Σ_{n>N₀}(D(n)/D(N₀))(n/N₀)^{−w}; N₀ "the first nonzero dual index" means D(N₀) ≠ 0 and D(n) = 0 for n < N₀;
Λ_a = vonMangoldtOf a a′ = (a·log) ⋆ a′; A_L = Aleft L; ⟨·,·⟩ the Eichler product Σ conj(u_i)v_i/w_i, 𝟙 the photon,
"photon-orthogonal" ⟨𝟙, w⟩ = 0; pen ℓ u v = 4ℓ⟨u,v⟩ − ⟨T(ℓ)u, T(ℓ)v⟩; ham ℓ = (ℓ+1)·1 − T(ℓ).

**Entry format.** `N<k> name` (helper) — source file:lines @ commit · edges (Nk = unit-3 nodes; `(sealed)` = tagged
`sealed/`; `(2b)` = statement on `replan/unit2-helpers`, not yet sealed) · inline (single-use helpers carried in that
node's solution; other-module helpers with their location) · bundles (★ = new in §2; the rest are reused unit-2 bundles,
written without `Def_RH_`) · forbidden (scan of the node's span and its inline spans for `sorry`, `axiom`,
`native_decide`, `unsafe`, `extern`, `implemented_by`, `partial`, `#eval`, `maxHeartbeats`, `set_option`).

### Level 0

**N1 `RH.ArgumentPrinciple.exists_factor_of_finite_divisor`** — ArgumentPrinciple:382-422 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
theorem exists_factor_of_finite_divisor {V : Set ℂ} {f : ℂ → ℂ} (hV : IsOpen V)
    (hf : AnalyticOnNhd ℂ f V) (hord : ∀ u ∈ V, analyticOrderAt f u ≠ ⊤)
    (hfin : (MeromorphicOn.divisor f V).support.Finite) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g V ∧ (∀ u ∈ V, g u ≠ 0) ∧
      ∀ x ∈ V, f =ᶠ[𝓝 x]
        fun s => (∏ u ∈ hfin.toFinset, (s - u) ^ analyticOrderNatAt f u) * g s
```
Let f be analytic on an open set V, of finite order at every point of V, with finitely many zeros in V (finite divisor support). Then there is g analytic and zero-free on V with f = (∏_{u∈Z} (s − u)^{ord_u f})·g near every point of V, Z the support of the divisor.

**N2 `RH.ArgumentPrinciple.rectIntegral_inv_sub`** — ArgumentPrinciple:181-222 @ 677706748 · edges: none · inline: integral_mul_inv_affine, log_neg_sub_log_of_im_neg, log_sub_log_neg_of_im_pos · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
theorem rectIntegral_inv_sub {z w ρ : ℂ} (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im) :
    rectIntegral (fun s => (s - ρ)⁻¹) z w = 2 * π * I
```
For ρ strictly inside the rectangle with lower-left corner z and upper-right corner w, the boundary integral (Mathlib's four-edge expression, counter-clockwise) of 1/(s − ρ) is 2πi.

**N3 `RH.BrandtTower.T_photon`** — PontryaginPencil:117-126 @ 677706748 · edges: none · inline: none · bundles: BrandtTower_Tower · forbidden: none
```lean
theorem T_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    B.T ℓ *ᵥ photon B.H = ((ℓ : ℂ) + 1) • photon B.H
```
For a prime ℓ not dividing p: T(ℓ)𝟙 = (ℓ + 1)𝟙.

**N4 `RH.BrandtTower.gram_noNegPlane`** — PontryaginPencil:199-225 @ 677706748 · edges: none · inline: gram_comb · bundles: ★BrandtTower_GramForm, ★BrandtTower_NegPlaneG · forbidden: none
```lean
theorem gram_noNegPlane {V : Type*} [AddCommGroup V] [Module ℂ V] (f : V → V → ℂ) (h0 : f 0 0 = 0)
    (hf : ∀ u v : V, ¬ NegPlaneG f u v) {m : ℕ} (vec : Fin m → V) :
    ∀ a b : Fin m → ℂ, ¬ NegPlaneG (gramForm f vec) a b
```
For any complex module V and any form f with f(0, 0) = 0 and no negative-definite plane, the Gram form (a, b) ↦ f(Σ a_i v_i, Σ b_i v_i) of any finite family (v_i) has no negative-definite plane either.

**N5 `RH.BrandtTower.le_one_negEigen_of_noNegPlane`** — PontryaginPencil:248-304 @ 677706748 · edges: none · inline: none · bundles: ★BrandtTower_GramForm, ★BrandtTower_NegPlaneG · forbidden: none
```lean
theorem le_one_negEigen_of_noNegPlane {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.IsHermitian)
    (h : ∀ u v : Fin m → ℂ, ¬ NegPlaneG (matForm M) u v) :
    ∀ i j, i ≠ j → ¬ (hM.eigenvalues i < 0 ∧ hM.eigenvalues j < 0)
```
If the sesquilinear form a, b ↦ star a ⬝ (M b) of a Hermitian matrix M has no negative-definite plane, then no two distinct eigenvalues (as indexed by Mathlib's eigenvalues) are both negative.

**N6 `RH.BrandtTower.pen_cusp_nonneg`** — PontryaginPencil:97-113 @ 677706748 · edges: none; RH_BrandtTower_cusp_norm_bound (sealed), RH_BrandtTower_ip_self_re_eq (2b) · inline: pen_self_re_eq · bundles: BrandtTower_Euclid, BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_cusp_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) : 0 ≤ (B.pen ℓ w w).re
```
For a prime ℓ not dividing p and w photon-orthogonal (⟨𝟙, w⟩ = 0): Re pen ℓ w w ≥ 0, pen ℓ u v = 4ℓ⟨u, v⟩ − ⟨T(ℓ)u, T(ℓ)v⟩ (Deligne at ℓ through the sealed cusp_norm_bound).

**N7 `RH.CMStrip.completed_swap`** — DualConductor:63-66 @ 677706748 · edges: none · inline: completed_swap_gen · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta · forbidden: none
```lean
theorem completed_swap (L : StripLevel T) (s : ℂ) :
    completed L.coeff L.D L.q s = -completed L.D L.coeff L.q (2 - s)
```
For a strip level L (coefficients S = L.coeff, duals D, level q): completed(S, D, q)(s) = −completed(D, S, q)(2 − s), i.e. Λ_S(s) = −Λ_D(2 − s).

**N8 `RH.KreinLanger.T_comm_prime`** — KreinLanger:141-162 @ 406163015 · edges: none · inline: T_comm_self_pow · bundles: BrandtTower_Tower · forbidden: none
```lean
theorem T_comm_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    ∀ n : ℕ, 0 < n → Commute (B.T ℓ) (B.T n)
```
For ℓ prime not dividing p, T(ℓ) commutes with T(n) for every n > 0.

**N9 `RH.KreinLanger.eichlerRealisation_posSemidef`** — KreinLanger:470-480 @ 406163015 · edges: none; RH_BrandtTower_ip_eq_inner (sealed) · inline: none · bundles: BrandtTower_Euclid, BrandtTower_Metric, BrandtTower_Tower, ★KreinLanger_Realisation · forbidden: none
```lean
theorem eichlerRealisation_posSemidef (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) (hQ : EichlerRealisation B Q)
    {m : ℕ} (g : Fin m → (ℝ → ℝ)) :
    (Matrix.of fun i j => Q (g i) (g j) : Matrix (Fin m) (Fin m) ℂ).PosSemidef
```
If Q has an Eichler realisation (Q g h = ⟨v g, v h⟩), then (Q(g_i, g_j)) is positive semidefinite for every finite family.

**N10 `RH.KreinLanger.kernelMatIp_stationary`** — KreinLanger:423-433 @ 406163015 · edges: none · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★KreinLanger_Kernel · forbidden: none
```lean
theorem kernelMatIp_stationary (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ))
    (hiso : ∀ s u v, B.ip (U s u) (U s v) = B.ip u v)
    (hgrp : ∀ s s', U (s + s') = U s ∘ₗ U s') (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMatIp B U e₀ t i j = B.ip e₀ (U (t j - t i) e₀)
```
For U Eichler-isometric with the semigroup law: ⟨U(t_i)e₀, U(t_j)e₀⟩ = ⟨e₀, U(t_j − t_i)e₀⟩.

**N11 `RH.KreinLanger.kernelMat_stationary`** — KreinLanger:392-403 @ 406163015 · edges: none · inline: none · bundles: BrandtTower_Tower, ★KreinLanger_Kernel, ★BrandtTower_Pencil · forbidden: none
```lean
theorem kernelMat_stationary (ℓ : ℕ) (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ))
    (hiso : ∀ s u v, B.pen ℓ (U s u) (U s v) = B.pen ℓ u v)
    (hgrp : ∀ s s', U (s + s') = U s ∘ₗ U s') (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMat B ℓ U e₀ t i j = B.pen ℓ e₀ (U (t j - t i) e₀)
```
For U a pencil-isometric family of linear maps with U(s + s′) = U(s)∘U(s′): the pencil kernel matrix entry [U(t_i)e₀, U(t_j)e₀]_ℓ equals pen ℓ e₀ (U(t_j − t_i)e₀) (section variable {m : ℕ}).

**N12 `RH.KreinLanger.kernel_posSemidef`** — KreinLanger:413-421 @ 406163015 · edges: none; RH_BrandtTower_ip_eq_inner (sealed) · inline: none · bundles: BrandtTower_Euclid, BrandtTower_Metric, BrandtTower_Tower, ★KreinLanger_Kernel · forbidden: none
```lean
theorem kernel_posSemidef (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    (kernelMatIp B U e₀ t).PosSemidef
```
The Eichler kernel matrix (⟨U(t_i)e₀, U(t_j)e₀⟩) is positive semidefinite for any U, e₀, t.

**N13 `RH.PencilGaps.cusp_hecke_contraction`** — PencilGaps:343-358 @ 406163015 · edges: none; RH_BrandtTower_cusp_norm_bound (sealed) · inline: none · bundles: BrandtTower_Euclid, BrandtTower_Metric, BrandtTower_Tower · forbidden: none
```lean
theorem cusp_hecke_contraction (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ‖B.toE ((((2 * Real.sqrt ℓ)⁻¹ : ℝ) : ℂ) • (B.T ℓ *ᵥ w))‖ ≤ ‖B.toE w‖
```
For ℓ prime not dividing p and w photon-orthogonal, (2√ℓ)⁻¹·T(ℓ) does not increase the Eichler norm of w.

**N14 `RH.WeilWindow.vonMangoldtOf_window`** — WeilWindow:45-64 @ 677706748 · edges: none · inline: inverse_window [Window:24-73] · bundles: ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem vonMangoldtOf_window {a b a' b' : ArithmeticFunction ℂ} {c : ℂ} (hc : c ≠ 0)
    (ha : a * a' = 1) (hb : b * b' = 1) {N : ℕ} (hw : ∀ n, n < N → a n = c * b n) :
    ∀ n, n < N → vonMangoldtOf a a' n = vonMangoldtOf b b' n
```
Locality of von Mangoldt coefficients: if a ⋆ a′ = 1, b ⋆ b′ = 1, c ≠ 0 and a(n) = c·b(n) for all n < N, then Λ_a(n) = Λ_b(n) for all n < N.

**N15 `RH.ArgumentPrinciple.bot_mem_bdry`** (helper) — ArgumentPrinciple:64-67 @ 677706748 · edges: none · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma bot_mem_bdry {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) : (x + z.im * I : ℂ) ∈ bdry z w
```
A point x + i·z.im of the bottom edge (x between z.re and w.re) lies on the boundary.

**N16 `RH.ArgumentPrinciple.divisor_ne_zero_of_zero`** (helper) — ArgumentPrinciple:354-362 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma divisor_ne_zero_of_zero {V : Set ℂ} {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f V) {u : ℂ}
    (hu : u ∈ V) (hord : analyticOrderAt f u ≠ ⊤) (h0 : f u = 0) :
    MeromorphicOn.divisor f V u = analyticOrderNatAt f u ∧ analyticOrderNatAt f u ≠ 0
```
At a zero u ∈ V of finite order of a function analytic on V, the divisor of f on V at u is the natural-number order of f at u, and that order is nonzero.

**N17 `RH.ArgumentPrinciple.left_mem_bdry`** (helper) — ArgumentPrinciple:79-82 @ 677706748 · edges: none · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma left_mem_bdry {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) : (re z + y * I : ℂ) ∈ bdry z w
```
A point z.re + iy of the left edge lies on the boundary.

**N18 `RH.ArgumentPrinciple.openRect_eq`** (helper) — ArgumentPrinciple:282-284 @ 677706748 · edges: none · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma openRect_eq {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im) :
    openRect z w = Ioo z.re w.re ×ℂ Ioo z.im w.im
```
With z the lower-left corner (z.re ≤ w.re, z.im ≤ w.im) the open rectangle is (z.re, w.re) × (z.im, w.im).

**N19 `RH.ArgumentPrinciple.openRect_subset_rect`** (helper) — ArgumentPrinciple:227-228 @ 677706748 · edges: none · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma openRect_subset_rect (z w : ℂ) : openRect z w ⊆ rect z w
```
The open rectangle lies in the closed one.

**N20 `RH.ArgumentPrinciple.rectIntegral_const_mul`** (helper) — ArgumentPrinciple:119-121 @ 677706748 · edges: none · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma rectIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) :
    rectIntegral (fun s => c * f s) z w = c * rectIntegral f z w
```
The boundary integral commutes with multiplication by a constant.

**N21 `RH.ArgumentPrinciple.right_mem_bdry`** (helper) — ArgumentPrinciple:74-77 @ 677706748 · edges: none · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma right_mem_bdry {z w : ℂ} {y : ℝ} (hy : y ∈ [[z.im, w.im]]) : (re w + y * I : ℂ) ∈ bdry z w
```
A point w.re + iy of the right edge (y between z.im and w.im) lies on the boundary.

**N22 `RH.ArgumentPrinciple.top_mem_bdry`** (helper) — ArgumentPrinciple:69-72 @ 677706748 · edges: none · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma top_mem_bdry {z w : ℂ} {x : ℝ} (hx : x ∈ [[z.re, w.re]]) : (x + w.im * I : ℂ) ∈ bdry z w
```
A point x + i·w.im of the top edge lies on the boundary.

**N23 `RH.BrandtTower.ip_add_right`** (helper) — BrandtTower:92-93 @ 677706748 · edges: none · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower · forbidden: none
```lean
lemma ip_add_right (u v w : Fin B.H → ℂ) : B.ip u (v + w) = B.ip u v + B.ip u w
```
The Eichler inner product is additive in its second slot.

**N24 `RH.BrandtTower.ip_conj`** (helper) — BrandtTower:113-115 @ 677706748 · edges: none · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower · forbidden: none
```lean
lemma ip_conj (u v : Fin B.H → ℂ) : (starRingEnd ℂ) (B.ip u v) = B.ip v u
```
conj⟨u, v⟩ = ⟨v, u⟩.

**N25 `RH.BrandtTower.ip_photon_photon`** (helper) — BrandtTower:155-156 @ 677706748 · edges: none · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower · forbidden: none
```lean
lemma ip_photon_photon : B.ip (photon B.H) (photon B.H) = (B.mass : ℂ)
```
⟨𝟙, 𝟙⟩ = mass = Σ_i 1/w_i.

**N26 `RH.BrandtTower.ip_smul_right`** (helper) — BrandtTower:98-100 @ 677706748 · edges: none · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower · forbidden: none
```lean
lemma ip_smul_right (a : ℂ) (u v : Fin B.H → ℂ) : B.ip u (a • v) = a * B.ip u v
```
The Eichler inner product is linear in its second slot: ⟨u, a·v⟩ = a⟨u, v⟩.

**N27 `RH.BrandtTower.ip_sub_right`** (helper) — BrandtTower:95-96 @ 677706748 · edges: none · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower · forbidden: none
```lean
lemma ip_sub_right (u v w : Fin B.H → ℂ) : B.ip u (v - w) = B.ip u v - B.ip u w
```
The Eichler inner product is subtractive in its second slot.

**N28 `RH.BrandtTower.mass_pos`** (helper) — BrandtTower:158-159 @ 677706748 · edges: none · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower · forbidden: none
```lean
lemma mass_pos (hH : 0 < B.H) : 0 < B.mass
```
If H > 0 the photon mass is positive.

**N29 `RH.BrandtTower.pen_add_left`** (helper) — PontryaginPencil:46-48 @ 677706748 · edges: none · inline: ip_add_left [BrandtTower:102-103] · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
lemma pen_add_left (ℓ : ℕ) (u u' v : Fin B.H → ℂ) :
    B.pen ℓ (u + u') v = B.pen ℓ u v + B.pen ℓ u' v
```
The pencil form is additive in its first slot.

**N30 `RH.BrandtTower.pen_smul_left`** (helper) — PontryaginPencil:50-52 @ 677706748 · edges: none; RH_BrandtTower_ip_smul_left (2b) · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
lemma pen_smul_left (ℓ : ℕ) (a : ℂ) (u v : Fin B.H → ℂ) :
    B.pen ℓ (a • u) v = (starRingEnd ℂ) a * B.pen ℓ u v
```
pen ℓ (a·u) v = conj(a)·pen ℓ u v.

**N31 `RH.BrandtTower.pen_zero_left`** (helper) — PontryaginPencil:78-79 @ 677706748 · edges: none; RH_BrandtTower_ip_def (2b; graph miss, by text: pen_zero_left itself) · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
lemma pen_zero_left (ℓ : ℕ) (v : Fin B.H → ℂ) : B.pen ℓ 0 v = 0
```
pen ℓ 0 v = 0.

**N32 `RH.CMStrip.StripLevel.hPair_differentiable`** (helper) — LevelExplicit:247-250 @ 406163015 · edges: none · inline: reflectFn_differentiable · bundles: ★CMStrip_Qlevel, ★CMStrip_Window · forbidden: none
```lean
lemma hPair_differentiable {Φ Ψ : ℂ → ℂ} (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Differentiable ℂ (hPair Φ Ψ)
```
For entire Φ, Ψ the pairing hPair Φ Ψ (s ↦ conj(Φ(conj((s−1)/i)))·Ψ((s−1)/i)) is entire.

**N33 `RH.CMStrip.StripLevel.sqrtScale_ne`** (helper) — LevelExplicitEdges:121-122 @ 406163015 · edges: none · inline: sqrtScale_pos · bundles: CMStrip_StripLevel, CMStrip_StripTarget · forbidden: none
```lean
lemma sqrtScale_ne : (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) ≠ 0
```
√q/(2π), as a complex number, is nonzero.

**N34 `RH.CMStrip.arith_sub_apply`** (helper) — LevelLogDeriv:160-161 @ 406163015 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma arith_sub_apply {f g : ArithmeticFunction ℂ} (n : ℕ) : (f - g) n = f n - g n
```
(f − g)(n) = f(n) − g(n) for complex arithmetic functions.

**N35 `RH.CMStrip.coe_vonMangoldtOf`** (helper) — LevelLogDeriv:65-75 @ 406163015 · edges: none · inline: none · bundles: ★WeilWindow_VonMangoldt · forbidden: none
```lean
lemma coe_vonMangoldtOf (a a' : ArithmeticFunction ℂ) :
    (⇑(vonMangoldtOf a a') : ℕ → ℂ) = LSeries.convolution (LSeries.logMul ⇑a) ⇑a'
```
As a sequence, vonMangoldtOf a a′ is the Dirichlet convolution of n ↦ a(n)·log n with a′.

**N36 `RH.CMWindow.Level.coeff_one`** (helper) — LevelLogDeriv:47-51 @ 406163015 · edges: none · inline: none · bundles: CMWindow_Level · forbidden: none
```lean
theorem coeff_one (L : Level) : L.coeff 1 = 6
```
For a spectral level, S(1) = Σ_f w_f λ_f(1) = Σ_f w_f = 6.

**N37 `RH.KreinLanger.ham_mulVec`** (helper) — KreinLanger:75-76 @ 406163015 · edges: none · inline: none · bundles: BrandtTower_Tower, ★KreinLanger_Ham · forbidden: none
```lean
lemma ham_mulVec (ℓ : ℕ) (u : Fin B.H → ℂ) : ham B ℓ *ᵥ u = ((ℓ : ℂ) + 1) • u - B.T ℓ *ᵥ u
```
ham ℓ u = (ℓ + 1)u − T(ℓ)u, ham ℓ = (ℓ + 1)·1 − T(ℓ).

**N38 `RH.LocalWeil.T_pow_one`** (helper) — LocalWeil:158-158 @ 406163015 · edges: none · inline: none · bundles: BrandtTower_Tower · forbidden: none
```lean
lemma T_pow_one : B.T (ℓ ^ 1) = B.T ℓ
```
T(ℓ¹) = T(ℓ).

**N39 `RH.LocalWeil.T_pow_zero`** (helper) — LocalWeil:156-156 @ 406163015 · edges: none · inline: none · bundles: BrandtTower_Tower · forbidden: none
```lean
lemma T_pow_zero : B.T (ℓ ^ 0) = 1
```
T(ℓ⁰) = 1.

**N40 `RH.LocalWeil.T_rec_nat`** (helper) — LocalWeil:160-164 @ 406163015 · edges: none · inline: none · bundles: BrandtTower_Tower · forbidden: none · rename ▸ `RH.LocalWeil.T_rec_nat` (source `T_rec'`)
```lean
lemma T_rec' (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (k : ℕ) :
    B.T (ℓ ^ (k + 2)) = B.T ℓ * B.T (ℓ ^ (k + 1)) - (ℓ : ℂ) • B.T (ℓ ^ k)
```
For ℓ prime not dividing p: T(ℓ^{k+2}) = T(ℓ)T(ℓ^{k+1}) − ℓ·T(ℓ^k), the scalar written as a natural-number cast.

**N41 `RH.Theta.ThetaAux.a_zero`** (helper) — Theta:37-41 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma a_zero {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) : a 0 = 0
```
A complex sequence with |a(n)| ≤ 6n^{3/2} for all n has a(0) = 0.

**N42 `RH.Theta.ThetaAux.exp_term`** (helper) — Theta:58-60 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma exp_term (q t : ℝ) (n : ℕ) :
    Real.exp (-2 * π * n * t / Real.sqrt q) = Real.exp (-(2 * π / Real.sqrt q * t) * n)
```
exp(−2πnt/√q) = exp(−(2πt/√q)·n).

**N43 `RH.Theta.ThetaAux.mellin_indicator_Ioi_one`** (helper) — Theta:154-169 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma mellin_indicator_Ioi_one (f : ℝ → ℂ) (s : ℂ) :
    mellin (indicator (Ioi 1) f) s = ∫ t : ℝ in Ioi (1 : ℝ), (t : ℂ) ^ (s - 1) * f t
```
The Mellin transform of f·1_{(1,∞)} at s is ∫_{(1,∞)} t^{s−1} f(t) dt.

**N44 `RH.Theta.ThetaAux.norm_le_sq`** (helper) — Theta:43-52 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma norm_le_sq {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) (n : ℕ) :
    ‖a n‖ ≤ 6 * (n : ℝ) ^ 2
```
Under |a(n)| ≤ 6n^{3/2}: |a(n)| ≤ 6n².

**N45 `RH.Theta.ThetaAux.rate_pos`** (helper) — Theta:54-56 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma rate_pos {q : ℝ} (hq : 0 < q) : 0 < 2 * π / Real.sqrt q
```
For q > 0, 2π/√q > 0.

**N46 `RH.Theta.ThetaAux.tail_mellin`** (helper) — Theta:125-152 @ 677706748 · edges: none · inline: none · bundles: none · forbidden: none
```lean
lemma tail_mellin {f : ℝ → ℂ} {C ρ : ℝ} (hρ : 0 < ρ) (hc : ContinuousOn f (Ici 1))
    (hf : ∀ t : ℝ, 1 ≤ t → ‖f t‖ ≤ C * Real.exp (-ρ * t)) :
    (∀ s : ℂ, MellinConvergent (indicator (Ioi 1) f) s) ∧
    (∀ s : ℂ, DifferentiableAt ℂ (mellin (indicator (Ioi 1) f)) s)
```
If f is continuous on [1, ∞) with |f(t)| ≤ C e^{−ρt} (ρ > 0) there, the Mellin transform of f·1_{(1,∞)} converges and is differentiable at every s.


### Level 1

**N47 `RH.ArgumentPrinciple.finite_zeros_of_isCompact`** — ArgumentPrinciple:364-377 @ 677706748 · edges: N16 · inline: none · bundles: none · forbidden: none
```lean
theorem finite_zeros_of_isCompact {U K : Set ℂ} {f : ℂ → ℂ} (hUc : IsPreconnected U)
    (hKU : K ⊆ U) (hK : IsCompact K) (hf : AnalyticOnNhd ℂ f U) (hne : ∃ s ∈ U, f s ≠ 0) :
    {s ∈ K | f s = 0}.Finite
```
An analytic function on a preconnected set U that is not identically zero on U has only finitely many zeros in any compact K ⊆ U.

**N48 `RH.BrandtTower.card_negEigen_le_one`** — PontryaginPencil:306-313 @ 677706748 · edges: N5 · inline: none · bundles: ★BrandtTower_GramForm, ★BrandtTower_NegPlaneG · forbidden: none
```lean
theorem card_negEigen_le_one {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : M.IsHermitian)
    (h : ∀ u v : Fin m → ℂ, ¬ NegPlaneG (matForm M) u v) :
    (Finset.univ.filter fun i => hM.eigenvalues i < 0).card ≤ 1
```
Under the same hypothesis, M has at most one negative eigenvalue (counted with Mathlib's indexing, i.e. with multiplicity).

**N49 `RH.BrandtTower.pen_noNegPlane`** — PontryaginPencil:163-184 @ 677706748 · edges: N23, N26, N6 · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_NegPlane, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_noNegPlane (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H) :
    ∀ u v, ¬ NegPlane B (B.pen ℓ) u v
```
For a prime ℓ not dividing p and H > 0, no two vectors span a negative-definite plane for pen ℓ (one negative square).

**N50 `RH.BrandtTower.pen_photon`** — PontryaginPencil:130-138 @ 677706748 · edges: N3, N25, N26; RH_BrandtTower_ip_smul_left (2b) · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    (B.pen ℓ (photon B.H) (photon B.H)).re = -((ℓ : ℝ) - 1) ^ 2 * B.mass
```
For a prime ℓ not dividing p: Re pen ℓ 𝟙 𝟙 = −(ℓ − 1)²·mass.

**N51 `RH.CMStrip.StripLevel.Lam_eq_of_Gamma_ne`** — LevelExplicitEdges:128-135 @ 406163015 · edges: N33 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_Lam · forbidden: none
```lean
lemma Lam_eq_of_Gamma_ne {s : ℂ} (hΓ : Complex.Gamma s ≠ 0) :
    L.Lam s = L.c * ((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ s * Complex.Gamma s) * L.F s)
```
Where Γ(s) ≠ 0: Λ(s) = c·((√q/2π)^s·Γ(s))·F(s).

**N52 `RH.CMStrip.logDeriv_LSeries_eq_neg_vonMangoldtOf`** — LevelLogDeriv:84-95 @ 406163015 · edges: N35 · inline: LSeries_arith_one, LSeries_mul_inverse · bundles: ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem logDeriv_LSeries_eq_neg_vonMangoldtOf {a a' : ArithmeticFunction ℂ} (ha : a * a' = 1)
    {s : ℂ} (hs : LSeries.abscissaOfAbsConv ⇑a < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv (LSeries ⇑a) s = -LSeries ⇑(vonMangoldtOf a a') s
```
For complex arithmetic functions a, a′ with a ⋆ a′ = 1, at s right of a's abscissa of absolute convergence and with a′'s series summable at s: the logarithmic derivative of the L-series of a at s is −Σ_n Λ_a(n) n^{−s}, Λ_a = (a·log) ⋆ a′.

**N53 `RH.CMWindow.Level.LSeries_ne_zero`** — LevelExplicitEdges:96-100 @ 406163015 · edges: N36; RH_CMWindow_Level_norm_coeff_le (2b) · inline: norm_LSeries_sub_six_lt, norm_term_le, summable_term · bundles: CMWindow_Level · forbidden: none
```lean
theorem LSeries_ne_zero (s : ℂ) (hs : 7 / 2 ≤ s.re) : LSeries L.coeff s ≠ 0
```
For every spectral level, Σ_n S(n) n^{−s} ≠ 0 on Re s ≥ 7/2 (because |Σ S(n)n^{−s} − 6| ≤ 6(π²/6 − 1) < 6 there).

**N54 `RH.KreinLanger.ham_cusp_bounds`** — KreinLanger:89-112 @ 406163015 · edges: N26, N27, N37; RH_BrandtTower_ip_self_re_eq (2b) · inline: none · bundles: BrandtTower_Euclid, BrandtTower_Metric, BrandtTower_Tower, ★KreinLanger_Ham · forbidden: none
```lean
theorem ham_cusp_bounds (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ((Real.sqrt ℓ - 1) ^ 2) * ‖B.toE w‖ ^ 2 ≤ (B.ip w (ham B ℓ *ᵥ w)).re ∧
      (B.ip w (ham B ℓ *ᵥ w)).re ≤ ((Real.sqrt ℓ + 1) ^ 2) * ‖B.toE w‖ ^ 2
```
Mass gap: for ℓ prime not dividing p and w photon-orthogonal, (√ℓ − 1)²‖w‖² ≤ Re⟨w, ham ℓ w⟩ ≤ (√ℓ + 1)²‖w‖² (Eichler norm, via toE).

**N55 `RH.KreinLanger.ham_photon`** — KreinLanger:85-87 @ 406163015 · edges: N3, N37 · inline: none · bundles: BrandtTower_Tower, ★KreinLanger_Ham · forbidden: none
```lean
theorem ham_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    ham B ℓ *ᵥ photon B.H = 0
```
For ℓ prime not dividing p, ham ℓ kills the photon.

**N56 `RH.KreinLanger.ham_selfAdjoint_ip`** — KreinLanger:78-83 @ 406163015 · edges: N26, N27, N37; RH_BrandtTower_ip_mulVec_left (sealed), RH_BrandtTower_ip_smul_left (2b) · inline: ip_sub_left [BrandtTower:105-106] · bundles: BrandtTower_Metric, BrandtTower_Tower, ★KreinLanger_Ham · forbidden: none
```lean
theorem ham_selfAdjoint_ip (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    B.ip (ham B ℓ *ᵥ u) v = B.ip u (ham B ℓ *ᵥ v)
```
ham ℓ is self-adjoint for the Eichler inner product.

**N57 `RH.LocalWeil.pen_frickeOdd_nonneg`** — LocalWeil:134-137 @ 406163015 · edges: N26, N6; RH_BrandtTower_ip_mulVec_left (sealed) · inline: ip_neg_right, ip_photon_frickeOdd · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_frickeOdd_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (u : Fin B.H → ℂ)
    (hu : B.T p *ᵥ u = -u) : 0 ≤ (B.pen ℓ u u).re
```
For ℓ prime not dividing p and u Fricke-odd (T(p)u = −u): Re pen ℓ u u ≥ 0.

**N58 `RH.ArgumentPrinciple.rectIntegral_add`** (helper) — ArgumentPrinciple:111-117 @ 677706748 · edges: N15, N17, N21, N22 · inline: ii_bot, ii_left, ii_right, ii_top · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma rectIntegral_add {f g : ℂ → ℂ} (hf : ContinuousOn f (bdry z w))
    (hg : ContinuousOn g (bdry z w)) :
    rectIntegral (fun s => f s + g s) z w = rectIntegral f z w + rectIntegral g z w
```
The boundary integral is additive for two functions continuous on the boundary.

**N59 `RH.ArgumentPrinciple.rectIntegral_congr`** (helper) — ArgumentPrinciple:138-145 @ 677706748 · edges: N15, N17, N21, N22 · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
lemma rectIntegral_congr {f g : ℂ → ℂ} (h : EqOn f g (bdry z w)) :
    rectIntegral f z w = rectIntegral g z w
```
Two functions equal on the boundary have the same boundary integral.

**N60 `RH.BrandtTower.pen_add_right`** (helper) — PontryaginPencil:54-56 @ 677706748 · edges: N23 · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
lemma pen_add_right (ℓ : ℕ) (u v v' : Fin B.H → ℂ) :
    B.pen ℓ u (v + v') = B.pen ℓ u v + B.pen ℓ u v'
```
The pencil form is additive in its second slot.

**N61 `RH.BrandtTower.pen_conj`** (helper) — PontryaginPencil:62-67 @ 677706748 · edges: N24 · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
lemma pen_conj (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    (starRingEnd ℂ) (B.pen ℓ u v) = B.pen ℓ v u
```
conj(pen ℓ u v) = pen ℓ v u (the pencil form is Hermitian).

**N62 `RH.BrandtTower.pen_smul_right`** (helper) — PontryaginPencil:58-60 @ 677706748 · edges: N26 · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
lemma pen_smul_right (ℓ : ℕ) (a : ℂ) (u v : Fin B.H → ℂ) :
    B.pen ℓ u (a • v) = a * B.pen ℓ u v
```
pen ℓ u (a·v) = a·pen ℓ u v.

**N63 `RH.CMStrip.D_zero`** (helper) — DualConductor:125-125 @ 677706748 · edges: N41 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget · forbidden: none
```lean
lemma D_zero (L : StripLevel T) : L.D 0 = 0
```
The dual coefficients of a strip level vanish at 0 (from their bound |D(n)| ≤ 6n^{3/2}).

**N64 `RH.CMStrip.LSeriesSummable_vonMangoldtOf`** (helper) — LevelLogDeriv:215-220 @ 406163015 · edges: N35 · inline: none · bundles: ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem LSeriesSummable_vonMangoldtOf {a a' : ArithmeticFunction ℂ}
    {s : ℂ} (hs : LSeries.abscissaOfAbsConv ⇑a < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    LSeriesSummable ⇑(vonMangoldtOf a a') s
```
Λ_a = (a·log) ⋆ a′ has a summable L-series wherever s is right of a's abscissa and a′'s series is summable.

**N65 `RH.CMStrip.StripLevel.abscissa_levelArith_lt`** (helper) — LevelLogDeriv:120-131 @ 406163015 · edges: none; RH_CMWindow_Level_norm_coeff_le (2b) · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_LevelArith · forbidden: none
```lean
lemma abscissa_levelArith_lt {s : ℂ} (hs : 5 / 2 < s.re) :
    LSeries.abscissaOfAbsConv ⇑L.levelArith < s.re
```
The level's Dirichlet series converges absolutely on Re s > 5/2: its abscissa of absolute convergence is below Re s.

**N66 `RH.CMStrip.StripLevel.levelArith_one`** (helper) — LevelLogDeriv:108-109 @ 406163015 · edges: N36 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_LevelArith · forbidden: none
```lean
lemma levelArith_one : L.levelArith 1 = 6
```
The level's coefficient function takes the value 6 at 1.

**N67 `RH.LocalWeil.commute_T_pow_T_pow`** (helper) — LocalWeil:190-201 @ 406163015 · edges: N38, N39, N40 · inline: commute_T_T_pow · bundles: BrandtTower_Tower · forbidden: none
```lean
lemma commute_T_pow_T_pow (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j k : ℕ) :
    Commute (B.T (ℓ ^ j)) (B.T (ℓ ^ k))
```
For ℓ prime not dividing p, the T(ℓ^j) commute pairwise.

**N68 `RH.Theta.ThetaAux.mellin_theta_eq`** (helper) — Theta:204-269 @ 677706748 · edges: N41, N42, N44, N45 · inline: summable_term · bundles: Theta · forbidden: none
```lean
lemma mellin_theta_eq {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {s : ℂ} (hs : 5 / 2 < s.re) :
    mellin (theta a q) s =
      Complex.Gamma s * (((2 * π / Real.sqrt q : ℝ) : ℂ)) ^ (-s) * LSeries a s
```
Under |a(n)| ≤ 6n^{3/2}, q > 0, Re s > 5/2: the Mellin transform of θ_a at s is Γ(s)·(2π/√q)^{−s}·Σ_n a(n) n^{−s}.

**N69 `RH.Theta.ThetaAux.theta_bound`** (helper) — Theta:74-103 @ 677706748 · edges: N41, N42, N44, N45 · inline: none · bundles: Theta · forbidden: none
```lean
lemma theta_bound {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) {t : ℝ} (ht : 1 ≤ t) :
    ‖theta a q t‖ ≤
      (6 * Real.exp (2 * π / Real.sqrt q) *
        ∑' n : ℕ, (n : ℝ) ^ 2 * Real.exp (-(2 * π / Real.sqrt q) * n)) *
        Real.exp (-(2 * π / Real.sqrt q) * t)
```
Under |a(n)| ≤ 6n^{3/2}, q > 0, t ≥ 1: |θ_a(t)| ≤ (6·e^{ρ}·Σ_n n² e^{−ρn})·e^{−ρt}, ρ = 2π/√q.

**N70 `RH.Theta.ThetaAux.theta_continuousOn`** (helper) — Theta:105-122 @ 677706748 · edges: N42, N44, N45 · inline: none · bundles: Theta · forbidden: none
```lean
lemma theta_continuousOn {a : ℕ → ℂ} (hb : ∀ n : ℕ, ‖a n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) {q : ℝ}
    (hq : 0 < q) : ContinuousOn (theta a q) (Ici 1)
```
Under the same bound, θ_a is continuous on [1, ∞).


### Level 2

**N71 `RH.ArgumentPrinciple.finite_zeros_rect`** — ArgumentPrinciple:436-441 @ 677706748 · edges: N47 · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
theorem finite_zeros_rect {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0)
    (z w : ℂ) : {s ∈ rect z w | f s = 0}.Finite
```
A nonzero entire function has finitely many zeros in any closed rectangle.

**N72 `RH.ArgumentPrinciple.rectIntegral_mul_inv_sub`** — ArgumentPrinciple:240-269 @ 677706748 · edges: N19, N58, N59, N20, N2 · inline: mem_openRect_of_mem, not_mem_bdry_of_mem_openRect · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
theorem rectIntegral_mul_inv_sub {z w ρ : ℂ} {h : ℂ → ℂ}
    (hρ : ρ ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * (s - ρ)⁻¹) z w = 2 * π * I * h ρ
```
Cauchy's integral formula on a rectangle: for ρ strictly inside and h complex-differentiable at every point of the closed rectangle, the boundary integral of h(s)/(s − ρ) is 2πi·h(ρ).

**N73 `RH.BrandtTower.pen_gram_noNegPlane`** — PontryaginPencil:234-240 @ 677706748 · edges: N4, N49, N31 · inline: gram_noNegPlane_brandt, pen_zero_zero · bundles: BrandtTower_Tower, ★BrandtTower_GramForm, ★BrandtTower_NegPlane, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_gram_noNegPlane (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, ¬ (LinearIndependent ℂ ![a, b] ∧
      ∀ c d : ℂ, (c, d) ≠ 0 → (gramForm (B.pen ℓ) vec (c • a + d • b) (c • a + d • b)).re < 0)
```
For ℓ prime not dividing p and H > 0, the Gram form of any finite family of Brandt vectors under pen ℓ has no negative-definite plane.

**N74 `RH.BrandtTower.pen_photon_neg`** — PontryaginPencil:140-146 @ 677706748 · edges: N28, N50 · inline: none · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_photon_neg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H) :
    (B.pen ℓ (photon B.H) (photon B.H)).re < 0
```
If moreover H > 0: Re pen ℓ 𝟙 𝟙 < 0.

**N75 `RH.CMStrip.LSeriesSummable_levelInverse`** — LevelLogDeriv:135-144 @ 406163015 · edges: N66; RH_CMWindow_Level_norm_coeff_le (2b) · inline: inverse_window_bound_exp [Window:110-184], inverse_window_bound_of_le [Window:197-203], pt [Window:76-94], sumsq [Window:96-108] · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_LevelArith · forbidden: none
```lean
theorem LSeriesSummable_levelInverse (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 9 / 2 < s.re) : LSeriesSummable ⇑a' s
```
Any Dirichlet inverse a′ of a strip level's coefficient function has an L-series summable on Re s > 9/2 (a polynomial bound |a′(n)| ≤ C′n^{7/2}).

**N76 `RH.CMStrip.LSeries_dual_factor`** — DualConductor:134-185 @ 677706748 · edges: N63 · inline: summable_dual_LSeries · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_DualTail · forbidden: none
```lean
theorem LSeries_dual_factor (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {w : ℂ} (hw : 5 / 2 < w.re) :
    LSeries L.D w = L.D N₀ * (N₀ : ℂ) ^ (-w) * (1 + R L N₀ w)
```
If D(N₀) ≠ 0 and D(n) = 0 for n < N₀, then on Re w > 5/2 the dual series factors through its first term: Σ_n D(n) n^{−w} = D(N₀)·N₀^{−w}·(1 + R(w)), R(w) = Σ_{n>N₀} (D(n)/D(N₀))(n/N₀)^{−w}.

**N77 `RH.LocalWeil.T_pow_mul_T_pow`** — LocalWeil:273-294 @ 406163015 · edges: N40, N67 · inline: T_mul_T_succ, T_pow_mul_antidiag · bundles: BrandtTower_Tower · forbidden: none
```lean
theorem T_pow_mul_T_pow (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (j k : ℕ) :
    B.T (ℓ ^ j) * B.T (ℓ ^ k) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i • B.T (ℓ ^ (j + k - 2 * i))
```
Hecke relation at a prime ℓ not dividing p: T(ℓ^j)·T(ℓ^k) = Σ_{i=0}^{min(j,k)} ℓ^i·T(ℓ^{j+k−2i}) (section variable {ℓ : ℕ}).

**N78 `RH.LocalWeil.pen_add_photon_nonneg`** — LocalWeil:86-118 @ 406163015 · edges: N3, N24, N25, N26, N27, N28, N29, N60, N61, N6, N50, N30, N62; RH_BrandtTower_ip_mulVec_left (sealed) · inline: cusp_add_photon [BrandtTower:190-191], ip_cusp_photon [BrandtTower:187-188], ip_photon_cusp [BrandtTower:182-185], pen_self_re [PontryaginPencil:69-72], pen_cusp_photon, pen_photon_cusp · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_add_photon_nonneg (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (u : Fin B.H → ℂ) :
    0 ≤ (B.pen ℓ u u).re + ((ℓ : ℝ) - 1) ^ 2 * ‖B.ip (photon B.H) u‖ ^ 2 / B.mass
```
Pole-paid positivity: for ℓ prime not dividing p, H > 0 and every u, Re pen ℓ u u + (ℓ − 1)²·|⟨𝟙, u⟩|²/mass ≥ 0.

**N79 `RH.CMStrip.StripLevel.N0_ne_zero`** (helper) — LeftEdge:72-72 @ 406163015 · edges: N63 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget · forbidden: none · rename ▸ `RH.CMStrip.StripLevel.N0_ne_zero` (source `N₀_ne_zero`)
```lean
lemma N₀_ne_zero : N₀ ≠ 0
```
With D(N₀) ≠ 0 (section hypothesis hN₀): N₀ ≠ 0.

**N80 `RH.CMStrip.StripLevel.levelArith_one_ne`** (helper) — LevelLogDeriv:111-111 @ 406163015 · edges: N66 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_LevelArith · forbidden: none
```lean
lemma levelArith_one_ne : L.levelArith 1 ≠ 0
```
The level's coefficient function is nonzero at 1 (so it is Dirichlet-invertible).

**N81 `RH.PencilGaps.gramForm_pen_eq_matForm`** (helper) — PencilGaps:299-307 @ 406163015 · edges: N29, N60, N30, N62, N31; RH_BrandtTower_ip_def (2b; graph miss, by text: inline pen_zero_right) · inline: pen_sum_left, pen_sum_right, pen_zero_right · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_GramForm, ★BrandtTower_Pencil · forbidden: none
```lean
lemma gramForm_pen_eq_matForm (ℓ : ℕ) {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∀ a b : Fin m → ℂ, gramForm (B.pen ℓ) vec a b =
      matForm (Matrix.of fun i j => B.pen ℓ (vec i) (vec j)) a b
```
The Gram form of a family under pen ℓ is the sesquilinear form of the matrix (pen ℓ (vec i) (vec j))_{i,j}.

**N82 `RH.Theta.ThetaAux.completed_differentiable`** (helper) — Theta:189-202 @ 677706748 · edges: N43, N45, N46, N69, N70 · inline: completed_eq_mellin · bundles: Theta · forbidden: none
```lean
lemma completed_differentiable {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2)) :
    Differentiable ℂ (completed S D q)
```
For q > 0 and coefficient sequences S, D with |S(n)|, |D(n)| ≤ 6n^{3/2}, completed(S, D, q) is entire.

**N83 `RH.Theta.ThetaAux.mellin_theta_split`** (helper) — Theta:271-357 @ 677706748 · edges: N43, N45, N46, N69, N70 · inline: integrableOn_tail · bundles: Theta · forbidden: none
```lean
lemma mellin_theta_split {S D : ℕ → ℂ} {q : ℝ} (hq : 0 < q)
    (hS : ∀ n : ℕ, ‖S n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hD : ∀ n : ℕ, ‖D n‖ ≤ 6 * (n : ℝ) ^ ((3 : ℝ) / 2))
    (hfr : ∀ y : ℝ, 0 < y → theta S q (1 / y) = -((y : ℂ) ^ 2) * theta D q y) (s : ℂ) :
    MellinConvergent (theta S q) s ∧ mellin (theta S q) s = completed S D q s
```
For q > 0, S and D with the 6n^{3/2} bound and the Fricke identity θ_S(1/y) = −y²θ_D(y) (y > 0): for every s, θ_S is Mellin-convergent at s and its Mellin transform equals completed(S, D, q)(s).


### Level 3

**N84 `RH.ArgumentPrinciple.rectIntegral_mul_logDeriv_of_factor`** — ArgumentPrinciple:292-349 @ 677706748 · edges: N18, N58, N59, N20, N72 · inline: logDeriv_sub_const_pow, rectIntegral_eq_zero_of_differentiableAt, rectIntegral_mul_inv_sub_of_not_mem, rectIntegral_sum, rectIntegral_zero · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
theorem rectIntegral_mul_logDeriv_of_factor {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    {ι : Type*} (S : Finset ι) (ρ : ι → ℂ) (m : ι → ℕ) {f g h : ℂ → ℂ}
    (hρ : ∀ i ∈ S, ρ i ∉ bdry z w)
    (hfac : ∀ x ∈ bdry z w, f =ᶠ[𝓝 x] fun s => (∏ i ∈ S, (s - ρ i) ^ m i) * g s)
    (hg : ∀ x ∈ rect z w, AnalyticAt ℂ g x) (hg0 : ∀ x ∈ rect z w, g x ≠ 0)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ i ∈ S with ρ i ∈ Ioo z.re w.re ×ℂ Ioo z.im w.im, (m i : ℂ) * h (ρ i)
```
Argument principle, factorised form. With z the lower-left corner, finitely many points ρ_i (i ∈ S) none on the boundary, and near every boundary point f = (∏_{i∈S} (s − ρ_i)^{m_i})·g with g analytic and zero-free on the closed rectangle and h differentiable there: the boundary integral of h·f′/f is 2πi·Σ over those i with ρ_i in the open rectangle of m_i·h(ρ_i).

**N85 `RH.CMStrip.StripLevel.Lam_differentiable`** — LevelExplicitEdges:124-126 @ 406163015 · edges: N82; RH_CMWindow_Level_norm_coeff_le (2b) · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, ★CMStrip_Lam · forbidden: none
```lean
theorem Lam_differentiable : Differentiable ℂ L.Lam
```
The level's completed function Λ = completed(S, D, q) is entire.

**N86 `RH.CMStrip.StripLevel.R_tendsto_zero`** — LeftEdge:155-166 @ 406163015 · edges: N79 · inline: norm_R_le, summable_Rmaj, tendsto_geom · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_DualTail · forbidden: none
```lean
theorem R_tendsto_zero :
    Tendsto (fun w : ℂ => R L N₀ w) (comap Complex.re atTop) (𝓝 0)
```
With N₀ ∈ ℕ and D(N₀) ≠ 0 (section hypothesis hN₀): R(w) → 0 as Re w → +∞ (along the filter comap re atTop).

**N87 `RH.CMStrip.StripLevel.logDeriv_Lam_left_swap`** — LevelExplicitEdges:214-226 @ 406163015 · edges: N7, N82; RH_CMWindow_Level_norm_coeff_le (2b) · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_Lam · forbidden: none
```lean
theorem logDeriv_Lam_left_swap (s : ℂ) :
    logDeriv L.Lam s = -logDeriv (completed L.D L.coeff L.q) (2 - s)
```
Left edge, swap form. For every s: Λ′/Λ(s) = −Λ_D′/Λ_D(2 − s), Λ_D = completed(D, S, q). (Both sides are 0 at a zero, by the convention logDeriv = deriv/f.)

**N88 `RH.CMStrip.completed_dual_eq_LSeries`** — DualConductor:76-86 @ 677706748 · edges: N7, N68, N83, N45; RH_CMWindow_Level_norm_coeff_le (2b) · inline: sqrt_div_cpow_eq, theta_dual_fricke · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta · forbidden: none
```lean
theorem completed_dual_eq_LSeries (L : StripLevel T) {s : ℂ} (hs : s.re < -1 / 2) :
    completed L.coeff L.D L.q s =
      -((((Real.sqrt L.q / (2 * π) : ℝ) : ℂ) ^ (2 - s)) * Complex.Gamma (2 - s) *
        LSeries L.D (2 - s))
```
On Re s < −1/2 the level's completed function is the dual Dirichlet series: Λ_S(s) = −(√q/2π)^{2−s}·Γ(2 − s)·Σ_n D(n) n^{−(2−s)}.

**N89 `RH.CMStrip.logDeriv_LSeries_dual`** — LevelLogDeriv:297-344 @ 406163015 · edges: N63, N76 · inline: abscissa_dual_lt · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_DualTail · forbidden: none
```lean
theorem logDeriv_LSeries_dual (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {w : ℂ} (hw : 5 / 2 < w.re) (hne : LSeries L.D w ≠ 0) :
    DifferentiableAt ℂ (fun z => 1 + R L N₀ z) w ∧
      logDeriv (LSeries L.D) w = -(Real.log N₀ : ℂ) + logDeriv (fun z => 1 + R L N₀ z) w
```
With N₀ the first nonzero dual index, Re w > 5/2 and Σ_n D(n) n^{−w} ≠ 0: 1 + R is differentiable at w, and the logarithmic derivative of the dual series at w is −log N₀ + (1 + R)′/(1 + R)(w).

**N90 `RH.LocalWeil.orbitGram_posSemidef_of_photonFree`** — LocalWeil:359-382 @ 406163015 · edges: N23, N26, N61, N6, N81; RH_BrandtTower_ip_photon_mulVec_cusp (2b), RH_BrandtTower_ip_def (2b; graph miss, by text: inline ip_sum_smul_right) · inline: pen_self_im [PontryaginPencil:74-76], ip_photon_T_cusp, ip_photon_orbit, ip_sum_smul_right · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_GramForm, ★BrandtTower_Pencil · forbidden: none
```lean
theorem orbitGram_posSemidef_of_photonFree (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p)
    (v : Fin B.H → ℂ) (hv : B.ip (photon B.H) v = 0) (m : ℕ) :
    (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).PosSemidef
```
For ℓ prime not dividing p and v photon-orthogonal, the m×m matrix (pen ℓ (T(ℓ^j)v) (T(ℓ^k)v))_{j,k<m} is positive semidefinite.

**N91 `RH.LocalWeil.pen_orbit_eq`** — LocalWeil:330-344 @ 406163015 · edges: N23, N26, N27, N77, N38, N39, N40, N67; RH_BrandtTower_ip_mulVec_left (sealed), RH_BrandtTower_ip_def (2b; graph miss, by text: inline ip_sum_right) · inline: T_sq_eq, ip_sum_right, pen_orbit_matrix · bundles: BrandtTower_Metric, BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pen_orbit_eq (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (v : Fin B.H → ℂ) (j k : ℕ) :
    B.pen ℓ (B.T (ℓ ^ j) *ᵥ v) (B.T (ℓ ^ k) *ᵥ v) =
      ∑ i ∈ Finset.range (min j k + 1), (ℓ : ℂ) ^ i *
        (3 * ℓ * B.ip v (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v) -
          B.ip v (B.T (ℓ ^ 2) *ᵥ (B.T (ℓ ^ (j + k - 2 * i)) *ᵥ v)))
```
The pencil Gram of the ℓ-power Hecke orbit is a Chebyshev form in the row coefficients: pen ℓ (T(ℓ^j)v) (T(ℓ^k)v) = Σ_{i=0}^{min(j,k)} ℓ^i·(3ℓ⟨v, T(ℓ^{j+k−2i})v⟩ − ⟨v, T(ℓ²)T(ℓ^{j+k−2i})v⟩).

**N92 `RH.PencilGaps.poleFreeForm_noNegPlane_of_pencilGram`** — PencilGaps:309-323 @ 406163015 · edges: N48, N73 · inline: none · bundles: BrandtTower_Tower, ★BrandtTower_GramForm, ★BrandtTower_NegPlaneG, ★BrandtTower_Pencil · forbidden: none
```lean
theorem poleFreeForm_noNegPlane_of_pencilGram (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) (Q : Matrix (Fin m) (Fin m) ℂ) (hQ : Q.IsHermitian)
    (hGram : ∀ a b : Fin m → ℂ, matForm Q a b = gramForm (B.pen ℓ) vec a b) :
    (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1
```
For ℓ prime not dividing p, H > 0, and a Hermitian matrix Q whose sesquilinear form equals the pen ℓ Gram form of a family of Brandt vectors: Q has at most one negative eigenvalue.

**N93 `RH.CMStrip.StripLevel.F_eq_LSeries`** (helper) — StripLevel:156-176 @ 677706748 · edges: N68, N83, N45; RH_CMWindow_Level_norm_coeff_le (2b) · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta · forbidden: none
```lean
theorem F_eq_LSeries {s : ℂ} (hs : 5 / 2 < s.re) : L.F s = L.c⁻¹ * LSeries L.coeff s
```
On Re s > 5/2 the level's evolution is its Dirichlet series: F(s) = c⁻¹·Σ_n S(n) n^{−s}.


### Level 4

**N94 `RH.ArgumentPrinciple.rectIntegral_mul_logDeriv_entire`** — ArgumentPrinciple:443-502 @ 677706748 · edges: N16, N1, N71, N18, N19, N84 · inline: mem_zero_of_mem_divisor_support · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
theorem rectIntegral_mul_logDeriv_entire {f h : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re) (him : z.im ≤ w.im)
    (hbd : ∀ s ∈ bdry z w, f s ≠ 0) (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    rectIntegral (fun s => h s * logDeriv f s) z w =
      2 * π * I * ∑ ρ ∈ (finite_zeros_rect hf hf0 z w).toFinset,
        (analyticOrderNatAt f ρ : ℂ) * h ρ
```
Argument principle for an entire function: f entire and not identically zero, f ≠ 0 on the boundary of the rectangle with lower-left z and upper-right w, h differentiable on the closed rectangle. Then the boundary integral of h·f′/f equals 2πi·Σ over the zeros ρ of f in the rectangle of ord_ρ(f)·h(ρ); the index set is the finite set given by finite_zeros_rect.

**N95 `RH.CMStrip.F_eq_conductor_form`** — DualConductor:218-236 @ 677706748 · edges: N63, N76, N88 · inline: F_eq_dual_LSeries, conductor_algebra · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_DualTail · forbidden: none
```lean
theorem F_eq_conductor_form (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hbelow : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2) (hΓ : Complex.Gamma s ≠ 0) :
    L.F s = -(L.D N₀ / (L.c * N₀)) * (((L.q / N₀) / (4 * π ^ 2) : ℂ)) ^ (1 - s) *
      (Complex.Gamma (2 - s) / Complex.Gamma s) * (1 + R L N₀ (2 - s))
```
The conductor form. With N₀ as above, Re s < −1/2 and Γ(s) ≠ 0: F(s) = −(D(N₀)/(c·N₀))·((q/N₀)/(4π²))^{1−s}·(Γ(2 − s)/Γ(s))·(1 + R(2 − s)). The conductor is q/N₀, not q.

**N96 `RH.CMStrip.StripLevel.Lam_ne_zero_of_large_re`** — LevelExplicitEdges:137-148 @ 406163015 · edges: N93, N51, N33, N53 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, ★CMStrip_Lam · forbidden: none
```lean
theorem Lam_ne_zero_of_large_re {s : ℂ} (hs : 7 / 2 ≤ s.re) : L.Lam s ≠ 0
```
Λ(s) ≠ 0 for Re s ≥ 7/2.

**N97 `RH.CMStrip.logDeriv_F_eq_vonMangoldt`** — LevelLogDeriv:195-201 @ 406163015 · edges: N93, N65, N52 · inline: logDeriv_F_eq_logDeriv_LSeries · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_LevelArith, ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem logDeriv_F_eq_vonMangoldt (L : StripLevel T) {a' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 5 / 2 < s.re) (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith a') s
```
For a strip level L and any Dirichlet inverse a′ of its coefficient function (L.levelArith ⋆ a′ = 1), at Re s > 5/2 with a′'s series summable at s: F′/F(s) = −Σ_n Λ_a(n) n^{−s}.

**N98 `RH.PencilGaps.pencilGram_card_negEigen_le_one`** — PencilGaps:325-334 @ 406163015 · edges: N61, N81, N92 · inline: none · bundles: BrandtTower_Tower, ★BrandtTower_GramForm, ★BrandtTower_Pencil · forbidden: none
```lean
theorem pencilGram_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    {m : ℕ} (vec : Fin m → (Fin B.H → ℂ)) :
    ∃ hQ : (Matrix.of fun i j => B.pen ℓ (vec i) (vec j) : Matrix (Fin m) (Fin m) ℂ).IsHermitian,
      (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1
```
For ℓ prime not dividing p and H > 0, the matrix (pen ℓ (vec i) (vec j)) of any finite family is Hermitian and has at most one negative eigenvalue.

**N99 `RH.CMStrip.StripLevel.Lam_analyticOnNhd`** (helper) — LevelExplicitEdges:155-157 @ 406163015 · edges: N85 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam · forbidden: none
```lean
lemma Lam_analyticOnNhd : AnalyticOnNhd ℂ L.Lam Set.univ
```
Λ is analytic at every point of ℂ.


### Level 5

**N100 `RH.ArgumentPrinciple.two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire`** — ArgumentPrinciple:504-512 @ 677706748 · edges: N71, N94 · inline: none · bundles: ★ArgumentPrinciple_Rect · forbidden: none
```lean
theorem two_pi_I_inv_mul_rectIntegral_mul_logDeriv_entire {f h : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hf0 : ∃ s, f s ≠ 0) {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hbd : ∀ s ∈ bdry z w, f s ≠ 0)
    (hh : ∀ x ∈ rect z w, DifferentiableAt ℂ h x) :
    (2 * π * I)⁻¹ * rectIntegral (fun s => h s * logDeriv f s) z w =
      ∑ ρ ∈ (finite_zeros_rect hf hf0 z w).toFinset, (analyticOrderNatAt f ρ : ℂ) * h ρ
```
The same, normalised: (2πi)⁻¹ times the boundary integral of h·f′/f equals Σ_ρ ord_ρ(f)·h(ρ) over the zeros in the rectangle.

**N101 `RH.CMStrip.StripLevel.Lam_not_identically_zero`** — LevelExplicitEdges:150-152 @ 406163015 · edges: N96 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam · forbidden: none
```lean
theorem Lam_not_identically_zero : ∃ s, L.Lam s ≠ 0
```
Λ is not identically zero (Λ(7/2) ≠ 0).

**N102 `RH.CMStrip.StripLevel.boundary_zero_free`** — LevelExplicit:89-107 @ 406163015 · edges: N18, N96 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam, ★ArgumentPrinciple_Rect, ★CMStrip_Window · forbidden: none
```lean
theorem boundary_zero_free {a b T : ℝ} (hab : a ≤ b) (hb : 7 / 2 ≤ b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0) :
    ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0
```
For a ≤ b, b ≥ 7/2, T ≥ 0: if Λ ≠ 0 on the two horizontal segments |Im s| = T, a ≤ Re s ≤ b, and on the left segment Re s = a, |Im s| ≤ T, then Λ ≠ 0 on the whole boundary of [a, b] × [−T, T] (the right edge is automatic).

**N103 `RH.CMStrip.logDeriv_F_add_eta_eq`** — LevelLogDeriv:254-272 @ 406163015 · edges: N64, N65, N34, N97 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★WeilWindow_EtaCoeff, ★CMStrip_LevelArith, ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem logDeriv_F_add_eta_eq (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) {s : ℂ} (hs : 5 / 2 < s.re)
    (hsum' : LSeriesSummable ⇑a' s)
    (hsumη : LSeriesSummable ⇑(vonMangoldtOf (etaCoeff T) e') s) :
    logDeriv L.F s + LSeries ⇑(vonMangoldtOf (etaCoeff T) e') s =
      -LSeries ⇑(vonMangoldtOf L.levelArith a' - vonMangoldtOf (etaCoeff T) e') s
```
Difference form. Same data, and Λ_η's series summable at s: F′/F(s) + Σ_n Λ_η(n) n^{−s} = −Σ_n (Λ_a − Λ_η)(n) n^{−s}.

**N104 `RH.CMStrip.logDeriv_F_eq_vonMangoldt_levelInv`** — LevelLogDeriv:210-213 @ 406163015 · edges: N75, N80, N97 · inline: levelArith_mul_levelInv, logDeriv_F_eq_vonMangoldt_of_gt · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_LevelArith, ★CMStrip_LevelInv, ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem logDeriv_F_eq_vonMangoldt_levelInv (L : StripLevel T) {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.F s = -LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s
```
With the canonical inverse L.levelInv (which exists because S(1) = 6): F′/F(s) = −Σ_n Λ_a(n) n^{−s} on Re s > 9/2, no other hypothesis.

**N105 `RH.CMStrip.logDeriv_F_eq_vonMangoldt_window`** — LevelLogDeriv:234-252 @ 406163015 · edges: N64, N65, N34, N97, N14 · inline: LSeries_split_window, levelArith_window, vonMangoldt_level_sub_eta_window · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★WeilWindow_EtaCoeff, ★CMStrip_LevelArith, ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem logDeriv_F_eq_vonMangoldt_window (L : StripLevel T) {a' e' : ArithmeticFunction ℂ}
    (ha : L.levelArith * a' = 1) (he : etaCoeff T * e' = 1) {s : ℂ} (hs : 5 / 2 < s.re)
    (hsum' : LSeriesSummable ⇑a' s) :
    logDeriv L.F s =
      -(∑ n ∈ Finset.range L.N, LSeries.term ⇑(vonMangoldtOf (etaCoeff T) e') s n)
        - LSeries (fun n => if L.N ≤ n then vonMangoldtOf L.levelArith a' n else 0) s
```
Window form. With a′ an inverse of the level's coefficients, e′ an inverse of the target's coefficients (etaCoeff T), Re s > 5/2 and a′ summable at s: F′/F(s) = −Σ_{n<N} Λ_η(n) n^{−s} − Σ_{n≥N} Λ_a(n) n^{−s}; below the window N the level's von Mangoldt coefficients are the target's.

**N106 `RH.FreeItems.logDeriv_F_conductor`** — FreeItems:619-707 @ 406163015 · edges: N63, N95 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_DualTail · forbidden: none
```lean
theorem logDeriv_F_conductor (L : StripLevel T) (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0)
    (hD : ∀ n < N₀, L.D n = 0) {s : ℂ} (hs : s.re < -1 / 2)
    (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.F s =
      -Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ) - logDeriv Complex.Gamma (2 - s)
        - logDeriv Complex.Gamma s - logDeriv (fun w => 1 + R L N₀ w) (2 - s)
```
The conductor term of the level's logarithmic derivative: with N₀ the first nonzero dual index, Re s < −1/2, Γ(s) ≠ 0, Γ(2 − s) ≠ 0, 1 + R(2 − s) ≠ 0 and 1 + R differentiable at 2 − s: F′/F(s) = −log((q/N₀)/4π²) − ψ(2 − s) − ψ(s) − (1 + R)′/(1 + R)(2 − s).

**N107 `RH.KreinLanger.kernel_card_negEigen_le_one`** — KreinLanger:405-411 @ 406163015 · edges: N98 · inline: none · bundles: BrandtTower_Tower, ★KreinLanger_Kernel · forbidden: none
```lean
theorem kernel_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    ∃ hK : (kernelMat B ℓ U e₀ t).IsHermitian,
      (Finset.univ.filter fun i => hK.eigenvalues i < 0).card ≤ 1
```
For ℓ prime not dividing p, H > 0 and any U, e₀, times t: the pencil kernel matrix is Hermitian with at most one negative eigenvalue (no group law needed).

**N108 `RH.KreinLanger.pencilRealisation_card_negEigen_le_one`** — KreinLanger:458-468 @ 406163015 · edges: N98 · inline: none · bundles: BrandtTower_Tower, ★BrandtTower_Pencil, ★KreinLanger_Realisation · forbidden: none
```lean
theorem pencilRealisation_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) (hQ : PencilRealisation B ℓ Q) {m : ℕ} (g : Fin m → (ℝ → ℝ)) :
    ∃ hH' : (Matrix.of fun i j => Q (g i) (g j) : Matrix (Fin m) (Fin m) ℂ).IsHermitian,
      (Finset.univ.filter fun i => hH'.eigenvalues i < 0).card ≤ 1
```
If a form Q on real functions has a pencil realisation (Q g h = pen ℓ (v g) (v h) for some v), then for ℓ prime not dividing p and H > 0, the matrix (Q(g_i, g_j)) of any finite family is Hermitian with at most one negative eigenvalue.

**N109 `RH.LocalWeil.orbitGram_card_negEigen_le_one`** — LocalWeil:384-390 @ 406163015 · edges: N98 · inline: none · bundles: BrandtTower_Tower, ★BrandtTower_Pencil · forbidden: none
```lean
theorem orbitGram_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (v : Fin B.H → ℂ) (m : ℕ) :
    ∃ hQ : (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).IsHermitian,
      (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1
```
For ℓ prime not dividing p, H > 0 and every v, that matrix is Hermitian with at most one negative eigenvalue.


### Level 6

**N110 `RH.CMStrip.StripLevel.exists_A_le`** — LeftEdge:182-208 @ 406163015 · edges: N76, N99, N101, N79, N86, N33, N88 · inline: exists_D_ne_zero, exists_R_lt_one, exists_first_D · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_DualTail, ★CMStrip_Lam · forbidden: none
```lean
theorem exists_A_le : ∃ A : ℝ, A ≤ -1 ∧ ∀ s : ℂ, s.re ≤ A → L.Lam s ≠ 0
```
There is A ≤ −1 with Λ(s) ≠ 0 for every s with Re s ≤ A.

**N111 `RH.CMStrip.StripLevel.exists_rect_boundary_zero_free`** — LevelExplicitEdges:341-354 @ 406163015 · edges: N99, N101 · inline: isCompact_box, zeros_finite_in_rect · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam · forbidden: none
```lean
theorem exists_rect_boundary_zero_free (a b T₀ : ℝ) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧
      ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0
```
For all a, b, T₀ there is T ∈ [T₀, T₀ + 1] with Λ ≠ 0 at every s with a ≤ Re s ≤ b and |Im s| = T.

**N112 `RH.CMStrip.StripLevel.level_explicit_formula`** — LevelExplicit:109-118 @ 406163015 · edges: N71, N94, N85, N101 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam, ★ArgumentPrinciple_Rect, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem level_explicit_formula {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      rectIntegral (fun s => h s * logDeriv L.Lam s) (llc a T) (urc b T)
```
The level's explicit formula at finite height: for a ≤ b, T ≥ 0, Λ ≠ 0 on the boundary of [a, b] × [−T, T] and h differentiable on the closed rectangle, 2πi·Σ_{ρ ∈ zerosIn} ord_ρ(Λ)·h(ρ) equals the counter-clockwise boundary integral of h·Λ′/Λ.

**N113 `RH.CMStrip.StripLevel.logDeriv_Lam_left`** — LevelExplicitEdges:228-301 @ 406163015 · edges: N63, N95, N85, N51, N33, N106 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_DualTail, ★CMStrip_Lam · forbidden: none
```lean
theorem logDeriv_Lam_left (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) (hD : ∀ n < N₀, L.D n = 0) {s : ℂ}
    (hs : s.re < -1 / 2) (hΓ : Complex.Gamma s ≠ 0) (hΓ2 : Complex.Gamma (2 - s) ≠ 0)
    (hR : 1 + R L N₀ (2 - s) ≠ 0)
    (hRd : DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - s)) :
    logDeriv L.Lam s =
      Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ))
        - Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)
        - logDeriv Complex.Gamma (2 - s) - logDeriv (fun w => 1 + R L N₀ w) (2 - s)
```
Left edge, explicit form. With N₀ the first nonzero dual index, Re s < −1/2, Γ(s) ≠ 0, Γ(2 − s) ≠ 0, 1 + R(2 − s) ≠ 0 and 1 + R differentiable at 2 − s: Λ′/Λ(s) = log(√q/2π) − log((q/N₀)/4π²) − ψ(2 − s) − (1 + R)′/(1 + R)(2 − s).

**N114 `RH.CMStrip.StripLevel.logDeriv_Lam_right`** — LevelExplicitEdges:161-203 @ 406163015 · edges: N93, N51, N33, N104, N53; RH_CMStrip_StripLevel_F_differentiableOn (sealed) · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, ★CMStrip_Lam, ★CMStrip_LevelArith, ★CMStrip_LevelInv, ★WeilWindow_VonMangoldt · forbidden: none
```lean
theorem logDeriv_Lam_right {s : ℂ} (hs : 9 / 2 < s.re) :
    logDeriv L.Lam s =
      Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma s
        - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) s
```
Right edge. For Re s > 9/2: Λ′/Λ(s) = log(√q/2π) + ψ(s) − Σ_n Λ_a(n) n^{−s}, ψ = Γ′/Γ, Λ_a the level's von Mangoldt coefficients with the canonical inverse, log the principal branch of a positive real.

**N115 `RH.CMStrip.StripLevel.mem_zerosIn_iff`** — LevelExplicit:82-87 @ 406163015 · edges: N71, N85, N101 · inline: mem_zerosIn · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam, ★ArgumentPrinciple_Rect, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
lemma mem_zerosIn_iff {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T) {ρ : ℂ} :
    ρ ∈ zerosIn L a b T ↔ (a ≤ ρ.re ∧ ρ.re ≤ b ∧ |ρ.im| ≤ T) ∧ L.Lam ρ = 0
```
For a ≤ b and T ≥ 0: ρ is in zerosIn L a b T iff a ≤ Re ρ ≤ b, |Im ρ| ≤ T and Λ(ρ) = 0.


### Level 7

**N116 `RH.CMStrip.StripLevel.Qlevel_eq_zero_sum`** — LevelExplicit:290-302 @ 406163015 · edges: N32, N112 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam, ★CMStrip_Qlevel, ★ArgumentPrinciple_Rect, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem Qlevel_eq_zero_sum {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Qlevel L a b T Φ Ψ =
      ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (starRingEnd ℂ ((ρ - 1) / I))) * Ψ ((ρ - 1) / I))
```
The window form is the zero sum: for a ≤ b, T ≥ 0, Λ ≠ 0 on the boundary and Φ, Ψ entire, Qlevel L a b T Φ Ψ = Σ_{ρ ∈ zerosIn} ord_ρ(Λ)·conj(Φ(conj γ_ρ))·Ψ(γ_ρ), γ_ρ = (ρ − 1)/i.

**N117 `RH.CMStrip.StripLevel.level_explicit_formula_edges`** — LevelExplicit:141-170 @ 406163015 · edges: N102, N112, N87, N114 · inline: rectIntegral_Lam_edges · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_Lam, ★CMStrip_LevelArith, ★CMStrip_LevelInv, ★ArgumentPrinciple_Rect, ★WeilWindow_VonMangoldt, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem level_explicit_formula_edges {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I))))
```
Edge-split form. For a ≤ b, b > 9/2, T ≥ 0, Λ ≠ 0 on the horizontal segments and on the left segment, h differentiable on the rectangle: 2πi·Σ_ρ ord_ρ(Λ)·h(ρ) = hEdge(−T) − hEdge(T) + i∫_{−T}^{T} h(b+iy)·[log(√q/2π) + ψ(b+iy) − Σ Λ_a(n) n^{−(b+iy)}] dy − i∫_{−T}^{T} h(a+iy)·(−Λ_D′/Λ_D(2 − (a+iy))) dy.

**N118 `RH.CMStrip.StripLevel.Aleft_le`** (helper) — LeftEdge:217-217 @ 406163015 · edges: N110 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Aleft, ★CMStrip_Lam · forbidden: none
```lean
lemma Aleft_le : Aleft L ≤ -1
```
The chosen left threshold A_L = Aleft L satisfies A_L ≤ −1.

**N119 `RH.CMStrip.StripLevel.hleft_of_le`** (helper) — LeftEdge:223-226 @ 406163015 · edges: N110 · inline: Lam_ne_zero_of_le_Aleft · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Aleft, ★CMStrip_Lam · forbidden: none
```lean
theorem hleft_of_le {a : ℝ} (ha : a ≤ Aleft L) (T : ℝ) :
    ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0
```
For a ≤ A_L and any T, Λ ≠ 0 on the left segment Re s = a, |Im s| ≤ T.


### Level 8

**N120 `RH.CMStrip.StripLevel.Qlevel_edges`** — LevelExplicit:334-353 @ 406163015 · edges: N102, N32, N112, N117 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_Lam, ★CMStrip_LevelArith, ★CMStrip_LevelInv, ★CMStrip_Qlevel, ★ArgumentPrinciple_Rect, ★WeilWindow_VonMangoldt, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem Qlevel_edges {a b T : ℝ} (hab : a ≤ b) (hb : 9 / 2 < b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ) :
    Qlevel L a b T Φ Ψ = (2 * π * I)⁻¹ *
      (hEdge L a b (-T) (hPair Φ Ψ) - hEdge L a b T (hPair Φ Ψ)
        + I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, hPair Φ Ψ ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I)))))
```
Edge form of the window form: under the hypotheses of level_explicit_formula_edges and Φ, Ψ entire, Qlevel = (2πi)⁻¹·(the four edge terms of that theorem with h = hPair Φ Ψ).

**N121 `RH.CMStrip.StripLevel.Qlevel_eq_zero_sum_online`** — LevelExplicit:304-317 @ 406163015 · edges: N116 · inline: hPair_line, hPair_of_re_eq_one · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam, ★CMStrip_Qlevel, ★ArgumentPrinciple_Rect, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem Qlevel_eq_zero_sum_online {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ Ψ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hΨ : Differentiable ℂ Ψ)
    (hline : ∀ ρ ∈ zerosIn L a b T, ρ.re = 1) :
    Qlevel L a b T Φ Ψ =
      ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) *
        (starRingEnd ℂ (Φ (ρ.im : ℂ)) * Ψ (ρ.im : ℂ))
```
If moreover every zero in the window has Re ρ = 1, the terms are ord_ρ(Λ)·conj(Φ(Im ρ))·Ψ(Im ρ).

**N122 `RH.CMStrip.StripLevel.boundary_zero_free_unconditional`** — LeftEdge:261-265 @ 406163015 · edges: N118, N102, N119 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Aleft, ★CMStrip_Lam, ★ArgumentPrinciple_Rect, ★CMStrip_Window · forbidden: none
```lean
theorem boundary_zero_free_unconditional {a b T : ℝ} (ha : a ≤ Aleft L) (hb : 7 / 2 ≤ b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0) :
    ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0
```
For a ≤ A_L, b ≥ 7/2, T ≥ 0 and Λ ≠ 0 on the horizontal segments, Λ ≠ 0 on the whole boundary.

**N123 `RH.CMStrip.StripLevel.level_explicit_formula_edges_conductor`** — LevelExplicit:172-201 @ 406163015 · edges: N117, N113, N87 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_DualTail, ★CMStrip_Lam, ★CMStrip_LevelArith, ★CMStrip_LevelInv, ★ArgumentPrinciple_Rect, ★WeilWindow_VonMangoldt, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem level_explicit_formula_edges_conductor {a b T : ℝ} {h : ℂ → ℂ} (hab : a ≤ b) (hb : 9 / 2 < b)
    (ha : a < -1 / 2) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hleft : ∀ s : ℂ, s.re = a → |s.im| ≤ T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x)
    (N₀ : ℕ) (hN₀ : L.D N₀ ≠ 0) (hD : ∀ n < N₀, L.D n = 0)
    (hΓ : ∀ y ∈ Set.uIcc (-T) T, Complex.Gamma ((a : ℂ) + y * I) ≠ 0)
    (hΓ2 : ∀ y ∈ Set.uIcc (-T) T, Complex.Gamma (2 - ((a : ℂ) + y * I)) ≠ 0)
    (hR : ∀ y ∈ Set.uIcc (-T) T, 1 + R L N₀ (2 - ((a : ℂ) + y * I)) ≠ 0)
    (hRd : ∀ y ∈ Set.uIcc (-T) T,
      DifferentiableAt ℂ (fun w => 1 + R L N₀ w) (2 - ((a : ℂ) + y * I))) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ))
              - Complex.log (((L.q / N₀) / (4 * π ^ 2) : ℝ) : ℂ)
              - logDeriv Complex.Gamma (2 - ((a : ℂ) + y * I))
              - logDeriv (fun w => 1 + R L N₀ w) (2 - ((a : ℂ) + y * I))))
```
The same with the left edge in conductor form: under a < −1/2, the first nonzero dual index N₀, and at every point a+iy (y ∈ [−T, T]) Γ ≠ 0 at a+iy and at 2 − (a+iy), 1 + R(2 − (a+iy)) ≠ 0 and 1 + R differentiable there, the left integrand is h(a+iy)·[log(√q/2π) − log((q/N₀)/4π²) − ψ(2 − (a+iy)) − (1 + R)′/(1 + R)(2 − (a+iy))].

**N124 `RH.CMStrip.StripLevel.level_explicit_formula_edges_unconditional`** — LeftEdge:230-242 @ 406163015 · edges: N118, N119, N117 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_Aleft, ★CMStrip_Lam, ★CMStrip_LevelArith, ★CMStrip_LevelInv, ★ArgumentPrinciple_Rect, ★WeilWindow_VonMangoldt, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem level_explicit_formula_edges_unconditional {a b T : ℝ} {h : ℂ → ℂ} (ha : a ≤ Aleft L)
    (hb : 9 / 2 < b) (hT : 0 ≤ T)
    (hhor : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → |s.im| = T → L.Lam s ≠ 0)
    (hh : ∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) :
    2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
      hEdge L a b (-T) h - hEdge L a b T h
        + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
            (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
              - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
        - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
            (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I))))
```
level_explicit_formula_edges with the left-edge hypothesis discharged: for a ≤ A_L, b > 9/2, T ≥ 0, Λ ≠ 0 on the horizontal segments and h differentiable on the rectangle, the same edge-split identity holds.


### Level 9

**N125 `RH.CMStrip.StripLevel.Qlevel_self_re_nonneg`** — LevelExplicit:319-332 @ 406163015 · edges: N121 · inline: none · bundles: CMStrip_StripLevel, CMStrip_StripTarget, ★CMStrip_Lam, ★CMStrip_Qlevel, ★ArgumentPrinciple_Rect, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem Qlevel_self_re_nonneg {a b T : ℝ} (hab : a ≤ b) (hT : 0 ≤ T)
    (hbd : ∀ s ∈ bdry (llc a T) (urc b T), L.Lam s ≠ 0) {Φ : ℂ → ℂ}
    (hΦ : Differentiable ℂ Φ) (hline : ∀ ρ ∈ zerosIn L a b T, ρ.re = 1) :
    Qlevel L a b T Φ Φ =
      ((∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℝ) *
        Complex.normSq (Φ (ρ.im : ℂ)) : ℝ) : ℂ) ∧
    0 ≤ ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℝ) * Complex.normSq (Φ (ρ.im : ℂ))
```
If every zero in the window has Re ρ = 1, then Qlevel with Φ = Ψ equals the real number Σ_ρ ord_ρ(Λ)·|Φ(Im ρ)|², and that number is ≥ 0.

**N126 `RH.CMStrip.StripLevel.exists_level_explicit_formula`** — LeftEdge:244-259 @ 406163015 · edges: N111, N124 · inline: exists_window [LevelExplicit:222-228] · bundles: CMStrip_StripLevel, CMStrip_StripTarget, CMWindow_Level, Theta, ★CMStrip_Aleft, ★CMStrip_Lam, ★CMStrip_LevelArith, ★CMStrip_LevelInv, ★ArgumentPrinciple_Rect, ★WeilWindow_VonMangoldt, ★CMStrip_Window, ★CMStrip_ZerosIn · forbidden: none
```lean
theorem exists_level_explicit_formula {a b : ℝ} (ha : a ≤ Aleft L) (hb : 9 / 2 < b) {T₀ : ℝ}
    (hT₀ : 0 ≤ T₀) :
    ∃ T : ℝ, T₀ ≤ T ∧ T ≤ T₀ + 1 ∧ ∀ h : ℂ → ℂ,
      (∀ x ∈ rect (llc a T) (urc b T), DifferentiableAt ℂ h x) →
      2 * π * I * ∑ ρ ∈ zerosIn L a b T, (analyticOrderNatAt L.Lam ρ : ℂ) * h ρ =
        hEdge L a b (-T) h - hEdge L a b T h
          + I * (∫ y : ℝ in (-T)..T, h ((b : ℂ) + y * I) *
              (Complex.log (((Real.sqrt L.q / (2 * π) : ℝ) : ℂ)) + logDeriv Complex.Gamma ((b : ℂ) + y * I)
                - LSeries ⇑(vonMangoldtOf L.levelArith L.levelInv) ((b : ℂ) + y * I)))
          - I * (∫ y : ℝ in (-T)..T, h ((a : ℂ) + y * I) *
              (-logDeriv (completed L.D L.coeff L.q) (2 - ((a : ℂ) + y * I))))
```
The finite-height explicit formula, unconditionally: for a ≤ A_L, b > 9/2 and T₀ ≥ 0 there is T ∈ [T₀, T₀ + 1] such that for every h differentiable on the rectangle [a, b] × [−T, T] the edge-split identity holds.

## 4. Open inputs → leaves (none)

No leaf is proposed. Every input is one of:
- **Fields of structures that nothing constructs** (all already frozen in unit-2 bundles): `StripLevel.{q_pos, dual_bound,
  fricke}`, `LevelOf.{c_ne, cm_window}`, `Level.{w_nonneg, mass, lam_one, deligne}` (through the 2b `norm_coeff_le`);
  `BrandtTower.{T_one, T_star, T_mul, T_rec, weight_pos, eichler, photon_eigen, photon_level, ramanujan}`. Deligne/Ramanujan
  enters the positivity layer only through `ramanujan` (via the sealed `cusp_norm_bound`, and directly in N54).
  `StripLevel.dual_window` is not used by any node (only by `window_le_N₀`, left in intake). Through `etaCoeff`'s J2 import the
  sealed `StripTarget.a_zero` brings in `StripTarget.{pair, strong, theta_eq}`.
- **Explicit hypotheses of nodes**, kept verbatim: the zero-freeness of Λ on the rectangle's boundary (`hbd`, `hhor`,
  `hleft`; `hleft` is discharged by N119/N124/N126, `hhor` is supplied at a good height by N111/N126); the conductor-form
  conditions of N106/N113/N123 (`hΓ`, `hΓ2`, `hR`, `hRd`; N89 proves `hRd`-type differentiability on Re w > 5/2 where the dual
  series is nonzero, which is not the same hypothesis); summability `hsum'`, `hsumη` in LevelLogDeriv; `hline` (zeros on
  Re = 1) in N121, N125; the Gram/realisation hypotheses `hGram`, `hQ` in N92, N108, N9; the isometry/semigroup hypotheses
  `hiso`, `hgrp` in N10, N11.
- Nothing RH-strength appears as a Prop: the window form's positivity N125 is *conditional* on all zeros in the window lying
  on Re = 1; κ ≤ 1 (N92, N98, N107–N109) is proved for Gram matrices of the pencil, and no node says any Weil form is such a
  Gram matrix (the register's W1 negatives, assessment §3).

## 5. Forbidden constructs, non-ASCII, pipeline traps, Mathlib drift

**Forbidden constructs.** Token scan of every node span and every inline span (column "forbidden" in §3): none. In the
twelve unit files the only hit is `KreinLanger.lean:253` `set_option synthInstance.maxHeartbeats 400000 in` before
`flow_add`, which is in the deferred flow block (§6 J5, §7), not in any node. No `sorry` in code (two docstrings mention the
word: ArgumentPrinciple:19, PencilGaps:17). Every module ends in `#print axioms` lines (dropped by generation) and uses
`import Mathlib` (replaced by targeted imports).

**Non-ASCII and awkward declaration names** (in scope):

| source | proposed | why |
|---|---|---|
| `CMStrip.StripLevel.N₀_ne_zero` (LeftEdge:72, N79) | `RH.CMStrip.StripLevel.N0_ne_zero` | subscript in a name (unit 2 renamed `ι` → `iota`) |
| `LocalWeil.T_rec'` (LocalWeil:160, N40) | `RH.LocalWeil.T_rec_nat` | a prime would land in the file and module name `Thm_RH_LocalWeil_T_rec'`; the planner has not tested whether lake accepts that (guess) — rename is the safe choice ▸ Tom |
| `CMStrip.window_le_N₀` | — | left in intake |

Non-ASCII binders in statements (`ρ`, `Φ`, `Ψ`, `ℓ`, `N₀`, `T₀`, `e₀`, `hΓ`, `hN₀`, `hsumη`, …) are kept, as in units 2 and 4.

**Pipeline traps.**
- **Graph misses (rfl lemma consumed by `simp`, absent from `valueDeps`):** `BrandtTower.ip_def` (2b node) is used by text in
  `pen_zero_left` (PontryaginPencil:79, N31), `pen_zero_right` (PencilGaps:281, inline in N81), `ip_sum_smul_right`
  (LocalWeil:62, inline in N90), `ip_sum_right` (LocalWeil:69, inline in N91). The edges are listed in §3 by hand; the
  generator must carry them (unit 2 hit the same lemma). The `llc_re`/`llc_im`/`urc_re`/`urc_im` and `levelArith_apply` simp
  lemmas *are* in `valueDeps`; they sit in their bundles.
- **Theorems cited by definitions (J2):** five bundles (§2).
- **Theorems cited by statements:** N94 and N100 mention `finite_zeros_rect` (N71) in their statements (`(finite_zeros_rect hf
  hf0 z w).toFinset`), so their stubs import N71's stub (Thm → Thm). Same as unit 4's P2.
- **Cross-unit duplication:** the sealed `Solutions/S_RH_CMStrip_StripLevel_F_differentiableOn.lean` carries private copies
  of `a_zero`, `norm_le_sq`, `rate_pos`, `exp_term`, `theta_bound`, `theta_continuousOn`, `tail_mellin`,
  `mellin_indicator_Ioi_one`, `completed_eq_mellin`, `completed_differentiable`; unit 3 promotes all but `completed_eq_mellin`
  to nodes (N41–N46, N69, N70, N82). §6 J3.
- **Promoted out of other modules:** `StripLevel.F_eq_LSeries` (N93; unit 2 left it in intake), eleven Theta helpers (N41–N46, N68–N70, N82, N83), six
  BrandtTower `ip_*`/`mass` lemmas (N23–N28; unit 2 left them in intake), `FreeItems.logDeriv_F_conductor` (N106; FreeItems
  is a unit-5 source in §0.2). Inlined from other modules: `BrandtProbe.Window.{inverse_window_bound_exp,
  inverse_window_bound_of_le, pt, sumsq}` (in N75), `Window.inverse_window` (in N14), `BrandtTower.{ip_add_left, ip_sub_left,
  cusp_add_photon, ip_cusp_photon, ip_photon_cusp}`, `Theta.ThetaAux.{summable_term, integrableOn_tail, completed_eq_mellin}`.

**Mathlib drift at 0df444a.** Two independent checks, both run read-only against the pinned oleans
(`rh-lean/.lake/packages/*/.lake/build`, Lean v4.33.1 binary, scratch files outside the repository):
(1) every Mathlib constant occurring in the elaborated statements and proofs of all 332 in-scope declarations (1,871
constants, collected by a metaprogram on the built source tree) was `#check`ed at the pin; (2) every dotted or underscored
identifier in the source text of the seventeen files involved (1,249 tokens) was `#check`ed at the pin and at the source
Mathlib, and the pin-only failures kept. Both give the same five names:

| source name | used at | at the pin | note |
|---|---|---|---|
| `eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE` | ArgumentPrinciple:416 (N1) | absent | use `mem_codiscreteWithin_iff_forall_mem_nhdsNE` after unfolding `EventuallyEq`/`Filter.Eventually` (as Mathlib's own `Meromorphic/IsolatedZeros.lean:140` does at the pin); confirms the unit 4 finding |
| `logDeriv_fun_mul` | LevelExplicitEdges:199, 201, 297, 299 (N114, N113); FreeItems:697, 701, 704 (N106) | absent | the pin's `logDeriv_mul` *is* the fun-form (`logDeriv (fun z => f z * g z)`); same hypotheses in the same order |
| `logDeriv_fun_prod` | ArgumentPrinciple:326 (N84) | absent | the pin's `logDeriv_prod` is the fun-form (`∏ i ∈ s, f i ·`) |
| `logDeriv_fun_comp` | LevelExplicitEdges:224 (N87); FreeItems:680, 691 (N106) | absent | the pin has only `logDeriv_comp` (`f ∘ g` form); needs `Function.comp_def` |
| `logDeriv_neg` | LevelExplicitEdges:223 (N87) | absent | no equivalent; a 2-line local lemma (`funext; simp [logDeriv_apply, neg_div_neg_eq]`, the source Mathlib's own proof) or a rewrite through `deriv` |

Same name, changed statement: `logDeriv_mul` at ArgumentPrinciple:324 (N84) and LevelLogDeriv:341 (N89) is used in the
source's Pi-form (`logDeriv (f * g)`), which at the pin is the fun-form; N84 first rewrites to the Pi-form with a `show … =
… from rfl`, which may simply be dropped; N89 passes `(f := …) (g := …)` explicitly and should elaborate by defeq (guess,
untested). The remaining pin-only constants in check (1) are instance-path internals that the source text never names
(`AddMonoid.toAdd`, `Monoid.toMul`, `Int.instPartialOrder`, `Int.instPreorder`, `instOneENat`, `instZeroENat`,
`PolynormableSpace.continuousSMul`, one private `Real.le`, two Mathlib `_simp_` auxiliaries); they are re-synthesised at
elaboration and are not renames. Whether each patched proof elaborates at the pin is a Gate B matter: no build was run in
rh-lean.

## 6. Judgement calls (Tom may flip any)

- **J1, the helper layer.** Applying unit 2b's rule (a lemma inlined in ≥2 solutions becomes a node) to the 72 primary nodes,
  iterated to a fixed point on the Stage 1 graph, promotes 54 helpers (N15–N46, N58–N70, N79–N83, N93, N99, N118, N119; N80 among them, which J2 needs anyway). 22 of them are 1–3 lines (`ip_smul_right`, `T_pow_zero`, `D_zero`, the `pen_*` linearity
  lemmas, …). Alternative: keep helpers of ≤3 lines duplicated inline and promote only the rest (−22 nodes). The plan follows
  2b as written.
- **J2, theorems used as data in definitions.** `etaCoeff`, `levelArith`, `levelInv`, `zerosIn`, `Aleft` have bodies that cite
  theorems, and 22 statements use them. Options, as in unit 4: (i) the bundle imports the cited `Theorems/` stubs (a new edge
  type Definitions → Theorems) and its Gate A waits until those are sealed, so no bundle ever carries `sorryAx`; (ii) carry the
  cited proofs inside the bundles as Def-embedded theorems (for `levelArith` that would duplicate the 2b node
  `norm_coeff_le` and its helper `norm_coeff_le_deligne`). The planner recommends (i); §8's three waves are its consequence.
  Unit 4 needs the same decision for its D11; one ruling should cover both.
- **J3, cross-unit duplication.** Promoting the Theta helpers and `completed_differentiable` leaves the sealed
  `S_RH_CMStrip_StripLevel_F_differentiableOn` with private copies of nine of them. Options: (a) regenerate that solution to
  import the new stubs and re-seal it (one more `node/` branch, the 2b pattern); (b) accept the duplication across units and
  apply the 2b rule within a unit only. The plan assumes (a) but does not schedule it.
- **J4, scope edges.** Promoted into this unit although their files belong elsewhere: `FreeItems.logDeriv_F_conductor`
  (N106: the conductor term of F′/F, needed by N113; FreeItems is listed under unit 5), `StripLevel.F_eq_LSeries` (N93), the
  BrandtTower `ip_*` algebra (N23–N28), the Theta helpers. `LSeriesSummable_levelInverse` (N75) and `vonMangoldtOf_window`
  (N14) are promoted although single-use (each would otherwise drag 50–115 lines of BrandtProbe/Window material into its one
  consumer).
- **J5, the Krein–Langer flow block deferred.** `ham_comm_T`, `ham_comm_W`, `W_ip_isometry`, `W_pen_isometry`, `opM*`,
  `hamTower`, `flow*`, `flowV*`, `toE_flowV`, `exp_apply_of_ker`, `flow_coefficient_bound`, `brandtFlow_*` (35 declarations) stay in intake:
  `flow_add` (KreinLanger:253) needs `set_option synthInstance.maxHeartbeats 400000`, which CLAUDE.md forbids in a solution (the
  planner reads "raising maxHeartbeats" as covering `synthInstance.maxHeartbeats`; guess), and `hamTower`'s body cites
  `opM_isSymmetric` and `ham_selfAdjoint_ip` (J2 again). Options: test at the pin whether `flow_add` elaborates without the
  raise, then add the block as a follow-up; or leave it. The four `W`/`ham_comm` lemmas are standard and could be taken now ▸ Tom.
- **J6, Weil-form statements deferred to unit 5.** `PencilGaps.{windowPositive_*, evenSectorPositive_*, oddSectorPositive_*,
  L_ne_zero_of_windows_of_eichlerGram, exists_vec_ip_self}`, `KreinLanger.windowPositive_of_eichlerRealisation`,
  `WeilWindow.{primeTermOf_window, brandt_primeTerm_window, L_ne_zero_of_windows}` are stated on WeilParity/WeilWindow
  objects (`IsTest`, `conv`, `weil`, `weilOf`, `WindowPositive`, `WeilCriterionOf`) that no other unit-3 statement needs; the
  diagonal ones are equivalent to their conclusions (PencilGaps' own `*_iff_exists_eichlerGram`). They belong with the
  Weil-sectors unit. `PencilGaps.riemannHypothesis_of_eichlerGram_sectors` concludes `RiemannHypothesis` (out by the ruling).
  `LocalWeil.{OddWindowPositive, orbitVec, FrickeParityGram, orbitVec_frickeOdd, oddSectorPositive_windows_of_frickeParityGram}`
  are the untested recipe (out by the ruling).
- **J7, thin endpoints dropped.** Left in intake although proved: `level_explicit_formula_simple`,
  `level_explicit_formula_edges_simple` (multiplicity-1 corollaries), `hEdge_intervalIntegrable`,
  `hEdge_integrable_of_boundary_zero_free`, `continuousOn_logDeriv_Lam_horizontal` (integrability of the horizontal edges,
  used by nothing), `logDeriv_Lam_right_real` (`Complex.log` → `Real.log` restatement), `Lam_ne_zero_of_small_re` (N110 minus
  `A ≤ −1`), `gamma_pair_shift`, `window_le_N₀`, `pen_photonFree_nonneg` (literally N6), `pen_row_nonneg`,
  `pen_row_hecke_nonneg` (4-line corollaries of N6 on `RowFamily` rows; taking them would add `Def_RH_BrandtProbe_RowFamily` as
  an import). Any can be added on request.
- **J8, promotions against the ≤10-line rule.** 25 primary nodes have ≤10 lines. They are promoted because they are
  endpoints (N12, N55, N57, N74, N98, N107, N109, N115, N122), are cited in a definition body (N71, N85, N101), are unit-4
  prerequisites (N71, N100), carry a large single-use subtree (N75), or have several consumers or are cross-file and named in
  the source's item lists (N3, N7, N48, N50, N51, N53, N56, N73, N97, N104, N112).
- **J9, namespaces.** Source namespaces kept under `RH.` (`RH.ArgumentPrinciple`, `RH.CMStrip`, `RH.CMStrip.StripLevel`,
  `RH.CMWindow.Level`, `RH.BrandtTower`, `RH.PencilGaps`, `RH.LocalWeil`, `RH.KreinLanger`, `RH.WeilWindow`, `RH.FreeItems`,
  `RH.Theta.ThetaAux`), matching unit 2's committed names. `NegPlaneG`, `gramForm`, `matForm`, `gram_noNegPlane`,
  `le_one_negEigen_of_noNegPlane`, `card_negEigen_le_one` are generic but live in `RH.BrandtTower`; if they go to `ForMathlib/`
  they should move (unit 4 J5).
- **J10, read-back size.** 126 statements is more than one auditor pass should carry; the planner suggests three blind
  read-backs by cluster, (a)+(c), (b), (d), as unit 2 did.

## 7. Left in intake (82 declarations in the twelve unit files)

- **DualConductor (2):** `gamma_pair_shift`, `window_le_N₀` (J7).
- **LevelExplicitEdges (4):** `logDeriv_Lam_right_real`, `continuousOn_logDeriv_Lam_horizontal`, `hEdge_intervalIntegrable`,
  `hEdge_integrable_of_boundary_zero_free` (J7).
- **LevelExplicit (2):** `level_explicit_formula_simple`, `level_explicit_formula_edges_simple` (J7).
- **LeftEdge (1):** `Lam_ne_zero_of_small_re` (J7).
- **PencilGaps (14):** the Weil-form block (11, J6), `riemannHypothesis_of_eichlerGram_sectors` (ruling), `brandtTower` (def,
  body cites `Op_isSymmetric`) and `brandt_coefficient_bound` (the unitary bound of any self-adjoint tower; it needs
  TowerEvolution and adds nothing Brandt-specific).
- **KreinLanger (37):** the flow block (35, J5), `W_sq` (the field `T_level_sq` restated), `windowPositive_of_eichlerRealisation`
  (J6).
- **LocalWeil (8):** `pen_photonFree_nonneg`, `pen_row_nonneg`, `pen_row_hecke_nonneg` (J7); `OddWindowPositive`, `orbitVec`,
  `FrickeParityGram`, `orbitVec_frickeOdd`, `oddSectorPositive_windows_of_frickeParityGram` (ruling).
- **WeilWindow (9):** `primeTermOf`, `primeTermOf_window`, `archTermOf`, `weilOf`, `WeilCriterionOf`, `WindowPositive`,
  `rowCoeff`, `brandt_primeTerm_window`, `L_ne_zero_of_windows` (J6; unit 5).
- **TowerEvolution (5):** `evolution`, `evolution_coe`, `coefficient_bound`, `LemmaA`, `signal_isBigO_of_lemmaA` (only the
  deferred flow block needs them; `LemmaA` is a unit-5/κ-era named input).
- No declaration is left in intake for `sorryAx`: none in scope prints it.

## 8. Order, files, gates

**Prerequisite.** Unit 2b's statements merged (Gate A of `replan/unit2-helpers`): 5 of its stubs are edges here, and its
`norm_coeff_le` must be *sealed* before the `LevelArith` bundle (J2(i)).

**Waves (forced by J2(i)).**
1. **Wave 1, Gate A:** the 13 bundles without theorem citations (Rect, Window, Lam, Qlevel, DualTail, VonMangoldt, Pencil,
   NegPlaneG, NegPlane, GramForm, Ham, Kernel, Realisation), `EtaCoeff` (cites only a sealed node), and the 104 statements
   that use none of LevelArith/LevelInv/ZerosIn/Aleft: all of levels 0–5 except N65, N66, N75, N80, N97, N103, N104, N105, plus
   N110, N111, N113 at level 6. Gate B for these in §3 order (levels 0→6), one `node/<id>` branch each. The J2-cited theorems
   N41, N71, N85, N101, N110 are among them.
2. **Wave 2, Gate A:** bundles LevelArith (after N41 and 2b `norm_coeff_le` are sealed), ZerosIn (after N71, N85, N101),
   Aleft (after N110); the 15 statements N65, N66, N75, N80, N97, N103, N105, N112, N115, N116, N118, N119, N121, N122, N125.
   Gate B in level order.
3. **Wave 3, Gate A:** bundle LevelInv (after N80 is sealed); the 7 statements N104, N114, N117, N120, N123, N124, N126.
   Gate B in level order.

Under J2(ii) the waves collapse into one. Option (c) of §0 is wave 1 restricted to clusters (a) and (d) (64 statements, 8
bundles: Rect, Pencil, NegPlaneG, NegPlane, GramForm, Ham, Kernel, Realisation, and none of the CMStrip ones).

**Branches.** One `replan/<topic>` branch per wave (statements and bundles only, `scripts/lock-update.sh`, blind read-back,
Tom's merge), then one `node/<id>` branch per node; `sealed/<id>` tags. J3(a), if chosen, is one extra `node/` branch for
`RH_CMStrip_StripLevel_F_differentiableOn`.

**Files that move `raw/ → processed/` after the unit:** `ArgumentPrinciple.lean`, `LevelLogDeriv.lean`,
`PontryaginPencil.lean` (every declaration is a node, an inline helper or a bundle definition). The other nine unit files
keep leftovers (§7) and stay in `raw/` until those are processed or recorded `dropped`. Out-of-unit files touched by
promotions (Theta, StripLevel, BrandtTower, FreeItems, Window) stay where they are.

**Not produced here:** the rendered graph `dag/graphs/unit3_*.svg`, the stubs, `nodes.yaml` entries, ledger rows (all
`replan/` work after Tom's confirmation).

## 9. Count

126 nodes, all tier Theorem (72 primary, 54 helper) · 0 leaves · 18 new Def bundles (31 definitions/abbrevs, 5 rfl simp
lemmas, 0 instances; 3 shared with unit 4's plan: Rect, Window, NegPlaneG; 5 with theorem-citing bodies, J2) · 8 reused
unit-2 bundles · 85 distinct inlined helpers · edges into unit 2: 5 sealed nodes, 5 unit-2b statements · 82 declarations of the
twelve unit files left in intake · axiom census 321/321 standard, 0 `sorryAx` · 5 Mathlib names absent at the pin (+1 same-name
change) · 2 renames · largest assembled solutions ≈ 70–125 lines (N75, N77, N83, N106, N84, N86).

**Not verified by the planner:** that any patched proof elaborates at the pin (no build in rh-lean); that `T_rec'` would in fact
break a module name; that `synthInstance.maxHeartbeats` counts as a forbidden raise; graph misses other than `ip_def`
(the text check only looks for theorem names inside `simp`/`rw` lists); the prose readings (the blind read-back is their check).
