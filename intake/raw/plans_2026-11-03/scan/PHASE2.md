# Phase 2: feed and hidden-pair tests (2026-11-03)

Tom: "some of the hidden pairs are interesting for the U map". Tests were run with one Lean process at a time
(`lake env lean`, no `lake build`). Verdicts: **confirmed** (the Lean statement type-checks and is proved), **fails**
(refuted or `exact?` cannot close it), **only-reroutes** (the feed moves the open hypothesis elsewhere, or is implied by it).

Files:
- `check_feeds.lean`: every test below that needs only built modules. `lake env lean intake/raw/plans_2026-11-03/scan/check_feeds.lean`
  gives no error and no `sorryAx`; every `#print axioms` is `[propext, Classical.choice, Quot.sound]`.
- `check_exact.lean`: the three `exact?` attempts (expected to fail).
- Three tests need an intake file, which is not a module; recipe at the end.

**Nothing here discharges an open hypothesis unconditionally.** No test produced a hypothesis-free
`PhotonFreePositivity`, `WidenCore n` or `RiemannHypothesis`.

## Priority block (the U map)

### (a) Pair 9: `riemannHypothesis_of_photonFreeEvenSector` vs `riemannHypothesis_of_eichlerGram_sectors`: confirmed, one direction; only-reroutes as a U map
They are not the same statement. The map is the Eichler Gram hypothesis implying the photon-free even-sector hypothesis:

```lean
theorem ip_re_nonneg {p : ℕ} (B : BrandtTower p) (v : Fin B.H → ℂ) : 0 ≤ (B.ip v v).re   -- eip = Σ |v i|² / w i, w i > 0
theorem hpf_of_hGe {p : ℕ} (B : BrandtTower p) (ve : (ℝ → ℝ) → (Fin B.H → ℂ))
    (hGe : ∀ g, IsTest g → (∀ u, g (-u) = g u) → weil (conv g g) = (B.ip (ve g) (ve g)).re) :
    ∀ g, IsTest g → (∀ u, g (-u) = g u) → RH.Thesis.poleMoment g = 0 → 0 ≤ weil (conv g g)
theorem rh_of_eichlerGram_even {p : ℕ} (B : BrandtTower p) (harch : ∀ g, IsTest g → ArchIntegrable (conv g g))
    (ve : …) (hGe : …) : RiemannHypothesis :=
  RH.Hub.leaf_iff_mathlibRH.mp (RH.Hub.leaf_iff_photonFree.mpr
    (RH.ConnectLeeYang.photonFreePositivity_of_evenSector harch (hpf_of_hGe B ve hGe)))
```
Consequences:
1. The even half of the Eichler Gram hypothesis alone (with `harch`) gives RH. `hW : WeilCriterion` and the odd sector `hGo` in
   `riemannHypothesis_of_eichlerGram_sectors` are redundant.
2. The map `ve` is **not required to be linear**. The existing `PencilGaps.evenSectorPositive_iff_exists_eichlerGram` says
   `EvenSectorPositive ↔ ∃ ve, hGe` for ANY `B` with `0 < B.H`. So `hGe` is the positivity statement itself, with no content
   beyond it. It is not a `CascadeBridge.U`, which needs linearity, `vis`, `U_T` and the sign `weilForm = −B(U,U)`.
3. Converse (PFP ⟹ a linear `U` into a Brandt level) is the missing U map. Nothing in the pair supplies it.

### (b) Pair 16: `kernel_card_negEigen_le_one` vs `orbitGram_card_negEigen_le_one`: confirmed (instance); the Weil-side identity is not testable without `U_weil`
The Brandt-orbit statement is the Krein-Langer kernel statement for the orbit `U t = T(ℓ^⌊t⌋₊)`, `e₀ = v`, `t i = i`:
```lean
theorem orbitGram_of_kernel {p : ℕ} (B : BrandtTower p) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (v : Fin B.H → ℂ) (m : ℕ) :
    ∃ hQ : (Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v)).IsHermitian,
      (Finset.univ.filter fun i => hQ.eigenvalues i < 0).card ≤ 1 := by
  have h := RH.KreinLanger.kernel_card_negEigen_le_one B ℓ hℓ hℓp hH
    (fun t => Matrix.mulVecLin (B.T (ℓ ^ ⌊t⌋₊))) v (fun i : Fin m => ((i : ℕ) : ℝ))
  have e : RH.KreinLanger.kernelMat B ℓ (fun t => Matrix.mulVecLin (B.T (ℓ ^ ⌊t⌋₊))) v (fun i : Fin m => ((i : ℕ) : ℝ))
      = Matrix.of fun j k : Fin m => B.pen ℓ (B.T (ℓ ^ (j : ℕ)) *ᵥ v) (B.T (ℓ ^ (k : ℕ)) *ᵥ v) := by
    ext j k; simp [RH.KreinLanger.kernelMat, Nat.floor_natCast]
  rw [e] at h; exact h
```
Both sides are the pencil form `pen ℓ u v = 4ℓ⟨u,v⟩ − ⟨T_ℓ u, T_ℓ v⟩` on a Gram matrix of a Hecke orbit, so `LocalWeil.orbitGram…` is a corollary of Krein-Langer.
The identity that would link it to the Weil side is `ConnectWeil.gram x φ i j = (B.pen ℓ (u i) (u j)).re` for a linear
`u i = U (φ i)`. That is `U_weil` restricted to a span (M10 in STITCHES). **Caveat, not tested:** `gram x φ` carries every
prime ≤ x (`primeBilin x`), while `pen ℓ` carries one prime ℓ. The match is with the level's full Hodge form `B`, not a single
pencil, so the one-prime orbit Gram is only a piece.

### (c) Pairs 1/5/12: `QuaternionAlgebra.nrd` vs `DLadder.Four`: confirmed (the API matches); the level-p absorption statement is writable, not provable here
```lean
theorem nrd_eq_normSq (q : ℍ[ℚ]) : QuaternionAlgebra.nrd q = Quaternion.normSq q      -- FLT nrd on ℍ[ℚ,-1,-1] is the D=4 file's norm
-- DLadderFour already has: normSq_hq, nrm_cast : (nrm x : ℚ) = normSq ↑x, phi0_det : det (phi0 σ τ hst q) = normSq q
def HurΛ : Submodule ℤ ℍ[ℚ] := …Hur…       -- the Hurwitz order as a ℤ-submodule
theorem HurΛ_isOrder : QuaternionAlgebra.IsOrder (a := (-1 : ℚ)) (b := (-1 : ℚ)) HurΛ   -- one_mem, mul_mem, spanTop, fg
```
So the Hurwitz order of `DLadder.Four` is an `IsOrder` in FLT's sense, and FLT's class-set / Hecke API
(`ClassSet`, `primeHeckeSet`, `normIdeal`, `heckeKernel`) applies to it. The D=4 absorption object for any FLT order is written as
```lean
noncomputable def ZOrder {a b : ℚ} (Λ : Submodule ℤ ℍ[ℚ, a, b]) (s : ℂ) : ℂ :=
  ∑' x : {x : ℍ[ℚ, a, b] // x ∈ Λ ∧ x ≠ 0}, (((QuaternionAlgebra.nrd (x : ℍ[ℚ, a, b]) : ℚ)) : ℂ) ^ (-s)
def HurwitzAbsorption : Prop := ∀ s : ℂ, 2 < s.re →
  ZOrder (a := (-1 : ℚ)) (b := (-1 : ℚ)) HurΛ s = 24 * (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s * riemannZeta (s - 1)
```
`HurwitzAbsorption` follows from `card_S_eq_vendored : #S(n) = 24 Σ_{d|n, d odd} d` and is **written, not proved**.

What the statement becomes at level p: for a maximal order O in the quaternion algebra ramified at {p, ∞}, the single-order
`ZOrder O` is not a pure ζ product once the class number exceeds 1. Only the mass-weighted class sum Σ_i w_i⁻¹ Z(I_i⁻¹ I_j)
is Eisenstein, and equals (1 − p^(1−s)) ζ(s) ζ(s−1) up to the mass. That is the photon row-sum `Σ_j B_ℓ(i,j) = ℓ+1`, the field
`photon_eigen` of `BrandtTower`. The cusp part carries Hecke L-functions, not ζ, which is the §8 negative (ζ lives on the photon).
Missing for the level-p version: an explicit maximal order for ramification at p (FLT has `IsOrder` but no construction), the class sum
(FLT's `ClassSet` is adelic and has no theta series), and the mass formula. For p = 2 the ℤ-lattice (Hur, nrd) is class number 1, so
the statement is single-order.

### (d) `B_U_heckeW`, `poleMoment_heckeW` against `CascadeBridge.U_T`: confirmed as consequences of `U_T`; does not feed it (fails as a feed)
```lean
theorem bridge_B_U_heckeW (CB : CascadeBridge) (i : CB.ι) (x : ℝ) (hx : 1 < x) (p : ℕ) (hp : p ∈ (CB.L i).primes)
    (g h g' h' : CB.vis i x) (hg' : (g' : ℝ → ℝ) = heckeW p g) (hh' : (h' : ℝ → ℝ) = heckeW p h) :
    (CB.L i).B (CB.U i x g') (CB.U i x h) = (CB.L i).B (CB.U i x g) (CB.U i x h') := by
  rw [CB.U_T i x hx p hp g g' hg', CB.U_T i x hx p hp h h' hh']; exact (CB.L i).T_selfAdj p hp _ _
theorem heckeW_photonFree (p : ℕ) (hp : 0 < p) (hg : IsWindow x g) (hM : poleMoment g = 0) : poleMoment (heckeW p g) = 0
```
- `NatData.B_U_heckeW` takes a `NatData`, whose field `T_U` is the same shape as `CascadeBridge.U_T`
  (`T_U` also assumes `IsWindow x (heckeW p g)`). So it is U_T ⟹ B_U_heckeW. The arrow does not run the other way: it assumes what `U_T` provides.
- `poleMoment_heckeW` shows `heckeW p g` is photon-free when `g` is, which is what the `vis` window condition needs for `h`. The
  remaining condition, that `heckeW p g` is again a window of level x (support shifts by log p), is exactly the extra hypothesis of `T_U`.
- Reasoning, not verified in Lean: a GNS-built `U` gets `U_T` only if `T_p` is well defined and bounded on the quotient, which needs
  `RamanujanBound`, and `T_p` self-adjoint needs `HeckeSelfAdjointW`. So `U_T` for the GNS map is the `CompanionUnitary` statement (RH-strength).

## Remaining Phase 2 tests

### PhotonFreePositivity
| feed | verdict | note |
|---|---|---|
| `photonFree_of_leeYang_stages` | confirmed (composition), only-reroutes | PFP from hypotheses `ha, hL, hL2, hLζ, hconv`. `hconv` (the stages converge locally uniformly to an `L` that vanishes at the ζ zeros) is the open input; the sealed `riemannHypothesis_of_leeYang_stages` is in the same position. |
| `weilHodgeIndex_iff_photonFree` | confirmed (equivalence), only-reroutes | `WeilHodgeIndex ↔ PFP` by `simp only [not_lt, neg_nonpos]`: the same inequality in Hodge-index dress. |
| `exact?` on `PhotonFreePositivity`, `WidenCore 2`, `RiemannHypothesis` (`check_exact.lean`, hub / Lee-Yang / widen-core / ConnectWeil / NaturalHodge in scope) | fails | as expected: no unconditional closure in scope. |

```lean
theorem photonFree_of_leeYang_stages (a) (ha : ∀ p, p.Prime → a p ^ 2 ≤ 4 * p) (L) (hL : AnalyticOnNhd ℂ L {s | 1/2 < s.re})
    (hL2 : L 2 ≠ 0) (hLζ : ∀ s, 1/2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L atTop {s | 1/2 < s.re}) : PhotonFree.PhotonFreePositivity :=
  RH.Hub.leaf_iff_photonFree.1 (RH.Hub.leaf_iff_mathlibRH.2 (RH.LeeYangHurwitz.riemannHypothesis_of_leeYang_stages a ha L hL hL2 hLζ hconv))
```

### The widen core
Statements read first; `RH.Bet` verified by compiling a scratch copy of `Bet.lean` (recipe below).

| feed | what its hypotheses are | verdict |
|---|---|---|
| `widenCore_of_galerkin(_all)` (Vendor.Nov01.ConnectWeil) | `hmat : ∀ N, PFMat n (φ·)` (non-negativity of `A₀` on `c^⊥` for a fixed window family) and `hdense` (every pole-free window is a `weilForm`-limit of pole-free combinations) | only-reroutes |
| `Bet.pfAt_of_S3` / `S3_iff_pfAt` | `S3 x T`, proved `⟺ PFAt x` at `T ≥ Tcut x` | only-reroutes (an equivalence) |
| `Bet.pfAt_of_IR_nonneg` | `0 ≤ IR x T g` for all pole-free windows: the local form, strictly stronger | only-reroutes (stronger) |
| `Bet.pfAt_of_S1_S2` | `LeakAt x T` (S2) | fails: `Bet.bet_S2_fails : ∃ T0 > 0, ∀ x ≥ exp 8, ∀ T ≥ T0, ¬ LeakAt x T`, so the hypothesis is refuted for every large level and cut; the implication is sound but vacuous at the strength it needs |

```lean
-- the Galerkin hypothesis hmat is IMPLIED by the conclusion it is meant to prove (so it is no weaker than a finite shadow of WidenCore n):
theorem hmat_of_widenCore {n : ℕ} (φ : ℕ → ℝ → ℝ) (hφ : ∀ k, IsWindow ((n : ℝ) + 1) (φ k)) (h : RH.ConnectWeil.WidenCore n) :
    ∀ N : ℕ, RH.ConnectWeil.PFMat (n : ℝ) (fun i : Fin N => φ i) :=
  fun N => (RH.ConnectWeil.widenCore_iff_allSpans_all_vendored n).1 h N _ (fun i => hφ i)
```
`hmat` is therefore a necessary condition of the target, and `hdense` is a density statement: together they are the target, nothing smaller.

### FoldStep: fails (RH-equivalent)
Recipe in `FoldDoorCopy`: `foldStep_iff_rh` has axioms `[propext, Classical.choice, Quot.sound]`; `example : FoldStep := by exact?` fails.
All proved fold_door lemmas live at D > 4 (`rungDefinite_of_mem_Ioc_four_five`, `rungDefinite_gt_four_iff`). Proved:
```lean
theorem foldStep_hyp_at_four : ∀ D' : ℝ, 4 < D' → D' ≤ 4 + 1 → RungDefinite D'     -- the hypothesis of FoldStep at D = 4 is discharged
def FoldStepAtFour : Prop := ∃ ε : ℝ, 0 < ε ∧ ∀ D'' : ℝ, 2 < D'' → 4 - ε < D'' → D'' ≤ 4 → RungDefinite D''
theorem foldStepAtFour_of_foldStep (hF : FoldStep) : FoldStepAtFour
```
So the hypothesis of `FoldStep` is unconditional at `D = 4`, and the first step of the induction is the single statement
`FoldStepAtFour`: definiteness extends a little below 4. No feeder gives it.

### EichlerCorrespondence: fails (no feeder); only-reroutes for the nearest candidate
The scan found no theorem concluding it. The nearest candidate, `CMWindow.Level.norm_coeff_le_deligne`, depends on the `Level` field `deligne`, which is an input. Level-form test:
```lean
def EichlerLevelForm … : Prop := ∀ ℓ ∈ primes, ∀ v lam, v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ f, lam = L.lam f ℓ
theorem ramanujan_of_levelForm … (hE : EichlerLevelForm L m B primes) (hprime : ∀ ℓ ∈ primes, ℓ.Prime) … : |lam| ≤ 2 * Real.sqrt ℓ
```
This gives `ramanujan_of_eichler`'s conclusion with `ESWeilDatum` replaced by a `Level` (Deligne as an input), and the hypothesis is still the correspondence itself.

### SpecZCohomology: only-reroutes
`pfp_of_specZ : SpecZCohomology → PhotonFreePositivity` (`weilForm = ‖U g‖^2 ≥ 0`, `positivity`). The feeders `gns_basic` and `exists_sqNorm_iff_nonneg` assume `∀ w, 0 ≤ B w w`, which for `B = weil` on photon-free windows is PFP. The GNS construction therefore only converts PFP into the structure and does not prove it.

## Hidden pairs, remaining
| pair | connection | verdict |
|---|---|---|
| 2: `Doubling.F16` / `D16Rung.thetaPairMF` | `thetaPairMF = Doubling.E8` (Θ_{E8}² is Eisenstein `E_8`), via `thetaE8MF_eq_E4_vendored` and `E4_mul_E4` | confirmed (recipe below); not a U-map piece |
| 3: `riemann_hypothesis_hec` / `weil_stepanov` | `weil_stepanov_of_hec`: `hec` implies `weil_stepanov` for `m ≥ 3`. `hec` is stronger (5m√q vs 8m(√q+1), `q > 6m` vs `16m² ≤ q`) | confirmed; no feed to the char-0 Stepanov gap |
| 4: `primeCos` / `dirichletKernel` | `primeCos lam y τ = dirichletKernel y (τ / lam)` | confirmed |
| 17: `combAt` / `combEnergy` | `combEnergy x g = 2 * combMass x * ∫ g² − 2 * combAt 1 x g` | confirmed |
| 18: `LPMargin.logDeriv_phi_hasSum` / `re_logDeriv_phi_half_split` | the same `phi s = Λ(2s−1)/Λ(2s)` (`phi_same : … = phiTri := rfl`); the first is φ′/φ on Re s > 1 as a Λ(n)(n−1)n^{−2s} series, the second on Re s = ½ as ψ and ζ′/ζ(1+2ir). Different lines; glue by continuation not proved | confirmed (same φ), glue open |

The identities for pairs 4 and 17 say the golden-kernel, arch-enclosure, band_hM and digamma_fix areas share one prime comb.

## Recipes for the tests that need an intake file
Run each in turn, one process; the copies are scratch and were deleted afterwards.
```
cp intake/raw/plans_2026-11-03/fold_door/FoldDoor.lean S.lean   # then append foldStep_hyp_at_four … as above and the #print axioms lines
cp intake/raw/plans_2026-11-01/bet/Bet.lean S.lean              # append: #print axioms RH.Bet.pfAt_of_S1_S2 / S3_iff_pfAt / pfAt_of_IR_nonneg / bet_S2_fails
(echo "import Vendor.Nov02.CascadeBridge"; cat intake/raw/plans_2026-10-31/doubling/Doubling.lean; cat <<'EOF2'
theorem thetaPair_eq_E8 : RH.CascadeBridge.D16Rung.thetaPairMF = Doubling.E8 := by
  unfold RH.CascadeBridge.D16Rung.thetaPairMF
  rw [RH.CascadeBridge.D16Rung.thetaE8MF_eq_E4_vendored]; exact Doubling.E4_mul_E4
EOF2
) > S.lean ; lake env lean S.lean
```
Results: `Bet` theorems and `FoldDoor` theorems print `[propext, Classical.choice, Quot.sound]`; `thetaPair_eq_E8` too.
