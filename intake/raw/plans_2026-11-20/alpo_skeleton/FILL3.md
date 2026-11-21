# alpo_skeleton, third pass: their `core_gm` taken down onto our objects (2026-11-21)

Files: `Core.lean` (namespace `RH.AlpoSkeleton.Core`, imports `Skeleton`), `Core.out`, `build_core.sh`.
Build (repository root): `sh intake/raw/plans_2026-11-20/alpo_skeleton/build_core.sh` (compiles `Skeleton.lean` into
`.lake/alpo_skeleton_scratch/Skeleton.olean` when it is missing or older than the source, about 35 s, then `Core.lean`,
about 25 s); `... build_core.sh deps` first reruns `build.sh deps`. Output `Core.out`: two `declaration uses sorry` warnings
(`host_on_windows`, `unit_bound_on_windows`), no errors, then `#print axioms` for 37 declarations: the four that reach a
node show `sorryAx`, the other 33 show `[propext, Classical.choice, Quot.sound]`. Nothing sealed, nothing committed.
`Skeleton.lean`, `NODES.md`, `FILL2.md`, `build.sh` unchanged.

The outside tree (`.lake/alpo/x/lean/src`) was read as text only (`cat`, `sed`, `grep` in named directories). Paths below
are relative to it; `…/` is `Development/AutomorphicArithmetic/`.

## 1. Their chain below the bound, in their order

| # | name, file:line | statement (quoted or exact transcription) | what it does |
|---|---|---|---|
| 1 | `level_gm_le_on_family_scales`, `…/PrimitiveCosets/LevelGmLeOnFamilyScales.lean:28` | `ChebyshevInequalityOnWindows (Fam := FamP) (fun Fm => Fm.toFamCore) (fun Fm => ChainTied Fm) Λ` (from `alpo_links/TRACE_TOPDOWN.md` row 11; not reread) | the bound on the family's windows, from `ChainTied` at each point |
| 2 | `windowInequality_of_artinInputs`, `…/PrimitiveCosets/WindowInequalityOfArtinInputs.lean:17` | turns each `Tied` datum into `∃ i, CoreAtH …` and applies `core_gm` (TRACE row 12; not reread) | packaging |
| 3 | **`core_gm`**, `…/PrimitiveCosets/CoreGm.lean:12` | `∀ (Λ : Level) (eD eL K cHH eK C eps : ℝ), 0 < eps → ∃ x1 : ℝ, ∀ x ≥ x1, ∀ (φ : Frame) (H : HostAx φ) (TT : Finset φ.A), EAtH Λ H.toHostRaw TT x eps C → CoreAtH H.toHostRaw TT eD eL K cHH eK eps x → Λ.Gm x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 7) * eps)` | proof read in full: destructures `CoreAtH`, applies `ch_core` with `c = (3o+1)⁻¹`, `M = 4o`, `Kp = keptA Λ H`, feeds each unit's gap from `ch_top`, rewrites `GmA` by `gmA_eq`, bounds `SigA` by `sigA_le`, absorbs `4o x^{1/2+ε}` by `x^ε ≥ 1 + 4o` |
| 4 | `ch_top`, `…/DedekindLFunctions/LandauTheorems/ChTop.lean:37` | `(h1 : IdentU Dd tr D N ell TT a w eT eP) (h2 : SizeData₂ Dd C Xpp) (h3 : ErrWindows Dd C Xpp eK K) (h4 : BNBoundsU Dd T2) (h5 : LargeX Dd.x Dd.ε K C.cHH eK) (u : U0) : gapA D N ell TT a w (tr u) ≤ Dd.x ^ (CErr C * Dd.ε) * errorBracketSizeWindows Dd.x Dd.ε (Fintype.card H) TT.card T2.card m Dd.b Dd.k Dd.a` | proof read in full: `gapA = Dd.ASK u − Dd.Main u` (by `IdentU` and `ch_top_main_eq`), `ASK u ≤ Main u + ErrX5at u` by `each_unit_bound_statement` (the eleven `SizeData₂` conjuncts), `ErrX5at ≤ x^{CErr ε} ErrText` by `errX5at_le`, `ErrText ≤ errorBracket` by `BNBoundsU` |
| 5 | `each_unit_bound_statement`, `Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175` | `(D : Data U0 W Top m f) (C : Consts) (Xpp : ℝ) : PointwiseBoundVariant D C Xpp`, i.e. `SizeData₂ ⇒ ∀ u0, D.ASK u0 ≤ D.Main u0 + ErrX5at u0` (statement read; proof read to its first lines only) | the per-unit inequality; real inequalities among the `Data` fields |
| 6 | `ch_core`, `…/LandauTheorems/ChCore.lean:343` | `∀ (C ε CE Ko c M : ℝ), 0 ≤ C → 0 < ε → |c| ≤ 1 → ∃ x1, ∀ x ≥ x1, ∀ H m D S ell N TT T2 a w b b' k aE η X' θ A0 Kp, HostFactsS D S → 0 < b → 0 ≤ aE → 0 < k → (m : ℝ) ≤ x ^ ((1 : ℝ) / 2 + ε / 2) → x * m ≤ k → SizesA A0 TT T2 a w N x b b' η X' θ → ThinScales D ell X' θ → CostWindows x (fPl H) b η θ → RestSize ε x (Fintype.card H) TT.card T2.card m b k aE → (∀ s ∈ T2, s ∈ A0) → CharsA ell A0 Kp TT c M Ko CE ε x → (∀ u ∈ A0, gapA D N ell TT a w u ≤ x ^ (C * ε) * errorBracketSizeWindows x ε (Fintype.card H) TT.card T2.card m b k aE) → GmA D ell Kp c x ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε) + SigA D ell A0 Kp x` | proof read in full (l.343–441) and its `CharacterBalanceMoves.core` (l.283–340): per unit, `ASK − Re MAIN` is `Re De` (`ch_balance`), `De` is compared with the thick-weight average `Th` (`th_le`, Lipschitz `lipschitz_weight_all`, cost `2 fPl (3(x+1)(η+1) + (x+1) b θ)`); summing `Th` over `u ∈ A0` and `s ∈ T2` collapses by orthogonality (`sum_A`, `sum_Th`) to `|A0| m b (δ₂/2) Σ_t Σ_{ψ ∈ PsiA A0} ψ(e1 t) GPsi(ψ, a_t/b)`; `one_char` (l.202) bounds that from below by `|TT| (GmA − SigA − 4x^{1/2+ε})` (kept characters average to `c` over `TT` by `CharsA`, derivative bounds `derivative_integral_all` move `a_t/b` to `x`); then `proposition_size_bound` |
| 7 | `ch_balance`, `…/LandauTheorems/ChBalance.lean:200` | `(D : ArithData H) (S : Finset ℕ) (hD : HostFactsS D S) (ell) (a : ℝ) (t : H) (w : E0 × H → ℝ) (ha : 0 < a) (hw : ∀ ρ, InPhi ρ → 0 < w ρ) (N : ℕ) (hN : ∀ ρ, InPhi ρ → a / w ρ ≤ N) : (ASK D N a t w : ℂ) - MAIN ell a w = De D ell a t w` | the balance, by `askExp` and orthogonality over the characters of `E0 × H` (statement and first lines read) |
| 8 | `gmA_eq`, `…/PrimitiveCosets/GmAEq.lean:61` | `∀ Λ φ H TT x eps C ell, EAtH Λ H.toHostRaw TT x eps C → HostAddCharCompatible H.toHostRaw ell → ∀ y, GmA (arith H.toHostRaw) ell (keptA Λ H.toHostRaw) (3 * (Λ.o : ℝ) + 1)⁻¹ y = Λ.Gm y` | proof read in full: the kept additive characters biject to `Λ.KEPT`, `GPsi` reads `gChi` of the primitive character, `GPsi 0 = Gz` |
| 9 | `sigA_le`, `…/PrimitiveCosets/SigALe.lean:38` | `∀ Λ φ H TT x eps C ell, 0 < x → EAtH Λ H.toHostRaw TT x eps C → HostAddCharCompatible H.toHostRaw ell → SigA (arith H.toHostRaw) ell φ.A0 (keptA Λ H.toHostRaw) x ≤ 4 * (Λ.o : ℝ) * x ^ ((1 : ℝ) / 2 + eps)` | proof read in full: each character of `PsiA A0` outside `keptA` is a bounded character (`chr_bounded`), so `bdG` bounds its `GPsi`; `#PsiA A0 = 4o` |
| 10 | `proposition_size_bound : GrowthSizeBound`, `Formalism/SizeWindowBrackets/ChainSlopeWindows/LipschitzWeightAndMinimum.lean:507`; `GrowthSizeBound`, `Formalism/SizeWindowBrackets/GrowthBoundGivesRiemannHypothesis.lean:119` | `∀ (C ε x : ℝ) (n nT nT2 m : ℕ) (b k aE Err Gx : ℝ), SizeWindows C ε x n nT nT2 m b k aE Err → (nT : ℝ) * m * b * (((nT2 : ℝ) / n) / 2) * (Gx - 4 * x ^ ((1 : ℝ) / 2 + ε)) ≤ Err + 2 * (nT : ℝ) * m * b / x → Gx ≤ x ^ ((1 : ℝ) / 2 + (C + 3) * ε)` | the Stepanov balance; ours is `RH.StepanovWindows.size_bound` (same statement, `SizeWindows` at `GrowthBoundGivesRiemannHypothesis.lean:109` transcribed) |

Definitions read (`Formalism/SizeWindowBrackets/FirstPrimeNeSecondPrime.lean` unless said):
- `IsInert D p := p.Prime ∧ p ≠ 2 ∧ p ≠ D.q1 ∧ p ≠ D.d ∧ ¬ InPhi (D.frob p)` (l.72).
- `askP D N a t w p := Σ_{i ∈ Icc 1 N, ¬InPhi (i • D.frob p)} max (a / p^i − w (partner t (i • D.frob p))) 0` (l.75).
- `ASK D N a t w := Σ_{p ∈ range (N+1), IsInert D p} 2 · log p · askP D N a t w p + log D.d · askD D N a t w` (l.84;
  `askD`, l.79, the ramified prime `d` with weight `log d`).
- `MAIN ell a w := a · ((log a − 1 − γ) + ell chC − (1/|Φ|) Σ_{ρ ∈ Φ} log (w ρ))` (l.88).
- `GPsi D ell ψ y := if ψ = 0 then Gz y else Σ_{n ≤ y} Λ(n) primVal D ψ n (y/n − 1) + y · ell ψ` (l.68).
- `De` (l.92): `(1/|Φ|) Σ_{g ∉ Φ} Σ_ψ conj ψ(g) · w(partner t g) · GPsi(ψ, a / w(partner t g))`.
- `gapA D N ell TT a w u0 := Σ_{t ∈ TT} Σ_{j < m} (ASK D N (a t) t (w u0 j) − Re MAIN ell (a t) (w u0 j))`
  (`…/DedekindLFunctions/SplitInertia.lean:50`); `GmA D ell Kp c y := Σ_{ψ ∈ Kp} wtA c ψ · Re GPsi(ψ, y)` (`:31`,
  `wtA c ψ = 1` on characters trivial on `H`, else `c`); `SigA D ell A0 Kp y := Σ_{ψ ∈ PsiA A0 \ Kp} ‖GPsi(ψ, y)‖` (`:35`).
- `errorBracketSizeWindows x ε n nT nT2 m b k aE := nT · aE · (1 + m²/k) + m · ((2n) m b x^ε + nT2 · k · b · x^ε / (n (n x^{−ε})))`
  (`Formalism/SizeWindowBrackets/ErrorFormsWeakWindowsFalse.lean:133`).
- `EAtH Λ H TT x eps C` (`Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean:144`):
  fields `o_eq`, `kept`, `ps`, `shares : φ.Shares TT (x^{−1+eps})`, `bdG : H.BoundedCharsPointwise Λ.KEPT x eps` (every
  bounded character's primitive `χ` has `‖gChi χ x‖ ≤ x^{1/2+eps}`, `Analytic.lean:154` per TRACE), `bdL` (`‖L′/L(1, χ)‖ ≤ C log x`).
- `CoreAtH H TT eD eL K cHH eK eps x` (`…/PrimitiveCosets/CoreAtH.lean`): `∃ U0 tr W Top m f Dd C Xpp ell N T2 a w eT eP η X' θ,
  HostAddCharCompatible ∧ Dd.x = x ∧ Dd.ε = eps ∧ C.eDiv ≤ eD ∧ C.eLoss ≤ eL ∧ C.cHH ≤ cHH ∧ (A0 covered by tr) ∧ IdentU ∧
  SizeData₂ ∧ ErrWindows ∧ BNBoundsU ∧ SizesA ∧ ThinScales ∧ CostWindows ∧ RestSize ∧ T2 ⊆ A0`.

## 2. Their objects on ours (`Core.lean` §1–§2)

| theirs | ours | note |
|---|---|---|
| host `ArithData H` on `E0 × H`, `Φ` the index-2 half, `chC` | one real primitive character `ξ : PChar` (`ξ.IsReal`), the host | `ξ(p) = −1` is "inert"; `chC` is `ξ` |
| bounded characters (`H.Bounded Λ.KEPT`) | `ξ` and the twists `tw ξ φ = φ · ξ` at modulus `φ.N · ξ.N` for `φ ∈ Λ.Nt` | `tw_apply`: `tw ξ φ (n) = φ(n) ξ(n)` at every `n` |
| `GPsi` of a nontrivial character | `gT χ y = sumLamChi χ y + y L′/L(1, χ)` | `gT_eq_gChiL`: `= gChiL` for `χ ≠ 1`; `re_gT` |
| `ASK` | `ask Λ ξ a w = Σ_{n ≤ a/w} Λ(n) kap(n) max (a/n − w) 0` | `kap_eq_inert`: `kap = (1 − ξ(n))(1 + Σ_φ wt φ Re φ(n))`: weight `2` at the inert primes (their `2 log p`), `1` at the primes of `ξ`'s conductor (their `askD`), `0` at the split ones, times the level's class weight |
| `MAIN` | `main Λ ξ a w = a (log (a/w) − 1 − γ + Re L′/L(1,ξ) − Σ wt Re L′/L(1,φ) + Σ wt Re L′/L(1,φξ))` | constant `w` per unit, so their mean of `log w` is `log w` |
| `colour_balance`/`ch_balance` + `gmA_eq` | **`ask_sub_main`**: `ask(w y, w) − main(w y, w) = w (Gm(y) − Tw(y))` for `w > 0`, `y ≥ 0`, any `Level` | `Gm` is Skeleton's `Level.Gm` (our `Gz` plus `wt · Re gChiL`); `Gm_eq_gT`, `Gz_eq` |
| `SigA`, `sigA_le` | `Tw Λ ξ y = Re gT(ξ, y) + Σ_φ wt φ Re gT(φξ, y)`; **`Tw_le`**: `HostAt ⇒ Tw ≤ (1 + Σ|wt|) x^{1/2+ε}` | |
| `EAtH.bdG` | `HostAt Λ ξ ε x`: `‖gT ξ x‖ ≤ x^{1/2+ε}` and the same for every `φξ` | `bdL`, `shares`, `kept`, `ps` not needed after the specialisation |
| `ch_top`'s conclusion | `UnitBoundAt Λ ξ C ε x`: `∃ n nT nT2 m b k aE (w : Fin nT → Fin m → ℝ), SizeWindows … (errB …) ∧ (∀ t j, b ≤ w t j) ∧ Σ_t Σ_j (ask(w x, w) − main(w x, w)) ≤ errB` | `errB = x^{Cε} · errorBracketSizeWindows` |

Specialised away (theirs is more general): the scales `a_t` with `|a_t/b − x| ≤ 1` and weights varying over `ρ ∈ Φ`
(thick `[b, b+η+1]`, thin `≤ 2b'`) become `a = w x` with one weight per unit; so `th_le`, `lipschitz_weight_all`,
`derivative_integral_all`, `one_char`'s derivative part, the `A0`/`T2` averages and `CostWindows`, `ThinScales` are not
needed and not stated. Their level weight `c = (3o+1)⁻¹` arises by averaging the phases `ψ(0, t)` over `TT` (`CharsA`);
ours is put into `kap` directly. Nothing of theirs is stated here as a `sorry` sub-lemma: none was needed.

## 3. What was proved (no node)

- `core_gm` (**proved**): `∀ Λ C ε, 0 < ε → ∃ x1, ∀ x ≥ x1, ∀ ξ, HostAt Λ ξ ε x → UnitBoundAt Λ ξ C ε x →
  Λ.Gm x ≤ x^{1/2+(C+4)ε}`. Route: `ask_sub_main` per unit, `le_of_weighted` (their `ch_core` collapse, ending in
  `RH.StepanovWindows.size_bound`), `Tw_le` (their `sigA_le`), `x^ε ≥ 1 + (1 + Σ|wt|)` (their `x^ε ≥ 1 + 4o`).
- `unitBoundAt_of_le` (the converse): at any `Λ`, `ξ`, with the witnesses of Skeleton's `stepanovAt_of_le_mult`
  (`n = nT = nT2 = ⌈xm⌉`, `b = 1`, `k = xm`, `aE = 0`, `w = 1`), `Gm x − Tw x ≤ 2 x^{1/2+Cε}` gives `UnitBoundAt`.
- `windowBound_of_nodes`: `(∀ ψ, HostOnWindows ψ) → (∀ ψ, UnitBoundOnWindows ψ) → WindowBound`; then
  `stepanovOnWindows_of_nodes` (Skeleton's N4s) and `riemannHypothesis_of_nodes` (with Skeleton's `FormBStrip`).
- Top: `windowBound_core`, `riemannHypothesis_core`, whose `sorryAx` comes from `formB_strip_cyc` (Skeleton's N3),
  `host_on_windows`, `unit_bound_on_windows`. Skeleton's `pairEx` is used by no door here; `PairToHost` (a `def`, not
  asserted) states the missing link `PairEx → ∀ ψ, HostOnWindows ψ`.

The chain: `RiemannHypothesis` ← `imprimitive` ← `zeroFreeAll_of_windows` (N3 `formB_strip_cyc`, sorry, Skeleton) ←
`WindowBound` ← `windowBound_of_nodes` ← `core_gm` (proved) ← `unit_bound_on_windows` (sorry) + `host_on_windows` (sorry).

## 4. The nodes with `sorry` in `Core.lean` (two)

| node | their statement | what it says here | smaller than the bound? |
|---|---|---|---|
| `host_on_windows ψ : HostOnWindows ψ` | `EAtH`'s `bdG`, `ExplicitFormulaErrorOfHostConditions.lean:144`; supplied by `supplyChi` (`CharacterBoxes/SupplyChi.lean:8`) → `supplyOfAdmOf` → `boundedTw` (`CharacterBoxes/BoundedTw.lean:45`) from `PairGood.bounds` (`CharacterBoxes/PairGood.lean:18`), i.e. `pairEx` (`MeanSquareBounds/pairEx.lean:112`) | for every small `ε` (`< 1/52`, their range), every large `Y` has a real primitive `ξ` with `‖gT ξ x‖, ‖gT (φξ) x‖ ≤ x^{1/2+ε}` for `φ` in `ψ`'s level, `x ∈ [Y, Y^{3/2}]` | it does not mention `Gm` and does not give the bound by itself; the host may depend on `Y`. For one fixed `ξ` it would be GRH-strength for `ξ` and its twists; theirs takes `log q ≈ Y^{ε/5}` and proves it by a mean square over `q` (TRACE §2(a): "plausible unconditional", not checked). Relation to `pairEx`: `PairGood M eps Y (Y^A) q d` with `M = ψ.N`, `(i, j) = (1, 0)` bounds `gChiL` of the primitive characters inducing `ξ₀ · (·|q)` on `[Y, Y^A]` with `eps/2`; `HostAt` needs the same for `gT` of the imprimitive twists `φ · (·|q)`, which differ by the Euler factors at the primes of `φ.N q` (an `O(log² y)` change, not proved here) |
| `unit_bound_on_windows ψ : UnitBoundOnWindows ψ` | `each_unit_bound_statement`, `LevelOfCongruence.lean:175`, composed with `ChainTied`'s existence (`TieGlobal.lean:97`, from `FamilyClassConnected`, `CharacterBoxes/DivinNOfHypV.lean:13`), through `ch_top`, `ChTop.lean:37` | `∃ C ε₁ > 0, ∀ ε < ε₁`, windows `[Y, Y^{3/2}]` beyond every point on which, at every real host good on the window, `UnitBoundAt (cyc ψ) ξ C ε x` | **no, not strictly smaller: at one host it is the bound on `Gm − Tw`.** `core_gm` gives `Gm ≤ x^{1/2+(C+4)ε}` from it (with `HostAt`), and `unitBoundAt_of_le` gives it back from `Gm − Tw ≤ 2x^{1/2+Cε}`. It is the designated open node, not a bookkeeping lemma. What it has that `WindowBound` has not: it is an upper bound on a count of prime powers in the inert classes with the weights `kap` and `max (a/n − w) 0`, with the error in the size-window bracket; that is the form their divisibility argument (gains at inert places under the height of the auxiliary section, `LinkG_at`, TOPG_AUDIT Q3) attacks. Nonnegativity of `kap` (`1 − ξ(n) ∈ {0,1,2}` times a level weight `≥ 1 − (o−1)/(3o+1) > 0`) is not proved here |

## 5. The real coins `χ₋₄`, `χ₋₃` (`Core.lean` §5)

- `Level.triv` (the level `{1}`): `Gm = Gz`, `kap_triv : kap = 1 − Re ξ(n)`. With a coin `ψ` as host,
  `coin_ask_sub_main`: `ask(w y, w) − main(w y, w) = w · tails(ψ, y)` (`tailsF = Gz − Re gChiL`). So the coin's `ask` is the
  count of prime powers with `ψ(n) = −1` (weight 2) and `ψ(n) = 0` (weight 1): `ask_triv_eq_tails`:
  `ask = w · tailsRiesz c y` for the values `c` of the coin.
- **Through the Brandt level count** (`brandt_ask_eq`): `¼ ask(χ₋₄) + ⅓ ask(χ₋₃) = w · (levelSum y (rieszW y) dimSubMass
  + powersTails y)`: the Riesz-weighted sum over the prime levels `p ≤ y` of the Brandt module's `dim − mass`, plus the
  proper prime powers. `brandt_balance`: `¼ (ask₄ − main₄) + ⅓ (ask₃ − main₃) = w · levelFluct y`.
- **Direction, at a coin as host** (their sign): the per-unit inequality with `χ₋₄` as host is an **upper** bound on the
  `χ₋₄`-inert count, i.e. `tails(χ₋₄) ≤ x^{1/2+(C+3)ε}` (`tailsF_le_of_unit`), i.e. by `tails_coin_brandt`
  `4 levelFluct − (4/3) tails(χ₋₃) ≤ x^{1/2+(C+3)ε}`: an **upper** bound on the Brandt count, up to the `χ₋₃` tails. As a
  door: `CoinUnitBound coin4 → CoinTailsUpper coin4` (`coinTailsUpper_of_unit`), and with `GzOnWindows` and
  `BrandtCountLower` (the Brandt count from **below**) it gives N4s at `χ₋₃` (`stepanovOnWindows_coin3_of_unit`);
  symmetrically `stepanovOnWindows_coin4_of_unit`. So at the coins the two sides of the Brandt count are both used:
  from below by `BrandtCountLower`, from above (less the other coin's tails) by the inert count's upper bound.
- **Direction, at a coin's cyclic level with any host `ξ`** (`Gm_coin_brandt`, `coin4_balance_brandt`):
  `ask − main = w ((8/7) Gz − (4/7) levelFluct + (4/21) tails(χ₋₃) − Tw)` at `χ₋₄`, and
  `(Level.cyc coin3).Gm = (8/7) Gz − (3/7) levelFluct + (3/28) tails(χ₋₄)`. So `UnitBoundAt (cyc χ₋₄) ξ` is an upper bound on
  `Gz`, a **lower** bound on the Brandt count, and an upper bound on the `χ₋₃` tails (less `Tw`).
- `CoinUnitBound ψ` is no smaller than `CoinTailsUpper ψ`: `unitBoundAt_of_le` at `Λ = Level.triv`, `ξ = ψ` gives the
  converse (there `Gm − Tw = tails(ψ)`).

## 6. Not read, not done

- Not read: `level_gm_le_on_family_scales` and `windowInequality_of_artinInputs` beyond TRACE rows 11–12; the proof of
  `each_unit_bound_statement` past its first lines; `ch_balance`'s proof past l.208 and `askExp`; `th_le`'s proof past
  l.120; `one_char`'s proof; `errX5at_le`; `SizeData₂`'s eleven conjuncts; everything below `ChainTied` (TOPG_AUDIT
  covers part of it); `pairEx`'s proof.
- Our `RH.AlpoFormalism` `tailsFluct` (`alpo_formalism/TailsLandau.lean`) is not imported by `Skeleton`; `tailsF` is the
  same quantity (`Gz − Re gChi`) on our coins; their equality is not proved here.
- Not proved: `kap ≥ 0`; `PairToHost`; the variable-scale form of `core_gm` (their `th_le`/`one_char` route).
