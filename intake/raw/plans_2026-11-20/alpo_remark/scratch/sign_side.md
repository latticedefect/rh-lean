# sign_side: where alpo.ge's Lean tree gets the direction of its prime-sum bound (2026-11-20, read as text only)

Tree: `.lake/alpo/x/lean/src` (untrusted; grep/sed/cat only; nothing built, imported or run). Paths below are relative to it.
Status words: "proved in the tree" means a `theorem` with a term or tactic body is in the text. Nothing here was checked by Lean.
This note starts below `alpo_links/NOTES.md` and corrects it where the Lean disagrees.

## Answer
The first prime-sum inequality on the path is an **upper** bound. It is on a log p-weighted sum over the prime powers p^i whose
Frobenius lies **outside** an index-2 subgroup Φ of the host's Galois group (`¬ InPhi`, the "inert" primes; for the D7 host,
`cls p = inertClass` or `signal`, i.e. p inert in K = ℚ(√−d)), with odd i only in the D7 form. It is produced by
**divisibility**: per inert place w, the class sum is at most a local "gain" (multiplicity) at w, and the gains are summed
into `Ga`, which is bounded by a height (`htMap … (Bk u) ≤ h u`, `Bk u ≠ 0`). The upper bound then goes through the identity
ASK − MAIN = De (`colour_balance`, by orthogonality) and gives an **upper** bound on `Gm = Gz + Σ_{χ∈⟨ψ⟩, χ≠1} wt·Re gChi`,
which the windowed Landau lemma turns into "no zero right of θ".

## 1. The chain from `Main.lean` down to the first prime-sum inequality

| # | name | file:line | statement (plain) | status |
|---|---|---|---|---|
| 1 | `riemannHypothesis` | `Main.lean:4` | `RiemannHypothesis := rhOfAll` | proved |
| 2 | `rhOfAll`, `allChi` | `Supplements/Kernels/MainTheorems.lean:7,9` | `rh_of_every allChi`; `allChi := everyCharacter` | proved |
| 3 | `everyCharacter`, `everyCharacter_of_row` | `Development/AutomorphicArithmetic/CharacterBoxes/MainConclusion.lean:7,10` | `every_character_of_literature_of_vWin ⟨h, recTExists, h⟩ (vwin_of_row h)`, `h = galoisLocalGlobalStrong_recParameter` | proved; no hypotheses |
| 4 | `every_character_of_literature_of_vWin` | `…/ThetaPairLifts/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:810` | from `O : OpenLiteratureStatements` (3 fields, l.215–218; filled in step 3 by proved terms) and `hV : VWin`, gives `EveryCharacter` through `Lit.every_character_of_theta_integrals_local_matching` (`SiegelEisensteinSecondTermHypotheses.lean:69`) | proved |
| 5 | `Top.plugWin` / `plugAll` | `CharacterBoxes/EveryCharacter.lean:8,16` | `zeroFreeAll_of_topG (la := 3/2) (shape_of … shapeWin …) (fun ψ => supplyChi ψ (hV ψ))`, then `imprimitive` | proved (I did not trace how step 4 reaches step 5) |
| 6 | `zeroFreeAll_of_topG` | `CharacterBoxes/ZeroFreeAllOfTopG.lean:26` | applies `zeroFreeOn_of_tiedWin_cyc` with `level_gm_le_on_family_scales` and `formB` | proved |
| 7 | `zeroFreeOn_of_tiedWin_cyc`, `level_of_tiedWin` | `Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/TopWin.lean:90,68` | for `Λ = Level.cyc ψ`: if `Λ.Gm x ≤ x^(1/2+(eD+eL+7)ε)` on windows, then `L(χ,s) ≠ 0` for `χ ∈ ⟨ψ⟩`, `Re s > 1/2` | proved |
| 8 | `formB` → `zeroFree_of_rpow_window` | `Development/AutomorphicArithmetic/PrimitiveCosets/Imports.lean:8`; `…/DedekindLFunctions/LandauTheorems/ZeroFreeOfRpowWindow.lean:11` | Landau on windows: `∀ Y₀ ∃ Y ≥ Y₀, ∀ y ∈ [Y, Y^(1+δ)], Gm y ≤ C y^θ` ⇒ zero-free right of θ | proved (lemma body `lemmaL` not read) |
| 9 | `Level.Gm` | `…/TotientGaloisClasses/ExplicitFormulaErrorOfHostConditions.lean:38` | `Gm y = Gz y + Σ_{ψ∈Λ.Nt} wt ψ · Re gChi(ψ.χ, y)`, `wt = (3o+1)⁻¹` (no exceptional character), `o = #⟨ψ⟩` | def |
| 10 | `level_gm_le_on_family_scales` → `windowInequality_of_artinInputs` | `PrimitiveCosets/LevelGmLeOnFamilyScales.lean:28`; `PrimitiveCosets/WindowInequalityOfArtinInputs.lean:17` | `ChainTied` ⇒ `CoreAtH`; with `EAtH` ⇒ `Gm x ≤ x^(1/2+…)` | proved |
| 11 | `core_gm` | `PrimitiveCosets/CoreGm.lean:12` | `EAtH Λ H TT x ε C → CoreAtH … → Λ.Gm x ≤ x^(1/2+(eD+eL+7)ε)`; uses `ch_core` and `ch_top` | proved |
| 12 | `ch_core` | `…/DedekindLFunctions/LandauTheorems/ChCore.lean:343` | if `gapA u ≤ x^(Cε)·errorBracket` for each `u ∈ A0` (plus sizes and character conditions), then `GmA ≤ x^(1/2+(C+3)ε) + SigA` | proved |
| 13 | **`ch_top`** | `…/LandauTheorems/ChTop.lean:37` | **`gapA D N ell TT a w (tr u) ≤ x^(CErr·ε) · errorBracketSizeWindows(…)`**, where `gapA = Σ_t Σ_j (ASK − Re MAIN)` | proved, from `SizeData₂` (a hypothesis carried in `ChainTied`) |
| 14 | `each_unit_bound_statement` | `Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175` | `PointwiseBoundVariant`: `SizeData₂ ⇒ ∀ u0, ASK u0 ≤ Main u0 + ErrX5at u0` (`QuotientSlopeBoundsWith.lean:72`) | proved (real inequalities only) |

Step 13/14 is the first inequality about a prime sum: `ASK` is a sum over primes (step 2). Everything above it is analytic
(Landau, orthogonality); everything below it supplies `SizeData₂`.

Where `SizeData₂` comes from: `SizeData₂ = HidaSetting ∧ DIV ∧ EComp5 ∧ HComp ∧ Count5 ∧ Slopes ∧ QuotientSlopeBoundsWith ∧
LossBounds ∧ SlopeIneq ∧ HHBound ∧ FParams` (`SizeWindowBrackets/SChain.lean:17`). It is a conjunct of `ChainTied`
(`Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97`, l.109). `ChainTied` is produced by `topDesWin`
(`CharacterBoxes/DesWin.lean:11`) from `LinkGLOBAL` (`GlobalTheoremInputs.lean:162`), whose inputs are `LinkG ∧ LinkS ∧
LinkIRR ∧ LinkDIV ∧ LinkMu` (l.157). `shapeWin` (`CharacterBoxes/ShapeWin.lean:27`) supplies these from `GlobalTheory.Top.link_*`.
None of them is a hypothesis of `Main`; each is a proved term in the text. I did not read the proofs of `link_g`, `link_gl`,
`link_brest` or `linkDIVt_closedK`.

Also: `data_completion_bounds` (`ChainSlopeWindows/PChain.lean:~222`) builds a `SizeData₂` from `hTop : ASK ≤ Main + (DIV
error) + LoP`. The abstract layer can be filled from the very inequality it states. The content is in what feeds `hTop` and `DIV`.

## 2. The inequality: direction, primes, terms, source

The sum (`Formalism/SizeWindowBrackets/FirstPrimeNeSecondPrime.lean:72–92`):
```
def IsInert (D) (p) := p.Prime ∧ p ≠ 2 ∧ p ≠ D.q1 ∧ p ≠ D.d ∧ ¬ InPhi (D.frob p)
def askP D N a t w p := Σ_{i ∈ [1,N], ¬InPhi (i • frob p)} max (a / p^i − w (partner t (i • frob p))) 0
def ASK D N a t w := Σ_{p ≤ N, IsInert p} 2 · log p · askP … p  +  log d · askD …
def MAIN ell a w := a · ((log a − 1 − γ) + ell chC − (1/|Φ|) Σ_{ρ∈Φ} log (w ρ))
```
`InPhi g := g.1.1 = 0` on `E0 × H`, `E0 = ZMod 2 × ZMod 2` (`ThickAverageLoss/PartnersToFactorsAt.lean:20,29`). So the sum runs
over prime powers p^i whose Frobenius is in the non-Φ half of the Galois group. With odd/even i this is "inert in one
quadratic subfield" (inferred from the definition, not from a docstring). The weights are `2 log p` times truncated
`(a/p^i − w)⁺`, a Riesz-type weight at scale `a ≈ b·x` (`SizesA`: `|a t / b − x| ≤ 1`).

- **Direction: upper.** `ASK u0 ≤ Main u0 + ErrX5at u0` (`QuotientSlopeBoundsWith.lean:72–75`); `ch_top` (`ChTop.lean:43`).
- **Main term:** `Main u0 = Σ_j Σ_t aT t · (log aT t − 1 − γ + LpL − (1/f) Σ_ρ log w u0 j ρ)` (`RankGapBounds/MeanBoundSecondForm.lean:107`).
  `LpL = Re ell chC` is a log-derivative at 1.
- **Error term:** `ErrX5at` (`QuotientSlopeBoundsWith.lean:45`): the count, divisibility (`cDiv·nT·a·La + cDiv·m·(B0+Nc)·x^(eDiv ε)`),
  slope and loss (`LoP = cLoss·nT·m·b·x^(eLoss ε)`) terms and `log #W`, plus a `(1−δ̄)⁻¹·4 log(1+x^cHH)·…` term.
  `ch_top` collects all of it as `x^(CErr ε)·errorBracketSizeWindows` (`ErrorFormsWeakWindowsFalse.lean:19,133`).
- **Identity linking it to characters:** `AskMainBalance` (`FirstPrimeNeSecondPrime.lean:98`): `ASK − MAIN = De`, where `De` is
  `(1/|Φ|) Σ_{g∉Φ} Σ_ψ conj ψ(g) · w · GPsi(ψ, a/w)`, `GPsi ψ y = Σ_{n≤y} Λ(n) primVal(ψ,n)(y/n − 1) + y·ell ψ` (l.68), and
  `GPsi 0 = Gz`. Proved as `colour_balance` (`ChainSlopeWindows/StronglyIrreducible.lean:695`). So an upper bound on the
  inert-class sum is an upper bound on a combination whose trivial-character part is `+Gz`.
- **What produces it: (a) divisibility, with (b) positivity in the weights.** Read in the D7 layer (`GlobalTheoremInputs.lean`):
  - `LinkG_at` (l.122), for each place w over p with `InertK D p` (l.97: `cls p = signal ∨ cls p = inertClass`):
    ```
    0 ≤ L.gain j w ∧ L.gain j w ≤ 4 · |TT| · a / p
    (Σ_j Σ_{t∈TTw w} (L.vonMangoldtClassSum j t p − loG L C bo p)) − m · flG L C p ≤ (Σ_j L.gain j w) − L.tau w
    ```
    and `L.lenMN u w ≤ duS u · (tau w + io w)` (a module length at w).
    `vonMangoldtClassSum j t p = Σ_{i < log_p a + 2, i odd} max 0 (aT t / p^i − wPart j t p i)` (`LocalRingCardinality/DataParams₂.lean:240`).
  - `Ga = Σ_{w∈supp} sz w ((Σ_j gainD j w) − tau w)`, `sz w y = 2·lw·e_w·y` (`DataParams₂.lean:203–220`).
  - `LinkDIV_at` (l.77): `htMap (Nu u).b (Nu u).X dualB dualX (Bk u) ≤ h u` whenever `Bk u ≠ 0`, and
    `muDual + h u − Fo ≤ MAIN u + C·|TT|·a·La + C·m·(B0+Nc)·x^(Cabs ε)`. This is the "size": the height of a nonzero
    auxiliary section bounds the sum of the local orders.
  - Gains are nonzero only at inert places (`DataParams₂.lean:111`, `not_inert`); `gain_g` kills the two level primes `g 0, g 1`.

  So: the inert class sum ≤ gain (per place), Σ gain ≈ Ga ≤ height + main, which gives an upper bound. This is (a). The `(·)⁺`
  weights and `0 ≤ gain` give (b). No step on this chain is an assumed literature `Prop`.

## 3. One class alone, one odd character alone; ForcedSumCM

- `ForcedSumCM`, `ForcedSumIdentity`, `WeightedVonMangoldtSumInClasses` appear in exactly one file: `Formalism/StatementCM.lean`
  (l.29, 35, 41; 45 lines). **Correction:** `Formalism/CMTypeGalois/StatementGroup.lean` only imports `Formalism.StatementCM`;
  it does not name them. No theorem proves either `Prop`, and nothing applies them. They are not on the logical path.
  (Every one of the 175,187 modules is in `Main`'s import closure, so imports say nothing about use.)
- **One odd character's twisted sum alone: yes, pointwise and two-sided, but for the twists only.** `PairGood.bounds`
  (`CharacterBoxes/PairGood.lean:21–23`): for ξ mod M and `(i,j) ≠ (0,0)`, the primitive χ inducing `ξ·(·/q)^i·(·/d)^j`
  has `‖gChi χ y‖ ≤ y^(1/2+ε/2)` and `‖L'/L(1,χ)‖ ≤ 4 log y` for `y ∈ [Y, X]`. This feeds `EAtH.bdG`
  (`ExplicitFormulaErrorOfHostConditions.lean:149`, `BoundedCharsPointwise`, `Analytic.lean:154`: `‖gChi χ x‖ ≤ x^(1/2+ε)` for
  every host character θ in `Bounded` = (Xp not kept) ∪ Xm) through `boundedTw` (`CharacterBoxes/BoundedTw.lean:45`).
  Source: `QH.pairEx` (`MeanSquareBounds/pairEx.lean:112`) ← `pair_exists` (`MeanSquareBounds/PairExists.lean:9`) ← `pair_share`.
  This is a mean-square choice: among primes q ≡ 3 (8) with log q ≈ Y^(ε/5), and d ≡ 7 (16) with log d ≈ Y^(ε/5) log²Y, a good
  pair exists. The window `y ≤ Y^A` is tiny next to the conductor (`log q ≈ Y^(ε/5)`), which is why an average can give
  √y-cancellation (inferred; `PairShare`/`MeanSqAbs` not read). Proved in the text.
- The kept characters ⟨ψ⟩ (the ones RH is wanted for) are never bounded alone. They enter only through `Gm`, i.e.
  `Gz + Σ_{χ∈⟨ψ⟩\{1}} (3o+1)⁻¹ Re gChi`. Its Dirichlet coefficients are `Λ(n)(1 + Σ wt Re χ(n)) ≥ 0` (inferred:
  1 − (o−1)/(3o+1) > 0), which is what the one-sided Landau needs.

## 4. Windows

- `HasWindows S la := ∀ y ∃ Y ≥ y, [Y, Y^la] ⊆ S` (`TotientGaloisClasses/Window.lean:7`). `FormBAt la` (l.30): a bound
  `Gm x ≤ x^θ` on such windows gives zero-free right of θ. On the path `la = 3/2` (`EveryCharacter.lean:10`), `δ = la − 1`.
- `VWinAt ψ Ct` (`CharacterBoxes/ExistsPageN.lean:44`): for `ε < 1/52` and a page `e(x)` with `2^e ≈ x^(2+8ε)` (`PageN`, l.39),
  ∃ J ≥ 1, X0, ∀ X ≥ X0, ∀ `WinPair ε (X^(1/J)) q d`, ∃ Y ∈ [X^(1/J), √X] such that for all `x ∈ [Y, Y²]` and every field E cut
  out of `ℚ(ζ_N)` by `IsChiField ψ e q d` (l.19): `VVle E ⌊x^Ct⌋ √(exp(x^ε))` (l.12–17), i.e. Ш lengths of Tate twists
  `1 ≤ e < t` are finite and `Σ_{l∈S} log l · Σ_e shaLen ≤ √(exp(x^ε))`. `VWin = ∀ ψ, VWinAt ψ 401` (l.49).
- So the main inequality is stated **per window point x** (`CoreAtH … x`, `ChainTied … x` for `x ∈ Fm.Win`), with the host
  (q, d, e) chosen per window: `WinDatum` (`CharacterBoxes/TwistForm.lean:19`), `winPairs` (`WinPairs.lean:5`): `x^(1/J) ≤ Y ≤ x`,
  `PairGood ψ.N ε Y x q d`, `x^(2+8ε) ≤ c·2^e ≤ 2x^(2+8ε)`. The 2-power level `2^(e+2)` grows like x²; q, d grow like
  `exp(Y^(ε/5))`, `exp(Y^(ε/5) log²Y)`.
- `VVle` feeds `HypV` (`DivinNOfHypV.lean:10`) → `divinN_of_hypV` (l.117), used in `topDesWin` (`DesWin.lean:29`) for the
  `LinkDIV` part (the Ш sum enters `LinkN_at`'s right side as `Σ' vvTerm`, `GlobalTheoremInputs.lean:41–46`).
- `DesWin`/`ShapeWin` are plumbing (`topDesWin`: the closure lemmas give a family with `ChainTied` on its windows).
  "Stepanov windows" does not occur as a Lean name (grep "stepanov", case-insensitive: 0 files).

**Correction to NOTES.md:** `ExplicitFormulaErrorOfHostConditions` does **not** bound an explicit-formula error by Ш lengths.
`EAtH` (l.144) bundles host conditions: the Frame order matches, kept characters lie in Xp, the exceptional character is kept,
Frobenius shares `|#{t ∈ TT : t−γ ∈ A0} − λ(γ)|TT|| ≤ x^(−1+ε)|TT|` (`Frame.Shares`, l.139), the pointwise bound on the bounded
characters (`bdG`) and `‖L'/L(1)‖ ≤ C log x` (`bdL`). The Ш lengths enter elsewhere (`VVle`/`HypV`/`LinkN`), on the
divisibility side.

## 5. Host primes, exactly as written

On the path (D7 host, `HostRaw`/`Host`):
- `WinPair eps Y q d` (`CharacterBoxes/ExistsPageN.lean:27–37`): q prime, `q % 8 = 3`, `Y^(ε/5)/2 < log q ≤ Y^(ε/5)`; d prime,
  `d % 16 = 7`, `Y^(ε/5) log²Y / 2 < log d ≤ Y^(ε/5) log²Y`; `q ∣ d + 1`; every prime `p ≠ 2` with `p ≤ Y^(ε/5)` divides `d + 1`.
- `Rows z z' q d` (`MeanSquareBounds/PrimeSetTwoBounds.lean:55–63`): the same with z = Y^(ε/5), z'; `primeSetTwoBounds`
  (l.45) also asks `oddM z q ∣ d + 1` and `d > exp(z')^(1/2)`.
- `PairGood.coprime`: `gcd(M, q·d) = 1` (`PairGood.lean:20`).
- `PrimeClass`/`primeClass` (`LocalRingCardinality/DataHost.lean:24–36`): ram2 if `p ∈ H.small`; ramQ if `p = q`; ramD if `p = d`;
  splitK if `(−d/p) = 1`; signal if `psAt p = 1`; else inertClass.
- `Host` fields (same file, l.38–): `q ≠ 3`; `4·t·r + 1 < q` and `< d`; `(−d/p) = 1` for all odd `p ≤ splitBound`;
  `QS ≤ n²`; `o^64 ≤ 2^e`; two level primes `g 0 ≠ g 1`; `pde, pde'` primes ≡ 1 (15); `HostGood` (`ThinScalesIffHostBound.lean:102`)
  adds `q0` prime, `q0 ≡ 1 mod QS·q·d`, `q0 ≤ (QS·q·d)^C8`, `|L'/L(1, (·/d))| ≤ x^ε`, `ThinOK`, `BadOK`, `BoxW`.

The triquadratic host the brief asked about (`Formalism/CMTypeGalois/StatementGroup.lean:94–97`):
```
def Hyp3 (q : Fin 3 → ℕ) : Prop := (∀ i, (q i).Prime ∧ q i % 4 = 3) ∧ Function.Injective q
def HostPrimes (q : Fin 3 → ℕ) : Prop :=
  Hyp3 q ∧ jacobiSym (q 0) (q 1) = 1 ∧ jacobiSym (q 1) (q 2) = 1 ∧ jacobiSym (q 2) (q 0) = 1
```
and `IsHost q α := IsMQ (fun i => −(q i)) α` (`StatementField.lean:14`: `α i² = −q i`, generating E over ℚ). I did not find
`HostPrimes` used on the D7 path; it occurs in 4 files (two in `CMTypeGalois`, plus `ExistsSqEqNegOfDiscr.lean` and
`ExampleLimitPolynomialHypothesis.lean`, not read). Inferred: the D7 path uses the two-prime (q, d) cyclotomic host, not the
triquadratic one.

## 6. Completeness

`.lean` counts per top-level directory: BuildAid 5, CompanionTheory 2,027, Development 141,928, Formalism 18,254,
GroundTheory 8,507, Lemmata 167, PositivityTheory 449, ReciprocityTheory 3,845, Supplements 3, plus `Main.lean`,
`Statements.lean`; 175,187 in all. A text-only import walk from `Main` (scratch script `closure.py` in the session
scratchpad, `python3 -I`, reads `import` lines only) reaches all 175,187 local modules. **No imported local module is
missing.** External roots: Mathlib, Batteries, Lean.

## Asked about but not found
(ii) The CM curve's `D^p ≡ 0` at an inert prime, as a Lean statement: **not found.** Searches: "stepanov" 0 files;
"supersingular" 5 files (`GroundTheory/ArithmeticGeometry/AbelianVarieties/Supersingular.lean` (torsion facts),
`SupersingularPowField.lean`, `GroundTheory/GlobalFields/ComplexMultiplication/{InseparableFrobenius,DegreeOneAutomorphismPoints,
MainTheoremFields}.lean`); a pattern search for `D^p = 0` / iterate-p found nothing relevant. On the path the inert-place
multiplicity is the field `gain : ℕ → Pl → ℝ` of the D7 `SizeData₂` (`DataParams₂.lean:93`). Its constraints are in `LinkG_at`
(above), supplied by `GlobalTheory.Top.link_g` (`Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinkG.lean`)
← `linkG_concrete5` (`Formalism/LocalToGlobal/GroupLattices/LinkGConcreteNoKer.lean:54`) ← `linkG_concrete_noKer … loc_proved`.
Not read further.

(iii) Yes. The lengths and gains are nonnegative (`0 ≤ gain`, `lenMN ≤ duS·(tau+io)`, `vvTerm ≥ 0`, `VVle` sums `toNat` of
`shaLen`). They are forced under a size: (1) the height `h u ≥ htMap(…)(Bk u)` of a nonzero `Bk u` in `LinkDIV_at`, compared with
`MAIN`; (2) the Ш sum `Σ log l · Σ_e shaLen ≤ √(exp(x^ε))` from `VWin`, entering `LinkN_at`/`DIVinN`. Which of the two is the
binding "size" for `Ga` I did not settle; inferred: (1), with (2) bounding the twisted part `etaSum`.

## Not read
Proofs of: `lemmaL`/`windowHyp_of_rpow` (windowed Landau); `colour_balance`; `Ga_bound5`; `link_g`, `link_gl`, `link_brest`,
`linkDIVt_closedK`, `wire_sel`, `link_ex`; `pair_share`, `MeanSqAbs`, `kappa4`; `vwin_of_row`/`automorphic_window_of_inputs`
(the proof of `VWin` and the Ш bounds); `galoisLocalGlobalStrong_recParameter`/`TLiftK`; how step 4 reaches `plugAll`;
`imprimitive`; `GrowthSizeBound` (`SizeWindowBrackets/GrowthBoundGivesRiemannHypothesis.lean:119`, not seen on this chain).

One flag (inferred, not checked): `zeroFree_of_rpow_window` asks the one-sided bound only on windows `[Y, Y^(1+δ)]` with δ fixed
in advance (here 1/2) and independent of the zero. The classical Landau argument uses all large y. This lemma is the place
to check first.
