# TOPG_AUDIT: where the outside tree proves its square-root prime-sum bound (`TopG`), and whether it has substance

Audited: the statement `UpperTheory.Top.TopG` and its proof on the main path of the third-party Lean tree at
`/Users/tomblackburn/Developer/rh-lean/.lake/alpo/x/lean/src` (the alpo.ge tree, 175,187 modules). Date 2026-11-20.
Method: read as text only (`grep`, `sed -n`, `cat`, `wc`, `find`). Nothing of theirs was built, imported, run or copied.
Paths below are relative to that `src/`. Line numbers as printed by `cat -n`/`grep -n`.
Status words: "proved in the text" means a `theorem` with a term or tactic body is there. Nothing was checked by Lean.
Inferences are marked **(inference)**. Starting point: `alpo_links/TRACE_TOPDOWN.md` and `alpo_remark/scratch/sign_side.md`
(same date), which stop at `TopShape.lean:33` and `HypsAlt`.

## Answer (question 6) in plain words
The inequality "inert-prime count ASK ≤ MAIN + error of size x^(1/2+ε)·(scale)" is stated in Lean for the **actual** primes and
the **actual** Frobenius of an abelian number field (`Ident` + `cftData` + `HostRaw.art_spec`), and it follows by proved real-number
algebra (`each_unit_bound_statement`, `LevelOfCongruence.lean:175`) from the `SizeData₂` conjunct of `ChainTied`. `ChainTied` at
each scale is produced by `linkCore` (`LossesSmallShares.lean:38`) from properties of a family of `D7` records, and those
properties come from `HypsAlt`. `HypsAlt`'s class is **defined** as "the families having all the required properties"
(`ClassSel.lean:20`), so its ~60 fields are true by construction; the substance sits in the proof that such families exist for the
actual hosts (gains at inert places, a nonzero auxiliary map `Bk`, the slope inequalities). That proof is inside a 79,669-module
development I did not read. On the lines read nothing is vacuous or degenerate in a way that could make the chain say less than it
appears to: the counted objects are genuine, the windows and size constraints are jointly satisfiable, no type is empty.
`Bk u ≠ 0` is nowhere proved and is not needed as a statement: it is only the gate of the height clause, carried up to a slope
theorem whose hypothesis is gated the same way; the non-degeneracy comes from the Gram bounds of `LinkS` through `BesselId` (Q3b).
Not settled: whether the constructed `D7` objects are genuine or toy-filled records.

(Written incrementally; sections follow in order.)

## Q1. From `TopShape.lean:33` to the `ChainTied` at a scale x

| # | name | file:line | what it does |
|---|---|---|---|
| 1 | `UpperTheory.Top.shape_closed_link_n_of_green` | `Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/TopShape.lean:33` | `GlobalTheory.GLq.Green → TopShapeAlt True True (fun 𝒞 => Closed 𝒞 fun Fm _ => LinkN Fm) TopG`. Tactic proof: `intro`s the ~60 fields of `HypsAlt` (l.34: `hGreen 𝒜 cT hEx sel hduty … hU hG la G hla hH hV`), then `exact UpperTheory.Top.topDesWin (WithChN 𝒜) (WithChN fun Fm => 𝒜 Fm ∧ G.cls la Fm) (G.cls la) 2 3 2 0 hE …` (l.52–55). |
| 2 | `UpperTheory.Top.topDesWin` | `Development/AutomorphicArithmetic/CharacterBoxes/DesWin.lean:11` | From `hEx : DesignExists (WithTw (WithSm 𝒞')) C0` (a family exists) and closure facts `hN hEta hIRR hZ hDIV hRk hG hS hGL`, concludes `FamilyClassConnected ℰ`. Body l.23–31: picks `Fm` from `hEx`, then `exact ⟨Fm, h2 Fm hc.1.1, aGL hT hDG hCh ⟨aG, aS hT, aI, hD, J.linkMu_of_linkDIV …⟩⟩`, i.e. **`ChainTied` is `aGL` (an instance of `LinkGLOBAL`) applied to the five "global inputs" `LinkG ∧ LinkS ∧ LinkIRR ∧ LinkDIV ∧ LinkMu`.** |
| 3 | `LinkGLOBAL`, `GlobalTheoremInputs` | `Formalism/SharpRestriction/GlobalTheoremInputs.lean:162`, `:158` | `def LinkGLOBAL Fm Cabs CH C0 eD eL : Prop := ChosenE Fm C0 CH → GlobalTheoremInputs Fm Cabs CH C0 → ∃ K cHH eK CL x0 : ℝ, ∀ x ≥ x0, x ∈ Fm.Win → ChainTied Fm eD eL K cHH eK CL x`; `GlobalTheoremInputs := LinkG Fm ∧ LinkS Fm C0 ∧ LinkIRR Fm ∧ LinkDIV Fm Cabs CH ∧ LinkMu Fm`. |
| 4 | `GlobalTheory.Top.link_gl` | `Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LinkGl.lean:14` | supplies `hGL` (`hgl.2`, TopShape l.35/55): `Closed (D3 3 𝒜) fun Fm CH => TuSize Fm → DGamSize Fm → LinkGLOBAL Fm 2 CH 3 2 0`, by `hGLm.link8 2 3 …` with `hGLm := Wire.famGLmin_of_realPlaceSecondLayer (D3 3 𝒜) tie hU hG` (l.25, 29–30). |
| 5 | `Wire.famGLmin_of_realPlaceSecondLayer` | `Formalism/SharpRestriction/GlobalSchurBounds/TuSizeOfRealPlaceSecondLayer.lean:14` | builds `FamGLmin 𝒞 4` (11 family facts: mass ratio, volume = mass, gapped multiplicity, slope bounds, `FreeT`, `SlopeLine`, Hecke level-zero lattices) — five by `Closed.of_all` (proved for **every** family), six from `tie : RealPlaceSecondLayerConditions` (a `HypsAlt` field). |
| 6 | `FamGLmin.link8` → `linkGLOBAL_of_7w` → `linkGLOBAL7_min` → `linkGLOBAL7_items` | `…/GlobalSchurBounds/LogXLowerFamilyOfTheorems.lean:71`, `:56`; `…/GlobalSchurBounds/LinkMin.lean:723`, `:693` | `LinkGLOBAL7` (`LossesSmallShares.lean:464`) is `LinkGLOBAL` with `WeightVectorSmallSharesSeven` in place of `ChosenE`; `loss_requirements_of_small_shares` converts. `linkGLOBAL7_items` (LinkMin l.693–721) destructures `hIn` into `⟨lG, lS, lI, lD, lMu⟩` and calls `linkCore`. |
| 7 | **`Lnk.linkCore`** | `Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean:38` | `(hCount : CountF Fm) (hSM : SlopesMF Fm) (hSN : SlopesNF Fm) (hLat : LatF Fm) (hNodes : NodesF Fm) (hFr : FrameF Fm CH) (hLoss : LossFS Fm eL) (hChar : CharF Fm) (hWin : WinF Fm) (cTT …) (cQD …) (cTh …) (lI : LinkIRR Fm) (lD : LinkDIV Fm Cabs CH) : ∃ K cHH eK CL x0, ∀ x ≥ x0, x ∈ Fm.Win → ChainTied Fm Cabs eL K cHH eK CL x`. **This is where, for one family and one x in its windows, `ChainTied` is produced.** |

### Where the `Data` record `Dd` comes from
Inside `linkCore` (l.95ff.) the record is assembled from the family's own fields at that x: `obtain ⟨i0, av, bv, …⟩ := hLo x hxLo hxw`
picks an index `i0 : Fm.Ix x` and integer vectors `av, bv`; `let M : Mod Fm x := ⟨i0, av, bv, pt, hpt1, hpt2⟩` (l.103), and
the constants are read off `(Fm.L x i0).sc` (`a = x·b`, `L = x^eps`, `b = exp L`, l.120–131) and `Fm.D x (M.pt u0)`.
So `Dd` is built **from the family's `D x i : D7` and `L x i : SizeData₂ (D x i)`**, not from fresh numbers.
(Rest of `linkCore`, l.140–~450, not read line by line.)

The family type (`Formalism/LocalRingCardinality/DataParams₂.lean:256`):
```
structure Fam (eps : ℝ) where
  D : ℝ → D7
  L : ∀ x, SizeData₂ (D x)
  x1 : ℝ
  one_lt_family_threshold : 1 < x1
  L_x : ∀ x, x1 < x → (L x).sc.x = x
  L_eps : ∀ x, (L x).sc.eps = eps
```
(`FamP`, the indexed version with `Ix x`, `Win`, `TTn`, `Gx`, … is used on the path; its definition: see Q5.)
So a family is a choice, for every x, of a `D7` object and a `SizeData₂` record over it. Whether those carry content depends
on what `D7` is (Q5) and what the class `𝒜` demands of them (Q4).

## Q2. `Ident` and the ties: are `ASK`, `MAIN`, `w` about actual primes and an actual Frobenius?

`ChainTied` (`Formalism/SharpRestriction/GlobalSchurBounds/TieGlobal.lean:97–114`) is an `∃` over `i0, m, f, pt, av, bv, Top,
Dd : Data …, C, Xpp, ell, N, TT, T2, a, w, eT, eP, η, X', θ` of a conjunction that includes:
```
TieArith Fm x pt av (arithOf (Fm.D x i0).host.toHostRaw) ell TT T2 a w ∧ …
Ident Dd (arithOf (Fm.D x i0).host.toHostRaw) N ell TT a w eT eP ∧
Formalism.LFunctionChainParameters.LChain.SizeData₂ Dd C Xpp ∧ ErrWindows … ∧ BNBounds … ∧ GrowthInequalityRemainingHyps … ∧ CostWindows … ∧ RestSize …
```
- `Ident` (`Formalism/SizeWindowBrackets/SChain.lean:26`): `(∀ τ, Dd.aT τ = a (eT τ)) ∧ (∀ u0 j ρ, Dd.w u0 j ρ = w u0 j (eP ρ)) ∧
  Dd.gam = Real.eulerMascheroniConstant ∧ Dd.LpL = (ell chC).re ∧ (∀ u0, Dd.ASK u0 = ∑ t ∈ TT, ∑ j : Fin m, ASK D N (a t) t (w u0 j))`.
  So `Dd.ASK` is pinned to the prime sum `ASK` for the `ArithData` `D := arithOf host`.
- `ASK` (`Formalism/SizeWindowBrackets/FirstPrimeNeSecondPrime.lean:84`): `(∑ p ∈ (range (N+1)).filter (IsInert D), 2 * log p * askP D N a t w p) + log D.d * askD …`,
  `askP … p = ∑ i ∈ (Icc 1 N).filter (¬ InPhi (i • D.frob p)), max (a / p^i − w (partner t (i • D.frob p))) 0` (l.76),
  `IsInert D p := p.Prime ∧ p ≠ 2 ∧ p ≠ D.q1 ∧ p ≠ D.d ∧ ¬ InPhi (D.frob p)` (l.72). The sum runs over actual natural-number primes.
- `ArithData` (`FirstPrimeNeSecondPrime.lean:38`) is a bare record `q1 d : ℕ`, `inertia : ℕ → AddSubgroup (E0 × H)`, `frob : ℕ → E0 × H`:
  in isolation `frob` is a free function. **But on this path it is not free:** `arithOf H = cftData H.q H.d (recOf H)`
  (`TieGlobal.lean:34`), and `cftData` (`Formalism/SizeWindowBrackets/GaloisToProductIsIso.lean:25–29`):
  `inertia p := Subgroup.toAddSubgroup' ((localUnits N p).map r)`, `frob p := Multiplicative.toAdd (r (frobUnit N p))`, with
  `frobUnit N p` (l.18) the unit `w ∈ (ZMod N)ˣ` with `w ≡ p` mod the prime-to-p part of N and `w ≡ 1` mod the p-part
  (`IsFrobUnit`, l.14). `recOf H` (`TieGlobal.lean:24`) is `H.art` followed by sign/coordinate maps.
- `HostRaw.art` (`Formalism/SharpRestriction/RamificationFrobenius/TotientGaloisClasses/ConjEMemHostFIff.lean:12–47`) is a field
  `art : (ZMod (QS*q*d))ˣ →* φ.GG`, constrained by `art_spec`: for every `u` and every automorphism `τ` of `CyclotomicField (QS*q*d) ℚ`
  with `τ ζ = ζ^u`, `cycEmb (gal.symm (art u) x) = τ (cycEmb x)` for all `x : E`, where `E` is a number field, `cycEmb : E →ₐ[ℚ] CyclotomicField …`,
  `gal : (E ≃ₐ[ℚ] E) ≃* φ.GG`. So `art u` is forced to be the restriction to `E ⊂ ℚ(ζ_N)` of the cyclotomic automorphism `ζ ↦ ζ^u`
  (**inference**: `cycEmb` is injective as a field hom, so `art_spec` determines `art` uniquely). For the D7 host, `toHostRaw`
  (`…/TotientGaloisClasses/InertiaGaloisSymmetry/OfChar.lean:113`) fills `E := D.E` (a fixed field inside a cyclotomic `D.L`) and `art := D.art`.
  **Conclusion: `D.frob p` is the Artin symbol of p in an actual abelian number field E, and `ASK` is a genuine weighted count of
  prime powers p^i ≤ ~a whose Frobenius lies outside Φ.** Genuine.
- `MAIN`: `Dd.LpL = (ell chC).re` (Ident) and `TieArith`'s last clause (`TieGlobal.lean:92–93`): `ell ψ = logDerivativeAtOne χ` for
  every primitive Dirichlet character `χ` with `χ n = primVal D ψ n` — `ell` is the actual `L'/L(1, χ)`. `Dd.gam = γ`. Genuine.
  (`MAIN ell a w` in `FirstPrimeNeSecondPrime.lean:88`: `a·((log a − 1 − γ) + ell chC − (1/|Φ|) Σ_{ρ∈Φ} log w ρ)`.)
- `a`: `TieArith` says `a h = av (hval φ h)`; `av` is chosen inside `linkCore` from `LossFS` (`LossesSmallShares.lean:13`), constrained
  by `aWin (Fm.L x i0) (av t)` and tied to the family's `(Fm.L x i).aT t` (whose window is `SizeData₂.aT_win`:
  `sc.a ≤ aT t ≤ sc.a + sc.a/(k·x^{A/2})`, `DataParams₂.lean:79`). `a ≈ x·b` with `b = exp(x^ε)` (Scale defs, `DataParams₂.lean:27–31`).
- `w`: `TieArith` (l.89–91): `w u0 j g = wj (Fm.D x (pt u0)) (j+1) τ` whenever `gcode (eTau τ) = mcode g`, and
  `wj D j τ := ((D.hc τ).e ⟨j−1, _⟩ : ℚ)` (`DataParams₂.lean:73`): **the weights are the `e`-coordinates of the Harish-Chandra-type
  parameter `hc τ : HCParam R`, a data field of the `D7` object.** They are not chosen to fit the inequality at this step; their
  constraints are the window fields of `SizeData₂` (`win_thick`, `win_top`, `win_thin`, `be_close`, `b_le`, `DataParams₂.lean:150–162`:
  e.g. `sc.b ≤ wj D j τ ≤ sc.b + etaSz + 1` on thick places) and `GrowthInequalitySizes`' `∀ … a t / w u0 j ρ ≤ N`. Who fills `hc`: the
  family member `Fm.D x i`, i.e. whoever constructs the class `𝒜` (Q4). **(inference)** Any `D7` whose `hc` lands in these windows
  qualifies; nothing at this step ties `hc` to an automorphic representation beyond what the `D7` fields demand.

**Summary Q2.** ASK and MAIN are tied, by definitions read here, to the actual primes, the actual Artin map of an actual abelian
field inside ℚ(ζ_N), and the actual `L'/L(1,χ)`. The weights `w` and the scale `a` are data of the family's `D7`/`SizeData₂`
records, constrained to windows; their meaning depends on how the family is constructed.

## Q3. `DIV`, `LinkDIV_at`, `LinkG_at`: height of a nonzero section against local orders

### What the inequality is, in Lean
- `Data.DIV` (`Formalism/RankGapBounds/MeanBoundSecondForm.lean:118`):
  `∀ u0 (u : W u0), D.muCC u0 + D.h u0 u − D.Fo u0 ≤ (∑ t, (m·(ph (aT t) − aT t·logOm) − aT t·log (T u0 u))) + cDiv·nT·a·La + cDiv·m·(B0+Nc)·x^(eDiv·ε)`.
  On its own a real-number inequality on record fields. Its partners in `SizeData₂ Dd C Xpp` (`SChain.lean:17`) give the
  mechanism: `Losses` (`MeanBoundSecondForm.lean:148`) `umean (ASK − Ga) ≤ LoP` (the prime count is at most the gains plus a loss),
  `SlopesN` (`:143`) `muM + Ga + Fo − Ee − Lo ≤ muN` (the gains raise the slope of the kernel lattice `Nu`), `SlopeIneq` (`:151`, a
  slope/frame inequality `s − log|W| − (1−del)⁻¹(4 uF log(1+HH/uF) + (η+4√e)HH) ≤ muCC`), `HHBound` (`:158`). **(inference)** Read
  together: ASK ≲ Ga ≲ slope of `Nu` ≲ (via the map `Bk : Nu → dual RR`) `muCC + h − Fo` ≤ MAIN + error. This is a Bost/Arakelov
  slope-inequality argument: vanishing at inert places (gains) is paid for by the height of the map `Bk`.
- `LinkDIV_at` (`Formalism/SharpRestriction/GlobalTheoremInputs.lean:77–89`), quoted where it matters:
  `(∀ u, D.div.Bk u ≠ 0 → Formalism.HN.htMap (D.div.Nu u).b (D.div.Nu u).X D.div.RR.dualB D.div.RR.dualX (D.div.Bk u) ≤ D.div.h u) ∧
   (∀ u, D.div.RR.muDual + D.div.h u − L.Fo ≤ L.MAIN u + C·|TT|·a·La + C·m·(B0+Nc)·x^(Cabs·ε)) ∧ …`
- `LinkG_at` (`GlobalTheoremInputs.lean:122–136`): per inert place `w` with residue char ≤ X'': `0 ≤ gain j w ≤ 4|TT|a/p` and
  `(∑_j ∑_{t∈TTw w} (vonMangoldtClassSum j t p − loG …)) − m·flG … p ≤ (∑_j gain j w) − tau w`, with
  `vonMangoldtClassSum j t p = ∑_{i odd, i < log_p a + 2} max 0 (aT t / p^i − wPart j t p i)` (`DataParams₂.lean:240`).

### What the objects are
- The "section" is `D.div.Bk u : (Nu u).V →ₗ[K] Module.Dual K RR.V` — **a data field of `DivData`** (`Formalism/LocalRingCardinality/DataArith.lean:139–156`),
  `K = D.what₂.LL` a totally complex Galois number field (D7 instance fields `nfLL`, `tcLL`, `galLL`). `Nu u`, `RR : HLat K` are
  Hermitian lattices (basis `b`, archimedean metrics `X`, `𝓞 K`-lattice `L`).
- "Height" is `htMap` (`Formalism/HarderNarasimhan/StatementPl.lean:60`): `(1/nPl K) · ∑_v log (opNormAt … v φ ^ 2)`, the archimedean
  log-operator-norm of the linear map averaged over infinite places. Genuine notion (an Arakelov height of a map between Hermitian
  vector bundles over Spec 𝓞_K). Note `Real.log 0 = 0` in Mathlib, so `htMap 0 = 0`; the clause is gated by `Bk u ≠ 0` anyway.
- `D.div.h u` is **not free**: `FamP.h_eq : ∀ x, x1 < x → ∀ i u, (D x i).div.h u = DV.hExpl6 (D x i) (L x i) (X x i) Csz u`
  (`Formalism/SharpRestriction/ParConsts.lean:73`, field of `FamP`), and `hExpl6` (`Formalism/LocalRingCardinality/KernelPlaceMeanBound.lean:25`)
  is an explicit expression (`SZbP + ∑_j kernelPlaceMeanBound − ∑_j L6lo − meanE log κ`, with Gamma-function "hook" terms `logHook`).
- `gain`, `tau`, `io`, `E`, `F`, `wPart`, `TTw`, `supp`, `lenMN` are **free data fields of `SizeData₂`** (`DataParams₂.lean:76–178`),
  constrained only by support/vanishing fields (`gain_supp`, `gain_g`, `not_inert`, …) and by `LinkG_at`. **(inference)** Per place,
  `LinkG_at`'s class-sum clause can be met by choosing `gain j w` equal to the class sum (it is ≤ |TT|·(a/p)(1+o(1)), within the cap
  `4|TT|a/p`), so `LinkG` carries little by itself; the weight is moved into `Ga = ∑_w sz w (∑_j gainD j w − tau w)` and must then be
  paid in `SlopesN`/`DIV`, which do constrain it.
- Where `LinkDIV` is proved for the family used: `topDesWin`'s `hDIV` is `closed_linkDIVt_of_closed_bridge_kernel (D3 3 𝒜) 2 (RankOfDivisionKernel …) hBR`
  (TopShape l.47; `…/ThirdPlaceSeries/DIVRecBridgeSel.lean:197`) → `linkDIVt_of_bridge_kernel` (`:193`) → `linkDIVt_of_rowsT`
  (`Formalism/LocalToGlobal/Divisibility/RecBridgeTied.lean:200`) → `linkDIVt_of_rowsF` (`…/Divisibility/RecBridge.lean:656`), which
  applies `linkDIV_at_words` to `P.wordFacts` for a `DivisionPackageFace` `P` obtained from `B.pkg hN` (a field of `BridgeRowsF`).
  The package (`RecBridge.lean:600–626`) carries `hBk : ∀ u x y, D.div.Bk u (eNu u x) (eRR y) = Pk.core.cols.col.B (wU u) x y`
  (Bk is identified with a column pairing `B` of an "indefinite package" `Pk`) and `rhs : ∀ u, (R u).rhs ≤ L.MAIN u + …`. It is built
  by `DivisionPackageFace.ofOpen` (`…/Divisibility/RecBridgeMkF.lean:15`), whose `rhs` is `rhs_le_record … (H u) …` from
  `H : ∀ u, NumFacts …` and whose `hTie` uses `hh : D.div.h u = hExpl6 …`; reached through `pkg_of_rowsK_alt`
  (`DIVRecBridgeSel.lean:113`), which takes `hOpen` (supplying the `DivInputs0R` inputs) as a hypothesis. **The package hypotheses
  are supplied in `TopShape` by `bRest := link_brest_alt …` and `wire_sel_alt …` (TopShape l.36, 44–46), from `HypsAlt` fields
  (`sel selS selP selDH selC selB hRB hPA hDivG hDcPtG rRows tie`).** I did not open `link_brest_alt`, `wire_sel_alt`, `toRows_alt`.
- **Is `Bk u ≠ 0` ever discharged?** Not on any line I read. The gated clause is passed on as a hypothesis
  (`frameReal_at_of … (hht : ∀ u, D.div.Bk u ≠ 0 → htMap … ≤ D.div.h u)`, `Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean:681`)
  into `FrameReal_at`. Whether the slope step (`SlopeIneq`, via `FrameReal`) needs `Bk u` injective or nonzero, and where that is
  proved, was not settled in the first pass. Settled in Q3b below: it is a gate that is never discharged, and the slope theorem takes it gated.

### Vacuity checks (Q3)
- `Fm.Ix x` empty? `ChainTied` itself asserts `∃ i0 : Fm.Ix x`; `linkCore` produces `i0` from `LossFS`. Not vacuous.
- `TT` empty? `RestSize` (`SChain.lean:53`) demands `x^(−ε/8)·n/2 ≤ nT = TT.card` with `n ≥ 1`: nonempty for large x.
- `m` zero? `RestSize`: `x^(1/2−ε) ≤ m`. Not zero. `Word` nonempty: `instance … Nonempty D.what₂.Word := ⟨D.u₀⟩` (`TieGlobal.lean:13`).
- The class `𝒜` empty? No: `HypsAlt.hEx : MinkDiv → ExS 𝒜 cT`, and `ExS` (`Development/AutomorphicArithmetic/CharacterBoxes/ExS.lean:10`)
  is `∀ la G, 1 < la → HostExW la G.req → DesignChoices (WithTw fun Fm => 𝒜 Fm ∧ G.cls la Fm) 3 cT`, and `DesignChoices`
  (`Formalism/SharpRestriction/DesignExistsOfChoices.lean:22`) is `∃ ε0 > 0, ∀ eps ∈ (0, ε0], ∀ K, ∃ Fm : FamP eps, 𝒞 Fm ∧ …`.
  So for every requirement `G` with hosts, a family in `𝒜 ∩ G.cls la` must be exhibited. `TopShape` uses exactly this (l.50: `hEx hM la G hla hH`).
- Windows: `HasWindows` is `∀ y, ∃ Y ≥ y, [Y, Y^la] ⊆ S` (TRACE_TOPDOWN §4); not vacuous.
- Size constraints, jointly (**inference**, arithmetic on the stated exponents): `RankVal` gives `√(x·x^{−ε/8}) ≤ m ≤ 2√(x·x^{−ε/8})`,
  i.e. `m ≈ x^{1/2−ε/16}`, inside `[x^{1/2−ε}, x^{1/2+ε/2}]`; `n ≈ x^{2+8ε}` so `n²x^{1/2−ε} ≈ x^{4.5+15ε}`; `k ≈ x^{9/2+10ε}` lies in
  `[x·m, n²x^{1/2−ε}] ≈ [x^{1.5}, x^{4.5+15ε}]`. Jointly satisfiable.
- Host conditions (`WinPair`, `CharacterBoxes/ExistsPageN.lean:27–37`): `q ≡ 3 (8)`, `d ≡ 7 (16)`, `q ∣ d+1`, every odd prime
  `p ≤ Y^{ε/5}` divides `d+1`, `log q ∈ (z/2, z]`, `log d ∈ (z'/2, z']` with `z = Y^{ε/5}`, `z' = z·log²Y`. **(inference)** Consistent:
  `d+1 ≡ 8 (16)` and `d+1 ≡ 0` mod the odd number `q·∏_{p≤z} p` are compatible by CRT; that modulus is about `exp(2z)`, far below
  `exp(z')`, so primes `d` in the progression in that range exist by Linnik/PNT in progressions. `(−d/p) = 1` for small odd `p`
  (a `Host` field) is then automatic since `−d ≡ 1 (mod p)`. No contradiction found. (Whether the tree proves the existence is
  `QH.pairEx`, `MeanSquareBounds/pairEx.lean:112`, per TRACE_TOPDOWN; I did not reread it.)

## Q3b. Where the nonzero map `Bk` is supplied (follow-up, 2026-11-20)

Tom: "check where the nonzero map Bk is supplied". Read as text by the same method; nothing checked by Lean.

**Answer.** Nowhere, and the chain does not need it as a statement. `Bk u ≠ 0` occurs only as the gate of the height clause.
That gate is carried unchanged from the package at the bottom to the slope theorem at the top, and the slope theorem's own
hypothesis is gated the same way, so no step ever has to prove a map nonzero. What makes the maps non-degenerate is a
different input: Gram (frame) bounds on the maps `Pu u` of the family's `SData`, which reach `Bk` through `BesselId`. Both
inputs are `HypsAlt` fields, so (Q4) they hold by construction of the class; their substance is again in the unread family
construction.

### The gate, bottom to top

| # | where | what happens to `Bk u ≠ 0` |
|---|---|---|
| 1 | `wordFacts_of_clauses`, `Formalism/LocalToGlobal/Divisibility/RecBridge.lean:179–202` | the package's clause `hcl.2.1` (in `DivClausesR`) and `hPos : P.cols.col.B (wU u) ≠ 0 → ∀ v, 0 < opNormAt … (P.cols.col.B (wU u))` give the height bound through `htMap_le_of_bound` (l.161), **under `hne : B ≠ 0`** (l.201–202: `intro hne; exact htMap_le_of_bound _ _ _ _ _ hcl.2.1 (hPos hne)`) |
| 2 | `wordFacts_of`, `RecBridge.lean:135–153` | takes `c2 : B ≠ 0 → ht ≤ hu - kap`; `ne_zero_of_coord` (l.52–60) turns `Bk u ≠ 0` into `B ≠ 0` (`B` is `Bk u` in coordinates, `hB : D.div.Bk u (eN x) (eR y) = B x y`). Output `WordFacts` (l.128), second clause: `D.div.Bk u ≠ 0 → htMap … (D.div.Bk u) ≤ D.div.h u` |
| 3 | `linkDIV_at_words`, `RecBridge.lean:327–339` | copies it (`fun u hu => (hW u).2.1 hu`) into the sixth conjunct of `LinkDIV_at` (`Formalism/SharpRestriction/GlobalTheoremInputs.lean:80`) |
| 4 | `frameRealF_of`, `Formalism/SharpRestriction/GlobalSchurBounds/TopDensityNGeSixteen.lean:695–717` | `obtain ⟨hOne, -, -, -, hRR, hht, -⟩ := lD x e0 i`, then `frameReal_at_of … hOne hht …` (l.679–690), which stores `hht` as a field of `LatGeom` |
| 5 | `LatGeom`, `Formalism/SizeWindowBrackets/FrameTraceRatioFinEquiv.lean:59–77` | the field at l.74: `∀ i, B i ≠ 0 → htMap (b i) (X i) b' X' (B i) ≤ h i` |
| 6 | `joint_a_ramified_holds : JointARam`, `Formalism/SizeWindowBrackets/ChainSlopeWindows/JointDModelAppliesUnitLattice.lean:254` → `ramification_condition_holds` (l.215–252) → `flat_lattice_theorem_holds : TheoremFLat` (l.187) | consume `LatGeom` as a whole |
| 7 | `TheoremF`, `Formalism/HarderNarasimhan/StatementFrameF.lean:26`; proved as `theoremF : TheoremF := frame_theorem_log_ideal` (`Formalism/HarderNarasimhan/ShiftInvariance.lean:61`), `frame_theorem_log_ideal := theoremF_of_sharp frame_theorem_sharp` (`Formalism/HarderNarasimhan/HarderNarasimhanProofs/TheoremFSharp.lean:400`) | **its hypothesis is the gated clause itself** (`StatementFrameF.lean:42`: `(∀ i, B i ≠ 0 → htMap (b i) (X i) b' X' (B i) ≤ h i) →`) |

The clause the first pass found at `TopDensityNGeSixteen.lean:681` is row 4.

### What the slope theorem asks in place of a nonzero map

`TheoremF` (`StatementFrameF.lean:26–60`; the same content as `LatGeom` + `LatNum` + two frame conditions) takes: maps
`B i : V i →ₗ[K] W` with `(N i).map (B i) ≤ cc`; the gated height bound; `0 ≤ δ < 1` and
`(1 − δ) · card (κ ⊕ κ₁) ≤ card κ`; matrices `Ball i : Matrix (κ ⊕ κ₁) (ι i) ℂ` whose `κ` rows are `B i` at one infinite
place in changed bases (`Ball i (Sum.inl k) j = (Y'⁻¹ * (LinearMap.toMatrix (b i) b' (B i)).map v.embedding * Y i) k j`) and
whose `κ₁` rows are free; weights `γ i > 0`; and two frame conditions on `Ball`:
- deviation: `∑ i, hs2 (frK (γ i) (Ball i) − id) ≤ e · ∑ i, card (ι i)` with `0 ≤ e ≤ 1/4`. By `BridgeHS` and `KdG`
  (`FrameTraceRatioFinEquiv.lean:19–21, 92–95`) the summand is `‖γ_i · (Ball i)ᴴ (Ball i) − 1‖²_HS`.
- trace ratio: `tr (Q ∘ Q) ≤ (1 + η) (tr Q)² / card (κ ⊕ κ₁)` with `Q = frQ γ Ball`, by `QmG` (l.23)
  `Q = ∑ i, γ_i · (Ball i)(Ball i)ᴴ`.

**(inference, mine, not in their text)** These two conditions are what exclude degenerate maps. A zero `Ball i` costs
`card (ι i)` in the deviation sum, so with `e ≤ 1/4` at most a quarter of the total dimension can sit on zero blocks. If
every `B i` were zero, every `Ball i` would live on the `κ₁` rows, so `Q` would be supported on a block of size `card κ₁`
and Cauchy–Schwarz gives `tr Q² ≥ (tr Q)² / card κ₁`; with the trace ratio that forces
`card (κ ⊕ κ₁) ≤ (1 + η) card κ₁`, i.e. `card κ ≤ η · card κ₁ ≤ η δ/(1 − δ) · card κ`, impossible for small `η`, `δ`
unless `tr Q = 0`, which the deviation bound forbids. So the hypotheses force the `κ` rows (the `B i`) to carry about a
`1 − δ` share of the mass in aggregate, while leaving any single `B i` free to vanish; for such an `i` the theorem asks no
height bound. Not checked: how the proof of `TheoremF` treats an index with `B i = 0` (`frame_theorem_sharp`,
`TheoremFSharp.lean`, 402 lines plus its imports, not read; `grep` finds no case split on `B i = 0` there or in
`ChainSlopeWindows/`).

### Where the frame data comes from: `matKF_of`

`linkCore`'s input `hFr : FrameF Fm CH` is assembled in `LinkMin.lean:705–720` from `matKF_of`. `matKF_of`
(`TopDensityNGeSixteen.lean:1348–1390`) proves `MatKF Fm` (l.854: for large `x` and every member, `MatK_at (Fm.D x i) η0 e0`,
l.807–820, with `η0 ≤ exp (−x^(eps/8))` and `√e0 ≤ exp (−x^(eps/8))`) from three family inputs
`lS : LinkS Fm C0`, `cPr : ChosenProviso Fm C0`, `lD : LinkDIV Fm Cabs CH`:
- `hBes : BesselId (Fm.D x i) := (lD x e2' i).2.2.2.1`, used as `blockReal_at_of _ hBes`: the block identity (the `κ` rows
  of `Ball` are `Bk`), by `block_eq` (l.1245–1262).
- `obtain ⟨s1, s2, -⟩ := hS hP` from `LinkS_at`: `s1` the off-diagonal Gram bound, `s2 : ∀ u, hsDiagFull D u ≤ e0 * duS u`
  the diagonal one; `unfolding_constant_pos_of_diagonal _ u e0 he1 (hdu u) (s2 u)` gives `0 < γ u` from it.
Then `matSF_of` (l.862) adds `Dall ≤ (1 + η1) · Dstar` (third clause of `LinkS_at`) and the ramified share (`RamShareF`,
l.858), and `matRealF_of` (l.750), `frameRealF_of` (l.695) assemble `FrameReal_at` (l.519–532), whose last clause is
`InputSG Bf γ D.what₂.Dstar η0 η1 e0` (`FrameTraceRatioFinEquiv.lean:30–35`: off-diagonal
`hsSq (KpG B ga i j) ≤ (1 + η0) · card (ι i) · card (ι j) / Dstar`, diagonal `hsSq (KdG B ga i − 1) ≤ e0 · card (ι i)`,
`card α ≤ (1 + η1) · Dstar`). `RamLin`/`CorLin` (same file, l.141–165) turn `InputSG` into the two frame conditions above.

### The two inputs, as defined

- **`LinkS_at`** (`GlobalTheoremInputs.lean:145–148`): under `C0⁻¹ ≤ duS u · Gam² / Dstar ≤ C0`, the three Gram clauses.
  `hsDiagFull D u = S.hsNormSq (S.KD D u u − id)` (l.142); `S.KD D u u' = Kmat D.s u u' : D.s.Cu u' →L[ℂ] D.s.Cu u`
  (`Formalism/SharpRestriction/CuspSpanNormBounds/RelevantZeroGramTerms.lean:339, 509`), built from the maps
  `Pu u : Cu u →L[ℂ] HH`, a field of the record `SData` (`…/CuspSpanNormBounds/DataS.lean:43`; `HH` has dimension `Dall`
  by `D7.s_HH`). `Kmat`'s body was read only as far as its type; that it vanishes when `Pu u` does is their `dall_pos`
  (`TopDensityNGeSixteen.lean:1402ff.`: if `Pu u = 0` then `S.KD D u u = 0` and `hsDiagFull D u = duS u`, contradicting
  the diagonal bound with `e0 < 1`). **This diagonal bound is the per-word non-degeneracy statement of the chain: the
  normalised Gram operator of `Pu u` is the identity up to `e0 · duS u` in Hilbert–Schmidt norm squared, with
  `√e0 ≤ exp (−x^(eps/8))`.**
- **`BesselId D`** (`GlobalTheoremInputs.lean:65–67`) `= D.BuRational ∧ adm13 D` (assembled as `⟨hBR, h13⟩` in
  `linkDIV_at_words`, `RecBridge.lean:331`).
  `BuRational` (`Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean:364`):
  `D.what₂.Bu u (D.jN u φ) (D.jEE x) = D.what₂.embLL (D.div.Bk u φ x)`.
  `adm13` (`Formalism/SharpRestriction/Divisibility/LocalQuadraticParts.lean:330`): an isometry `V` of `EE` and, for each
  `u`, a scalar `a ≠ 0` and an isometry `U` of `Mu u` with `D.what₂.Bu u φ F = a * D.besS u (U φ) (V F)`.
  `besS u φ F = inner ℂ (D.sEE F) (D.s.Pu u ((D.s_Cu u).symm ⟨(D.eMu u φ).1, _⟩))` (`RhoDet…lean:353`).
  So `Bk u`, read through `embLL` on the rational points `jN`, `jEE`, is a nonzero multiple of the matrix coefficients of
  `Pu u` after two isometries: `Bk u = 0` exactly when those coefficients vanish on the rational points.

### Who supplies them for the family (`TopShape.lean:33–55`)

| input | supplied by | from which `HypsAlt` fields |
|---|---|---|
| gated height clause, `OneMapIntoCC` | `DivisionPackageFace.wordFacts` (`RecBridge.lean:633`) inside `linkDIVt_of_rowsF` (l.656–693), from the package `B.pkg` | `bRest`, `wire_sel_alt` (TopShape l.36, 46); `oneMap` from `hRB … .oneMap` (l.38–39) |
| `BuRational` | `BridgeRowsF.bu` (`RecBridge.lean:652`), passed as `hb x … i` | `(r hc hT hD).bu` (TopShape l.46), `r` from `bRest := link_brest_alt 𝒜 sel selS selP selDH selC selB hRB hPA hDivG hDcPtG rRows tie` (l.36) |
| `adm13` | `BridgeRowsF.c5 : ComplementCountFamily Fm` (`RecBridge.lean:651`), passed as `h5 x … i` (l.691, in the position of `linkDIV_at_words`'s hypothesis `h13 : adm13 D`) | `hC5 := selection_closed_of_wu_decay_alt 𝒜 sel selS selP selDH selC selB hWu hRF selJ jOn rRows` (TopShape l.42) |
| `LinkS` (Gram bounds) | `topDesWin`'s argument `hS : Closed (Des 𝒞 C0) fun Fm _ => TuSize Fm → LinkS Fm C0` (`DesWin.lean:21`), used as `aS hT` (l.30) | `link_alt_alt_bis 𝒜 sel selS hWu hRF hTF c30 hc30 sTy sNG sM sLp sO h30 hInstR` (TopShape l.55) |
| `δ = delp < 1` | `LinkIRR` (`GlobalTheoremInputs.lean:57–59`: `delp ≤ exp (−x^(ez/7))`) | `closed_linkIRR_of_join_count hGreen 𝒜 sel cIc hcI irrC` (TopShape l.54) |

So the non-degeneracy rests on `hWu : WuDecayOfGap`, `hRF : RowsFinDim`, `hTF` and the counting fields (`c30 hc30 h30`,
`sTy sNG sM sLp sO`, `hInstR`), which give the Gram bounds on `Pu`, and on the selection fields that give `adm13` and
`BuRational`. `Pu`, `besS`, `Bu`, `jN`, `jEE` are data fields of `D7`/`SData`: whether the main-path family fills them with
a genuine period map or with a toy record (Q5) decides whether these bounds carry content, and that is in the unread
construction.

### Verdict for this question

| item | status | evidence |
|---|---|---|
| a proof of `Bk u ≠ 0` | none on the path, none needed | rows 1–7 above |
| gate carried unchanged from package to slope theorem | yes | `RecBridge.lean:128, 135–153, 179–202, 327–339`; `TopDensityNGeSixteen.lean:679–717`; `FrameTraceRatioFinEquiv.lean:74`; `StatementFrameF.lean:42` |
| non-degeneracy supplied by frame bounds (`InputSG`) and the block identity | yes, as hypotheses of `TheoremF` | `StatementFrameF.lean:26–60`; `FrameTraceRatioFinEquiv.lean:30–35, 141–165` |
| frame bounds for the family | from `LinkS` (diagonal Gram bound on `Pu u`) | `GlobalTheoremInputs.lean:142–148`; `TopDensityNGeSixteen.lean:1348–1390` |
| `Bk` tied to `Pu` | by `BesselId = BuRational ∧ adm13` | `GlobalTheoremInputs.lean:65`; `RhoDet…lean:353, 364`; `LocalQuadraticParts.lean:330` |
| all `B i` zero contradicts the frame hypotheses | inference (Cauchy–Schwarz on the `κ₁` block) | above |
| a single `B i` zero is allowed and handled by the proof of `TheoremF` | not checked | `TheoremFSharp.lean` not read |
| the Gram bounds hold for a genuine `Pu` | undecided | `link_alt_alt_bis` and the family construction not read |

## Q4. `HypsAlt` and how it is shown nonempty; the first deep input

### `HypsAlt` (`Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/Hyps.lean:22–90`), by kind
- **Data (8):** `𝒜 : FamClass` (a predicate on families; `FamClass := ∀ {eps}, FamP eps → Prop`, `ParamsHeightRankConstant.lean:157`),
  `σ : RawSel BundleCondition 𝒜` (a selection of bundles per family member), `cT : ℝ → ℝ → ℝ`, `c30 : List ℝ → CountingConstants`,
  `cIc : ℝ`, and the Prop-valued "settings" `sTy sNG sM` (types `TypeP`, `RowNGP`, `RowMainEqP`).
- **Existence (1):** `hEx : MinkDiv → ExS 𝒜 cT` — families of the class exist in every requirement class (Q3).
- **Closure properties of the class (≈30):** `Closed (…𝒜) fun Fm _ => P Fm` for `P` = `TuSize` (`hTu`), class-number formula (`hn4`),
  frame `TFrame` (`hTF`), counting (`h30`), `jOn`, `aPt0 aPtTw aPer0 aPerTw aP10 aAtG aC2` (period / twisted-point / column admissibility),
  `irrC` (row counts), `zL` (a surjectivity), `tie : RealPlaceSecondLayerConditions`, `sO`, `nRest : N (D3 3 𝒜)` (here `N = Closed · LinkN`).
- **Pointwise properties of selected bundles (≈12):** `hRB hTw hPA hLamP hDivG hDcPtG hInstR selJ` (`∀ Fm ∈ 𝒜, ∀ x > x1, ∀ i, …` of
  `selectionBundleOfRawSelection σ …`), `hduty : 𝒜 Fm → Duty Fm` (`Duty`, `Formalism/LocalToGlobal/ClassOfRecordOfChoice.lean:77`:
  `PageFix ∧ PageWin ∧ SmallFirstModulusBelowScale ∧ TameDistinctF ∧ ChosenWall ∧ TupUsedF ∧ TwAllF`), `hMt`, `rRows`, `hServ`, `sLp`.
- **Global statements, not about 𝒜 (≈8):** `hLit : LitThin`, `hWu : WuDecayOfGap`, `hRF : RowsFinDim`, `hc30`, `hcI : 0 < cIc`,
  `hU : ∀ D, MassRatioUnderVolume D`, `hG : ∀ D, GenusMassAt D 2`.

How `TopShape` uses them (l.34–55): `LinkG` from `hduty` (`closed_linkG_of_duty`, `…/ThirdPlaceSeries/LinkG.lean:13` → `linkG_concrete5`,
`Formalism/LocalToGlobal/GroupLattices/LinkGConcreteNoKer.lean:54`); `LinkGLOBAL` (hence `ChainTied`) from `tie hU hG hduty`
(`link_gl`); `LinkDIV` from the bundle fields via `link_brest_alt` / `wire_sel_alt`; `LinkIRR` from `hGreen cIc hcI irrC`; `LinkN`
from `nRest`; family existence from `hEx` (via `designExists_of_tuSize_aux4n_litThin`, l.50).

### Nonemptiness: `nonempty_hyps_definite_side_of_closed_bound`
- `…/ThirdPlaceSeries/SiegelEisensteinSecondTermHypotheses.lean:44`: from `P : UnitaryGroupThirdPlaceHypotheses`,
  `F : ThetaLocalInputs`, `hA : ThetaIntegralsAgree`, `hM : LocalMatching`, `hX : CovolumeBoundOfX`, `hL : RecTExists` and a
  `LinkedAt` hypothesis, gives `Nonempty (HypsAlt S0.NL DefiniteSideCondition)`; body ends with
  `hypotheses_nonempty_of_unramified_exponents_alt P hRat hL … hEv (hN …) hFun hL3` (l.68).
- `hypotheses_nonempty_of_unramified_exponents_alt` (`…/ThirdPlaceSeries/HypothesesNonemptyOfUnramifiedExponents.lean:41`) obtains
  `⟨hP, hMem, hEx⟩ := large_unramified_exponent_bundles_exist_alt P hR hL cDep A hA` (l.43) and `hAll := allRows_of_open0_alt …` (l.54),
  then `exact nonempty_hyps_of_allRows_alt hP litThin wuDecayOfGap rowsFinDim_link … (fun _ => hMem) hEx hAll` (l.57–61).
- `nonempty_hyps_of_allRows_alt` (`…/ThirdPlaceSeries/NonemptyHypsOfAllRows.lean`, 103 lines) builds the record: the class is
  `𝒜 := cls (sAnd Q' R) Lk E` obtained from `UpperTheory.Top.classSel` (`Development/AutomorphicArithmetic/CharacterBoxes/ClassSel.lean:14–28`),
  i.e. **the class of families satisfying a conjunction `sAnd Q' R` of slot predicates assembled from the ~30 `RowL` rows of `hAll`**;
  each `HypsAlt` closure field is then a projection of that conjunction (`Closed.sub … s1/s3`), and `hEx` comes from
  `memberTop_final_contextParameters … hE` (ClassSel l.25). **(inference)** This is the "tautological class" pattern: the class is
  defined as "families with properties P₁…P₃₀", so the closure fields are free, and all content sits in (i) the existence statement
  `hE`/`ExBL` that such families exist and (ii) the `RowL` rows (`hAll`) asserting each property is eventually attainable. Sound,
  not degenerate, but it means `HypsAlt` is not an independent check: its fields are true by construction of `𝒜`.
- The existence: `large_unramified_exponent_bundles_exist_alt` (`…/ThirdPlaceSeries/MemberBundlesLargeUnramifiedExponents.lean:~65`,
  delegating to `member_bundles_large_unramified_exponents_alt`, l.~10–50) builds it from about 30 fields of `P`
  (`globalArtinReciprocity`, `harishChandraModules`, `casselmanWallach`, `discreteSeriesClassification`, `siegelWeilUnitaryConvergent2`,
  `weilSiegelFormulaUnitary`, `siegelEisensteinContinuation`, `greenCuspidal`, …).

### Where `P` comes from
`P = published_results_eigen O` (`…/ThirdPlaceSeries/EveryCharacterOfLiteratureOfVWin.lean:666–727`), a structure
`UnitaryGroupThirdPlaceHypotheses : Prop` with 61 fields (`…/ThirdPlaceSeries/BernsteinUnitaryProductIrreducible.lean`), each filled by a
named theorem `…_of_literature O`, each of which is a one-line term pointing to a proved theorem elsewhere, e.g.
`green_regular_characters_of_literature O := PositivityTheory.Stage1.PM.greenRegularCharacters` (l.399–400),
`global_artin_reciprocity_of_literature O := GlobalTheory.globalArtinReciprocity_holds` (l.243),
`siegel_weil_unitary_convergent_of_literature O := UpperTheory.Lit.Sw47.convergent` (l.481–482). `O : OpenLiteratureStatements` has
three fields (l.214–218) and is filled at the top by proved terms (TRACE_TOPDOWN item 5). None of the `…_of_literature` bodies uses `O`
in the lines read. So nothing here is an assumed hypothesis; every input is a proved term in the text.

### The first deep arithmetic input, and how it is proved
Order of use on this path (TopShape is reached only after `Nonempty HypsAlt`, whose first consumed literature field in
`member_bundles_large_unramified_exponents_alt` is `P.globalArtinReciprocity`):
1. **`GlobalTheory.Published.GlobalArtinReciprocity`** (`Development/AbelianVarietyTheory/PublishedTheorems/AutomorphicForms₂/ExistsUniqueHcharOfFiniteOrder.lean:70`):
   `∀ E Ω [NumberField E] [IsAlgClosure E Ω], ∃ art : Ideles E →* Gab E Ω, IsGlobalArtin art`, with `IsGlobalArtin` (same file, l.~25–45) =
   open quotient map, kernel = closure of `E^× · (connected component at ∞)`, local units ↦ inertia, uniformizers ↦ Frobenius,
   local image = decomposition group. In plain mathematics: **the global Artin reciprocity isomorphism of class field theory
   for every number field.** A genuine, deep statement (Mathlib does not have it). Proof: `GlobalTheory.globalArtinReciprocity_holds :=
   CompanionTheory.FamInh.globalArtin` (`Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GlobalArtinReciprocityHolds.lean:5`);
   `globalArtin := fun E Ω … => ⟨(art0 E Ω)⁻¹, isGlobalArtin_inv⟩` (`CompanionTheory/AutomorphicTheory/PlaceSeparation/IsOpenQuotientMapArt0.lean:233`),
   `art0 := (topologicalAbelianizationEquiv E Ω).symm … ∘ artinMap E Ω ∘ IdeleClassGroup.mk E` (l.19–21), with `artinMap`, `ker_artinMap`,
   local surjectivity from `GroundTheory.GlobalFields.{GlobalArtinMap, GlobalReciprocity, ClassFieldConsequences}`. **Long development, not
   short:** `cone.py` on `IsOpenQuotientMapArt0` reaches **305 of their modules, 3 MB of source** (root external: Mathlib only). I read
   only the top 40 lines and the last 6; whether `artinMap` is itself built honestly I did not check.
2. The deep input the brief names: **`UpperTheory.GalStar.Row0b`** (`Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/TypeConditions/WeightsConjBis.lean:69`):
   for every CM field `E`, prime `l`, `ι : Q̄_l ≃ ℂ`, `a ≥ 1`, every irreducible cuspidal automorphic subrepresentation `π : CuspSub E a`
   that is regular algebraic (`(CG.mk π).IsRegAlg`) and polarized (`PolarizedPair π χ`) there exist `r : G E Ω →* GL (Fin a) (Q̄_l)`, `wt`, `HT`
   with `PropsB` (continuous, semisimple, local-global compatibility away from l, Hodge–Tate weights from the infinitesimal character,
   conjugate-symmetric weights, crystalline/de Rham/potentially semistable at l). In plain mathematics: **existence of the Galois
   representations attached to regular algebraic polarized cuspidal automorphic representations of GL_a over CM fields** (Harris–Lan–Taylor–Thorne,
   Chenevier–Harris, Caraiani). `CuspSub` (`Development/AbelianVarietyTheory/Definitions/GlobalTwisting/DifferentiableAtChart.lean:382`) is a genuine-looking
   definition: a nonzero irreducible stable submodule of smooth functions on `GL_a(𝔸_E)` all of whose elements are cusp forms
   (`IsAutForm`: left `GL_a(E)`-invariant, open level, K-finite, Z-finite, moderate growth; `IsCuspidal`). Proof:
   `galoisLocalGlobalStrong_recParameter : Row0b recT := galoisRepresentations_of_thetaLift UpperTheory.TP.K.tLiftK`
   (`…/GaloisRepresentations/IntegralStructures/RowSrc.lean`), `galoisRepresentations_of_thetaLift up := galoisLocalGlobalStrong_of_geometry_lift
   UpperTheory.Gal.Int.Geo.geoOne_holds up` (`…/IntegralStructures/GaloisRepresentationsOfThetaLift.lean:6`). **Long development:** `cone.py` on
   `RowSrc` reaches **66,168 of their modules, 437 MB**. Not short; not quoted further because I did not open `tLiftK`,
   `geoOne_holds` or `galoisLocalGlobalStrong_of_geometry_lift`.

Module counts (`cone.py`, import lines only): `TopShape` 16,991 (155 MB); `HypothesesNonemptyOfUnramifiedExponents` 79,669 (539 MB);
`LossesSmallShares` (`linkCore`) 840 (9 MB); `LinkGConcreteNoKer` (`linkG_concrete5`) 2,478 (23 MB); `RowSrc` 66,168 (437 MB);
`IsOpenQuotientMapArt0` 305 (3 MB).

## Q5. Standard ways a sound chain can fail to say what it appears to say

| notion on the path | where defined | what it is in Lean | verdict |
|---|---|---|---|
| `D7` (the family member) | `Formalism/LocalRingCardinality/RhoDetPrimeEqMuTildeMulChiPow.lean:76` | a ~120-field structure: `R : Ranks`, `host : Host R`, `what₂ : Rows.Data R`, `hc : Tau → HCParam R`, `mem`, `div : DivData`, number field `LL`, places, lattices, period maps, theta jet, … with compatibility fields | **data record, not a canonical object.** It is inhabited by toy data in model files, e.g. `recd` (`Development/AbelianVarietyTheory/Definitions/LatticeFrames/HypOver.lean:182`: `Word := Unit`, many fields `fun _ => 0`/`1`, an example host). Whether the main-path family uses such records was not decided. |
| `Fam`/`FamP` (families) | `DataParams₂.lean:256`; `Formalism/SharpRestriction/ParConsts.lean:31` | `D : ℝ → D7`, `L : ∀ x, SizeData₂ (D x)` plus ~40 tie fields (`h_eq`, `drop_iff`, `params`, `ex`, …) | data with ties; meaning set by the class |
| `SizeData₂ D` | `DataParams₂.lean:76` | a record with free fields `gain tau io E F wPart TTw supp lenMN Sc etaSz …` and window constraints | free data where the vanishing orders live |
| class `𝒜` | `CharacterBoxes/ClassSel.lean:20` | `cls (sAnd Q' R) Lk E`: families satisfying the conjunction of the required rows | tautological class (Q4); sound |
| `ArithData.frob` | `FirstPrimeNeSecondPrime.lean:38` | free in isolation; on the path `cftData … (recOf H)` | **genuine**: the Artin map of an abelian field inside ℚ(ζ_N), pinned by `HostRaw.art_spec` |
| `ASK`, `MAIN`, `ell` | `FirstPrimeNeSecondPrime.lean:84,88`; `TieGlobal.lean:92` | prime-power sum over actual primes; `ell = L'/L(1,χ)` | genuine |
| `htMap` (height) | `Formalism/HarderNarasimhan/StatementPl.lean:60` | average over infinite places of `log ‖φ‖_v²` | genuine archimedean height; `htMap 0 = 0` since `log 0 = 0` |
| `D.div.Bk` (the section) | `DataArith.lean:145` | a free `K`-linear map field; on the path tied by `hBk` to a package's column pairing | data; `Bk u ≠ 0` occurs only as a gate, never proved and not needed (Q3b) |
| `D.div.h` | `DataArith.lean:147` | free field, pinned by `FamP.h_eq` to `hExpl6` | tied |
| Ш length (`ShaFinOdd`) | `Formalism/GaloisCohomology/Statement.lean:78` | `Module.length ℤ_[l] (Sha D e)`, `Sha` = kernel of localisation on `H¹` | genuine |
| Ш length in `LinkN`/`vvTerm` | `Formalism/LocalRingCardinality/DataRows.lean:166` | `D.what₂.shaLen : ℕ → ℕ → ℚ`, a **free nonnegative field** of `Rows.Data` | free data; ties to the genuine `shaLen` exist as Props (`Formalism/SharpRestriction/ValuationFrobeniusEpsilon/InstLocalRingSymplecticCoefficients.lean:1409, 1808`) but I did not see them applied on the path. Larger `shaLen` only weakens `LinkN`, so this cannot help a false bound. |
| automorphic representation | `DifferentiableAtChart.lean:382` | `CuspSub E a`: nonzero irreducible stable space of cusp forms on `GL_a(𝔸_E)` | genuine-looking (`CuspSub.triv` exists only for `a ≤ 1`, l.645, as it should) |
| Galois representation | `WeightsConjBis.lean:~55–69` | continuous `G E Ω →* GL (Fin a) (Q̄_l)` with `PropsB` | genuine-looking |
| global reciprocity | `ExistsUniqueHcharOfFiniteOrder.lean:~25–45, 70` | `IsGlobalArtin` as in Q4 | genuine statement |
| theta lift (`TLiftK`) | not opened | — | undecided |

No `PUnit`/`Empty`/`True` substitution was found among the definitions read; `TopShapeAlt True True …` takes `True` as its first two
arguments and `TopPlug` passes `trivial trivial` (the two side conditions are switched off by the caller; **(inference)** harmless,
since they are extra hypotheses, not conclusions). No contradictory hypothesis pair was found among those checked (Q3 sizes and host
congruences). The pattern that does occur: free data fields (`D7`, `SizeData₂`, `shaLen`, `Bk`) whose meaning depends on how the
families are built, and a class defined by the properties it is asked to have.

## Q6. Is there a proved Lean statement: for the actual primes, ASK ≤ MAIN + x^(1/2+ε)·(scale)?

**Yes, in the text, but only through the existential `ChainTied` and the family existence; its substance lies in the family construction
I could not follow.** Exactly:
- `each_unit_bound_statement` (`Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`; `PointwiseBoundVariant`,
  `QuotientSlopeBoundsWith.lean:72`): `SizeData₂ Dd C Xpp → ∀ u0, Dd.ASK u0 ≤ Dd.Main u0 + ErrX5at u0` (real inequalities only; per
  sign_side.md). `ch_top` (`…/LandauTheorems/ChTop.lean:37`) turns this into `gapA … ≤ x^(CErr·ε)·errorBracketSizeWindows …`.
- With `Ident` (Q2), `Dd.ASK u0 = ∑_{t∈TT} ∑_j ASK (arithOf host) N (a t) t (w u0 j)`, i.e. the actual inert-prime count. So
  `ChainTied Fm … x` **implies** the RH-strength inequality for the actual primes at x (with `a ≈ x·exp(x^ε)`, `w ≈ exp(x^ε)`, so
  `a/w ≈ x`).
- `ChainTied` at every x in the windows is produced by `linkCore` (Q1) from the family's properties, which `TopShape` gets from
  `HypsAlt`, whose nonemptiness is proved from `P` (61 literature theorems, each a proved term).
- **The chain turns into something I could not follow at `nonempty_hyps_of_allRows_alt`/`classSel`:** the class `𝒜` is defined as the
  families with all required properties, and the existence of such a family (`hE`, `ExBL`, from `compatibleSystem_weilBlock_ne_alt`
  and `member_exists_baseLattice_alt` in `member_bundles_large_unramified_exponents_alt`) together with the `RowL` rows (`allRows_of_open0_alt`)
  is where a `D7`/`SizeData₂` with gains, a nonzero `Bk` and the slope inequalities would have to be constructed for the actual host
  field. That is inside the 79,669-module cone of `HypothesesNonemptyOfUnramifiedExponents` and was not read. I also did not see where
  `SlopeIneq`/`SlopesN` are proved (for `Bk u ≠ 0` see Q3b) for the constructed family (`linkCore`'s inputs `hSN`, `hFr`, `hLat`
  come from `slopesNF_of`, `frameF_of`, `latF`, `LinkMin.lean:705–720`, not opened).
- **(inference)** Because `ASK` is tied to the actual primes and the endpoint is Mathlib's `RiemannHypothesis`, a degenerate witness
  anywhere in the family cannot make the chain vacuous: if every term compiled with standard axioms, the chain would prove RH. A
  failure must therefore be a false or unproved lemma in the unread family construction, not a vacuous statement on the path read here.

## Table: genuine / degenerate / undecided

| item | status | evidence |
|---|---|---|
| `ASK` counts actual primes with actual Frobenius | genuine | `FirstPrimeNeSecondPrime.lean:72–86`; `cftData` (`GaloisToProductIsIso.lean:25`); `HostRaw.art_spec` (`ConjEMemHostFIff.lean:37`) |
| `MAIN`'s `ell` is the actual `L'/L(1,χ)` | genuine | `TieGlobal.lean:92–93` |
| weights `w`, scale `a` | data of the family, window-constrained | `TieGlobal.lean:88–91`; `DataParams₂.lean:73, 79, 150–162` |
| `h` (height budget) | tied to an explicit formula | `ParConsts.lean:73`; `KernelPlaceMeanBound.lean:25` |
| `gain`, `tau`, `E`, `F` (local orders) | free data, constrained by `LinkG_at` and `SlopesN`/`Losses` | `DataParams₂.lean:91–96`; `GlobalTheoremInputs.lean:122`; `MeanBoundSecondForm.lean:143, 148` |
| `Bk` (auxiliary section) | free field, tied to a package pairing and, by `BesselId`, to the maps `Pu u`; `Bk ≠ 0` only a gate, never proved, not needed (Q3b) | `DataArith.lean:145`; `RecBridge.lean:613`; `TopDensityNGeSixteen.lean:681` |
| `D7` | data record, inhabited by toy examples elsewhere | `RhoDetPrimeEqMuTildeMulChiPow.lean:76`; `HypOver.lean:182` |
| `𝒜` (class) | tautological (defined by the required properties) | `ClassSel.lean:20`; `NonemptyHypsOfAllRows.lean` |
| vacuity by empty `Ix`, `TT`, `Word`, `m = 0`, empty class | not vacuous | `TieGlobal.lean:13, 98`; `SChain.lean:53`; `ExS.lean:10`; `DesignExistsOfChoices.lean:22` |
| size windows, host congruences jointly satisfiable | satisfiable (inference) | Q3 |
| Ш in `LinkN` (`what₂.shaLen`) | free field; cannot help (monotone the wrong way) | `DataRows.lean:166`; `GlobalTheoremInputs.lean:31–43` |
| literature package `P` | 61 proved terms, no assumed Props | `EveryCharacterOfLiteratureOfVWin.lean:666–727` |
| global reciprocity | genuine statement, 305-module proof, unread | `IsOpenQuotientMapArt0.lean:233`, cone |
| Galois reps for RACP π over CM fields (`Row0b`) | genuine-looking statement, 66,168-module proof, unread | `WeightsConjBis.lean:69`; `RowSrc.lean`; cone |
| the family construction (where ASK ≤ MAIN + Err gets its substance) | **undecided, unread** | `NonemptyHypsOfAllRows.lean`, `ClassSel.lean`, `MemberBundlesLargeUnramifiedExponents.lean`; 79,669-module cone |

## Not read (where to resume)
- `linkCore` past l.140 (`Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean`, ~460 lines; cone 840 modules, 9 MB): how `Dd`'s
  fields are filled and which input gives `Losses`/`SlopesN`.
- `slopesNF_of`, `frameF_of`, `frameRealF_of''`, `latF`, `matKF_of`, `rrRankF_of`, `muRank_min` (named in `LinkMin.lean:693–721`).
- `FrameReal_at`, `MatReal_at` and their use of `hht` (`TopDensityNGeSixteen.lean`, around l.660–720): read in the follow-up, see Q3b (was: first place to check whether
  `Bk u ≠ 0` is needed and supplied).
- `GlobalTheory.Top.link_brest_alt`, `wire_sel_alt`, `toRows_alt`, `closed_family_admissible_twist_link_alt`, `selection_closed_of_wu_decay_alt`,
  `designExists_of_tuSize_aux4n_litThin`, `link_alt_alt_alt`, `link_alt_alt_bis`, `closed_linkEta_of_duty`, `closed_linkIRR_of_join_count`
  (all applied in `TopShape.lean:35–55`; files in `…/ThirdPlaceSeries/` and `Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/`).
- `linkG_concrete_noKer`'s `link_of_local_closed` and `loc_proved` (`Formalism/LocalToGlobal/GroupLattices/`, cone 2,478 modules).
- `DivisionPackageColumns.ofTied` beyond its header, `rhs_le_record`, `hTie_of`, `linkDIV_L2R_face`, `linkDIV_at_words`.
- The family construction: `UpperTheory.Top.classSel`'s `memberTop_final_contextParameters`, `RowL.elim`, `Row.elim`, `recS`
  (`Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemberTopFinalContextParameters.lean` and imports of `ClassSel.lean`);
  `allRows_of_open0_alt`; `compatibleSystem_*`, `member_exists_baseLattice_alt`, `compatibleSystem_weilBlock_ne_alt`
  (in `MemberBundlesLargeUnramifiedExponents.lean`'s proof). Cone of `HypothesesNonemptyOfUnramifiedExponents`: 79,669 modules, 539 MB.
- `artinMap`, `ker_artinMap`, local surjectivity (`GroundTheory/GlobalFields/…`; cone of `IsOpenQuotientMapArt0` 305 modules, 3 MB).
- `UpperTheory.TP.K.tLiftK`, `geoOne_holds`, `galoisLocalGlobalStrong_of_geometry_lift` (cone of `RowSrc` 66,168 modules, 437 MB).
- The other 58 `…_of_literature` targets in `EveryCharacterOfLiteratureOfVWin.lean` and their definitions (only `GreenRegularCharacters`,
  `SiegelWeilUnitaryConvergent`, `GlobalArtinReciprocity` definitions were read; `GreenCuspidal := GlobalTheory.GLq.Green`).
- `QH.pairEx`, `lemmaL` (already listed as unread in TRACE_TOPDOWN).
- After Q3b: the proof of `TheoremF` (`frame_theorem_sharp`, `Formalism/HarderNarasimhan/HarderNarasimhanProofs/TheoremFSharp.lean`, 402 lines, and
  its imports): how an index with `B i = 0` is treated. `GlobalTheory.Top.link_alt_alt_bis` (the Gram bounds `LinkS` on `Pu`) and
  `selection_closed_of_wu_decay_alt` (`adm13`): **the next place to look, since the non-degeneracy now rests on them.** The bodies of
  `blockReal_at_of`, `matK_at_of`, `matSF_of`, `matRealF_of`, `ramification_condition_holds` and `Kmat` (read as statements only).
