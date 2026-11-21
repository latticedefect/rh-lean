# theta_lifts (2026-11-21): the outside tree's theta lifts against ours, and on our modular forms

Tom: "we should have the same theta lifts on the modular forms", "Yes, theta lifts".

Built: `sh intake/raw/plans_2026-11-21/theta_lifts/build.sh` (about 12 s). `ThetaLifts.lean` (namespace `RH.ThetaLifts`) has nine
theorems; `ThetaEveryLevel.lean` adds one. None has a `sorry`. Each is on `[propext, Classical.choice, Quot.sound]`
(`ThetaLifts.out`, `ThetaEveryLevel.out`); `quaternion_normSq_hermitian` needs only `[propext, Quot.sound]`.

## 1. TLiftK as read (`.lake/alpo/x/lean/src`, text only)

- Statement: `UpperTheory.TP.TLiftK` (`Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/
  HalfIndexLattices/TLiftK.lean:12`), equal by definition to `TLift_k` (`…/ThetaKernels/GalTPDefs.lean:45`). The data:
  - a CM field `E` with base `F = maximalRealSubfield E`, and a base `B` with `W.GoodK`;
  - for `n ≥ 1`, a Hermitian `X` of dimension `n` with Gram matrix `X.J = 1`;
  - a `d₀` such that, for every `d ≥ d₀` and every skew-Hermitian `W` with `W.J = δ·1`, two Hecke characters `χX`, `χW` (with
    `ResEtaPow` of orders `n` and `d`) and infinity types `mX`, `mW`;
  - an automorphic `U` of `U(X)` with dominant weights `lam` satisfying `d + mW ≤ 2·lam_k`.

  Conclusion: there is a `U'` on `U(W)` with `IsLift`. `IsLift` (`…/ThetaParseval/SchurStep.lean:106`) has three fields:
  - `aut`: `U'` is automorphic;
  - `wt`: its weights are `IsLiftWt`, `2λ'_k = (2λ_k − d − mW if k < n else 0) + n + mX`;
  - `loc`: at every split place its local component is paired with `U`'s by a nonzero intertwiner of the Weil representation
    on Schwartz functions on `n × d` matrices (`LocPair`, the local theta correspondence for `GL_n × GL_d`).
- Proof: `UpperTheory.TP.K.tLiftK := tLift_holds_k` (`…/ThetaKernels/TLiftK.lean:4`). `tLift_holds_k := tLift_of_tools_k
  tools_holds_k (hgtEx_of_k stab2Cpt_k)` (`…/ThetaKernels/TPGHolds.lean:58`). `tools_holds_k` fills fourteen fields: `swFull`
  (Siegel–Weil, from `siegelWeilAniso_of_k`, `siegelWeilStd_k`, `frameConj_k`, `finLevel_k`, `eisContinues_of_k`), `boxSec`,
  `dbl` (the doubling method), `stab2`, `cpt`, `basic`, `polSch`, `unfold0`, `pairEx` (`weilEx_k`), `split`, `vacFix`, `acts`,
  `lie1`, `lie2`. Not read below these names.
- Its use: `galoisLocalGlobalStrong_recParameter : Row0b recT := galoisRepresentations_of_thetaLift tLiftK`
  (`…/IntegralStructures/RowSrc.lean:6`). `Row0b` is the construction of Galois representations for regular algebraic
  polarized cuspidal `π` of `GL_a` over CM fields. It feeds `VWin` (`vwin_of_row`) and the literature layer
  (`alpo_links/TRACE_TOPDOWN.md` §2, `alpo_links/NOTES.md`). The outside tree's multiplicity `m ≈ √x` is a rank choice
  (`RankVal`), not a theorem about lifts (`TRACE_TOPDOWN.md` §3).

## 2. The record's theta lifts

| ours | what it is | against `TLiftK` |
|---|---|---|
| `BrandtBridge.Bridge.CMStrip.StripTarget` (`intake/processed/brandt_bridge/`), from openai-math's `HeckeTheta.pair (coefficients η)` | Hecke's theta series of an ideal character `η` of `ℤ[ω]` | `U(1) → U(1,1)` over `ℚ(√−3)/ℚ`: `n = 1`, `X.J = 1`, `d = 2` (not the stable range) |
| `StripLevel.D`, `fricke` (same folder) | the Brandt theta coefficients `⟨P_η, B(n) W P_η⟩` with the Fricke identity at level `p` | the equal-rank lift `O(B) → SL₂` (Eichler); outside `TLiftK`, which needs `d ≥ d₀` |
| `YangMills.HalfStepFamily` at every level (`ramanujan_every_level`) and the half-step operators (`ym_gap_newer/HalfStepOperators`, Hurwitz on `Symⁿ`; `IcosianOperators`, spin 6) | one-step lifts of a definite quaternion algebra, by the kernel | equal rank; `ThetaLifts` §1 below states them on every family |
| `Gross23`, `GrossLattice`, `MaximalLam0` (`Vendor/Whole/Nov07/`) | Gross's ternary lattices, weight `3/2` (Shimura–Waldspurger) | `SO(3) → Mp₂`, not unitary |
| `E8Theta`, `LeechLock`, `TwoSheets`, `Doubling`, `DLadder` | level-one lattice theta series (`Θ_{E₈} = E₄`, Leech, `D₁₆`) | Siegel–Weil for a one-class genus |
| `BornHeight` (`Vendor/Oct31/`) | Siegel–Weil for a coherent Eisenstein series, named | an input, as in `swFull` |
| `openai_bridge/.../Metaplectic.lean` | `axiom`s with `True` placeholders | not usable |

None of these is a lift to rank `d ≥ d₀` or a chain of lifts (`alpo_remark/NOTES.md` item 8 says the same).

### Hypothesis by hypothesis, on our objects

- `IsCMField E`, `F = maximalRealSubfield E`:
  - for the Brandt levels with the record's CM field, `E = ℚ(√−3)`, `F = ℚ` (`sector_split`, `p ≡ 2 (3)`);
  - for the icosians, `E = ℚ(√5, i)` or `ℚ(ζ₅)`, `F = ℚ(√5)`.
- `X.J = 1`, `n = 2`. A definite quaternion algebra `B = E ⊕ Ej` with `j² = −c` has reduced norm `N(a) + c·N(b)`, so its Gram
  matrix over `E` is `diag(1, c)`.
  - The icosians, Hamilton's `(−1, −1)` over `ℚ(√5)` with `E = F(i)`, have `c = 1`
    (`RH.ThetaLifts.quaternion_normSq_hermitian`): inside.
  - Our Brandt algebras `B_{p,∞} = (−3, −p)` over `E = ℚ(√−3)` have Gram matrix `diag(1, p)`. Its discriminant `p` is not a
    norm from `E` (`p` is inert, and a local norm at an inert prime has even valuation), so `⟨1, p⟩ ≇ ⟨1, 1⟩`: outside, as
    `TLiftK` is stated.
  - With `E = ℚ(√−p)`, `B_{p,∞} = (−p, −1)` for `p ≡ 3 (4)`, which is inside.

  Quick test `scratch/hermitian_planes.sage`, output in `.out`: for the 20 primes `p ≡ 3 (4)` up to 167, `(−3, −p)` ramifies
  at `[p]` when `p ≡ 2 (3)` and at `[3]` when `p ≡ 1 (3)`, and `(−p, −1)` ramifies at `[p]`. For `p ≡ 1 (4)`, `(−p, −1)`
  ramifies at `[2]`.
- `W.GoodK`, `IsHecke`, `ResEtaPow`, `HasExp`: data of the outside tree (`Base`, `Chr`), with no counterpart in the record.
- `IsAutRepU U` with weights `lam`: our families are automorphic forms on `B^×`, not `U(2)`. With `E ⊂ B` the two meet in
  `GU(2) = (B^× × E^×)/F^×` (center, similitude). That passage is not written.
- The conclusion, `U'` on `U(d)` for every `d ≥ d₀`: the record has no automorphic forms on `U(d)` for any `d > 2`.

### What `TLiftK` is used for, on our forms

`Row0b` asks for Galois representations attached to the forms. The record constructs none. What it uses from them at our
weight-2 forms, the bound of Ramanujan at every level, it gets geometrically from the FLT tree's statements
(`ramanujan_every_level`: Eichler–Shimura on `X₀(p)`, the Weil bound for curves, supersingular points = Brandt classes). That
is the role `geoOne_holds` plays in the outside tree. So at `GL₂` over `ℚ` the record gets what the outside chain uses the
lift for without a lift. The outside tree needs lifts for `GL_a` with `a` large over every CM
field; the record does not reach those.

## 3. What was built (`ThetaLifts.lean`, `ThetaEveryLevel.lean`)

- **The equal-rank lift on every family.** For any `YangMills.HalfStepFamily`:
  - `thetaCoeff F v w = Σ m_i v_i (B w)_i` is the `q`-th coefficient of `Σ m_i v_i w_j θ_{ij}`; `normCoeff` is the first;
  - `thetaCoeff_comm` (Eichler's balance);
  - `thetaCoeff_one`: Siegel–Weil at `q`, where the genus average has coefficient `(q + 1) Σ mᵢ = σ₁(q) · mass`;
  - `thetaCoeff_eigen`;
  - `ramanujan_iff_theta`: `F.Ramanujan ↔ θ_q(Bu, u) ≤ 4q θ₁(u, u)` on mass-zero `u`.
- **The door, at every level.** `theta_bound_every_level` applies `ramanujan_iff_theta` to
  `RH.FLTRamanujan.Levels.ramanujan_every_level`, with its twenty FLT statements as hypotheses. At every odd prime level `p`
  and every `ℓ ≠ p`, the supersingular family's theta lift has the coefficient bound. It is the same form as `fltPencil`
  (masses `1/w`, FLT's matrix transposed), the input of `fltPencil_nonneg` and `rh_of_flt_deficit_limit`, whose open input
  `hconv` is unchanged.
- **The split places of the stable-range lift.** `LocPair`'s unramified case adds to the source's normalized Satake parameters
  the string `ℓ^{(r−1)/2 − j}`, `j < r` (`r = d − n`; the classical unramified computation, not proved here).
  - `stringParam`, `liftTrace` (the lifted trace at `ℓᵏ`);
  - `stringParam_mul_symm` (the string is closed under `x ↦ 1/x`);
  - `one_lt_stringParam_zero`: for `r ≥ 2` the lift is never tempered;
  - `liftTrace_ge`: the lifted trace is at least `ℓ^{k(r−1)/2} − |src k|`.

  A lift of growing rank therefore leaves the bound of Ramanujan by a pure power string. Its non-tempered exponents
  `(r−1)/2 − j` lie in `½ℤ`.
- **ζ on the string lattice.** `rh_iff_exponent_in_half_lattice`: `RiemannHypothesis ↔ ∀ ξ-zero ρ, 2(Re ρ − ½) ∈ ℤ`. It is
  equivalent only because the strip `0 < Re ρ < 1` meets `½ℤ` only at `½`. It restates the open input on the lifts' lattice
  and proves nothing about zeros.

## 4. What is open

- Applying `TLiftK` itself to our levels needs:
  - automorphic forms on `U(d)`, `d ≥ d₀`, over `ℚ(√−p)/ℚ` or `ℚ(√5, i)/ℚ(√5)`;
  - the outside tree's `Base`/`Chr` data on our fields;
  - the `GU(2)`/`U(2)` passage.

  None of these is in the record, and the proof's fourteen tools are unread. Their size, quick test `scratch/cone.py`
  (`scratch/cone_tliftk.out`): the import cone of `UpperTheory.TP.K.tLiftK` alone is 20,486 modules of the outside tree (8,890 of
  them under `Development/AbelianVarietyTheory`), over Lean and Mathlib only; the tree's text has no `axiom` or `sorry` in its
  175,187 files. Not read further (Tom: "we're proving our route not his", "the whole point is that his is massive").
- The equal-rank lift on our levels is in place at every level. It is the levels' side, already proved. ζ's side is the
  open input of the pencil doors (`hconv`), or the string-lattice statement above, both as strong as RH.
- No door turns a lift of growing rank into a bound on ζ. In the outside tree the lifts enter only through `Row0b`, the
  Galois representations, and its RH-strength inequality sits in `TopShape.lean:33`'s proof, unread
  (`TRACE_TOPDOWN.md` §2).
