# ramanujan_door — the Weil form's Ramanujan bound at every dilation is a door (intake, 2026-11-18)

Tom: "Yes, build it", after "like we've tied the dilation and all this stuff together does it not sit toether in lean"
and the quick test `plans_2026-11-17/real_axis_door/scratch/HeckeKernelQuick.lean` (that folder's NOTES §9).

rh-lean's own. Sealed whole (Tom: "Yes, seal it"): `Vendor/Whole/Nov18/RamanujanDoor.lean`, the file as it is, with
its door inside it; §6 has the seal's checks.

## 1. The file

`RamanujanDoor.lean`, namespace `RH.OneSided`, 2 definitions, 12 theorems, no `sorry`; `RamanujanDoor.out` has the
axioms of five of them, each `[propext, Classical.choice, Quot.sound]`. It imports built modules only
(`Vendor/Whole/Nov15/PhotonFreeDoor`, `Vendor/Whole/Nov03/FillM3M7`, `Definitions/Def_RH_NaturalHodge`). From the
repository root:

    lake env lean intake/raw/plans_2026-11-18/ramanujan_door/RamanujanDoor.lean

| Lean | what it says |
|---|---|
| `dilSym t g` | `g(w + t) + g(w − t)` |
| `heckeW_eq_smul_dilSym` | the record's `heckeW p g` is `√p • dilSym (log p) g` |
| `DilationRamanujan` | for every `t > 0`, level `y > 1`, window `v` of level `y` with zero pole moment whose dilation is a window of level `y`: `weilForm y (dilSym t v) ≤ 4 · weilForm y v` |
| `ramanujanBound_of_dilationRamanujan` | `DilationRamanujan` gives the record's `RH.Plans.FillM3M7.RamanujanBound` (the dilations `log p`, `p` prime) |
| `polePiece_symm` | if `φ(a − w) = φ(w)` then `polePiece φ = φ″ − φ/4` has the same symmetry |
| `exists_symm_nonneg_bump` | for `a > 0`: a smooth nonnegative piece on `[0, a]`, not zero at `a/2`, with `φ(a − w) = φ(w)` |
| `isWindow_centred` | for such `φ` and `S > a`: `shift (−a/2) (polePiece φ)` is a window of level `e^{S+a}` with zero pole moment |
| `dilSym_centred_eq_mirrorWin` | `dilSym (S/2)` of that window is the sealed `mirrorWin a S (polePiece φ)` |
| `weilSB_le_of_dilationRamanujan` | `DilationRamanujan` gives `weilSB (p(a − ·)) (shift S p) ≤ (weilS (p(a − ·)) + weilS p)/2`, `p = polePiece φ`, `S > a` |
| `zeta_ne_zero_of_dilationRamanujan` | `DilationRamanujan` gives `ζ(s) ≠ 0` for `Re s > ½` |
| `riemannHypothesis_of_dilationRamanujan` | **door**: `DilationRamanujan` gives Mathlib's `RiemannHypothesis` |
| `weilForm_dilSym_le_of_RH` | under RH, `weilForm y (dilSym t v) ≤ 4 · weilForm y v` for every window `v` and every real `t` (no pole condition) |
| `dilationRamanujan_of_riemannHypothesis`, `riemannHypothesis_iff_dilationRamanujan` | the converse and the equivalence |

## 2. How the door is wired

* The sealed far-pairing door `zeta_ne_zero_of_oneSided_far` takes a sign `σ = ±1`: `σ · weilSB u (shift T v) ≤ C x^e`
  at every large `x` gives no zero right of `½ + e` where the pair's multiplier is not zero.
* The sealed photon-free door feeds it with `σ = −1`: positivity on the mirror window of a pole-free piece is
  `−weilSB ≤ (weilS + weilS)/2` (`neg_weilSB_le_of_photonFree`).
* This door feeds it with `σ = 1`. The piece is its own mirror image, so centred it is an even window `v`, and
  `dilSym (S/2) v` is the mirror window. The bound `weilForm (dilSym (S/2) v) ≤ 4 weilForm v`, with the form's
  invariance under translation (`weilS_shift`), is `weilSB ≤ (weilS + weilS)/2`: the other side of the same pairing.
* The multiplier is the photon-free door's, `−s · e^{…} · ((s−½)² − ¼)² · (lap φ (s−½))²`, and does not vanish for
  `s ≠ 0, 1` and a short nonnegative `φ`; the symmetric `φ` is `φ₀ + φ₀(a − ·)`.
* The converse is the sealed proof of `weilForm_heckeW_le_of_RH` with a real `t` in place of `log p`.

By hand (not a Lean statement): the two doors together say `|weilSB p (shift S p)| ≤ weilS p` for such pieces, the
Cauchy–Schwarz shape of a positive form; each side alone already gives RH.

## 3. What it is not

* The input `DilationRamanujan` is RH itself (`riemannHypothesis_iff_dilationRamanujan`). Nothing about the zeros of
  `ζ` is established.
* The record's `RamanujanBound` (dilations `log p`, primes) follows from the input and is not shown to give RH: the
  far-pairing door asks for its bound at every large `x`, and the proof uses the dilations
  `t = (log x + a + 1/8)/2`, `x ≥ 1`, a half-line. A door from the primes alone would need a reader that samples the
  far pairing at the distances `2 log p` only; none is in the record.
* It does not carry the bound from the finite side. There the same bound is the field `ramanujan` of
  `RH.BrandtTower` (`‖⟪w, T_ℓ w⟫‖ ≤ 2√ℓ ⟪w, w⟫` off the photon), an assumption of the structure; the sealed
  `pairing_bound_prime` and the counts `pencilGram_card_negEigen_le_one`, `limit_card_negEigen_le_one` live in that
  structure. No Lean statement makes the window form on the dilations of a pole-free window a limit of those
  pairings. That link is the record's named missing one (STATE: "Tower limit", "Hodge index, the count").

## 4. Record searched (by the idea: Ramanujan bound / Hecke operator on windows / dilation / mirror window / far
pairing / one-sided reader)

`Vendor/Whole/Nov03/FillM3M7.lean` (`RamanujanBound`, `weilForm_heckeW_le_of_RH`, `ramanujanBound_of_rh`,
`weilBilin_heckeW_symm`, `CompanionUnitary`, `companionUnitary_imp_photonFree`), the frozen `RamanujanBound` of
`Definitions/Def_RH_Triangle_Companion.lean` and the sealed `companionUnitary_of` (it takes photon-free positivity
and `RamanujanBound` together): no theorem in the record goes from `RamanujanBound` alone to RH; `Vendor/Nov02/NaturalHodge.lean` (`dilW x g = g(· + x)`, `heckeW_eq_dilW`; the name `dilW`
is taken, hence `dilSym`); `Vendor/Whole/Nov15/` (`FarPairingDoor`, `PhotonFreeDoor`, `PieceTransform`,
`MultiplierCover`); `plans_2026-11-17/soft_lower/SoftLower.lean` (header and statements: the same reader with
positivity weakened, sign `−1`); `Definitions/Def_RH_BrandtTower_Tower.lean` (`ramanujan`),
`Def_RH_BrandtTower_Pencil.lean` (`pen`), `Theorems/Thm_RH_BrandtTower_pairing_bound_prime.lean`,
`Thm_RH_BrandtTower_ip_mulVec_photon.lean`; `dag/STATE.md` row "One-sided readers" (no line on `RamanujanBound` in
STATE before this). Not read: `dag/ROUTES.md`, `OneSidedFarDoor.lean` (intake) beyond its line in STATE, the proofs
inside `FarPairing.lean`.

## 5. Attack point

`DilationRamanujan`: `weilForm y (v(· + t) + v(· − t)) ≤ 4 · weilForm y v` on pole-free windows, every `t > 0`.

## 6. Sealed (Tom: "Yes, seal it")

    /usr/bin/python3 scripts/seal_whole.py seal RamanujanDoor

* Before the seal: header and docstrings read against the Lean (two header sentences reworded, no statement changed);
  no declared name already in the build; no word the forbidden scan reads.
* The seal: 1 module written, `Vendor/Whole/Nov18/RamanujanDoor.lean` (source at `cfc7376eb`). `lake build Vendor`:
  passes. `scripts/whole_axioms.lean`: 139 whole-file modules, 2879 theorems, 0 outside
  `[propext, Classical.choice, Quot.sound]`. Lock regenerated (4864 statements, 139 whole-file modules), 1 ledger
  row, 1 backlog row.
* After: `forbidden-scan` clean, `lock-check` ok, `receipts-index` no change (117 runs), `lake build` completed
  (17571 jobs). `lake build FinalCheck` fails, as it does until the root closes:
  `'RH.riemann_hypothesis' depends on axioms: [propext, sorryAx, Classical.choice, Quot.sound]`.
* Not regenerated: `dag/ROUTES.md`, `dag/graph.jsonl`, the viewer (on request, once).

Door now in the build, and what it still needs:

* `RH.OneSided.riemannHypothesis_of_dilationRamanujan`: `DilationRamanujan`, the Weil form's Ramanujan bound at every
  dilation on windows of zero pole moment. It is RH itself (`riemannHypothesis_iff_dilationRamanujan`).
