# The shtuka's Hecke ½: what the record has, and what the two GRH proofs give (searched 2026-12-14)

Tom: "dud we have both leventa nd openai GRH why are we not suing there stuff", "WHY THE FUCK are we scratching around in
FTL", "you don't really sreach well".

**The question.** The shtuka's Hecke eigenvalues sit on the ½-circle: `|λ| ≤ 2√ℓ`, Ramanujan in weight 2 on `ssGenus`
and the lattice genera. Which parts of the record prove that, and from what? What do Alpöge's proof (grh-compact,
`Ports/GrhCompact`, 795 modules built) and OpenAI's proof (`Ports/OpenaiErh`, 1,082 modules built) contribute?

**Searched.**
- `dag/STATE.md`: every row mentioning Ramanujan, Eichler, Deligne, purity, holonomy, grh-compact, Alpöge, OpenAI, Satake or
  touch.
- `dag/graph.jsonl` and `dag/intake_graph.jsonl`, by name: ramanujan, deligne, touch, purity, satake, eichler, esweil,
  frobeniusQuadratic, congruence, spin circle, light cone, confined, hecke poly, sphericalCompat, unitaryHolonomy,
  globalHolonomy. 170 and 403 hits.
- The 16 tree modules that import grh-compact (`Lib.`, `New.`, `Statements`) or OpenAI (`OAI.`).
- Notes:
  - `plans_2026-12-14/proof_stitch` §6 and §7;
  - `plans_2026-12-13/rho_delta` ("Stopped here, and the options");
  - `plans_2026-12-12/glued_genus` (the `ρ_Δ` sources and the outside Lean);
  - `plans_2026-11-16/brandt_ramanujan`;
  - the file headers of `plans_2026-11-07/weil_deligne`.
- grh-compact by grep: `Lib/GaloisRep`, `Lib/Shimura`, `Lib/PadicComparison`, `Lib/PadicHodge` and `Lib/Cohomology`, for
  purity, absolute values of Frobenius and Ramanujan.
- OpenAI by grep: `Transcendence/MixedTate`, `Transcendence/PeriodRelations`, and the whole `Transcendence` cone for Hecke,
  weight and modular forms.
- `compute/INDEX.md`, `LIVE_PROOF.md` §8, `dag/triage/`. Nothing there changes the picture below.

## 1. The ½ the GRH proofs give, already in the tree

| what | Lean | from |
|---|---|---|
| the Hecke Ramanujan bound for the Weil form at every prime, `W(T_q v) ≤ 4q W(v)` | `RH.TieOut.BoundGivesHeat.rh_iff_ramanujanBound_vendored`, `rh_iff_ramanujanAt` (`Vendor/Dec13/TieOut.lean`) | RH, closed by OpenAI's ERH and by `New.grh` |
| the dilation form of the same | `RH.TieOut.OneSided.riemannHypothesis_iff_dilationRamanujan`, `RamanujanDoor` | RH |
| every zero of `ζ` a met Kerr hole at every base, on every rung's inner horizon | `KerrOfRH.ramanujan_at`, `confined_rungs`; `RhoDelta.Fabric.zero_holes_met`; `ProofStitch.zerosTouch`, `zeroLines`, `innerHorizon`; `ShtukaWire.zerosTouch` | RH / `CriticalLine` |
| the Dirichlet twists mod 5040 have no zeros right of the line | `ShtukaWire.twists_of_grhRoot`, `ProofStitch.twists5040` | `New.grh` |
| Chebotarev for real Frobenius elements | `FrobBridge.chebotarev_frob` | grh-compact's `chebotarev` |
| Alpöge's ERH at `ℚ` | `RH.ProofStitch.alpogeERH_at_rat` | OpenAI's `CriticalLine` |

All of this is the ½ on the zero side: `ζ`, Dirichlet `L`, and the explicit-formula Hecke operator `heckeW`.

## 2. The genus ½: every chain in the record, and its source

| chain | conclusion | source of the ½ |
|---|---|---|
| `RH.GluedGenus.ramanujan_ssGenus` (`Vendor/Dec12/SSGenus.lean`) | `ssGenus` at level one is a Ramanujan half-step family at every `ℓ ≠ p` | 19 FLT statements, among them `hES` (Eichler–Shimura on `J₀`), `hWeil` (Weil for `X_H` mod `ℓ`), `hToric` |
| `RH.FLTRamanujan.Levels.ramanujan_every_level` (`plans_2026-11-19/flt_ramanujan`) | every prime level, every `ℓ ≠ p` | the same FLT statements |
| `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt`, `ramanujan_of_toric` (`plans_2026-11-16/brandt_ramanujan`) | Brandt eigenvalues `≤ 2√ℓ` | 18 FLT statements; the toric step proved |
| `ESWeilFromFLT`, `FrSurjectiveFromFLT`, `EichlerFromFLTWeil` (`plans_2026-11-07/weil_deligne`, in the tree at `Vendor/Whole/Nov07`) | `T = Fr + Ver`, `Ver Fr = ℓ`, `Fr` surjective on `Pic⁰` in characteristic `ℓ` | proved from `Vendor/FLT`; the Brandt half (Brandt eigenvalue = eigenvalue of `T` on the Tate module) cited |
| `WireWeil`, `WireStacks` (`plans_2026-11-10/wire_weil`, `plans_2026-11-12/weil_eichler_stacks`) | Eichler correspondence from point counts | `EichlerShimuraPointCountLe`, which needs `X₀(q)` mod `ℓ` as a scheme |
| `RH.FillM8`, `Ramanujan167a/b`, `LatticeClasses` | Ramanujan at 58 levels `11 ≤ q ≤ 293`, at 167, at 11 | certificates (`decide`) |
| `GenusHalfStep.ramanujan_rank8` | rank 8 | only the photon there |
| `RH.MixedEichlerShimura.frobeniusQuadratic_JZero_of_reduction` (this folder) | `hES` | the reduction `JZeroReduction` |

Every chain to the genus ½ goes through FLT's weight-2 statements or through certificates.

## 3. Why the GRH proofs do not reach the genus ½

- **The two are different kinds of ½.** Weight-2 Ramanujan is purity: the absolute value of Frobenius on a curve over
  `F_ℓ` (Weil), carried to `T_ℓ` by Eichler–Shimura. It is local, one prime at a time. GRH is about where the zeros of
  `L`-functions lie. Neither implies the other.
- **Alpöge's proof (grh-compact):**
  - It attaches Galois representations to forms on definite unitary groups over CM fields `E` with `μ₅₀₄₀ ⊂ E`
    (`sphericalCompat_std`, `exists_rep_of_cuspidal_type`). For the shtuka this gives `ρ_Δ` only up to a Dirichlet twist
    mod 5040 (`rho_delta`).
  - Against the record's `UnitaryHolonomy5040` there are three gaps (`proof_stitch` §6): the field (no base change from
    `ℚ(√−D)`), the data (free data, not a lattice genus), the strength (roots killed at "most Frobenii", not exact traces).
  - Its Shimura layer has the congruence relation for `GU(1, n−1)`. Its p-adic layer has Frobenius as a `p^m`-Weil pair
    (`IsWeilPair`, `Lib/PadicHodge/Crystalline/Defs.lean`). No purity statement (`|α| = q^{w/2}`) was found in
    `GaloisRep`, `Shimura`, `PadicComparison` or `PadicHodge`.
  - `Row0b` (attached representations without the 5040 condition) is in Alpöge's full tree, 66,168 modules. That tree is
    not on disk: `.lake/alpo` is gone, and `.lake/alpoge_scratch` holds only the statement build.
- **OpenAI's proof:**
  - The port is the ERH cone and its `Transcendence` dependencies (399 files). `MixedTate/Rankin` is the weight-2
    Petersson pairing and fundamental domains; `PeriodRelations/Frobenius` is Chebotarev and character sums. There is no
    Hecke-eigenvalue bound.
  - Their `Modularity` cone is not ported. Its weight-`k` attachment (`Weighted.assemblyStep`) takes `[DelTwo]`, the
    weight-2 Galois representations, as a class (`glued_genus` notes).

So both outside trees take weight 2 as an input. In the record, the weight-2 source is FLT's.

## 4. What that leaves

The weight-2 input is Eichler–Shimura on `J₀(N)`.
- **Proved in the tree.** Its characteristic-`ℓ` half: `T = Fr + Ver`, `Ver Fr = ℓ`, `Fr² − T Fr + ℓ = 0` on `Pic⁰`
  (`Vendor/FLT`), and the transport to `J₀(N)` given a reduction (this folder).
- **Open in the tree.** The congruence relation: reduction from characteristic `0` to `ℓ` takes `T_ℓ` to `Fr + Ver`. FLT
  proves it outside the tree (its step-3 closure, 1,512 files beyond `Vendor/FLT`, `brandt_ramanujan/NOTES.md`). Its
  arithmetic core is Kronecker's congruence `Φ_ℓ(X, Y) ≡ (X^ℓ − Y)(X − Y^ℓ)` (`KroneckerCongruence`, an FLT statement
  here). Under it, the roots of `Φ_ℓ(a, ·)` reduce to `ā^ℓ` once and to `ā^{1/ℓ}` `ℓ` times.

## Not read

- `plans_2026-11-21/alpo_topshape/NOTES.md`;
- `glued_genus/NOTES.md` outside lines 240–260 and 585–630;
- `flt_ramanujan/NOTES.md` past its head;
- the `dag/triage/` files that match (listed only);
- the proofs (as opposed to the statements) of grh-compact's `Lib/Shimura` and `Lib/GaloisRep`.
