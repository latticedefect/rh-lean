# ym_krein_pencil — the Yang–Mills transfer step in the Brandt pencil's forms (copied 2026-11-15)

Five Lean files written on 2026-11-15 in new-physics `ym_gap/`, copied here at the request of the new-physics session
that wrote them, to sit next to the sealed pencil of the Brandt tower and `PFLevel`. They restate the one open statement
of `ym_gap`, `ContractsAt V ℓ w`, in the forms rh-lean has sealed for the Brandt pencil. **None of it proves the mass
gap: every `ym_gap` theorem below is an identity or a form of the open statement, equivalent to it or implied by it.**
Not frozen; not in the DAG.

## The files

| file | lines | sha256 of the source (first 16) | imports | compiled here |
|---|---|---|---|---|
| `KreinPencil.lean` | 556 | `ebabf5a2f8f523e6` | `YMGap.BlockContraction` | no (OpenAI's Yang–Mills library) |
| `ReplicaArea.lean` | 464 | `5f797ae7d54eca5c` | `YMGap.KreinPencil`, `YMGap.SmearedVectors` | no (OpenAI's Yang–Mills library) |
| `WilsonPencil.lean` | 109 | `7114b42c1f6c9209` | Mathlib only | yes, verbatim |
| `TraceDoubling.lean` | 192 | `7ead885bf94b54db` | Mathlib only | yes, verbatim |
| `TraceConcentration.lean` | 253 | `8c44e3c023e8649e` | `YMGap.TraceDoubling` (Mathlib only below it) | yes, after a one-line import change |

* **Sources.** `~/Developer/new-physics/ym_gap/YMGap/<file>`. `ym_gap/` is untracked in new-physics (HEAD `c43522880`
  on 2026-11-15); the five files are uncommitted there. Copied with `cp`; four copies are byte-identical to their
  sources (same sha256), and `TraceConcentration.lean` differs by its first line (below, `TraceConcentration.pin.diff`).
* **Pins.** ym_gap: Lean 4.32.0 (its `lean-toolchain`: `leanprover/lean4:v4.32.0`), Mathlib `81a5d257`. rh-lean:
  Lean 4.33.1, Mathlib `0df444a`.
* **The library.** `KreinPencil.lean` and `ReplicaArea.lean` are statements about OpenAI's Yang–Mills construction
  (`YM.OS.Chamber`, `Final`, `hierarchy`, `JointExistenceWithGap`) through `YMGap.BlockContraction` and
  `YMGap.SmearedVectors`. That library is in this repository only as raw intake (`intake/raw/yangmills_ym/`), not as a
  buildable dependency, so these two files cannot compile here. Their single-file checks at the ym_gap pin (no errors,
  no warnings, no `sorry`, standard axioms) are new-physics's record and are not re-checked here.

## The single-file checks at this pin (2026-11-15)

`sh intake/raw/plans_2026-11-15/ym_krein_pencil/test.sh <Module>`: `lake env lean` on one file, output saved as
`<Module>.out`, the module written into `.lake/intake_build_ympencil/` (gitignored) so a later file of the folder can
import it by its stem. No `lake build`.

| file | result |
|---|---|
| `WilsonPencil.lean` | clean: no errors, no warnings (`WilsonPencil.out` empty) |
| `TraceDoubling.lean` | clean: no errors, no warnings (`TraceDoubling.out` empty) |
| `TraceConcentration.lean`, verbatim | `TraceConcentration.lean:1:0: error: unknown module prefix 'YMGap'` / `No directory 'YMGap' or file 'YMGap.olean' in the search path entries: …` (the search path lists this repository's packages and `.lake/intake_build_ympencil/`) |
| `TraceConcentration.lean`, line 1 `import YMGap.TraceDoubling` → `import TraceDoubling` | clean: no errors, no warnings (`TraceConcentration.out` empty) |
| `AxiomsCheck.lean` (`#print axioms` for every theorem and lemma of the three files) | all 36 depend on `[propext, Classical.choice, Quot.sound]` (`AxiomsCheck.out`) |
| `KreinPencil.lean`, `ReplicaArea.lean` (`lake env lean`, not saved) | `<file>:1:0: error: unknown module prefix 'YMGap'`; nothing past the import is checked |

The only change: `TraceConcentration.lean` line 1, recorded in `TraceConcentration.pin.diff`. The new line imports this
folder's `TraceDoubling` by its stem, the intake convention (`scripts/intake_modules.tsv`). `TraceConcentration` uses no
declaration of `TraceDoubling`; the import brings in Mathlib's `Analysis.SpecialFunctions.Pow.Real` and nothing else it
needs. No Mathlib lemma needed a new name between the two pins for these three files.

## The open statement

`YMGap/BlockContraction.lean` (not copied; read in new-physics):

    def ContractsAt (V : YM.OS.Chamber S YM.timeAxis) (ℓ : ℝ≥0) (w : ℝ) : Prop :=
      ∀ u : V.H, inner ℂ V.omega u = 0 → ‖V.flow.E ℓ u‖ ≤ w * ‖u‖

One step `E_ℓ = e^{−ℓH}` of the transfer semigroup of a chamber contracts every vector orthogonal to the vacuum `Ω` by
`w`. `ConstructedBlockContraction` asks for some `ℓ > 0` and `w < 1` with `ContractsAt` for OpenAI's construction;
`jointExistenceWithGap_of_blockContraction` turns it into `JointExistenceWithGap`.

## The dictionary, checked against the sealed statements

The sealed side is read from the frozen files named (statements only; `B : RH.BrandtTower p`, `B.ip` the Eichler inner
product `Σ conj(u_i) v_i / weight_i`, `photon B.H` the all-ones vector, `B.mass = Σ 1/weight_i = ⟪𝟙, 𝟙⟫`). The ym_gap
side is read from the copies here (hypotheses `hb : S.Basic` give `‖Ω‖ = 1`).

| sealed (file) | what the sealed statement says | ym_gap | what it says | the row |
|---|---|---|---|---|
| `RH.BrandtTower.T ℓ` (`Definitions/Def_RH_BrandtTower_Tower.lean`) | the Hecke matrices, self-adjoint for the Eichler weights (`eichler`), with `photon_eigen`: `T n *ᵥ 𝟙 = σ₁(n) • 𝟙` for `n` prime to `p` | `V.flow.E ℓ` | the transfer step; `E_omega`: `E_t Ω = Ω` | holds; the photon's eigenvalue at a prime is `ℓ + 1`, the vacuum's is `1` |
| `RH.BrandtTower.pen` (`Definitions/Def_RH_BrandtTower_Pencil.lean`) | `pen ℓ u v = 4ℓ·⟪u, v⟫ − ⟪T ℓ u, T ℓ v⟫`, a ℂ-valued form, `ℓ : ℕ` | `pencil V ℓ w u` | `w²‖u‖² − ‖E_ℓ u‖²`, real, `ℓ : ℝ≥0` | holds on the diagonal, with `4ℓ ↔ w²` (`2√ℓ ↔ w`); `pencil` has no off-diagonal form |
| `RH.BrandtTower.pen_cusp_nonneg` (`Theorems/Thm_RH_BrandtTower_pen_cusp_nonneg.lean`) | `ℓ` prime, prime to `p`, `⟪𝟙, w⟫ = 0` ⇒ `0 ≤ (pen ℓ w w).re`. It is proved from the input field `ramanujan`: `‖⟪w, T ℓ w⟫‖ ≤ 2√ℓ·(⟪w, w⟫).re` on `⟪𝟙, w⟫ = 0` | `contractsAt_iff_pencil_nonneg` (`0 ≤ w`) | `ContractsAt V ℓ w ↔ ∀ u, ⟪Ω, u⟫ = 0 → 0 ≤ pencil V ℓ w u` | holds; the sealed statement is the forward direction, proved from an input; the ym_gap one is an equivalence whose left side is the open statement. The `ramanujan` field bounds `⟪w, T ℓ w⟫`, not `‖T ℓ w‖`; the norm form is what `pen_cusp_nonneg` concludes |
| `RH.BrandtTower.pen_photon` (`Theorems/Thm_RH_BrandtTower_pen_photon.lean`) | `ℓ` prime, prime to `p` ⇒ `(pen ℓ 𝟙 𝟙).re = −(ℓ − 1)²·B.mass` | `pencil_omega` | `pencil V ℓ w Ω = w² − 1` | holds: both are (form constant − eigenvalue²) times the norm², `4ℓ − (ℓ + 1)²` and `w² − 1²`. So the number matching `w` as a **rate** is `2√ℓ/(ℓ + 1)`, not `2√ℓ`; `WilsonPencil.metric_nonneg_iff_contract` says this for one eigenvalue |
| `RH.BrandtTower.pen_noNegPlane` (`Theorems/Thm_RH_BrandtTower_pen_noNegPlane.lean`) | `ℓ` prime, prime to `p`, `0 < B.H` ⇒ `∀ u v, ¬ NegPlane B (B.pen ℓ) u v`; `NegPlane f u v` = `LinearIndependent ℂ ![u, v] ∧ ∀ (a, b) ≠ 0, (f (a•u + b•v) (a•u + b•v)).re < 0` | `contractsAt_iff_no_negPlane` (`0 ≤ w < 1`) | `ContractsAt V ℓ w ↔ ∀ u v, ¬ NegPlane V ℓ w u v`, `NegPlane` defined the same way with `pencil` | holds for the forward direction (`not_negPlane_of_contractsAt`, the same argument: a plane meets the complement of the distinguished vector). The sealed statement has no converse; the ym_gap converse `contractsAt_of_no_negPlane` uses `w < 1`, the vacuum's negativity |
| `RH.KreinLanger.pencilRealisation_card_negEigen_le_one` (`Theorems/Thm_RH_KreinLanger_pencilRealisation_card_negEigen_le_one.lean`) | `ℓ` prime, prime to `p`, `0 < B.H`, `Q g h = pen ℓ (v g) (v h)` for some `v` (`PencilRealisation`) ⇒ for every finite family `g`, the Hermitian matrix `[Q (g i) (g j)]` has at most one negative eigenvalue | `contractsAt_iff_no_negPlane` | (above) | the same content ("Krein index at most one") in another form: ym_gap states no negative plane on the space; it has no eigenvalue count for Gram matrices of a realised family |
| `RH.LocalWeil.pen_frickeOdd_nonneg` (`Theorems/Thm_RH_LocalWeil_pen_frickeOdd_nonneg.lean`) | `ℓ` prime, prime to `p`, `B.T p *ᵥ u = −u` ⇒ `0 ≤ (pen ℓ u u).re`; no orthogonality hypothesis. `T p` is the level involution (fields `T_level_sq`, `T_level_comm`, `photon_level`) | `Swap.pencil_odd_nonneg`; `Swap.contractsAt_iff_even_odd` | for `σ : Swap V` (a linear involution, an isometry, commuting with every `E_t`, fixing `Ω`): `ContractsAt ⇒ (σ.W u = −u → 0 ≤ pencil u)`; `ContractsAt ↔` (odd sector, nothing subtracted) ∧ (even sector off `Ω`) | holds. On the Brandt side the involution is part of the structure; for the chamber no `Swap` is constructed, it is a hypothesis |
| `RH.LocalWeil.pen_add_photon_nonneg` (`Theorems/Thm_RH_LocalWeil_pen_add_photon_nonneg.lean`) | `ℓ` prime, prime to `p`, `0 < B.H` ⇒ `∀ u, 0 ≤ (pen ℓ u u).re + (ℓ − 1)²·‖⟪𝟙, u⟫‖² / B.mass` | `contractsAt_iff_pencil_paid` (`0 ≤ w`) | `ContractsAt ↔ ∀ u, 0 ≤ pencil u + (1 − w²)·‖⟪Ω, u⟫‖²` | holds: the payment is minus the pencil of the normalised distinguished vector on both sides. Sealed: one direction; ym_gap: an equivalence |
| `RH.Thesis.Fib.PFLevel` (`Definitions/Def_RH_Thesis_Fib_PFLevel.lean`) | `PFLevel x` = `∀ g, IsWindow x g → poleMoment g = 0 → 0 ≤ weilForm x g`: the **Weil form** at level `x`, on windows of zero pole moment | `ContractsAt V ℓ w`, `ConstructedBlockContraction` | (above) | an analogy, not a match: positivity of a form off one distinguished direction in both, but the Weil form on windows is not the Brandt pencil, and no Lean statement maps one onto the other |
| `RH.Thesis.Fib.pfLevel_mono` (`Theorems/Thm_RH_Thesis_Fib_pfLevel_mono.lean`) | `1 < y ≤ x`, `PFLevel x` ⇒ `PFLevel y`: from one level to every smaller one | `contractsAt_level`; `pencil_nonneg_level` | `ContractsAt V ℓ w`, `0 < ℓ`, `0 < w < 1` ⇒ for every `ℓ'`, `ContractsAt V ℓ' (exp(−(−log w / ℓ)·ℓ'))`: every level, larger and smaller, at the same rate | holds as the ym_gap docstring says: the sealed statement goes one way only; the transfer step goes both ways because the semigroup is self-adjoint |
| `RH.ConnectWeil.pfSpan_iff_index_le_one` (`Theorems/Thm_RH_ConnectWeil_pfSpan_iff_index_le_one.lean`) | windows `φ i` of width `y`, `gram x φ *ᵥ x₀ = poleVec φ`, `poleVec φ ⬝ᵥ x₀ < 0` ⇒ (`PFSpan x φ` ↔ every real plane contains a nonzero vector with `0 ≤` the Gram form). `PFSpan x φ` = the Weil form is nonnegative on combinations of zero pole moment | `contractsAt_iff_no_negPlane` | (above) | the same linear algebra: positivity off a distinguished direction on which the form is negative ⇔ no negative-definite plane. The distinguished vector is `x₀`, and `poleVec φ ⬝ᵥ x₀ < 0` plays the part of `w < 1`. The sealed form is the Weil Gram matrix on real vectors |
| `RH.Bridge.Connect.pfSpan_of_noNegPlaneG` (`Theorems/Thm_RH_Bridge_Connect_pfSpan_of_noNegPlaneG.lean`) | the same hypotheses, and no `NegPlaneG` for the complexified Gram form on `ι → ℂ` ⇒ `PFSpan x φ` | `contractsAt_of_no_negPlane` (`0 ≤ w < 1`) | no `NegPlane` ⇒ `ContractsAt` | holds: the same direction, complex form on both sides |
| — | no sealed statement concerns two copies, or Gram determinants of a step | `contractsAt_iff_area` (`0 ≤ w ≤ 1`) | `ContractsAt ↔ ∀ u v, gramDet (E_ℓ u) (E_ℓ v) ≤ w²·gramDet u v`, `gramDet u v = ‖u‖²‖v‖² − ‖⟪u, v⟫‖²`; no orthogonality, nothing subtracted | no sealed counterpart. `ReplicaArea.lean` calls it photon-free positivity on the swap-odd sector of the double copy (`PFLevel`, `pen_frickeOdd_nonneg`): an analogy; the sealed statements are about one copy |
| — | — | `LatticeAreaContraction C f s κ` (`ReplicaArea.lean`) | for finite combinations `F`, `G` of smeared words: `areaOf` of the reflected pairs at separation `s` ≤ `κ` times at separation `0`, `+ ε`, eventually along the family's large volumes and fine lattices. The product of pairs stands for the two-copy expectation; that identity is not formalised | no sealed counterpart |
| — | — | `jointExistenceWithGap_of_latticeArea` | `ConstructedLatticeArea → JointExistenceWithGap` (with `constructedLatticeArea_iff_block`: the lattice area statement is `ConstructedBlockContraction`) | no sealed counterpart: a terminal of ym_gap, a form of its open statement |

## Also on the sealed tree

`WilsonPencil.lean` is the sealed `RH.WilsonPencil` (from `openai_bridge/lean/OAI/Bridge/WilsonPencil.lean`) at any `q`.
Sealed: `T l = !![l, −2; 1, 0]`, `M l = !![1, −l/2; −l/2, 2]` (`Definitions/Def_RH_WilsonPencil*.lean`), `transfer_metric`
(`Tᵀ M T = 2 • M`), `det_metric` (`(8 − l²)/4`), `photon_metric_indefinite` (`(M 3).det = −1/4 ∧ (M 3).det < 0`),
`ramanujan_of_metric`. Here `T l 2`, `M l 2` are the sealed matrices, `transfer_metric l 2` and `det_metric l 2` are the
sealed statements, and `vacuum_metric 2` is `−1/4`. New here: `q` arbitrary, `det_metric_nonneg_iff`, `vacuum_metric`,
`vacuum_metric_neg`, `metric_nonneg_iff_contract`, `second_difference_eq`.

Searched by idea (grep): `Theorems/`, `Definitions/`, `intake/raw/plans_2026-1*`, `LIVE_PROOF.md`, `dag/STATE.md`,
`compute/INDEX.md`, for the pencil names, Gram determinants and Plücker relations, and the doubling criterion. Found:
`collective_plucker` is intake (`intake/raw/openai_bridge/lean/OAI/Bridge/Corner.lean`), not sealed; nothing states the
torus doubling criterion of `TraceDoubling.lean` (`plans_2026-11-08/doubling/` is `w ↦ 2w` on the rungs, and the sealed
`RH.Doubling` is `E₄² = E₈`: the same word only). Not read: `dag/graph.jsonl`, `dag/intake_graph.jsonl`,
`dag/viewer/`, `dag/INVENTORY.md`, `dag/triage/`.

## Not here (left for Tom)

* OpenAI's Lean-verified two-dimensional `O(n)` decay proof, `~/Developer/new-physics/openai-math/lean/OAI/Probability/ClassicalON/`
  (117 `.lean` files; openai-math HEAD `b576f8b8b`), is **not** under `intake/raw/openai_bridge/` (that copy has
  `lean/OAI/Bridge/` and `lean/OAI/Thesis/` only). In this repository it appears only as a reference in
  `intake/raw/openai_knp/formalization.yaml` (`OAI.ClassicalON.main`, `OAI/Probability/ClassicalON/Main.lean`). Not
  copied; Tom decides.
* The identification of the Wilson torus partition functions with traces `Σ λ_iⁿ` (needed to apply
  `TraceDoubling`/`TraceConcentration`), the two-copy expectation identity behind `LatticeAreaContraction`, a swap of
  OpenAI's chamber, and every form of the open statement itself: none is proved anywhere.
* These files are not on the intake map yet: the three compiled modules have rows in `scripts/intake_modules.tsv`;
  `scripts/intake_graph.py` and `scripts/viewer.py` were not run (2026-11-15: another session had uncommitted changes in
  `dag/intake_graph.jsonl` and `dag/viewer/`).
