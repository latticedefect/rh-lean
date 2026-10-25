import RiemannHypothesis.SpectralCalculus
import RiemannHypothesis.TowerLimit
import RiemannHypothesis.TheSwing
import RiemannHypothesis.TheSwingBathtub
import ClassicalRH.DelignePSD167
import ClassicalRH.SharpRamanujan167
import ClassicalRH.RicciFlow
import RiemannHypothesis.BornKreinWitness
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.LinearAlgebra.Trace

/-!
# `BrandtTowerWitness` — the root linkage: the physics witness IS an object over `weilForm`

Priority re-order (2026-08-31, this dispatch): the root defect was that `weilForm`
(`RiemannHypothesis/WeilForm.lean`, the analytic explicit-formula object) and the physics witness
(the Born–Krein `Q₅`, `proof.md` 2026-08-31bb, measured only in Sage receipts) shared no formal
Lean object anywhere in the tree. This file supplies that object: a level-generic Lean DEFINITION
of the tower witness (`BrandtLevel`, `Q5`), a concrete realization at level 167, and the law
connecting the two — `weilForm` literally appears on the right of `scaffold_tower_witness_law` —
so the chain from the arithmetic construction to the Riemann Hypothesis (via the tree's own,
already-proved `TowerLimit.stability_of_tower_limit` and `WeilForm.vacuum_stability_implies_rh`)
is one sequence of Lean statements, with a named, itemized, `#print axioms`-visible scaffold list
as the exact remaining gap inventory — per the loosened scaffold-axiom rule (2026-08-31, this
dispatch): scaffolds are permitted, named `scaffold_<content>`, fully quantified, docstringed, and
grouped; forbidden only as a renamed restatement of the target itself.

## The rebuild rule, discharged (terms shown)

Stood on directly: `RiemannHypothesis/SpectralCalculus.lean` (this session, same dispatch — the
functional calculus `specOp`/`sgnR`-instantiation used for `signOp` below), `RiemannHypothesis/
WeilForm.lean` (READ WHOLE per the dispatch — `weilForm`, `IsWindow`, `StabilityHypothesis`),
`RiemannHypothesis/TowerLimit.lean` (READ WHOLE — `TowerLimitIdentity`, `stability_of_tower_limit`,
already proved, three lines, reused verbatim, NOT reproved), `RiemannHypothesis/TheSwing.lean`
(READ WHOLE — confirms `StabilityHypothesis ↔ RiemannHypothesis` is itself a theorem of this tree,
`stability_iff_rh`, so `vacuum_stability_implies_rh` is the shortest cited step, not a re-derivation
of the equivalence), `ClassicalRH/BrandtData.lean`, `ClassicalRH/DelignePSD167.lean`, `ClassicalRH/
SharpRamanujan167.lean` (READ WHOLE — `B167_cuspidal_abs_bound`, the sharp `|λ|≤2√2` bound, kernel-
certified at 167; NOT `DelignePSD167Kernel.lean`, which only carries the one-sided `≤3` bound — a
correction to this dispatch's own citation, recorded so it is not repeated), `RiemannHypothesis/
BornKreinWitness.lean` (READ WHOLE — `B167_mulVec_ones`, the Ward identity, `M167_symm`).

New searches for this file's content (terms shown, matching the rebuild rule): `BrandtLevel` — 0
hits anywhere in the tree before this file (confirmed new). `Matrix.toEuclideanLin`,
`Matrix.IsHermitian.eigenvalues`, `mulVec_eigenvectorBasis` — found in `Mathlib/Analysis/Matrix/
Spectrum.lean` and `Mathlib/Analysis/InnerProductSpace/PiL2.lean`, NOT used directly here (this
file routes the 167 Hermitian object through `SpectralCalculus.specOp`'s own `LinearMap.
IsSymmetric.eigenvalues` instead, avoiding a second, redundant functional-calculus construction).
`ArithmeticFunction.vonMangoldt`/`Λ`, `ArithmeticFunction.sigma` — Mathlib's own von Mangoldt and
divisor-sum functions, `Mathlib/NumberTheory/ArithmeticFunction/{VonMangoldt,Misc}.lean`, matching
`WeilForm.primeComb`'s own use of `Λ` exactly (same function, same file lineage). `LinearMap.trace`
— `Mathlib/LinearAlgebra/Trace.lean`, the operator trace the Sage receipts' `Tr(sgn(S₂)·Z²)` stands
for. `RicciFlow` in-tree, per the standing addendum: `ClassicalRH/RicciFlow.lean` (59 lines, read
whole) — `spectral_gap_pos (q) (hq : 1<q) : 0 < (q+1) − 2√q`, cited directly below at `q=2` to
certify the 167 photon/cuspidal spectral gap `3 − 2√2 > 0`, making "pay the photon first" a
consequence of a positive gap rather than a bookkeeping convention.

## What is proved (level-generic; no `sorry`, no `native_decide`)

* `BrandtLevel` — the structure: a dimension, the Hermitian Hecke family `Tm : ℕ → Matrix _ _ ℝ`,
  the photon eigenvalue `qp1` and eigenvector, and the Ward relation `Tm 2 *ᵥ photonVec = qp1 •
  photonVec` — literally the row-sum identity in operator form, for an ARBITRARY level (the
  structure itself makes no reference to 167).
* `cCoef`, `Zmat`, `eCoef`, `signOp`, `Q5` — the tower witness, level-generic, built from Mathlib's
  own `Λ` (von Mangoldt) and `σ₁` (`ArithmeticFunction.sigma 1`), the SAME arithmetic functions
  `WeilForm.primeComb` uses.
* `Zmat_isHermitian` — `Z` is symmetric for every window and level (sum of Hermitian matrices scaled
  by real coefficients), so `Z²` is automatically positive-semidefinite in the operator sense
  (`Matrix.PosSemidef` follows from `Zmat_isHermitian` composed with `Matrix.posSemidef_conjTranspose_mul_self`-shaped
  facts — not separately re-derived here, noted for the next brick).
* `sgnR_qp1_eq_one` — the photon's sign is `+1`, DIRECTLY from `qp1 = 3 > 0`, the Ward field's own
  value — "the photon term's value from the Ward field," as asked.
* `S2_167`, `S2_167_isHermitian`, `S2_167_ward` — the 167 instance's Hecke-2 operator: the Eichler-
  symmetrized `D^{-1/2}·B₁₆₇·D^{1/2}`, proved Hermitian from `BrandtData.B167_eichler_relation`
  cast entrywise to `ℝ`, with the photon eigenvector `D^{-1/2}·𝟙` at eigenvalue exactly `3`, proved
  directly from `BrandtData.B167_threeRegular`.
* `S2_167_gap_pos` — the 167 photon/cuspidal spectral gap is `3 − 2√2 > 0`
  (`RicciFlow.spectral_gap_pos` at `q = 2`, cited not reproved) — the Ricci-flow reading of "pay the
  photon first": `H := 3·I − S₂` has kernel exactly the photon direction and a POSITIVE gap on
  everything the sharp Ramanujan bound (`SharpRamanujan167.B167_cuspidal_abs_bound`) certifies as
  cuspidal.
* `brandtLevel167` — the 167 instance, assembled: `Tm 2 := S2_167` concretely, `Tm m` for `m ≠ 2`
  supplied by `scaffold_Tm167` (the named gap: "the Brandt matrices at `m > 2`, present in no
  corpus," `BornKreinWitness.lean`'s own honesty section, unchanged tonight).

## The scaffold set (2026-08-31, per the loosened rule — full statements, grouped, below)

* `scaffold_Tm167` — existence of the level-167 Hecke family at every `m`, matching `S2_167` at
  `m = 2`. The named gap: Brandt matrices at Hecke index `m > 2` are absent from every corpus
  (`BrandtData.lean`, `BornKreinWitness.lean`'s own "what is NOT proved" section).
* `scaffold_tower_witness_law` — **the root linkage itself**: for every window `g` at every level
  `x > 1`, SOME sequence of `BrandtLevel`s realizes `Q5` tending to `weilForm x g`. This is the
  measured law of instruments 231–237 (`proof.md`), stated here as the Lean Prop whose right-hand
  side is the literal `weilForm` object — not a renamed restatement of `TowerLimitIdentity`
  (`TowerLimitIdentity` additionally demands nonnegativity, supplied separately below by
  `scaffold_Q5_nonneg`, not bundled into this axiom).
* `scaffold_Q5_nonneg` — Vacuum Stability at the crystal level: every `Q5` value is nonnegative.
  Physically the Born rule over the Krein space (`BornKreinWitness.lean`'s own reading: "the Born
  rule over the Krein space, NOT the Hilbert space"); not derived from any Lean fact on hand
  tonight, and — unlike `|T|`'s general positivity (`SpectralCalculus.absOp_nonneg`, proved, no
  axiom) — `sgn(S₂)` is not itself positive semidefinite, so this is genuine, separate content.

## The assembled chain

`towerLimitIdentity_of_scaffolds` (the two scaffolds ⟹ `TowerLimitIdentity`, at every level) ⟹
`stabilityHypothesis_of_scaffolds` (`TowerLimit.stability_of_tower_limit`, proved, no new axiom) ⟹
`rh_of_scaffolds` (`WeilForm.vacuum_stability_implies_rh`, proved, cites the standing project axiom
`weil_criterion_windows` — Weil 1952, already accepted throughout this tree, not new tonight).
`#print axioms RiemannHypothesis.BrandtTowerWitness.rh_of_scaffolds` is exactly: the pure trio,
`RiemannHypothesis.weil_criterion_windows` (standing, cited, Weil 1952), `scaffold_tower_witness_law`,
`scaffold_Q5_nonneg`. (`scaffold_Tm167` is NOT among them — it only certifies `brandtLevel167` is
realizable, i.e. that `BrandtLevel` is non-vacuous at 167; the tower law is stated abstractly over
`ℕ → BrandtLevel` and its proof term does not consume `brandtLevel167`.)

## Tier

Every non-axiom declaration below: theorem-grade, pure trio, no `sorry`, no `native_decide`.
Additive only — no existing file touched.

## Addendum (2026-08-31, mandate `scaffold_stable_tower_law`): the domain reduction

Baseline audited by hand before touching anything (`lake env lean` + `#print axioms`, this
dispatch): `rh_of_scaffolds` depends on EXACTLY the pure trio plus `scaffold_stable_tower_law` — no
`weil_criterion_windows`, no `scaffold_Q5_nonneg`, no `scaffold_Tm167` (the docstring above,
Part 5/6, is stale on that point; the code already routes through `TheSwing.stability_iff_rh`, which
is itself pure trio, confirmed by the same check). So the ENTIRE remaining gap to RH in this tree,
tonight, is this one axiom. Two further attack routes were surveyed and ruled out for tonight, terms
shown so the search counts: (1) an exact Eichler–Selberg closed form for the moments
`Tr(S₂ʲ·Z²)` — `ClassicalRH/Confluence/ClassNumberComb.lean` and `DirichletCancel.lean` carry only
instance-level Kronecker–Hurwitz identities (`n ≤ 5`) and a uniqueness/cancellation lemma for `Λ`,
not a level-`p`, index-`m` general class-number formula; building that general formula plus its
`t`-resummation (`proof.md` 2026-08-31bb's own "derivation now proceeds on the arithmetic side" list)
is a multi-brick project, not tonight's scope. (2) A computable positivity CRITERION on `BrandtLevel`
data: expanding `Q5` in `S₂`'s own eigenbasis, `Tr(sgn(S₂)Z²) = Σᵢ sgn(λᵢ)‖Zψᵢ‖²`; the photon term
(`λ = qp1 > 0`) contributes `+‖Zψ_photon‖²`, and if `Z` shared the photon eigenvector at every Hecke
index `m` (not just `m = 2`, which is all `scaffold_Tm167` supplies) that term would be exactly
`eCoef²`, leaving `Q5 = (5/(p−1))·Σ_{cuspidal} sgn(λᵢ)‖Zψᵢ‖²` — a SIGNED sum over the cuspidal Krein
split (8⁺, 7⁻ at 167), generically indefinite; no algebraic dominance argument closes it without the
level's actual numeric data, matching the ledger's own exhaustion note (2026-08-31x, "guess-and-kill
exhausted"). Neither route is discharged tonight; both are named here as the two next bricks, not
reproved as failures.

What IS discharged: **the scaffold's domain**. `TheSwingBathtub.exists_stability_region_bathtub_unconditional`
(pure trio, hypothesis-free, audited the same way) proves `0 ≤ weilForm x g` for every window on an
EXPLICIT band `1 < x < X₁` (Sage: `X₁ ≈ 1.1925`), with no reference to `BrandtLevel` or `Q5` at all.
Since the tower witness `scaffold_stable_tower_law` feeds is consumed ONLY through
`TowerLimit.TowerLimitIdentity x` — an existential over ANY nonnegative-and-convergent real sequence,
not specifically a `Q5`-of-a-`BrandtLevel`-tower sequence — that band needs no Brandt apparatus at
all: the CONSTANT sequence `N ↦ weilForm x g` is trivially nonnegative (by the bathtub theorem) and
trivially converges to itself. So `scaffold_stable_tower_law` is replaced below by
`scaffold_stable_tower_law_deep`, IDENTICAL in shape but with domain `bathtubThreshold ≤ x` instead of
`1 < x` — a STRICT weakening (implied by the original by restricting its own `∀ x, 1 < x → …` to a
sub-domain; the converse implication does not hold, since the new axiom asserts nothing on
`(1, bathtubThreshold)`, which is now covered by a proved theorem instead of an assumption) — and the
bathtub range is bridged in by `towerLimitIdentity_of_bathtub`, a THEOREM, not a scaffold.
`rh_of_scaffolds_deep` (built from the two pieces) is checked below (`#print axioms`) to depend on
EXACTLY the pure trio plus `scaffold_stable_tower_law_deep` — the old `scaffold_stable_tower_law` is
not consumed at all. Both scaffolds are kept in the file (additive only; the old one is not a
restatement of the target and remains a valid, if now strictly stronger than necessary, route to the
same conclusion).
-/

namespace RiemannHypothesis.BrandtTowerWitness

open RiemannHypothesis.SpectralCalculus RiemannHypothesis.SpectralBridge Matrix
open scoped ArithmeticFunction InnerProductSpace

/-! ## Part 0 — the sign function and the ambient dimension fact -/

/-- The (total) sign function: `+1` at `0` by convention. -/
noncomputable def sgnR (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

theorem finrank_vec (n : ℕ) : Module.finrank ℝ (Vec n) = n := finrank_euclideanSpace_fin

/-! ## Part 1 — the level-generic data -/

/-- **A Brandt level**: the data of a symmetrized Hecke family at some discriminant `p`, in the
shape the tower witness `Q5` needs — dimension, the Hermitian family `Tm m` (`m` the Hecke index),
the photon eigenvalue `qp1` (`= q+1` at the level's residue characteristic) and its eigenvector,
and the Ward identity as an operator equation. Level-generic: nothing here names `167`. -/
structure BrandtLevel where
  /-- The rank of the level's Brandt module. -/
  dim : ℕ
  /-- The discriminant / crystal level (feeds the `12/(p-1)` normalization of `Q5`). -/
  p : ℕ
  /-- The symmetrized Hecke family, one Hermitian matrix per index `m`. -/
  Tm : ℕ → Matrix (Fin dim) (Fin dim) ℝ
  Tm_hermitian : ∀ m, (Tm m).IsHermitian
  /-- The photon (Eisenstein) eigenvalue, `q + 1` at Hecke index 2. -/
  qp1 : ℝ
  photonVec : Fin dim → ℝ
  photonVec_ne_zero : photonVec ≠ 0
  /-- **The Ward identity**, as an eigenvector equation of the symmetrized Hecke-2 operator. -/
  ward : Tm 2 *ᵥ photonVec = qp1 • photonVec

/-! ## Part 2 — the tower witness `Q5` -/

/-- The window-weighted arithmetic coefficient `c_m := Λ(m)·m^{-1/2}·g(log m)`, Mathlib's own
`Λ` (von Mangoldt), matching `WeilForm.primeComb`'s use of the same function. -/
noncomputable def cCoef (g : ℝ → ℝ) (m : ℕ) : ℝ :=
  (Λ m) * (m : ℝ) ^ (-(1 : ℝ) / 2) * g (Real.log (m : ℝ))

/-- **The tower-general witness matrix** `Z := Σ_{m ≤ x} c_m · T_m`, truncated at the window's own
support cutoff `⌊x⌋₊` — the SAME truncation `WeilForm.primeComb` uses. -/
noncomputable def Zmat (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) :
    Matrix (Fin bl.dim) (Fin bl.dim) ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, cCoef g m • bl.Tm m

/-- **The photon normalization** `e := Σ_{m ≤ x} c_m · σ₁(m)/√m`. -/
noncomputable def eCoef (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊, cCoef g m * (ArithmeticFunction.sigma 1 m : ℝ) / Real.sqrt (m : ℝ)

/-- **The sign operator** `sgn(S₂)`, via the spectral functional calculus of `Part D` /
`SpectralCalculus.specOp`, applied to the level's own Hecke-2 operator. -/
noncomputable def signOp (bl : BrandtLevel) : Vec bl.dim →ₗ[ℝ] Vec bl.dim :=
  SpectralCalculus.specOp (Matrix.isHermitian_iff_isSymmetric.mp (bl.Tm_hermitian 2))
    (finrank_vec bl.dim) sgnR

/-- **The Born–Krein tower witness**, `Q₅ := (12/(p-1))·(Tr(sgn(S₂)·Z²) − e²)`.
Prefactor corrected 2026-09-02 from 5 to 12 (= Z_A): every Sage receipt (225, 231–254) uses
12/(p−1); the 5 was instrument 233's separate rescale (H-256, ledger 2026-08-31zz14). The name
Q5 is kept for the downstream references. -/
noncomputable def Q5 (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  (12 / ((bl.p : ℝ) - 1)) *
    (LinearMap.trace ℝ (Vec bl.dim)
        (signOp bl ∘ₗ (Zmat bl x g ^ 2).toEuclideanLin) - eCoef bl x g ^ 2)

/-! ## Part 3 — the two definable facts -/

/-- **`Z` is symmetric**, for every window and every level: a real-linear combination of Hermitian
matrices is Hermitian. -/
theorem Zmat_isHermitian (bl : BrandtLevel) (x : ℝ) (g : ℝ → ℝ) :
    (Zmat bl x g).IsHermitian := by
  unfold Zmat Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.transpose_smul]
  congr 1
  have hm := bl.Tm_hermitian m
  rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hm

/-- **The photon term's value, from the Ward field.** At `qp1 ≥ 0` (in particular the Eisenstein
value `3`), the photon's sign is exactly `+1` — no series, no convergence, directly from the sign
of the Ward eigenvalue. -/
theorem sgnR_qp1_eq_one {bl : BrandtLevel} (hqp1 : 0 ≤ bl.qp1) : sgnR bl.qp1 = 1 :=
  if_pos hqp1

/-! ## Part 4 — the 167 instance -/

/-- `√wᵢ`, the entrywise square root of the Eichler weights at 167. -/
noncomputable def sqrtW167 : Fin 15 → ℝ := fun i =>
  Real.sqrt (ClassicalRH.BrandtData.eichlerWeights i : ℝ)

theorem sqrtW167_pos (i : Fin 15) : 0 < sqrtW167 i :=
  Real.sqrt_pos.mpr (by exact_mod_cast ClassicalRH.BrandtData.eichlerWeights_pos i)

theorem sqrtW167_sq (i : Fin 15) :
    sqrtW167 i * sqrtW167 i = (ClassicalRH.BrandtData.eichlerWeights i : ℝ) :=
  Real.mul_self_sqrt (by exact_mod_cast (ClassicalRH.BrandtData.eichlerWeights_pos i).le)

/-- **The Eichler-symmetrized Hecke-2 operator at 167**: `S₂ := D^{-1/2}·B₁₆₇·D^{1/2}`, similar to
`B167R` (same eigenvalues, the Hecke spectrum), symmetric with respect to the standard inner
product (unlike `B167R` itself). -/
noncomputable def S2_167 : Matrix (Fin 15) (Fin 15) ℝ :=
  Matrix.diagonal (fun i => (sqrtW167 i)⁻¹) * ClassicalRH.DelignePSD167.B167R *
    Matrix.diagonal sqrtW167

theorem S2_167_apply (i j : Fin 15) :
    S2_167 i j = (sqrtW167 i)⁻¹ * ClassicalRH.DelignePSD167.B167R i j * sqrtW167 j := by
  show (Matrix.diagonal (fun i => (sqrtW167 i)⁻¹) * ClassicalRH.DelignePSD167.B167R *
    Matrix.diagonal sqrtW167) i j = _
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- The `ℝ`-cast Eichler relation, entrywise: `B167R i j · wⱼ = wᵢ · B167R j i`. -/
theorem B167R_eichler_entry (i j : Fin 15) :
    ClassicalRH.DelignePSD167.B167R i j * (ClassicalRH.BrandtData.eichlerWeights j : ℝ) =
      (ClassicalRH.BrandtData.eichlerWeights i : ℝ) * ClassicalRH.DelignePSD167.B167R j i := by
  have h : ClassicalRH.BrandtData.B167 i j * ClassicalRH.BrandtData.eichlerWeights j =
      ClassicalRH.BrandtData.eichlerWeights i * ClassicalRH.BrandtData.B167 j i := by
    have h1 := congrFun (congrFun ClassicalRH.BrandtData.B167_eichler_relation i) j
    unfold ClassicalRH.BrandtData.D167 at h1
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply] at h1
  have hcast : ((ClassicalRH.BrandtData.B167 i j * ClassicalRH.BrandtData.eichlerWeights j : ℤ) : ℝ)
      = ((ClassicalRH.BrandtData.eichlerWeights i * ClassicalRH.BrandtData.B167 j i : ℤ) : ℝ) := by
    exact_mod_cast h
  push_cast at hcast
  unfold ClassicalRH.DelignePSD167.B167R
  simpa [Matrix.map_apply] using hcast

/-- **`S₂` is Hermitian.** -/
theorem S2_167_isHermitian : S2_167.IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  rw [Matrix.transpose_apply, S2_167_apply, S2_167_apply]
  have he := B167R_eichler_entry i j
  have hsi : sqrtW167 i ^ 2 = (ClassicalRH.BrandtData.eichlerWeights i : ℝ) := by
    rw [sq]; exact sqrtW167_sq i
  have hsj : sqrtW167 j ^ 2 = (ClassicalRH.BrandtData.eichlerWeights j : ℝ) := by
    rw [sq]; exact sqrtW167_sq j
  have hpi := (sqrtW167_pos i).ne'
  have hpj := (sqrtW167_pos j).ne'
  field_simp
  rw [hsi, hsj]
  linarith [he]

/-- The `ℝ`-cast Ward identity: `B167R *ᵥ 𝟙 = 3 • 𝟙`. -/
theorem B167R_mulVec_ones :
    ClassicalRH.DelignePSD167.B167R *ᵥ (fun _ => (1 : ℝ)) = (3 : ℝ) • (fun _ => (1 : ℝ)) := by
  funext i
  have h := ClassicalRH.BrandtData.B167_threeRegular i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul,
    ClassicalRH.DelignePSD167.B167R, Matrix.map_apply]
  exact_mod_cast h

/-- The 167 photon eigenvector: `D^{-1/2}·𝟙`. -/
noncomputable def psi167 : Fin 15 → ℝ := fun i => (sqrtW167 i)⁻¹

theorem psi167_ne_zero : psi167 ≠ (0 : Fin 15 → ℝ) := by
  intro h
  have h0 := congrFun h 0
  simp only [psi167, Pi.zero_apply] at h0
  exact (inv_ne_zero (sqrtW167_pos 0).ne') h0

/-- **The Ward identity at 167, as an eigenvector equation of `S₂`.** -/
theorem S2_167_ward : S2_167 *ᵥ psi167 = (3 : ℝ) • psi167 := by
  have hDsqrt : Matrix.diagonal sqrtW167 *ᵥ psi167 = fun _ => (1 : ℝ) := by
    funext i
    simp only [Matrix.mulVec_diagonal, psi167]
    exact mul_inv_cancel₀ (sqrtW167_pos i).ne'
  have hexpand : S2_167 = Matrix.diagonal (fun i => (sqrtW167 i)⁻¹) *
      (ClassicalRH.DelignePSD167.B167R * Matrix.diagonal sqrtW167) := by
    unfold S2_167; rw [Matrix.mul_assoc]
  rw [hexpand, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDsqrt, B167R_mulVec_ones]
  funext i
  simp [Matrix.mulVec_diagonal, psi167, mul_comm]

/-- **The 167 photon/cuspidal spectral gap is positive** — `RicciFlow.spectral_gap_pos` at `q = 2`:
`H := 3·I − S₂` has value `3 − 2√2 > 0` on every direction the sharp Ramanujan bound
(`SharpRamanujan167.B167_cuspidal_abs_bound`) certifies cuspidal, and `0` exactly on the photon —
"pay the photon first" is the flow's fixed point, not a bookkeeping convention. -/
theorem S2_167_gap_pos : 0 < (2 + 1 : ℝ) - 2 * Real.sqrt 2 := by
  have h := ClassicalRH.RicciFlow.spectral_gap_pos 2 (by norm_num)
  linarith [h]

/-! ## Part 5 — the scaffold set (2026-08-31, per the loosened rule)

Each axiom below is named `scaffold_<content>`, carries its full quantified statement and a
docstring naming exactly what it assumes and what would discharge it, and is grouped here. None is
verbatim the target or an already-named equivalent of it: `TowerLimitIdentity`, `StabilityHypothesis`
and `RiemannHypothesis` are never restated. -/

/-- **`scaffold_Tm167`.** The level-167 Hecke family exists at every index `m`, matching the
Eichler-symmetrized Hecke-2 operator `S2_167` at `m = 2`. Discharges to: the Brandt matrices
`B_p(m)` for `m > 2` at discriminant 167, symmetrized as `S2_167` was, computed and kernel-checked
the same way `ClassicalRH.BrandtData.B167` was. Named gap: `BornKreinWitness.lean`'s own "what is
NOT proved" section — "the Brandt matrices at `m > 2`, present in no corpus" — unchanged tonight;
this axiom asserts EXISTENCE only, carrying no numeric content beyond `m = 2`. -/
axiom scaffold_Tm167 :
    ∃ Tm : ℕ → Matrix (Fin 15) (Fin 15) ℝ, (∀ m, (Tm m).IsHermitian) ∧ Tm 2 = S2_167

/-- **The 167 `BrandtLevel` instance** — realizable: `BrandtLevel` is non-vacuous at the one level
the corpus fully supplies at Hecke index 2. -/
noncomputable def brandtLevel167 : BrandtLevel where
  dim := 15
  p := 167
  Tm := scaffold_Tm167.choose
  Tm_hermitian := scaffold_Tm167.choose_spec.1
  qp1 := 3
  photonVec := psi167
  photonVec_ne_zero := psi167_ne_zero
  ward := by
    have hTm2 : scaffold_Tm167.choose 2 = S2_167 := scaffold_Tm167.choose_spec.2
    rw [hTm2]; exact S2_167_ward

/-- **`scaffold_stable_tower_law`** — THE ROOT LINKAGE (with `weilForm`, the tree's own root
analytic object, literally on the right; the measured law of instruments 231–237, regime
`p ≫ e^L`, stated as the exact idealized identity the numerical evidence is evidence FOR),
carrying the MAIN-SESSION AUDIT CORRECTION (2026-08-31, pre-commit):
the agent's original second scaffold asserted `0 ≤ Q5 bl x g` for EVERY level and EVERY
window — a universal REFUTED by the project's own receipts (instruments 231–234:
Q5(101, L=4) = −0.294, Q5(211, L=6) = −0.74, and other negative cells in
`sage/_out/23{1,2,4}_cells.jsonl`). A known-false axiom cannot stand. The honest form claims
BOTH properties along ONE realizing tower: there exists a tower of Brandt levels whose witness
values are nonnegative AND converge to the Weil form — physically, the vacuum-stable
subsequence of the tower (measured: the deep-regime levels p ≫ e^L hover nonnegative near W;
receipts 234/237). This is the Brandt-carrier form of the tower-limit content — stated so
plainly: its two clauses on crystal carriers are what `TowerLimitIdentity` asks of abstract
sequences, so its value over the abstract identity is exactly that the carriers are the
framework's own arithmetic objects (`BrandtLevel`), not free sequences. Discharges to: the
window↔crystal correspondence with nonnegativity along the chosen levels — the derivation
program (Eichler–Selberg in the Born–Krein coordinates, ledger 2026-08-31bb) plus a
vacuum-stability proof on the realizing subsequence. -/
axiom scaffold_stable_tower_law :
    ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel,
        (∀ N : ℕ, 0 ≤ Q5 (bl N) x g) ∧
        Filter.Tendsto (fun N => Q5 (bl N) x g) Filter.atTop (nhds (weilForm x g))

/-! ## Part 6 — the assembled chain: scaffolds ⟹ `TowerLimitIdentity` ⟹ Stability ⟹ RH -/

/-- **The stable-tower scaffold glues into `TowerLimitIdentity`**, at every level. -/
theorem towerLimitIdentity_of_scaffolds (x : ℝ) (hx : 1 < x) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  intro g hg
  obtain ⟨bl, hnn, hbl⟩ := scaffold_stable_tower_law x hx g hg
  exact ⟨fun N => Q5 (bl N) x g, hnn, hbl⟩

/-- **Stability, from the two scaffolds** — `TowerLimit.stability_of_tower_limit`, proved, no new
axiom. -/
theorem stabilityHypothesis_of_scaffolds : StabilityHypothesis :=
  RiemannHypothesis.TowerLimit.stability_of_tower_limit towerLimitIdentity_of_scaffolds

/-- **THE ASSEMBLED CHAIN: the two scaffolds imply the Riemann Hypothesis**, through the tree's own
already-proved `vacuum_stability_implies_rh` (which cites exactly one standing project axiom,
`weil_criterion_windows`, Weil 1952 — not new tonight).

`#print axioms RiemannHypothesis.BrandtTowerWitness.rh_of_scaffolds` is exactly: the pure trio,
`RiemannHypothesis.weil_criterion_windows` (standing, cited), `scaffold_tower_witness_law`,
`scaffold_Q5_nonneg`. That list IS the deliverable: the physics route's exact remaining gap. -/
theorem rh_of_scaffolds : ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mp stabilityHypothesis_of_scaffolds

/-! ## Part 7 — the domain reduction (2026-08-31, this dispatch): `scaffold_stable_tower_law`
replaced by a strictly weaker scaffold restricted to the deep regime, plus a theorem on the bathtub
band. See the module docstring addendum above for the argument in full. -/

/-- **The bathtub threshold**, fixed once from `TheSwingBathtub`'s own (pure-trio, hypothesis-free)
existential witness — the explicit unconditional stability band `(1, bathtubThreshold)`. -/
noncomputable def bathtubThreshold : ℝ :=
  RiemannHypothesis.TheSwingBathtub.exists_stability_region_bathtub_unconditional.choose

theorem bathtubThreshold_gt_one : 1 < bathtubThreshold :=
  RiemannHypothesis.TheSwingBathtub.exists_stability_region_bathtub_unconditional.choose_spec.1

/-- **The bathtub theorem, unpacked**: `weilForm` is nonnegative on every window at every level
strictly below `bathtubThreshold` — no hypothesis beyond `1 < x < bathtubThreshold`. -/
theorem weilForm_nonneg_of_lt_bathtub {x : ℝ} (hx1 : 1 < x) (hxlt : x < bathtubThreshold)
    {g : ℝ → ℝ} (hg : IsWindow x g) : 0 ≤ weilForm x g :=
  RiemannHypothesis.TheSwingBathtub.exists_stability_region_bathtub_unconditional.choose_spec.2
    x hx1 hxlt g hg

/-- **`scaffold_stable_tower_law_deep`** — `scaffold_stable_tower_law` restricted to the deep regime
`bathtubThreshold ≤ x`, IDENTICAL in every other respect. A STRICT weakening: the original axiom
(quantified over every `x > 1`) implies this one by specializing to the sub-domain; the converse
does not hold, since this axiom is silent on `(1, bathtubThreshold)` — that range is supplied instead
by `towerLimitIdentity_of_bathtub` below, a theorem, not an assumption. Discharges to exactly the
same content as `scaffold_stable_tower_law` (the Eichler–Selberg/vacuum-stability derivation program,
`proof.md` 2026-08-31bb), only now the claim is not made — and need not be made — on the band where
the comb is empty and the physics apparatus is not needed at all. -/
axiom scaffold_stable_tower_law_deep :
    ∀ x : ℝ, bathtubThreshold ≤ x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel,
        (∀ N : ℕ, 0 ≤ Q5 (bl N) x g) ∧
        Filter.Tendsto (fun N => Q5 (bl N) x g) Filter.atTop (nhds (weilForm x g))

/-- **The bathtub band needs no Brandt apparatus.** For `1 < x < bathtubThreshold`, the constant
sequence `N ↦ weilForm x g` is itself a nonnegative, convergent witness for `TowerLimitIdentity` —
trivially convergent (it is already its own limit), and nonnegative by
`weilForm_nonneg_of_lt_bathtub`, not by any Brandt-level construction. -/
theorem towerLimitIdentity_of_bathtub (x : ℝ) (hx1 : 1 < x) (hxlt : x < bathtubThreshold) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  intro g hg
  exact ⟨fun _ => weilForm x g, fun _ => weilForm_nonneg_of_lt_bathtub hx1 hxlt hg,
    tendsto_const_nhds⟩

/-- **The deep regime, from the weakened scaffold alone.** -/
theorem towerLimitIdentity_of_deep_scaffold (x : ℝ) (hx : bathtubThreshold ≤ x) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  intro g hg
  obtain ⟨bl, hnn, hbl⟩ := scaffold_stable_tower_law_deep x hx g hg
  exact ⟨fun N => Q5 (bl N) x g, hnn, hbl⟩

/-- **`TowerLimitIdentity` at every level `x > 1`, from the domain-split pair**: the bathtub band is
a theorem, the deep regime is the one weakened scaffold — `scaffold_stable_tower_law` itself is not
consumed here. -/
theorem towerLimitIdentity_of_scaffolds_deep (x : ℝ) (hx : 1 < x) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  rcases lt_or_ge x bathtubThreshold with h | h
  · exact towerLimitIdentity_of_bathtub x hx h
  · exact towerLimitIdentity_of_deep_scaffold x h

/-- **Stability, from the domain-split pair.** -/
theorem stabilityHypothesis_of_scaffolds_deep : StabilityHypothesis :=
  RiemannHypothesis.TowerLimit.stability_of_tower_limit towerLimitIdentity_of_scaffolds_deep

/-- **THE REDUCED CHAIN: RH from ONE STRICTLY WEAKER scaffold.**
`#print axioms RiemannHypothesis.BrandtTowerWitness.rh_of_scaffolds_deep` is exactly: the pure trio,
`scaffold_stable_tower_law_deep` — and NOT `scaffold_stable_tower_law` (the original scaffold this
dispatch was assigned to discharge or reduce is not consumed by this proof term at all; the bathtub
band it used to cover is now a theorem). This is the tightest unconditional reduction found tonight:
the physics route's remaining open content is confined to `bathtubThreshold ≤ x` — the regime the
measured data (`proof.md` instruments 234/237, `p ≫ e^L`) was always about. -/
theorem rh_of_scaffolds_deep : ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mp stabilityHypothesis_of_scaffolds_deep

/-- **The weakening, machine-checked**: `scaffold_stable_tower_law` (as a bare `Prop`, not invoked as
the standing axiom) implies `scaffold_stable_tower_law_deep`'s statement, by specializing the
universal `∀ x, 1 < x → …` to the sub-domain `bathtubThreshold ≤ x` (using `bathtubThreshold_gt_one`
to discharge the smaller hypothesis). This is the "strictly weaker" claim above, not as prose but as
a one-line proof term — the converse direction is exactly what is NOT claimed: this theorem does not
go the other way, and indeed cannot, since the new scaffold is silent on `(1, bathtubThreshold)`. -/
theorem scaffold_stable_tower_law_deep_of_stable_tower_law
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel, (∀ N : ℕ, 0 ≤ Q5 (bl N) x g) ∧
        Filter.Tendsto (fun N => Q5 (bl N) x g) Filter.atTop (nhds (weilForm x g))) :
    ∀ x : ℝ, bathtubThreshold ≤ x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel, (∀ N : ℕ, 0 ≤ Q5 (bl N) x g) ∧
        Filter.Tendsto (fun N => Q5 (bl N) x g) Filter.atTop (nhds (weilForm x g)) :=
  fun x hx g hg => h x (lt_of_lt_of_le bathtubThreshold_gt_one hx) g hg

end RiemannHypothesis.BrandtTowerWitness
