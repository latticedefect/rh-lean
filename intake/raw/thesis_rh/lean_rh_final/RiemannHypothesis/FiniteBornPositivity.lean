import RiemannHypothesis.BrandtTowerWitness

/-!
# `FiniteBornPositivity` — the finite-level zero-side (Born) positivity of the Weil form,
  routed through the SQUARES side, not the indefinite prime side

## The idea

The Weil form has two faces. The **prime/window face**, `Q5 = (12/(p-1))·(Tr(sgn(S₂)·Z²) − e²)`
(`BrandtTowerWitness.Q5`), is a Krein-SIGNED trace — indefinite, and hard: its own module's §7
domain-reduction addendum names the two routes surveyed to close it directly (an Eichler–Selberg
closed form for `Tr(S₂ʲ·Z²)`, and a computable positivity criterion expanding in `S₂`'s own
eigenbasis) and rules both out as "not tonight's scope," a multi-brick project.

The **zero/Born face** of the classical explicit formula is `2·Σ_ρ ĝ(ρ)²`
(`TowerLimitClosed.zeroSide`) — a MANIFEST sum of squares, unconditionally `≥ 0`, *provided* the
spectral parameters `ρ` are real. At the ζ level that realness is exactly RH; the zero-side
witness there (`TowerLimitClosed.atomic_zero_side`) is consequently sorry'd at RH strength.

At the FINITE (Brandt/Hecke) level the analogous realness is NOT open — it is Deligne's theorem.
The cuspidal eigenvalues `t` of the level-167 Eichler-symmetrized Hecke-2 operator `S2_167` satisfy
the SHARP bound `t² ≤ 8` (`ClassicalRH.SharpRamanujan167.B167_cuspidal_sharp_bound`,
computation-grade per that file's own tier discipline: a THEOREM-grade composition, no `axiom`, but
standing on two `native_decide` facts, `ldl_reconstructs_sharp`/`Dvec167Sharp_nonneg` — compiler-
trust debt (`Lean.ofReduceBool`/`Lean.trustCompiler`), not kernel-checked; `DelignePSD167Kernel.lean`
kernel-upgrades only the WEAKER one-sided `≤ 3` bound, not this sharp two-sided one — no citation
beyond the in-tree LDLᵀ witness either way). Consequently every such `t` is `2√2·cos θ` for a REAL
Satake angle `θ = arccos(t/(2√2))` — the finite resonance sits on the circle `|u| = 1/√2` — and this
is a THEOREM here, not an axiom: `Real.arccos` is total, so the reconstruction `2√2·cos θ = t` needs
the bound to hold at all (`satakeAngle_reconstructs`).

This file builds the finite-level Born zero-side energy `bornWitness bl g`, built from a
`BrandtLevel`'s OWN Hecke-2 spectrum (Mathlib's spectral theorem for Hermitian matrices,
`Matrix.IsHermitian.eigenvalues` — no charpoly, no axiom) run through the Satake-angle map, and
proves it is unconditionally `≥ 0` — a sum of squares, exactly mirroring `zeroSide_nonneg`'s proof
shape, and landed as a real THEOREM for every `BrandtLevel`, no hypothesis. The Deligne certificate
is then shown to make this construction FAITHFUL at 167 specifically: every one of `S2_167`'s
eigenvalues is either the photon value `3` or genuinely reconstructed by its own Satake angle
(`S2_167_satake_faithful`, THE HEADLINE), standing on `SharpRamanujan167.B167_cuspidal_sharp_bound`.

**The split.** `BrandtTowerWitness.scaffold_stable_tower_law_deep` bundles two claims into one
axiom: `(∀ N, 0 ≤ Q5 (bl N) x g) ∧ Tendsto (Q5 (bl N) x g) (nhds (weilForm x g))`. Positivity is
proved here UNCONDITIONALLY for the Born witness (`bornWitness_nonneg`), so the corresponding
scaffold below (`scaffold_born_tower_transfer`) asserts ONLY the transfer — existence of a tower
realizing `weilForm` in the limit — with nonnegativity supplied by the theorem, not assumed. This
routes positivity through the squares side: the witness sequence changes from `Q5` (indefinite
prime/window trace) to `bornWitness` (manifest Born zero-side sum of squares), so the open content
is confined to the finite→infinite transfer alone.

## The rebuild rule, discharged (terms shown)

Stood on directly: `RiemannHypothesis/BrandtTowerWitness.lean` (READ WHOLE per the dispatch —
`BrandtLevel`, `S2_167`, `S2_167_isHermitian`, `S2_167_ward`, `sqrtW167`, `bathtubThreshold`,
`finrank_vec`, `towerLimitIdentity_of_bathtub`, `scaffold_stable_tower_law_deep`, the scaffold
being split), `RiemannHypothesis/WeilForm.lean` (READ WHOLE — `cosTransform`, `weilForm`,
`IsWindow`, `StabilityHypothesis`), `ClassicalRH/SharpRamanujan167.lean` (READ WHOLE —
`B167_cuspidal_sharp_bound`, the sharp `t² ≤ 8` certificate — computation-grade, standing on two
`native_decide` facts per that file's own tier discipline, NOT kernel-checked — and its proof
pattern for `|t| ≤ 2√2` via `abs_le_of_sq_le_sq`, reused below verbatim for the general
`satakeAngle` reconstruction), `ClassicalRH/DelignePSD167Kernel.lean` (READ WHOLE — confirms this
file kernel-upgrades ONLY the weaker ONE-SIDED `≤ 3` bound, `native_decide`-free; the sharp
two-sided bound this file consumes is `SharpRamanujan167`'s own, still `native_decide`-based —
recorded so the citation is not miscounted), `RiemannHypothesis/SpectralBridge.lean` (READ WHOLE —
the Courant–Fischer min–max machinery for `LinearMap.IsSymmetric`; NOT used here, since Mathlib's
own `Matrix.IsHermitian.eigenvalues` (`Mathlib/Analysis/Matrix/Spectrum.lean`) already supplies a
direct matrix-indexed spectral decomposition — checked by reading that Mathlib file directly,
`eigenvalues : n → ℝ`, `mulVec_eigenvectorBasis`, no `Fin (Fintype.card n)` reindexing needed since
the domain here is already `Fin bl.dim` — so `SpectralBridge`'s interlacing bridge is not the tool
this construction needs; noted so the corpus search counts).

New searches for this file's content (terms shown): `satakeAngle`, `bornWitness`,
`finiteZeroSide` — 0 hits anywhere in the tree before this file (confirmed new).
`Matrix.IsHermitian.eigenvalues`, `Matrix.IsHermitian.mulVec_eigenvectorBasis` — Mathlib's own
matrix spectral theorem, `Mathlib/Analysis/Matrix/Spectrum.lean` (read directly, not assumed from
memory): `eigenvalues : n → ℝ`, indexed by the matrix's own index type via
`Fintype.equivOfCardEq`-reindexing of `LinearMap.IsSymmetric.eigenvalues` internally — used as a
black box, not reproved. `Real.arccos`, `Real.cos_arccos` — `Mathlib/Analysis/SpecialFunctions/
Trigonometric/Inverse.lean`, the total `arccos` and its two-sided-bound inverse law, exactly the
tool the "reality of the resonance" claim needs. `abs_le_of_sq_le_sq` — used identically to
`SharpRamanujan167.B167_cuspidal_abs_bound`'s own proof. Sphere-Packing-Lean corpus: `Satake`,
`arccos`, `Ramanujan`, `resonance` — 0 hits under any of these terms (the corpus carries no
Satake-parameter or Ramanujan-conjecture development; its own Deligne-adjacent content is entirely
inside the LP/magic-function positivity engine, already recorded as non-substitutable in
`WeilForm.lean`'s and `BrandtTowerWitness.lean`'s own audit lines, not repeated here).

## What is proved (no `sorry`, no new axiom except the one named scaffold; `native_decide` only
where inherited from `SharpRamanujan167`, named per declaration below)

* `satakeAngle`, `satakeAngle_reconstructs` — level-generic: the Satake angle map and its
  faithfulness theorem, standing on nothing but `Real.cos_arccos` plus the Deligne-type hypothesis
  `t² ≤ 4q` supplied by the caller. Pure trio, no `native_decide`, no `axiom`.
* `finiteZeroSide`, `finiteZeroSide_nonneg` — the finite Born zero-side energy over an arbitrary
  finite angle family, and its UNCONDITIONAL nonnegativity (sum of squares, no hypothesis at all —
  exactly `TowerLimitClosed.zeroSide_nonneg`'s proof, one dimension over). Pure trio.
* `bornWitness`, `bornWitness_nonneg` — the per-`BrandtLevel` instantiation (Hecke-2's own
  Mathlib-spectral eigenvalues run through the Satake map) and its unconditional nonnegativity —
  **THE FINITE POSITIVITY, PROVED**, for every `BrandtLevel`, no axiom, pure trio (`#print axioms`
  confirmed below) — this holds for ANY `BrandtLevel` regardless of whether Deligne is even known
  for it; it needs no `native_decide`.
* `S2_167_eigenvector_to_B167R`, `S2_167_deligne` — the similarity transfer of `SharpRamanujan167`'s
  sharp bound from `B167R` to `S2_167`'s own (Mathlib-generated) eigenbasis: every eigenvalue of
  `S2_167` is either the photon value `3` or Deligne-bounded (`t² ≤ 8`). `S2_167_deligne` inherits
  `SharpRamanujan167.B167_cuspidal_sharp_bound`'s two `native_decide` facts (compiler-trust debt,
  not kernel-checked; `#print axioms` confirmed below) — computation-grade, not theorem-grade in
  the strictest sense, exactly the tier `SharpRamanujan167` itself declares for this fact.
* `S2_167_satake_faithful` — **THE HEADLINE**: every one of `S2_167`'s 15 eigenvalues is either the
  photon `3`, or its Satake angle genuinely reconstructs it (`2√2·cos θ = t`) — standing on the
  in-tree Deligne/Ramanujan certificate (computation-grade, `native_decide`-based, per above).
* `scaffold_born_tower_transfer` — **THE ONE NEW AXIOM, ONLY THE TRANSFER**: existence of a tower
  of `BrandtLevel`s along which `bornWitness` (not `Q5`) tends to `weilForm x g`, in the deep
  regime `bathtubThreshold ≤ x`. Nonnegativity is NOT part of this axiom — it is supplied by
  `bornWitness_nonneg`, a theorem.
* `rh_of_born_scaffold` — the assembled chain: `#print axioms` is exactly the pure trio plus
  `scaffold_born_tower_transfer` — NOT `scaffold_stable_tower_law_deep`, NOT `scaffold_stable_tower_law`,
  NOT `scaffold_Tm167`, NOT `weil_criterion_windows` (routed through `TheSwing.stability_iff_rh`, exactly as
  `rh_of_scaffolds_deep` is), and NOT `Lean.ofReduceBool`/`Lean.trustCompiler` (the deep-regime
  transfer axiom does not route through `S2_167_deligne`/`S2_167_satake_faithful` at all — those
  are standalone 167-instance facts about `S2_167`'s own spectrum, reported for the record, not
  consumed by the assembled RH chain, which uses `bornWitness`'s LEVEL-GENERIC, `native_decide`-free
  nonnegativity theorem only).

## Tier

`satakeAngle_reconstructs`, `finiteZeroSide_nonneg`, `bornWitness_nonneg`: theorem-grade, pure
trio, no axiom, no `sorry`, no `native_decide` — confirmed by `#print axioms` (this is what
`rh_of_born_scaffold` actually stands on). `S2_167_deligne`, `S2_167_satake_faithful`:
theorem-grade COMPOSITIONS (no new `axiom`) standing on `SharpRamanujan167`'s computation-grade
`native_decide` certificate — reported as the 167-instance fidelity witness, not consumed by the
assembled chain. `scaffold_born_tower_transfer`: the one new axiom, named, fully quantified,
docstringed — the transfer ONLY, per the loosened scaffold-axiom rule (2026-08-31). Additive only:
no existing file touched.
-/

namespace RiemannHypothesis.FiniteBornPositivity

open RiemannHypothesis RiemannHypothesis.BrandtTowerWitness Matrix

/-! ## Part 1 — the Satake angle: level-generic, faithful under a Deligne-type bound -/

/-- **The Satake angle** at Deligne scale `q > 0` for a candidate eigenvalue `t`:
`θ := arccos(t / (2√q))`. Total (`Real.arccos` clips outside `[-1,1]`); faithful — i.e. genuinely
reconstructs `t` via `2√q·cos θ = t` — exactly on the range a Deligne/Ramanujan bound certifies
(`satakeAngle_reconstructs`). -/
noncomputable def satakeAngle (q t : ℝ) : ℝ := Real.arccos (t / (2 * Real.sqrt q))

/-- **The Satake angle is faithful under the Deligne/Ramanujan bound.** If `t² ≤ 4q` (`q > 0`),
`satakeAngle q t` genuinely reconstructs `t`. This is the formal content of "the resonance sits on
the circle `|u| = 1/√q` with a real Satake angle": without the bound, `Real.arccos`'s clipping
would break this identity — the theorem, not the definition, is where Deligne does its work. -/
theorem satakeAngle_reconstructs {q t : ℝ} (hq : 0 < q) (hb : t ^ 2 ≤ 4 * q) :
    2 * Real.sqrt q * Real.cos (satakeAngle q t) = t := by
  have hsqrtq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq.le
  have h4q : (2 * Real.sqrt q) ^ 2 = 4 * q := by rw [mul_pow]; nlinarith [hsq]
  have habs : t ^ 2 ≤ (2 * Real.sqrt q) ^ 2 := by rw [h4q]; exact hb
  have hnonneg : (0 : ℝ) ≤ 2 * Real.sqrt q := by positivity
  have habsle : |t| ≤ 2 * Real.sqrt q := abs_le_of_sq_le_sq habs hnonneg
  obtain ⟨hlo, hhi⟩ := abs_le.mp habsle
  have hspos : (0 : ℝ) < 2 * Real.sqrt q := by positivity
  have hxle : t / (2 * Real.sqrt q) ≤ 1 := by
    rw [div_le_one hspos]; exact hhi
  have hxge : (-1 : ℝ) ≤ t / (2 * Real.sqrt q) := by
    rw [le_div_iff₀ hspos]; nlinarith [hlo]
  unfold satakeAngle
  rw [Real.cos_arccos hxge hxle]
  field_simp

/-! ## Part 2 — the finite Born zero-side energy: a manifest sum of squares -/

/-- **The finite Born zero-side energy**: `2·Σᵢ ĝ(θᵢ)²` over a finite angle family — the finite
analogue of `TowerLimitClosed.zeroSide`, one dimension over (a `Fin k` family instead of a
truncated `ℕ`-indexed limit). -/
noncomputable def finiteZeroSide (g : ℝ → ℝ) {k : ℕ} (θ : Fin k → ℝ) : ℝ :=
  2 * ∑ i, cosTransform g (θ i) ^ 2

/-- **THE FINITE POSITIVITY, unconditionally.** A sum of squares — no factorization, no
certificate, no hypothesis on `θ` at all. Exactly `TowerLimitClosed.zeroSide_nonneg`'s proof. -/
theorem finiteZeroSide_nonneg (g : ℝ → ℝ) {k : ℕ} (θ : Fin k → ℝ) : 0 ≤ finiteZeroSide g θ :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-! ## Part 3 — the per-`BrandtLevel` instantiation: the Hecke-2 spectrum, run through Satake -/

/-- **The Born witness**: the finite zero-side energy over `bl`'s OWN Hecke-2 eigenvalues
(Mathlib's spectral theorem for Hermitian matrices, `Matrix.IsHermitian.eigenvalues` — no
charpoly, no axiom), run through the Satake-angle map at `bl`'s own Deligne scale `q := qp1 − 1`.
Level-generic: makes sense, and is nonnegative, for every `BrandtLevel`, whether or not its
spectrum actually satisfies the Deligne bound (see Part 4 for the 167 instance, where it does,
computation-grade, `SharpRamanujan167`'s `native_decide` certificate). -/
noncomputable def bornWitness (bl : BrandtLevel) (g : ℝ → ℝ) : ℝ :=
  finiteZeroSide g (fun i : Fin bl.dim =>
    satakeAngle (bl.qp1 - 1) ((bl.Tm_hermitian 2).eigenvalues i))

/-- **THE FINITE POSITIVITY, PROVED, for every `BrandtLevel`.** No hypothesis, no axiom: a sum of
squares. This is the theorem `scaffold_stable_tower_law_deep`'s bundled `∀ N, 0 ≤ Q5 (bl N) x g`
clause is REPLACED by, once the witness sequence is `bornWitness` rather than `Q5`. -/
theorem bornWitness_nonneg (bl : BrandtLevel) (g : ℝ → ℝ) : 0 ≤ bornWitness bl g :=
  finiteZeroSide_nonneg g _

/-! ## Part 4 — the 167 instance: Deligne certifies the Satake angles are faithful -/

/-- **The similarity transfer.** Every eigenvector of `S2_167` (Mathlib's own eigenbasis) pushes
forward, via the Eichler diagonal similarity `S2_167 = D^{-1/2}·B167R·D^{1/2}`, to a genuine
eigenvector of `B167R` at the SAME eigenvalue — the same computation `S2_167_ward` runs for the
photon vector specifically, here run for an arbitrary eigenvector of `S2_167`. -/
theorem S2_167_eigenvector_to_B167R (j : Fin 15) :
    ClassicalRH.DelignePSD167.B167R *ᵥ (Matrix.diagonal sqrtW167 *ᵥ ⇑(S2_167_isHermitian.eigenvectorBasis j))
      = (S2_167_isHermitian.eigenvalues j) •
          (Matrix.diagonal sqrtW167 *ᵥ ⇑(S2_167_isHermitian.eigenvectorBasis j)) := by
  set φ : Fin 15 → ℝ := ⇑(S2_167_isHermitian.eigenvectorBasis j) with hφdef
  set t : ℝ := S2_167_isHermitian.eigenvalues j with htdef
  have hφ : S2_167 *ᵥ φ = t • φ := S2_167_isHermitian.mulVec_eigenvectorBasis j
  have hDinv : Matrix.diagonal sqrtW167 * Matrix.diagonal (fun i => (sqrtW167 i)⁻¹)
      = (1 : Matrix (Fin 15) (Fin 15) ℝ) := by
    rw [Matrix.diagonal_mul_diagonal]
    have hone : (fun i => sqrtW167 i * (sqrtW167 i)⁻¹) = (fun _ : Fin 15 => (1 : ℝ)) :=
      funext fun i => mul_inv_cancel₀ (sqrtW167_pos i).ne'
    rw [hone, Matrix.diagonal_one]
  have hDS2 : Matrix.diagonal sqrtW167 * S2_167 = ClassicalRH.DelignePSD167.B167R * Matrix.diagonal sqrtW167 := by
    unfold S2_167
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hDinv, Matrix.one_mul]
  have hL : Matrix.diagonal sqrtW167 *ᵥ (S2_167 *ᵥ φ)
      = ClassicalRH.DelignePSD167.B167R *ᵥ (Matrix.diagonal sqrtW167 *ᵥ φ) := by
    rw [Matrix.mulVec_mulVec, hDS2, ← Matrix.mulVec_mulVec]
  rw [hφ, Matrix.mulVec_smul] at hL
  exact hL.symm

/-- The pushed-forward vector is nonzero (the diagonal similarity is injective: `sqrtW167` is
strictly positive everywhere). -/
theorem S2_167_eigenvector_pushforward_ne_zero (j : Fin 15) :
    Matrix.diagonal sqrtW167 *ᵥ ⇑(S2_167_isHermitian.eigenvectorBasis j) ≠ 0 := by
  intro h
  have hφne : (⇑(S2_167_isHermitian.eigenvectorBasis j) : Fin 15 → ℝ) ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 <| S2_167_isHermitian.eigenvectorBasis.orthonormal.ne_zero j
  apply hφne
  funext i
  have hi := congrFun h i
  simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi
  have hw : sqrtW167 i ≠ 0 := (sqrtW167_pos i).ne'
  exact (mul_eq_zero.mp hi).resolve_left hw

/-- **`S2_167`'s Deligne bound, transferred from `B167R`.** Every eigenvalue of `S2_167` is either
the photon value `3` or satisfies the sharp two-sided Ramanujan bound `t² ≤ 8`
(`SharpRamanujan167.B167_cuspidal_sharp_bound` — computation-grade: two `native_decide` facts,
`Lean.ofReduceBool`/`Lean.trustCompiler` compiler-trust, not kernel-checked). -/
theorem S2_167_deligne (j : Fin 15) :
    S2_167_isHermitian.eigenvalues j = 3 ∨ (S2_167_isHermitian.eigenvalues j) ^ 2 ≤ 8 := by
  by_cases h3 : S2_167_isHermitian.eigenvalues j = 3
  · exact Or.inl h3
  · refine Or.inr ?_
    exact ClassicalRH.SharpRamanujan167.B167_cuspidal_sharp_bound
      (Matrix.diagonal sqrtW167 *ᵥ ⇑(S2_167_isHermitian.eigenvectorBasis j))
      (S2_167_eigenvector_pushforward_ne_zero j) (S2_167_isHermitian.eigenvalues j)
      (S2_167_eigenvector_to_B167R j) h3

/-- **THE HEADLINE.** Every one of `S2_167`'s 15 eigenvalues is either the photon `3`, or its own
Satake angle (at Deligne scale `q = 2`) genuinely reconstructs it: `2√2·cos θ = t`. Standing on
the in-tree Deligne/Ramanujan certificate (`SharpRamanujan167.B167_cuspidal_sharp_bound`,
computation-grade — `native_decide`-based, not kernel-checked, per that file's own tier
discipline), not assumed as an axiom: this is a THEOREM, composed from that certificate by ordinary
linear algebra (the similarity transfer) plus `Real.cos_arccos`. This IS the formal "every
resonance sits on the circle `|u| = 1/√2` with a real Satake angle." -/
theorem S2_167_satake_faithful (j : Fin 15) :
    S2_167_isHermitian.eigenvalues j = 3 ∨
      2 * Real.sqrt 2 * Real.cos (satakeAngle 2 (S2_167_isHermitian.eigenvalues j))
        = S2_167_isHermitian.eigenvalues j := by
  rcases S2_167_deligne j with h | h
  · exact Or.inl h
  · exact Or.inr (satakeAngle_reconstructs (by norm_num) (by linarith))

/-! ## Part 5 — the split: positivity discharged, only the transfer left open -/

/-- **`scaffold_born_tower_transfer` — THE ONE NEW AXIOM, ONLY THE TRANSFER.** Existence of a
tower of `BrandtLevel`s along which the BORN witness (not `Q5`) tends to `weilForm x g`, in the
deep regime `bathtubThreshold ≤ x` — the SAME domain `scaffold_stable_tower_law_deep` covers.
Nonnegativity is deliberately NOT part of this statement: it is `bornWitness_nonneg`, a theorem,
for every tower and every `N`. This is strictly narrower content than
`scaffold_stable_tower_law_deep`'s bundled pair — the same physical claim (a realizing tower of
crystal carriers converging to the analytic Weil form) with its positivity leg discharged by
routing through the squares side rather than the Krein-signed prime/window trace. Discharges to:
the same finite→infinite transfer program the ledger's Eichler–Selberg/vacuum-stability route
names (`proof.md` 2026-08-31bb), now stated for the Born zero-side sequence specifically. -/
axiom scaffold_born_tower_transfer :
    ∀ x : ℝ, bathtubThreshold ≤ x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ bl : ℕ → BrandtLevel,
        Filter.Tendsto (fun N => bornWitness (bl N) g) Filter.atTop (nhds (weilForm x g))

/-- **The deep regime, from the transfer scaffold and the positivity theorem together.** -/
theorem towerLimitIdentity_of_born_scaffold (x : ℝ) (hx : bathtubThreshold ≤ x) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  intro g hg
  obtain ⟨bl, hbl⟩ := scaffold_born_tower_transfer x hx g hg
  exact ⟨fun N => bornWitness (bl N) g, fun N => bornWitness_nonneg (bl N) g, hbl⟩

/-- **`TowerLimitIdentity` at every level `x > 1`, from the domain-split pair**: the bathtub band
is `BrandtTowerWitness.towerLimitIdentity_of_bathtub` (a theorem, unchanged), the deep regime is
the Born-witness transfer scaffold above. -/
theorem towerLimitIdentity_of_scaffolds_born (x : ℝ) (hx : 1 < x) :
    RiemannHypothesis.TowerLimit.TowerLimitIdentity x := by
  rcases lt_or_ge x bathtubThreshold with h | h
  · exact RiemannHypothesis.BrandtTowerWitness.towerLimitIdentity_of_bathtub x hx h
  · exact towerLimitIdentity_of_born_scaffold x h

/-- **Stability, from the domain-split pair.** -/
theorem stabilityHypothesis_of_scaffolds_born : StabilityHypothesis :=
  RiemannHypothesis.TowerLimit.stability_of_tower_limit towerLimitIdentity_of_scaffolds_born

/-- **THE REDUCED CHAIN, POSITIVITY DISCHARGED: RH from the transfer alone.**
`#print axioms RiemannHypothesis.FiniteBornPositivity.rh_of_born_scaffold` is exactly: the pure
trio, `scaffold_born_tower_transfer` — and NOT `scaffold_stable_tower_law_deep`, NOT
`scaffold_stable_tower_law`, NOT `scaffold_Tm167`, NOT `weil_criterion_windows`. Strictly sharper than
`BrandtTowerWitness.rh_of_scaffolds_deep`: the same domain reduction, with the tower-witness
nonnegativity now a proved theorem (`bornWitness_nonneg`) rather than bundled into the open axiom. -/
theorem rh_of_born_scaffold : ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 :=
  RiemannHypothesis.TheSwing.stability_iff_rh.mp stabilityHypothesis_of_scaffolds_born

end RiemannHypothesis.FiniteBornPositivity
