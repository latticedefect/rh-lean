/-
# TowerLimitClosed — the tower limit's exact price, its level reduction,
  and the concrete four-legged witness

The one target of the artifact is
`∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x`
(`Closed.tower_limit_identity_2026`, the single remaining project axiom
after the knife and the criterion were discharged, ledger 2026-08-30
"THE WIRING SEALED"). This module is the honest attack on it: what is
unconditionally TRUE about the target, what it COSTS exactly, and the
sharpest concrete shape the one open statement can be put in.

## What is proved here (all pure trio, no citation, no axiom)

1. **The exact price** (`towerLimitIdentity_iff`, `towerLimit_iff_stability`,
   `fourLegsHypothesis_iff_stability`). The tower-limit Prop is
   LOGICALLY EQUIVALENT to pointwise nonnegativity of the Weil form:
   a constant sequence is a legal witness, so
   `TowerLimitIdentity x ↔ ∀ g, IsWindow x g → 0 ≤ weilForm x g`.
   Consequently the axiom `tower_limit_identity_2026` and the axiom
   `stability_theorem_2026` are the SAME assumption, and
   `FourLegsHypothesis` is that same assumption again. The
   identity-coordinates dressing buys structure, not strength — an
   audit fact, recorded as a theorem so it cannot be mis-stated. It
   also fixes the standard by which any future witness must be judged:
   a witness is worth something only through HOW its `Q` is built, never
   through the existence of some `Q`.

2. **The level reduction** (`weilForm_eq_of_le`,
   `towerLimitIdentity_of_le`, `towerLimitIdentity_of_cofinal`,
   `towerLimitIdentity_of_natLevels`) — NEW, unconditional, and the
   module's real mathematical content. A level-`x` window is a level-`y`
   window for every `y ≥ x`, and the truncated Weil form does not move:
   the extra comb teeth `x < n ≤ y` are killed by the window's own
   support (`autocorr_eq_zero_of_window`). Hence the identity at ONE
   level `y` gives it at every level below, and the identity along ANY
   unbounded set of levels gives it everywhere. In particular INTEGER
   levels suffice (`towerLimitIdentity_of_natLevels`,
   `stability_of_natLevels`): a witness family indexed by the crystal's
   own levels — primes, or `n + 2` — is enough, and the "for all real
   `x > 1`" quantifier of the target is free bookkeeping.

3. **The witness factory** (`fourLegsOfSeq`, `fourLegsHypothesis_of_seq`).
   Given ONE nonnegative sequence converging to `weilForm x g`, all four
   legs of `FourLegs x g` are constructed: `eisLeg` is the constant
   `−2·primeComb x g` (its `Tendsto` is `tendsto_const_nhds`), `ellLeg`
   is identically `0`, `idLeg := Q + 2·primeComb x g`, and then `weld`
   is `ring` and `plancherel` is limit algebra. So three of the four
   legs carry NO content: the four-legged decomposition is one leg in
   four coordinates. Stated as a theorem for the same reason as (1).

4. **The concrete witness** (`zeroSide`, `atomicFourLegs`,
   `AtomicZeroSide`, and the chain `AtomicZeroSide → FourLegsHypothesis →
   StabilityHypothesis → RiemannHypothesis`, every implication pure
   trio). `zeroSide g γ k = 2·Σ_{i<k} ĝ(γ i)²` — nonnegativity is FREE (a
   sum of squares, no factorization, no certificate), so the entire open
   content is moved off the inequality and onto a CONVERGENCE IDENTITY,
   which is what the ledger has demanded of this joint since 2026-07-11
   ("trace-formula BOOKKEEPING — an identity, not a Littlewood-class
   inequality"). `atomicFourLegs` is the named `FourLegs` instance with
   ALL FOUR FIELDS DISCHARGED — `Q` the zero side, `eisLeg` the constant
   `−2·primeComb x g`, `ellLeg ≡ 0`, `idLeg = Q + 2·primeComb x g` — and
   the four `rfl` equations `atomicFourLegs_Q/idLeg/eisLeg/ellLeg` pin
   those coordinates in the kernel, so the claim about what the witness
   IS is machine-checked, not prose.

## The one remaining sorry, and its honest price

`atomic_zero_side : AtomicZeroSide` is the module's single scoped sorry:

  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    ∃ γ : ℕ → ℝ, (∀ i, IsNontrivialZero (1/2 + (γ i : ℂ) * Complex.I)) ∧
      Tendsto (fun k => 2 * ∑ i ∈ Finset.range k, cosTransform g (γ i) ^ 2)
        atTop (nhds (weilForm x g))

This is receipt 173's ATOMIC IDENTITY verbatim (`W = 2 Σ_γ ĝ(γ)ĝ(γ)ᵀ at
machine zero, weights = 2 blind`) with the ordinates bound to genuine
zeros of `riemannZeta` on the critical line. Its classical content is
Weil's/Guinand's explicit formula (unconditional) together with the
statement that the zeros it sums over lie on the line.

**Honest tier, stated so it cannot be laundered:** this sorry is NOT
weaker than the axiom it replaces. It implies `StabilityHypothesis`
(the chain below) and it is implied by [explicit formula + RH], so it
sits at RH strength, like every complete witness must by (1). Its value
is entirely structural and is exactly three things: the nonnegativity
leg is DISCHARGED rather than assumed; the sequence is NAMED rather than
existentially quantified; and the statement is one the project has
MEASURED (173), so it is falsifiable by instrument, which
`tower_limit_identity_2026` is not. No claim of progress beyond that is
made here.

## Routes not walked (the ledger's dead ends, respected)

Family-eigenvalue-square witnesses (225's measured size obstruction and
the 2026-08-30 family-constant `μ_f` argument), mean-subtracted variance
designs, and any `c = T·g` linear-square factorization (circular by
`TᵀS̃T = W ⟺ W ⪰ 0`, hand-proved 2026-08-31) are not attempted. Nothing
in this file constructs a `Q` from a quadratic form in `g`; `zeroSide`
is built from the SPECTRUM (values of `ĝ` at zero ordinates), which is
the re-coordinatization the 2026-08-31 obstruction entry named as the
one that survives.

## Provenance and audit

Provenance: `RiemannHypothesis/TowerLimit.lean` (the target Prop and
`stability_of_tower_limit`), `RiemannHypothesis/FourLegs.lean` (the
`FourLegs` structure and `towerLimit_of_fourLegs`),
`RiemannHypothesis/WeilForm.lean` (`weilForm`, `IsWindow`,
`autocorr_eq_zero_of_window`, `StabilityHypothesis`),
`RiemannHypothesis/CriterionClosed.lean`
(`weil_criterion_windows_proved`, pure trio). Statements are
meaning-fixed by the ledger (Authority Rule); this module is additive —
no landed statement is touched, no existing file edited.

Rebuild-rule audit (2026-08-30, terms shown): the vendored
Sphere-Packing-Lean corpus was searched for `explicit formula`,
`weil_criterion` / `WeilCriterion` / `explicitFormula`, `spectral
measure`, `weak convergence`, `zero-counting` / `zeroCounting`,
`autocorrelation` / `autocorr`, `PoissonSummation` / `poisson_summation`,
`CohnElkies`, `LinearProgramming`, `riemannZeta`. The corpus's
`explicit formula` hits are prose about closed forms for modular
quantities (`ModularForms/FG/Basic.lean:449`,
`Dim8/MagicFunction/a/SpecialValues.lean:113`), not Weil's explicit
formula; there is NO spectral-measure, weak-convergence, or
zero-counting development in it; its positivity engine is the
Cohn–Elkies LP bound (`SpherePacking/CohnElkies/*`), the structurally
parallel but non-substitutable analogue already recorded in
`WeilForm.lean`'s audit line. The one corpus reduction this file's
limit step stands on is the `ge_of_tendsto` idiom for
"a limit of nonnegatives is nonnegative", used in the corpus at
`SpherePacking/ModularForms/FG/Inequalities.lean:604` and supplied by
Mathlib (`ge_of_tendsto`, `tendsto_const_nhds`, `Filter.Tendsto.add`,
`Finset.sum_subset`, `Nat.lt_floor_add_one`, `Real.log_lt_log`); the
level reduction stands on `Finset.sum_subset` plus the in-tree
`autocorr_eq_zero_of_window`. The vendored `PrimeNumberTheoremAnd`
carries a sorry-free zero-free region (`ZetaBounds.ZetaZeroFree`),
noted here as an asset for the phase-measure lane (2026-08-31, receipt
226) but NOT consumed by this file, which cites nothing.
-/
import RiemannHypothesis.FourLegs
import RiemannHypothesis.CriterionClosed

namespace RiemannHypothesis.TowerLimitClosed

open Filter Topology

/-! ## 1. The exact price of the target -/

/-- One direction of the price: a tower-limit witness at level `x` forces the
Weil form nonnegative there — a pointwise limit of nonnegatives is
nonnegative (`TowerLimit.stability_of_tower_limit`, per level). -/
theorem nonneg_of_towerLimitIdentity {x : ℝ} (h : TowerLimit.TowerLimitIdentity x)
    (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilForm x g := by
  obtain ⟨Q, hQ0, hQ⟩ := h g hg
  exact ge_of_tendsto hQ (Filter.Eventually.of_forall hQ0)

/-- The other direction: nonnegativity is itself a tower-limit witness — the
CONSTANT sequence. Nothing about a limit of certified values is needed. -/
theorem towerLimitIdentity_of_nonneg {x : ℝ}
    (h : ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g) :
    TowerLimit.TowerLimitIdentity x :=
  fun g hg => ⟨fun _ => weilForm x g, fun _ => h g hg, tendsto_const_nhds⟩

/-- **THE PRICE, per level.** The tower-limit identity at `x` is exactly
pointwise nonnegativity of the Weil form at `x`. The "limit of certified
nonnegatives" dressing carries no strength of its own: any witness earns its
keep only through HOW its `Q` is built. -/
theorem towerLimitIdentity_iff (x : ℝ) :
    TowerLimit.TowerLimitIdentity x ↔ ∀ g : ℝ → ℝ, IsWindow x g → 0 ≤ weilForm x g :=
  ⟨fun h => nonneg_of_towerLimitIdentity h, towerLimitIdentity_of_nonneg⟩

/-- **THE PRICE, globally.** The artifact's one remaining axiom
(`tower_limit_identity_2026`) and the artifact's older citation
(`stability_theorem_2026`) are the SAME assumption, character for
character in strength. -/
theorem towerLimit_iff_stability :
    (∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x) ↔ StabilityHypothesis := by
  constructor
  · exact TowerLimit.stability_of_tower_limit
  · exact fun h x hx => towerLimitIdentity_of_nonneg (h x hx)

/-! ## 2. The level reduction — the identity at cofinal levels suffices -/

/-- A window at level `x` is a window at every level `y ≥ x`: the support
condition only relaxes. -/
theorem isWindow_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) {g : ℝ → ℝ}
    (hg : IsWindow x g) : IsWindow y g := by
  refine ⟨hg.smooth, hg.even, fun w hw => hg.support w ?_⟩
  have := Real.log_le_log hx hxy
  linarith

/-- **The comb does not grow.** Raising the truncation level from `x` to
`y ≥ x` adds no prime teeth to a level-`x` window's comb: every new tooth
`n` has `log n > log x`, and the window's own support kills its
autocorrelation there (`autocorr_eq_zero_of_window`). -/
theorem primeComb_eq_of_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ}
    (hg : IsWindow x g) : primeComb y g = primeComb x g := by
  refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_le_floor hxy)) ?_).symm
  intro n hn hn'
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hlt : ⌊x⌋₊ < n := by
    by_contra hcon
    exact hn' (Finset.mem_Icc.mpr ⟨hn1, Nat.not_lt.mp hcon⟩)
  have hxn : x < (n : ℝ) := by
    have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h2 : ((⌊x⌋₊ : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  have hlogx : Real.log x < Real.log (n : ℝ) := Real.log_lt_log (by linarith) hxn
  have habs : Real.log x < |Real.log (n : ℝ)| := lt_of_lt_of_le hlogx (le_abs_self _)
  rw [autocorr_eq_zero_of_window x hx g hg _ habs, mul_zero]

/-- **Level independence of the truncated Weil form.** On a fixed level-`x`
window the form is the same at every level `y ≥ x` — the truncation `n ≤ x`
is exact, forced by the window, not by the level. -/
theorem weilForm_eq_of_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) {g : ℝ → ℝ}
    (hg : IsWindow x g) : weilForm y g = weilForm x g := by
  simp only [weilForm, primeComb_eq_of_le hx hxy hg]

/-- **The identity descends.** The tower-limit identity at a level `y` gives it
at every level `x ≤ y`. -/
theorem towerLimitIdentity_of_le {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y)
    (h : TowerLimit.TowerLimitIdentity y) : TowerLimit.TowerLimitIdentity x := by
  intro g hg
  obtain ⟨Q, hQ0, hQ⟩ := h g (isWindow_mono (by linarith) hxy hg)
  exact ⟨Q, hQ0, by rwa [weilForm_eq_of_le hx hxy hg] at hQ⟩

/-- **THE LEVEL REDUCTION.** The identity along ANY unbounded set of levels
gives the identity at every level: the target's "for all real `x > 1`" is
bookkeeping, and a witness family may live at the crystal's own discrete
levels. -/
theorem towerLimitIdentity_of_cofinal
    (h : ∀ N : ℝ, ∃ y : ℝ, N ≤ y ∧ 1 < y ∧ TowerLimit.TowerLimitIdentity y) :
    ∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x := by
  intro x hx
  obtain ⟨y, hy, _, hid⟩ := h x
  exact towerLimitIdentity_of_le hx hy hid

/-- **Integer levels suffice.** The identity at the levels `n + 2`, `n : ℕ`,
gives it at every real level `x > 1`. -/
theorem towerLimitIdentity_of_natLevels
    (h : ∀ n : ℕ, TowerLimit.TowerLimitIdentity ((n : ℝ) + 2)) :
    ∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x := by
  refine towerLimitIdentity_of_cofinal fun N => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge N
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  exact ⟨(n : ℝ) + 2, by linarith, by linarith, h n⟩

/-- Stability from integer levels alone. -/
theorem stability_of_natLevels
    (h : ∀ n : ℕ, TowerLimit.TowerLimitIdentity ((n : ℝ) + 2)) :
    StabilityHypothesis :=
  TowerLimit.stability_of_tower_limit (towerLimitIdentity_of_natLevels h)

/-! ## 3. The witness factory — three of the four legs are free -/

/-- **The four legs from ONE sequence.** Given a nonnegative sequence `Q`
converging to `weilForm x g`, the whole `FourLegs x g` structure is
constructed: `eisLeg` is the constant `−2·primeComb x g`, `ellLeg` is
identically `0`, `idLeg := Q + 2·primeComb x g`, `weld` is `ring`, and
`plancherel` is limit algebra. The Eisenstein and elliptic legs are
`tendsto_const_nhds`. -/
noncomputable def fourLegsOfSeq (x : ℝ) (g : ℝ → ℝ) (Q : ℕ → ℝ)
    (hQ0 : ∀ k, 0 ≤ Q k)
    (hQ : Filter.Tendsto Q Filter.atTop (nhds (weilForm x g))) : FourLegs x g where
  Q := Q
  idLeg := fun k => Q k + 2 * primeComb x g
  eisLeg := fun _ => -(2 * primeComb x g)
  ellLeg := fun _ => 0
  nonneg := hQ0
  weld := by intro k; ring
  plancherel := by
    have h : Filter.Tendsto (fun k => Q k + 2 * primeComb x g) Filter.atTop
        (nhds (weilForm x g + 2 * primeComb x g)) := hQ.add tendsto_const_nhds
    have hval : weilForm x g + 2 * primeComb x g
        = 2 * poleMoment g ^ 2
          + (1 / Real.pi) * ∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ := by
      simp only [weilForm]; ring
    rwa [hval] at h
  eisenstein := tendsto_const_nhds
  elliptic := tendsto_const_nhds

/-- The four-legged hypothesis from a bare nonnegative approximating family. -/
theorem fourLegsHypothesis_of_seq
    (h : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
      ∃ Q : ℕ → ℝ, (∀ k, 0 ≤ Q k) ∧ Filter.Tendsto Q Filter.atTop (nhds (weilForm x g))) :
    FourLegsHypothesis := by
  intro x hx g hg
  obtain ⟨Q, hQ0, hQ⟩ := h x hx g hg
  exact ⟨fourLegsOfSeq x g Q hQ0 hQ⟩

/-- **THE PRICE OF THE FOUR LEGS.** `FourLegsHypothesis` is again exactly
`StabilityHypothesis`: the decomposition is one leg written in four
coordinates. (Forward: `stability_of_four_legs`. Backward: the constant
witness through the factory.) -/
theorem fourLegsHypothesis_iff_stability :
    FourLegsHypothesis ↔ StabilityHypothesis := by
  constructor
  · exact stability_of_four_legs
  · intro h
    exact fourLegsHypothesis_of_seq fun x hx g hg =>
      ⟨fun _ => weilForm x g, fun _ => h x hx g hg, tendsto_const_nhds⟩

/-! ## 4. The concrete witness — the zero side, nonnegative by construction -/

/-- **The zero side, truncated at `k` ordinates**:
`2·Σ_{i<k} ĝ(γ i)²`. Nonnegativity is free — a sum of squares, no
factorization and no certificate. -/
noncomputable def zeroSide (g : ℝ → ℝ) (γ : ℕ → ℝ) (k : ℕ) : ℝ :=
  2 * ∑ i ∈ Finset.range k, cosTransform g (γ i) ^ 2

/-- The zero side is nonnegative at every truncation: squares. -/
theorem zeroSide_nonneg (g : ℝ → ℝ) (γ : ℕ → ℝ) (k : ℕ) : 0 ≤ zeroSide g γ k :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The zero side increases with the truncation: the partial sums of a
nonnegative series. -/
theorem zeroSide_monotone (g : ℝ → ℝ) (γ : ℕ → ℝ) : Monotone (zeroSide g γ) := by
  intro j k hjk
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk)
    (fun i (_ : i ∈ Finset.range k) (_ : i ∉ Finset.range j) =>
      sq_nonneg (cosTransform g (γ i)))
  simp only [zeroSide]
  linarith

/-- `γ` is a sequence of **critical-line ordinates**: every `1/2 + iγ i` is a
nontrivial zero of `riemannZeta`. -/
def IsCriticalOrdinate (γ : ℕ → ℝ) : Prop :=
  ∀ i, IsNontrivialZero (1 / 2 + (γ i : ℂ) * Complex.I)

/-- **THE ATOMIC IDENTITY** (receipt 173, measured at machine zero;
classically = Weil–Guinand explicit formula together with the zeros summed
being on the line). At every level and on every window, the truncated Weil
form is the limit of the doubled squared window transform evaluated at
critical-line zero ordinates.

This is the module's single open statement. It is NOT weaker than the axiom
`tower_limit_identity_2026`: it implies `StabilityHypothesis` below, and it
follows from [explicit formula + RH], so it sits at RH strength — as every
complete witness must, by `towerLimitIdentity_iff`. What it buys is
structural: nonnegativity is discharged (`zeroSide_nonneg`), the sequence is
named rather than existentially quantified, and the statement is one the
project has MEASURED, hence falsifiable by instrument. -/
def AtomicZeroSide : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g →
    ∃ γ : ℕ → ℝ, IsCriticalOrdinate γ ∧
      Filter.Tendsto (zeroSide g γ) Filter.atTop (nhds (weilForm x g))

/-- The four legs from the atomic identity: `Q := zeroSide g γ`, nonnegative
by squares. -/
theorem fourLegsHypothesis_of_atomic (h : AtomicZeroSide) : FourLegsHypothesis :=
  fourLegsHypothesis_of_seq fun x hx g hg => by
    obtain ⟨γ, _, hlim⟩ := h x hx g hg
    exact ⟨zeroSide g γ, zeroSide_nonneg g γ, hlim⟩

/-- The tower-limit identity from the atomic identity. -/
theorem towerLimitIdentity_of_atomic (h : AtomicZeroSide) :
    ∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x :=
  tower_limit_identity_of_four_legs (fourLegsHypothesis_of_atomic h)

/-- Stability from the atomic identity. -/
theorem stability_of_atomic (h : AtomicZeroSide) : StabilityHypothesis :=
  stability_of_four_legs (fourLegsHypothesis_of_atomic h)

/-- **THE RIEMANN HYPOTHESIS from the atomic identity** — no axiom, no
citation in the implication: Weil's criterion is the in-tree PROVED
`weil_criterion_windows_proved`, and stability comes from the four legs
built on the zero side. `#print axioms` on this theorem is the standard
trio. -/
theorem riemann_hypothesis_of_atomic (h : AtomicZeroSide) : RiemannHypothesis :=
  weil_criterion_windows_proved (stability_of_atomic h)

/-! ### The concrete witness instance, with its coordinates pinned -/

/-- **THE CONCRETE FOUR-LEGGED WITNESS.** All four legs at level `x` on
window `g`, built from the zero side at the ordinate sequence `γ`:

* `Q k = 2·Σ_{i<k} ĝ(γ i)²` — the crystal/cuspidal leg, nonnegative by
  SQUARES (`zeroSide_nonneg`), no certificate and no factorization;
* `eisLeg k = −2·primeComb x g` — the Eisenstein comb, constant in the
  tower level, hence exact per level (the ledger's "EXACTLY, per level,
  no limit");
* `ellLeg k = 0` — the elliptic/orbit-census remainder, taken identically
  zero (the sharpest choice: the ledger asks only that it vanish in the
  limit);
* `idLeg k = Q k + 2·primeComb x g` — the identity/mass × Plancherel leg.

Every field is discharged; the single input is the convergence of the
zero side. The four equations below pin these coordinates by `rfl`, so the
claim about what the witness IS is machine-checked rather than prose. -/
noncomputable def atomicFourLegs (x : ℝ) (g : ℝ → ℝ) (γ : ℕ → ℝ)
    (hlim : Filter.Tendsto (zeroSide g γ) Filter.atTop (nhds (weilForm x g))) :
    FourLegs x g :=
  fourLegsOfSeq x g (zeroSide g γ) (zeroSide_nonneg g γ) hlim

@[simp] theorem atomicFourLegs_Q (x : ℝ) (g : ℝ → ℝ) (γ : ℕ → ℝ)
    (hlim : Filter.Tendsto (zeroSide g γ) Filter.atTop (nhds (weilForm x g))) :
    (atomicFourLegs x g γ hlim).Q = zeroSide g γ := rfl

@[simp] theorem atomicFourLegs_idLeg (x : ℝ) (g : ℝ → ℝ) (γ : ℕ → ℝ)
    (hlim : Filter.Tendsto (zeroSide g γ) Filter.atTop (nhds (weilForm x g))) :
    (atomicFourLegs x g γ hlim).idLeg = fun k => zeroSide g γ k + 2 * primeComb x g := rfl

@[simp] theorem atomicFourLegs_eisLeg (x : ℝ) (g : ℝ → ℝ) (γ : ℕ → ℝ)
    (hlim : Filter.Tendsto (zeroSide g γ) Filter.atTop (nhds (weilForm x g))) :
    (atomicFourLegs x g γ hlim).eisLeg = fun _ => -(2 * primeComb x g) := rfl

@[simp] theorem atomicFourLegs_ellLeg (x : ℝ) (g : ℝ → ℝ) (γ : ℕ → ℝ)
    (hlim : Filter.Tendsto (zeroSide g γ) Filter.atTop (nhds (weilForm x g))) :
    (atomicFourLegs x g γ hlim).ellLeg = fun _ => 0 := rfl

/-- **THE ONE OPEN STATEMENT.** Scoped sorry, full quantifiers in the type;
see `AtomicZeroSide`'s docstring for its exact price (RH strength; the gain
is structural — nonnegativity discharged, the sequence named, the claim
measured by receipt 173). Nothing in the tree consumes this declaration; the
implications above are stated from the hypothesis, not from this. -/
theorem atomic_zero_side : AtomicZeroSide := by
  sorry

end RiemannHypothesis.TowerLimitClosed
