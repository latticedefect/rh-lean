/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.ShellEichlerSymmetry

/-!
# The unit-group divisibility of the Brandt shell counts

`RHClose/BrandtShellMatrix.lean` builds `brandtShellMatrix n i j = shellCard n i j / (2 w_j)` over
`ℚ` and names the missing integrality fact

  `ShellDivisibility : ∀ n i j, (2 w_j) ∣ shellCard n i j`.

This file proves that fact **for every `n ≥ 1`**, and proves that the `n = 0` instance — hence the
unquantified `Prop` as stated — is **false**.  With the positive half in hand the matrix becomes
`ℤ`-valued: `brandtShellMatrixInt`.

## The mechanism

Classically `2 w_j = |O_j^×|`, and the unit group of the right order acts freely on the norm shell
by right multiplication, so every orbit has exactly `2 w_j` points.  In the stored coordinates a
unit acts by an integral matrix `U` preserving the Gram form, `Uᵀ (hessian i j) U = hessian i j`,
and the whole argument becomes lattice-free:

* §1 a Finset orbit count — if `f` maps `S` to itself, is `m`-periodic on `S` and has no `k`-fixed
  point for `0 < k < m`, then `m ∣ S.card`.  Strong induction: peel one orbit, which has exactly
  `m` points, and recurse.  No `MulAction`, no `Fintype` on the ambient type.
* §2 the action `z ↦ U *ᵥ z`, with freeness reduced to a *polynomial identity in `U`*: a fixed
  vector of `U^k` is killed by `2` when some power of `U^k` is `-1`, and by `3` when
  `U⁴ + U² + 1 = 0`.  No determinants, so nothing here needs `Matrix.det` to reduce.
* §3 transport into the shell: `quadraticValue_mulVec` (from `ShellEichlerSymmetry`) plus
  `mem_shell_iff` (from `BrandtShellMatrix`) make the shell `U`-invariant *uniformly in `n`*; the
  zero vector is off the shell exactly when `n ≥ 1`, which is where the hypothesis `1 ≤ n` enters
  and the only place it enters.

## The columns

`w = (2,1,1,1,1,1,1,1,1,1,1,3,1,1,1)`, so `2 w_j` is `4` at `j = 0`, `6` at `j = 11`, and `2`
elsewhere.  The generic column is the involution `z ↦ -z`, which needs no data at all.  The two
special columns need genuine unit automorphisms, and they exist: `unitAuto0 i` with `U² = -1` and
`unitAuto11 i` with `V² = V - 1` (a primitive sixth root, `V³ = -1`), one matrix per class pair,
with both defining identities and all 30 congruences kernel-checked below.  They are per-pair data
for the same reason `shellConj` is (`ShellEichlerSymmetry`): the stored bases are reduced pair by
pair, so the unit action is pinned only up to `Aut`.  Provenance is PARI `qfauto` on the stored
Gram matrices, closed to the full group and filtered for the defining identity; it is *not* trusted
by the proof — `unitAuto0_congr`, `unitAuto0_sq`, `unitAuto11_congr`, `unitAuto11_sq` are `decide`.

## The `n = 0` counterexample

`shellBound 0 = 0` and the form is positive definite, so the index-zero shell is the single zero
vector: `shellCard 0 i j = 1` for all 225 pairs, and `2 w_j ∤ 1`.  This is not a defect of the
construction — it is the classical normalisation, where `B(0)` is not a shell count (the theta
series of `L_ij` has constant term `1`, not `2 w_j`).  `not_shellDivisibility` records it, and
`ShellDivisibilityPos` is the corrected law.  Independently: a Sage census over all 225 pairs and
`n = 0, …, 8` (PARI `qfminim`, cross-checked against the stored `B167` at `n = 2`, 225/225) finds
exactly 225 divisibility failures, all of them at `n = 0`.

Rebuild rule (searched 2026-09-15).  Stood on, in this tree: `RHClose/BrandtShellMatrix.lean`
(`shellCard`, `shellBound`, `mem_shell_iff`, `brandtShellMatrix`, `brandtShellMatrix_apply`,
`shellCard_one`, `shellCard_two`, `eichlerWeights_den_pos`, `ShellDivisibility`),
`RHClose/ShellEichlerSymmetry.lean` (`quadraticValue_mulVec`, whose congruence transport is the
only geometry used here), `RHClose/QuadraticShellBound.lean` (`quadraticValue`, `quadraticShell`),
`RHClose/HomShellData167.lean` (`hessian`, `ClassIndex`, `Coordinate`),
`ClassicalRH/BrandtData.lean`
(`eichlerWeights`, `eichlerWeights_pos`, `B167`).  Mathlib: `Finset.strongInduction`,
`Finset.card_image_of_injOn`, `Finset.sdiff_ssubset`, `Finset.card_sdiff_add_card_eq_card`,
`Finset.eq_of_subset_of_card_le`, `Function.iterate_add_apply`, `Matrix.mulVec_mulVec`,
`Matrix.one_mulVec`, `Matrix.neg_mulVec`, `Int.mul_ediv_cancel_left`.  Searched and absent — there
is no Finset-level free-action counting lemma to reuse: Mathlib's orbit machinery
(`MulAction.card_orbit_mul_card_stabilizer_eq_card_group`, `MulAction.selfEquivSigmaOrbits`,
`MulAction.card_eq_sum_card_group_div_card_stabilizer`) is stated for a `Group` acting on a
`Fintype`, and `MulAction.card_modEq_card_fixedPoints` gives only `mod p`; the pointwise
`Finset.card_dvd_card_smul_right` needs a `PairwiseDisjoint` translate family, not an orbit.
SpherePacking carries shell material (`Dim24/Uniqueness/BS81/LatticeLShell4.lean`,
`Thm15/Lemma21/Shell4/*`, `Thm15/Lemma16/Counts.lean`) but it is `Set`/`Submodule ℤ ℝ²⁴`-valued
with no integral orbit count, and no automorphism group of an integral form anywhere;
`ClassicalRH/`, `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` carry no free action, no orbit
count, no `qfauto`, and no unit group.  Terms swept: IsFreeAction, MulAction.orbit, orbitEquiv,
card_orbit, stabilizer, Burnside, orbit_stabilizer, Involutive, involution, even_card, card_dvd,
qfauto, automorphismGroup, unitGroup, IsometryGroup, orthogonalGroup, ShellDivisibility.

Nothing here is `sorry`, nothing here is an axiom, and no statement of the imported tree is changed.
-/

namespace RHClose.ShellDivisibility

open scoped BigOperators Matrix
open Matrix
open RHClose.HomShellData167
open RHClose.BrandtShellMatrix

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## §1 An orbit count for `Finset`s

Generic, and the only combinatorial input.  Mathlib's orbit counting lives on `Fintype`s with a
`Group` acting; here the carrier is a `Finset` inside an infinite type, so the count is done by
hand: peel one orbit — exactly `m` points by freeness — and recurse on the strictly smaller
complement, which is still invariant because `f` is injective on `S`. -/

/-- **Free periodic maps count in blocks of `m`.**  If `f` maps `S` into itself, satisfies
`f^[m] = id` on `S`, and has no `k`-fixed point in `S` for `0 < k < m`, then `m ∣ S.card`. -/
theorem card_dvd_of_free_iterate {α : Type*} [DecidableEq α] (m : ℕ) (hm : 0 < m) (f : α → α) :
    ∀ S : Finset α, (∀ z ∈ S, f z ∈ S) → (∀ z ∈ S, f^[m] z = z) →
      (∀ k, 0 < k → k < m → ∀ z ∈ S, f^[k] z ≠ z) → m ∣ S.card := by
  intro S
  induction S using Finset.strongInduction with
  | _ S ih =>
    intro hclosed hper hfree
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨z, hz⟩ := hne
    have hiter : ∀ k, f^[k] z ∈ S := by
      intro k
      induction k with
      | zero => simpa using hz
      | succ k ihk => rw [Function.iterate_succ_apply']; exact hclosed _ ihk
    set O : Finset α := (Finset.range m).image (fun k => f^[k] z) with hOdef
    have hOsub : O ⊆ S := by
      intro x hx
      simp only [hOdef, Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨k, _, rfl⟩ := hx
      exact hiter k
    have key : ∀ a b : ℕ, a < b → b < m → f^[a] z = f^[b] z → False := by
      intro a b hab hbm heq
      have h1 : f^[(m - b) + a] z = z := by
        rw [Function.iterate_add_apply, heq, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (le_of_lt hbm)]
        exact hper z hz
      exact hfree ((m - b) + a) (by omega) (by omega) z hz h1
    have hinjOn : Set.InjOn (fun k => f^[k] z) (Finset.range m) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      rcases lt_trichotomy a b with h | h | h
      · exact absurd hab (fun hh => key a b h hb hh)
      · exact h
      · exact absurd hab.symm (fun hh => key b a h ha hh)
    have hOcard : O.card = m := by
      rw [hOdef, Finset.card_image_of_injOn hinjOn, Finset.card_range]
    have hOne : O.Nonempty := ⟨z, by
      simp only [hOdef, Finset.mem_image, Finset.mem_range]
      exact ⟨0, hm, by simp⟩⟩
    have hinjS : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := by
      intro a ha b hb hfab
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have h1 : f^[m' + 1] a = f^[m' + 1] b := by
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hfab]
      rw [hper a ha, hper b hb] at h1
      exact h1
    have hfO : ∀ x ∈ O, f x ∈ O := by
      intro x hx
      simp only [hOdef, Finset.mem_image, Finset.mem_range] at hx ⊢
      obtain ⟨k, hk, rfl⟩ := hx
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hk) with h | h
      · exact ⟨k + 1, h, Function.iterate_succ_apply' f k z⟩
      · refine ⟨0, hm, ?_⟩
        simp only [Function.iterate_zero_apply]
        rw [← Function.iterate_succ_apply' f k z, h]
        exact (hper z hz).symm
    have himO : O.image f = O := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact hfO a ha
      · exact le_of_eq (Finset.card_image_of_injOn
          (fun a ha b hb => hinjS a (hOsub ha) b (hOsub hb))).symm
    have hclosed' : ∀ w ∈ S \ O, f w ∈ S \ O := by
      intro w hw
      rw [Finset.mem_sdiff] at hw ⊢
      obtain ⟨hwS, hwO⟩ := hw
      refine ⟨hclosed w hwS, fun hfw => hwO ?_⟩
      rw [← himO] at hfw
      obtain ⟨o, ho, hoeq⟩ := Finset.mem_image.mp hfw
      rwa [← hinjS o (hOsub ho) w hwS hoeq]
    have hssub : S \ O ⊂ S := Finset.sdiff_ssubset hOsub hOne
    have hdvd := ih (S \ O) hssub hclosed'
      (fun w hw => hper w (Finset.mem_sdiff.mp hw).1)
      (fun k hk hkm w hw => hfree k hk hkm w (Finset.mem_sdiff.mp hw).1)
    have hcard : (S \ O).card + O.card = S.card := Finset.card_sdiff_add_card_eq_card hOsub
    rw [← hcard, hOcard]
    exact Nat.dvd_add hdvd (dvd_refl m)

/-! ## §2 The action of an integral matrix, and freeness without determinants

`z ↦ U *ᵥ z` iterates to `U ^ k *ᵥ z`.  Freeness is the statement that `U ^ k` has no nonzero
fixed vector, and both instances needed below follow from an identity satisfied by `U`: if some
power of `U ^ k` is `-1` a fixed vector is `2`-torsion, and if `U⁴ + U² + 1 = 0` a `U²`-fixed
vector is `3`-torsion.  Over `ℤ` both are zero. -/

/-- Iterating the action is taking matrix powers. -/
theorem mulVec_iterate {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ) (k : ℕ)
    (z : ι → ℤ) : (fun w => U *ᵥ w)^[k] z = U ^ k *ᵥ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply, ih, Matrix.mulVec_mulVec, ← pow_succ]

/-- An integer vector killed by a nonzero scalar vanishes. -/
theorem eq_zero_of_smul_eq_zero {ι : Type*} (c : ℤ) (hc : c ≠ 0) (z : ι → ℤ)
    (h : ∀ x, c * z x = 0) : z = 0 := by
  funext x
  exact (mul_eq_zero.mp (h x)).resolve_left hc

theorem neg_one_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    (-1 : Matrix ι ι ℤ) *ᵥ z = -z := by
  rw [Matrix.neg_mulVec, Matrix.one_mulVec]

/-- A `U ^ k`-fixed vector is fixed by every power of `U ^ k`. -/
theorem pow_mulVec_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ) (k : ℕ)
    (z : ι → ℤ) (h : U ^ k *ᵥ z = z) : ∀ t, (U ^ k) ^ t *ᵥ z = z := by
  intro t
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, ih]

/-- **Freeness, first form.**  If some power of `U ^ k` is `-1`, a `U ^ k`-fixed vector is zero. -/
theorem eq_zero_of_pow_eq_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ)
    (k t : ℕ) (hkt : (U ^ k) ^ t = -1) (z : ι → ℤ) (h : U ^ k *ᵥ z = z) : z = 0 := by
  have h1 := pow_mulVec_fixed U k z h t
  rw [hkt, neg_one_mulVec] at h1
  refine eq_zero_of_smul_eq_zero 2 (by norm_num) z fun x => ?_
  have := congrFun h1 x
  simp only [Pi.neg_apply] at this
  omega

/-- **Freeness, second form.**  If `U⁴ + U² + 1 = 0` then a `U²`-fixed vector is zero: this is the
order-three case, where no power of `U²` is `-1`. -/
theorem eq_zero_of_sq_fixed {ι : Type*} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℤ)
    (hsum : U ^ 4 + U ^ 2 + 1 = 0) (z : ι → ℤ) (h : U ^ 2 *ᵥ z = z) : z = 0 := by
  have h4 : U ^ 4 *ᵥ z = z := by
    have h2 : (U ^ 2) ^ 2 *ᵥ z = z := pow_mulVec_fixed U 2 z h 2
    rwa [← pow_mul] at h2
  have hsum' : (U ^ 4 + U ^ 2 + 1 : Matrix ι ι ℤ) *ᵥ z = 0 := by rw [hsum, Matrix.zero_mulVec]
  rw [Matrix.add_mulVec, Matrix.add_mulVec, h4, h, Matrix.one_mulVec] at hsum'
  refine eq_zero_of_smul_eq_zero 3 (by norm_num) z fun x => ?_
  have := congrFun hsum' x
  simp only [Pi.add_apply, Pi.zero_apply] at this
  omega

/-- **The counting principle in matrix form.**  A `U`-invariant finite set of nonzero vectors on
which `U` has order `m` and acts freely has cardinality divisible by `m`. -/
theorem card_dvd_of_matrix_action {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ) (hm : 0 < m)
    (U : Matrix ι ι ℤ) (S : Finset (ι → ℤ)) (hclosed : ∀ z ∈ S, U *ᵥ z ∈ S) (hpow : U ^ m = 1)
    (hfree : ∀ k, 0 < k → k < m → ∀ z : ι → ℤ, U ^ k *ᵥ z = z → z = 0)
    (hzero : (0 : ι → ℤ) ∉ S) : m ∣ S.card := by
  refine card_dvd_of_free_iterate m hm (fun w => U *ᵥ w) S hclosed ?_ ?_
  · intro z _
    rw [mulVec_iterate, hpow, Matrix.one_mulVec]
  · intro k hk hkm z hz hcon
    rw [mulVec_iterate] at hcon
    exact hzero (hfree k hk hkm z hcon ▸ hz)

/-! ## §3 Transport into the shell

The shell is `U`-invariant as soon as `U` preserves the Gram form, by `quadraticValue_mulVec` and
completeness; and it misses the origin exactly when `n ≥ 1`. -/

/-- **The shell divisibility from one unit automorphism.**  Uniform in `n`: the index enters only
through the target `2 n`, and only through `1 ≤ n`. -/
theorem dvd_shellCard_of_unit (n m : ℕ) (hm : 0 < m) (hn : 1 ≤ n) (i j : ClassIndex)
    (U : Matrix Coordinate Coordinate ℤ)
    (hcongr : Uᵀ * hessian i j * U = hessian i j) (hpow : U ^ m = 1)
    (hfree : ∀ k, 0 < k → k < m → ∀ z : Coordinate → ℤ, U ^ k *ᵥ z = z → z = 0) :
    m ∣ shellCard n i j := by
  unfold shellCard
  refine card_dvd_of_matrix_action m hm U _ ?_ hpow hfree ?_
  · intro z hz
    rw [mem_shell_iff] at hz ⊢
    rw [RHClose.ShellEichlerSymmetry.quadraticValue_mulVec, hcongr]
    exact hz
  · rw [mem_shell_iff]
    intro hcon
    rw [show RHClose.quadraticValue (hessian i j) (0 : Coordinate → ℤ) = 0 from by
      simp [RHClose.quadraticValue]] at hcon
    have hn' : (1 : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    omega

/-! ## §4 The generic column: the involution `z ↦ -z`

`-1` preserves every quadratic form, so this half needs no data and covers the thirteen classes of
weight one — and, being a subgroup of the other two, is subsumed there. -/

/-- **Two divides every positive shell count.** -/
theorem two_dvd_shellCard (n : ℕ) (hn : 1 ≤ n) (i j : ClassIndex) : 2 ∣ shellCard n i j := by
  refine dvd_shellCard_of_unit n 2 (by norm_num) hn i j (-1) (by simp) (by simp) ?_
  intro k hk hkm z h
  have hk1 : k = 1 := by omega
  subst hk1
  exact eq_zero_of_pow_eq_neg_one (-1) 1 1 (by simp) z h

/-! ## §5 Column `j = 0`: the unit group of order four

`w_0 = 2`, so the orbit length is `4` and the unit is a square root of `-1` in the isometry group
of every `hessian i 0`.  `Aut (hessian 0 0)` has order 32 (`ShellEichlerSymmetry`); the four
elements of order dividing four there are what this column needs, and the analogous element exists
at all fifteen pairs. -/

/-- Order-four unit automorphism of the `(i, 0)` Gram form: `U^2 = -1`. -/
private def unitAuto0 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![0, -1, 0, 0], ![1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]],
    ![![0, -1, 0, -1], ![1, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]]

private theorem unitAuto0_congr :
    ∀ i : ClassIndex, (unitAuto0 i)ᵀ * hessian i 0 * unitAuto0 i = hessian i 0 := by decide

private theorem unitAuto0_sq : ∀ i : ClassIndex, unitAuto0 i * unitAuto0 i = -1 := by decide

/-- The four facts a square root of `-1` supplies: order four, and `-1` as a power of every
proper power. -/
private theorem fourth_root_facts (U : Matrix Coordinate Coordinate ℤ) (h : U * U = -1) :
    U ^ 4 = 1 ∧ (U ^ 1) ^ 2 = -1 ∧ (U ^ 2) ^ 1 = -1 ∧ (U ^ 3) ^ 2 = -1 := by
  have hU2 : U ^ 2 = -1 := by rw [pow_two]; exact h
  have h4 : U ^ 4 = 1 := by rw [show U ^ 4 = (U ^ 2) ^ 2 by noncomm_ring, hU2]; simp
  refine ⟨h4, by rw [pow_one]; exact hU2, by rw [pow_one]; exact hU2, ?_⟩
  rw [show (U ^ 3) ^ 2 = U ^ 4 * U ^ 2 by noncomm_ring, h4, hU2, one_mul]

private theorem free_of_fourth (U : Matrix Coordinate Coordinate ℤ) (h : U * U = -1) :
    ∀ k, 0 < k → k < 4 → ∀ z : Coordinate → ℤ, U ^ k *ᵥ z = z → z = 0 := by
  obtain ⟨_, k1, k2, k3⟩ := fourth_root_facts U h
  intro k hk hkm z hz
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact eq_zero_of_pow_eq_neg_one U 1 2 k1 z hz
  · exact eq_zero_of_pow_eq_neg_one U 2 1 k2 z hz
  · exact eq_zero_of_pow_eq_neg_one U 3 2 k3 z hz

/-- **Four divides the positive shell counts in column `0`**, where `2 w_0 = 4`. -/
theorem four_dvd_shellCard_zero (n : ℕ) (hn : 1 ≤ n) (i : ClassIndex) : 4 ∣ shellCard n i 0 :=
  dvd_shellCard_of_unit n 4 (by norm_num) hn i 0 (unitAuto0 i) (unitAuto0_congr i)
    (fourth_root_facts _ (unitAuto0_sq i)).1 (free_of_fourth _ (unitAuto0_sq i))

/-! ## §6 Column `j = 11`: the unit group of order six

`w_11 = 3`, so the orbit length is `6` and the unit is a primitive sixth root of unity:
`V² = V - 1`, hence `V³ = -1` and `V⁴ + V² + 1 = 0`.  The second identity is what handles the
squares `k = 2, 4`, where no power of `V^k` is `-1`. -/

/-- Order-six unit automorphism of the `(i, 11)` Gram form: `V^2 = V - 1`. -/
private def unitAuto11 : ClassIndex → Matrix Coordinate Coordinate ℤ :=
  ![![![0, 1, 0, 0], ![-1, 1, 0, 0], ![0, -1, 0, -1], ![1, 0, 1, 1]],
    ![![0, 1, 0, 0], ![-1, 1, 0, 0], ![0, -1, 0, -1], ![1, 0, 1, 1]],
    ![![0, 2, 0, 1], ![-1, 1, -1, 0], ![0, -1, 0, -1], ![1, 0, 2, 1]],
    ![![0, -1, 0, 0], ![1, 1, 0, 0], ![1, 1, 2, 1], ![-2, -1, -3, -1]],
    ![![0, 0, -3, -1], ![-2, -1, 0, -1], ![-1, -1, -1, -1], ![4, 3, 6, 4]],
    ![![-3, -3, -3, -1], ![5, 4, 4, 1], ![2, 2, 3, 1], ![-8, -6, -9, -2]],
    ![![-2, -1, -3, -1], ![2, 1, 0, -1], ![3, 1, 5, 2], ![-4, -1, -6, -2]],
    ![![-2, -1, -2, -1], ![3, 1, 1, 0], ![6, 2, 6, 3], ![-8, -2, -7, -3]],
    ![![-1, -1, -2, -1], ![-1, 0, 1, 0], ![-2, -2, -1, -1], ![8, 6, 5, 4]],
    ![![0, -1, 0, 0], ![1, 1, 0, 0], ![1, 1, 2, 1], ![-2, -1, -3, -1]],
    ![![0, 1, -1, 0], ![-3, -1, -3, -3], ![-2, -2, -2, -3], ![4, 2, 5, 5]],
    ![![0, 2, 2, 1], ![-1, 0, 1, -1], ![0, 1, 1, 1], ![1, 0, -2, 1]],
    ![![0, -1, 0, 0], ![1, 1, 0, 0], ![2, 2, 2, 1], ![-4, -2, -3, -1]],
    ![![0, -1, 0, 0], ![1, 1, 0, 0], ![4, 4, 4, 1], ![-16, -12, -13, -3]],
    ![![-3, -3, -2, -2], ![7, 4, 4, 2], ![4, 4, 3, 3], ![-8, -4, -5, -2]]]

private theorem unitAuto11_congr :
    ∀ i : ClassIndex, (unitAuto11 i)ᵀ * hessian i 11 * unitAuto11 i = hessian i 11 := by decide

private theorem unitAuto11_sq :
    ∀ i : ClassIndex, unitAuto11 i * unitAuto11 i = unitAuto11 i - 1 := by decide

/-- A primitive sixth root of unity: order six, cube `-1`, and the cyclotomic relation. -/
private theorem sixth_root_facts (V : Matrix Coordinate Coordinate ℤ) (h : V * V = V - 1) :
    V ^ 6 = 1 ∧ V ^ 3 = -1 ∧ V ^ 4 + V ^ 2 + 1 = 0 := by
  have hV2 : V ^ 2 = V - 1 := by rw [pow_two]; exact h
  have h3 : V ^ 3 = -1 := by
    have e1 : V ^ 3 = V * (V * V) := by noncomm_ring
    rw [e1, h, mul_sub, mul_one, h]; abel
  have h6 : V ^ 6 = 1 := by
    have e : V ^ 6 = V ^ 3 * V ^ 3 := by noncomm_ring
    rw [e, h3]; simp
  have h4 : V ^ 4 = -V := by
    have e : V ^ 4 = V * V ^ 3 := by noncomm_ring
    rw [e, h3]; simp
  exact ⟨h6, h3, by rw [h4, hV2]; abel⟩

private theorem free_of_sixth (V : Matrix Coordinate Coordinate ℤ) (h : V * V = V - 1) :
    ∀ k, 0 < k → k < 6 → ∀ z : Coordinate → ℤ, V ^ k *ᵥ z = z → z = 0 := by
  obtain ⟨h6, h3, hsum⟩ := sixth_root_facts V h
  intro k hk hkm z hz
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact eq_zero_of_pow_eq_neg_one V 1 3 (by rw [pow_one]; exact h3) z hz
  · exact eq_zero_of_sq_fixed V hsum z hz
  · exact eq_zero_of_pow_eq_neg_one V 3 1 (by rw [pow_one]; exact h3) z hz
  · refine eq_zero_of_sq_fixed V hsum z ?_
    have e : V ^ 2 *ᵥ (V ^ 4 *ᵥ z) = V ^ 2 *ᵥ z := by rw [hz]
    rw [Matrix.mulVec_mulVec, show V ^ 2 * V ^ 4 = V ^ 6 by noncomm_ring, h6,
      Matrix.one_mulVec] at e
    exact e.symm
  · refine eq_zero_of_pow_eq_neg_one V 1 3 (by rw [pow_one]; exact h3) z ?_
    have e : V *ᵥ (V ^ 5 *ᵥ z) = V *ᵥ z := by rw [hz]
    rw [Matrix.mulVec_mulVec, show V * V ^ 5 = V ^ 6 by noncomm_ring, h6, Matrix.one_mulVec] at e
    rw [pow_one]
    exact e.symm

/-- **Six divides the positive shell counts in column `11`**, where `2 w_11 = 6`. -/
theorem six_dvd_shellCard_eleven (n : ℕ) (hn : 1 ≤ n) (i : ClassIndex) : 6 ∣ shellCard n i 11 :=
  dvd_shellCard_of_unit n 6 (by norm_num) hn i 11 (unitAuto11 i) (unitAuto11_congr i)
    (sixth_root_facts _ (unitAuto11_sq i)).1 (free_of_sixth _ (unitAuto11_sq i))

/-! ## §7 The law, at every positive index -/

private theorem eichlerWeights_eq_one (j : ClassIndex) (h0 : j ≠ 0) (h11 : j ≠ 11) :
    ClassicalRH.BrandtData.eichlerWeights j = 1 := by
  revert j
  decide

/-- **The unit-group divisibility, at every index `n ≥ 1`.**  This is the content of
`RHClose.BrandtShellMatrix.ShellDivisibility`, with the one index it cannot hold at removed. -/
theorem shellDivisibility_of_pos (n : ℕ) (hn : 1 ≤ n) (i j : ClassIndex) :
    (2 * ClassicalRH.BrandtData.eichlerWeights j) ∣ (shellCard n i j : ℤ) := by
  by_cases h0 : j = 0
  · subst h0
    rw [show ClassicalRH.BrandtData.eichlerWeights (0 : ClassIndex) = 2 from by decide,
      show (2 * (2 : ℤ)) = ((4 : ℕ) : ℤ) from by norm_num]
    exact_mod_cast four_dvd_shellCard_zero n hn i
  · by_cases h11 : j = 11
    · subst h11
      rw [show ClassicalRH.BrandtData.eichlerWeights (11 : ClassIndex) = 3 from by decide,
        show (2 * (3 : ℤ)) = ((6 : ℕ) : ℤ) from by norm_num]
      exact_mod_cast six_dvd_shellCard_eleven n hn i
    · rw [eichlerWeights_eq_one j h0 h11, mul_one]
      exact_mod_cast two_dvd_shellCard n hn i j

/-- The corrected form of `RHClose.BrandtShellMatrix.ShellDivisibility`. -/
def ShellDivisibilityPos : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ i j : ClassIndex,
    (2 * ClassicalRH.BrandtData.eichlerWeights j) ∣ (shellCard n i j : ℤ)

theorem shellDivisibilityPos : ShellDivisibilityPos := shellDivisibility_of_pos

/-! ## §8 Index zero, where the law fails

The box at `n = 0` has radius zero and the form is positive definite, so the shell is `{0}`: one
point, divisible by nothing.  The classical Brandt matrix `B(0)` is not this count. -/

/-- At index zero the certified box degenerates to the origin. -/
theorem shellBound_zero : shellBound 0 = fun _ => 0 := by
  funext k
  simp [shellBound]

/-- **The index-zero shell is a single point**, at all 225 class pairs. -/
theorem shellCard_zero : ∀ i j : ClassIndex, shellCard 0 i j = 1 := by
  have h : ∀ i j : ClassIndex,
      (RHClose.quadraticShell (hessian i j) (2 * ((0 : ℕ) : ℤ))
        (fun _ => (0 : ℤ))).card = 1 := by decide
  intro i j
  unfold shellCard
  rw [shellBound_zero]
  exact h i j

/-- **`ShellDivisibility` as stated is false.**  Its `n = 0` instance asks `4 ∣ 1`.  The positive
indices are `shellDivisibility_of_pos`. -/
theorem not_shellDivisibility : ¬ _root_.RHClose.BrandtShellMatrix.ShellDivisibility := by
  intro h
  have h0 := h 0 0 0
  rw [shellCard_zero 0 0,
    show ClassicalRH.BrandtData.eichlerWeights (0 : ClassIndex) = 2 from by decide] at h0
  norm_num at h0

/-! ## §9 The `ℤ`-valued Brandt shell matrix

With the division exact at every positive index, the entries are integers. -/

private theorem weight_ne_zero (j : ClassIndex) :
    (2 * ClassicalRH.BrandtData.eichlerWeights j) ≠ 0 := by
  have := ClassicalRH.BrandtData.eichlerWeights_pos j
  omega

/-- **The Brandt shell matrix over `ℤ`.** -/
def brandtShellMatrixInt (n : ℕ) : Matrix ClassIndex ClassIndex ℤ :=
  Matrix.of fun i j =>
    (shellCard n i j : ℤ) / (2 * ClassicalRH.BrandtData.eichlerWeights j)

@[simp] theorem brandtShellMatrixInt_apply (n : ℕ) (i j : ClassIndex) :
    brandtShellMatrixInt n i j =
      (shellCard n i j : ℤ) / (2 * ClassicalRH.BrandtData.eichlerWeights j) := rfl

/-- **The integral matrix casts to the rational one**, at every index `n ≥ 1`: the division
`brandtShellMatrix` performs over `ℚ` is exact over `ℤ`. -/
theorem brandtShellMatrixInt_cast (n : ℕ) (hn : 1 ≤ n) (i j : ClassIndex) :
    ((brandtShellMatrixInt n i j : ℤ) : ℚ) = brandtShellMatrix n i j := by
  obtain ⟨q, hq⟩ := shellDivisibility_of_pos n hn i j
  have hint : brandtShellMatrixInt n i j = q := by
    rw [brandtShellMatrixInt_apply, hq, Int.mul_ediv_cancel_left _ (weight_ne_zero j)]
  have hQ : (shellCard n i j : ℚ) =
      2 * (ClassicalRH.BrandtData.eichlerWeights j : ℚ) * (q : ℚ) := by exact_mod_cast hq
  rw [hint, brandtShellMatrix_apply, hQ,
    mul_div_cancel_left₀ _ (ne_of_gt (eichlerWeights_den_pos j))]

/-- The unit index over `ℤ`. -/
theorem brandtShellMatrixInt_one : brandtShellMatrixInt 1 = 1 := by
  ext i j
  rw [brandtShellMatrixInt_apply, shellCard_one i j, Matrix.one_apply]
  by_cases hij : i = j
  · rw [if_pos hij, if_pos hij, hij, Int.ediv_self (weight_ne_zero j)]
  · rw [if_neg hij, if_neg hij, Int.zero_ediv]

/-- **The anchor over `ℤ`:** at `n = 2` the integral matrix *is* the stored literal `B₂(167)` —
no division left over. -/
theorem brandtShellMatrixInt_two : brandtShellMatrixInt 2 = ClassicalRH.BrandtData.B167 := by
  ext i j
  rw [brandtShellMatrixInt_apply, shellCard_two i j,
    Int.mul_ediv_cancel_left _ (weight_ne_zero j)]

end RHClose.ShellDivisibility

#print axioms RHClose.ShellDivisibility.card_dvd_of_free_iterate
#print axioms RHClose.ShellDivisibility.mulVec_iterate
#print axioms RHClose.ShellDivisibility.eq_zero_of_smul_eq_zero
#print axioms RHClose.ShellDivisibility.neg_one_mulVec
#print axioms RHClose.ShellDivisibility.pow_mulVec_fixed
#print axioms RHClose.ShellDivisibility.eq_zero_of_pow_eq_neg_one
#print axioms RHClose.ShellDivisibility.eq_zero_of_sq_fixed
#print axioms RHClose.ShellDivisibility.card_dvd_of_matrix_action
#print axioms RHClose.ShellDivisibility.dvd_shellCard_of_unit
#print axioms RHClose.ShellDivisibility.two_dvd_shellCard
#print axioms RHClose.ShellDivisibility.four_dvd_shellCard_zero
#print axioms RHClose.ShellDivisibility.six_dvd_shellCard_eleven
#print axioms RHClose.ShellDivisibility.shellDivisibility_of_pos
#print axioms RHClose.ShellDivisibility.ShellDivisibilityPos
#print axioms RHClose.ShellDivisibility.shellDivisibilityPos
#print axioms RHClose.ShellDivisibility.shellBound_zero
#print axioms RHClose.ShellDivisibility.shellCard_zero
#print axioms RHClose.ShellDivisibility.not_shellDivisibility
#print axioms RHClose.ShellDivisibility.brandtShellMatrixInt
#print axioms RHClose.ShellDivisibility.brandtShellMatrixInt_apply
#print axioms RHClose.ShellDivisibility.brandtShellMatrixInt_cast
#print axioms RHClose.ShellDivisibility.brandtShellMatrixInt_one
#print axioms RHClose.ShellDivisibility.brandtShellMatrixInt_two
