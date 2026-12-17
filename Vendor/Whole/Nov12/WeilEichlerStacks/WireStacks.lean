-- MOVED from intake/raw/plans_2026-11-12/weil_eichler_stacks/WireStacks.lean@b7e95cc6c (whole file, raw).
import Vendor.Whole.Nov07.AxiommathStacks.PositiveExponentialSums
import Vendor.Whole.Nov12.ZetaCounts
import Vendor.Whole.Nov07.EichlerFromRamanujan
import Theorems.Thm_RH_P2M_WeilConjectures_weil_conjectures_curves

/-!
# Deligne's sign lemma on the Weil–Eichler route

The doors here conclude `RH.EsTower.EichlerCorrespondence m B primes`, the hypothesis of
`RH.EsTower.pencil_hodge_of_eichler`, from Eichler–Shimura in point-count form at each Hecke prime `ℓ`, needed only as an
eventual inequality. The Weil conjectures for curves are applied from `RH.P2M.WeilConjectures.weil_conjectures_curves`
(no `WeilConjecturesStatement` hypothesis), and the bound from AxiomMath/Stacks' Deligne sign lemma
`Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg` (module `StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.PositiveExponentialSums`).

* `pointCount_eq_frobenius`: `weil_conjectures_curves` in point-count form.
* `ramanujan_of_pointCount_le`: Ramanujan at one prime from the inequality.
* `eichlerCorrespondence_of_pointCountLe`, `eichlerCorrespondence_of_pointCount`, `pencil_hodge_of_pointCountLe`: the
  doors.
-/

namespace RH.EsTower.WireStacks

open Matrix RH.EsTower AlgebraicGeometry CategoryTheory Filter

/-- For a prime `p`, a finite field `k` of characteristic `p` and a smooth projective geometrically irreducible curve
`f : X ⟶ Spec k`, there is a multiset `A` of complex numbers, each of absolute value `√#k`, with
`N_m(X) = 1 + #k ^ m − ∑_{a ∈ A} a ^ m` for every `m ≥ 1` (`N_m = WeilConjectures.pointCount p f m`). Proof path:
`pencil_hodge_of_eichler` through `eichlerCorrespondence_of_pointCountLe` — `A` is the family of absolute value `√ℓ`
against which Deligne's sign lemma bounds the Brandt Satake parameters. -/
theorem pointCount_eq_frobenius (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Finite k] [CharP k p]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) :
    ∃ A : Multiset ℂ, (∀ a ∈ A, ‖a‖ = Real.sqrt (Nat.card k)) ∧
      ∀ m : ℕ, 0 < m →
        (WeilConjectures.pointCount p f m : ℂ) = 1 + (Nat.card k : ℂ) ^ m - (A.map (· ^ m)).sum := by
  obtain ⟨P, A, hPz, hP0, hP2, hP1, -, -, hA⟩ :=
    RH.P2M.WeilConjectures.weil_conjectures_curves p k X f hproj
  refine ⟨A 1, fun a ha => ?_, fun m hm => ?_⟩
  · rw [hA 1 le_rfl le_rfl a ha, Real.sqrt_eq_rpow]
    norm_num
  have hEven : (Finset.range (2 * 1 + 1)).filter Even = {0, 2} := by decide
  have hOdd : (Finset.range (2 * 1 + 1)).filter Odd = {1} := by decide
  rw [hEven, hOdd, Finset.prod_insert (by decide), Finset.prod_singleton, Finset.prod_singleton, hP0, hP2] at hPz
  have h := congrArg (PowerSeries.map (algebraMap ℚ ℂ)) hPz
  rw [map_mul, map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe,
    ← Polynomial.polynomial_map_coe, Polynomial.map_map, Polynomial.map_map, Polynomial.map_map,
    show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _,
    (hP1 1 le_rfl le_rfl).1] at h
  have hL : (((1 - Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℂ) : Polynomial ℂ) : PowerSeries ℂ) *
      (((1 - Polynomial.C ((Nat.card k : ℤ) ^ 1) * Polynomial.X : Polynomial ℤ).map (Int.castRingHom ℂ) :
        Polynomial ℂ) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card k : ℂ) * PowerSeries.X) := by
    have hc : ((Nat.card k : Polynomial ℂ) : PowerSeries ℂ) = (Nat.card k : PowerSeries ℂ) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_natCast]
    simp [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_mul, hc]
  have hR : ((((A 1).map fun a => 1 - Polynomial.C a * Polynomial.X).prod : Polynomial ℂ) : PowerSeries ℂ) =
      ((A 1).map fun a => (1 - PowerSeries.C a * PowerSeries.X : PowerSeries ℂ)).prod := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ => ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [hL, hR] at h
  exact RHIntake.ZetaCount.count_eq_of_map_zetaOfCounts_mul (WeilConjectures.pointCount p f) _ (A 1) h hm

/-- For a prime `ℓ`, a finite field `k` of characteristic `ℓ` with `ℓ` elements, a smooth projective geometrically
irreducible curve `f : X ⟶ Spec k` and complex families `α β : κ → ℂ` with
`Re ∑_j (α j ^ n + β j ^ n) ≤ 1 + ℓ ^ n − N_n(X)` for all large `n`: `‖α j‖ ≤ √ℓ`, `‖β j‖ ≤ √ℓ` and
`‖α j + β j‖ ≤ 2√ℓ` for every `j`. Proof path: `pencil_hodge_of_eichler` through
`eichlerCorrespondence_of_pointCountLe` — this is the Ramanujan bound at one Hecke prime, with `α j + β j` the
photon-free Brandt eigenvalues and `X = X₀(q) mod ℓ`. -/
theorem ramanujan_of_pointCount_le (ℓ : ℕ) [Fact ℓ.Prime] (k : Type) [Field k] [Finite k] [CharP k ℓ]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hcard : Nat.card k = ℓ)
    {κ : Type} [Fintype κ] (α β : κ → ℂ)
    (hle : ∀ᶠ n : ℕ in atTop,
      (∑ j, (α j ^ n + β j ^ n)).re ≤ 1 + (ℓ : ℝ) ^ n - (WeilConjectures.pointCount ℓ f n : ℝ)) (j : κ) :
    ‖α j‖ ≤ Real.sqrt ℓ ∧ ‖β j‖ ≤ Real.sqrt ℓ ∧ ‖α j + β j‖ ≤ 2 * Real.sqrt ℓ := by
  classical
  obtain ⟨A, hA, hN⟩ := pointCount_eq_frobenius ℓ k X f hproj
  rw [hcard] at hA hN
  have hsum : ∀ n : ℕ, (A.map (· ^ n)).sum = ∑ x : A, (x : ℂ) ^ n := fun n => by
    rw [Finset.sum_eq_multiset_sum]
    exact (congrArg Multiset.sum (Multiset.map_univ A (· ^ n))).symm
  have h' : ∀ᶠ n : ℕ in atTop, 0 ≤ (∑ x : A, (x : ℂ) ^ n - ∑ i : κ ⊕ κ, (Sum.elim α β i) ^ n).re := by
    filter_upwards [hle, eventually_gt_atTop 0] with n hn hpos
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← Finset.sum_add_distrib, ← hsum]
    have hA' : (A.map (· ^ n)).sum = 1 + (ℓ : ℂ) ^ n - (WeilConjectures.pointCount ℓ f n : ℂ) := by
      rw [hN n hpos]
      ring
    rw [hA', Complex.sub_re]
    have hre : (1 + (ℓ : ℂ) ^ n - (WeilConjectures.pointCount ℓ f n : ℂ)).re =
        1 + (ℓ : ℝ) ^ n - (WeilConjectures.pointCount ℓ f n : ℝ) := by
      simp [← Complex.ofReal_natCast, ← Complex.ofReal_pow]
    rw [hre]
    linarith
  have hb := fun i => Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg
    (a := fun x : A => (x : ℂ)) (Real.sqrt_nonneg _) (fun x => (hA x Multiset.coe_mem).le) h' i
  have h1 : ‖α j‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inl j)
  have h2 : ‖β j‖ ≤ Real.sqrt ℓ := by simpa using hb (Sum.inr j)
  exact ⟨h1, h2, (norm_add_le _ _).trans (by linarith)⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `EichlerShimuraPointCountLe m B primes`: for every `ℓ ∈ primes`, `ℓ` is prime and there are a finite field `k` of
characteristic `ℓ` with `ℓ` elements, a smooth projective geometrically irreducible curve `f : X ⟶ Spec k` and complex
`α j, β j` with `Re ∑_j (α j ^ n + β j ^ n) ≤ 1 + ℓ ^ n − N_n(X)` for all large `n`, every eigenvalue `λ` of `B ℓ` on a
nonzero real `v` with `m ⬝ᵥ v = 0` being `α j + β j` for some `j`. Proof path: the open input of
`eichlerCorrespondence_of_pointCountLe` into `pencil_hodge_of_eichler`; Eichler–Shimura at `ℓ` for `X = X₀(q) mod ℓ`
(`N_n = 1 + ℓ ^ n − ∑_j (α j ^ n + β j ^ n)` over the Satake pairs of the Brandt cusp spectrum) gives it with equality. -/
def EichlerShimuraPointCountLe (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (primes : Set ℕ) : Prop :=
  ∀ ℓ ∈ primes, ∃ (_ : Fact ℓ.Prime) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k ℓ)
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (_ : SmoothOfRelativeDimension 1 f) (_ : GeometricallyIrreducible f),
    WeilConjectures.IsProjectiveOver k f ∧ Nat.card k = ℓ ∧
    ∃ (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ᶠ n : ℕ in atTop,
        (∑ j, (α j ^ n + β j ^ n)).re ≤ 1 + (ℓ : ℝ) ^ n - (WeilConjectures.pointCount ℓ f n : ℝ)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j

/-- `EichlerShimuraPointCount m B primes`: as `EichlerShimuraPointCountLe` with the inequality replaced by
`N_n(X) = 1 + ℓ ^ n − ∑_j (α j ^ n + β j ^ n)` for every `n ≥ 1`. Proof path: the open input of
`eichlerCorrespondence_of_pointCount` into `pencil_hodge_of_eichler`; Eichler–Shimura's point count of `X₀(q) mod ℓ`
through the Brandt cusp spectrum. -/
def EichlerShimuraPointCount (m : ι → ℝ) (B : ℕ → Matrix ι ι ℝ) (primes : Set ℕ) : Prop :=
  ∀ ℓ ∈ primes, ∃ (_ : Fact ℓ.Prime) (k : Type) (_ : Field k) (_ : Finite k) (_ : CharP k ℓ)
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k)) (_ : SmoothOfRelativeDimension 1 f) (_ : GeometricallyIrreducible f),
    WeilConjectures.IsProjectiveOver k f ∧ Nat.card k = ℓ ∧
    ∃ (κ : Type) (_ : Fintype κ) (α β : κ → ℂ),
      (∀ n : ℕ, 0 < n →
        (WeilConjectures.pointCount ℓ f n : ℂ) = 1 + (ℓ : ℂ) ^ n - ∑ j, (α j ^ n + β j ^ n)) ∧
      ∀ (v : ι → ℝ) (lam : ℝ), v ≠ 0 → m ⬝ᵥ v = 0 → B ℓ *ᵥ v = lam • v → ∃ j, (lam : ℂ) = α j + β j

omit [DecidableEq ι] in
/-- `EichlerShimuraPointCount m B primes` implies `EichlerShimuraPointCountLe m B primes`. Proof path:
`eichlerCorrespondence_of_pointCount` into `pencil_hodge_of_eichler` — the equality form of Eichler–Shimura is an
instance of the inequality Deligne's sign lemma needs. -/
theorem EichlerShimuraPointCount.le {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : EichlerShimuraPointCount m B primes) : EichlerShimuraPointCountLe m B primes := by
  intro ℓ hℓ
  obtain ⟨hp, k, hk, hfin, hchar, X, f, hs, hg, hproj, hcard, κ, hκ, α, β, hN, hcover⟩ := h ℓ hℓ
  refine ⟨hp, k, hk, hfin, hchar, X, f, hs, hg, hproj, hcard, κ, hκ, α, β, ?_, hcover⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hS : ∑ j, (α j ^ n + β j ^ n) = 1 + (ℓ : ℂ) ^ n - (WeilConjectures.pointCount ℓ f n : ℂ) := by
    rw [hN n hn]
    ring
  rw [hS]
  simp [← Complex.ofReal_natCast, ← Complex.ofReal_pow]

/-- `EichlerShimuraPointCountLe m B primes` implies `EichlerCorrespondence m B primes`. Proof path:
`pencil_hodge_of_eichler` (`EichlerCorrespondence` gives the Hodge hypothesis of the pencil form
`pencilForm m (2√ℓ) (B ℓ)` at every Hecke prime) — the Weil conjectures for curves and Deligne's sign lemma bound
every photon-free Brandt eigenvalue by `2√ℓ`. -/
theorem eichlerCorrespondence_of_pointCountLe {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : EichlerShimuraPointCountLe m B primes) : EichlerCorrespondence m B primes := by
  refine RHIntake.EichlerRam.eichlerCorrespondence_of_ramanujan fun ℓ hℓ v lam hv hperp hev => ?_
  obtain ⟨_, k, _, _, _, X, f, _, _, hproj, hcard, κ, _, α, β, hle, hcover⟩ := h ℓ hℓ
  obtain ⟨j, hj⟩ := hcover v lam hv hperp hev
  have hb := (ramanujan_of_pointCount_le ℓ k X f hproj hcard α β hle j).2.2
  rw [← hj] at hb
  simpa [Complex.norm_real, Real.norm_eq_abs] using hb

/-- `EichlerShimuraPointCount m B primes` implies `EichlerCorrespondence m B primes`. Proof path:
`pencil_hodge_of_eichler` — Eichler–Shimura's point count at every Hecke prime gives the Ramanujan bound. -/
theorem eichlerCorrespondence_of_pointCount {m : ι → ℝ} {B : ℕ → Matrix ι ι ℝ} {primes : Set ℕ}
    (h : EichlerShimuraPointCount m B primes) : EichlerCorrespondence m B primes :=
  eichlerCorrespondence_of_pointCountLe h.le

/-- For a Brandt level `L` with `EichlerShimuraPointCountLe L.m L.B L.primes` and `ℓ ∈ L.primes`:
`HodgeHyp (pencilForm L.m (2√ℓ) (L.B ℓ)) (fun _ => 1)`. Proof path: `rh_of_cascadeBridge` part (A), the per-level Hodge
input, through `pencil_hodge_of_eichler`. -/
theorem pencil_hodge_of_pointCountLe [Nonempty ι] (L : LevelData ι)
    (h : EichlerShimuraPointCountLe L.m L.B L.primes) (ℓ : ℕ) (hℓ : ℓ ∈ L.primes) :
    RH.WeilCS.HodgeHyp (pencilForm L.m (2 * Real.sqrt ℓ) (L.B ℓ)) (fun _ => 1) :=
  pencil_hodge_of_eichler L (eichlerCorrespondence_of_pointCountLe h) ℓ hℓ

end

end RH.EsTower.WireStacks

#print axioms Stacks.EtaleCohomology.exists_pow_near_one
#print axioms Stacks.EtaleCohomology.norm_le_of_eventually_re_sum_pow_sub_sum_pow_nonneg
#print axioms Stacks.EtaleCohomology.norm_le_pow_of_eventually_re_sum_pow_sub_sum_pow_ge
#print axioms Stacks.EtaleCohomology.norm_le_of_forall_rankin
#print axioms RHIntake.ZetaCount.count_eq_of_map_zetaOfCounts_mul
#print axioms RH.EsTower.WireStacks.pointCount_eq_frobenius
#print axioms RH.EsTower.WireStacks.ramanujan_of_pointCount_le
#print axioms RH.EsTower.WireStacks.EichlerShimuraPointCount.le
#print axioms RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCountLe
#print axioms RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCount
#print axioms RH.EsTower.WireStacks.pencil_hodge_of_pointCountLe
