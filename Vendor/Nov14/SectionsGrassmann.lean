-- VENDORED from intake/raw/plans_2026-11-14/sections/SectionsGrassmann.lean@08e372a9 (whole file; commit 08e372a9, plans 2026-11-14/sections: SectionsGrassmann): the module laid out at Gate A as Plans.Nov14.SectionsGrassmann, minus the
-- declarations frozen in ['Def_U63_SectionsGrassmann'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Mathlib
import Vendor.Nov14.Sections
import Theorems.Thm_RH_BerryKeating_Theta_hasSum_xi_periodized
import Definitions.Def_U63_Sections
import Definitions.Def_U63_SectionsGrassmann

-- rh-lean's own. The Grassmann determinant over a finite set of primes, `∏_{p ∈ S}(1 − D_p)` expanded as the signed sum
-- over the subsets of `S`, applied to the sealed periodized ground state: it returns the ground state plus a tail over the
-- integers with no prime factor in `S`; applied to the regularised state it is a section, its Mellin transform is
-- `∏(1 − p^{−s})` times the sections' `Λ`, and the error of the Euler product at a point of a strip is bounded by the
-- distance from the ground state in the strip's norm.
set_option autoImplicit false
noncomputable section

namespace RH.Sections

open MeasureTheory RH.Thesis.Throat RH.BerryKeating RH.BerryKeating.Theta

/-! ### The Grassmann determinant on functions of the scale -/




/-- `Σ_{T ⊆ S} (−1)^{#T} ∏_{p ∈ T} g(p) = ∏_{p ∈ S} (1 − g(p))`.
Proof path: the signed sum over subsets is the product over the primes, on values, on the pole term and on Mellin transforms. -/
lemma sum_powerset_neg_one_pow_mul_prod_vendored {R : Type*} [CommRing R] (S : Finset ℕ) (g : ℕ → R) :
    ∑ T ∈ S.powerset, (-1 : R) ^ T.card * ∏ p ∈ T, g p = ∏ p ∈ S, (1 - g p) := by
  have h := Finset.prod_add (fun p => -g p) (fun _ => (1 : R)) S
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ p ∈ S, (1 - g p)) = ∏ p ∈ S, (-g p + 1) from Finset.prod_congr rfl (fun p _ => by ring), h]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Finset.prod_neg]

/-- For a set `S` of primes: `Σ_{T ⊆ S, ∏T ∣ N} (−1)^{#T}` is `1` if no prime of `S` divides `N` and `0` otherwise.
Proof path: the sieve identity behind the determinant's action on the Poisson sum. -/
lemma sum_powerset_dvd_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    ∑ T ∈ S.powerset, (if (∏ p ∈ T, p) ∣ N then (-1 : ℝ) ^ T.card else 0)
      = if ∀ p ∈ S, ¬ p ∣ N then 1 else 0 := by
  have hfilter : S.powerset.filter (fun T => (∏ p ∈ T, p) ∣ N) = (S.filter (fun p => p ∣ N)).powerset := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hTS, hdvd⟩ p hp
      exact Finset.mem_filter.mpr ⟨hTS hp, (Finset.dvd_prod_of_mem (fun p => p) hp).trans hdvd⟩
    · intro hT
      refine ⟨fun p hp => (Finset.mem_filter.mp (hT hp)).1, ?_⟩
      exact Finset.prod_primes_dvd N (fun p hp => (hS p (Finset.mem_filter.mp (hT hp)).1).prime)
        (fun p hp => (Finset.mem_filter.mp (hT hp)).2)
  rw [← Finset.sum_filter, hfilter]
  have h := Finset.sum_powerset_neg_one_pow_card (x := S.filter (fun p => p ∣ N))
  have h' : ∑ T ∈ (S.filter (fun p => p ∣ N)).powerset, (-1 : ℝ) ^ T.card
      = if S.filter (fun p => p ∣ N) = ∅ then 1 else 0 := by
    have h2 := congrArg (Int.cast : ℤ → ℝ) h
    push_cast at h2
    exact h2
  rw [h']
  simp only [Finset.filter_eq_empty_iff]

lemma xi_nonneg_vendored (v : ℝ) : 0 ≤ xi v := by unfold xi; positivity

lemma summable_xi_vendored {u : ℝ} (hu : 0 < u) : Summable (fun n : ℕ => xi (((n : ℝ) + 1) * u)) :=
  (hasSum_xi_periodized hu).summable

/-- The Poisson sum at a multiple of the scale is the sum over the multiples: `P₀(q u) = Σ_{q ∣ n} ξ(n u)`. -/
lemma periodized_mul_vendored (q : ℕ) (hq : 0 < q) (u : ℝ) :
    periodized ((q : ℝ) * u) = ∑' n : ℕ, if q ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0 := by
  unfold periodized
  have hpos : ∀ m : ℕ, 1 ≤ (m + 1) * q := fun m => Nat.mul_pos (Nat.succ_pos m) hq
  have hg : Function.Injective (fun m : ℕ => (m + 1) * q - 1) := by
    intro m m' h
    simp only at h
    have h3 : (m + 1) * q = (m' + 1) * q := by have := hpos m; have := hpos m'; omega
    have h4 := Nat.eq_of_mul_eq_mul_right hq h3
    omega
  have hsupp : Function.support (fun n : ℕ => if q ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0)
      ⊆ Set.range (fun m : ℕ => (m + 1) * q - 1) := by
    intro n hn
    simp only [Function.mem_support] at hn
    have hdvd : q ∣ n + 1 := by
      by_contra h
      simp [h] at hn
    obtain ⟨k, hk⟩ := hdvd
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hk; omega
      · exact h
    refine ⟨k - 1, ?_⟩
    simp only
    have h1 : k - 1 + 1 = k := by omega
    rw [h1, mul_comm, ← hk]; omega
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr (fun m => ?_)
  have h1 : (m + 1) * q - 1 + 1 = (m + 1) * q := Nat.sub_add_cancel (hpos m)
  rw [if_pos (by rw [h1]; exact Dvd.intro_left _ rfl)]
  congr 1
  rw [Nat.cast_sub (hpos m)]
  push_cast
  ring

/-- **The Grassmann determinant on the Poisson sum.** For a finite set `S` of primes and `u > 0`:
`Σ_{T ⊆ S} (−1)^{#T} P₀((∏T) u) = Σ_{n ≥ 1, no prime of S divides n} ξ(n u)`.
Proof path: the determinant inverts the Poisson-sum map (whose image is the sections) up to the integers it has not sieved. -/
theorem grass_periodized_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 < u) :
    grass S periodized u = ∑' n : ℕ, if ∀ p ∈ S, ¬ p ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0 := by
  unfold grass
  have hpos : ∀ T ∈ S.powerset, 0 < ∏ p ∈ T, p := fun T hT =>
    Finset.prod_pos (fun p hp => (hS p (Finset.mem_powerset.mp hT hp)).pos)
  have hsum : ∀ q : ℕ, Summable (fun n : ℕ => if q ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0) := fun q =>
    Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [xi_nonneg_vendored _, le_rfl])
      (fun n => by split_ifs; exacts [le_rfl, xi_nonneg_vendored _]) (summable_xi_vendored hu)
  calc ∑ T ∈ S.powerset, (-1 : ℝ) ^ T.card * periodized (((∏ p ∈ T, p : ℕ) : ℝ) * u)
      = ∑ T ∈ S.powerset, ∑' n : ℕ,
          (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0) := by
        refine Finset.sum_congr rfl (fun T hT => ?_)
        rw [periodized_mul_vendored _ (hpos T hT) u, ← tsum_mul_left]
    _ = ∑' n : ℕ, ∑ T ∈ S.powerset,
          (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0) :=
        (Summable.tsum_finsetSum (fun T _ => (hsum _).mul_left _)).symm
    _ = _ := by
        refine tsum_congr (fun n => ?_)
        have h := sum_powerset_dvd_vendored S hS (n + 1)
        have h2 : ∑ T ∈ S.powerset,
            (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0)
            = xi (((n : ℝ) + 1) * u)
              * ∑ T ∈ S.powerset, (if (∏ p ∈ T, p) ∣ n + 1 then (-1 : ℝ) ^ T.card else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun T _ => ?_)
          split_ifs <;> ring
        rw [h2, h]
        split_ifs <;> simp




/-- **The determinant returns the ground state plus the unsieved tail:** `grass S P₀ (u) = ξ(u) + roughTail S u`. -/
theorem grass_periodized_eq_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 < u) :
    grass S periodized u = xi u + roughTail S u := by
  have hsum : Summable (fun n : ℕ => if ∀ p ∈ S, ¬ p ∣ n + 1 then xi (((n : ℝ) + 1) * u) else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exacts [xi_nonneg_vendored _, le_rfl])
      (fun n => by split_ifs; exacts [le_rfl, xi_nonneg_vendored _]) (summable_xi_vendored hu)
  rw [grass_periodized_vendored S hS hu, hsum.tsum_eq_zero_add]
  have h0 : ∀ p ∈ S, ¬ p ∣ 0 + 1 := fun p hp h => (hS p hp).one_lt.ne' (Nat.dvd_one.mp h)
  rw [if_pos h0]
  unfold roughTail
  congr 1
  · norm_num
  · refine tsum_congr (fun m => ?_)
    have h1 : ((((m + 1 : ℕ) : ℝ)) + 1) = (m : ℝ) + 2 := by push_cast; ring
    rw [h1]

/-- If `S` holds every prime `≤ P`, the tail is at most `e^{−(π/2) P² u²} · P₀(u/√2)`: above the scale `1/P` the
determinant returns the ground state up to a Gaussian factor.
Proof path: locates the determinant's error at scales below `1/P`. -/
theorem roughTail_le_vendored (S : Finset ℕ) (P : ℕ) (hP : ∀ p : ℕ, p.Prime → p ≤ P → p ∈ S) {u : ℝ} (hu : 0 < u) :
    roughTail S u ≤ Real.exp (-(Real.pi / 2) * (P : ℝ) ^ 2 * u ^ 2) * periodized (u / Real.sqrt 2) := by
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hv : 0 < u / Real.sqrt 2 := div_pos hu hs2
  have hv2 : (u / Real.sqrt 2) ^ 2 = u ^ 2 / 2 := by rw [div_pow, Real.sq_sqrt two_pos.le]
  generalize hvdef : u / Real.sqrt 2 = v at hv hv2 ⊢
  generalize hE : Real.exp (-(Real.pi / 2) * (P : ℝ) ^ 2 * u ^ 2) = E
  have hEpos : 0 < E := by rw [← hE]; exact Real.exp_pos _
  have hrough : ∀ m : ℕ, (∀ p ∈ S, ¬ p ∣ m + 2) → P < m + 2 := by
    intro m hm
    by_contra hle
    rw [not_lt] at hle
    have hpr : (m + 2).minFac.Prime := Nat.minFac_prime (by omega)
    have hle2 : (m + 2).minFac ≤ P := (Nat.minFac_le (by omega)).trans hle
    exact hm _ (hP _ hpr hle2) (Nat.minFac_dvd _)
  have hshift : Summable (fun m : ℕ => xi ((((m + 1 : ℕ) : ℝ) + 1) * v)) :=
    (summable_nat_add_iff 1).mpr (summable_xi_vendored hv)
  have hterm : ∀ m : ℕ, (if ∀ p ∈ S, ¬ p ∣ m + 2 then xi (((m : ℝ) + 2) * u) else 0)
      ≤ E * xi ((((m + 1 : ℕ) : ℝ) + 1) * v) := by
    intro m
    have hc : ((((m + 1 : ℕ) : ℝ)) + 1) = (m : ℝ) + 2 := by push_cast; ring
    rw [hc]
    split_ifs with h
    · have hPm : (P : ℝ) ≤ (m : ℝ) + 2 := by exact_mod_cast (hrough m h).le
      have hsq : (P : ℝ) ^ 2 ≤ ((m : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg P) hPm 2
      have h3 : 0 ≤ Real.pi * u ^ 2 * (((m : ℝ) + 2) ^ 2 - (P : ℝ) ^ 2) :=
        mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg u)) (sub_nonneg.mpr hsq)
      have key : Real.exp (-Real.pi * (((m : ℝ) + 2) * u) ^ 2) ≤ E * Real.exp (-Real.pi * (((m : ℝ) + 2) * v) ^ 2) := by
        rw [← hE, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [mul_pow, mul_pow, hv2]
        nlinarith [h3]
      unfold xi
      calc (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (((m : ℝ) + 2) * u) ^ 2)
          ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (E * Real.exp (-Real.pi * (((m : ℝ) + 2) * v) ^ 2)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = E * ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (((m : ℝ) + 2) * v) ^ 2)) := by ring
    · exact mul_nonneg hEpos.le (xi_nonneg_vendored _)
  have hL : Summable (fun m : ℕ => if ∀ p ∈ S, ¬ p ∣ m + 2 then xi (((m : ℝ) + 2) * u) else 0) :=
    Summable.of_nonneg_of_le (fun m => by split_ifs; exacts [xi_nonneg_vendored _, le_rfl]) hterm (hshift.mul_left E)
  calc roughTail S u ≤ ∑' m : ℕ, E * xi ((((m + 1 : ℕ) : ℝ) + 1) * v) :=
        hL.tsum_le_tsum hterm (hshift.mul_left E)
    _ = E * ∑' m : ℕ, xi ((((m + 1 : ℕ) : ℝ) + 1) * v) := tsum_mul_left
    _ ≤ E * periodized v := by
        refine mul_le_mul_of_nonneg_left ?_ hEpos.le
        have h := (summable_xi_vendored hv).tsum_eq_zero_add
        unfold periodized
        rw [h]
        linarith [xi_nonneg_vendored ((((0 : ℕ) : ℝ) + 1) * v)]

/-! ### The pole term, the regularised state, and the sections -/

/-- On the pole term the determinant is the scalar `∏_{p ∈ S}(1 − 1/p)`. -/
theorem grass_poleTerm_vendored (S : Finset ℕ) (u : ℝ) :
    grass S poleTerm u = poleTerm u * ∏ p ∈ S, (1 - ((p : ℝ))⁻¹) := by
  unfold grass poleTerm
  rw [← sum_powerset_neg_one_pow_mul_prod_vendored S (fun p => ((p : ℝ))⁻¹), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun T _ => ?_)
  rw [Nat.cast_prod, mul_inv, ← Finset.prod_inv_distrib]
  ring

lemma grass_sub_vendored (S : Finset ℕ) (f g : ℝ → ℝ) (u : ℝ) :
    grass S (fun v => f v - g v) u = grass S f u - grass S g u := by
  unfold grass
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun T _ => by ring)

/-- **The determinant on the sections' generator:** for a finite set `S` of primes and `u > 0`,
`grass S P (u) − ξ(u) = roughTail S u − (2^{1/4}/(2u)) ∏_{p ∈ S}(1 − 1/p)`: the unsieved tail minus the pole's tail.
Proof path: the two errors of the determinant as an approximation of the ground state by a section. -/
theorem grass_periodizedReg_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {u : ℝ} (hu : 0 < u) :
    grass S periodizedReg u - xi u = roughTail S u - poleTerm u * ∏ p ∈ S, (1 - ((p : ℝ))⁻¹) := by
  have h : periodizedReg = fun v => periodized v - poleTerm v := rfl
  rw [h, grass_sub_vendored, grass_periodized_eq_vendored S hS hu, grass_poleTerm_vendored]
  ring

/-- The determinant applied to the sections' generator is a section. -/
theorem grass_mem_sections_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : grass S periodizedReg ∈ sections := by
  have hfun : grass S periodizedReg = ∑ T ∈ S.powerset,
      ((-1 : ℝ) ^ T.card * Real.exp (-(Real.log ((∏ p ∈ T, p : ℕ) : ℝ) / 2)))
        • dilate (Real.log ((∏ p ∈ T, p : ℕ) : ℝ)) periodizedReg := by
    funext u
    rw [Finset.sum_apply]
    unfold grass
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hq : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun p hp => (hS p (Finset.mem_powerset.mp hT hp)).pos)
    simp only [Pi.smul_apply, smul_eq_mul, dilate]
    rw [Real.exp_log hq, mul_assoc, ← mul_assoc (Real.exp _) (Real.exp _), ← Real.exp_add]
    simp
  rw [hfun]
  exact Submodule.sum_mem _ (fun T _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))

/-! ### Mellin transforms -/

lemma hasMellin_finset_sum_vendored {ι : Type*} (t : Finset ι) (F : ι → ℝ → ℂ) (m : ι → ℂ) {s : ℂ}
    (h : ∀ i ∈ t, HasMellin (F i) s (m i)) : HasMellin (fun u => ∑ i ∈ t, F i u) s (∑ i ∈ t, m i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨?_, ?_⟩
    · simp [MellinConvergent]
    · simp [mellin]
  | insert i t hi ih =>
    have h1 := h i (Finset.mem_insert_self i t)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    have h3 := hasMellin_add h1.1 h2.1
    rw [h1.2, h2.2] at h3
    simp only [Finset.sum_insert hi]
    exact h3

lemma natCast_prod_cpow_vendored (T : Finset ℕ) (z : ℂ) :
    (((∏ p ∈ T, p : ℕ) : ℂ)) ^ z = ∏ p ∈ T, ((p : ℕ) : ℂ) ^ z := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert p T hp ih =>
    rw [Finset.prod_insert hp, Finset.prod_insert hp, Nat.cast_mul, Complex.natCast_mul_natCast_cpow, ih]

/-- **The determinant's Mellin transform is the Euler product's inverse factor.** If `f` has Mellin transform `m` at `s`,
then `grass S f` has Mellin transform `∏_{p ∈ S}(1 − p^{−s}) · m` there.
Proof path: on Mellin transforms the Grassmann determinant is the finite Euler product `∏(1 − p^{−s})`. -/
theorem hasMellin_grass_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {f : ℝ → ℝ} {s m : ℂ}
    (hf : HasMellin (fun u => ((f u : ℝ) : ℂ)) s m) :
    HasMellin (fun u => ((grass S f u : ℝ) : ℂ)) s ((∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))) * m) := by
  have hT : ∀ T ∈ S.powerset,
      HasMellin (fun u => (((-1 : ℝ) ^ T.card * f (((∏ p ∈ T, p : ℕ) : ℝ) * u) : ℝ) : ℂ)) s
        (((-1 : ℂ) ^ T.card * ∏ p ∈ T, ((p : ℕ) : ℂ) ^ (-s)) * m) := by
    intro T hT
    have hq : (0 : ℝ) < ((∏ p ∈ T, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos (fun p hp => (hS p (Finset.mem_powerset.mp hT hp)).pos)
    have h1 : MellinConvergent (fun u => ((f (((∏ p ∈ T, p : ℕ) : ℝ) * u) : ℝ) : ℂ)) s :=
      (MellinConvergent.comp_mul_left (f := fun u => ((f u : ℝ) : ℂ)) hq).mpr hf.1
    have h2 : mellin (fun u => ((f (((∏ p ∈ T, p : ℕ) : ℝ) * u) : ℝ) : ℂ)) s
        = ((((∏ p ∈ T, p : ℕ) : ℝ) : ℂ)) ^ (-s) • m := by
      rw [← hf.2]; exact mellin_comp_mul_left (fun u => ((f u : ℝ) : ℂ)) s hq
    have he : (fun u => (((-1 : ℝ) ^ T.card * f (((∏ p ∈ T, p : ℕ) : ℝ) * u) : ℝ) : ℂ))
        = fun u => ((-1 : ℂ) ^ T.card) • ((f (((∏ p ∈ T, p : ℕ) : ℝ) * u) : ℝ) : ℂ) := by
      funext u; push_cast; simp [smul_eq_mul]
    rw [he]
    refine ⟨h1.const_smul _, ?_⟩
    rw [mellin_const_smul, h2, Complex.ofReal_natCast, natCast_prod_cpow_vendored]
    simp [smul_eq_mul, mul_assoc]
  have hsum := hasMellin_finset_sum_vendored S.powerset _ _ hT
  have hfun : (fun u => ((grass S f u : ℝ) : ℂ))
      = fun u => ∑ T ∈ S.powerset, (((-1 : ℝ) ^ T.card * f (((∏ p ∈ T, p : ℕ) : ℝ) * u) : ℝ) : ℂ) := by
    funext u; unfold grass; push_cast; rfl
  rw [hfun, ← sum_powerset_neg_one_pow_mul_prod_vendored S (fun p => ((p : ℕ) : ℂ) ^ (-s)), Finset.sum_mul]
  exact hsum

/-- **The section's distance to the ground state, on Mellin transforms.** For `0 < Re s < 1` and a finite set `S` of
primes, `grass S P − ξ` has Mellin transform `(2^{1/4}/2) Γℝ(s) (ζ(s) ∏_{p ∈ S}(1 − p^{−s}) − 1)`.
Proof path: the sections door's distance is the distance of `ζ` times the Grassmann product from `1`. -/
theorem hasMellin_grass_sub_xi_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasMellin (fun u => ((grass S periodizedReg u - xi u : ℝ) : ℂ)) s
      ((((2 : ℝ) ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * Complex.Gammaℝ s
        * (riemannZeta s * (∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))) - 1)) := by
  have hG := hasMellin_grass_vendored S hS (hasMellin_periodizedReg h0 h1)
  have hxi : MellinConvergent (fun u => ((xi u : ℝ) : ℂ)) s :=
    (mellin_bound_vendored (a := s.re / 2) (b := (s.re + 1) / 2) (by linarith) (by linarith)
      (tame_xi_vendored.finiteNorm_vendored (by linarith) (by linarith) (by linarith) (by linarith))).1
  have hsub := hasMellin_sub hG.1 hxi
  rw [hG.2, mellin_xi h0] at hsub
  have hfun : (fun u => ((grass S periodizedReg u : ℝ) : ℂ) - ((xi u : ℝ) : ℂ))
      = fun u => ((grass S periodizedReg u - xi u : ℝ) : ℂ) := by funext u; push_cast; ring
  rw [hfun] at hsub
  have hΛ : completedRiemannZeta s = riemannZeta s * Complex.Gammaℝ s := by
    have hne : s ≠ 0 := by
      intro h; rw [h] at h0; simp at h0
    rw [riemannZeta_def_of_ne_zero hne, div_mul_cancel₀ _ (Complex.Gammaℝ_ne_zero_of_re_pos h0)]
  refine ⟨hsub.1, ?_⟩
  rw [hsub.2, hΛ]
  push_cast
  ring

/-- **The Euler product's error is bounded by the sections' distance.** For `0 < a < Re s < b < 1` and a finite set
`S` of primes: `|(2^{1/4}/2) Γℝ(s)|² · |ζ(s) ∏_{p ∈ S}(1 − p^{−s}) − 1|² ≤ (1/(2(σ−a)) + 1/(2(b−σ))) · ‖grass S P − ξ‖²`.
Proof path: an unconditional inequality between the Grassmann product's error at a point and the door's distance. -/
theorem euler_error_le_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {a b : ℝ} {s : ℂ} (ha0 : 0 < a) (ha : a < s.re)
    (hb : s.re < b) (hb1 : b < 1) :
    ‖(((2 : ℝ) ^ (1 / 4 : ℝ) / 2 : ℝ) : ℂ) * Complex.Gammaℝ s
        * (riemannZeta s * (∏ p ∈ S, (1 - ((p : ℕ) : ℂ) ^ (-s))) - 1)‖ ^ 2
      ≤ mass a b s.re * normSq a b (fun u => grass S periodizedReg u - xi u) := by
  have hfin := finiteNorm_section_sub_xi_vendored (grass_mem_sections_vendored S hS) ha0 (by linarith) (by linarith) hb1
  have hbd := (mellin_bound_vendored ha hb hfin).2
  rwa [(hasMellin_grass_sub_xi_vendored S hS (by linarith) (by linarith)).2] at hbd

/-- **The certificate with the determinant.** For `0 < a < Re s < b < 1`: a finite set `S` of primes with
`mass · ‖grass S P − ξ‖² < |2^{1/4} Γℝ(s)/2|²` proves `ζ(s) ≠ 0`.
Proof path: the sections door's finite test with the Grassmann determinant as the section. -/
theorem zeta_ne_zero_of_grass_close_vendored (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) {a b : ℝ} {s : ℂ} (ha0 : 0 < a)
    (ha : a < s.re) (hb : s.re < b) (hb1 : b < 1)
    (hlt : mass a b s.re * normSq a b (fun u => grass S periodizedReg u - xi u)
      < ‖((2 ^ (1 / 4 : ℝ) : ℝ) : ℂ) * (Complex.Gammaℝ s / 2)‖ ^ 2) : riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_section_close_xi_vendored ha0 ha hb hb1 (grass_mem_sections_vendored S hS) hlt

end RH.Sections

#print axioms RH.Sections.grass_periodized_vendored
#print axioms RH.Sections.grass_periodized_eq_vendored
#print axioms RH.Sections.roughTail_le_vendored
#print axioms RH.Sections.grass_periodizedReg_vendored
#print axioms RH.Sections.grass_mem_sections_vendored
#print axioms RH.Sections.hasMellin_grass_vendored
#print axioms RH.Sections.hasMellin_grass_sub_xi_vendored
#print axioms RH.Sections.euler_error_le_vendored
#print axioms RH.Sections.zeta_ne_zero_of_grass_close_vendored
