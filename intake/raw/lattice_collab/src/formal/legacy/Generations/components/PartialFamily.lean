import Mathlib

open Complex Finset

namespace Generations

/-!
# The partial family: desert signs free, everything else averaged (2026-10-29 (51))

Desert primes `D`. Averaging the full family over the signs of every prime outside `D` keeps exactly the integers whose
non-desert part is a square (`lam_avg` applied outside `D`). The members of the **partial family** are therefore

  `F_ε = Σ_{n ≤ N, non-desert part a square} λ_ε(n)·n^{−w}`,  `ε : D → Bool`  (`partialMember`).

* **`partial_fiber`**, **`partial_family_walsh`**: every member splits exactly over the squarefree desert kernels
  `q_T = ∏_{p∈T} p`, `T ⊆ D`:
    `F_ε = Σ_T walsh_T(ε)·q_T^{−w}·Σ_{m ≤ √(N/q_T)} m^{−2w}`.
  At `w = ¼ + it/2`: `q_T^{−w} = q_T^{−¼}·q_T^{−it/2}` (the kernel's half-clock) and the inner sum is ζ's own partial sum
  `Z_M(t) = Σ_{m≤M} m^{−½−it}` at length `M = √(N/q_T)`. For a single desert prime `T = {p}` that is the gate's half-clock
  vector reweighted by `Z_{√(N/p)}(t)`: the desert prime is coupled to the cut through ζ's sum stopped short by `√p`.
* **`partial_family_avg`**: `Σ_ε F_ε = 2^{|D|}·Σ_{m≤√N} m^{−2w}`, the Riemann–Siegel main sum at `N = ⌊t/2π⌋`.
* **`partial_family_sq`**: `Σ_ε F_ε² = 2^{|D|} Σ_T B_T²` (the family's flattening, kernel by kernel).
* **`partial_family_opposite`**: `Σ_ε F_ε·F_{−ε} = 2^{|D|} Σ_T (−1)^{|T|} B_T²`, the Möbius-signed kernel sum.
* `cpow_quarter_half`: at `w = ¼ + it/2`, `p^{−w} = p^{−¼}·p^{−it/2}`, so each kernel factor is the size quarter-power times
  the kernel's half-clock.
-/

/-- The squarefree kernel `∏_{p∈T} p` of a set of desert primes. -/
def kernelOf {D : Finset ℕ} (T : Finset D) : ℕ := ∏ x ∈ T, (x : ℕ)

lemma kernelOf_pos {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (T : Finset D) : 0 < kernelOf T :=
  Finset.prod_pos fun (x : D) _ => (hD x.1 x.2).pos

lemma kernelOf_factorization_mem {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (T : Finset D) (x : D) :
    (kernelOf T).factorization x = if x ∈ T then 1 else 0 := by
  unfold kernelOf
  rw [Nat.factorization_prod (fun (y : D) _ => (hD y.1 y.2).ne_zero), Finsupp.finset_sum_apply]
  rw [Finset.sum_congr rfl (fun (y : D) _ => by rw [(hD y.1 y.2).factorization, Finsupp.single_apply])]
  simp only [Subtype.coe_inj]
  rw [Finset.sum_ite_eq']

lemma kernelOf_factorization_out {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (T : Finset D) {p : ℕ} (hp : p ∉ D) :
    (kernelOf T).factorization p = 0 := by
  unfold kernelOf
  rw [Nat.factorization_prod (fun (y : D) _ => (hD y.1 y.2).ne_zero), Finsupp.finset_sum_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [(hD y.1 y.2).factorization, Finsupp.single_apply, if_neg]
  intro h; exact hp (h ▸ y.2)

open scoped Classical in
/-- The partial-family member of the desert solution `ε`. -/
noncomputable def partialMember (D : Finset ℕ) (N : ℕ) (w : ℂ) (ε : D → Bool) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p, p ∉ D → Even (n.factorization p)),
    lam ε n * ((n : ℝ) : ℂ) ^ (-w)

open scoped Classical in
/-- **The kernel fibres:** the integers `n ≤ N` with square non-desert part and desert kernel `T` are exactly
`q_T·m²`, `1 ≤ m ≤ √(N/q_T)`. -/
theorem partial_fiber {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (N : ℕ) (T : Finset D) :
    ((Finset.Icc 1 N).filter (fun n => ∀ p, p ∉ D → Even (n.factorization p))).filter
        (fun n => oddSet n = T) =
      (Finset.Icc 1 (Nat.sqrt (N / kernelOf T))).image (fun m => kernelOf T * m ^ 2) := by
  have hq0 := kernelOf_pos hD T
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨h1, hN⟩, hU⟩, hT⟩
    have hn0 : n ≠ 0 := by omega
    have hodd : ∀ x : D, Odd (n.factorization x) ↔ x ∈ T := by
      intro x; rw [← hT]; simp [oddSet]
    have hle : (kernelOf T).factorization ≤ n.factorization := by
      intro p
      by_cases hp : p ∈ D
      · have hq := kernelOf_factorization_mem hD T ⟨p, hp⟩
        simp only at hq
        rw [hq]
        split_ifs with hx
        · obtain ⟨k, hk⟩ := (hodd ⟨p, hp⟩).mpr hx
          simp only at hk
          omega
        · exact Nat.zero_le _
      · rw [kernelOf_factorization_out hD T hp]; exact Nat.zero_le _
    obtain ⟨k, hk⟩ := (Nat.factorization_le_iff_dvd hq0.ne' hn0).mp hle
    have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
    have hsplit : ∀ p, n.factorization p = (kernelOf T).factorization p + k.factorization p := by
      intro p; rw [hk, Nat.factorization_mul hq0.ne' hk0, Finsupp.add_apply]
    have hkf : ∀ p, Even (k.factorization p) := by
      intro p
      by_cases hp : p ∈ D
      · have hq := kernelOf_factorization_mem hD T ⟨p, hp⟩
        simp only at hq
        have hs := hsplit p
        by_cases hx : (⟨p, hp⟩ : D) ∈ T
        · rw [if_pos hx] at hq
          have ho := (hodd ⟨p, hp⟩).mpr hx
          simp only at ho
          rw [hs, hq] at ho
          rcases Nat.even_or_odd (k.factorization p) with he | ho'
          · exact he
          · exfalso
            obtain ⟨a, ha⟩ := ho; obtain ⟨b, hb⟩ := ho'; omega
        · rw [if_neg hx] at hq
          have he : ¬ Odd (n.factorization p) := fun h => hx ((hodd ⟨p, hp⟩).mp h)
          rw [Nat.not_odd_iff_even, hs, hq, zero_add] at he
          exact he
      · have he := hU p hp
        rw [hsplit p, kernelOf_factorization_out hD T hp, zero_add] at he
        exact he
    obtain ⟨m, hm⟩ := exists_sq_of_even_factorization hk0 hkf
    refine ⟨m, ⟨?_, ?_⟩, by rw [hk, hm]⟩
    · rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hm; exact absurd hm.symm hk0
      · exact h0
    · apply Nat.le_sqrt'.mpr
      rw [Nat.le_div_iff_mul_le hq0, hm, mul_comm, ← hk]
      exact hN
  · rintro ⟨m, ⟨hm1, hm⟩, rfl⟩
    have hm2 : m ^ 2 ≤ N / kernelOf T := Nat.le_sqrt'.mp hm
    have hqm : kernelOf T * m ^ 2 ≤ N := by
      have := (Nat.le_div_iff_mul_le hq0).mp hm2; rw [mul_comm]; exact this
    have hm0 : m ^ 2 ≠ 0 := by positivity
    refine ⟨⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hq0.ne' hm0), hqm⟩, ?_⟩, ?_⟩
    · intro p hp
      rw [Nat.factorization_mul hq0.ne' hm0, Finsupp.add_apply, kernelOf_factorization_out hD T hp, zero_add]
      exact even_factorization_sq m p
    · ext x
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [Nat.factorization_mul hq0.ne' hm0, Finsupp.add_apply, kernelOf_factorization_mem hD T x]
      have he := even_factorization_sq m x
      split_ifs with hx
      · simp only [hx, iff_true]; exact he.one_add
      · simp only [hx, iff_false, zero_add]; exact Nat.not_odd_iff_even.mpr he

/-- **Every member of the partial family splits exactly over the squarefree desert kernels.** -/
theorem partial_family_walsh {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (N : ℕ) (w : ℂ) (ε : D → Bool) :
    partialMember D N w ε = ∑ T : Finset D, walsh T ε *
      ((((kernelOf T : ℕ) : ℝ) : ℂ) ^ (-w) *
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt (N / kernelOf T)), ((m : ℝ) : ℂ) ^ (-(2 * w))) := by
  unfold partialMember
  rw [← Finset.sum_fiberwise _ (fun n => (oddSet n : Finset D))]
  refine Finset.sum_congr rfl fun T _ => ?_
  have hq0 := kernelOf_pos hD T
  rw [Finset.sum_congr rfl (fun n hn => by rw [lam_eq_walsh, (Finset.mem_filter.mp hn).2]), ← Finset.mul_sum,
    partial_fiber hD N T, Finset.sum_image]
  · congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (((kernelOf T * m ^ 2 : ℕ) : ℝ) : ℂ) = (((kernelOf T : ℕ) : ℝ) : ℂ) * (((m ^ 2 : ℕ) : ℝ) : ℂ) by
      push_cast; ring, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      natCast_sq_cpow]
    congr 2; ring
  · intro x _ y _ hxy
    have := Nat.eq_of_mul_eq_mul_left hq0 hxy
    exact Nat.pow_left_injective two_ne_zero this

lemma walsh_empty {ι : Type*} (ε : ι → Bool) : walsh (∅ : Finset ι) ε = 1 := by simp [walsh]

lemma walsh_not {ι : Type*} (T : Finset ι) (ε : ι → Bool) :
    walsh T (fun i => !ε i) = (-1) ^ T.card * walsh T ε := by
  unfold walsh
  simp only [sg_not]
  rw [Finset.prod_neg]

/-- **The partial family averages to the Riemann–Siegel main sum.** -/
theorem partial_family_avg {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (N : ℕ) (w : ℂ) :
    ∑ ε : D → Bool, partialMember D N w ε =
      2 ^ D.card * ∑ m ∈ Finset.Icc 1 (Nat.sqrt N), ((m : ℝ) : ℂ) ^ (-(2 * w)) := by
  simp only [partial_family_walsh hD N w]
  rw [Finset.sum_comm]
  have h : ∀ T : Finset D, ∑ ε : D → Bool, walsh T ε = if T = ∅ then 2 ^ D.card else 0 := by
    intro T
    have := walsh_orth T ∅
    simp only [walsh_empty, mul_one, Fintype.card_coe] at this
    exact this
  simp only [← Finset.sum_mul, h, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp [kernelOf]

/-- **The flattening of the partial family, kernel by kernel.** -/
theorem partial_family_sq {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (N : ℕ) (w : ℂ) :
    ∑ ε : D → Bool, partialMember D N w ε ^ 2 =
      2 ^ D.card * ∑ T : Finset D, ((((kernelOf T : ℕ) : ℝ) : ℂ) ^ (-w) *
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt (N / kernelOf T)), ((m : ℝ) : ℂ) ^ (-(2 * w))) ^ 2 := by
  simp only [sq, partial_family_walsh hD N w]
  rw [walsh_parseval, Fintype.card_coe]

/-- **Opposite solutions pair through the Möbius sign of the kernel.** -/
theorem partial_family_opposite {D : Finset ℕ} (hD : ∀ p ∈ D, p.Prime) (N : ℕ) (w : ℂ) :
    ∑ ε : D → Bool, partialMember D N w ε * partialMember D N w (fun p => !ε p) =
      2 ^ D.card * ∑ T : Finset D, (-1) ^ T.card * ((((kernelOf T : ℕ) : ℝ) : ℂ) ^ (-w) *
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt (N / kernelOf T)), ((m : ℝ) : ℂ) ^ (-(2 * w))) ^ 2 := by
  simp only [partial_family_walsh hD N w, walsh_not]
  have : ∀ ε : D → Bool, (∑ T : Finset D, (-1) ^ T.card * walsh T ε *
      ((((kernelOf T : ℕ) : ℝ) : ℂ) ^ (-w) *
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt (N / kernelOf T)), ((m : ℝ) : ℂ) ^ (-(2 * w)))) =
      ∑ T : Finset D, walsh T ε * ((-1) ^ T.card * ((((kernelOf T : ℕ) : ℝ) : ℂ) ^ (-w) *
        ∑ m ∈ Finset.Icc 1 (Nat.sqrt (N / kernelOf T)), ((m : ℝ) : ℂ) ^ (-(2 * w)))) := by
    intro ε; refine Finset.sum_congr rfl fun T _ => ?_; ring
  simp only [this]
  rw [walsh_parseval, Fintype.card_coe]
  congr 1
  refine Finset.sum_congr rfl fun T _ => ?_
  ring

/-- At `w = ¼ + it/2`, `p^{−w} = p^{−¼}·p^{−it/2}`: the size quarter-power times the half-clock. -/
theorem cpow_quarter_half {p : ℝ} (hp : 0 < p) (t : ℝ) :
    (p : ℂ) ^ (-((1 / 4 : ℂ) + t / 2 * I)) = ((p ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) * halfClockU t (Real.log p) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le,
    Real.rpow_def_of_pos hp, Complex.ofReal_exp]
  unfold halfClockU
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

end Generations
