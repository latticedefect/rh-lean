import OriginalRootPower

/-!
The partial desert fibers at every positive root degree.  The residues are
the actual natural-number prime exponents, and the finite cutoff is exact.
This is a structural arithmetic identity, not an estimate for a signed sum.
-/
namespace DesertRoot
open Finset

/-- The degree-reduced desert kernel attached to a residue at each desert prime. -/
def residueKernel {D : Finset ℕ} {d : ℕ} (r : D → Fin d) : ℕ :=
  ∏ p : D, (p : ℕ) ^ (r p : ℕ)

theorem residueKernel_pos {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (r : D → Fin d) : 0 < residueKernel r := by
  exact Finset.prod_pos fun p _ => pow_pos (hD p.val p.property).pos _

theorem residueKernel_factorization_mem {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (r : D → Fin d) (p : D) :
    (residueKernel r).factorization p = (r p : ℕ) := by
  unfold residueKernel
  rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hD q.val q.property).ne_zero),
    Finsupp.finset_sum_apply]
  rw [Finset.sum_congr rfl (fun q _ => by
    rw [(hD q.val q.property).factorization_pow, Finsupp.single_apply])]
  simp only [Subtype.coe_inj]
  rw [Finset.sum_ite_eq']
  simp

theorem residueKernel_factorization_out {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (r : D → Fin d) {p : ℕ} (hp : p ∉ D) :
    (residueKernel r).factorization p = 0 := by
  unfold residueKernel
  rw [Nat.factorization_prod (fun q _ => pow_ne_zero _ (hD q.val q.property).ne_zero),
    Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro q _
  rw [(hD q.val q.property).factorization_pow, Finsupp.single_apply, if_neg]
  intro h
  exact hp (h ▸ q.property)

theorem residueKernel_injective {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) :
    Function.Injective (residueKernel (D := D) (d := d)) := by
  intro r s hrs
  funext p
  apply Fin.ext
  have h := congrArg (fun n : ℕ => n.factorization p) hrs
  simpa only [residueKernel_factorization_mem hD] using h

/-- Outside the desert all exponents are divisible by d; inside it they have
the prescribed residues. Positivity of the integer is stated separately. -/
def ResidueFiber {D : Finset ℕ} {d : ℕ} (r : D → Fin d) (n : ℕ) : Prop :=
  (∀ p, p ∉ D → d ∣ n.factorization p) ∧
    ∀ p : D, n.factorization p % d = (r p : ℕ)

theorem residueFiber_mul_pow {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (r : D → Fin d) {m : ℕ} (hm : 1 ≤ m) :
    ResidueFiber r (residueKernel r * m ^ d) := by
  have hq := (residueKernel_pos hD r).ne'
  have hm0 : m ^ d ≠ 0 := pow_ne_zero _ (by omega)
  constructor
  · intro p hp
    rw [Nat.factorization_mul hq hm0, Finsupp.add_apply,
      residueKernel_factorization_out hD r hp, zero_add,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact dvd_mul_right d _
  · intro p
    rw [Nat.factorization_mul hq hm0, Finsupp.add_apply,
      residueKernel_factorization_mem hD r p,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    simp [Nat.add_mod, Nat.mod_eq_of_lt (r p).isLt]

/-- Every positive integer in one partial residue fiber is exactly its
desert kernel times a positive d-th power. -/
theorem residueFiber_iff {D : Finset ℕ} {d n : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (hn : 1 ≤ n) (r : D → Fin d) :
    ResidueFiber r n ↔ ∃ m : ℕ, 1 ≤ m ∧ n = residueKernel r * m ^ d := by
  constructor
  · rintro ⟨hout, hin⟩
    have hq := residueKernel_pos hD r
    have hn0 : n ≠ 0 := by omega
    have hle : (residueKernel r).factorization ≤ n.factorization := by
      intro p
      by_cases hp : p ∈ D
      · rw [residueKernel_factorization_mem hD r ⟨p,hp⟩]
        rw [← hin ⟨p,hp⟩]
        exact Nat.mod_le _ _
      · rw [residueKernel_factorization_out hD r hp]
        exact Nat.zero_le _
    obtain ⟨k,hk⟩ := (Nat.factorization_le_iff_dvd hq.ne' hn0).mp hle
    have hk0 : k ≠ 0 := by
      intro hk0
      rw [hk0, mul_zero] at hk
      exact hn0 hk
    have hsplit : ∀ p, n.factorization p =
        (residueKernel r).factorization p + k.factorization p := by
      intro p
      rw [hk, Nat.factorization_mul hq.ne' hk0, Finsupp.add_apply]
    have hkdiv : ∀ p, d ∣ k.factorization p := by
      intro p
      by_cases hp : p ∈ D
      · have h := hin ⟨p,hp⟩
        rw [hsplit p, residueKernel_factorization_mem hD r ⟨p,hp⟩] at h
        apply Nat.modEq_zero_iff_dvd.mp
        apply Nat.ModEq.add_left_cancel' (r ⟨p,hp⟩ : ℕ)
        simpa only [Nat.ModEq, add_zero, Nat.mod_eq_of_lt (r ⟨p,hp⟩).isLt] using h
      · have h := hout p hp
        rwa [hsplit p, residueKernel_factorization_out hD r hp, zero_add] at h
    obtain ⟨m,hm⟩ := Generations.exists_pow_of_dvd_factorization hk0 hkdiv
    refine ⟨m, ?_, ?_⟩
    · by_contra h
      have hm0 : m = 0 := by omega
      rw [hm0, zero_pow hd.ne'] at hm
      exact hk0 hm.symm
    · rw [hk, hm]
  · rintro ⟨m,hm,rfl⟩
    exact residueFiber_mul_pow hD r hm

theorem residueFiber_unique {D : Finset ℕ} {d n : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (hn : 1 ≤ n)
    (r : D → Fin d) (hr : ResidueFiber r n) :
    ∃! m : ℕ, 1 ≤ m ∧ n = residueKernel r * m ^ d := by
  obtain ⟨m,hm,heq⟩ := (residueFiber_iff hD hd hn r).mp hr
  refine ⟨m, ⟨hm,heq⟩, ?_⟩
  intro k hk
  apply Nat.pow_left_injective hd.ne'
  exact Nat.eq_of_mul_eq_mul_left (residueKernel_pos hD r) (hk.2.symm.trans heq)

open scoped Classical in
/-- The exact finite partial fiber, retaining the shortened cutoff N/q_r. -/
theorem partial_root_fiber {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (N : ℕ) (r : D → Fin d) :
    (Finset.Icc 1 N).filter (ResidueFiber r) =
      ((Finset.Icc 1 N).filter (fun m => m ^ d ≤ N / residueKernel r)).image
        (fun m => residueKernel r * m ^ d) := by
  have hq := residueKernel_pos hD r
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hn,hN⟩,hr⟩
    obtain ⟨m,hm,heq⟩ := (residueFiber_iff hD hd hn r).mp hr
    have hmN : m ^ d ≤ N / residueKernel r := by
      apply (Nat.le_div_iff_mul_le hq).mpr
      simpa only [mul_comm, ← heq] using hN
    have hm_le : m ≤ N := calc
      m = m ^ 1 := (pow_one _).symm
      _ ≤ m ^ d := Nat.pow_le_pow_right hm hd
      _ ≤ residueKernel r * m ^ d := Nat.le_mul_of_pos_left _ hq
      _ = n := heq.symm
      _ ≤ N := hN
    exact ⟨m, ⟨⟨hm,hm_le⟩,hmN⟩, heq.symm⟩
  · rintro ⟨m, ⟨⟨hm,_⟩,hmN⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, residueFiber_mul_pow hD r hm⟩
    · exact Nat.one_le_iff_ne_zero.mpr
        (mul_ne_zero hq.ne' (pow_ne_zero _ (by omega)))
    · have h := (Nat.le_div_iff_mul_le hq).mp hmN
      simpa only [mul_comm] using h

open scoped Classical in
/-- Reindexing an arbitrary finite coefficient sequence along the exact fiber. -/
theorem partial_root_fiber_sum {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (N : ℕ) (r : D → Fin d)
    (b : ℕ → ℂ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (ResidueFiber r), b n =
      ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m ^ d ≤ N / residueKernel r),
        b (residueKernel r * m ^ d) := by
  rw [partial_root_fiber hD hd N r, Finset.sum_image]
  intro m _ k _ h
  exact Nat.pow_left_injective hd.ne'
    (Nat.eq_of_mul_eq_mul_left (residueKernel_pos hD r) h)

open scoped Classical in
/-- The actual complex-power coefficient retains its kernel factor and its
own shortened cutoff, at every complex exponent. -/
theorem partial_root_fiber_cpow {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (N : ℕ) (r : D → Fin d) (w : ℂ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (ResidueFiber r), ((n : ℝ) : ℂ) ^ (-w) =
      (((residueKernel r : ℕ) : ℝ) : ℂ) ^ (-w) *
        ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m ^ d ≤ N / residueKernel r),
          ((m : ℝ) : ℂ) ^ (-((d : ℂ) * w)) := by
  rw [partial_root_fiber_sum hD hd N r, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [show (((residueKernel r * m ^ d : ℕ) : ℝ) : ℂ) =
      (((residueKernel r : ℕ) : ℝ) : ℂ) * (((m ^ d : ℕ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    Generations.natPow_cpow]
  congr 2
  ring

/-- The actual residue vector of an integer's exponents. -/
def exponentResidue {D : Finset ℕ} {d : ℕ} (hd : 0 < d) (n : ℕ) : D → Fin d :=
  fun p => ⟨n.factorization p % d, Nat.mod_lt _ hd⟩

theorem exponentResidue_eq_iff {D : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (n : ℕ) (r : D → Fin d) :
    exponentResidue hd n = r ↔ ∀ p : D, n.factorization p % d = (r p : ℕ) := by
  constructor
  · intro h p
    exact congrArg (fun s : D → Fin d => (s p : ℕ)) h
  · intro h
    funext p
    exact Fin.ext (h p)

theorem rootOf_pow_mod {d : ℕ} (hd : 0 < d) (a : ℕ) :
    Generations.rootOf d ^ a = Generations.rootOf d ^ (a % d) := by
  have hζ : IsPrimitiveRoot (Generations.rootOf d) d :=
    Complex.isPrimitiveRoot_exp d hd.ne'
  conv_lhs => rw [← Nat.mod_add_div a d]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]

theorem lamN_eq_kernel_of_residue {D : Finset ℕ} {d n : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (ε r : D → Fin d)
    (hr : ∀ p : D, n.factorization p % d = (r p : ℕ)) :
    Generations.lamN d ε n = Generations.lamN d ε (residueKernel r) := by
  unfold Generations.lamN
  apply Finset.prod_congr rfl
  intro p _
  rw [residueKernel_factorization_mem hD r p,
    show (ε p : ℕ) * n.factorization p = n.factorization p * (ε p : ℕ) by ring,
    pow_mul, rootOf_pow_mod hd, hr p, ← pow_mul, mul_comm]

open scoped Classical in
/-- The partial degree-d family: retain every desert root choice while
averaging out exponent classes outside the desert. -/
noncomputable def partialRootMember (D : Finset ℕ) (d N : ℕ) (w : ℂ)
    (ε : D → Fin d) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ∀ p, p ∉ D → d ∣ n.factorization p),
    Generations.lamN d ε n * ((n : ℝ) : ℂ) ^ (-w)

open scoped Classical in
/-- All desert residues remain separate, each with its own kernel clock and
its own exact shortened inner sum. -/
theorem partial_root_family {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (N : ℕ) (w : ℂ) (ε : D → Fin d) :
    partialRootMember D d N w ε =
      ∑ r : D → Fin d, Generations.lamN d ε (residueKernel r) *
        ((((residueKernel r : ℕ) : ℝ) : ℂ) ^ (-w) *
          ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m ^ d ≤ N / residueKernel r),
            ((m : ℝ) : ℂ) ^ (-((d : ℂ) * w))) := by
  unfold partialRootMember
  rw [← Finset.sum_fiberwise _ (exponentResidue hd)]
  apply Finset.sum_congr rfl
  intro r _
  have hset :
      ((Finset.Icc 1 N).filter (fun n => ∀ p, p ∉ D → d ∣ n.factorization p)).filter
        (fun n => exponentResidue hd n = r) =
      (Finset.Icc 1 N).filter (ResidueFiber r) := by
    ext n
    simp only [Finset.mem_filter, exponentResidue_eq_iff, ResidueFiber, and_assoc]
  rw [hset]
  calc
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (ResidueFiber r),
        Generations.lamN d ε (residueKernel r) * ((n : ℝ) : ℂ) ^ (-w) := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [lamN_eq_kernel_of_residue hD hd ε r (Finset.mem_filter.mp hn).2.2]
    _ = _ := by rw [← Finset.mul_sum, partial_root_fiber_cpow hD hd N r w]

open scoped Classical in
/-- At branch exponent s/d the inner sum has exactly exponent s.  In
particular s=1/2+it retains the same actual height t in every inner sum. -/
theorem partial_root_family_scaled {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (N : ℕ) (s : ℂ) (ε : D → Fin d) :
    partialRootMember D d N (s / (d : ℂ)) ε =
      ∑ r : D → Fin d, Generations.lamN d ε (residueKernel r) *
        ((((residueKernel r : ℕ) : ℝ) : ℂ) ^ (-(s / (d : ℂ))) *
          ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m ^ d ≤ N / residueKernel r),
            ((m : ℝ) : ℂ) ^ (-s)) := by
  rw [partial_root_family hD hd]
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have h : -((d : ℂ) * (s / (d : ℂ))) = -s := by field_simp
  simp only [h]

/-- The retained kernel on the critical branch consists of its root-level
size and its actual t/d clock.  The corresponding inner sum has height t. -/
theorem residueKernel_critical_clock {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (r : D → Fin d) (t : ℝ) :
    ((((residueKernel r : ℕ) : ℝ) : ℂ) ^
        (-(((1 / 2 : ℂ) + (t : ℂ) * Complex.I) / (d : ℂ)))) =
      (((residueKernel r : ℝ) ^ (-(1 / (2 * (d : ℝ)))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(t / (d : ℝ)) * Real.log (residueKernel r) : ℝ) : ℂ)) := by
  have hq : (0 : ℝ) < residueKernel r := by exact_mod_cast residueKernel_pos hD r
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne'),
    ← Complex.ofReal_log hq.le, Real.rpow_def_of_pos hq, Complex.ofReal_exp,
    ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring


end DesertRoot
