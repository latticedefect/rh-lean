import RootFibers
import RootBilinear

open Finset

namespace DesertRoot

/-- The primes actually appearing in a residue kernel, each with exponent one. -/
def supportKernel {D : Finset ℕ} {d : ℕ} (r : D → Fin d) : ℕ :=
  ∏ p : D, if (r p : ℕ) = 0 then 1 else (p : ℕ)

/-- Complementary residues multiply to the d-th power of their support. -/
theorem residueKernel_complement {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (r : D → Fin d) :
    residueKernel r * residueKernel (complement hd r) = supportKernel r ^ d := by
  unfold residueKernel supportKernel
  rw [← Finset.prod_mul_distrib, ← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_add, add_complement_val]
  split_ifs <;> simp

def addResidues {D : Finset ℕ} {d : ℕ} (hd : 0 < d)
    (r s : D → Fin d) : D → Fin d :=
  fun p => ⟨((r p : ℕ) + (s p : ℕ)) % d, Nat.mod_lt _ hd⟩

/-- The integer lost by reducing the sum of exponent residues modulo d. -/
def carryKernel {D : Finset ℕ} {d : ℕ} (r s : D → Fin d) : ℕ :=
  ∏ p : D, (p : ℕ) ^ (((r p : ℕ) + (s p : ℕ)) / d)

theorem residueKernel_mul {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (r s : D → Fin d) :
    residueKernel r * residueKernel s =
      residueKernel (addResidues hd r s) * carryKernel r s ^ d := by
  unfold residueKernel carryKernel addResidues
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  dsimp
  rw [← pow_add, ← pow_mul, ← pow_add,
    Nat.mul_comm (((r p : ℕ) + (s p : ℕ)) / d) d, Nat.mod_add_div]

/-- The actual level character evaluated at the integer kernel is the residue character. -/
theorem lamN_residueKernel {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (r ε : D → Fin d) :
    Generations.lamN d ε (residueKernel r) = residueCharacter r ε := by
  unfold Generations.lamN residueCharacter
  apply Finset.prod_congr rfl
  intro p _
  rw [residueKernel_factorization_mem hD]

/-- Lower digit of a residue in a refined root level. -/
def lowerResidue {D : Finset ℕ} {d e : ℕ} (hd : 0 < d)
    (r : D → Fin (d * e)) : D → Fin d :=
  fun p => ⟨(r p : ℕ) % d, Nat.mod_lt _ hd⟩

/-- Upper digit, retaining the branch that averaging would discard. -/
def upperResidue {D : Finset ℕ} {d e : ℕ} (hd : 0 < d)
    (r : D → Fin (d * e)) : D → Fin e :=
  fun p => ⟨(r p : ℕ) / d, (Nat.div_lt_iff_lt_mul hd).mpr (by
    simpa only [Nat.mul_comm] using (r p).isLt)⟩

/-- Exact mixed-radix descent of integer kernels, for any two root degrees. -/
theorem residueKernel_refinement {D : Finset ℕ} {d e : ℕ}
    (hd : 0 < d) (r : D → Fin (d * e)) :
    residueKernel r = residueKernel (lowerResidue hd r) *
      residueKernel (upperResidue hd r) ^ d := by
  unfold residueKernel lowerResidue upperResidue
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  dsimp
  rw [← pow_mul, ← pow_add, Nat.mul_comm ((r p : ℕ) / d) d, Nat.mod_add_div]

/-- Kernel clocks on paired branches restore the support's full clock. -/
theorem complement_kernel_cpow {D : Finset ℕ} {d : ℕ}
    (hd : 0 < d) (r : D → Fin d) (s : ℂ) :
    (((residueKernel r : ℕ) : ℝ) : ℂ) ^ (-(s / d)) *
      (((residueKernel (complement hd r) : ℕ) : ℝ) : ℂ) ^ (-(s / d)) =
      (((supportKernel r : ℕ) : ℝ) : ℂ) ^ (-s) := by
  calc
    _ = (((residueKernel r * residueKernel (complement hd r) : ℕ) : ℝ) : ℂ) ^
        (-(s / d)) := by
      rw [Nat.cast_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    _ = (((supportKernel r ^ d : ℕ) : ℝ) : ℂ) ^ (-(s / d)) := by
      rw [residueKernel_complement hd]
    _ = _ := by
      rw [Generations.natPow_cpow]
      congr 1
      have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp

open scoped Classical in
/-- Each branch retains its own exact integer cutoff. -/
noncomputable def rootInner {D : Finset ℕ} {d : ℕ}
    (N : ℕ) (s : ℂ) (r : D → Fin d) : ℂ :=
  ∑ m ∈ (Finset.Icc 1 N).filter (fun m => m ^ d ≤ N / residueKernel r),
    ((m : ℝ) : ℂ) ^ (-s)

noncomputable def rootCoefficient {D : Finset ℕ} {d : ℕ}
    (N : ℕ) (s : ℂ) (r : D → Fin d) : ℂ :=
  (((residueKernel r : ℕ) : ℝ) : ℂ) ^ (-(s / d)) * rootInner N s r

theorem partial_root_family_coefficients {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (N : ℕ) (s : ℂ) (ε : D → Fin d) :
    partialRootMember D d N (s / d) ε =
      ∑ r : D → Fin d, residueCharacter r ε * rootCoefficient N s r := by
  classical
  rw [partial_root_family hD hd]
  have hs : (d : ℂ) * (s / d) = s := by
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  simp only [hs, lamN_residueKernel hD, rootCoefficient, rootInner]

/-- The full partial-family square average retains complementary shortened
sums and restores the full support clock. This is an identity, not a bound. -/
theorem partial_root_family_bilinear {D : Finset ℕ} {d : ℕ}
    (hD : ∀ p ∈ D, p.Prime) (hd : 0 < d) (N : ℕ) (s : ℂ) :
    ∑ ε : D → Fin d, partialRootMember D d N (s / d) ε ^ 2 =
      (d : ℂ) ^ D.card * ∑ r : D → Fin d,
        (((supportKernel r : ℕ) : ℝ) : ℂ) ^ (-s) *
          (rootInner N s r * rootInner N s (complement hd r)) := by
  classical
  simp only [pow_two, partial_root_family_coefficients hD hd]
  rw [residue_family_bilinear hd, Fintype.card_coe]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  unfold rootCoefficient
  calc
    _ = ((((residueKernel r : ℕ) : ℝ) : ℂ) ^ (-(s / d)) *
        (((residueKernel (complement hd r) : ℕ) : ℝ) : ℂ) ^ (-(s / d))) *
        (rootInner N s r * rootInner N s (complement hd r)) := by ring
    _ = _ := by rw [complement_kernel_cpow hd]

end DesertRoot
