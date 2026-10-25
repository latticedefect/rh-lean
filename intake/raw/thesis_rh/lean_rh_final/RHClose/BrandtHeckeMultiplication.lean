import RHClose.CompleteWaveTraceStitch
import Mathlib.Data.Finset.NatDivisors
import Mathlib.Data.Nat.Factorization.Basic

/-!
# BrandtHeckeMultiplication -- the Hecke multiplication law on a Brandt tower

For good indices (coprime to the level `p`) the weight-two Hecke operators obey

`T_m T_n = ∑_{d ∣ gcd(m,n)} d · T_{mn/d²}`,

and in particular `tr(T_m T_n) = ∑_{d ∣ gcd(m,n)} d · tr(T_{mn/d²})`.  With the
lattice window of `LatticeWindow`, this turns the octant coherent and energy
forms (quadratic in the Brandt traces) into linear forms in single Brandt traces
`tr(T_N)`, the objects of the Eichler trace formula
`tr B_p(N) = ∑_{s² ≤ 4N} H_p(4N − s²)`, `H_p(0) = (p−1)/24`
(verified exactly at `p = 167`, `sage/276_brandt_traces_class_numbers_167`).

The law is derived from the `HeckeTower` fields alone: `T_one`, coprime
multiplicativity, and the good-prime recursion
`T_{q^{k+2}} = T_q T_{q^{k+1}} − q T_{q^k}`.
-/

namespace RHClose.BrandtHeckeMultiplication

open Matrix
open scoped BigOperators
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.CompleteWaveTraceStitch

noncomputable section

variable {H p : ℕ}

/-- **Prime-power law.**  `T_{q^a} T_{q^b} = ∑_{i ≤ min(a,b)} q^i T_{q^{a+b−2i}}`
at a good prime `q`. -/
theorem realHeckeMatrix_primePow_mul (S : InvolutedHeckeTower H p) {q : ℕ}
    (hq : q.Prime) (hgood : ¬ q ∣ p) (a b : ℕ) :
    realHeckeMatrix S (q ^ a) * realHeckeMatrix S (q ^ b) =
      ∑ i ∈ Finset.range (min a b + 1),
        ((q : ℝ) ^ i) • realHeckeMatrix S (q ^ (a + b - 2 * i)) := by
  have hone : realHeckeMatrix S (q ^ 0) = 1 := by
    simp [realHeckeMatrix, S.toHeckeTower.T_one]
  have hstep : ∀ m : ℕ, 1 ≤ m →
      realHeckeMatrix S q * realHeckeMatrix S (q ^ m) =
        realHeckeMatrix S (q ^ (m + 1)) + (q : ℝ) • realHeckeMatrix S (q ^ (m - 1)) := by
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hrec := realHeckeMatrix_prime_mul_primePow S q j hq hgood
    simpa using hrec
  have key : ∀ a : ℕ, ∀ b : ℕ, a ≤ b →
      realHeckeMatrix S (q ^ a) * realHeckeMatrix S (q ^ b) =
        ∑ i ∈ Finset.range (a + 1),
          ((q : ℝ) ^ i) • realHeckeMatrix S (q ^ (a + b - 2 * i)) := by
    intro a
    induction a using Nat.twoStepInduction with
    | zero =>
        intro b _
        rw [hone, one_mul, Finset.sum_range_one]
        simp
    | one =>
        intro b hb
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        have hrec := realHeckeMatrix_prime_mul_primePow S q k hq hgood
        rw [pow_one, hrec, Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : 1 + k.succ - 2 * 0 = k + 2 := by omega
        have h1 : 1 + k.succ - 2 * 1 = k := by omega
        rw [h0, h1]
        simp
    | more n ih1 ih2 =>
        intro b hb
        have hn2 : realHeckeMatrix S (q ^ (n + 2)) =
            realHeckeMatrix S q * realHeckeMatrix S (q ^ (n + 1)) -
              (q : ℝ) • realHeckeMatrix S (q ^ n) := by
          have hrec := realHeckeMatrix_prime_mul_primePow S q n hq hgood
          rw [hrec]; abel
        rw [hn2, sub_mul, mul_assoc, smul_mul_assoc,
          ih2 b (by omega), ih1 b (by omega)]
        have hmul : realHeckeMatrix S q *
            ∑ i ∈ Finset.range (n + 1 + 1),
              (q : ℝ) ^ i • realHeckeMatrix S (q ^ (n + 1 + b - 2 * i)) =
            ∑ i ∈ Finset.range (n + 1 + 1),
              ((q : ℝ) ^ i • realHeckeMatrix S (q ^ (n + 2 + b - 2 * i)) +
                (q : ℝ) ^ (i + 1) • realHeckeMatrix S (q ^ (n + b - 2 * i))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [mul_smul_comm]
          have h1 : 1 ≤ n + 1 + b - 2 * i := by omega
          have hh := hstep (n + 1 + b - 2 * i) h1
          have he1 : n + 1 + b - 2 * i + 1 = n + 2 + b - 2 * i := by omega
          have he2 : n + 1 + b - 2 * i - 1 = n + b - 2 * i := by omega
          rw [he1, he2] at hh
          rw [hh, smul_add, smul_smul, ← pow_succ]
        have hsmul : (q : ℝ) • ∑ i ∈ Finset.range (n + 1),
            (q : ℝ) ^ i • realHeckeMatrix S (q ^ (n + b - 2 * i)) =
            ∑ i ∈ Finset.range (n + 1),
              (q : ℝ) ^ (i + 1) • realHeckeMatrix S (q ^ (n + b - 2 * i)) := by
          rw [Finset.smul_sum]
          apply Finset.sum_congr rfl
          intro i _
          rw [smul_smul, ← pow_succ']
        rw [hmul, hsmul, Finset.sum_add_distrib,
          Finset.sum_range_succ
            (fun i => (q : ℝ) ^ (i + 1) • realHeckeMatrix S (q ^ (n + b - 2 * i))) (n + 1),
          Finset.sum_range_succ
            (fun i => (q : ℝ) ^ i • realHeckeMatrix S (q ^ (n + 2 + b - 2 * i))) (n + 2)]
        have hexp : n + b - 2 * (n + 1) = b - n - 2 := by omega
        have hexp2 : n + 2 + b - 2 * (n + 1 + 1) = b - n - 2 := by omega
        rw [hexp, hexp2]
        abel
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab]; exact key a b hab
  · have hcomm := S.toHeckeTower.commute (q ^ a) (q ^ b)
    have hcast := congrArg (Int.castRingHom ℝ).mapMatrix hcomm
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at hcast
    have heq : realHeckeMatrix S (q ^ a) * realHeckeMatrix S (q ^ b) =
        realHeckeMatrix S (q ^ b) * realHeckeMatrix S (q ^ a) := by
      simpa [realHeckeMatrix] using hcast
    rw [heq, key b a hab, min_comm, min_eq_left hab]
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm b a]

/-- **The Hecke multiplication law** on indices coprime to the level. -/
theorem realHeckeMatrix_mul_eq_sum_divisors (S : InvolutedHeckeTower H p)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p) :
    realHeckeMatrix S m * realHeckeMatrix S n =
      ∑ d ∈ (Nat.gcd m n).divisors, (d : ℝ) • realHeckeMatrix S (m * n / d ^ 2) := by
  have hmulReal : ∀ x y : ℕ, Nat.Coprime x y →
      realHeckeMatrix S x * realHeckeMatrix S y = realHeckeMatrix S (x * y) := by
    intro x y hxy
    have hmulR := congrArg (fun A : Matrix (Fin H) (Fin H) ℤ => A.map (Int.cast : ℤ → ℝ))
      (S.toHeckeTower.multiplicative x y hxy)
    change (S.toHeckeTower.T x * S.toHeckeTower.T y).map (Int.cast : ℤ → ℝ) =
      (S.toHeckeTower.T (x * y)).map (Int.cast : ℤ → ℝ) at hmulR
    rw [Matrix.map_mul_intCast] at hmulR
    simpa [realHeckeMatrix] using hmulR
  have hcommReal : ∀ x y : ℕ,
      realHeckeMatrix S x * realHeckeMatrix S y = realHeckeMatrix S y * realHeckeMatrix S x := by
    intro x y
    have hc := congrArg (Int.castRingHom ℝ).mapMatrix (S.toHeckeTower.commute x y)
    simp only [RingHom.mapMatrix_apply, Matrix.map_mul] at hc
    simpa [realHeckeMatrix] using hc
  have swap4 : ∀ (A B C D : Matrix (Fin H) (Fin H) ℝ), B * C = C * B →
      A * B * (C * D) = (A * C) * (B * D) := by
    intro A B C D h
    calc A * B * (C * D) = A * (B * (C * D)) := by rw [mul_assoc]
      _ = A * (B * C * D) := by rw [mul_assoc]
      _ = A * (C * B * D) := by rw [h]
      _ = A * (C * (B * D)) := by rw [mul_assoc]
      _ = A * C * (B * D) := by rw [mul_assoc]
  have key : ∀ m : ℕ, 0 < m → Nat.Coprime m p → ∀ N : ℕ, 0 < N → Nat.Coprime N p →
      realHeckeMatrix S m * realHeckeMatrix S N =
        ∑ d ∈ (Nat.gcd m N).divisors, (d : ℝ) • realHeckeMatrix S (m * N / d ^ 2) := by
    intro m
    induction m using Nat.recOnPrimePow with
    | zero => intro h; exact absurd h (lt_irrefl 0)
    | one =>
        intro _ _ N hN _
        have h1 : realHeckeMatrix S 1 = 1 := by
          simp [realHeckeMatrix, S.toHeckeTower.T_one]
        rw [h1, one_mul, Nat.gcd_one_left]
        simp
    | prime_pow_mul a q e hq hqa he iha =>
        intro _ hcop N hN hNp
        have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h => hqa (h ▸ dvd_zero q))
        have hap : Nat.Coprime a p :=
          Nat.Coprime.coprime_dvd_left (dvd_mul_left a (q ^ e)) hcop
        have hqp : Nat.Coprime q p :=
          Nat.Coprime.coprime_dvd_left
            (dvd_mul_of_dvd_left (dvd_pow_self q he.ne') a) hcop
        have hqgood : ¬ q ∣ p := (Nat.Prime.coprime_iff_not_dvd hq).mp hqp
        set j : ℕ := N.factorization q with hj_def
        set N' : ℕ := N / q ^ j with hN'_def
        have hNsplit : q ^ j * N' = N := Nat.ordProj_mul_ordCompl_eq_self N q
        have hqN' : ¬ q ∣ N' := Nat.not_dvd_ordCompl hq hN.ne'
        have hN'0 : 0 < N' := Nat.ordCompl_pos q hN.ne'
        have hN'p : Nat.Coprime N' p :=
          Nat.Coprime.coprime_dvd_left (Nat.ordCompl_dvd N q) hNp
        have ihaN' := iha ha0 hap N' hN'0 hN'p
        have hpow := realHeckeMatrix_primePow_mul S hq hqgood e j
        have hcoea : Nat.Coprime (q ^ e) a :=
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqa).pow_left e
        have hcojN' : Nat.Coprime (q ^ j) N' :=
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqN').pow_left j
        have e1 : realHeckeMatrix S (q ^ e * a) =
            realHeckeMatrix S (q ^ e) * realHeckeMatrix S a :=
          (hmulReal (q ^ e) a hcoea).symm
        have e2 : realHeckeMatrix S (q ^ j * N') =
            realHeckeMatrix S (q ^ j) * realHeckeMatrix S N' :=
          (hmulReal (q ^ j) N' hcojN').symm
        rw [← hNsplit, e1, e2,
          swap4 (realHeckeMatrix S (q ^ e)) (realHeckeMatrix S a)
            (realHeckeMatrix S (q ^ j)) (realHeckeMatrix S N') (hcommReal a (q ^ j)),
          hpow, ihaN']
        rw [Finset.sum_mul_sum]
        have hqcopa : Nat.Coprime q a := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqa
        have hqcopN' : Nat.Coprime q N' := (Nat.Prime.coprime_iff_not_dvd hq).mpr hqN'
        have hqcopaN' : Nat.Coprime q (a * N') := hqcopa.mul_right hqcopN'
        have hterm : ∀ i ∈ Finset.range (min e j + 1), ∀ d ∈ (Nat.gcd a N').divisors,
            ((q : ℝ) ^ i • realHeckeMatrix S (q ^ (e + j - 2 * i))) *
              ((d : ℝ) • realHeckeMatrix S (a * N' / d ^ 2)) =
            ((q : ℝ) ^ i * (d : ℝ)) •
              realHeckeMatrix S (q ^ (e + j - 2 * i) * (a * N' / d ^ 2)) := by
          intro i hi d hd
          rw [Finset.mem_range] at hi
          have hile : i ≤ min e j := by omega
          have hdgcd : d ∣ Nat.gcd a N' := (Nat.mem_divisors.mp hd).1
          have hda : d ∣ a := hdgcd.trans (Nat.gcd_dvd_left a N')
          have hdN' : d ∣ N' := hdgcd.trans (Nat.gcd_dvd_right a N')
          have hd2 : d ^ 2 ∣ a * N' := by
            obtain ⟨a2, ha2⟩ := hda
            obtain ⟨N2, hN2⟩ := hdN'
            exact ⟨a2 * N2, by rw [ha2, hN2]; ring⟩
          have hqd : Nat.Coprime (q ^ (e + j - 2 * i)) (a * N' / d ^ 2) :=
            (hqcopaN'.coprime_dvd_right (Nat.div_dvd_of_dvd hd2)).pow_left _
          rw [smul_mul_smul_comm, hmulReal _ _ hqd]
        rw [Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun d hd => hterm i hi d hd))]
        rw [← Finset.sum_product']
        refine Finset.sum_bij'
          (fun x _ => q ^ x.1 * x.2)
          (fun d _ => (d.factorization q, d / q ^ d.factorization q))
          ?_ ?_ ?_ ?_ ?_
        · rintro ⟨i, d⟩ hx
          simp only [Finset.mem_product, Finset.mem_range] at hx
          obtain ⟨hi, hd⟩ := hx
          have hile : i ≤ min e j := by omega
          have hdgcd : d ∣ Nat.gcd a N' := (Nat.mem_divisors.mp hd).1
          have hda : d ∣ a := hdgcd.trans (Nat.gcd_dvd_left a N')
          have hdN' : d ∣ N' := hdgcd.trans (Nat.gcd_dvd_right a N')
          have h1 : q ^ i * d ∣ q ^ e * a :=
            mul_dvd_mul (pow_dvd_pow q (hile.trans (min_le_left e j))) hda
          have h2 : q ^ i * d ∣ q ^ j * N' :=
            mul_dvd_mul (pow_dvd_pow q (hile.trans (min_le_right e j))) hdN'
          refine Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h1 h2, ?_⟩
          exact (Nat.gcd_pos_of_pos_left (q ^ j * N') (mul_pos (pow_pos hq.pos e) ha0)).ne'
        · intro d hd
          dsimp only
          have hdvd : d ∣ Nat.gcd (q ^ e * a) (q ^ j * N') := (Nat.mem_divisors.mp hd).1
          have hdvd1 : d ∣ q ^ e * a := hdvd.trans (Nat.gcd_dvd_left _ _)
          have hdvd2 : d ∣ q ^ j * N' := hdvd.trans (Nat.gcd_dvd_right _ _)
          have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
          have hqea0 : q ^ e * a ≠ 0 := mul_ne_zero (pow_ne_zero e hq.pos.ne') ha0.ne'
          have hqjN'0 : q ^ j * N' ≠ 0 := mul_ne_zero (pow_ne_zero j hq.pos.ne') hN'0.ne'
          have hfac1 : d.factorization q ≤ (q ^ e * a).factorization q :=
            (Nat.factorization_le_iff_dvd hd0 hqea0).mpr hdvd1 q
          have hfac2 : d.factorization q ≤ (q ^ j * N').factorization q :=
            (Nat.factorization_le_iff_dvd hd0 hqjN'0).mpr hdvd2 q
          have hfacqea : (q ^ e * a).factorization q = e := by
            rw [Nat.factorization_mul (pow_ne_zero e hq.pos.ne') ha0.ne']
            simp [Nat.Prime.factorization_pow hq, Nat.factorization_eq_zero_of_not_dvd hqa]
          have hfacqjN' : (q ^ j * N').factorization q = j := by
            rw [Nat.factorization_mul (pow_ne_zero j hq.pos.ne') hN'0.ne']
            simp [Nat.Prime.factorization_pow hq, Nat.factorization_eq_zero_of_not_dvd hqN']
          rw [hfacqea] at hfac1
          rw [hfacqjN'] at hfac2
          have hile : d.factorization q ≤ min e j := le_min hfac1 hfac2
          refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
          refine Nat.mem_divisors.mpr ⟨Nat.dvd_gcd ?_ ?_, (Nat.gcd_pos_of_pos_left N' ha0).ne'⟩
          · have hocd := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd1 q
            rwa [Nat.ordCompl_self_pow_mul a e hq,
                (Nat.ordCompl_eq_self_iff_zero_or_not_dvd a hq).mpr (Or.inr hqa)] at hocd
          · have hocd := Nat.ordCompl_dvd_ordCompl_of_dvd hdvd2 q
            rwa [Nat.ordCompl_self_pow_mul N' j hq,
                (Nat.ordCompl_eq_self_iff_zero_or_not_dvd N' hq).mpr (Or.inr hqN')] at hocd
        · rintro ⟨i, d⟩ hx
          dsimp only
          simp only [Finset.mem_product, Finset.mem_range] at hx
          obtain ⟨hi, hd⟩ := hx
          have hdgcd : d ∣ Nat.gcd a N' := (Nat.mem_divisors.mp hd).1
          have hda : d ∣ a := hdgcd.trans (Nat.gcd_dvd_left a N')
          have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
          have hdcopq : Nat.Coprime d q := hqcopa.symm.coprime_dvd_left hda
          have hqnd : ¬ q ∣ d := (Nat.Prime.coprime_iff_not_dvd hq).mp hdcopq.symm
          have hfac : (q ^ i * d).factorization q = i := by
            rw [Nat.factorization_mul (pow_ne_zero i hq.pos.ne') hd0]
            simp [Nat.Prime.factorization_pow hq, Nat.factorization_eq_zero_of_not_dvd hqnd]
          refine Prod.ext hfac ?_
          rw [hfac]
          exact Nat.mul_div_cancel_left d (pow_pos hq.pos i)
        · intro d hd
          dsimp only
          exact Nat.ordProj_mul_ordCompl_eq_self d q
        · rintro ⟨i, d⟩ hx
          dsimp only
          simp only [Finset.mem_product, Finset.mem_range] at hx
          obtain ⟨hi, hd⟩ := hx
          have hile : i ≤ min e j := by omega
          have hdgcd : d ∣ Nat.gcd a N' := (Nat.mem_divisors.mp hd).1
          have hda : d ∣ a := hdgcd.trans (Nat.gcd_dvd_left a N')
          have hdN' : d ∣ N' := hdgcd.trans (Nat.gcd_dvd_right a N')
          have hd2 : d ^ 2 ∣ a * N' := by
            obtain ⟨a2, ha2⟩ := hda
            obtain ⟨N2, hN2⟩ := hdN'
            exact ⟨a2 * N2, by rw [ha2, hN2]; ring⟩
          have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
          have hqpos : 0 < q := hq.pos
          have harg : q ^ (e + j - 2 * i) * (a * N' / d ^ 2) =
              q ^ e * a * (q ^ j * N') / (q ^ i * d) ^ 2 := by
            have hqi2 : (q ^ i) ^ 2 = q ^ (2 * i) := by rw [← pow_mul, mul_comm]
            have hexp : q ^ (2 * i) * q ^ (e + j - 2 * i) = q ^ e * q ^ j := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have hcancel : a * N' / d ^ 2 * d ^ 2 = a * N' := Nat.div_mul_cancel hd2
            symm
            apply Nat.div_eq_of_eq_mul_left (by positivity)
            rw [mul_pow, hqi2]
            calc q ^ e * a * (q ^ j * N')
                = q ^ e * q ^ j * (a * N') := by ring
              _ = q ^ (2 * i) * q ^ (e + j - 2 * i) * (a * N') := by rw [hexp]
              _ = q ^ (e + j - 2 * i) * (a * N' / d ^ 2 * d ^ 2) * q ^ (2 * i) := by
                  rw [hcancel]; ring
              _ = q ^ (e + j - 2 * i) * (a * N' / d ^ 2) * (q ^ (2 * i) * d ^ 2) := by ring
          rw [harg]; push_cast; rfl
  exact key m hm hmp n hn hnp

/-- **Trace form.**  The Brandt trace product is a divisor sum of single Brandt
traces. -/
theorem waveTraceProduct_eq_sum_divisors (S : InvolutedHeckeTower H p)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmp : Nat.Coprime m p) (hnp : Nat.Coprime n p) :
    waveTraceProduct S m n =
      ∑ d ∈ (Nat.gcd m n).divisors,
        (d : ℝ) * Matrix.trace (realHeckeMatrix S (m * n / d ^ 2)) := by
  unfold waveTraceProduct
  rw [realHeckeMatrix_mul_eq_sum_divisors S hm hn hmp hnp, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [Matrix.trace_smul, smul_eq_mul]

#print axioms realHeckeMatrix_primePow_mul
#print axioms realHeckeMatrix_mul_eq_sum_divisors
#print axioms waveTraceProduct_eq_sum_divisors

end

end RHClose.BrandtHeckeMultiplication
