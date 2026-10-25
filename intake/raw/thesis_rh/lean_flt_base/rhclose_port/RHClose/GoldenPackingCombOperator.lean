import RHClose.September06HomShellFinite167Row0
import RHClose.September06HomShellFinite167Row1
import RHClose.September06HomShellFinite167Row2
import RHClose.September06HomShellFinite167Row3
import RHClose.September06HomShellFinite167Row4
import RHClose.September06HomShellFinite167Row5
import RHClose.September06HomShellFinite167Row6
import RHClose.September06HomShellFinite167Row7
import RHClose.September06HomShellFinite167Row8
import RHClose.September06HomShellFinite167Row9
import RHClose.September06HomShellFinite167Row10
import RHClose.September06HomShellFinite167Row11
import RHClose.September06HomShellFinite167Row12
import RHClose.September06HomShellFinite167Row13
import RHClose.September06HomShellFinite167Row14
import RHClose.HeckeLOperator
import RHClose.InvoluteQToP
import ClassicalRH.Confluence.PhotonLine
import RiemannHypothesis.CombBridge
import Mathlib.Tactic.FinCases

/-!
# GoldenPackingCombOperator -- theta shells determine the prime comb on the photon line

This file composes three already certified parts of the construction without
identifying unlike representations:

1. the literal norm-two shells at level `167` have cardinality
   `2 * w_j * B₂(167)_{ij}`;
2. the Brandt photon row profile is `sigma 1 n` at every good Hecke index;
3. `vonMangoldt * sigma 1 = log * id`.

Thus the von Mangoldt coefficient ledger is recovered from the photon row
profile of the same Brandt operators that the theta shells realize.  The
literal shell theorem in this file is finite and specific to `n = 2`; the
all-index statement is unconditional for any `HeckeTower`, whose construction
at all indices remains a separate obligation.  Nothing here supplies the
Pólya-window isometry or proves RH.
-/

namespace RHClose.GoldenPackingCombOperator

open Matrix ArithmeticFunction
open RHClose.HomShellData167 RHClose.HomShellFinite167
open ClassicalRH.BrandtData
open RHClose.HeckeLOperator

noncomputable section

/-! ## 1. The literal level-167 theta shell is the Brandt coefficient -/

/-- The 225 finite norm-two shell certificates, assembled into one statement. -/
theorem homShell_card_eq_brandt (i j : ClassIndex) :
    ((homShell i j).card : ℤ) = 2 * eichlerWeights j * B167 i j := by
  fin_cases i
  · exact certificate_homShell_card_eq_brandt_row_0 j
  · exact certificate_homShell_card_eq_brandt_row_1 j
  · exact certificate_homShell_card_eq_brandt_row_2 j
  · exact certificate_homShell_card_eq_brandt_row_3 j
  · exact certificate_homShell_card_eq_brandt_row_4 j
  · exact certificate_homShell_card_eq_brandt_row_5 j
  · exact certificate_homShell_card_eq_brandt_row_6 j
  · exact certificate_homShell_card_eq_brandt_row_7 j
  · exact certificate_homShell_card_eq_brandt_row_8 j
  · exact certificate_homShell_card_eq_brandt_row_9 j
  · exact certificate_homShell_card_eq_brandt_row_10 j
  · exact certificate_homShell_card_eq_brandt_row_11 j
  · exact certificate_homShell_card_eq_brandt_row_12 j
  · exact certificate_homShell_card_eq_brandt_row_13 j
  · exact certificate_homShell_card_eq_brandt_row_14 j

/-- Every Eichler weight at level 167 is nonzero. -/
theorem eichlerWeight_ne_zero (j : ClassIndex) : (eichlerWeights j : ℚ) ≠ 0 := by
  fin_cases j <;> norm_num [eichlerWeights]

/-- **Construction-specific shell/photon relation.**  After the exact
automorphism normalization, the complete norm-two shell leaving any class has
photon degree `sigma 1 2 = 3`. -/
theorem normTwoShell_photon_row (i : ClassIndex) :
    ∑ j : ClassIndex,
        ((homShell i j).card : ℚ) / (2 * (eichlerWeights j : ℚ)) =
      (sigma 1 2 : ℚ) := by
  calc
    ∑ j : ClassIndex,
        ((homShell i j).card : ℚ) / (2 * (eichlerWeights j : ℚ)) =
        ∑ j : ClassIndex, (B167 i j : ℚ) := by
      apply Finset.sum_congr rfl
      intro j _
      have hcard : ((homShell i j).card : ℚ) =
          2 * (eichlerWeights j : ℚ) * (B167 i j : ℚ) := by
        exact_mod_cast homShell_card_eq_brandt i j
      rw [hcard]
      field_simp [eichlerWeight_ne_zero j]
    _ = 3 := by
      have hrow := ClassicalRH.Confluence.PhotonLine.ward_row_sums i
      exact_mod_cast hrow
    _ = (sigma 1 2 : ℚ) := by
      have hsigma : sigma 1 2 = 3 := by decide
      rw [hsigma]
      norm_num

/-! ## 2. The all-index photon row and its von-Mangoldt convolution -/

variable {H N : ℕ}

/-- The real photon row profile of a Hecke tower. -/
def heckePhotonRow (S : HeckeTower H N) (n : ℕ) (i : Fin H) : ℝ :=
  ∑ j, (S.T n i j : ℝ)

/-- Ward's identity read as the exact photon row coefficient. -/
theorem heckePhotonRow_eq_sigma (S : HeckeTower H N) (n : ℕ)
    (hn : 0 < n) (hcop : Nat.Coprime n N) (i : Fin H) :
    heckePhotonRow S n i = (sigma 1 n : ℝ) := by
  have hrow := row_sum_eq_sigma S n hn hcop i
  unfold heckePhotonRow
  exact_mod_cast hrow

/-- The prime-comb transform of the shell/Hecke photon row.  The first
antidiagonal coordinate carries `vonMangoldt`; the second carries the shell
operator index. -/
def combShellPhotonLedger (S : HeckeTower H N) (n : ℕ) (i : Fin H) : ℝ :=
  ∑ x ∈ n.divisorsAntidiagonal,
    (vonMangoldt x.1) * heckePhotonRow S x.2 i

/-- **Packing/comb coefficient bridge at every good index.**  Convolving the
Hecke photon row with the von Mangoldt teeth gives exactly `log * id`.  Hence
the prime ledger is determined by the photon row profile rather than fitted
independently. -/
theorem combShellPhotonLedger_eq_logId (S : HeckeTower H N) (n : ℕ)
    (hcop : Nat.Coprime n N) (i : Fin H) :
    combShellPhotonLedger S n i =
      ((ArithmeticFunction.log : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.pow 1)) n := by
  have hconv := congrArg (fun f : ArithmeticFunction ℝ => f n)
    RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one
  rw [combShellPhotonLedger]
  calc
    ∑ x ∈ n.divisorsAntidiagonal,
        (vonMangoldt x.1) * heckePhotonRow S x.2 i =
        ∑ x ∈ n.divisorsAntidiagonal,
          (vonMangoldt x.1) * (sigma 1 x.2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro x hx
      congr 1
      have hprod := (Nat.mem_divisorsAntidiagonal.mp hx).1
      have hright : 0 < x.2 := Nat.pos_of_ne_zero
        (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hx)
      have hdiv : x.2 ∣ n := by
        refine ⟨x.1, ?_⟩
        simpa [Nat.mul_comm] using hprod.symm
      have hcopRight : Nat.Coprime x.2 N :=
        Nat.Coprime.coprime_dvd_left hdiv hcop
      exact heckePhotonRow_eq_sigma S x.2 hright hcopRight i
    _ = ((vonMangoldt : ArithmeticFunction ℝ) *
          ↑(sigma 1)) n := by
      rfl
    _ = ((ArithmeticFunction.log : ArithmeticFunction ℝ) *
          ↑(ArithmeticFunction.pow 1)) n := hconv

/-! ## 3. Why the ramified endpoint does not spoil the comb ledger -/

/-- The two factorisations of a prime, in antidiagonal form. -/
theorem prime_divisorsAntidiagonal {p : ℕ} (hp : Nat.Prime p) :
    p.divisorsAntidiagonal = ({(1, p), (p, 1)} : Finset (ℕ × ℕ)) := by
  ext x
  obtain ⟨a, b⟩ := x
  simp only [Nat.mem_divisorsAntidiagonal,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨hab, _⟩
    have ha : a ∣ p := ⟨b, hab.symm⟩
    rcases (Nat.dvd_prime hp).mp ha with ha1 | hap
    · left
      subst a
      exact ⟨rfl, by simpa using hab⟩
    · right
      subst a
      have hb1 : b = 1 := Nat.mul_left_cancel hp.pos (by simpa using hab)
      exact ⟨rfl, hb1⟩
  · rintro (h | h)
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, hp.ne_zero⟩
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, hp.ne_zero⟩

/-- At the ramified prime level itself the potentially non-Ward row `T_p` is
multiplied by `vonMangoldt 1 = 0`.  The only surviving factorisation is
`p * 1`, so `T_1 = I` and the same comb identity remains exact. -/
theorem combShellPhotonLedger_eq_logId_at_level_prime
    (S : HeckeTower H N) (hp : Nat.Prime N) (i : Fin H) :
    combShellPhotonLedger S N i =
      ((ArithmeticFunction.log : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.pow 1)) N := by
  have hconv := congrArg (fun f : ArithmeticFunction ℝ => f N)
    RiemannHypothesis.CombBridge.vonMangoldt_mul_sigma_one
  calc
    combShellPhotonLedger S N i =
        ((vonMangoldt : ArithmeticFunction ℝ) * ↑(sigma 1)) N := by
      rw [combShellPhotonLedger, ArithmeticFunction.mul_apply]
      apply Finset.sum_congr rfl
      intro x hx
      have hx' : x = (1, N) ∨ x = (N, 1) := by
        rw [prime_divisorsAntidiagonal hp] at hx
        simpa using hx
      rcases hx' with rfl | rfl
      · simp
      · congr 1
        exact heckePhotonRow_eq_sigma S 1 one_pos (Nat.coprime_one_left N) i
    _ = ((ArithmeticFunction.log : ArithmeticFunction ℝ) *
          ↑(ArithmeticFunction.pow 1)) N := hconv

/-- **All teeth through a prime level.**  For `0 < n ≤ p`, every proper tooth
is unramified; the endpoint tooth is covered by
`combShellPhotonLedger_eq_logId_at_level_prime`.  This is the precise
coefficient statement for walking all `Q^e` up to the golden prime `P`. -/
theorem combShellPhotonLedger_eq_logId_through_prime_level
    (S : HeckeTower H N) (hp : Nat.Prime N) (n : ℕ)
    (hn : 0 < n) (hnN : n ≤ N) (i : Fin H) :
    combShellPhotonLedger S n i =
      ((ArithmeticFunction.log : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.pow 1)) n := by
  rcases lt_or_eq_of_le hnN with hnlt | rfl
  · apply combShellPhotonLedger_eq_logId S n _ i
    exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr
      (Nat.not_dvd_of_pos_of_lt hn hnlt)).symm
  · exact combShellPhotonLedger_eq_logId_at_level_prime S hp i

/-- The same all-teeth statement in the exact `Q -> P` interface used by the
packing involution modules. -/
theorem involutedCombShellPhotonLedger_eq_logId_through_level
    {p : ℕ} (S : RHClose.InvoluteQToP.InvolutedHeckeTower H p) (n : ℕ)
    (hn : 0 < n) (hnp : n ≤ p) (i : Fin H) :
    combShellPhotonLedger S.toHeckeTower n i =
      ((ArithmeticFunction.log : ArithmeticFunction ℝ) *
        ↑(ArithmeticFunction.pow 1)) n :=
  combShellPhotonLedger_eq_logId_through_prime_level
    S.toHeckeTower S.level_prime n hn hnp i

#print axioms homShell_card_eq_brandt
#print axioms normTwoShell_photon_row
#print axioms heckePhotonRow_eq_sigma
#print axioms combShellPhotonLedger_eq_logId
#print axioms combShellPhotonLedger_eq_logId_at_level_prime
#print axioms combShellPhotonLedger_eq_logId_through_prime_level
#print axioms involutedCombShellPhotonLedger_eq_logId_through_level

end

end RHClose.GoldenPackingCombOperator
