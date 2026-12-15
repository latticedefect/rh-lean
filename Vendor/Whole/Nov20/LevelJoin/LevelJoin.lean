-- MOVED from intake/raw/plans_2026-11-20/level_join/LevelJoin.lean@b75b7a677 (whole file, raw).
import Theorems.Thm_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel
import Theorems.Thm_RH_Bet_integrableOn_sq_arch
import Theorems.Thm_RH_OddPrimeTwo_integrableOn_sq_one
import Theorems.Thm_RH_LevelThree_Band_Wire_riemannHypothesis_of_pfLevel_ge_four
import Theorems.Thm_RH_EisChain_archKernelChi3_sub_archKernel
import Definitions.Def_U63_DedekindGaussian
import Definitions.Def_U63_EisensteinChain
import Definitions.Def_RH_Tower_FillM8
import Vendor.Whole.Nov18.SheetIdentity
import Mathlib

/-!
# The level join: the swap combs of `ℚ(i)` and `ℚ(√−3)` are dimension minus mass of the Brandt modules

At every `q` not divisible by `4` (every prime), the number of supersingular classes minus Eichler's mass `(q − 1)/12` is
`(1 − χ₋₄(q))/4 + (1 − χ₋₃(q))/3`, the weights of the two swap combs at `q`. Through the two sheet identities, `ζ`'s
pole-free form at level `x` is the `ℚ(i)` and `ℚ(√−3)` forms less the flip, conductor and mass terms, less twice the
comb weighted by dimension minus mass, less the prime-power parts of the swap combs.
-/

namespace RH.LevelJoin

open RH.Thesis MeasureTheory Set
open scoped ArithmeticFunction

local notation "chi4" => RH.Plans.DedekindGaussian.chi4
local notation "chi3" => RH.EisChain.chi3

/-! ## §1 The count -/

theorem chi4_eq_if (n : ℕ) : chi4 n = if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1 := by
  unfold RH.Plans.DedekindGaussian.chi4
  rw [ZMod.χ₄_nat_eq_if_mod_four]
  split_ifs <;> simp

/-- For `q` not divisible by `4`, the number of supersingular classes at `q` minus Eichler's mass `(q − 1)/12` is
`(1 − χ₋₄(q))/4 + (1 − χ₋₃(q))/3`. On the proof path it identifies a level's dimension minus mass with the weights of the
two swap combs at that level. -/
theorem ssCount_sub_mass (q : ℕ) (hq : ¬ 4 ∣ q) :
    (RH.FillM8.ssCount q : ℝ) - ((q : ℝ) - 1) / 12 = (1 - chi4 q) / 4 + (1 - chi3 q) / 3 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 12 ∧ q = 12 * k + r :=
    ⟨q / 12, q % 12, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod q 12).symm⟩
  rw [chi4_eq_if]
  unfold RH.FillM8.ssCount RH.EisChain.chi3
  have hd : (12 * k + r) / 12 = k := by omega
  have hm : (12 * k + r) % 12 = r := by omega
  have h2 : (12 * k + r) % 2 = r % 2 := by omega
  have h4 : (12 * k + r) % 4 = r % 4 := by omega
  have h3 : (12 * k + r) % 3 = r % 3 := by omega
  have h4r : r % 4 ≠ 0 := by omega
  rw [hd, hm, h2, h4, h3]
  push_cast
  interval_cases r <;> first | (exfalso; omega) | (norm_num; done) | (norm_num; linarith)

theorem not_four_dvd_of_prime {p : ℕ} (hp : p.Prime) : ¬ 4 ∣ p := by
  intro h
  have h2 : 2 ∣ p := dvd_trans (by norm_num) h
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 h2
  subst this
  omega

/-- At every prime the count of `ssCount_sub_mass`. On the proof path it is the coefficient identity applied term by term
to the prime combs. -/
theorem ssCount_sub_mass_prime (p : ℕ) (hp : p.Prime) :
    (RH.FillM8.ssCount p : ℝ) - ((p : ℝ) - 1) / 12 = (1 - chi4 p) / 4 + (1 - chi3 p) / 3 :=
  ssCount_sub_mass p (not_four_dvd_of_prime hp)

/-- For a Brandt certificate good at `q` (`q` not divisible by `4`), its dimension minus a sixth of its masses (the masses
being `12/|Aut|`, a sixth of their sum is Eichler's mass `(q − 1)/12`) is `(1 − χ₋₄(q))/4 + (1 − χ₋₃(q))/3`. On the proof
path it reads the swap combs' weights off the certified Brandt data of each level. -/
theorem dim_sub_mass_of_good {n : ℕ} (c : RH.FillM8.BrandtCert n) {q : ℕ} (hg : c.Good q) (hq : ¬ 4 ∣ q) :
    (n : ℝ) - (∑ i, (c.mass i : ℝ)) / 6 = (1 - chi4 q) / 4 + (1 - chi3 q) / 3 := by
  obtain ⟨hn, hm, -⟩ := hg
  have hm' : 2 * (∑ i, (c.mass i : ℝ)) = (q : ℝ) - 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hm
    push_cast at this
    exact this
  rw [← ssCount_sub_mass q hq, ← hn]
  linarith

/-! ## §2 The combs -/

/-- The prime part of the `ℚ(i)` swap comb: `Σ_{p ≤ x prime} log p (1 − χ₋₄(p)) p^{−1/2} A_g(log p)`. On the proof path
it is the part of the swap comb that the level count weights. -/
noncomputable def swapPrimes4 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    Real.log p * (1 - chi4 p) / Real.sqrt p * autocorr g (Real.log p)

/-- The prime-power part of the `ℚ(i)` swap comb: its terms at `n` not prime. On the proof path it is the remainder of the
swap comb beyond the level count. -/
noncomputable def swapPowers4 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
    Λ n * (1 - chi4 n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The swapped and ramified primes' comb of `ℚ(√−3)`: `Σ_{n ≤ x} Λ(n)(1 − χ₋₃(n)) n^{−1/2} A_g(log n)`. On the proof
path it is the only arithmetic difference between the two sheets of the `ℚ(√−3)` form. -/
noncomputable def swapComb3 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n * (1 - chi3 n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- The prime part of the `ℚ(√−3)` swap comb. On the proof path it is the part the level count weights. -/
noncomputable def swapPrimes3 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
    Real.log p * (1 - chi3 p) / Real.sqrt p * autocorr g (Real.log p)

/-- The prime-power part of the `ℚ(√−3)` swap comb. On the proof path it is the remainder beyond the level count. -/
noncomputable def swapPowers3 (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
    Λ n * (1 - chi3 n) / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

/-- Dimension minus mass at level `p`: `ssCount p − (p − 1)/12`. On the proof path it is the weight of the level comb. -/
noncomputable def dimSubMass (p : ℕ) : ℝ := (RH.FillM8.ssCount p : ℝ) - ((p : ℝ) - 1) / 12

/-- The prime comb weighted by `a`: `Σ_{p ≤ x prime} a(p) log p p^{−1/2} A_g(log p)`. On the proof path, with
`a = dimSubMass`, it is the prime part of the two swap combs read as a sum over Brandt levels. -/
noncomputable def levelComb (x : ℝ) (g : ℝ → ℝ) (a : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, a p * (Real.log p / Real.sqrt p * autocorr g (Real.log p))

/-- The `ℚ(i)` swap comb is its prime part plus its prime-power part. On the proof path it splits off the part the level
count weights. -/
theorem swapComb_eq_primes_add_powers (x : ℝ) (g : ℝ → ℝ) :
    RH.Connect.SheetIdentity.swapComb x g = swapPrimes4 x g + swapPowers4 x g := by
  unfold RH.Connect.SheetIdentity.swapComb swapPrimes4 swapPowers4
  rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]

/-- The `ℚ(√−3)` swap comb is its prime part plus its prime-power part. On the proof path it splits off the part the level
count weights. -/
theorem swapComb3_eq_primes_add_powers (x : ℝ) (g : ℝ → ℝ) :
    swapComb3 x g = swapPrimes3 x g + swapPowers3 x g := by
  unfold swapComb3 swapPrimes3 swapPowers3
  rw [← Finset.sum_filter_add_sum_filter_not _ Nat.Prime]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.1 hp).2]

/-- **The level join.** The prime comb weighted by dimension minus mass is a quarter of the `ℚ(i)` swap primes plus a third
of the `ℚ(√−3)` swap primes. On the proof path it rewrites the prime parts of both swap combs as one sum over Brandt
levels. -/
theorem levelComb_dimSubMass (x : ℝ) (g : ℝ → ℝ) :
    levelComb x g dimSubMass = (1 / 4) * swapPrimes4 x g + (1 / 3) * swapPrimes3 x g := by
  unfold levelComb swapPrimes4 swapPrimes3
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  unfold dimSubMass
  rw [ssCount_sub_mass_prime p (Finset.mem_filter.1 hp).2]
  ring

/-- If at every prime `p ≤ x` the weight `a p` is the dimension minus a sixth of the masses of some Brandt certificate good
at `p`, the comb weighted by `a` is the join of `levelComb_dimSubMass`. On the proof path it lets certified Brandt data
stand for the weights. -/
theorem levelComb_of_certs (x : ℝ) (g : ℝ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ p, p.Prime → p ≤ ⌊x⌋₊ → ∃ n, ∃ c : RH.FillM8.BrandtCert n,
      c.Good p ∧ a p = (n : ℝ) - (∑ i, (c.mass i : ℝ)) / 6) :
    levelComb x g a = (1 / 4) * swapPrimes4 x g + (1 / 3) * swapPrimes3 x g := by
  rw [← levelComb_dimSubMass]
  unfold levelComb
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hpI, hpp⟩ := Finset.mem_filter.1 hp
  obtain ⟨n, c, hg, hap⟩ := ha p hpp (Finset.mem_Icc.1 hpI).2
  have hq := not_four_dvd_of_prime hpp
  rw [hap, dim_sub_mass_of_good c hg hq]
  unfold dimSubMass
  rw [ssCount_sub_mass p hq]

/-! ## §3 The `ℚ(√−3)` sheet identity -/

/-- The `χ₋₃`-twisted comb is `ζ`'s comb minus the `ℚ(√−3)` swap comb. -/
theorem primeCombChi3_eq (x : ℝ) (g : ℝ → ℝ) :
    RH.EisChain.primeCombChi3 x g = primeComb x g - swapComb3 x g := by
  unfold RH.EisChain.primeCombChi3 primeComb swapComb3
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  ring

/-- **The `ℚ(√−3)` sheet identity.** On any `g` whose transform square is integrable against `ζ`'s kernel and against `1`,
the `ℚ(√−3)` form is twice `ζ`'s form less the pole term, plus the flip form, `log 3` times the `L²` mass and twice the
swap comb. On the proof path it is the second sheet the level join reads through. -/
theorem weilFormE_eq_sheets (x : ℝ) (g : ℝ → ℝ)
    (hA : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ) (Ioi 0))
    (h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0)) :
    RH.EisChain.weilFormE x g = 2 * weilForm x g - 2 * poleMoment g ^ 2
      + RH.Connect.SheetIdentity.flipFormChi g
      + Real.log 3 * ((1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) + 2 * swapComb3 x g := by
  have hk : ∀ τ, cosTransform g τ ^ 2 * RH.EisChain.archKernelChi3 τ =
      (cosTransform g τ ^ 2 * archKernel τ + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)))
        + Real.log 3 * cosTransform g τ ^ 2 := fun τ => by
    have := RH.EisChain.archKernelChi3_sub_archKernel τ
    rw [show RH.EisChain.archKernelChi3 τ = archKernel τ + (Real.pi / Real.cosh (Real.pi * τ) + Real.log 3) by
      linarith]
    ring
  have hint : ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * RH.EisChain.archKernelChi3 τ =
      (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
        + (∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ)))
        + Real.log 3 * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2 := by
    have hF := RH.Connect.SheetIdentity.integrableOn_flip h2
    have h12 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * archKernel τ
        + cosTransform g τ ^ 2 * (Real.pi / Real.cosh (Real.pi * τ))) (Ioi 0) := hA.add hF
    have h3 : IntegrableOn (fun τ => Real.log 3 * cosTransform g τ ^ 2) (Ioi 0) := h2.const_mul _
    simp_rw [hk]
    rw [integral_add h12 h3, integral_add hA hF, integral_const_mul]
  unfold RH.EisChain.weilFormE RH.EisChain.weilFormChi3 weilForm RH.Connect.SheetIdentity.flipFormChi
  rw [hint, primeCombChi3_eq]
  ring

/-- The `ℚ(√−3)` sheet identity on a window, with no integrability hypotheses: windows carry them. -/
theorem weilFormE_eq_sheets_of_window {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) :
    RH.EisChain.weilFormE x g = 2 * weilForm x g - 2 * poleMoment g ^ 2
      + RH.Connect.SheetIdentity.flipFormChi g
      + Real.log 3 * ((1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2) + 2 * swapComb3 x g := by
  have h2 : IntegrableOn (fun τ => cosTransform g τ ^ 2) (Ioi 0) := by
    simpa using RH.OddPrimeTwo.integrableOn_sq_one hg
  exact weilFormE_eq_sheets x g (RH.Bet.integrableOn_sq_arch hg) h2

/-! ## §4 The join through the sheets, and the door -/

/-- The `L²` mass `(1/π) ∫₀^∞ ĝ(τ)² dτ`. -/
noncomputable def M (g : ℝ → ℝ) : ℝ := (1 / Real.pi) * ∫ τ in Ioi (0 : ℝ), cosTransform g τ ^ 2

/-- On a pole-free window, `7/6` of `ζ`'s form at level `x` is a quarter of the `ℚ(i)` form plus a third of the `ℚ(√−3)`
form, less `7/12` of the flip form, less the two conductors' share of the mass, less twice the comb weighted by dimension
minus mass, less the prime-power parts of the two swap combs. On the proof path it is `ζ`'s positivity read through the
Brandt levels. -/
theorem weilForm_eq_level {x y : ℝ} {g : ℝ → ℝ} (hg : IsWindow y g) (hM : poleMoment g = 0) :
    (7 / 6) * weilForm x g = (1 / 4) * RH.Plans.DedekindGaussian.weilFormK x g
      + (1 / 3) * RH.EisChain.weilFormE x g
      - (7 / 12) * RH.Connect.SheetIdentity.flipFormChi g
      - ((1 / 4) * Real.log 4 + (1 / 3) * Real.log 3) * M g
      - 2 * levelComb x g dimSubMass
      - ((1 / 2) * swapPowers4 x g + (2 / 3) * swapPowers3 x g) := by
  rw [RH.Connect.SheetIdentity.weilFormK_eq_sheets_of_window (x := x) hg,
    weilFormE_eq_sheets_of_window (x := x) hg, levelComb_dimSubMass,
    swapComb_eq_primes_add_powers, swapComb3_eq_primes_add_powers, hM]
  unfold M
  ring

/-- **The level excess at level `x`**: on every pole-free window of level `x`, a quarter of the `ℚ(i)` form plus a third of
the `ℚ(√−3)` form covers `7/12` of the flip form, the conductors' share of the mass, twice the comb weighted by dimension
minus mass and the prime-power parts of the swap combs. On the proof path it is `PFLevel x` (`pfLevel_iff_levelExcess`). -/
def LevelExcess (x : ℝ) : Prop :=
  ∀ g : ℝ → ℝ, IsWindow x g → poleMoment g = 0 →
    (7 / 12) * RH.Connect.SheetIdentity.flipFormChi g + ((1 / 4) * Real.log 4 + (1 / 3) * Real.log 3) * M g
      + 2 * levelComb x g dimSubMass + ((1 / 2) * swapPowers4 x g + (2 / 3) * swapPowers3 x g)
      ≤ (1 / 4) * RH.Plans.DedekindGaussian.weilFormK x g + (1 / 3) * RH.EisChain.weilFormE x g

/-- Photon-free positivity of `ζ` at level `x` is the level excess at level `x`. -/
theorem pfLevel_iff_levelExcess (x : ℝ) : RH.Thesis.Transfer.PFLevel x ↔ LevelExcess x := by
  constructor
  · intro h g hg hM
    have hW := h g hg hM
    have := weilForm_eq_level (x := x) hg hM
    linarith
  · intro h g hg hM
    have hE := h g hg hM
    have := weilForm_eq_level (x := x) hg hM
    linarith

/-- **Door.** The level excess at every integer level `n ≥ 4` gives Mathlib's `RiemannHypothesis`, through
`pfLevel_iff_levelExcess` and `RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four`. On the proof path it is the
live ladder read through the two CM sheets and the Brandt levels: the open input at each level is that the `ℚ(i)` and
`ℚ(√−3)` forms cover the flip, conductor, level-comb and prime-power terms. -/
theorem riemannHypothesis_of_levelExcess (h : ∀ n : ℕ, 4 ≤ n → LevelExcess (n : ℝ)) : _root_.RiemannHypothesis :=
  RH.LevelThree.Band.Wire.riemannHypothesis_of_pfLevel_ge_four fun n hn => (pfLevel_iff_levelExcess n).2 (h n hn)

end RH.LevelJoin

#print axioms RH.LevelJoin.ssCount_sub_mass
#print axioms RH.LevelJoin.dim_sub_mass_of_good
#print axioms RH.LevelJoin.levelComb_dimSubMass
#print axioms RH.LevelJoin.levelComb_of_certs
#print axioms RH.LevelJoin.weilFormE_eq_sheets
#print axioms RH.LevelJoin.weilForm_eq_level
#print axioms RH.LevelJoin.pfLevel_iff_levelExcess
#print axioms RH.LevelJoin.riemannHypothesis_of_levelExcess
