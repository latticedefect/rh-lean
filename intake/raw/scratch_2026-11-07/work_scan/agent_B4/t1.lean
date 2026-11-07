import Scan.plans_2026_11_05.hammer.WidenKernelNoGo
import Scan.plans_2026_11_03.door_widen.DoorWiden
import Scan.plans_2026_11_03.widen_prime.WidenPrime
import Scan.plans_2026_11_05.hammer.WidenHammer
import Theorems.Thm_RH_Thesis_GoldenNotEventually_kernel_ineq_not_eventually
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
open RH.Thesis RH.Thesis.GoldenNotEventually

-- sealed Golden no-go from the generalised one
example {x : ℝ} (hx : 2 ≤ x ^ Real.goldenRatio) :
    ¬ ∃ τ₁ : ℝ, ∀ τ, τ₁ ≤ τ → (archKernel τ - archKernel (τ / Real.goldenRatio)) / 2
      ≤ primeCos 1 x τ - primeCos Real.goldenRatio (x ^ Real.goldenRatio) τ :=
  RH.Plans.Hammer.WidenKernelNoGo.kernel_ineq_not_eventually_lam Real.one_lt_goldenRatio hx

-- weilForm_succ_eq from the general frozen-comb lemma
example {n : ℕ} (hn : 2 ≤ n) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    weilForm ((n : ℝ) + 1) g = weilForm (n : ℝ) g := by
  have h1 : (1:ℝ) < (n:ℝ) + 1 := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                                    linarith
  have := RH.Plans.DoorWiden.weilForm_eq_of_level h1 (le_refl _) hg
  -- level n+1 -> n: use the sealed one for comparison only
  exact RH.Stitch.TransferStep.weilForm_succ_eq hn hg

-- DoorWiden.weilForm_eq_of_level strictly stronger: n+1 <= x gives W_x = W_(n+1) = W_n
example {n : ℕ} (hn : 2 ≤ n) {x : ℝ} (hx : (n:ℝ)+1 ≤ x) {g : ℝ → ℝ} (hg : IsWindow ((n : ℝ) + 1) g) :
    weilForm x g = weilForm (n : ℝ) g := by
  have h1 : (1:ℝ) < (n:ℝ) + 1 := by have : (2:ℝ) ≤ n := by exact_mod_cast hn
                                    linarith
  rw [RH.Plans.DoorWiden.weilForm_eq_of_level h1 hx hg]
  exact RH.Stitch.TransferStep.weilForm_succ_eq hn hg

-- two copies of the dilation lemmas agree
example (n : ℕ) (hn : 2 ≤ n) (g : ℝ → ℝ) (hg : IsWindow ((n : ℝ) + 1) g) (hM : poleMoment g = 0) :
   _ := RH.Plans.Hammer.WidenHammer.weilForm_step_eq n hn g hg hM

-- WidenPrime weilForm_step at n = n gives succ_eq-type bookkeeping
#check @RH.Plans.WidenPrime.weilForm_step
