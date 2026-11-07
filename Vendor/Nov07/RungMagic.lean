-- VENDORED from intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean@1241520b (whole file; commit 1241520b, each rung of widen_core as one pointwise certificate for the kernel): the module laid out at Gate A as Plans.Nov07.RungMagic, minus the
-- declarations frozen in ['Def_RH_ZQSwitch_RungMagic'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit46. Do not edit; regenerate.
import Theorems.Thm_RH_Hammer_WeilCohnElkies_weilForm_eq_kernel_photon
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_Kx
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cos
import Theorems.Thm_RH_Hammer_WeilCohnElkies_integrableOn_sq_cossum
import Theorems.Thm_RH_Hammer_WeilCohnElkies_spectral_cos_far
import Theorems.Thm_RH_Hammer_WeilCohnElkies_photon_reads_pole
import Theorems.Thm_RH_Thesis_LevyEnergy_autocorr_eq_spectral_real
import Theorems.Thm_RH_Stitch_B2_autocorr_endpoint_zero
import Theorems.Thm_RH_Stitch_TransferStep_weilForm_succ_eq
import Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core
import Definitions.Def_RH_ZQSwitch_RungMagic

/-!
# RungMagic: each rung of `widen_core` is one pointwise certificate for the old kernel

Tom: "keep thinking", "Keep it in Lean" (after the magic-certificate reading of `OneWindow.lean`).

`widen_core` at `n` is photon-free positivity of `weilForm n` on level-`(n+1)` windows. On those windows `weilForm n = weilForm (n+1)`
(`weilForm_succ_eq`), and the level-`(n+1)` kernel is the level-`n` kernel minus one cosine at `log(n+1)` (`Kx_succ`), which sits at the
windows' endpoint and reads nothing (`spectral_cos_ge`, through `autocorr_endpoint_zero`). So a rung needs only a pointwise inequality for
the old kernel `K_n`, lifted by cosines at frequencies `≥ log(n+1)` (endpoint allowed) and a multiple `c` of the photon kernel at the new
length `log(n+1)` (`RungMagic`); the new prime never enters its own rung. Such a certificate gives `weilForm n ≥ (2 − c) M₀²`
(`weilForm_ge_of_rungMagic`), hence the rung, and one per rung gives RH (`riemannHypothesis_of_rungMagic`). The old primes' higher
harmonics `cos(kτ log p)` with `pᵏ ≥ n + 1` are among the allowed cosines. Nothing here constructs a certificate.

Intake (not built). Compile: `lake env lean intake/raw/plans_2026-11-07/zq_switch/RungMagic.lean`.
Checked with `lake env lean` at the pin: every theorem below depends on at most `[propext, Classical.choice, Quot.sound]`.
-/

open MeasureTheory RH.Thesis RH.Hammer.WeilCohnElkies

namespace RH.ZQSwitch.Rung

/-- A cosine at frequency `t ≥ log x` reads nothing on level-`x` windows: `∫ ĝ² cos(τ t) = 0`, the endpoint `t = log x` included (`autocorr_endpoint_zero`). -/
theorem spectral_cos_ge_vendored {x t : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) (ht : Real.log x ≤ t) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Real.cos (τ * t) = 0 := by
  rcases ht.lt_or_eq with hlt | heq
  · exact spectral_cos_far hg hlt
  · have e := RH.Thesis.LevyEnergy.autocorr_eq_spectral_real hg t
    rw [← heq, RH.Stitch.B2.autocorr_endpoint_zero hx hg] at e
    rw [← heq]
    have hpi : (1 / Real.pi) ≠ 0 := by positivity
    exact (mul_eq_zero.mp e.symm).resolve_left hpi

/-- A finite sum of cosines at frequencies `≥ log x` reads nothing on level-`x` windows. -/
theorem spectral_cossum_ge_vendored {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) {N : ℕ} (d s : Fin N → ℝ)
    (hs : ∀ j, Real.log x ≤ s j) :
    ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * ∑ j, d j * Real.cos (τ * s j) = 0 := by
  have : (fun τ => cosTransform g τ ^ 2 * ∑ j, d j * Real.cos (τ * s j)) =
      fun τ => ∑ j, d j * (cosTransform g τ ^ 2 * Real.cos (τ * s j)) := by
    funext τ; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this, integral_finsetSum _ (fun j _ => (integrableOn_sq_cos hg (s j)).const_mul (d j))]
  exact Finset.sum_eq_zero fun j _ => by rw [integral_const_mul, spectral_cos_ge_vendored hx hg (hs j), mul_zero]

/-- Passing from level `n` to `n + 1`, the kernel loses exactly the new prime's term: `K_{n+1}(τ) = K_n(τ) − 2Λ(n+1)/√(n+1) · cos(τ log(n+1))`. -/
theorem Kx_succ_vendored (n : ℕ) (τ : ℝ) :
    Kx ((n : ℝ) + 1) τ = Kx (n : ℝ) τ -
      2 * (ArithmeticFunction.vonMangoldt (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ) * Real.cos (τ * Real.log ((n + 1 : ℕ) : ℝ))) := by
  unfold Kx
  have h1 : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by exact_mod_cast Nat.floor_natCast (n + 1)
  have h0 : ⌊(n : ℝ)⌋₊ = n := Nat.floor_natCast n
  rw [h1, h0, Finset.sum_Icc_succ_top (by omega)]
  ring





/-- A rung certificate at `n ≥ 2` gives `weilForm n g ≥ (2 − c) M₀(g)²` on every level-`(n+1)` window: the new prime's cosine sits at the endpoint and reads nothing, the certificate's cosines read nothing, the photon kernel reads the pole. -/
theorem weilForm_ge_of_rungMagic_vendored {n : ℕ} (hn : 2 ≤ n) (C : RungMagic n) {g : ℝ → ℝ}
    (hg : IsWindow ((n : ℝ) + 1) g) : (2 - C.c) * poleMoment g ^ 2 ≤ weilForm (n : ℝ) g := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (1 : ℝ) < (n : ℝ) + 1 := by linarith
  set L := Real.log ((n : ℝ) + 1)
  set a := ArithmeticFunction.vonMangoldt (n + 1) / Real.sqrt ((n + 1 : ℕ) : ℝ)
  have hlog : Real.log ((n + 1 : ℕ) : ℝ) = L := by simp [L]
  have hKs : ∀ τ, Kx (n : ℝ) τ = Kx ((n : ℝ) + 1) τ + 2 * (a * Real.cos (τ * L)) := by
    intro τ; rw [Kx_succ_vendored, hlog]; ring
  have hKx1 := integrableOn_sq_Kx hg
  have hcosL := integrableOn_sq_cos hg L
  have hcos0 := spectral_cos_ge_vendored hx hg (le_refl L)
  have hKn : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Kx (n : ℝ) τ) (Set.Ioi 0) := by
    have := hKx1.add (hcosL.const_mul (2 * a))
    refine this.congr_fun (fun τ _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply, hKs τ]; ring
  have hIn : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx (n : ℝ) τ =
      ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ := by
    have : (fun τ => cosTransform g τ ^ 2 * Kx (n : ℝ) τ) =
        fun τ => cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ + (2 * a) * (cosTransform g τ ^ 2 * Real.cos (τ * L)) := by
      funext τ; rw [hKs τ]; ring
    rw [this, integral_add hKx1 (hcosL.const_mul _), integral_const_mul, hcos0, mul_zero, add_zero]
  set D : ℝ → ℝ := fun τ => ∑ j, C.d j * Real.cos (τ * C.s j)
  have hD := integrableOn_sq_cossum hg C.d C.s
  have hD0 := spectral_cossum_ge_vendored hx hg C.d C.s C.farS
  obtain ⟨hP, hP0⟩ := photon_reads_pole hg (le_refl L)
  have hnn : 0 ≤ ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx (n : ℝ) τ + D τ + C.c * photonK L τ) :=
    setIntegral_nonneg measurableSet_Ioi fun τ hτ => mul_nonneg (sq_nonneg _) (C.lift τ hτ)
  have hsum : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx (n : ℝ) τ + D τ + C.c * photonK L τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx (n : ℝ) τ)
        + (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * D τ)
        + C.c * ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * photonK L τ := by
    have h3 : IntegrableOn (fun τ => cosTransform g τ ^ 2 * Kx (n : ℝ) τ + cosTransform g τ ^ 2 * D τ) (Set.Ioi 0) :=
      hKn.add hD
    have h4 : IntegrableOn (fun τ => C.c * (cosTransform g τ ^ 2 * photonK L τ)) (Set.Ioi 0) := hP.const_mul C.c
    calc ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx (n : ℝ) τ + D τ + C.c * photonK L τ)
        = ∫ τ in Set.Ioi (0:ℝ), ((cosTransform g τ ^ 2 * Kx (n : ℝ) τ + cosTransform g τ ^ 2 * D τ)
            + C.c * (cosTransform g τ ^ 2 * photonK L τ)) := by congr 1; ext τ; ring
      _ = (∫ τ in Set.Ioi (0:ℝ), (cosTransform g τ ^ 2 * Kx (n : ℝ) τ + cosTransform g τ ^ 2 * D τ))
            + ∫ τ in Set.Ioi (0:ℝ), C.c * (cosTransform g τ ^ 2 * photonK L τ) := integral_add h3 h4
      _ = _ := by rw [integral_add hKn hD, integral_const_mul]
  rw [hsum, hD0, hP0, hIn] at hnn
  rw [← RH.Stitch.TransferStep.weilForm_succ_eq hn hg]
  have hW := weilForm_eq_kernel_photon hg
  have hsplit : ∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * (Kx ((n : ℝ) + 1) τ + 2 * photonK L τ)
      = (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ) + 2 * (Real.pi * poleMoment g ^ 2) := by
    rw [← hP0, ← integral_const_mul, ← integral_add hKx1 (hP.const_mul 2)]
    congr 1; ext τ; ring
  rw [hW, hsplit]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h5 : 0 ≤ (1 / Real.pi) * ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ) + 0 +
      C.c * (Real.pi * poleMoment g ^ 2)) := mul_nonneg (by positivity) hnn
  have e1 : (1 / Real.pi) * ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ) + 0 +
      C.c * (Real.pi * poleMoment g ^ 2)) = (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ)
        + C.c * poleMoment g ^ 2 := by field_simp; try ring
  have e2 : (1 / Real.pi) * ((∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ) + 2 * (Real.pi * poleMoment g ^ 2))
      = (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2 * Kx ((n : ℝ) + 1) τ) + 2 * poleMoment g ^ 2 := by
    field_simp; try ring
  rw [e1] at h5; rw [e2]; linarith

/-- A rung certificate at `n ≥ 2` gives `widen_core` at `n`. -/
theorem widen_core_of_rungMagic_vendored {n : ℕ} (hn : 2 ≤ n) (C : RungMagic n) :
    ∀ g, IsWindow ((n : ℝ) + 1) g → poleMoment g = 0 → 0 ≤ weilForm (n : ℝ) g := by
  intro g hg hM
  have := weilForm_ge_of_rungMagic_vendored hn C hg
  rw [hM] at this; simpa using this

/-- **RH from one pointwise certificate per rung.** If every `n ≥ 2` has a rung certificate, Mathlib's `RiemannHypothesis` holds (through the sealed `riemannHypothesis_of_widen_core`). Each certificate is a pointwise inequality for the old kernel `K_n` with cosines at frequencies `≥ log(n+1)` and the photon kernel at `log(n+1)`. -/
theorem riemannHypothesis_of_rungMagic_vendored (H : ∀ n : ℕ, 2 ≤ n → Nonempty (RungMagic n)) : _root_.RiemannHypothesis :=
  RH.Stitch.riemannHypothesis_of_widen_core fun n hn _ g hg hM =>
    widen_core_of_rungMagic_vendored hn (H n hn).some g hg hM

end RH.ZQSwitch.Rung
