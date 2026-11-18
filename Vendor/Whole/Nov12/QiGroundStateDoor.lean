-- VENDORED from intake/raw/plans_2026-11-12/qi_ground_state_door/QiGroundStateDoor.lean@3af40798e (whole file, sealed as it is; source sha256 87739c033ed3dbd8fb73e25a26707fc7da268869b5f0741f36d5f87c2c4d0440): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- rh-lean's own. Applies the sealed `RH.Hurwitz.riemannHypothesis_of_zeroFree_limit` and the intake
-- `RH.ConnesVSQuad.theorem_6_1_L2` (Gaps), `specialQ_*`, `qForm_*`, `*_phiV_ge`, `qWeil_lower` (Prop41),
-- `RH.ConnesVSQuad.Wire.differentiable_ftOn01`, `qForm_eq_pairing` (WireConnes), `RH.Plans.DedekindGaussian.chi4`,
-- `chi4_cases`, `chiC` (DedekindGaussian); modules in `.lake/intake_build/`.
import Vendor.Whole.Nov10.WireConnes
import Definitions.Def_U63_DedekindGaussian
import Vendor.Nov08.DedekindGaussian
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_cases
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_two
import Theorems.Thm_RH_Plans_DedekindGaussian_chi4_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weightK_nonneg
import Theorems.Thm_RH_Plans_DedekindGaussian_primeComb_add_primeCombChi
import Theorems.Thm_RH_Plans_DedekindGaussian_primeCombChi_three
import Theorems.Thm_RH_Plans_DedekindGaussian_weilFormK_three
import Theorems.Thm_RH_Plans_DedekindGaussian_digamma_sub_digamma_one_sub
import Theorems.Thm_RH_Plans_DedekindGaussian_re_cot_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_re_digamma_three_quarters_sub_one_quarter
import Theorems.Thm_RH_Plans_DedekindGaussian_archKernelChi_sub_archKernel
import Theorems.Thm_RH_Plans_DedekindGaussian_riemannHypothesis_of_dedekindGaussian_ne_zero
import Theorems.Thm_RH_Plans_DedekindGaussian_LFunction_chiC_one_ne_zero
import Theorems.Thm_RH_Hurwitz_riemannHypothesis_of_zeroFree_limit

/-!
# The ground-state door for `ℚ(i)`

The Weil matrix of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` at level `x` on `[0, log x]` in the basis `U_n`: `qWeilK x = qWeil x + qChi x`,
with `qChi x` the matrix of `L(·, χ₋₄)`: its archimedean pairing `qArchChi` (the `ζ` pairing `qArch`, plus `(log 4 / 2) δ₀` and
the density `1/(2 cosh(y/2))`, from `k_χ − k = π sech(πτ) + log 4`; equal to the Lévy pairing of `k_χ`, `qArchChi_eq_levy`) and
the twisted comb `−Σ Λ(n) χ₋₄(n) n^{−1/2} δ_{log n}`. It is of
the special form of Proposition 4.1 (`specialQ_qWeilK`), bounded below (`qWeilK_lower`), so Theorem 6.1 applies at the bottom
`lamStarK x` of its Rayleigh quotients (`theorem_6_1_weilK`). The door `riemannHypothesis_of_weilK_ground_states_limit`:
H2 and H3 at a sequence of levels and the ground states' transforms converging on `Re s > 1/2` to an analytic limit that
vanishes at the zeros of `ζ` there give Mathlib's `RiemannHypothesis`, through the sealed Hurwitz door.
-/

namespace RH.ConnesVSQuad.QiGround

open MeasureTheory Filter Topology Matrix RH.ConnesVS
open scoped ArithmeticFunction ComplexOrder
open RH.Plans.DedekindGaussian (chi4 chi4_cases chiC archKernelChi archKernelChi_sub_archKernel)

/-! ## A general-limit door for special-form kernels -/

/-- Mathlib's `RiemannHypothesis` follows from a sequence of real kernels `q k` of the special form
(`SpecialQ (q k) (a k) (b k)`) whose truncations are bounded below by `lam k` (H1), have a gap `δ k > 0` above `lam k` on
the vectors orthogonal to `ξ k` (H2), and admit even unit trial vectors close to `ξ k` with energy below `lam k + ε` (H3),
`ξ k` even and the Fourier coefficients of `g k` on `(0, 1]`, provided `c k s · ĝ_k(σ_k · (−i (s − 1/2)))` (`c k`
differentiable and zero-free on `Re s > 1/2`, `σ k ≠ 0`, `ĝ = ftOn01 g`) converges locally uniformly on `Re s > 1/2` to an
analytic `L` with `L 2 ≠ 0` that vanishes at
every zero of `ζ` with `Re s > 1/2`, `s ≠ 1`. On the Connes–van Suijlekom route it lets any special-form kernel, the
`ℚ(i)` Weil matrix among them, use the general-limit form of the ground-state door. -/
theorem riemannHypothesis_of_specialQ_ground_states_limit (q : ℕ → ℤ → ℤ → ℝ) (a b : ℕ → ℤ → ℝ)
    (hq : ∀ k, SpecialQ (q k) (a k) (b k)) (lam δ : ℕ → ℝ) (hδ : ∀ k, 0 < δ k)
    (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℕ → ℤ → ℝ)
    (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H1 : ∀ k (N : ℕ) (v : Idx N → ℝ), lam k * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lam k + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (q k) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (q k) N *ᵥ u < lam k + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ)
    (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn
      (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) L atTop {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis := by
  refine RH.Hurwitz.riemannHypothesis_of_zeroFree_limit L hL hL2 hLζ
    (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) (fun k => ?_) (fun k s hs => ?_) hconv
  · exact (hcd k).mul (((RH.ConnesVSQuad.Wire.differentiable_ftOn01 (hg k)).comp
      ((differentiable_id.sub_const _).const_mul _ |>.const_mul _))).differentiableOn
  · intro h
    have h0 := (mul_eq_zero.mp h).resolve_left (hc k s hs)
    have him := RH.ConnesVSQuad.theorem_6_1_L2 (hq k) (lam k) (δ k) (hδ k) (g k) (hg k) (ξ k) (hcoef k)
      (H1 k) (H2 k) (H3 k) (hev k) _ h0
    have hre : (0 : ℝ) < s.re - 1 / 2 := by linarith [show (1 : ℝ) / 2 < s.re from hs]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_im] at him
    have : σ k * (s.re - 1 / 2) = 0 := by nlinarith [him]
    rcases mul_eq_zero.mp this with h1 | h1
    · exact hσ k h1
    · linarith

/-! ## The bottom of the Rayleigh quotients of a kernel bounded below -/

/-- `inf { v·Q_N v : N, v·v = 1 }` for the truncations `Q_N` of a kernel `q`. -/
noncomputable def lamStarOf (q : ℤ → ℤ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (N : ℕ) (v : Idx N → ℝ), v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ trunc q N *ᵥ v}

/-- The bottom `lamStar x` of the Rayleigh quotients of the Weil matrix is `lamStarOf (qWeil x)`. -/
theorem lamStar_eq_lamStarOf (x : ℝ) : lamStar x = lamStarOf (qWeil x) := rfl

/-- If every truncation of `q` is bounded below by `c`, then `c ≤ lamStarOf q` and every truncation is bounded below by
`lamStarOf q`: H1 of Theorem 6.1 at the `λ` to which H2 and H3 refer. -/
theorem H1_of_lower {q : ℤ → ℤ → ℝ} {c : ℝ}
    (hlow : ∀ (N : ℕ) (v : Idx N → ℝ), c * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v) :
    c ≤ lamStarOf q ∧ ∀ (N : ℕ) (v : Idx N → ℝ), lamStarOf q * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc q N *ᵥ v := by
  have hne : {r : ℝ | ∃ (N : ℕ) (v : Idx N → ℝ), v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ trunc q N *ᵥ v}.Nonempty :=
    ⟨_, 0, fun _ => 1, by simp [dotProduct], rfl⟩
  have hlb : ∀ r ∈ {r : ℝ | ∃ (N : ℕ) (v : Idx N → ℝ), v ⬝ᵥ v = 1 ∧ r = v ⬝ᵥ trunc q N *ᵥ v}, c ≤ r := by
    rintro r ⟨N, v, hv, rfl⟩
    simpa [hv] using hlow N v
  refine ⟨le_csInf hne hlb, fun N v => ?_⟩
  by_cases hv : v ⬝ᵥ v = 0
  · rw [dotProduct_self_eq_zero.mp hv]
    simp
  have hpos : 0 < v ⬝ᵥ v :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)) (Ne.symm hv)
  set t := v ⬝ᵥ v with ht
  set e := (Real.sqrt t)⁻¹ with he
  have he2 : e * e = t⁻¹ := by
    rw [he, ← mul_inv, Real.mul_self_sqrt hpos.le]
  have hu : (e • v) ⬝ᵥ (e • v) = 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, he2, ← ht,
      inv_mul_cancel₀ hpos.ne']
  have hq : (e • v) ⬝ᵥ trunc q N *ᵥ (e • v) = (v ⬝ᵥ trunc q N *ᵥ v) / t := by
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, he2,
      inv_mul_eq_div]
  have hle : lamStarOf q ≤ (v ⬝ᵥ trunc q N *ᵥ v) / t := csInf_le ⟨c, hlb⟩ ⟨N, e • v, hu, hq.symm⟩
  exact (le_div_iff₀ hpos).mp hle

/-! ## The archimedean pairing of `L(·, χ₋₄)` on `[0, L]` -/

/-- The density `1/(2 cosh(y/2))`: half of `sech(y/2)`, the `y`-space kernel of `π sech(πτ)` in `k_χ − k`. -/
noncomputable def sechD (y : ℝ) : ℝ := (2 * Real.cosh (y / 2))⁻¹

lemma continuous_sechD : Continuous sechD :=
  (by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).inv₀
    (fun y => (mul_pos two_pos (Real.cosh_pos _)).ne')

lemma sechD_pos (y : ℝ) : 0 < sechD y := inv_pos.mpr (mul_pos two_pos (Real.cosh_pos _))

lemma sechD_le (y : ℝ) : sechD y ≤ 1 / 2 := by
  unfold sechD
  rw [inv_le_comm₀ (mul_pos two_pos (Real.cosh_pos _)) (by norm_num)]
  have := Real.one_le_cosh (y / 2)
  norm_num

lemma intervalIntegrable_sechD (L : ℝ) : IntervalIntegrable sechD volume 0 L :=
  continuous_sechD.intervalIntegrable 0 L

/-- The matrix of the archimedean pairing of `L(·, χ₋₄)` on `[0, L]` in the basis `U_n`: the `ζ` pairing `qArch L`, plus
`(log 4 / 2) δ₀` (entries `(log 4 / 2) k_{mn}(0)`, the matrix `log 4 · 1`), plus the density `1/(2 cosh(y/2))`, with
`k_{mn}(y) = (U_m* ∗ U_n)(y) + (U_m* ∗ U_n)(−y)`. -/
noncomputable def qArchChi (L : ℝ) (m n : ℤ) : ℝ :=
  qArch L m n + (Real.log 4 / 2 * (qPt L 0 m n).re + qDensity L sechD m n)

/-- `ψ` of Proposition 4.1 for the archimedean pairing of `L(·, χ₋₄)`. -/
noncomputable def psiArchChi (L t : ℝ) : ℝ :=
  psiArch L t + (Real.log 4 / 2 * psiDirac L 0 t + psiDensity L sechD t)

lemma hasDerivAt_psiArchChi {L : ℝ} (hL : 0 < L) (t : ℝ) :
    HasDerivAt (psiArchChi L)
      (deriv (psiArch L) t + (Real.log 4 / 2 * deriv (psiDirac L 0) t + deriv (psiDensity L sechD) t)) t :=
  (differentiableAt_psiArch hL t).hasDerivAt.add
    (((hasDerivAt_psiDirac L 0 t).differentiableAt.hasDerivAt.const_mul _).add
      (hasDerivAt_psiDensity hL (intervalIntegrable_sechD L) t).differentiableAt.hasDerivAt)

/-- **Proposition 4.1 for the archimedean pairing of `L(·, χ₋₄)`.** For `L > 0`, `qArchChi L` satisfies `SpecialQ` with
`b n = ψ(n)` and `a n = ψ'(n)` for `ψ = psiArchChi L`. On the `ℚ(i)` route: the `SpecialQ` hypothesis of Theorem 6.1 for
the archimedean part of the `L(·, χ₋₄)` matrix. -/
theorem specialQ_qArchChi {L : ℝ} (hL : 0 < L) :
    SpecialQ (qArchChi L) (fun n => deriv (psiArchChi L) n) (fun n => psiArchChi L n) := by
  have h := specialQ_add (specialQ_arch hL)
    (specialQ_add (specialQ_smul (Real.log 4 / 2) (specialQ_delta hL le_rfl hL.le))
      (specialQ_density hL (intervalIntegrable_sechD L)))
  exact specialQ_congr h (fun _ _ => rfl) (fun n => (hasDerivAt_psiArchChi hL n).deriv.symm) (fun _ => rfl)

/-! ## The matrix of `L(·, χ₋₄)` and of `ζ_{ℚ(i)}` at level `x` -/

/-- The matrix of `L(·, χ₋₄)` at level `x`, `L = log x`: the archimedean pairing `qArchChi L` plus the twisted comb
`−Σ_{1 ≤ k ≤ ⌊x⌋} Λ(k) χ₋₄(k) k^{−1/2} δ_{log k}`. -/
noncomputable def qChi (x : ℝ) (m n : ℤ) : ℝ :=
  qArchChi (Real.log x) m n +
    qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k * chi4 k / Real.sqrt k)) (fun k => Real.log k) m n

/-- `ψ` of Proposition 4.1 for `qChi x`. -/
noncomputable def psiChi (x t : ℝ) : ℝ :=
  psiArchChi (Real.log x) t +
    psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k * chi4 k / Real.sqrt k)) (fun k => Real.log k) t

/-- The Weil matrix of `ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` at level `x`: `qWeil x + qChi x`. -/
noncomputable def qWeilK (x : ℝ) (m n : ℤ) : ℝ := qWeil x m n + qChi x m n

/-- `ψ` of Proposition 4.1 for `qWeilK x`. -/
noncomputable def psiWeilK (x t : ℝ) : ℝ := psiWeil x t + psiChi x t

lemma logs_mem_Icc {x : ℝ} (hx : 1 < x) :
    ∀ k ∈ Finset.Icc 1 ⌊x⌋₊, Real.log (k : ℝ) ∈ Set.Icc 0 (Real.log x) := by
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp hk.2
  exact ⟨Real.log_nonneg hk1, Real.log_le_log (by linarith) hkx⟩

lemma hasDerivAt_psiChi {x : ℝ} (hx : 1 < x) (t : ℝ) :
    HasDerivAt (psiChi x)
      (deriv (psiArchChi (Real.log x)) t +
        deriv (psiDiracComb (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k * chi4 k / Real.sqrt k))
          (fun k => Real.log k)) t) t :=
  (hasDerivAt_psiArchChi (Real.log_pos hx) t).differentiableAt.hasDerivAt.add
    (differentiableAt_psiDiracComb _ _ _ _ t).hasDerivAt

lemma differentiableAt_psiWeil {x : ℝ} (hx : 1 < x) (t : ℝ) : DifferentiableAt ℝ (psiWeil x) t :=
  (differentiableAt_psiArch (Real.log_pos hx) t).add
    ((hasDerivAt_psiDensity (Real.log_pos hx)
      ((by fun_prop : Continuous fun y : ℝ => 2 * Real.cosh (y / 2)).intervalIntegrable 0 (Real.log x))
      t).differentiableAt.add (differentiableAt_psiDiracComb _ _ _ _ t))

/-- **Proposition 4.1 for the matrix of `L(·, χ₋₄)`.** For `x > 1`, `qChi x` satisfies `SpecialQ` with `b n = ψ(n)` and
`a n = ψ'(n)` for `ψ = psiChi x`. -/
theorem specialQ_qChi {x : ℝ} (hx : 1 < x) :
    SpecialQ (qChi x) (fun n => deriv (psiChi x) n) (fun n => psiChi x n) := by
  have h := specialQ_add (specialQ_qArchChi (Real.log_pos hx))
    (specialQ_dirac (Real.log_pos hx) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k * chi4 k / Real.sqrt k))
      (fun k => Real.log k) (logs_mem_Icc hx))
  exact specialQ_congr h (fun _ _ => rfl) (fun n => (hasDerivAt_psiChi hx n).deriv.symm) (fun _ => rfl)

/-- **Proposition 4.1 for the Weil matrix of `ζ_{ℚ(i)}`.** For `x > 1`, `qWeilK x` satisfies `SpecialQ` with `b n = ψ(n)`
and `a n = ψ'(n)` for `ψ = psiWeilK x`. This is the hypothesis `hq` of Theorem 6.1 for the `ℚ(i)` Weil matrix. -/
theorem specialQ_qWeilK {x : ℝ} (hx : 1 < x) :
    SpecialQ (qWeilK x) (fun n => deriv (psiWeilK x) n) (fun n => psiWeilK x n) := by
  have h := specialQ_add (specialQ_qWeil hx) (specialQ_qChi hx)
  refine specialQ_congr h (fun _ _ => rfl) (fun n => ?_) (fun _ => rfl)
  exact (((differentiableAt_psiWeil hx n).hasDerivAt).add
    (hasDerivAt_psiChi hx n).differentiableAt.hasDerivAt).deriv.symm

/-! ## H1: the `ℚ(i)` Weil matrix is bounded below -/

lemma qForm_delta0 (L c : ℝ) {N : ℕ} (v : Idx N → ℝ) :
    qForm (fun m n => c * (qPt L 0 m n).re) v = c * phiV L v 0 := by
  simp only [qForm, phiV, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The quadratic form of the archimedean pairing of `L(·, χ₋₄)`:
`archPair L Φ + (log 4 / 2) Φ(0) + ∫₀ᴸ Φ(y)/(2 cosh(y/2)) dy`. -/
theorem qForm_qArchChi {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) :
    qForm (qArchChi L) v = archPair L (phiV L v) +
      (Real.log 4 / 2 * phiV L v 0 + ∫ y in (0:ℝ)..L, sechD y * phiV L v y) := by
  rw [show qForm (qArchChi L) v = qForm (qArch L) v +
      qForm (fun m n => Real.log 4 / 2 * (qPt L 0 m n).re + qDensity L sechD m n) v from qForm_add _ _ v,
    show qForm (fun m n => Real.log 4 / 2 * (qPt L 0 m n).re + qDensity L sechD m n) v =
      qForm (fun m n => Real.log 4 / 2 * (qPt L 0 m n).re) v + qForm (qDensity L sechD) v from qForm_add _ _ v,
    qForm_qArch hL, qForm_delta0, qForm_qDensity hL (intervalIntegrable_sechD L)]

lemma phiV_zero_nonneg {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) : 0 ≤ phiV L v 0 :=
  (abs_nonneg _).trans (abs_phiV_le hL le_rfl v)

/-- The sech pairing of `Φ` is at least `−(L/2) Φ(0)`: `0 < 1/(2 cosh(y/2)) ≤ 1/2` and `Φ ≥ −Φ(0)` on `[0, L]`. -/
theorem sech_phiV_ge {L : ℝ} (hL : 0 < L) {N : ℕ} (v : Idx N → ℝ) :
    -(L / 2 * phiV L v 0) ≤ ∫ y in (0:ℝ)..L, sechD y * phiV L v y := by
  have hint : IntervalIntegrable (fun y => sechD y * phiV L v y) volume 0 L := by
    have h : (fun y => sechD y * phiV L v y) =
        fun y => ∑ i, ∑ j, v i * v j * (sechD y * (qPt L y i.1 j.1).re) := by
      funext y
      simp only [phiV, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h]
    exact intervalIntegrable_fun_sum _ fun i _ => intervalIntegrable_fun_sum _ fun j _ =>
      (intervalIntegrable_density_qPt hL (intervalIntegrable_sechD L) i.1 j.1).const_mul _
  have h0 := phiV_zero_nonneg hL v
  have hmono := intervalIntegral.integral_mono_on hL.le
    (intervalIntegrable_const (c := -(1 / 2 * phiV L v 0))) hint fun y hy => by
      have h1 := neg_le_of_abs_le (abs_phiV_le hL hy.1 v)
      have h2 := sechD_pos y
      have h3 := sechD_le y
      nlinarith [mul_le_mul_of_nonneg_left h1 h2.le, mul_le_mul_of_nonneg_right h3 h0]
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  linarith

/-- The twisted prime pairing of `Φ` is at least `−S_x Φ(0)`, `S_x = Σ_{n ≤ x} Λ(n) n^{−1/2}`: `|χ₋₄| ≤ 1` and
`|Φ(log k)| ≤ Φ(0)`. -/
theorem primesChi_phiV_ge {x : ℝ} (hx : 1 < x) {N : ℕ} (v : Idx N → ℝ) :
    -RH.Thesis.LevyEnergy.combMass x * phiV (Real.log x) v 0 ≤
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ k * chi4 k / Real.sqrt k) * phiV (Real.log x) v (Real.log k) := by
  have hL := Real.log_pos hx
  have h0 := phiV_zero_nonneg hL v
  rw [RH.Thesis.LevyEnergy.combMass, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hw : 0 ≤ Λ k / Real.sqrt k := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hab := abs_phiV_le hL (Real.log_nonneg hk1) v
  have hχΦ : chi4 k * phiV (Real.log x) v (Real.log k) ≤ phiV (Real.log x) v 0 := by
    rcases chi4_cases k with h | h | h <;> rw [h]
    · linarith
    · linarith [le_abs_self (phiV (Real.log x) v (Real.log k))]
    · linarith [neg_abs_le (phiV (Real.log x) v (Real.log k))]
  rw [show -(Λ k * chi4 k / Real.sqrt k) * phiV (Real.log x) v (Real.log k) =
      -(Λ k / Real.sqrt k) * (chi4 k * phiV (Real.log x) v (Real.log k)) by ring, ← neg_mul]
  exact mul_le_mul_of_nonpos_left hχΦ (neg_nonpos.mpr hw)

/-- The explicit lower bound of `qChi x`: `2c_L + log 4 − log x − 2 S_x`, `c_L = (k(0) + ∫_{log x}^∞ w)/2`. -/
noncomputable def lamChi (x : ℝ) : ℝ :=
  (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi (Real.log x), levyW u) + Real.log 4 - Real.log x
    - 2 * RH.Thesis.LevyEnergy.combMass x

/-- The quadratic form of `qChi x` is the pairing of `Φ` with the archimedean pairing of `L(·, χ₋₄)` and the twisted comb. -/
theorem qForm_qChi {x : ℝ} (hx : 1 < x) {N : ℕ} (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qChi x) N *ᵥ v = archPair (Real.log x) (phiV (Real.log x) v) +
      (Real.log 4 / 2 * phiV (Real.log x) v 0 + ∫ y in (0:ℝ)..Real.log x, sechD y * phiV (Real.log x) v y) +
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ k * chi4 k / Real.sqrt k) * phiV (Real.log x) v (Real.log k) := by
  rw [dotProduct_trunc, show qForm (qChi x) v = qForm (qArchChi (Real.log x)) v +
      qForm (qDirac (Real.log x) (Finset.Icc 1 ⌊x⌋₊) (fun k => -(Λ k * chi4 k / Real.sqrt k))
        (fun k => Real.log k)) v from qForm_add _ _ v,
    qForm_qArchChi (Real.log_pos hx), qForm_qDirac]

/-- **The matrix of `L(·, χ₋₄)` is bounded below.** For `x > 1`, `lamChi x · v·v ≤ v·Q^χ_N v`. -/
theorem qChi_lower {x : ℝ} (hx : 1 < x) (N : ℕ) (v : Idx N → ℝ) :
    lamChi x * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qChi x) N *ᵥ v := by
  have hL := Real.log_pos hx
  have key : lamChi x * (v ⬝ᵥ v) =
      (RH.Thesis.archKernel 0 + ∫ u in Set.Ioi (Real.log x), levyW u) / 2 * phiV (Real.log x) v 0 +
        (Real.log 4 / 2 * phiV (Real.log x) v 0 + -(Real.log x / 2 * phiV (Real.log x) v 0)) +
          -RH.Thesis.LevyEnergy.combMass x * phiV (Real.log x) v 0 := by
    rw [phiV_zero hL, lamChi]
    ring
  rw [qForm_qChi hx, key]
  have h1 := archPair_phiV_ge hL v
  have h2 := sech_phiV_ge hL v
  have h3 := primesChi_phiV_ge hx v
  linarith

/-- The explicit lower bound of `qWeilK x`: `lamWeil x + lamChi x`. -/
noncomputable def lamWeilK (x : ℝ) : ℝ := lamWeil x + lamChi x

lemma dotProduct_trunc_qWeilK (x : ℝ) {N : ℕ} (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qWeilK x) N *ᵥ v = v ⬝ᵥ trunc (qWeil x) N *ᵥ v + v ⬝ᵥ trunc (qChi x) N *ᵥ v := by
  rw [dotProduct_trunc, dotProduct_trunc, dotProduct_trunc]
  exact qForm_add _ _ v

/-- **The `ℚ(i)` Weil matrix is bounded below.** For `x > 1`, every truncation of `qWeilK x` satisfies
`lamWeilK x · v·v ≤ v·Q^K_N v`. -/
theorem qWeilK_lower {x : ℝ} (hx : 1 < x) (N : ℕ) (v : Idx N → ℝ) :
    lamWeilK x * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeilK x) N *ᵥ v := by
  rw [dotProduct_trunc_qWeilK, lamWeilK, add_mul]
  exact add_le_add (qWeil_lower hx N v) (qChi_lower hx N v)

/-- `λ*_K(x)`: the bottom of the Rayleigh quotients of the truncations of `qWeilK x`. -/
noncomputable def lamStarK (x : ℝ) : ℝ := lamStarOf (qWeilK x)

/-- `lamWeilK x ≤ lamStarK x`. -/
theorem lamWeilK_le_lamStarK {x : ℝ} (hx : 1 < x) : lamWeilK x ≤ lamStarK x :=
  (H1_of_lower (qWeilK_lower hx)).1

/-- **H1 for the `ℚ(i)` Weil matrix at the bottom of the spectrum.** For `x > 1`, every truncation of `qWeilK x` satisfies
`λ*_K(x) v·v ≤ v·Q^K_N v`. This is H1 of Theorem 6.1 at the `λ` to which H2 and H3 refer. -/
theorem H1_weilK {x : ℝ} (hx : 1 < x) :
    ∀ (N : ℕ) (v : Idx N → ℝ), lamStarK x * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeilK x) N *ᵥ v :=
  (H1_of_lower (qWeilK_lower hx)).2

/-- **Theorem 6.1 for the `ℚ(i)` Weil matrix.** For `x > 1`, under H2 (a gap `δ > 0` above `λ*_K(x)` on `ξ^⊥`), H3 (even unit
trial vectors close to `ξ` with energy near `λ*_K(x)`), `ξ` even and the Fourier coefficients of `g` on `(0, 1]`, every zero
of `ftOn01 g` is real. On the `ℚ(i)` route: what makes the ground states' transforms zero-free off the real line. -/
theorem theorem_6_1_weilK {x : ℝ} (hx : 1 < x) (δ : ℝ) (hδ : 0 < δ) (g : ℝ → ℂ)
    (hg : MemLp g 2 (volume.restrict (Set.Ioc 0 1))) (ξ : ℤ → ℝ)
    (hcoef : ∀ j, fourierCoeffOn zero_lt_one g j = ξ j)
    (H2 : ∀ (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ i.1) = 0 →
      (lamStarK x + δ) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeilK x) N *ᵥ v)
    (H3 : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeilK x) N *ᵥ u < lamStarK x + ε)
    (hev : ∀ j, ξ (-j) = ξ j) : ∀ z : ℂ, ftOn01 g z = 0 → z.im = 0 :=
  RH.ConnesVSQuad.theorem_6_1_L2 (specialQ_qWeilK hx) (lamStarK x) δ hδ g hg ξ hcoef (H1_weilK hx) H2 H3 hev

/-! ## The door -/

/-- Mathlib's `RiemannHypothesis` follows from a sequence of levels `x k > 1` at which the Weil matrix `qWeilK (x k)` of
`ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` (the `ζ` matrix `qWeil`, the archimedean pairing of `L(·, χ₋₄)` and the twisted comb on
`[0, log x k]`, in the basis `U_n`) has a gap `δ k > 0` above `lamStarK (x k)` on the vectors orthogonal to the ground state
`ξ k` (H2) and even unit trial vectors close to `ξ k` with energy below `lamStarK (x k) + ε` (H3), `ξ k` even and the Fourier
coefficients of `g k` on `(0, 1]`, provided `c k s · ĝ_k(σ_k · (−i (s − 1/2)))` (`c k` differentiable and
zero-free on `Re s > 1/2`, `σ k ≠ 0`, `ĝ = ftOn01 g`) converges locally uniformly on `Re s > 1/2` to an analytic `L` with `L 2 ≠ 0` that vanishes at every zero of `ζ` with
`Re s > 1/2`, `s ≠ 1`. On the `ℚ(i)` route this is the Connes–van Suijlekom ground-state door with the general limit. -/
theorem riemannHypothesis_of_weilK_ground_states_limit (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStarK (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeilK (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeilK (x k)) N *ᵥ u < lamStarK (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ)
    (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLζ : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn
      (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) L atTop {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_specialQ_ground_states_limit (fun k => qWeilK (x k))
    (fun k n => deriv (psiWeilK (x k)) n) (fun k n => psiWeilK (x k) n) (fun k => specialQ_qWeilK (hx k))
    (fun k => lamStarK (x k)) δ hδ g hg ξ hcoef (fun k => H1_weilK (hx k)) H2 H3 hev c hcd hc σ hσ L hL hL2 hLζ hconv

/-- The door `riemannHypothesis_of_weilK_ground_states_limit` with the limit vanishing at every zero of
`ζ_{ℚ(i)} = ζ · L(·, χ₋₄)` with `Re s > 1/2`, `s ≠ 1`: each zero of `ζ` is one. On the `ℚ(i)` route: the shape of a limit
that carries the zeros of the Dedekind ζ of `ℚ(i)`. -/
theorem riemannHypothesis_of_weilK_ground_states_limit_dedekind (x : ℕ → ℝ) (hx : ∀ k, 1 < x k) (δ : ℕ → ℝ)
    (hδ : ∀ k, 0 < δ k) (g : ℕ → ℝ → ℂ) (hg : ∀ k, MemLp (g k) 2 (volume.restrict (Set.Ioc 0 1)))
    (ξ : ℕ → ℤ → ℝ) (hcoef : ∀ k j, fourierCoeffOn zero_lt_one (g k) j = ξ k j)
    (H2 : ∀ k (N : ℕ) (v : Idx N → ℝ), (∑ i, v i * ξ k i.1) = 0 →
      (lamStarK (x k) + δ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ trunc (qWeilK (x k)) N *ᵥ v)
    (H3 : ∀ k, ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (u : Idx N → ℝ), (∀ i, u i.neg = u i) ∧ u ⬝ᵥ u = 1 ∧
      ∑' j, (extZ u j - ξ k j) ^ 2 < ε ^ 2 ∧ u ⬝ᵥ trunc (qWeilK (x k)) N *ᵥ u < lamStarK (x k) + ε)
    (hev : ∀ k j, ξ k (-j) = ξ k j) (c : ℕ → ℂ → ℂ)
    (hcd : ∀ k, DifferentiableOn ℂ (c k) {s : ℂ | 1 / 2 < s.re})
    (hc : ∀ k s, 1 / 2 < s.re → c k s ≠ 0) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (L : ℂ → ℂ) (hL : AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re}) (hL2 : L 2 ≠ 0)
    (hLK : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 →
      riemannZeta s * DirichletCharacter.LFunction chiC s = 0 → L s = 0)
    (hconv : TendstoLocallyUniformlyOn
      (fun k s => c k s * ftOn01 (g k) ((σ k : ℂ) * (-Complex.I * (s - 1 / 2)))) L atTop {s : ℂ | 1 / 2 < s.re}) :
    _root_.RiemannHypothesis :=
  riemannHypothesis_of_weilK_ground_states_limit x hx δ hδ g hg ξ hcoef H2 H3 hev c hcd hc σ hσ L hL hL2
    (fun s hs hs1 hz => hLK s hs hs1 (by rw [hz, zero_mul])) hconv

/-! ## The quadratic form as a pairing on `[0, log x]` -/

/-- For `x > 1` and a real vector `v` on `{−N, …, N}`, with `f = Σ_k v_k U_k` on `[0, log x]` and
`Φ(y) = Re((f* ∗ f)(y) + (f* ∗ f)(−y))`: `v·Q^χ_N v = archPair L Φ + log 4 ∫ |f|² + ∫₀ᴸ Φ(y)/(2 cosh(y/2)) dy
+ Σ_{n ≤ x} (−Λ(n) χ₋₄(n) n^{−1/2}) Φ(log n)`, `L = log x`. On the `ℚ(i)` route: the matrix `qChi x` is the form of this one
pairing, the archimedean pairing of `L(·, χ₋₄)` read from `k_χ − k = π sech(πτ) + log 4` plus the twisted comb. -/
theorem qFormChi_eq_pairing {x : ℝ} (hx : 1 < x) (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qChi x) N *ᵥ v =
      archPair (Real.log x) (fun y => (convStar (fV (Real.log x) v) (fV (Real.log x) v) y
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-y)).re)
      + Real.log 4 * (∫ t, ‖fV (Real.log x) v t‖ ^ 2)
      + (∫ y in (0:ℝ)..Real.log x, sechD y *
          (convStar (fV (Real.log x) v) (fV (Real.log x) v) y
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-y)).re)
      + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n * chi4 n / Real.sqrt (n : ℝ)) *
          (convStar (fV (Real.log x) v) (fV (Real.log x) v) (Real.log (n : ℝ))
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-Real.log (n : ℝ))).re := by
  have hL := Real.log_pos hx
  rw [qForm_qChi hx]
  set L := Real.log x with hLdef
  set Φ : ℝ → ℝ := fun y => (convStar (fV L v) (fV L v) y + convStar (fV L v) (fV L v) (-y)).re with hΦ
  have heq : ∀ y, 0 ≤ y → phiV L v y = Φ y := fun y hy => phiV_eq hL hy v
  have h0 : phiV L v 0 = 2 * ∫ t, ‖fV L v t‖ ^ 2 := by
    rw [phiV_eq hL le_rfl, neg_zero, convStar_self_zero, ← Complex.ofReal_add, Complex.ofReal_re]
    ring
  have harch : archPair L (phiV L v) = archPair L Φ := by
    unfold archPair
    rw [heq 0 le_rfl]
    congr 2
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL.le] at hy
    simp only [heq y hy.1]
  have hsech : (∫ y in (0:ℝ)..L, sechD y * phiV L v y) = ∫ y in (0:ℝ)..L, sechD y * Φ y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hL.le] at hy
    simp only [heq y hy.1]
  have hprimes : (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ k * chi4 k / Real.sqrt k) * phiV L v (Real.log k))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n * chi4 n / Real.sqrt (n : ℝ)) * Φ (Real.log n) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
    rw [heq _ (Real.log_nonneg hk1)]
  rw [harch, hsech, hprimes, h0]
  ring

/-- For `x > 1` and a real vector `v` on `{−N, …, N}`, with `f = Σ_k v_k U_k` on `[0, log x]` and
`Φ(y) = Re((f* ∗ f)(y) + (f* ∗ f)(−y))`: `v·Q^K_N v = ∫₀ᴸ 2cosh(y/2) Φ(y) dy + 2 archPair L Φ + log 4 ∫ |f|²
+ ∫₀ᴸ Φ(y)/(2 cosh(y/2)) dy + Σ_{n ≤ x} (−Λ(n)(1 + χ₋₄(n)) n^{−1/2}) Φ(log n)`, `L = log x`. On the `ℚ(i)` route: the matrix
`qWeilK x` is the form of the pairing of `ζ_{ℚ(i)}`: pole density, the two archimedean pairings, and the comb with
weights `Λ(n)(1 + χ₋₄(n))`. -/
theorem qFormK_eq_pairing {x : ℝ} (hx : 1 < x) (N : ℕ) (v : Idx N → ℝ) :
    v ⬝ᵥ trunc (qWeilK x) N *ᵥ v =
      (∫ y in (0:ℝ)..Real.log x, 2 * Real.cosh (y / 2) *
          (convStar (fV (Real.log x) v) (fV (Real.log x) v) y
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-y)).re)
      + 2 * archPair (Real.log x) (fun y => (convStar (fV (Real.log x) v) (fV (Real.log x) v) y
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-y)).re)
      + Real.log 4 * (∫ t, ‖fV (Real.log x) v t‖ ^ 2)
      + (∫ y in (0:ℝ)..Real.log x, sechD y *
          (convStar (fV (Real.log x) v) (fV (Real.log x) v) y
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-y)).re)
      + ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n * (1 + chi4 n) / Real.sqrt (n : ℝ)) *
          (convStar (fV (Real.log x) v) (fV (Real.log x) v) (Real.log (n : ℝ))
            + convStar (fV (Real.log x) v) (fV (Real.log x) v) (-Real.log (n : ℝ))).re := by
  rw [dotProduct_trunc_qWeilK, RH.ConnesVSQuad.Wire.qForm_eq_pairing hx, qFormChi_eq_pairing hx]
  have hsum : ∀ (F : ℕ → ℝ), (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n / Real.sqrt (n : ℝ)) * F n)
      + (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n * chi4 n / Real.sqrt (n : ℝ)) * F n)
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, -(Λ n * (1 + chi4 n) / Real.sqrt (n : ℝ)) * F n := by
    intro F
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [← hsum]
  ring

/-! ## The archimedean pairing of `L(·, χ₋₄)` in its Lévy form -/

/-- The Lévy weight `w_χ(u) = 2e^{−3u/2}/(1 − e^{−2u})` (`Σ_n 2e^{−(2n+3/2)u}` for `u > 0`), the weight of
`Re ψ(3/4 + iτ/2)` as `levyW` is that of `Re ψ(1/4 + iτ/2)`. -/
noncomputable def levyWChi (u : ℝ) : ℝ := 2 * Real.exp (-(3 * u) / 2) / (1 - Real.exp (-2 * u))

/-- `w(u) − w_χ(u) = sech(u/2) = 2 · sechD u` for `u > 0`. On the `ℚ(i)` route: the `y`-space form of
`k_χ − k = π sech(πτ) + log 4` on the weights. -/
theorem levyW_sub_levyWChi {u : ℝ} (hu : 0 < u) : levyW u - levyWChi u = 2 * sechD u := by
  have ha : 0 < Real.exp (-u / 2) := Real.exp_pos _
  have ha1 : Real.exp (-u / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  set a := Real.exp (-u / 2) with hadef
  have ha0 : a ≠ 0 := ha.ne'
  have e3 : Real.exp (-(3 * u) / 2) = a ^ 3 := by
    rw [hadef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e4 : Real.exp (-2 * u) = a ^ 4 := by
    rw [hadef, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have eu : Real.exp (u / 2) = a⁻¹ := by
    rw [hadef, ← Real.exp_neg]; congr 1; ring
  have eu' : Real.exp (-(u / 2)) = a := by
    rw [hadef]; congr 1; ring
  have ec : Real.cosh (u / 2) = (1 + a ^ 2) / (2 * a) := by
    rw [Real.cosh_eq, eu, eu']
    field_simp
  have h4 : 1 - a ^ 4 ≠ 0 := by
    have := pow_lt_one₀ ha.le ha1 (n := 4) (by norm_num); linarith
  have h2 : 1 + a ^ 2 ≠ 0 := by positivity
  unfold levyW levyWChi sechD
  rw [e3, e4, ec, ← hadef]
  field_simp
  ring

lemma hasDerivAt_four_arctan_exp (u : ℝ) :
    HasDerivAt (fun u => 4 * Real.arctan (Real.exp (u / 2))) (2 * sechD u) u := by
  have h := (((hasDerivAt_id' u).div_const 2).exp.arctan).const_mul 4
  refine h.congr_deriv ?_
  have hb : 0 < Real.exp (u / 2) := Real.exp_pos _
  unfold sechD
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

lemma tendsto_four_arctan_exp :
    Tendsto (fun u => 4 * Real.arctan (Real.exp (u / 2))) atTop (𝓝 (2 * Real.pi)) := by
  have h1 : Tendsto (fun u : ℝ => Real.exp (u / 2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const two_pos)
  have h2 := ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1).const_mul 4
  rw [show 2 * Real.pi = 4 * (Real.pi / 2) by ring]
  exact h2

lemma integrableOn_sech_Ioi (L : ℝ) : IntegrableOn (fun u => 2 * sechD u) (Set.Ioi L) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun u _ => hasDerivAt_four_arctan_exp u)
    (fun u _ => by have := sechD_pos u; linarith) tendsto_four_arctan_exp

/-- `∫₀ᴸ sech(y/2) dy = 4 arctan(e^{L/2}) − π`. -/
theorem integral_sech {L : ℝ} :
    ∫ y in (0:ℝ)..L, 2 * sechD y = 4 * Real.arctan (Real.exp (L / 2)) - Real.pi := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hasDerivAt_four_arctan_exp u)
    ((continuous_const.mul continuous_sechD).intervalIntegrable 0 L)]
  simp only [zero_div, Real.exp_zero, Real.arctan_one]
  ring

/-- `∫_L^∞ sech(u/2) du = 2π − 4 arctan(e^{L/2})`; with `integral_sech`, `∫₀^∞ sech(u/2) du = π`. -/
theorem integral_sech_Ioi (L : ℝ) :
    ∫ u in Set.Ioi L, 2 * sechD u = 2 * Real.pi - 4 * Real.arctan (Real.exp (L / 2)) :=
  integral_Ioi_of_hasDerivAt_of_nonneg' (fun u _ => hasDerivAt_four_arctan_exp u)
    (fun u _ => by have := sechD_pos u; linarith) tendsto_four_arctan_exp

lemma integral_Ioi_levyWChi {L : ℝ} (hL : 0 < L) :
    ∫ u in Set.Ioi L, levyWChi u = (∫ u in Set.Ioi L, levyW u) - ∫ u in Set.Ioi L, 2 * sechD u := by
  rw [← integral_sub (integrableOn_levyW_Ioi hL) (integrableOn_sech_Ioi L)]
  refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
  have := levyW_sub_levyWChi (hL.trans hu)
  linarith

/-- `k_χ(0) = k(0) + π + log 4`. -/
lemma archKernelChi_zero : archKernelChi 0 = RH.Thesis.archKernel 0 + Real.pi + Real.log 4 := by
  have := archKernelChi_sub_archKernel 0
  rw [mul_zero, Real.cosh_zero, div_one] at this
  linarith

/-- The archimedean pairing of `L(·, χ₋₄)` on `[0, L]` in the shape of `archPair`:
`c^χ_L φ(0) + ½ ∫₀ᴸ w_χ(y)(φ(0) − φ(y)) dy`, `c^χ_L = (k_χ(0) + ∫_L^∞ w_χ)/2`, with `k_χ = archKernelChi`. -/
noncomputable def archPairChiLevy (L : ℝ) (φ : ℝ → ℝ) : ℝ :=
  (archKernelChi 0 + ∫ u in Set.Ioi L, levyWChi u) / 2 * φ 0
    + (1 / 2) * ∫ y in (0:ℝ)..L, levyWChi y * (φ 0 - φ y)

/-- **The two forms of the archimedean pairing of `L(·, χ₋₄)` agree.** For `L > 0`, `φ` continuous on `[0, L]` and
`y ↦ w(y)(φ(0) − φ(y))` integrable there, the Lévy form with `k_χ(0)` and `w_χ` equals `archPair L φ + (log 4 / 2) φ(0)
+ ∫₀ᴸ φ(y)/(2 cosh(y/2)) dy`. On the `ℚ(i)` route: the matrix `qArchChi` is the pairing of `k_χ` in the same shape as
`qArch` is that of `k` (`qArchChi_eq_levy`). -/
theorem archPairChiLevy_eq {L : ℝ} (hL : 0 < L) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 L))
    (hw : IntervalIntegrable (fun y => levyW y * (φ 0 - φ y)) volume 0 L) :
    archPairChiLevy L φ = archPair L φ + (Real.log 4 / 2 * φ 0 + ∫ y in (0:ℝ)..L, sechD y * φ y) := by
  have hs : IntervalIntegrable (fun y => 2 * sechD y * (φ 0 - φ y)) volume 0 L :=
    ((continuous_const.mul continuous_sechD).continuousOn.mul (continuousOn_const.sub hφ)).intervalIntegrable_of_Icc
      hL.le
  have hφi : IntervalIntegrable (fun y => sechD y * φ y) volume 0 L :=
    (continuous_sechD.continuousOn.mul hφ).intervalIntegrable_of_Icc hL.le
  have hFP : ∫ y in (0:ℝ)..L, levyWChi y * (φ 0 - φ y) =
      (∫ y in (0:ℝ)..L, levyW y * (φ 0 - φ y)) - ∫ y in (0:ℝ)..L, 2 * sechD y * (φ 0 - φ y) := by
    rw [← intervalIntegral.integral_sub hw hs]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun y hy => ?_)
    rw [Set.uIoc_of_le hL.le] at hy
    have := levyW_sub_levyWChi hy.1
    rw [show levyWChi y = levyW y - 2 * sechD y by linarith]
    ring
  have hsplit : ∫ y in (0:ℝ)..L, 2 * sechD y * (φ 0 - φ y) =
      φ 0 * (∫ y in (0:ℝ)..L, 2 * sechD y) - 2 * ∫ y in (0:ℝ)..L, sechD y * φ y := by
    rw [show (fun y => 2 * sechD y * (φ 0 - φ y)) = fun y => φ 0 * (2 * sechD y) - 2 * (sechD y * φ y) by
        funext y; ring,
      intervalIntegral.integral_sub
        (((intervalIntegrable_sechD L).const_mul 2).const_mul (φ 0)) (hφi.const_mul 2)]
    simp only [intervalIntegral.integral_const_mul]
  unfold archPairChiLevy archPair
  rw [hFP, hsplit, integral_sech, integral_Ioi_levyWChi hL, integral_sech_Ioi, archKernelChi_zero]
  ring

/-- **`qArchChi` is the Lévy pairing of `k_χ`.** For `L > 0`, the entry `qArchChi L m n` is `archPairChiLevy L` applied to
`y ↦ k_{mn}(y)`: the matrix of the archimedean pairing of `L(·, χ₋₄)` in the form `c^χ_L δ₀ + ½ FP_{w_χ}` with
`c^χ_L = (k_χ(0) + ∫_L^∞ w_χ)/2`, as `qArch` is for `ζ`. -/
theorem qArchChi_eq_levy {L : ℝ} (hL : 0 < L) (m n : ℤ) :
    qArchChi L m n = archPairChiLevy L (fun y => (qPt L y m n).re) := by
  rw [archPairChiLevy_eq hL ((continuous_kC L m n).continuousOn.congr fun y hy => qPt_re_kC hL hy.1 hy.2 m n)
    (intervalIntegrable_FP_qPt hL (intervalIntegrable_mul_levyW hL) m n)]
  rfl

end RH.ConnesVSQuad.QiGround

#print axioms RH.ConnesVSQuad.QiGround.riemannHypothesis_of_specialQ_ground_states_limit
#print axioms RH.ConnesVSQuad.QiGround.lamStar_eq_lamStarOf
#print axioms RH.ConnesVSQuad.QiGround.H1_of_lower
#print axioms RH.ConnesVSQuad.QiGround.continuous_sechD
#print axioms RH.ConnesVSQuad.QiGround.sechD_pos
#print axioms RH.ConnesVSQuad.QiGround.sechD_le
#print axioms RH.ConnesVSQuad.QiGround.intervalIntegrable_sechD
#print axioms RH.ConnesVSQuad.QiGround.hasDerivAt_psiArchChi
#print axioms RH.ConnesVSQuad.QiGround.specialQ_qArchChi
#print axioms RH.ConnesVSQuad.QiGround.logs_mem_Icc
#print axioms RH.ConnesVSQuad.QiGround.hasDerivAt_psiChi
#print axioms RH.ConnesVSQuad.QiGround.differentiableAt_psiWeil
#print axioms RH.ConnesVSQuad.QiGround.specialQ_qChi
#print axioms RH.ConnesVSQuad.QiGround.specialQ_qWeilK
#print axioms RH.ConnesVSQuad.QiGround.qForm_delta0
#print axioms RH.ConnesVSQuad.QiGround.qForm_qArchChi
#print axioms RH.ConnesVSQuad.QiGround.phiV_zero_nonneg
#print axioms RH.ConnesVSQuad.QiGround.sech_phiV_ge
#print axioms RH.ConnesVSQuad.QiGround.primesChi_phiV_ge
#print axioms RH.ConnesVSQuad.QiGround.qForm_qChi
#print axioms RH.ConnesVSQuad.QiGround.qChi_lower
#print axioms RH.ConnesVSQuad.QiGround.dotProduct_trunc_qWeilK
#print axioms RH.ConnesVSQuad.QiGround.qWeilK_lower
#print axioms RH.ConnesVSQuad.QiGround.lamWeilK_le_lamStarK
#print axioms RH.ConnesVSQuad.QiGround.H1_weilK
#print axioms RH.ConnesVSQuad.QiGround.theorem_6_1_weilK
#print axioms RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit
#print axioms RH.ConnesVSQuad.QiGround.riemannHypothesis_of_weilK_ground_states_limit_dedekind
#print axioms RH.ConnesVSQuad.QiGround.qFormChi_eq_pairing
#print axioms RH.ConnesVSQuad.QiGround.qFormK_eq_pairing
#print axioms RH.ConnesVSQuad.QiGround.levyW_sub_levyWChi
#print axioms RH.ConnesVSQuad.QiGround.hasDerivAt_four_arctan_exp
#print axioms RH.ConnesVSQuad.QiGround.tendsto_four_arctan_exp
#print axioms RH.ConnesVSQuad.QiGround.integrableOn_sech_Ioi
#print axioms RH.ConnesVSQuad.QiGround.integral_sech
#print axioms RH.ConnesVSQuad.QiGround.integral_sech_Ioi
#print axioms RH.ConnesVSQuad.QiGround.integral_Ioi_levyWChi
#print axioms RH.ConnesVSQuad.QiGround.archKernelChi_zero
#print axioms RH.ConnesVSQuad.QiGround.archPairChiLevy_eq
#print axioms RH.ConnesVSQuad.QiGround.qArchChi_eq_levy
