import OAI.Bridge.PhotonLevelCM
import OAI.Bridge.Hurwitz

/-!
# The photon levels collectively: their double Mellin transform is `|Λ_b|²` (2026-10-22)

The constructed photon levels (`PhotonLevelCM.photonLevel j`, `θ_S(t) = 36 θ_b(t/√j) θ_b(t√j)`) are Fricke products of
the target theta with itself at the two dilations `j^{∓1/2}`. Taken together over the dilation `j`, they factor.

* **Regularized theta** (`psiR`, `psiR_mellin`): `ψ(t) = θ_b(t) − b₀ − b₀/t` satisfies `ψ(1/t) = t ψ(t)` and its
  Mellin transform is `Λ_b(w)` on the whole critical strip `0 < Re w < 1`, with no polar terms.
* **Connected level** (`connTheta`, `conn`): `Ψ_j(t) = ψ(t/√j) ψ(t√j)`, `C_j(s) = ∫_0^∞ Ψ_j(t) t^{s−1} dt`, for every
  real `j > 0`.
* **Tie to the constructed levels** (`level_M_eq`, `0 < Re s < 2`, `s ≠ 1`): the completed function of `photonLevel j`
  is `M_j(s) = 36 C_j(s) + 6[Λ_b(s)(j^{s/2} + j^{−s/2}) + Λ_b(s−1)(j^{1−s/2} + j^{s/2−1})]`. The photon terms are
  linear in `Λ_b`; the rest is the connected part.
* **Double Mellin** (`double_mellin`, Fubini): for `0 < Re(s/2 ∓ z) < 1`,
  `∫_0^∞ C_j(s) j^{z−1} dj = Λ_b(s/2 − z) Λ_b(s/2 + z)`.
* **The collective identity** (`collective_moment`): on the levels' centre line `s = 1 + 2ix`, for `|y| < ½`,
  `∫_0^∞ C_j(1 + 2ix) j^{y−1} dj = |Λ_b(½ + y + ix)|²` (using `Λ_b(1 − w) = Λ_b(w)` and `Λ_b(w̄) = conj Λ_b(w)`).
* **Zeros** (`completed_eq_zero_iff_moment`): `Λ_b(½ + y + ix) = 0` iff that collective moment vanishes.
* **RH** (`riemannHypothesis_of_collective`): if no collective moment with `0 < y < ½` vanishes, Mathlib's
  `RiemannHypothesis` holds. This open input is equivalent to `L(η₀) = ζ·L(χ₋₃)` having no zero in
  `½ < Re s < 1` (by `completed_eq_zero_iff_moment`); the file proves the identity, not the non-vanishing.

Numerically checked on the actual levels (side notes `wigner/check*.py`): `level_M_eq` to `10⁻²⁵` for `j = 1, 2, 5`;
`collective_moment` to 10 digits for `y ∈ {0, 0.2, 0.3, 0.37}`.
-/
namespace OAI

noncomputable section
open Filter Topology MeasureTheory Complex Set
open scoped Real

namespace Bridge.PhotonCollective
open SevenEighths SevenEighths.HeckeFamily Bridge.CMStrip Bridge.CMStrip.ThetaAux Bridge.PhotonEta0 Bridge.PhotonLevels Bridge.PhotonLevelCM
  Bridge.Hurwitz

/-! ### Folding a Mellin transform at `1` -/

lemma integrableOn_indicator_Ioi_one {f : ℝ → ℂ} {s : ℂ}
    (h : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) (Ioi 1)) :
    MellinConvergent (indicator (Ioi 1) f) s := by
  have e : (fun t : ℝ => (t : ℂ) ^ (s - 1) • indicator (Ioi 1) f t) =
      indicator (Ioi 1) (fun t : ℝ => (t : ℂ) ^ (s - 1) * f t) := by
    funext t
    by_cases ht : t ∈ Ioi (1 : ℝ) <;> simp [indicator, ht]
  unfold MellinConvergent
  rw [e]
  exact (h.integrable_indicator measurableSet_Ioi).integrableOn

/-- **Folding.** If `g(1/t) = t^κ g(t)`, the Mellin transform of `g` folds onto `(1, ∞)`:
`∫_0^∞ g t^{s−1} = ∫_1^∞ g (t^{s−1} + t^{κ−s−1})`. -/
lemma mellin_fold {g : ℝ → ℂ} {κ s : ℂ} (hg : ∀ t : ℝ, 0 < t → g t⁻¹ = (t : ℂ) ^ κ * g t)
    (h1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 1) * g t) (Ioi 1))
    (h2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (κ - s - 1) * g t) (Ioi 1)) :
    MellinConvergent g s ∧
      mellin g s = ∫ t in Ioi (1 : ℝ), g t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (κ - s - 1)) := by
  set k : ℝ → ℂ := indicator (Ioi 1) (fun u : ℝ => (u : ℂ) ^ κ * g u) with hk
  -- `g = 1_{>1} g + k ∘ inv` on `(0, ∞)`, away from `t = 1`
  have hsplit : ∀ t : ℝ, 0 < t → t ≠ 1 → g t = indicator (Ioi 1) g t + k t⁻¹ := by
    intro t ht ht1
    rcases lt_or_gt_of_ne ht1 with hlt | hgt
    · have hi : 1 < t⁻¹ := (one_lt_inv₀ ht).mpr hlt
      have := hg t⁻¹ (inv_pos.mpr ht)
      rw [inv_inv] at this
      rw [hk, indicator_of_notMem (show t ∉ Ioi (1 : ℝ) from fun h => (not_lt.mpr hlt.le) h),
        indicator_of_mem (show t⁻¹ ∈ Ioi (1 : ℝ) from hi), zero_add, ← this]
    · have hi : ¬ 1 < t⁻¹ := fun hi => (not_lt.mpr hgt.le) ((one_lt_inv₀ ht).mp hi)
      rw [hk, indicator_of_mem (show t ∈ Ioi (1 : ℝ) from hgt),
        indicator_of_notMem (show t⁻¹ ∉ Ioi (1 : ℝ) from fun h => hi h), add_zero]
  have hA : MellinConvergent (indicator (Ioi 1) g) s := integrableOn_indicator_Ioi_one h1
  have hk' : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s - 1) * ((t : ℂ) ^ κ * g t)) (Ioi 1) := by
    refine h2.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
    rw [← mul_assoc, ← Complex.cpow_add _ _ htc]
    ring_nf
  have hK : MellinConvergent k (-s) := integrableOn_indicator_Ioi_one hk'
  have hB : MellinConvergent (fun t => k t⁻¹) s := by
    have := (MellinConvergent.comp_rpow (f := k) (s := s) (a := -1) (by norm_num)).mpr
      (by simpa [div_neg] using hK)
    refine this.congr_fun (fun t ht => ?_) measurableSet_Ioi
    simp only [Real.rpow_neg_one]
  have hae : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))),
      (t : ℂ) ^ (s - 1) • g t = (t : ℂ) ^ (s - 1) • indicator (Ioi 1) g t + (t : ℂ) ^ (s - 1) • k t⁻¹ := by
    have h1null : ∀ᵐ (t : ℝ) ∂(volume.restrict (Ioi (0 : ℝ))), t ≠ 1 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp
    filter_upwards [h1null, ae_restrict_mem measurableSet_Ioi] with t h1t h0t
    rw [hsplit t h0t h1t, smul_add]
  have hconv : MellinConvergent g s := by
    unfold MellinConvergent
    exact ((hA.add hB).congr (by
      filter_upwards [hae] with t ht
      simp only [Pi.add_apply]
      exact ht.symm))
  refine ⟨hconv, ?_⟩
  have hm : mellin g s = mellin (indicator (Ioi 1) g) s + mellin (fun t => k t⁻¹) s := by
    unfold mellin
    rw [← integral_add hA hB]
    exact integral_congr_ae hae
  rw [hm, mellin_comp_inv, mellin_indicator_Ioi_one, mellin_indicator_Ioi_one,
    ← integral_add h1 hk']
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
  have : (t : ℂ) ^ (-s - 1) * (t : ℂ) ^ κ = (t : ℂ) ^ (κ - s - 1) := by
    rw [← Complex.cpow_add _ _ htc]; ring_nf
  linear_combination (g t) * this

/-! ### The regularized theta `ψ = θ_b − b₀ − b₀/t`

Its Mellin transform is `Λ_b` on the whole critical strip `0 < Re w < 1`, with no polar terms. -/

/-- `ψ(t) = θ_b(t) − b₀ − b₀/t` for the photon target of `η₀`. -/
def psiR (t : ℝ) : ℂ := psi photonTargetEta0 t - bEta0 0 / (t : ℂ)

/-- `ψ(1/t) = t ψ(t)`: the weight-1 law with both constant terms removed. -/
lemma psiR_inv {t : ℝ} (ht : 0 < t) : psiR t⁻¹ = (t : ℂ) ^ (1 : ℂ) * psiR t := by
  have hfe := theta_bEta0_fe ht
  rw [one_div] at hfe
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  show theta bEta0 3 t⁻¹ - bEta0 0 - bEta0 0 / ((t⁻¹ : ℝ) : ℂ) =
    (t : ℂ) ^ (1 : ℂ) * (theta bEta0 3 t - bEta0 0 - bEta0 0 / (t : ℂ))
  rw [hfe, Complex.cpow_one, Complex.ofReal_inv]
  field_simp
  ring

lemma psiR_integrableOn {z : ℂ} (hz : z.re < 0) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * psiR t) (Ioi 1) := by
  have hp : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 1)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp only [Complex.sub_re, Complex.one_re]; linarith) zero_lt_one
  refine ((psi_integrableOn z).sub (hp.const_mul (bEta0 0))).congr_fun (fun t ht => ?_)
    measurableSet_Ioi
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one ht).ne'
  simp only [Pi.sub_apply, psiR]
  rw [Complex.cpow_sub _ _ htc, Complex.cpow_one]
  field_simp

/-- **`ψ` has Mellin transform `Λ_b` on the critical strip.** -/
theorem psiR_mellin {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    MellinConvergent psiR w ∧ mellin psiR w = photonTargetEta0.completed w := by
  have hA := psiR_integrableOn (z := w - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hB := psiR_integrableOn (z := 1 - w - 1)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  obtain ⟨hc, hm⟩ := mellin_fold (fun t ht => psiR_inv ht) hA hB
  refine ⟨hc, ?_⟩
  rw [hm]
  have hq : (0 : ℝ) < photonTargetEta0.Q := photonTargetEta0.Q_pos
  have hT1 := photonTargetEta0.integrableOn_theta_sub hq (w - 1)
  have hT2 := photonTargetEta0.integrableOn_theta_sub hq (-w)
  have hre1 : (w - 2).re < -1 := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  have hre2 : (-w - 1).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  have hp1 := integrableOn_Ioi_cpow_of_lt hre1 zero_lt_one
  have hp2 := integrableOn_Ioi_cpow_of_lt hre2 zero_lt_one
  have e : ∀ t : ℝ, t ∈ Ioi (1 : ℝ) → psiR t * ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (1 - w - 1)) =
      ((theta photonTargetEta0.b photonTargetEta0.Q t - photonTargetEta0.b 0) * (t : ℂ) ^ (w - 1) +
        (theta photonTargetEta0.b photonTargetEta0.Q t - photonTargetEta0.b 0) * (t : ℂ) ^ (-w)) -
      bEta0 0 * ((t : ℂ) ^ (w - 2) + (t : ℂ) ^ (-w - 1)) := by
    intro t ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans zero_lt_one (mem_Ioi.mp ht)).ne'
    have ea : (t : ℂ) ^ (w - 2) = (t : ℂ) ^ (w - 1) / t := by
      rw [show w - 2 = (w - 1) - 1 by ring, Complex.cpow_sub _ _ htc, Complex.cpow_one]
    have eb : (t : ℂ) ^ (-w - 1) = (t : ℂ) ^ (-w) / t := by
      rw [Complex.cpow_sub _ _ htc, Complex.cpow_one]
    rw [ea, eb, show (1 : ℂ) - w - 1 = -w by ring]
    show (theta bEta0 3 t - bEta0 0 - bEta0 0 / (t : ℂ)) * _ = _
    show _ = ((theta bEta0 3 t - bEta0 0) * _ + (theta bEta0 3 t - bEta0 0) * _) - _
    field_simp
  have hsub := integral_sub (hT1.add hT2) ((hp1.add hp2).const_mul (bEta0 0))
  have hadd := integral_add hp1 hp2
  simp only [Pi.add_apply] at hsub hadd
  rw [setIntegral_congr_fun measurableSet_Ioi e, hsub, integral_const_mul, hadd,
    integral_Ioi_cpow_of_lt hre1 zero_lt_one, integral_Ioi_cpow_of_lt hre2 zero_lt_one]
  unfold PhotonTarget.completed
  have hw0 : w ≠ 0 := by intro h; rw [h, Complex.zero_re] at h0; exact lt_irrefl _ h0
  have hw1 : w - 1 ≠ 0 := by
    intro h; rw [sub_eq_zero.mp h, Complex.one_re] at h1; exact lt_irrefl _ h1
  have hint : ∫ t in Ioi (1 : ℝ), ((theta photonTargetEta0.b photonTargetEta0.Q t - photonTargetEta0.b 0) *
      (t : ℂ) ^ (w - 1) + (theta photonTargetEta0.b photonTargetEta0.Q t - photonTargetEta0.b 0) *
      (t : ℂ) ^ (-w)) = ∫ t in Ioi (1 : ℝ), (theta photonTargetEta0.b photonTargetEta0.Q t -
      photonTargetEta0.b 0) * ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (-w)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    ring
  rw [hint]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  show _ - bEta0 0 * (-1 / (w - 2 + 1) + -1 / (-w - 1 + 1)) = _ + bEta0 0 / (w - 1) - bEta0 0 / w
  rw [show w - 2 + 1 = w - 1 by ring, show -w - 1 + 1 = -w by ring]
  field_simp
  ring

/-! ### Regularity of `ψ` -/

lemma psiR_continuousOn : ContinuousOn psiR (Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have hq : (0 : ℝ) < photonTargetEta0.Q := photonTargetEta0.Q_pos
  have hc := photonTargetEta0.continuousOn_theta_sub hq (half_pos ht0)
  have hat : ContinuousAt (fun t => theta photonTargetEta0.b photonTargetEta0.Q t - photonTargetEta0.b 0) t :=
    hc.continuousAt (Ici_mem_nhds (half_lt_self ht0))
  have hd : ContinuousAt (fun t : ℝ => bEta0 0 / (t : ℂ)) t :=
    continuousAt_const.div (Complex.continuous_ofReal.continuousAt)
      (Complex.ofReal_ne_zero.mpr ht0.ne')
  exact (hat.sub hd).continuousWithinAt

lemma norm_cpow_pos {t : ℝ} (ht : 0 < t) (w : ℂ) : ‖(t : ℂ) ^ w‖ = t ^ w.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos ht w

lemma sqrt_cpow {j : ℝ} (hj : 0 ≤ j) (s : ℂ) : ((Real.sqrt j : ℝ) : ℂ) ^ s = (j : ℂ) ^ (s / 2) := by
  rw [Real.sqrt_eq_rpow, ← Complex.cpow_mul_ofReal_nonneg hj]
  congr 1
  push_cast
  ring

/-! ### The connected part of the photon level, at every real dilation `j > 0` -/

/-- **The connected theta of the level at dilation `j`:** `Ψ_j(t) = ψ(t/√j) ψ(t√j)`. For `j ∈ ℕ` this is the
level theta `θ_S = 36 θ_b(t/√j) θ_b(t√j)` (`theta_level`) with every term carrying a constant `b₀` or `b₀/t`
removed. -/
def connTheta (j : ℝ) (t : ℝ) : ℂ := psiR (t / Real.sqrt j) * psiR (t * Real.sqrt j)

/-- **The connected part of the level, `C_j(s) = ∫_0^∞ Ψ_j(t) t^{s−1} dt`.** -/
def conn (j : ℝ) (s : ℂ) : ℂ := mellin (connTheta j) s

/-- `C_j(s) = j^{s/2} ∫_0^∞ ψ(u) ψ(ju) u^{s−1} du` (the substitution `t = √j u`). -/
lemma conn_eq {j : ℝ} (hj : 0 < j) (s : ℂ) :
    conn j s = (j : ℂ) ^ (s / 2) * mellin (fun u => psiR u * psiR (u * j)) s := by
  have hsj : 0 < Real.sqrt j := Real.sqrt_pos.mpr hj
  have h2 : Real.sqrt j * Real.sqrt j = j := Real.mul_self_sqrt hj.le
  have hfun : connTheta j = fun t => psiR ((Real.sqrt j)⁻¹ * t) * psiR ((Real.sqrt j)⁻¹ * t * j) := by
    funext t
    have e1 : t / Real.sqrt j = (Real.sqrt j)⁻¹ * t := by rw [div_eq_inv_mul]
    have e3 : (Real.sqrt j)⁻¹ * j = Real.sqrt j := by
      rw [inv_mul_eq_div, div_eq_iff hsj.ne', h2]
    have e2 : (Real.sqrt j)⁻¹ * t * j = t * Real.sqrt j := by
      calc (Real.sqrt j)⁻¹ * t * j = t * ((Real.sqrt j)⁻¹ * j) := by ring
        _ = t * Real.sqrt j := by rw [e3]
    simp only [connTheta]
    rw [e1, e2]
  unfold conn
  rw [hfun]
  have hm := mellin_comp_mul_left (fun u => psiR u * psiR (u * j)) s (inv_pos.mpr hsj)
  refine hm.trans ?_
  rw [smul_eq_mul, Complex.ofReal_inv,
    Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg hsj.le]; exact Real.pi_pos.ne),
    Complex.cpow_neg, inv_inv, sqrt_cpow hj.le]

/-! ### The double Mellin transform: the levels collectively factor -/

/-- The joint integrand `F(u, j) = (u^{s−1} ψ(u)) · (j^{w−1} ψ(uj))`. -/
def jointF (s w : ℂ) (p : ℝ × ℝ) : ℂ :=
  ((p.1 : ℂ) ^ (s - 1) * psiR p.1) * ((p.2 : ℂ) ^ (w - 1) * psiR (p.1 * p.2))

lemma jointF_continuousOn (s w : ℂ) : ContinuousOn (jointF s w) (Ioi 0 ×ˢ Ioi 0) := by
  intro p hp
  obtain ⟨h1, h2⟩ := hp
  have h1' : (0 : ℝ) < p.1 := h1
  have h2' : (0 : ℝ) < p.2 := h2
  have hpow : ∀ (w : ℂ) (f : ℝ × ℝ → ℝ), ContinuousAt f p → 0 < f p →
      ContinuousAt (fun q => ((f q : ℝ) : ℂ) ^ w) p := by
    intro w f hf hfp
    exact (Complex.continuousAt_ofReal_cpow_const (f p) w (Or.inr hfp.ne')).comp hf
  have hψ : ∀ (f : ℝ × ℝ → ℝ), ContinuousAt f p → 0 < f p → ContinuousAt (fun q => psiR (f q)) p := by
    intro f hf hfp
    exact ((psiR_continuousOn (f p) hfp).continuousAt (Ioi_mem_nhds hfp)).comp hf
  refine ContinuousAt.continuousWithinAt ?_
  unfold jointF
  exact ((hpow _ _ continuousAt_fst h1').mul (hψ _ continuousAt_fst h1')).mul
    ((hpow _ _ continuousAt_snd h2').mul (hψ _ (continuousAt_fst.mul continuousAt_snd) (mul_pos h1' h2')))

/-- `∫_0^∞ ‖j^{w−1} ψ(uj)‖ dj = u^{−Re w} ∫_0^∞ ‖v^{w−1} ψ(v)‖ dv`. -/
lemma integral_norm_dilate {u : ℝ} (hu : 0 < u) (w : ℂ) :
    ∫ j in Ioi (0 : ℝ), ‖(j : ℂ) ^ (w - 1) * psiR (u * j)‖ =
      u ^ (-w.re) * ∫ v in Ioi (0 : ℝ), ‖(v : ℂ) ^ (w - 1) * psiR v‖ := by
  have e : ∀ j ∈ Ioi (0 : ℝ), ‖(j : ℂ) ^ (w - 1) * psiR (u * j)‖ =
      u ^ (1 - w.re) * ‖((u * j : ℝ) : ℂ) ^ (w - 1) * psiR (u * j)‖ := by
    intro j hj
    have hj0 : (0 : ℝ) < j := hj
    rw [norm_mul, norm_mul, norm_cpow_pos hj0, norm_cpow_pos (mul_pos hu hj0), Real.mul_rpow hu.le hj0.le]
    simp only [Complex.sub_re, Complex.one_re]
    rw [← mul_assoc, ← mul_assoc, ← Real.rpow_add hu]
    ring_nf
    simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_comp_mul_left_Ioi (fun v => ‖(v : ℂ) ^ (w - 1) * psiR v‖) 0 hu, mul_zero, smul_eq_mul,
    ← mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hu]
  ring_nf

/-- **The double Mellin transform of the connected levels.** For `0 < Re(s/2 ∓ z) < 1`,
`∫_0^∞ C_j(s) j^{z−1} dj = Λ_b(s/2 − z) Λ_b(s/2 + z)`. -/
theorem double_mellin {s z : ℂ} (ha0 : 0 < (s / 2 - z).re) (ha1 : (s / 2 - z).re < 1)
    (hb0 : 0 < (s / 2 + z).re) (hb1 : (s / 2 + z).re < 1) :
    MellinConvergent (fun j => conn j s) z ∧
      mellin (fun j => conn j s) z =
        photonTargetEta0.completed (s / 2 - z) * photonTargetEta0.completed (s / 2 + z) := by
  set w : ℂ := s / 2 + z with hw
  obtain ⟨hcA, hmA⟩ := psiR_mellin ha0 ha1
  obtain ⟨hcB, hmB⟩ := psiR_mellin hb0 hb1
  -- integrability of the joint integrand
  have hmeas : AEStronglyMeasurable (jointF s w)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (jointF_continuousOn s w).aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  set K : ℝ := ∫ v in Ioi (0 : ℝ), ‖(v : ℂ) ^ (w - 1) * psiR v‖ with hK
  have hint : Integrable (jointF s w)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    rw [integrable_prod_iff hmeas]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : (0 : ℝ) < u := hu
      have h : IntegrableOn (fun j : ℝ => ((u : ℂ) ^ (s - 1) * psiR u) *
          ((j : ℂ) ^ (w - 1) • psiR (u * j))) (Ioi 0) :=
        ((MellinConvergent.comp_mul_left (f := psiR) (s := w) hu0).mpr hcB).const_mul
          ((u : ℂ) ^ (s - 1) * psiR u)
      refine IntegrableOn.congr_fun h (fun j _ => ?_) measurableSet_Ioi
      simp only [jointF, smul_eq_mul]
    · have hnorm : IntegrableOn (fun u : ℝ => K * ‖(u : ℂ) ^ (s / 2 - z - 1) • psiR u‖) (Ioi 0) :=
        (hcA.norm).const_mul K
      refine IntegrableOn.congr_fun hnorm (fun u hu => ?_) measurableSet_Ioi
      have hu0 : (0 : ℝ) < u := hu
      simp only [jointF, norm_mul]
      have e2 : ∫ j in Ioi (0 : ℝ), ‖(u : ℂ) ^ (s - 1)‖ * ‖psiR u‖ *
          (‖(j : ℂ) ^ (w - 1)‖ * ‖psiR (u * j)‖) =
          ‖(u : ℂ) ^ (s - 1)‖ * ‖psiR u‖ * ∫ j in Ioi (0 : ℝ), ‖(j : ℂ) ^ (w - 1) * psiR (u * j)‖ := by
        rw [← integral_const_mul]
        simp only [norm_mul]
      rw [e2, integral_norm_dilate hu0, ← hK, norm_smul, norm_cpow_pos hu0, norm_cpow_pos hu0]
      have : (s / 2 - z - 1).re = (s - 1).re + -w.re := by
        have e : s / 2 - z - 1 = (s - 1) + -w := by rw [hw]; ring
        rw [e, Complex.add_re, Complex.neg_re]
      rw [this, Real.rpow_add hu0]
      ring
  -- the Mellin integrand in `j`, through `conn_eq`
  have hrow : ∀ j ∈ Ioi (0 : ℝ), (j : ℂ) ^ (z - 1) • conn j s =
      ∫ u in Ioi (0 : ℝ), jointF s w (u, j) := by
    intro j hj
    have hj0 : (0 : ℝ) < j := hj
    have hjc : (j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hj0.ne'
    rw [conn_eq hj0, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ hjc, mellin, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
    simp only [jointF, smul_eq_mul]
    rw [show z - 1 + s / 2 = w - 1 by rw [hw]; ring]
    ring
  have hswap := integral_integral_swap (f := fun u j => jointF s w (u, j)) hint
  -- the inner `j`-integral at fixed `u`
  have hcol : ∀ u ∈ Ioi (0 : ℝ), ∫ j in Ioi (0 : ℝ), jointF s w (u, j) =
      (u : ℂ) ^ (s / 2 - z - 1) * psiR u * photonTargetEta0.completed w := by
    intro u hu
    have hu0 : (0 : ℝ) < u := hu
    have huc : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hm := mellin_comp_mul_left psiR w hu0
    unfold mellin at hm
    simp only [jointF]
    rw [integral_const_mul]
    simp only [smul_eq_mul] at hm
    have hmB' : ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * psiR t = photonTargetEta0.completed w := by
      rw [← hmB]; rfl
    rw [hm, hmB', Complex.cpow_neg]
    have : (u : ℂ) ^ (s - 1) = (u : ℂ) ^ (s / 2 - z - 1) * (u : ℂ) ^ w := by
      rw [← Complex.cpow_add _ _ huc, hw]; ring_nf
    have hu' : (u : ℂ) ^ w ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero huc]; exact Complex.exp_ne_zero _
    rw [this]
    field_simp
  refine ⟨?_, ?_⟩
  · -- convergence: the row integrals are integrable since the joint function is
    have hI : IntegrableOn (fun j : ℝ => ∫ u in Ioi (0 : ℝ), jointF s w (u, j)) (Ioi 0) :=
      hint.integral_prod_right
    unfold MellinConvergent
    exact IntegrableOn.congr_fun hI (fun j hj => (hrow j hj).symm) measurableSet_Ioi
  · unfold mellin
    rw [setIntegral_congr_fun measurableSet_Ioi hrow]
    show ∫ j in Ioi (0 : ℝ), ∫ u in Ioi (0 : ℝ), (fun u j => jointF s w (u, j)) u j = _
    rw [← hswap, setIntegral_congr_fun measurableSet_Ioi hcol, integral_mul_const]
    have hA' : ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s / 2 - z - 1) * psiR u = photonTargetEta0.completed (s / 2 - z) := by
      rw [← hmA]; rfl
    rw [hA']

/-! ### Reality: `ψ` is real, so `Λ_b(w̄) = conj Λ_b(w)` on the strip -/

lemma bEta0_conj (n : ℕ) : (starRingEnd ℂ) (bEta0 n) = bEta0 n := by
  unfold bEta0
  rw [map_mul, map_inv₀, map_natCast, map_ofNat]

lemma theta_bEta0_conj (t : ℝ) : (starRingEnd ℂ) (theta bEta0 3 t) = theta bEta0 3 t := by
  show star (theta bEta0 3 t) = _
  unfold theta
  rw [tsum_star]
  congr 1
  funext n
  rw [star_mul', show star (bEta0 n) = bEta0 n from bEta0_conj n]
  congr 1
  exact Complex.conj_ofReal _

lemma psiR_conj (t : ℝ) : (starRingEnd ℂ) (psiR t) = psiR t := by
  show (starRingEnd ℂ) (theta bEta0 3 t - bEta0 0 - bEta0 0 / (t : ℂ)) =
    theta bEta0 3 t - bEta0 0 - bEta0 0 / (t : ℂ)
  rw [map_sub, map_sub, map_div₀, theta_bEta0_conj, bEta0_conj, Complex.conj_ofReal]

/-- `Λ_b(w̄) = conj Λ_b(w)` on the critical strip. -/
lemma completed_conj {w : ℂ} (h0 : 0 < w.re) (h1 : w.re < 1) :
    photonTargetEta0.completed ((starRingEnd ℂ) w) = (starRingEnd ℂ) (photonTargetEta0.completed w) := by
  have h0' : 0 < ((starRingEnd ℂ) w).re := by rwa [Complex.conj_re]
  have h1' : ((starRingEnd ℂ) w).re < 1 := by rwa [Complex.conj_re]
  rw [← (psiR_mellin h0' h1').2, ← (psiR_mellin h0 h1).2]
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
  have ht0 : (0 : ℝ) < t := ht
  have harg : ((t : ℂ)).arg ≠ π := by
    rw [Complex.arg_ofReal_of_nonneg ht0.le]; exact Real.pi_pos.ne
  simp only [smul_eq_mul, map_mul, psiR_conj]
  congr 1
  rw [show (starRingEnd ℂ) w - 1 = (starRingEnd ℂ) (w - 1) by simp, Complex.cpow_conj _ _ harg,
    Complex.conj_ofReal]

/-- The weight-1 symmetry `Λ_b(1 − w) = Λ_b(w)` (as `PhotonLevelSignal.completed_one_sub`). -/
lemma completed_one_sub (w : ℂ) : photonTargetEta0.completed (1 - w) = photonTargetEta0.completed w := by
  unfold PhotonTarget.completed
  rw [show (1 : ℂ) - w - 1 = -w by ring, show -(1 - w) = w - 1 by ring,
    show (1 : ℂ) - w = -(w - 1) by ring, div_neg, div_neg]
  have : ∀ t : ℝ, (theta photonTargetEta0.b photonTargetEta0.Q t - photonTargetEta0.b 0) *
      ((t : ℂ) ^ (-w) + (t : ℂ) ^ (w - 1)) =
      (theta photonTargetEta0.b photonTargetEta0.Q t - photonTargetEta0.b 0) *
      ((t : ℂ) ^ (w - 1) + (t : ℂ) ^ (-w)) := fun t => by ring
  simp_rw [this]
  ring

/-! ### The collective identity: the levels' centre values, summed over all dilations, are `|Λ_b|²` -/

/-- **The collective identity.** On the levels' centre line `s = 1 + 2ix` (the weight-2 symmetry line), for
`|y| < ½`: `∫_0^∞ C_j(1 + 2ix) j^{y−1} dj = |Λ_b(½ + y + ix)|²`. The off-line value of the target's completed
function is the `j^y`-moment of the levels' connected centre values. -/
theorem collective_moment (x y : ℝ) (hy : |y| < 1 / 2) :
    MellinConvergent (fun j => conn j (1 + 2 * x * I)) y ∧
      mellin (fun j => conn j (1 + 2 * x * I)) y =
        (Complex.normSq (photonTargetEta0.completed (1 / 2 + y + x * I)) : ℂ) := by
  obtain ⟨hy1, hy2⟩ := abs_lt.mp hy
  have e1 : (1 + 2 * (x : ℂ) * I) / 2 - (y : ℂ) = 1 / 2 - y + x * I := by ring
  have e2 : (1 + 2 * (x : ℂ) * I) / 2 + (y : ℂ) = 1 / 2 + y + x * I := by ring
  have hre1 : ((1 : ℂ) / 2 - y + x * I).re = 1 / 2 - y := by simp
  have hre2 : ((1 : ℂ) / 2 + y + x * I).re = 1 / 2 + y := by simp
  obtain ⟨hc, hm⟩ := double_mellin (s := 1 + 2 * x * I) (z := y)
    (by rw [e1, hre1]; linarith) (by rw [e1, hre1]; linarith)
    (by rw [e2, hre2]; linarith) (by rw [e2, hre2]; linarith)
  refine ⟨hc, ?_⟩
  rw [hm, e1, e2]
  have hc' : photonTargetEta0.completed (1 / 2 - y + x * I) =
      (starRingEnd ℂ) (photonTargetEta0.completed (1 / 2 + y + x * I)) := by
    rw [← completed_conj (by rw [hre2]; linarith) (by rw [hre2]; linarith), ← completed_one_sub]
    congr 1
    apply Complex.ext <;> (simp; try ring)
  rw [hc', mul_comm, Complex.mul_conj]

/-- **A zero of `Λ_b` in the critical strip is exactly a vanishing collective moment of the levels.** -/
theorem completed_eq_zero_iff_moment (x y : ℝ) (hy : |y| < 1 / 2) :
    photonTargetEta0.completed (1 / 2 + y + x * I) = 0 ↔
      mellin (fun j => conn j (1 + 2 * x * I)) y = 0 := by
  rw [(collective_moment x y hy).2, Complex.ofReal_eq_zero, Complex.normSq_eq_zero]

/-- **RH from the collective moments.** If no `j^y`-moment (`0 < y < ½`) of the levels' connected centre values
vanishes, Mathlib's `RiemannHypothesis` holds. By `completed_eq_zero_iff_moment` this hypothesis is equivalent
to `L(η₀) = ζ·L(χ₋₃)` having no zero in `½ < Re s < 1`. -/
theorem riemannHypothesis_of_collective
    (h : ∀ x y : ℝ, 0 < y → y < 1 / 2 → mellin (fun j => conn j (1 + 2 * x * I)) y ≠ 0) :
    RiemannHypothesis := by
  apply Bridge.CMTower.riemannHypothesis_of_zeta_ne_zero
  intro s hs
  by_cases hs1 : 1 ≤ s.re
  · exact riemannZeta_ne_zero_of_one_le_re hs1
  push Not at hs1
  have hs0 : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  have hs1' : s ≠ 1 := by intro h1; rw [h1] at hs1; norm_num at hs1
  have hsxy : s = 1 / 2 + ((s.re - 1 / 2 : ℝ) : ℂ) + (s.im : ℂ) * I := by
    apply Complex.ext <;> simp
  have hy : |s.re - 1 / 2| < 1 / 2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hΛ : photonTargetEta0.completed s ≠ 0 := by
    rw [hsxy]
    exact fun h0 => h s.im (s.re - 1 / 2) (by linarith) (by linarith)
      ((completed_eq_zero_iff_moment s.im (s.re - 1 / 2) hy).mp h0)
  have hL : LFunction η₀ s ≠ 0 := by
    rw [← photonTarget_eta0_L hs0 hs1']
    unfold PhotonTarget.L
    refine div_ne_zero hΛ (mul_ne_zero ?_ (Complex.Gamma_ne_zero_of_re_pos (by linarith)))
    exact (Complex.cpow_ne_zero_iff_of_exponent_ne_zero hs0).mpr
      (Complex.ofReal_ne_zero.mpr (scale_pos photonTargetEta0.Q_pos).ne')
  rw [HeckeDirichlet.LFunction_eq_dirichlet_product (1 : DirichletCharacter ℂ 1) hs0 hs1'] at hL
  have h' := (mul_ne_zero_iff.mp hL).1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using h'

/-! ### The tie to the constructed photon levels

For `j ∈ ℕ`, `photonLevel j` has `θ_S(t) = 36 θ_b(t/√j) θ_b(t√j)` (`theta_level`). Its completed function is the
connected part plus the photon terms (`level_M_eq`, on `0 < Re s < 2`, `s ≠ 1`):
`M_j(s) = 36 C_j(s) + 6[Λ_b(s)(j^{s/2} + j^{−s/2}) + Λ_b(s−1)(j^{1−s/2} + j^{s/2−1})]`. -/

lemma psi_continuousOn : ContinuousOn (psi photonTargetEta0) (Ioi 0) := by
  intro t ht
  have ht0 : (0 : ℝ) < t := ht
  have hc := photonTargetEta0.continuousOn_theta_sub photonTargetEta0.Q_pos (half_pos ht0)
  exact (hc.continuousAt (Ici_mem_nhds (half_lt_self ht0))).continuousWithinAt

lemma theta_q_div {j : ℕ} (hj : 0 < j) (t : ℝ) :
    theta bEta0 (3 * j) t = theta bEta0 3 (t / Real.sqrt j) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [Aux.rescale bEta0 (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 3 * j) t,
    show (3 : ℝ) / (3 * j) = (j : ℝ)⁻¹ by field_simp, Real.sqrt_inv, div_eq_inv_mul]

lemma theta_q_mul {j : ℕ} (hj : 0 < j) (t : ℝ) :
    theta bEta0 (3 / j) t = theta bEta0 3 (Real.sqrt j * t) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  rw [Aux.rescale bEta0 (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 3 / j) t,
    show (3 : ℝ) / (3 / j) = j by field_simp]

lemma phi2_bound {j : ℕ} (hj : 0 < j) :
    ∀ t ∈ Ioi (1 : ℝ), ‖psi photonTargetEta0 (Real.sqrt j * t)‖ ≤
      Aux.decayConst photonTargetEta0.B' (3 / j) := by
  intro t ht
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hq : (0 : ℝ) < 3 / j := by positivity
  have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
  have e : psi photonTargetEta0 (Real.sqrt j * t) = theta (Aux.zap photonTargetEta0.b) (3 / j) t := by
    rw [← photonTargetEta0.theta_sub_eq hq ht0]
    show theta bEta0 3 (Real.sqrt j * t) - bEta0 0 = theta bEta0 (3 / j) t - bEta0 0
    rw [theta_q_mul hj]
  rw [e]
  refine (Aux.norm_theta_le_exp hq (Aux.bound_nonneg photonTargetEta0.zap_b_bound)
    photonTargetEta0.zap_b_bound (le_of_lt ht)).trans ?_
  have hD : 0 ≤ Aux.decayConst photonTargetEta0.B' (3 / j) := by
    unfold Aux.decayConst
    refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun n => ?_)
    exact mul_nonneg (Aux.bound_nonneg photonTargetEta0.zap_b_bound) (by positivity)
  have hX := scale_pos hq
  refine mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr ?_)
  have : 0 ≤ 1 / scale (3 / j) * t := by positivity
  linarith [show -(1 / scale (3 / j)) * t = -(1 / scale (3 / j) * t) by ring]

lemma connTheta_eq (j : ℕ) (t : ℝ) :
    connTheta j t = (psi photonTargetEta0 (t / Real.sqrt j) - bEta0 0 * Real.sqrt j / t) *
      (psi photonTargetEta0 (Real.sqrt j * t) - bEta0 0 / (Real.sqrt j * t)) := by
  simp only [connTheta, psiR, Complex.ofReal_div, Complex.ofReal_mul]
  ring_nf
  simp only [inv_inv]
  ring

lemma connTheta_integrableOn {j : ℕ} (hj : 0 < j) {z : ℂ} (hz : z.re < 1) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ z * connTheta j t) (Ioi 1) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  set a := Real.sqrt j with ha_def
  have ha : 0 < a := Real.sqrt_pos.mpr hj'
  have hq1 : (0 : ℝ) < 3 * j := by positivity
  have hq2 : (0 : ℝ) < 3 / j := by positivity
  -- the two factors
  have i1 : ∀ w : ℂ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ w * psi photonTargetEta0 (t / a)) (Ioi 1) := by
    intro w
    refine (photonTargetEta0.integrableOn_theta_sub hq1 w).congr_fun (fun t _ => ?_) measurableSet_Ioi
    show (theta bEta0 (3 * j) t - bEta0 0) * _ = _ * (theta bEta0 3 (t / a) - bEta0 0)
    rw [theta_q_div hj]; ring
  have i2 : ∀ w : ℂ, IntegrableOn (fun t : ℝ => (t : ℂ) ^ w * psi photonTargetEta0 (a * t)) (Ioi 1) := by
    intro w
    refine (photonTargetEta0.integrableOn_theta_sub hq2 w).congr_fun (fun t _ => ?_) measurableSet_Ioi
    show (theta bEta0 (3 / j) t - bEta0 0) * _ = _ * (theta bEta0 3 (a * t) - bEta0 0)
    rw [theta_q_mul hj]; ring
  have hcont2 : ContinuousOn (fun t : ℝ => psi photonTargetEta0 (a * t)) (Ioi 1) :=
    psi_continuousOn.comp (continuousOn_const.mul continuousOn_id)
      (fun t ht => mul_pos ha (lt_trans zero_lt_one ht))
  have hA : IntegrableOn (fun t : ℝ => psi photonTargetEta0 (a * t) *
      ((t : ℂ) ^ z * psi photonTargetEta0 (t / a))) (Ioi 1) :=
    Integrable.bdd_mul (c := Aux.decayConst photonTargetEta0.B' (3 / j)) (i1 z)
      (hcont2.aestronglyMeasurable measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact phi2_bound hj t ht)
  have hP : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (z - 2)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp only [Complex.sub_re, Complex.re_ofNat]; linarith) zero_lt_one
  have hsum : IntegrableOn (fun t : ℝ =>
      psi photonTargetEta0 (a * t) * ((t : ℂ) ^ z * psi photonTargetEta0 (t / a)) -
        bEta0 0 / a * ((t : ℂ) ^ (z - 1) * psi photonTargetEta0 (t / a)) -
        bEta0 0 * a * ((t : ℂ) ^ (z - 1) * psi photonTargetEta0 (a * t)) +
        bEta0 0 ^ 2 * (t : ℂ) ^ (z - 2)) (Ioi 1) :=
    ((hA.sub ((i1 (z - 1)).const_mul _)).sub ((i2 (z - 1)).const_mul _)).add (hP.const_mul _)
  refine hsum.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  dsimp only
  rw [connTheta_eq j t, ← ha_def, Complex.cpow_sub _ _ htc, Complex.cpow_sub _ _ htc, Complex.cpow_one,
    Complex.cpow_ofNat]
  field_simp
  ring

lemma connTheta_inv (j : ℝ) {t : ℝ} (ht : 0 < t) (hj : 0 < j) :
    connTheta j t⁻¹ = (t : ℂ) ^ (2 : ℂ) * connTheta j t := by
  have ha : 0 < Real.sqrt j := Real.sqrt_pos.mpr hj
  simp only [connTheta]
  rw [show t⁻¹ / Real.sqrt j = (t * Real.sqrt j)⁻¹ by field_simp,
    show t⁻¹ * Real.sqrt j = (t / Real.sqrt j)⁻¹ by field_simp,
    psiR_inv (mul_pos ht ha), psiR_inv (div_pos ht ha), Complex.cpow_one, Complex.cpow_one,
    Complex.cpow_two]
  have hac : ((Real.sqrt j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  push_cast
  field_simp

/-- `C_j(s) = ∫_1^∞ Ψ_j(t)(t^{s−1} + t^{1−s}) dt` on `0 < Re s < 2` (`Ψ_j(1/t) = t² Ψ_j(t)`). -/
lemma conn_fold {j : ℕ} (hj : 0 < j) {s : ℂ} (h0 : 0 < s.re) (h2 : s.re < 2) :
    conn j s = ∫ t in Ioi (1 : ℝ), connTheta j t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hA := connTheta_integrableOn hj (z := s - 1)
    (by simp only [Complex.sub_re, Complex.one_re]; linarith)
  have hB := connTheta_integrableOn hj (z := 2 - s - 1)
    (by simp only [Complex.sub_re, Complex.one_re, Complex.re_ofNat]; linarith)
  obtain ⟨_, hm⟩ := mellin_fold (fun t ht => connTheta_inv (j : ℝ) ht hj') hA hB
  unfold conn
  rw [hm, show (2 : ℂ) - s - 1 = 1 - s by ring]

/-- `∫_1^∞ (θ_b(√j t) − b₀) t^{w−1} dt = (√j)^{−w} E_{√j}(1 − w)`. -/
lemma integral_phi2 {j : ℕ} (hj : 0 < j) (w : ℂ) :
    ∫ t in Ioi (1 : ℝ), psi photonTargetEta0 (Real.sqrt j * t) * (t : ℂ) ^ (w - 1) =
      ((Real.sqrt j : ℝ) : ℂ) ^ (-w) * photonTargetEta0.farTail (Real.sqrt j) (1 - w) := by
  have ha : 0 < Real.sqrt j := Real.sqrt_pos.mpr (by exact_mod_cast hj)
  rw [Aux.subst_Ioi (psi photonTargetEta0) ha w]
  unfold PhotonTarget.farTail
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => ?_)
  rw [show -(1 - w) = w - 1 by ring]
  rfl

lemma inv_cpow_neg {a : ℝ} (ha : 0 < a) (w : ℂ) : (((a⁻¹ : ℝ)) : ℂ) ^ (-w) = (a : ℂ) ^ w := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne), Complex.cpow_neg, inv_inv]

/-- **The constructed level is its connected part plus the photon terms** (`0 < Re s < 2`, `s ≠ 1`):
`M_j(s) = 36 C_j(s) + 6[Λ_b(s)(j^{s/2} + j^{−s/2}) + Λ_b(s−1)(j^{1−s/2} + j^{s/2−1})]`. -/
theorem level_M_eq (j : ℕ) (hj : 0 < j) {s : ℂ} (h0 : 0 < s.re) (h2 : s.re < 2) (h1 : s ≠ 1) :
    (photonLevel j hj).M s = 36 * conn j s +
      6 * (photonTargetEta0.completed s * ((j : ℂ) ^ (s / 2) + (j : ℂ) ^ (-(s / 2))) +
        photonTargetEta0.completed (s - 1) * ((j : ℂ) ^ (1 - s / 2) + (j : ℂ) ^ (s / 2 - 1))) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have ha : 0 < Real.sqrt j := Real.sqrt_pos.mpr hj'
  set a : ℝ := Real.sqrt j with ha_def
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hs0 : s ≠ 0 := by intro h; rw [h, Complex.zero_re] at h0; exact lt_irrefl _ h0
  have hs2 : s ≠ 2 := by intro h; rw [h] at h2; norm_num at h2
  set P := photonLevel j hj with hP
  have hS0 : P.S 0 = 1 := by
    show levelCoeff j 0 = 1
    rw [levelCoeff_window hj, bEta0_zero]; norm_num
  have hlam : P.lam = a⁻¹ := by
    show Real.sqrt (3 / (3 * (j : ℝ))) = (Real.sqrt j)⁻¹
    rw [show (3 : ℝ) / (3 * j) = (j : ℝ)⁻¹ by field_simp, Real.sqrt_inv]
  have hb0 : photonTargetEta0.b 0 = (6 : ℂ)⁻¹ := bEta0_zero
  -- the pieces and their integrability
  set A : ℂ → ℝ → ℂ := fun w t =>
    (theta photonTargetEta0.b P.q t - photonTargetEta0.b 0) * (t : ℂ) ^ (w - 1) with hA
  set B : ℂ → ℝ → ℂ := fun w t => psi photonTargetEta0 (a * t) * (t : ℂ) ^ (w - 1) with hB
  have iA : ∀ w : ℂ, IntegrableOn (A w) (Ioi 1) :=
    fun w => photonTargetEta0.integrableOn_theta_sub P.q_pos (w - 1)
  have iB : ∀ w : ℂ, IntegrableOn (B w) (Ioi 1) := by
    intro w
    refine (photonTargetEta0.integrableOn_theta_sub (q := 3 / j) (by positivity) (w - 1)).congr_fun
      (fun t _ => ?_) measurableSet_Ioi
    show (theta bEta0 (3 / j) t - bEta0 0) * _ = (theta bEta0 3 (a * t) - bEta0 0) * _
    rw [theta_q_mul hj]
  have iC : IntegrableOn (fun t : ℝ => connTheta j t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)))
      (Ioi 1) := by
    have e1 := connTheta_integrableOn hj (z := s - 1)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    have e2 := connTheta_integrableOn hj (z := 1 - s)
      (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    refine (e1.add e2).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.add_apply]; ring
  have hre3 : (s - 3).re < -1 := by simp only [Complex.sub_re, Complex.re_ofNat]; linarith
  have hre4 : (-1 - s).re < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
  have iP1 := integrableOn_Ioi_cpow_of_lt hre3 zero_lt_one
  have iP2 := integrableOn_Ioi_cpow_of_lt hre4 zero_lt_one
  have iSA : IntegrableOn (fun t => A s t + A (2 - s) t + (a : ℂ)⁻¹ * A (s - 1) t +
      (a : ℂ)⁻¹ * A (1 - s) t) (Ioi 1) :=
    (((iA s).add (iA (2 - s))).add ((iA (s - 1)).const_mul _)).add ((iA (1 - s)).const_mul _)
  have iSB : IntegrableOn (fun t => B s t + B (2 - s) t + (a : ℂ) * B (s - 1) t +
      (a : ℂ) * B (1 - s) t) (Ioi 1) :=
    (((iB s).add (iB (2 - s))).add ((iB (s - 1)).const_mul _)).add ((iB (1 - s)).const_mul _)
  have iSP : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (s - 3) + (t : ℂ) ^ (-1 - s)) (Ioi 1) := iP1.add iP2
  -- the pointwise identity on `(1, ∞)`
  have hpt : ∀ t ∈ Ioi (1 : ℝ), (theta P.S P.q t - P.S 0) * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s)) =
      36 * (connTheta j t * ((t : ℂ) ^ (s - 1) + (t : ℂ) ^ (1 - s))) +
        6 * (A s t + A (2 - s) t + (a : ℂ)⁻¹ * A (s - 1) t + (a : ℂ)⁻¹ * A (1 - s) t) +
        6 * (B s t + B (2 - s) t + (a : ℂ) * B (s - 1) t + (a : ℂ) * B (1 - s) t) -
        ((t : ℂ) ^ (s - 3) + (t : ℂ) ^ (-1 - s)) := by
    intro t ht
    have ht0 : (0 : ℝ) < t := lt_trans zero_lt_one ht
    have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have hθ : theta P.S P.q t = 36 * (theta bEta0 3 (t / a) * theta bEta0 3 (a * t)) := by
      rw [mul_comm a t]; exact theta_level hj ht0
    have hθ1 : theta photonTargetEta0.b P.q t = theta bEta0 3 (t / a) := theta_q_div hj t
    have p1 : (t : ℂ) ^ ((2 - s) - 1) = (t : ℂ) ^ (1 - s) := by ring_nf
    have p2 : (t : ℂ) ^ ((s - 1) - 1) = (t : ℂ) ^ (s - 1) / t := by
      rw [Complex.cpow_sub _ _ htc, Complex.cpow_one]
    have p3 : (t : ℂ) ^ ((1 - s) - 1) = (t : ℂ) ^ (1 - s) / t := by
      rw [Complex.cpow_sub _ _ htc, Complex.cpow_one]
    have p4 : (t : ℂ) ^ (s - 3) = (t : ℂ) ^ (s - 1) / t ^ 2 := by
      rw [show s - 3 = (s - 1) - 2 by ring, Complex.cpow_sub _ _ htc, Complex.cpow_ofNat]
    have p5 : (t : ℂ) ^ (-1 - s) = (t : ℂ) ^ (1 - s) / t ^ 2 := by
      rw [show -1 - s = (1 - s) - 2 by ring, Complex.cpow_sub _ _ htc, Complex.cpow_ofNat]
    simp only [hA, hB]
    rw [hθ, hS0, hθ1, connTheta_eq j t, ← ha_def, p1, p2, p3, p4, p5, hb0]
    simp only [psi]
    have hTb : photonTargetEta0.b = bEta0 := rfl
    have hTQ : photonTargetEta0.Q = 3 := rfl
    rw [hTb, hTQ, bEta0_zero]
    field_simp
    ring
  -- integrate
  unfold PhotonLevel.M
  rw [setIntegral_congr_fun measurableSet_Ioi hpt]
  have hI1 := integral_sub ((((iC.const_mul 36).add (iSA.const_mul 6)).add (iSB.const_mul 6))) iSP
  have hI2 := integral_add ((iC.const_mul 36).add (iSA.const_mul 6)) (iSB.const_mul 6)
  have hI3 := integral_add (iC.const_mul 36) (iSA.const_mul 6)
  simp only [Pi.add_apply] at hI1 hI2 hI3
  rw [hI1, hI2, hI3, integral_const_mul, integral_const_mul, integral_const_mul, ← conn_fold hj h0 h2]
  have hIA := integral_add (((iA s).add (iA (2 - s))).add ((iA (s - 1)).const_mul ((a : ℂ)⁻¹)))
    ((iA (1 - s)).const_mul ((a : ℂ)⁻¹))
  have hIA2 := integral_add ((iA s).add (iA (2 - s))) ((iA (s - 1)).const_mul ((a : ℂ)⁻¹))
  have hIA3 := integral_add (iA s) (iA (2 - s))
  have hIB := integral_add (((iB s).add (iB (2 - s))).add ((iB (s - 1)).const_mul (a : ℂ)))
    ((iB (1 - s)).const_mul (a : ℂ))
  have hIB2 := integral_add ((iB s).add (iB (2 - s))) ((iB (s - 1)).const_mul (a : ℂ))
  have hIB3 := integral_add (iB s) (iB (2 - s))
  have hIP := integral_add iP1 iP2
  simp only [Pi.add_apply] at hIA hIA2 hIA3 hIB hIB2 hIB3
  rw [hIA, hIA2, hIA3, hIB, hIB2, hIB3, hIP, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_Ioi_cpow_of_lt hre3 zero_lt_one, integral_Ioi_cpow_of_lt hre4 zero_lt_one]
  -- each `A`-integral from `integral_level_eq`, each `B`-integral is a far tail
  have hw : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → ∫ t in Ioi (1 : ℝ), A w t =
      (a : ℂ) ^ w * (photonTargetEta0.completed w - photonTargetEta0.farTail a w) -
        (6 : ℂ)⁻¹ * a / (w - 1) + (6 : ℂ)⁻¹ / w := by
    intro w hw0 hw1
    rw [show (fun t => A w t) = A w from rfl, hA]
    simp only
    rw [P.integral_level_eq hw0 hw1, hlam, inv_cpow_neg ha, one_div, inv_inv, hb0, Complex.ofReal_inv,
      inv_inv]
  have hv : ∀ w : ℂ, ∫ t in Ioi (1 : ℝ), B w t = (a : ℂ) ^ (-w) * photonTargetEta0.farTail a (1 - w) := by
    intro w
    rw [hB]
    exact integral_phi2 hj w
  rw [hw s hs0 h1, hw (2 - s) (by intro h; apply hs2; linear_combination -h)
      (by intro h; apply h1; linear_combination -h),
    hw (s - 1) (by intro h; apply h1; linear_combination h) (by intro h; apply hs2; linear_combination h),
    hw (1 - s) (by intro h; apply h1; linear_combination -h) (by intro h; apply hs0; linear_combination -h),
    hv, hv, hv, hv, hS0]
  -- normalize arguments
  rw [show (1 : ℂ) - (2 - s) = s - 1 by ring, show (1 : ℂ) - (s - 1) = 2 - s by ring,
    show (1 : ℂ) - (1 - s) = s by ring,
    show photonTargetEta0.completed (2 - s) = photonTargetEta0.completed (s - 1) by
      rw [show (2 : ℂ) - s = 1 - (s - 1) by ring, completed_one_sub],
    completed_one_sub s]
  -- powers of `√j`
  rw [show -(s / 2) = (-s) / 2 by ring, show (1 : ℂ) - s / 2 = (2 - s) / 2 by ring,
    show s / 2 - 1 = (s - 2) / 2 by ring, ← Complex.ofReal_natCast j, ← sqrt_cpow hj'.le, ← sqrt_cpow hj'.le, ← sqrt_cpow hj'.le,
    ← sqrt_cpow hj'.le, ← ha_def]
  set X : ℂ := (a : ℂ) ^ s with hX
  have hX0 : X ≠ 0 := by rw [hX, Complex.cpow_def_of_ne_zero hac]; exact Complex.exp_ne_zero _
  have q1 : (a : ℂ) ^ (2 - s) = a ^ 2 / X := by rw [Complex.cpow_sub _ _ hac, Complex.cpow_ofNat]
  have q2 : (a : ℂ) ^ (s - 1) = X / a := by rw [Complex.cpow_sub _ _ hac, Complex.cpow_one]
  have q3 : (a : ℂ) ^ (1 - s) = a / X := by rw [Complex.cpow_sub _ _ hac, Complex.cpow_one]
  have q4 : (a : ℂ) ^ (-s) = 1 / X := by rw [Complex.cpow_neg, one_div]
  have q5 : (a : ℂ) ^ (-(2 - s)) = X / a ^ 2 := by rw [Complex.cpow_neg, q1]; field_simp
  have q6 : (a : ℂ) ^ (-(s - 1)) = a / X := by rw [Complex.cpow_neg, q2]; field_simp
  have q7 : (a : ℂ) ^ (-(1 - s)) = X / a := by rw [Complex.cpow_neg, q3]; field_simp
  have q8 : (a : ℂ) ^ (s - 2) = X / a ^ 2 := by rw [Complex.cpow_sub _ _ hac, Complex.cpow_ofNat]
  rw [q1, q2, q3, q4, q5, q6, q7, q8]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hs2' : s - 2 ≠ 0 := sub_ne_zero.mpr hs2
  have e3 : s - 3 + 1 = s - 2 := by ring
  have e4 : -1 - s + 1 = -s := by ring
  rw [e3, e4]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  have hn : (1 : ℂ) - s ≠ 0 := by intro h; apply h1; linear_combination -h
  have hn2 : (2 : ℂ) - s ≠ 0 := by intro h; apply hs2; linear_combination -h
  have hn3 : (2 : ℂ) - s - 1 ≠ 0 := by intro h; apply h1; linear_combination -h
  have hn4 : s - 1 - 1 ≠ 0 := by intro h; apply hs2; linear_combination h
  have hn5 : (1 : ℂ) - s - 1 ≠ 0 := by intro h; apply hs0; linear_combination -h
  have hns : -s ≠ 0 := neg_ne_zero.mpr hs0
  field_simp
  ring

end Bridge.PhotonCollective

end

end OAI

#print axioms OAI.Bridge.PhotonCollective.psiR_mellin
#print axioms OAI.Bridge.PhotonCollective.double_mellin
#print axioms OAI.Bridge.PhotonCollective.collective_moment
#print axioms OAI.Bridge.PhotonCollective.completed_eq_zero_iff_moment
#print axioms OAI.Bridge.PhotonCollective.riemannHypothesis_of_collective
#print axioms OAI.Bridge.PhotonCollective.level_M_eq
