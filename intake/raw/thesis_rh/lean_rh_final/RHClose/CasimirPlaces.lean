import RHClose.GraphCasimir
import RHClose.HeckeLOperator
import RHClose.ThetaKernelTransform
import RiemannHypothesis.Oscillator

/-!
# RHClose.CasimirPlaces — the photon at `C = 0` and the tempered floor `C ≥ ¼`, at every place

Four welds between files that do not import each other. The Casimir is
`GraphCasimir.casimir s = s(1 − s)`.

§1  **ξ is the Casimir times Λ.** `ξ(ρ) = −½·casimir(ρ)·Λ(ρ)` for `Re ρ > 1`
    (`ThetaKernelTransform` ↔ `GraphCasimir`). The factor vanishes exactly at the photon's
    Casimir, `ρ ∈ {0, 1}`, where `Λ` has its poles.
§2  **Ward is the Ihara photon.** At a good prime `p`, the Brandt photon eigenvalue
    `σ₁(p) = p + 1` of `HeckeLOperator.ward_all` is `GraphCasimir.iharaEig p 0`, the Ihara
    value at Casimir `0` (`HeckeLOperator` ↔ `GraphCasimir`).
§3  **The pole moment is the ground-state overlap.** For a window, the Weil form's
    `poleMoment g = ∫ g e^{−w/2}` equals `∫ g(w) cosh(w/2) dw`, the overlap with the
    archimedean Hamiltonian's ground state (`Oscillator.annA_mirror`: `A` kills `cosh(w/2)`).
    So the pole term `2·poleMoment²` is twice the squared photon overlap
    (`WeilForm` ↔ `Oscillator`).
§4  **Ramanujan is the Casimir floor at a finite place.** For `q > 1` and real `λ`,
    `|λ| ≤ 2√q` iff `λ = iharaEigC q (½ + iθ)` for a real `θ`, and then
    `casimir(½ + iθ) = ¼ + θ² ≥ ¼`. The photon `q + 1 = iharaEigC q 0` is off that circle
    (`q + 1 > 2√q` for `q ≠ 1`) with Casimir `0`.

Nothing here implies RH. These are joins.

Corpus search (2026-09-23; five trees): `iharaEig` is used only in `GraphCasimir`; `ward_all` only in
`HeckeLOperator`; `poleMoment` is never related to `cosh (w / 2)` or `Oscillator`; no complex Ihara
parametrisation or Ramanujan ↔ Casimir statement exists.
-/

namespace RHClose.CasimirPlaces

open Complex RHClose.GraphCasimir MeasureTheory

noncomputable section

/-! ## §1 — `ξ = −½·casimir·Λ` -/

/-- **ξ is the Casimir times Λ**, on `Re ρ > 1`. -/
theorem xi_eq_neg_half_casimir_mul (ρ : ℂ) (hρ : 1 < ρ.re) :
    RiemannHypothesis.Xi.xi ρ = -(1 / 2) * casimir ρ * completedRiemannZeta ρ := by
  rw [RHClose.xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel ρ hρ,
    RHClose.mellinWindow_thetaKernel_eq ρ hρ]
  unfold casimir
  ring

/-! ## §2 — the Ward photon is the Ihara photon -/

theorem sigma_one_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simp only [pow_one] at h
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one, add_comm]

/-- **The Ward eigenvalue at a prime is the Ihara value at the photon's Casimir.** -/
theorem sigma_one_prime_eq_iharaEig {p : ℕ} (hp : p.Prime) :
    ((ArithmeticFunction.sigma 1 p : ℕ) : ℝ) = iharaEig p 0 := by
  rw [sigma_one_prime hp, photon_eigenvalue (by exact_mod_cast hp.pos)]
  push_cast
  ring

/-- **Ward, read through Ihara.** For any Hecke tower and good prime `p`, the photon is an
eigenvector of `T_p` with eigenvalue `iharaEig p 0`, the Ihara value at Casimir `0`. -/
theorem ward_prime_eq_ihara_photon {H N : ℕ} (S : RHClose.HeckeLOperator.HeckeTower H N)
    {p : ℕ} (hp : p.Prime) (hN : Nat.Coprime p N) (i : Fin H) :
    (((S.T p).mulVec (RHClose.HeckeLOperator.photon H)) i : ℝ) =
      iharaEig p 0 * (RHClose.HeckeLOperator.photon H i : ℝ) := by
  have hw := RHClose.HeckeLOperator.ward_all S p hp.pos hN
  have hi := congrFun hw i
  rw [hi, ← sigma_one_prime_eq_iharaEig hp]
  simp [RHClose.HeckeLOperator.photon]

/-! ## §3 — the pole moment is the ground-state overlap -/

private theorem window_continuous {x : ℝ} {g : ℝ → ℝ} (hg : RiemannHypothesis.IsWindow x g) :
    Continuous g := hg.smooth.continuous

private theorem window_compact {x : ℝ} {g : ℝ → ℝ} (hg : RiemannHypothesis.IsWindow x g) :
    HasCompactSupport g := by
  apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc (-(Real.log x / 2)) (Real.log x / 2))
    isCompact_Icc
  intro w hw
  by_contra hmem
  apply hw
  apply hg.support w
  simp only [Set.mem_Icc, not_and_or, not_le] at hmem
  rcases hmem with h | h
  · rw [lt_abs]; right; linarith
  · rw [lt_abs]; left; linarith

private theorem integrable_mul_exp {x : ℝ} {g : ℝ → ℝ} (hg : RiemannHypothesis.IsWindow x g)
    (c : ℝ) : Integrable (fun w => g w * Real.exp (c * w)) := by
  have hcont : Continuous (fun w => g w * Real.exp (c * w)) :=
    (window_continuous hg).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  exact hcont.integrable_of_hasCompactSupport (window_compact hg).mul_right

/-- Evenness swaps the two exponential moments. -/
theorem integral_exp_half_eq {x : ℝ} {g : ℝ → ℝ} (hg : RiemannHypothesis.IsWindow x g) :
    (∫ w, g w * Real.exp (w / 2)) = ∫ w, g w * Real.exp (-w / 2) := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    (Homeomorph.neg ℝ).measurableEmbedding (fun w : ℝ => g w * Real.exp (-w / 2))
  rw [← h]
  apply integral_congr_ae
  filter_upwards with w
  rw [hg.even w]
  congr 2
  ring_nf

/-- **The pole moment is the window's overlap with the ground state `cosh(w/2)`.** -/
theorem poleMoment_eq_ground_overlap {x : ℝ} {g : ℝ → ℝ} (hg : RiemannHypothesis.IsWindow x g) :
    RiemannHypothesis.poleMoment g = ∫ w, g w * Real.cosh (w / 2) := by
  unfold RiemannHypothesis.poleMoment
  have hp := integrable_mul_exp hg (1 / 2)
  have hm := integrable_mul_exp hg (-(1 / 2))
  have hsplit : (fun w => g w * Real.cosh (w / 2)) =
      fun w => (1 / 2 : ℝ) * (g w * Real.exp ((1 / 2) * w) + g w * Real.exp ((-(1 / 2)) * w)) := by
    funext w
    rw [Real.cosh_eq]
    ring_nf
  rw [hsplit, integral_const_mul, integral_add hp hm]
  have e1 : (∫ w, g w * Real.exp ((1 / 2) * w)) = ∫ w, g w * Real.exp (w / 2) := by
    congr 1; funext w; congr 2; ring
  have e2 : (∫ w, g w * Real.exp ((-(1 / 2)) * w)) = ∫ w, g w * Real.exp (-w / 2) := by
    congr 1; funext w; congr 2; ring
  rw [e1, e2, integral_exp_half_eq hg]
  ring

/-- **The pole term is twice the squared photon overlap**, and the photon is the ground state
of the archimedean Hamiltonian. -/
theorem pole_term_eq_ground_overlap_sq {x : ℝ} {g : ℝ → ℝ} (hg : RiemannHypothesis.IsWindow x g) :
    2 * RiemannHypothesis.poleMoment g ^ 2 = 2 * (∫ w, g w * Real.cosh (w / 2)) ^ 2 ∧
      ∀ w, RiemannHypothesis.Oscillator.annA (fun v => Real.cosh (v / 2)) w = 0 :=
  ⟨by rw [poleMoment_eq_ground_overlap hg], RiemannHypothesis.Oscillator.annA_mirror⟩

/-! ## §4 — Ramanujan is the Casimir floor at a finite place -/

/-- The Ihara eigenvalue at a complex spectral parameter: `2√q · cosh((s − ½) log q)`. -/
def iharaEigC (q : ℝ) (s : ℂ) : ℂ :=
  2 * (Real.sqrt q : ℂ) * Complex.cosh ((s - 1 / 2) * (Real.log q : ℂ))

/-- On the critical line the Ihara value is `2√q cos(θ log q)`. -/
theorem iharaEigC_tempered (q θ : ℝ) :
    iharaEigC q (1 / 2 + (θ : ℂ) * I) = ((2 * Real.sqrt q * Real.cos (θ * Real.log q) : ℝ) : ℂ) := by
  unfold iharaEigC
  have h : (1 / 2 + (θ : ℂ) * I - 1 / 2) * (Real.log q : ℂ) = ((θ * Real.log q : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [h, Complex.cosh_mul_I]
  push_cast
  ring

/-- The photon's Ihara value is `q + 1`, the real form of `GraphCasimir.photon_eigenvalue`. -/
theorem iharaEigC_photon {q : ℝ} (hq : 0 < q) : iharaEigC q 0 = ((q + 1 : ℝ) : ℂ) := by
  rw [← photon_eigenvalue hq]
  unfold iharaEigC iharaEig
  push_cast
  ring_nf

/-- **Ramanujan ⟺ tempered Ihara parameter with Casimir on the floor.** -/
theorem ramanujan_iff_casimir_floor {q : ℝ} (hq : 1 < q) (lam : ℝ) :
    |lam| ≤ 2 * Real.sqrt q ↔
      ∃ θ : ℝ, (lam : ℂ) = iharaEigC q (1 / 2 + (θ : ℂ) * I) ∧
        (casimir (1 / 2 + (θ : ℂ) * I)).im = 0 ∧ 1 / 4 ≤ (casimir (1 / 2 + (θ : ℂ) * I)).re := by
  have hL : 0 < Real.log q := Real.log_pos hq
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by linarith)
  constructor
  · intro h
    have h1 : -1 ≤ lam / (2 * Real.sqrt q) := by
      rw [le_div_iff₀ (by positivity)]; linarith [neg_abs_le lam]
    have h2 : lam / (2 * Real.sqrt q) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith [le_abs_self lam]
    refine ⟨Real.arccos (lam / (2 * Real.sqrt q)) / Real.log q, ?_, ?_⟩
    · rw [iharaEigC_tempered, div_mul_cancel₀ _ hL.ne', Real.cos_arccos h1 h2]
      congr 1
      field_simp
    · rw [casimir_critical_line]
      simp only [Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨trivial, by nlinarith [sq_nonneg (Real.arccos (lam / (2 * Real.sqrt q)) / Real.log q)]⟩
  · rintro ⟨θ, hθ, -, -⟩
    rw [iharaEigC_tempered] at hθ
    have hlam : lam = 2 * Real.sqrt q * Real.cos (θ * Real.log q) := by exact_mod_cast hθ
    rw [hlam, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.sqrt q)]
    have := Real.abs_cos_le_one (θ * Real.log q)
    nlinarith

/-- **The photon is off the Ramanujan circle**: `q + 1 > 2√q` for `q ≠ 1`, and its Casimir is `0`. -/
theorem photon_off_circle {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    2 * Real.sqrt q < q + 1 ∧ casimir 0 = 0 := by
  refine ⟨?_, (photon_casimir_zero).1⟩
  have hs := Real.sq_sqrt hq.le
  have hne : Real.sqrt q ≠ 1 := by
    intro h; apply hq1; rw [← hs, h]; norm_num
  have hpos : 0 < (Real.sqrt q - 1) ^ 2 := by
    have : Real.sqrt q - 1 ≠ 0 := sub_ne_zero.mpr hne
    positivity
  nlinarith

end

end RHClose.CasimirPlaces

#print axioms RHClose.CasimirPlaces.xi_eq_neg_half_casimir_mul
#print axioms RHClose.CasimirPlaces.sigma_one_prime_eq_iharaEig
#print axioms RHClose.CasimirPlaces.ward_prime_eq_ihara_photon
#print axioms RHClose.CasimirPlaces.poleMoment_eq_ground_overlap
#print axioms RHClose.CasimirPlaces.pole_term_eq_ground_overlap_sq
#print axioms RHClose.CasimirPlaces.iharaEigC_tempered
#print axioms RHClose.CasimirPlaces.iharaEigC_photon
#print axioms RHClose.CasimirPlaces.ramanujan_iff_casimir_floor
#print axioms RHClose.CasimirPlaces.photon_off_circle
