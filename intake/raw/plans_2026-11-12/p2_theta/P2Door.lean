-- rh-lean's own. The P2 route's five gaps (G1–G5 of the thesis's RH_THEORY_2026-09-03.md §4) as Lean propositions, and its
-- doors: applies the ported `RH.Thesis.thetaKernel_pos`, `two_polya_eq_casimir_theta`, `casimir_thetaKernel`,
-- `xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel`, `RH.Thesis.ThetaZerosLattice.thetaZerosLattice_holds`,
-- `theta_zeros_re_half_unconditional` (this folder), and the sealed `RH.ConnectLeeYang.rh_of_deBruijn_sequence`,
-- `RH.ConnectRuelle.rh_of_xiIsLeeYangLimit`, `RH.Ruelle.NSpinFull.ruelle_core`, `RH.Ruelle.Proof.zeros_on_unit_circle`,
-- `RH.Ruelle.Brandt167.isingZ_diag_self_inversive`, `RH.Thesis.TheSwing.stability_iff_rh`, `RH.Connections.thesisRH_iff_rh`.
import ThetaKernelTransform
import ThetaZerosLattice
import Theorems.Thm_RH_ConnectLeeYang_rh_of_deBruijn_sequence
import Theorems.Thm_RH_ConnectRuelle_rh_of_xiIsLeeYangLimit
import Theorems.Thm_RH_Thesis_TheSwing_stability_iff_rh
import Theorems.Thm_RH_Connections_thesisRH_iff_rh
import Definitions.Def_RH_Thesis_WeilForm

/-!
# The P2 route: the theta mixture over temperatures, its five gaps, its doors

The approximants are Riemann sums over temperatures of the theta mixture: Pólya's kernel `Φ` (whose coefficient at `u` is the
theta chain at temperature `τ = e^{2u}`, and the Casimir of the positive theta kernel `K`) sampled at `u_k = σ(k − N/2)`,
`k = 0 … N`. `sampledPoly N σ` is the polynomial with these coefficients, `thetaMix N σ t = σ Σ_k Φ(u_k) e^{i u_k t}` the sum.
-/

namespace RH.P2Theta

open Complex Filter Topology MeasureTheory
open RH.Thesis.Polya (Phi)

noncomputable section

/-- The sample points `u_k = σ (k − N/2)`. -/
def samplePt (N : ℕ) (σ : ℝ) (k : ℕ) : ℝ := σ * ((k : ℝ) - (N : ℝ) / 2)

/-- `Q_{N,σ}(w) = Σ_{k=0}^{N} Φ(u_k) w^k`. The polynomial whose roots on the unit circle is gap G2. -/
def sampledPoly (N : ℕ) (σ : ℝ) (w : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), (Phi (samplePt N σ k) : ℂ) * w ^ k

/-- `F_{N,σ}(t) = σ Σ_{k=0}^{N} Φ(u_k) e^{i u_k t}`. The approximants of the P2 doors. -/
def thetaMix (N : ℕ) (σ : ℝ) (t : ℂ) : ℂ :=
  (σ : ℂ) * ∑ k ∈ Finset.range (N + 1), (Phi (samplePt N σ k) : ℂ) * Complex.exp (I * (samplePt N σ k : ℂ) * t)

/-! ## The approximants -/

/-- `F_{N,σ}(t) = σ e^{−iσNt/2} Q_{N,σ}(e^{iσt})`: the approximant is the centred polynomial in the fugacity `e^{iσt}`. This
is what turns the unit-circle property of `Q` (G2) into real zeros of `F`. -/
theorem thetaMix_eq (N : ℕ) (σ : ℝ) (t : ℂ) :
    thetaMix N σ t =
      (σ : ℂ) * Complex.exp (-(I * σ * N * t / 2)) * sampledPoly N σ (Complex.exp (I * σ * t)) := by
  unfold thetaMix sampledPoly
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he : Complex.exp (I * (samplePt N σ k : ℂ) * t) =
      Complex.exp (-(I * σ * N * t / 2)) * Complex.exp (I * σ * t) ^ k := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    unfold samplePt
    push_cast
    ring
  rw [he]
  ring

/-- `F_{N,σ}` is entire. Hypothesis `hd` of the sealed real-zero door. -/
theorem thetaMix_differentiable (N : ℕ) (σ : ℝ) : Differentiable ℂ (thetaMix N σ) := by
  unfold thetaMix
  fun_prop

/-- If every root of `Q_{N,σ}` lies on the unit circle and `σ ≠ 0`, every zero of `F_{N,σ}` is real. -/
theorem thetaMix_zeros_real {N : ℕ} {σ : ℝ} (hσ : σ ≠ 0)
    (hLY : ∀ w : ℂ, sampledPoly N σ w = 0 → ‖w‖ = 1) (t : ℂ) (ht : thetaMix N σ t = 0) : t.im = 0 := by
  rw [thetaMix_eq] at ht
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  have hQ : sampledPoly N σ (Complex.exp (I * σ * t)) = 0 :=
    (mul_eq_zero.mp ht).resolve_left (mul_ne_zero hσc (Complex.exp_ne_zero _))
  have h1 := hLY _ hQ
  rw [Complex.norm_exp] at h1
  have hre : (I * (σ : ℂ) * t).re = -(σ * t.im) := by simp [Complex.mul_re, Complex.mul_im]
  rw [hre, Real.exp_eq_one_iff] at h1
  have h2 : σ * t.im = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left hσ

/-- The coefficient `Φ(u)` is the Casimir `(K'' − ¼K)/4` of the theta kernel `K(u) = 2e^{u/2}ψ(e^{2u})` (gap G1). -/
theorem phi_eq_casimir (u : ℝ) :
    Phi u = (RH.Thesis.thetaKernelD2 u - (1 / 4) * RH.Thesis.thetaKernel u) / 4 := by
  have h := RH.Thesis.casimir_thetaKernel u
  linarith

/-- `Φ(u) = 3τ^{5/4}ψ'(τ) + 2τ^{9/4}ψ''(τ)` at the temperature `τ = e^{2u}`, and `θ(iτ) = 1 + 2ψ(τ)`: the coefficient of `Q_{N,σ}`
at `u_k` is the theta chain at the temperature `e^{2u_k}`, so `Q_{N,σ}` and `F_{N,σ}` are finite mixtures over temperatures. -/
theorem phi_eq_thetaChain (u : ℝ) :
    Phi u = 3 * Real.exp (2 * u) ^ (5 / 4 : ℝ) * RH.Thesis.Polya.HZero.psiD1 (Real.exp (2 * u))
        + 2 * Real.exp (2 * u) ^ (9 / 4 : ℝ) * RH.Thesis.Polya.HZero.psiD2 (Real.exp (2 * u)) ∧
      jacobiTheta (I * (Real.exp (2 * u) : ℂ)) = 1 + 2 * (RH.Thesis.Polya.HZero.psi (Real.exp (2 * u)) : ℂ) :=
  ⟨RH.Thesis.Polya.HZero.phi_eq_psiD u, RH.Thesis.Polya.HZero.jacobiTheta_I_mul_eq _ (Real.exp_pos _)⟩

/-- `Q_{N,σ}` written with the theta kernel: its coefficients are the Casimir of the positive kernel `K` at the samples. -/
theorem sampledPoly_eq_casimir (N : ℕ) (σ : ℝ) (w : ℂ) :
    sampledPoly N σ w = ∑ k ∈ Finset.range (N + 1),
      (((RH.Thesis.thetaKernelD2 (samplePt N σ k) - (1 / 4) * RH.Thesis.thetaKernel (samplePt N σ k)) / 4 : ℝ) : ℂ) *
        w ^ k := by
  unfold sampledPoly
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [phi_eq_casimir]

/-! ## The five gaps -/

/-- **G1, the Casimir identity.** `K > 0`; `2Φ = −½(−∂² + ¼)K` pointwise; and `ξ(ρ) = ½ρ(ρ − 1)·∫ K(w) e^{(ρ−½)w} dw` for
`Re ρ > 1`. It identifies the approximants' coefficients with the Casimir of a positive kernel (`sampledPoly_eq_casimir`). -/
def G1 : Prop :=
  (∀ u : ℝ, 0 < RH.Thesis.thetaKernel u) ∧
  (∀ u : ℝ, 2 * Phi u =
    -(1 / 2) * (-(deriv (deriv RH.Thesis.thetaKernel)) u + (1 / 4) * RH.Thesis.thetaKernel u)) ∧
  (∀ ρ : ℂ, 1 < ρ.re →
    RH.Thesis.Xi.xi ρ = ρ * (ρ - 1) / 2 * RH.Thesis.Polya.HZero.mellinWindow RH.Thesis.thetaKernel ρ)

/-- G1 holds: `K > 0`, the pointwise Casimir identity, and the transform-side identity on `Re ρ > 1`. -/
theorem g1_holds : G1 :=
  ⟨RH.Thesis.thetaKernel_pos, RH.Thesis.two_polya_eq_casimir_theta,
    RH.Thesis.xi_eq_casimir_symbol_mul_mellinWindow_thetaKernel⟩

/-- **G2, the finite mixtures are Lee–Yang.** For the schedule `(N k, σ k)`, every root of every `Q_{N_k,σ_k}` lies on the
unit circle. The open input of `riemannHypothesis_of_G2_G3` and `riemannHypothesis_of_G2_G5`. -/
def G2 (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ k (w : ℂ), sampledPoly (N k) (σ k) w = 0 → ‖w‖ = 1

/-- **G2, ferromagnetic form.** Every `Q_{N_k,σ_k}` is `c` times the diagonal partition function of a ferromagnet on `N_k`
sites (`J ≥ 0` symmetric, `β > 0`, `c ≠ 0`). The open input of `riemannHypothesis_of_G2Ferro_G3`. -/
def G2Ferro (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ k, ∃ (J : Fin (N k) → Fin (N k) → ℝ) (β : ℝ) (c : ℂ),
    0 < β ∧ (∀ i j, 0 ≤ J i j) ∧ (∀ i j, J i j = J j i) ∧ c ≠ 0 ∧
      ∀ w : ℂ, sampledPoly (N k) (σ k) w = c * RH.Ruelle.Brandt167.isingZ_diag (N k) J β w

/-- **G3, the representation.** `F_{N_k,σ_k} → ½ Ξ` locally uniformly on `ℂ` (`Ξ(t) = ξ(½ + it)`). The convergence input of
`riemannHypothesis_of_G2_G3` and `riemannHypothesis_of_G2Ferro_G3`. -/
def G3 (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  TendstoLocallyUniformly (fun k t => thetaMix (N k) (σ k) t)
    (fun t => (1 / 2 : ℂ) * RH.ConnectLeeYang.xiLine t) atTop

/-- **G4, the triple-product converse.** Every zero of `θ(·; τ)`, `Im τ > 0`, lies on `½ + τ/2 + ℤ + ℤτ`. It gives the theta
chain's Lee–Yang property at every temperature (`thetaChain_leeYang`), the property G2 asks the mixtures to keep. -/
def G4 : Prop := RH.Thesis.ThetaLeeYang.ThetaZerosLattice

/-- G4 holds: the zeros of `θ(·; τ)` are exactly the lattice `½ + τ/2 + ℤ + ℤτ`. -/
theorem g4_holds : G4 := RH.Thesis.ThetaZerosLattice.thetaZerosLattice_holds

/-- **G5, tail control for the prime-side shadow.** For every window `g` at every level `x > 1`, the approximants' zero sums
`Σ_t m_t Re (M_g(½ + it))²` (`m_t` the order of the zero `t` of `F_{N_k,σ_k}`, `M_g` the window transform) tend to the Weil
form `W_x(g)`. The input of `riemannHypothesis_of_G2_G5`, the door through the stability form (P1 from P2). -/
def G5 (N : ℕ → ℕ) (σ : ℕ → ℝ) : Prop :=
  ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, RH.Thesis.IsWindow x g →
    Tendsto (fun k => ∑' t : ℂ, ((MeromorphicOn.divisor (thetaMix (N k) (σ k)) Set.univ t : ℤ) : ℝ) *
        ((RH.Thesis.Polya.HZero.mellinWindow g (1 / 2 + t * I)) ^ 2).re)
      atTop (𝓝 (RH.Thesis.weilForm x g))

/-! ## What G2 asks the mixtures to keep, and the Lee–Yang theorem -/

/-- At every temperature `τ > 0`, the theta chain `θ(·; iτ)` vanishes only on `Re z ∈ ½ + ℤ` (from G4). -/
theorem thetaChain_leeYang (τ : ℝ) (hτ : 0 < τ) (z : ℂ) (hz : jacobiTheta₂ z (I * τ) = 0) :
    ∃ m : ℤ, z.re = 1 / 2 + m :=
  RH.Thesis.ThetaZerosLattice.theta_zeros_re_half_unconditional (by simpa using hτ) (by simp) hz

/-- G2Ferro implies G2: a ferromagnet's diagonal partition function has all its roots on the unit circle (Ruelle's core and
self-inversivity). -/
theorem g2_of_g2Ferro {N : ℕ → ℕ} {σ : ℕ → ℝ} (h : G2Ferro N σ) : G2 N σ := by
  intro k w hw
  obtain ⟨J, β, c, hβ, hJ, hJs, hc, hQ⟩ := h k
  rw [hQ] at hw
  have hz : RH.Ruelle.Brandt167.isingZ_diag (N k) J β w = 0 := (mul_eq_zero.mp hw).resolve_left hc
  exact RH.Ruelle.Proof.zeros_on_unit_circle
    (RH.Ruelle.Brandt167.isingZ_diag_self_inversive (N k) J hJs β)
    (fun z hz => RH.Ruelle.NSpinFull.ruelle_core (N k) J β hβ hJ hJs (fun _ => z) (fun _ => hz)) w hz

/-! ## The doors -/

/-- Twice a sequence converging locally uniformly to `½ f` converges locally uniformly to `f`. -/
theorem tendstoLocallyUniformly_two_mul {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (h : TendstoLocallyUniformly F (fun t => (1 / 2 : ℂ) * f t) atTop) :
    TendstoLocallyUniformly (fun k t => 2 * F k t) f atTop := by
  rw [Metric.tendstoLocallyUniformly_iff] at h ⊢
  intro ε hε x
  obtain ⟨s, hs, hev⟩ := h (ε / 2) (by positivity) x
  refine ⟨s, hs, hev.mono fun n hn y hy => ?_⟩
  have h1 := hn y hy
  rw [dist_eq_norm] at h1 ⊢
  have e : f y - 2 * F n y = 2 * ((1 / 2 : ℂ) * f y - F n y) := by ring
  rw [e, norm_mul]
  norm_num
  linarith

/-- **The P2 door, Lee–Yang circle form.** G2 and G3 for a schedule with `σ_k ≠ 0` give the Riemann Hypothesis, through the
sealed `rh_of_deBruijn_sequence` with `c = ½`. -/
theorem riemannHypothesis_of_G2_G3 (N : ℕ → ℕ) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (h2 : G2 N σ) (h3 : G3 N σ) : RiemannHypothesis := by
  refine RH.ConnectLeeYang.rh_of_deBruijn_sequence (fun x z => thetaMix (N ⌊x⌋₊) (σ ⌊x⌋₊) z)
    (fun k => (k : ℝ)) (1 / 2) (by norm_num) (fun x => thetaMix_differentiable _ _) ?_ ?_
  · intro k z hz
    simp only [Nat.floor_natCast] at hz
    exact thetaMix_zeros_real (hσ k) (h2 k) z hz
  · have h3' : TendstoLocallyUniformly (fun k t => thetaMix (N k) (σ k) t)
        (fun t => (1 / 2 : ℂ) * RH.ConnectLeeYang.xiLine t) atTop := h3
    simpa only [Nat.floor_natCast] using h3'

/-- G2Ferro and G3 for a schedule with `σ_k > 0` give `XiIsLeeYangLimit`: `2σ_k c_k e^{−iσ_kN_kt/2} Z_{J_k}(e^{iσ_kt}) → Ξ`. -/
theorem xiIsLeeYangLimit_of_G2Ferro_G3 (N : ℕ → ℕ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k)
    (h2 : G2Ferro N σ) (h3 : G3 N σ) : RH.ConnectRuelle.XiIsLeeYangLimit := by
  choose J β c hβ hJ hJs hc hQ using h2
  refine ⟨N, J, β, σ, fun _ _ => 1, fun k => 2 * (σ k : ℂ) * c k, hβ, hJ, hJs, hσ, fun _ _ => one_pos,
    fun k => mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast (hσ k).ne')) (hc k), ?_⟩
  have heq : ∀ k t, RH.ConnectRuelle.wZ (N k) (J k) (β k) (σ k) (fun _ => 1) (2 * (σ k : ℂ) * c k) t =
      2 * thetaMix (N k) (σ k) t := by
    intro k t
    have hw : RH.ConnectRuelle.wFug (σ k) (fun _ : Fin (N k) => (1 : ℝ)) t =
        fun _ => Complex.exp (I * σ k * t) := by
      funext i
      simp [RH.ConnectRuelle.wFug]
    rw [thetaMix_eq, hQ k]
    simp only [RH.ConnectRuelle.wZ, hw, RH.Ruelle.Brandt167.isingZ_diag, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast
    ring_nf
  have hfun : (fun k t => RH.ConnectRuelle.wZ (N k) (J k) (β k) (σ k) (fun _ => 1) (2 * (σ k : ℂ) * c k) t) =
      fun k t => 2 * thetaMix (N k) (σ k) t := by
    funext k t; exact heq k t
  rw [hfun]
  exact tendstoLocallyUniformly_two_mul h3

/-- **The P2 door, ferromagnetic form.** G2Ferro and G3 for a schedule with `σ_k > 0` give the Riemann Hypothesis, through
the sealed `rh_of_xiIsLeeYangLimit`. -/
theorem riemannHypothesis_of_G2Ferro_G3 (N : ℕ → ℕ) (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k)
    (h2 : G2Ferro N σ) (h3 : G3 N σ) : RiemannHypothesis :=
  RH.ConnectRuelle.rh_of_xiIsLeeYangLimit (xiIsLeeYangLimit_of_G2Ferro_G3 N σ hσ h2 h3)

/-- For an even `g` and real `t`, `M_g(½ + it) = ∫ g(w) e^{itw} dw` is real, so its square has nonnegative real part. -/
theorem mellinWindow_sq_re_nonneg (g : ℝ → ℝ) (hg : ∀ w, g (-w) = g w) (t : ℝ) :
    0 ≤ ((RH.Thesis.Polya.HZero.mellinWindow g (1 / 2 + (t : ℂ) * I)) ^ 2).re := by
  set M := RH.Thesis.Polya.HZero.mellinWindow g (1 / 2 + (t : ℂ) * I) with hM
  have h1 : (starRingEnd ℂ) M = ∫ w : ℝ, (g w : ℂ) * Complex.exp (-((t : ℂ) * I * w)) := by
    rw [hM]
    unfold RH.Thesis.Polya.HZero.mellinWindow
    rw [← integral_conj]
    congr 1
    funext w
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 2
    simp only [map_mul, map_sub, map_add, map_div₀, map_one, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  have h2 : M = ∫ w : ℝ, (g w : ℂ) * Complex.exp (-((t : ℂ) * I * w)) := by
    rw [hM]
    unfold RH.Thesis.Polya.HZero.mellinWindow
    rw [← integral_neg_eq_self]
    congr 1
    funext w
    rw [hg]
    congr 2
    push_cast
    ring
  have hreal : M.im = 0 := Complex.conj_eq_iff_im.mp (h1.trans h2.symm)
  rw [pow_two, Complex.mul_re, hreal, mul_zero, sub_zero]
  exact mul_self_nonneg _

/-- G2 and G5 for a schedule with `σ_k ≠ 0` give the stability hypothesis `W_x(g) ≥ 0` for every window: each term of the
approximants' zero sums is `m_t · M_g(½ + it)² ≥ 0`, the zeros being real. -/
theorem stability_of_G2_G5 (N : ℕ → ℕ) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (h2 : G2 N σ) (h5 : G5 N σ) : RH.Thesis.StabilityHypothesis := by
  intro x hx g hg
  refine ge_of_tendsto' (h5 x hx g hg) fun k => tsum_nonneg fun t => ?_
  have hA : AnalyticOnNhd ℂ (thetaMix (N k) (σ k)) Set.univ :=
    fun z _ => (thetaMix_differentiable (N k) (σ k)).analyticAt z
  by_cases ht : thetaMix (N k) (σ k) t = 0
  · have him := thetaMix_zeros_real (hσ k) (h2 k) t ht
    have htr : ((t.re : ℝ) : ℂ) = t := by apply Complex.ext <;> simp [him]
    have hd : (0 : ℝ) ≤ ((MeromorphicOn.divisor (thetaMix (N k) (σ k)) Set.univ t : ℤ) : ℝ) := by
      exact_mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hA t
    have hm := mellinWindow_sq_re_nonneg g hg.even t.re
    rw [htr] at hm
    exact mul_nonneg hd hm
  · have hd : MeromorphicOn.divisor (thetaMix (N k) (σ k)) Set.univ t = 0 := by
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hA (Set.mem_univ t),
        (hA t (Set.mem_univ t)).analyticOrderAt_eq_zero.mpr ht]
      simp
    simp [hd]

/-- **The P2 door, stability form (P1 from P2).** G2 and G5 for a schedule with `σ_k ≠ 0` give the Riemann Hypothesis,
through the sealed `stability_iff_rh` and `thesisRH_iff_rh`. -/
theorem riemannHypothesis_of_G2_G5 (N : ℕ → ℕ) (σ : ℕ → ℝ) (hσ : ∀ k, σ k ≠ 0)
    (h2 : G2 N σ) (h5 : G5 N σ) : RiemannHypothesis :=
  RH.Connections.thesisRH_iff_rh.mp
    (RH.Thesis.TheSwing.stability_iff_rh.mp (stability_of_G2_G5 N σ hσ h2 h5))

/-- The ported thesis `Ξ` on the critical line is the sealed one. -/
theorem xi_line_eq_xiLine : RH.Thesis.LeeYangBridge.Xi_line = RH.ConnectLeeYang.xiLine := rfl

end

end RH.P2Theta

#print axioms RH.P2Theta.g1_holds
#print axioms RH.P2Theta.g4_holds
#print axioms RH.P2Theta.thetaChain_leeYang
#print axioms RH.P2Theta.g2_of_g2Ferro
#print axioms RH.P2Theta.sampledPoly_eq_casimir
#print axioms RH.P2Theta.phi_eq_thetaChain
#print axioms RH.P2Theta.riemannHypothesis_of_G2_G3
#print axioms RH.P2Theta.xiIsLeeYangLimit_of_G2Ferro_G3
#print axioms RH.P2Theta.riemannHypothesis_of_G2Ferro_G3
#print axioms RH.P2Theta.stability_of_G2_G5
#print axioms RH.P2Theta.riemannHypothesis_of_G2_G5
