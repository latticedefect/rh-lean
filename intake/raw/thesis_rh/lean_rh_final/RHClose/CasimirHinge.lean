import RHClose.PolyaCasimir
import RHClose.GraphCasimir
import RHClose.verification.September21SturmDirichletForm
import RHClose.PolyaProbability
import RHClose.DeBruijnStrip
import RHClose.XiStripApprox
import RiemannHypothesis.PolyaTransform
import RiemannHypothesis.LevyEnergy

/-!
# RHClose.CasimirHinge — one Casimir, every place

The Hamiltonian at the archimedean place is `A†A = −∂² + ¼`
(`RiemannHypothesis.Oscillator`), with ground state `cosh(w/2)`, the photon.
The Hamiltonian at a finite place is the Brandt/Hecke operator, whose Ihara
eigenvalue is `2√q·cosh((s−½) log q)` (`RHClose.GraphCasimir`). Both are read in
one coordinate, the Casimir `C = s(1−s)`. This module joins the pieces of the
proof path that use that coordinate without importing each other.

§1  `A†A cosh(a·) = (¼ − a²)·cosh(a·)`, and `¼ − a² = casimir(½ + a)`. The
    Brandt eigenvalue at index `q` is `2√q` times that eigenfunction at `log q`.
    The photon `a = ½` is the ground state, Casimir `0`.
§2  Route 3's Sturm operator (`September21PolyaSturmDivergence`) is the
    Liouville gauge of `A†A`: `g'' + g' = −e^{−u/2}·A†A(e^{u/2} g)`. Its Dirichlet
    form carries the floor `¼`: `∫ e^u g'² = ¼ ∫ e^u g² + ∫ e^u (g' + g/2)²`.
§3  The gap's measure is the kernel times the ground state: the cosine transform
    of the Pólya density is `waveAvg (1/2) Xi_line = ξ(s−½) + ξ(s+½)`, whose zeros
    are all real (`deBruijn_seven_four`).
§4  The archimedean kernel is a function of the Casimir. With `C = ¼ + τ²`,
    `termK n τ = (C − ¼)/((n + ¼)(C + 2n(2n+1)))
             = 1/(n + ¼) − casimir′(−2n)/(C − casimir(−2n))`:
    a resolvent at each trivial zero `−2n`, residue `casimir′(−2n) = 4n + 1`.
    `archKernel τ = archCasimir C`, nondecreasing on the tempered range `C ≥ ¼`
    with its least value `archKernel 0` at the floor. The `n = 0` term is
    `4 − 1/C`, a simple pole at the photon's Casimir `C = 0`. The Lévy masses
    `2k + ½` of `tsum_levy_weight` satisfy `¼ − (2k+½)² = casimir(−2k)`.

Nothing here implies RH or is equivalent to it. §1–§3 are carried unchanged
from `verification/September22CasimirHinge.lean` (the dated receipt); §4 is new.

Corpus search (2026-09-22; RHClose, RiemannHypothesis, ClassicalRH,
PrimeNumberTheoremAnd, SpherePacking): `termK` appears only in `LevyEnergy`
(definition, series), `LevyBilinear`, `ArchKernel45`, `BandHypotheses299` and
`September21PencilEntries299`, none in Casimir form; no `resolvent`, `trivial
zero`, `Yukawa`, `Stieltjes`/`Pick` statement touches `archKernel`; Mathlib's
`StieltjesFunction` is the measure-theoretic CDF, not a Pick function.
-/

namespace RHClose.CasimirHinge

open Complex Filter Topology MeasureTheory
open RiemannHypothesis RiemannHypothesis.Oscillator RiemannHypothesis.PolyaKernel

noncomputable section

/-! ## §1 — the eigenfunctions, the Casimir, the Brandt eigenvalue -/

theorem hasDerivAt_cosh_mul (a w : ℝ) :
    HasDerivAt (fun v => Real.cosh (a * v)) (Real.sinh (a * w) * a) w := by
  have h : HasDerivAt (fun v : ℝ => a * v) a w := by
    simpa using (hasDerivAt_id w).const_mul a
  exact h.cosh

theorem hasDerivAt_sinh_mul (a w : ℝ) :
    HasDerivAt (fun v => Real.sinh (a * v) * a) (Real.cosh (a * w) * a * a) w := by
  have h : HasDerivAt (fun v : ℝ => a * v) a w := by
    simpa using (hasDerivAt_id w).const_mul a
  exact (h.sinh).mul_const a

theorem deriv_cosh_mul (a : ℝ) :
    deriv (fun v => Real.cosh (a * v)) = fun v => Real.sinh (a * v) * a :=
  funext fun w => (hasDerivAt_cosh_mul a w).deriv

/-- **The eigenfunction lemma.** `A†A cosh(a·) = (¼ − a²)·cosh(a·)`. -/
theorem creA_annA_cosh (a w : ℝ) :
    creA (annA (fun v => Real.cosh (a * v))) w =
      (1 / 4 - a ^ 2) * Real.cosh (a * w) := by
  have h1 : Differentiable ℝ (fun v => Real.cosh (a * v)) :=
    fun v => (hasDerivAt_cosh_mul a v).differentiableAt
  have h2 : Differentiable ℝ (deriv (fun v => Real.cosh (a * v))) := by
    rw [deriv_cosh_mul]
    exact fun v => (hasDerivAt_sinh_mul a v).differentiableAt
  rw [creA_annA _ h1 h2, deriv_cosh_mul, (hasDerivAt_sinh_mul a w).deriv]
  ring

/-- The eigenvalue is `GraphCasimir`'s Casimir at `s = ½ + a`. -/
theorem casimir_half_add (a : ℝ) :
    RHClose.GraphCasimir.casimir ((1 / 2 + a : ℝ) : ℂ) = ((1 / 4 - a ^ 2 : ℝ) : ℂ) := by
  unfold RHClose.GraphCasimir.casimir
  push_cast
  ring

/-- **The wave-door multiplier is a Casimir eigenfunction.** `cosh(a u)`, the
multiplier that `waveAvg_Hcosh` turns into `waveAvg a`, has `A†A`-eigenvalue
`casimir (½ + a)`. -/
theorem creA_annA_cosh_casimir (a w : ℝ) :
    creA (annA (fun v => Real.cosh (a * v))) w =
      (RHClose.GraphCasimir.casimir ((1 / 2 + a : ℝ) : ℂ)).re * Real.cosh (a * w) := by
  rw [creA_annA_cosh, casimir_half_add, Complex.ofReal_re]

/-- **The Brandt eigenvalue is the archimedean eigenfunction read at `log q`.**
`iharaEig q s = 2√q · f(log q)` with `A†A f = s(1−s)·f`. -/
theorem ihara_eq_casimir_eigenfunction (q s : ℝ) :
    ∃ f : ℝ → ℝ, (∀ w, creA (annA f) w = s * (1 - s) * f w) ∧
      RHClose.GraphCasimir.iharaEig q s = 2 * Real.sqrt q * f (Real.log q) := by
  refine ⟨fun v => Real.cosh ((s - 1 / 2) * v), fun w => ?_, rfl⟩
  rw [creA_annA_cosh]
  ring

/-- The photon: `a = ½` is the ground state, Casimir `0`. -/
theorem photon_is_ground_state (w : ℝ) :
    creA (annA (fun v => Real.cosh ((1 / 2) * v))) w = 0 := by
  rw [creA_annA_cosh]; ring

/-! ## §2 — route 3's Sturm operator in the Casimir gauge -/

open RHClose.Verification.SturmDirichletForm in
/-- **The Sturm operator is the Liouville gauge of `A†A`.**
`g'' + g' = −e^{−u/2} · A†A (e^{u/2} g)`. -/
theorem sturmOp_eq_gauge_casimir {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (u : ℝ) :
    sturmOp g u =
      -Real.exp (-(u / 2)) *
        creA (annA (fun v => Real.exp (v / 2) * g v)) u := by
  have hg1 := window_differentiable hg
  have hgd := window_contDiff_deriv hg
  have hg2 : Differentiable ℝ (deriv g) :=
    (contDiff_infty_iff_deriv.mp hgd).1
  have he : ∀ v : ℝ, HasDerivAt (fun t : ℝ => Real.exp (t / 2))
      (Real.exp (v / 2) * (1 / 2)) v := by
    intro v
    have := ((hasDerivAt_id v).div_const 2).exp
    simpa using this
  have hp : ∀ v : ℝ, HasDerivAt (fun t => Real.exp (t / 2) * g t)
      (Real.exp (v / 2) * (1 / 2) * g v + Real.exp (v / 2) * deriv g v) v :=
    fun v => (he v).mul (hg1 v).hasDerivAt
  have hpd : deriv (fun t => Real.exp (t / 2) * g t) =
      fun v => Real.exp (v / 2) * (1 / 2) * g v + Real.exp (v / 2) * deriv g v :=
    funext fun v => (hp v).deriv
  have hq : ∀ v : ℝ, HasDerivAt
      (fun t => Real.exp (t / 2) * (1 / 2) * g t + Real.exp (t / 2) * deriv g t)
      (Real.exp (v / 2) * (1 / 2) * (1 / 2) * g v + Real.exp (v / 2) * (1 / 2) * deriv g v
        + (Real.exp (v / 2) * (1 / 2) * deriv g v + Real.exp (v / 2) * deriv (deriv g) v)) v :=
    fun v => (((he v).mul_const (1 / 2)).mul (hg1 v).hasDerivAt).add
      ((he v).mul (hg2 v).hasDerivAt)
  have hf1 : Differentiable ℝ (fun t => Real.exp (t / 2) * g t) :=
    fun v => (hp v).differentiableAt
  have hf2 : Differentiable ℝ (deriv (fun t => Real.exp (t / 2) * g t)) := by
    rw [hpd]; exact fun v => (hq v).differentiableAt
  rw [creA_annA _ hf1 hf2, hpd, (hq u).deriv]
  unfold sturmOp
  have hmul : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add]; simp
  linear_combination (-(deriv (deriv g) u) - deriv g u) * hmul

open RHClose.Verification.SturmDirichletForm in
/-- **The Dirichlet form with its Casimir floor.** On a window,
`∫ e^u g'² = ¼ ∫ e^u g² + ∫ e^u (g' + g/2)²`. The last integrand is
`((e^{u/2} g)')²`: in the gauge `h = e^{u/2} g` this is `⟨h, (−∂²+¼) h⟩`. -/
theorem integral_exp_sq_deriv_eq {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g) (hx : 1 < x)
    {R : ℝ} (hR : Real.log x / 2 < R) :
    (∫ u in (-R)..R, Real.exp u * (deriv g u) ^ 2) =
      (1 / 4) * (∫ u in (-R)..R, Real.exp u * (g u) ^ 2) +
        ∫ u in (-R)..R, Real.exp u * (deriv g u + g u / 2) ^ 2 := by
  have hg1 := window_differentiable hg
  have hgd : Continuous (deriv g) := (window_contDiff_deriv hg).continuous
  have hgc : Continuous g := hg1.continuous
  have hF : ∀ u : ℝ, HasDerivAt (fun t => Real.exp t * (g t * g t))
      (Real.exp u * (g u * g u) + Real.exp u * (2 * (g u * deriv g u))) u := by
    intro u
    have h := (Real.hasDerivAt_exp u).mul ((hg1 u).hasDerivAt.mul (hg1 u).hasDerivAt)
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hFc : Continuous (fun u =>
      Real.exp u * (g u * g u) + Real.exp u * (2 * (g u * deriv g u))) := by
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hF u) (hFc.intervalIntegrable (-R) R)
  obtain ⟨hgR, hgnR⟩ := window_zero_at hg hx hR
  rw [hgR, hgnR] at hFTC
  simp only [mul_zero, sub_zero] at hFTC
  have hA : IntervalIntegrable (fun u => Real.exp u * (g u * g u)) volume (-R) R := by
    apply Continuous.intervalIntegrable; fun_prop
  have hB : IntervalIntegrable (fun u => Real.exp u * deriv g u ^ 2) volume (-R) R := by
    apply Continuous.intervalIntegrable; fun_prop
  have hC : IntervalIntegrable (fun u => Real.exp u * (g u * deriv g u)) volume (-R) R := by
    apply Continuous.intervalIntegrable; fun_prop
  have hsplit : (∫ u in (-R)..R,
      (Real.exp u * (g u * g u) + Real.exp u * (2 * (g u * deriv g u)))) =
      (∫ u in (-R)..R, Real.exp u * (g u * g u)) +
        2 * ∫ u in (-R)..R, Real.exp u * (g u * deriv g u) := by
    have hC2 : IntervalIntegrable (fun u => Real.exp u * (2 * (g u * deriv g u)))
        volume (-R) R := by
      apply Continuous.intervalIntegrable; fun_prop
    rw [intervalIntegral.integral_add hA hC2]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    simp only
    ring
  have hexp : (fun u => Real.exp u * (deriv g u + g u / 2) ^ 2) =
      fun u => (Real.exp u * deriv g u ^ 2 + Real.exp u * (g u * deriv g u)) +
        (1 / 4) * (Real.exp u * (g u * g u)) := by
    funext u; ring
  have hsq : (fun u => Real.exp u * (g u) ^ 2) = fun u => Real.exp u * (g u * g u) := by
    funext u; ring
  rw [hexp, hsq, intervalIntegral.integral_add (hB.add hC) (hA.const_mul _),
    intervalIntegral.integral_add hB hC, intervalIntegral.integral_const_mul]
  linarith [hFTC, hsplit]

open RHClose.Verification.SturmDirichletForm in
/-- **The floor.** `¼ ∫ e^u g² ≤ ∫ e^u g'²` on a window. -/
theorem quarter_le_integral_exp_sq_deriv {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (hx : 1 < x) {R : ℝ} (hR : Real.log x / 2 < R) :
    (1 / 4) * (∫ u in (-R)..R, Real.exp u * (g u) ^ 2) ≤
      ∫ u in (-R)..R, Real.exp u * (deriv g u) ^ 2 := by
  rw [integral_exp_sq_deriv_eq hg hx hR]
  have hRpos : 0 < R := lt_trans (log_half_pos hx) hR
  have hnn : 0 ≤ ∫ u in (-R)..R, Real.exp u * (deriv g u + g u / 2) ^ 2 := by
    apply intervalIntegral.integral_nonneg (by linarith)
    intro u _
    positivity
  linarith

open RHClose.Verification.SturmDirichletForm in
/-- **Route 3's Sturm form, sharpened.** `∫ g·e^u(g'' + g') ≤ −¼ ∫ e^u g²`:
the September 21 sign `≤ 0` with the Casimir floor restored. -/
theorem integral_self_sturm_le_neg_quarter {x : ℝ} {g : ℝ → ℝ} (hg : IsWindow x g)
    (hx : 1 < x) {R : ℝ} (hR : Real.log x / 2 < R) :
    (∫ u in (-R)..R, g u * (Real.exp u * sturmOp g u)) ≤
      -((1 / 4) * ∫ u in (-R)..R, Real.exp u * (g u) ^ 2) := by
  rw [integral_self_sturm hg hx hR]
  have h := quarter_le_integral_exp_sq_deriv hg hx hR
  linarith

/-! ## §3 — the gap's measure is the kernel times the ground state -/

open RHClose.DeBruijnNewman in
/-- Reproduced verbatim from `DeBruijnNewman.lean:708`, where it is private:
the full-line window transform of `Φ` at `½ + zI` is `2·H 0 z`. -/
private theorem mellinWindow_Phi_eq_two_H (z : ℂ) :
    RiemannHypothesis.ExplicitFormulaWindows.mellinWindow Phi (1 / 2 + z * I) = 2 * H 0 z := by
  set F : ℝ → ℂ := fun w => (Phi w : ℂ) * Complex.exp ((z * I) * (w : ℂ)) with hFdef
  have hMW : RiemannHypothesis.ExplicitFormulaWindows.mellinWindow Phi (1 / 2 + z * I)
      = ∫ w : ℝ, F w := by
    unfold RiemannHypothesis.ExplicitFormulaWindows.mellinWindow
    rw [hFdef]
    congr 1
    funext w
    congr 2
    ring
  rw [hMW]
  have hFint : Integrable F := by
    have h := RiemannHypothesis.PolyaKernel.polyaMellinIntegrable_holds (1 / 2 + z * I)
    unfold RiemannHypothesis.MellinIntegrable at h
    have heq : (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((1 / 2 + z * I - 1 / 2) * (w : ℂ))) = F := by
      funext w; rw [hFdef]; congr 2; ring
    rwa [heq] at h
  have hFneg_int :
      Integrable (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ))) := by
    have h := RiemannHypothesis.PolyaKernel.polyaMellinIntegrable_holds (1 / 2 - z * I)
    unfold RiemannHypothesis.MellinIntegrable at h
    have heq : (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((1 / 2 - z * I - 1 / 2) * (w : ℂ)))
        = (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ))) := by
      funext w; congr 2; ring
    rwa [heq] at h
  have hsplit : (∫ w : ℝ, F w)
      = (∫ w in Set.Iic (0 : ℝ), F w) + ∫ w in Set.Ioi (0 : ℝ), F w := by
    rw [← MeasureTheory.setIntegral_univ (f := F), ← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hFint.integrableOn hFint.integrableOn
  rw [hsplit]
  have hreflect : (∫ w in Set.Iic (0 : ℝ), F w)
      = ∫ w in Set.Ioi (0 : ℝ), (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ)) := by
    have hcompneg := integral_comp_neg_Ioi (0 : ℝ) F
    rw [neg_zero] at hcompneg
    rw [← hcompneg]
    congr 1
    funext x
    rw [hFdef]
    dsimp only
    rw [show ((-x : ℝ) : ℂ) = -(x : ℂ) from by push_cast; ring, polya_even x]
    congr 2
    ring
  rw [hreflect, ← MeasureTheory.integral_add hFneg_int.integrableOn hFint.integrableOn]
  have hcombine : (fun w : ℝ => (Phi w : ℂ) * Complex.exp ((-(z * I)) * (w : ℂ)) + F w)
      = fun w : ℝ => (Phi w : ℂ) * (2 * Complex.cos (z * (w : ℂ))) := by
    funext w
    rw [hFdef]
    dsimp only
    have h2c := Complex.two_cos (z * (w : ℂ))
    have he1 : Complex.exp ((z * (w : ℂ)) * I) = Complex.exp ((z * I) * (w : ℂ)) := by
      congr 1; ring
    have he2 : Complex.exp (-(z * (w : ℂ)) * I) = Complex.exp ((-(z * I)) * (w : ℂ)) := by
      congr 1; ring
    rw [he1, he2] at h2c
    rw [h2c]
    ring
  rw [hcombine]
  have hHz : H 0 z = ∫ u in Set.Ioi (0 : ℝ), (Phi u : ℂ) * Complex.cos (z * (u : ℂ)) := by
    unfold H
    congr 1
    funext u
    simp
  rw [hHz, show (fun w : ℝ => (Phi w : ℂ) * (2 * Complex.cos (z * (w : ℂ))))
      = fun w : ℝ => 2 * ((Phi w : ℂ) * Complex.cos (z * (w : ℂ))) from by
    funext w; ring]
  rw [MeasureTheory.integral_const_mul]

/-- **`H 0 = ¼·Xi_line`, with the constant explicit.** -/
theorem H_zero_eq_quarter_Xi_line (z : ℂ) :
    RHClose.DeBruijnNewman.H 0 z = (1 / 4 : ℂ) * RiemannHypothesis.LeeYangBridge.Xi_line z := by
  have hkey := (mellinWindow_Phi_eq_two_H z).symm.trans (polyaTransform_holds (1 / 2 + z * I))
  have hX : RiemannHypothesis.LeeYangBridge.Xi_line z = RiemannHypothesis.Xi.xi (1 / 2 + z * I) :=
    rfl
  rw [hX]
  linear_combination hkey / 2

/-- **The cosine transform of the Pólya density is de Bruijn's (7.4) function.**
`2∫_{u>0} 4cosh(u/2)Φ(u) cos(zu) du = ξ(s−½) + ξ(s+½)` at `s = ½ + iz`. -/
theorem cosTransform_polyaDensity (z : ℂ) :
    2 * ∫ u in Set.Ioi (0 : ℝ),
        ((RHClose.PolyaProbability.polyaDensity u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ)) =
      RHClose.WaveDoor.waveAvg (1 / 2) RiemannHypothesis.LeeYangBridge.Xi_line z := by
  have hw := RHClose.DeBruijnStrip.waveAvg_Hcosh 0 1 2 0
  rw [RHClose.DeBruijnStrip.Hcosh_zero] at hw
  have hcast : ((1 : ℝ) / ((2 : ℕ) : ℝ)) = 1 / 2 := by norm_num
  rw [hcast] at hw
  have hH : RHClose.DeBruijnNewman.H 0 =
      fun z => (1 / 4 : ℂ) * RiemannHypothesis.LeeYangBridge.Xi_line z :=
    funext H_zero_eq_quarter_Xi_line
  rw [hH] at hw
  have hz := congrFun hw z
  have hlin : RHClose.WaveDoor.waveAvg (1 / 2)
      (fun z => (1 / 4 : ℂ) * RiemannHypothesis.LeeYangBridge.Xi_line z) z =
      (1 / 4) * RHClose.WaveDoor.waveAvg (1 / 2) RiemannHypothesis.LeeYangBridge.Xi_line z := by
    unfold RHClose.WaveDoor.waveAvg; ring
  have hint : (∫ u in Set.Ioi (0 : ℝ),
      ((RHClose.PolyaProbability.polyaDensity u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ))) =
      4 * RHClose.DeBruijnStrip.Hcosh 0 1 2 (0 + 1) z := by
    unfold RHClose.DeBruijnStrip.Hcosh
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext u
    simp only [RHClose.PolyaProbability.polyaDensity, zero_add, pow_one, one_mul, zero_mul,
      Real.exp_zero, mul_one, Nat.cast_ofNat]
    push_cast
    ring
  rw [hint]
  linear_combination (-4 : ℂ) * hz + 4 * hlin

/-- **Its zeros are all real** — `deBruijn_seven_four`, now read as a statement
about the measure the Pólya gap is stated against. -/
theorem cosTransform_polyaDensity_zero_im (z : ℂ)
    (h : 2 * ∫ u in Set.Ioi (0 : ℝ),
        ((RHClose.PolyaProbability.polyaDensity u : ℝ) : ℂ) * Complex.cos (z * (u : ℂ)) = 0) :
    z.im = 0 :=
  RHClose.XiStripApprox.deBruijn_seven_four z (by rw [← cosTransform_polyaDensity z]; exact h)


/-! ## §4 — the archimedean kernel is a function of the Casimir -/

/-- The Casimir on the critical line, as a real number: `casimir(½ + iτ) = ¼ + τ²`. -/
theorem casimir_line_re (τ : ℝ) :
    (RHClose.GraphCasimir.casimir (1 / 2 + (τ : ℂ) * Complex.I)).re = 1 / 4 + τ ^ 2 := by
  rw [RHClose.GraphCasimir.casimir_critical_line, Complex.ofReal_re]

/-- The Casimir at a real point `ρ` is `ρ(1 − ρ)`; at the trivial zero `ρ = −2n` it is
`−2n(2n+1)`. -/
theorem casimir_real_re (ρ : ℝ) :
    (RHClose.GraphCasimir.casimir (ρ : ℂ)).re = ρ * (1 - ρ) := by
  unfold RHClose.GraphCasimir.casimir
  rw [show (ρ : ℂ) * (1 - (ρ : ℂ)) = ((ρ * (1 - ρ) : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

theorem casimir_trivial_zero_re (n : ℕ) :
    (RHClose.GraphCasimir.casimir ((-(2 * (n : ℝ)) : ℝ) : ℂ)).re = -(2 * (n : ℝ) * (2 * n + 1)) := by
  rw [casimir_real_re]; ring

/-- **`termK` in Casimir coordinates.** With `C = ¼ + τ²`,
`termK n τ = (C − ¼) / ((n + ¼)(C + 2n(2n+1)))`. -/
theorem termK_eq_casimir (n : ℕ) (τ : ℝ) :
    RiemannHypothesis.LevyEnergy.termK n τ =
      ((1 / 4 + τ ^ 2) - 1 / 4) / (((n : ℝ) + 1 / 4) * ((1 / 4 + τ ^ 2) + 2 * n * (2 * n + 1))) := by
  unfold RiemannHypothesis.LevyEnergy.termK
  have h1 : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  have h2 : (0 : ℝ) < (1 / 4 + τ ^ 2) + 2 * n * (2 * n + 1) := by positivity
  have h3 : (0 : ℝ) < ((n : ℝ) + 1 / 4) ^ 2 + (τ / 2) ^ 2 := by positivity
  field_simp
  ring

/-- **A resolvent at each trivial zero.** `termK n τ = 1/(n+¼) − casimir′(ρ)/(C − casimir(ρ))`
at `ρ = −2n`, with `casimir′(ρ) = 1 − 2ρ = 4n + 1` and `C = casimir(½ + iτ)`. -/
theorem termK_eq_resolvent (n : ℕ) (τ : ℝ) :
    RiemannHypothesis.LevyEnergy.termK n τ =
      1 / ((n : ℝ) + 1 / 4) -
        (1 - 2 * (-(2 * (n : ℝ)))) /
          ((RHClose.GraphCasimir.casimir (1 / 2 + (τ : ℂ) * Complex.I)).re -
            (RHClose.GraphCasimir.casimir ((-(2 * (n : ℝ)) : ℝ) : ℂ)).re) := by
  rw [casimir_line_re, casimir_real_re, termK_eq_casimir]
  have hden : 1 / 4 + τ ^ 2 - -(2 * (n : ℝ)) * (1 - -(2 * (n : ℝ))) =
      (1 / 4 + τ ^ 2) + 2 * n * (2 * n + 1) := by ring
  rw [hden]
  have ha : (n : ℝ) + 1 / 4 ≠ 0 := by positivity
  have hb : (1 / 4 + τ ^ 2) + 2 * (n : ℝ) * (2 * n + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- The archimedean kernel as a function of the Casimir. -/
noncomputable def archCasimir (C : ℝ) : ℝ :=
  archKernel 0 + ∑' n : ℕ, (C - 1 / 4) / (((n : ℝ) + 1 / 4) * (C + 2 * n * (2 * n + 1)))

/-- **`archKernel τ = archCasimir C`** with `C = casimir(½ + iτ)`: the archimedean multiplier
depends on the frequency only through the Casimir. -/
theorem archKernel_eq_archCasimir (τ : ℝ) :
    archKernel τ =
      archCasimir (RHClose.GraphCasimir.casimir (1 / 2 + (τ : ℂ) * Complex.I)).re := by
  rw [RiemannHypothesis.LevyEnergy.archKernel_series τ, casimir_line_re]
  unfold archCasimir
  congr 1
  exact tsum_congr fun n => termK_eq_casimir n τ

/-- On the tempered range `C ≥ ¼` the terms are the `termK` values at `τ = √(C − ¼)`. -/
theorem archCasimir_term_eq_termK {C : ℝ} (hC : 1 / 4 ≤ C) (n : ℕ) :
    (C - 1 / 4) / (((n : ℝ) + 1 / 4) * (C + 2 * n * (2 * n + 1))) =
      RiemannHypothesis.LevyEnergy.termK n (Real.sqrt (C - 1 / 4)) := by
  rw [termK_eq_casimir, Real.sq_sqrt (by linarith)]
  congr 1 <;> ring

theorem summable_archCasimir_term {C : ℝ} (hC : 1 / 4 ≤ C) :
    Summable (fun n : ℕ => (C - 1 / 4) / (((n : ℝ) + 1 / 4) * (C + 2 * n * (2 * n + 1)))) := by
  simp_rw [archCasimir_term_eq_termK hC]
  exact RiemannHypothesis.LevyEnergy.summable_termK _

/-- Each term is nondecreasing in `C` for `C > 0`. -/
theorem archCasimir_term_mono (n : ℕ) {C₁ C₂ : ℝ} (h0 : 0 < C₁) (h : C₁ ≤ C₂) :
    (C₁ - 1 / 4) / (((n : ℝ) + 1 / 4) * (C₁ + 2 * n * (2 * n + 1))) ≤
      (C₂ - 1 / 4) / (((n : ℝ) + 1 / 4) * (C₂ + 2 * n * (2 * n + 1))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ha : (0 : ℝ) < (n : ℝ) + 1 / 4 := by positivity
  have hb1 : (0 : ℝ) < C₁ + 2 * n * (2 * n + 1) := by positivity
  have hb2 : (0 : ℝ) < C₂ + 2 * n * (2 * n + 1) := by linarith
  rw [div_le_div_iff₀ (mul_pos ha hb1) (mul_pos ha hb2)]
  have hb : (0 : ℝ) ≤ 2 * n * (2 * n + 1) := by positivity
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (add_nonneg hb (by norm_num : (0 : ℝ) ≤ 1 / 4)), ha]

/-- **Monotone on the tempered range.** -/
theorem archCasimir_mono {C₁ C₂ : ℝ} (h1 : 1 / 4 ≤ C₁) (h : C₁ ≤ C₂) :
    archCasimir C₁ ≤ archCasimir C₂ := by
  unfold archCasimir
  have := Summable.tsum_le_tsum
    (fun n => archCasimir_term_mono n (by linarith) h)
    (summable_archCasimir_term h1) (summable_archCasimir_term (le_trans h1 h))
  linarith

/-- At the Casimir floor every term vanishes: `archCasimir ¼ = archKernel 0`. -/
theorem archCasimir_floor : archCasimir (1 / 4) = archKernel 0 := by
  unfold archCasimir
  simp

/-- **The least value on the tempered spectrum sits at the floor.** -/
theorem archKernel_zero_le_archCasimir {C : ℝ} (hC : 1 / 4 ≤ C) :
    archKernel 0 ≤ archCasimir C := by
  rw [← archCasimir_floor]
  exact archCasimir_mono le_rfl hC

/-- **The photon pole.** The `n = 0` term is `4 − 1/C`: a simple pole at the photon's
Casimir `C = 0`, residue `−1`. -/
theorem archCasimir_term_zero {C : ℝ} (hC : C ≠ 0) :
    (C - 1 / 4) / ((((0 : ℕ) : ℝ) + 1 / 4) * (C + 2 * ((0 : ℕ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1))) =
      4 - 1 / C := by
  have hden : (((0 : ℕ) : ℝ) + 1 / 4) * (C + 2 * ((0 : ℕ) : ℝ) * (2 * ((0 : ℕ) : ℝ) + 1)) =
      C / 4 := by
    push_cast; ring
  rw [hden]
  field_simp

/-- **The Lévy masses are the trivial zeros' spectral parameters.** The exponent `2k + ½` in
`September21LevyKernelSeries.tsum_levy_weight` satisfies `¼ − (2k + ½)² = casimir(−2k)`; the
lightest mass `½` is the photon, `casimir = 0`. -/
theorem levy_mass_casimir (k : ℕ) :
    1 / 4 - (2 * (k : ℝ) + 1 / 2) ^ 2 =
      (RHClose.GraphCasimir.casimir ((-(2 * (k : ℝ)) : ℝ) : ℂ)).re := by
  rw [casimir_real_re]; ring

end

end RHClose.CasimirHinge

#print axioms RHClose.CasimirHinge.creA_annA_cosh
#print axioms RHClose.CasimirHinge.creA_annA_cosh_casimir
#print axioms RHClose.CasimirHinge.ihara_eq_casimir_eigenfunction
#print axioms RHClose.CasimirHinge.photon_is_ground_state
#print axioms RHClose.CasimirHinge.sturmOp_eq_gauge_casimir
#print axioms RHClose.CasimirHinge.integral_exp_sq_deriv_eq
#print axioms RHClose.CasimirHinge.integral_self_sturm_le_neg_quarter
#print axioms RHClose.CasimirHinge.H_zero_eq_quarter_Xi_line
#print axioms RHClose.CasimirHinge.cosTransform_polyaDensity
#print axioms RHClose.CasimirHinge.cosTransform_polyaDensity_zero_im
#print axioms RHClose.CasimirHinge.termK_eq_casimir
#print axioms RHClose.CasimirHinge.termK_eq_resolvent
#print axioms RHClose.CasimirHinge.archKernel_eq_archCasimir
#print axioms RHClose.CasimirHinge.archCasimir_mono
#print axioms RHClose.CasimirHinge.archCasimir_floor
#print axioms RHClose.CasimirHinge.archKernel_zero_le_archCasimir
#print axioms RHClose.CasimirHinge.archCasimir_term_zero
#print axioms RHClose.CasimirHinge.levy_mass_casimir
