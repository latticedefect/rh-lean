import Mathlib
import Theorems
import Vendor
import Definitions
set_option maxHeartbeats 200000
set_option autoImplicit false
universe u_1 u_2 u_3 u_4 u

-- RH.AttackCurves.weil_rh_of_hodge
example : ∀ {V : Type u_1} [inst : AddCommGroup V] [inst_1 : _root_.Module ℝ V] {B : LinearMap.BilinForm ℝ V}, (∀ (x y : V), (B x) y = (B y) x) → ∀ {f₁ f₂ Δ : V} (Γ : ℕ → V) {g : ℝ}, 0 < g → ∀ {q : ℝ}, 0 < q → ∀ {ι : Type u_2} [inst_2 : Fintype ι] (α : ι → ℂ) (σ : ι → ι), (∀ (i : ι), α (σ i) * α i = ↑q) → (B f₁) f₁ = 0 → (B f₂) f₂ = 0 → (B f₁) f₂ = 1 → (B Δ) f₁ = 1 → (B Δ) f₂ = 1 → (B Δ) Δ = 2 - 2 * g → (∀ (n : ℕ), (B (Γ n)) f₁ = 1) → (∀ (n : ℕ), (B (Γ n)) f₂ = q ^ n) → (∀ (n : ℕ), (B (Γ n)) (Γ n) = q ^ n * (2 - 2 * g)) → (∀ (n : ℕ), 1 ≤ n → ↑((B (Γ n)) Δ) = ↑q ^ n + 1 - ∑ i : ι, α i ^ n) → RH.WeilCS.HodgeHyp B (f₁ + f₂) → ∀ (i : ι), ‖α i‖ = √q := by exact?

-- RH.AttackCurves.ihara_closure_of_trace_bound
example : ∀ {ι : Type u_1} [inst : Fintype ι] (α : ι → ℂ) (σ : ι → ι) (q C : ℝ), 0 < q → (∀ (i : ι), α (σ i) * α i = ↑q) → (∀ (n : ℕ), 1 ≤ n → ‖∑ i : ι, α i ^ n‖ ≤ C * √q ^ n) → ∀ (i : ι), ‖α i‖ = √q := by exact?

-- RH.AttackCurves.autocorr_vanishes
example : ∀ {g : ℝ → ℝ} {a : ℝ}, (∀ (w : ℝ), a < |w| → g w = 0) → ∀ {t : ℝ}, 2 * a < |t| → ∫ (w : ℝ), g w * g (w + t) = 0 := by exact?

-- RH.AttackCurves.eis_multiplier
example : ∀ (m : ℕ), 1 ≤ m → ∀ (t : ℝ), (2 * ↑Real.pi) ^ (-(2 * ↑m + ↑t * Complex.I)) * Complex.Gamma (2 * ↑m + ↑t * Complex.I) * riemannZeta (2 * ↑m + ↑t * Complex.I) * riemannZeta (1 - (2 * ↑m - ↑t * Complex.I)) = ↑((-1) ^ m * 2 * ((2 * Real.pi) ^ (4 * m))⁻¹ * Real.cosh (Real.pi * t / 2) * ‖Complex.Gamma (2 * ↑m + ↑t * Complex.I)‖ ^ 2 * ‖riemannZeta (2 * ↑m + ↑t * Complex.I)‖ ^ 2) := by exact?

-- RH.Plans.Companion.weilForm_zero
example : ∀ (x : ℝ), RH.Thesis.weilForm x 0 = 0 := by exact?

-- RH.Plans.Companion.integrable_mul_shift
example : ∀ {g : ℝ → ℝ}, Continuous g → HasCompactSupport g → ∀ (t : ℝ), MeasureTheory.Integrable (fun (w : ℝ) => g w * g (w + t)) MeasureTheory.MeasureSpace.volume := by exact?

-- RH.Plans.Companion.cosTransform_smul
example : ∀ (c : ℝ) (g : ℝ → ℝ) (τ : ℝ), RH.Thesis.cosTransform (c • g) τ = c * RH.Thesis.cosTransform g τ := by exact?

-- RH.Plans.Companion.autocorr_smul
example : ∀ (c : ℝ) (g : ℝ → ℝ) (t : ℝ), RH.Thesis.autocorr (c • g) t = c ^ 2 * RH.Thesis.autocorr g t := by exact?

-- RH.Plans.Companion.isWindow_hasCompactSupport
example : ∀ {x : ℝ} {g : ℝ → ℝ}, RH.Thesis.IsWindow x g → HasCompactSupport g := by exact?

-- RH.FoldOrbits.zeta_ne_zero_of_rh
example : RiemannHypothesis → ∀ {s : ℂ}, 0 ≤ s.re → s.re ≠ 1 / 2 → riemannZeta s ≠ 0 := by exact?

-- RH.FoldOrbits.eis_dirichlet
example : ∀ (m : ℕ) {w : ℂ}, ↑m + 1 < w.re → LSeries (fun (n : ℕ) => ↑((ArithmeticFunction.sigma m) n)) w = riemannZeta w * riemannZeta (w - ↑m) := by exact?

-- RH.Plans.Horn.Scattering.differentiableAt_Gammaℝ
example : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ Complex.Gammaℝ s := by exact?

-- RH.Plans.Horn.prime_sum_squares
example : ∀ (G : ℝ → ℝ), ∑' (n : ℕ), ArithmeticFunction.vonMangoldt n / ↑n * G (2 * Real.log ↑n) = ∑' (m : ℕ), (Set.range fun (n : ℕ) => n ^ 2).indicator (fun (m : ℕ) => ArithmeticFunction.vonMangoldt m / √↑m * G (Real.log ↑m)) m := by exact?

-- RH.Plans.Horn.Scattering.ne_one_one_add
example : ∀ {r : ℝ}, r ≠ 0 → 1 + 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.Horn.Scattering.re_one_sub
example : ∀ (r : ℝ), (1 - 2 * ↑r * Complex.I).re = 1 := by exact?

-- RH.Plans.Horn.Scattering.logDeriv_Gammaℝ
example : ∀ {s : ℂ}, 0 < s.re → logDeriv Complex.Gammaℝ s = -(1 / 2) * ↑(Real.log Real.pi) + 1 / 2 * (s / 2).digamma := by exact?

-- RH.Plans.HornWick.Wick.cosh_pole
example : Complex.cosh (↑Real.pi * (Complex.I / 2)) = 0 := by exact?

-- RH.Plans.HornWick.Cusp.edge_iff
example : ∀ {t d : ℝ}, 0 < d → (t ^ 2 / d = 4 ↔ |t| = 2 * √d) := by exact?

-- RH.Plans.HornWick.Shed.sealed_shed_no_odd
example : ∀ {p : ℕ} (B : RH.BrandtTower p) {v : Fin B.H}, (B.T p).mulVec (Pi.single v 1) = Pi.single v 1 → ∀ {u : Fin B.H → ℂ}, (B.T p).mulVec u = -u → u v = 0 := by exact?

-- RH.Plans.HornWick.Shed.sealed_photon_odd
example : ∀ {p : ℕ} (B : RH.BrandtTower p) {u : Fin B.H → ℂ}, (B.T p).mulVec u = -u → B.ip (RH.BrandtTower.photon B.H) u = 0 := by exact?

-- RH.LadderRing.qExpansion_discriminant_eq
example : UpperHalfPlane.qExpansion 1 ModularForm.discriminant = (1 / 1728) • (UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₄ ^ 3 - UpperHalfPlane.qExpansion 1 ⇑ModularForm.E₆ ^ 2) := by exact?

-- RH.LadderRing.levelOne_generated_aux
example : ∀ (n : ℕ), ∀ k ≤ ↑n, ∀ (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k), ∃ (P : MvPolynomial (Fin 2) ℂ), ∀ (z : UpperHalfPlane), f z = (MvPolynomial.eval ![RH.DLadder.thetaE8MF z, ModularForm.E₆ z]) P := by exact?

-- RH.Plans.RHCurves.nonres_13
example : ∀ (a : ZMod 13), a * a ≠ 2 := by exact?

-- RH.Plans.RHCurves.nonres_5
example : ∀ (a : ZMod 5), a * a ≠ 2 := by exact?

-- TestF.primeCos_eq_dirichletKernel
example : ∀ (lam y τ : ℝ), RH.Thesis.GoldenKernel.primeCos lam y τ = RH.BandHM.dirichletKernel y (τ / lam) := by exact?

-- TestB.orbitGram_of_kernel
example : ∀ {p : ℕ} (B : RH.BrandtTower p) (ℓ : ℕ), Nat.Prime ℓ → ℓ.Coprime p → 0 < B.H → ∀ (v : Fin B.H → ℂ) (m : ℕ), ∃ (hQ : (Matrix.of fun (j k : Fin m) => B.pen ℓ ((B.T (ℓ ^ ↑j)).mulVec v) ((B.T (ℓ ^ ↑k)).mulVec v)).IsHermitian), {i : Fin m | hQ.eigenvalues i < 0}.card ≤ 1 := by exact?

-- TestC.hq_decomp
example : ∀ (m n r s : ℤ), RH.DLadder.Four.hq m n r s = m • RH.DLadder.Four.hq 1 0 0 0 + n • RH.DLadder.Four.hq 0 1 0 0 + r • RH.DLadder.Four.hq 0 0 1 0 + s • RH.DLadder.Four.hq 0 0 0 1 := by exact?

-- TestF.combEnergy_eq
example : ∀ (x : ℝ) (g : ℝ → ℝ), RH.Thesis.LevyEnergy.combEnergy x g = (2 * RH.Thesis.LevyEnergy.combMass x * ∫ (w : ℝ), g w ^ 2) - 2 * RH.Thesis.GoldenKernel.combAt 1 x g := by exact?

-- TestH.pfp_of_specZ
example : ∀ (C : RH.HodgeRealisation.SpecZCohomology), RH.Thesis.PhotonFree.PhotonFreePositivity := by exact?

-- RH.Paths.Scattering.Λ_ne_zero_of_one_le_re
example : ∀ {s : ℂ}, 1 ≤ s.re → completedRiemannZeta s ≠ 0 := by exact?

-- RH.Paths.Scattering.casimir_one_sub
example : ∀ (s : ℂ), RH.Thesis.GraphCasimir.casimir (1 - s) = RH.Thesis.GraphCasimir.casimir s := by exact?

-- RH.Paths.Scattering.cpow_succ_sq_neg
example : ∀ (s : ℂ) (k : ℕ), ↑((↑k + 1) ^ 2) ^ (-s) = 1 / (↑k + 1) ^ (2 * s) := by exact?

-- RH.Paths.Scattering.integral_inv_sq_add_sq_cpow
example : ∀ {s : ℂ}, 1 / 2 < s.re → ∀ {y : ℝ}, 0 < y → ∫ (x : ℝ), ↑(x ^ 2 + y ^ 2) ^ (-s) = ↑Real.pi ^ (1 / 2) * Complex.Gamma (s - 1 / 2) / Complex.Gamma s * ↑y ^ (1 - 2 * s) := by exact?

-- RH.Paths.Scattering.archimedean_floor
example : ∀ (τ : ℝ), ↑(τ ^ 2 + 1 / 4) = RH.Thesis.GraphCasimir.casimir (1 / 2 + ↑τ * Complex.I) := by exact?

-- RH.Paths.Scattering.hasSum_zeta_succ
example : ∀ {w : ℂ}, 1 < w.re → HasSum (fun (k : ℕ) => 1 / (↑k + 1) ^ w) (riemannZeta w) := by exact?

-- RH.Paths.Scattering.casimir_half
example : ∀ (ρ : ℂ), RH.Thesis.GraphCasimir.casimir (ρ / 2) = (RH.Thesis.GraphCasimir.casimir ρ + ρ) / 4 := by exact?

-- RH.Paths.Scattering.Λ_ne_zero_of_re_nonpos
example : ∀ {s : ℂ}, s.re ≤ 0 → completedRiemannZeta s ≠ 0 := by exact?

-- RH.Plans.SheetSwap.GD.sub_beta_ne
example : ∀ {c : ℝ}, 1 ≤ c → c - -(Real.goldenRatio / 2) ≠ 0 := by exact?

-- RH.Plans.SheetSwap.GD.D_pos
example : ∀ {c : ℝ}, 1 ≤ c → 0 < c ^ 2 + c / 2 - 1 / 4 := by exact?

-- RH.Plans.SheetSwap.brandt167_gold2
example : RH.Thesis.GoldenFive.brandt167.mulVec RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold1 - RH.Thesis.GoldenFive.gold2 := by exact?

-- RH.Plans.SheetSwap.sqrt5_mul
example : √5 * √5 = 5 := by exact?

-- RH.Plans.SheetSwap.GD.cos_four_pi_div_five_phi
example : Real.cos (4 * Real.pi / 5) = -(Real.goldenRatio / 2) := by exact?

-- RH.Plans.SheetSwap.sl2_CH
example : ∀ {F : Type u_1} [inst : Field F] (A : Matrix (Fin 2) (Fin 2) F), A.det = 1 → A * A = A.trace • A - 1 := by exact?

-- RH.Plans.SheetSwap.GD.cos_two_pi_div_five
example : Real.cos (2 * Real.pi / 5) = (√5 - 1) / 4 := by exact?

-- RH.Plans.SheetSwap.sl2_order5_aux
example : ∀ {F : Type u_1} [inst : Field F] (A : Matrix (Fin 2) (Fin 2) F), A.det = 1 → A ^ 5 = 1 → A + A ^ 4 = A.trace • 1 := by exact?

-- RH.Plans.SheetSwap.brandt167_gold1
example : RH.Thesis.GoldenFive.brandt167.mulVec RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold2 := by exact?

-- RH.Plans.SheetSwap.GD.cos_two_pi_div_five_phi
example : Real.cos (2 * Real.pi / 5) = Real.goldenRatio⁻¹ / 2 := by exact?

-- RH.Plans.StepanovChase.adams_collapse_mod_p
example : ∀ (p n b : ℕ) [hp : Fact (Nat.Prime p)], 0 < b → b < p ^ n → Polynomial.map (Int.castRingHom (ZMod p)) ((Polynomial.hasseDeriv b) (Polynomial.X ^ p ^ n)) = 0 := by exact?

-- RH.Plans.StepanovChase.adams_lifts_frobenius
example : ∀ (p : ℕ) [inst : Fact (Nat.Prime p)] (f : Polynomial ℤ), Polynomial.map (Int.castRingHom (ZMod p)) ((Polynomial.expand ℤ p) f) = Polynomial.map (Int.castRingHom (ZMod p)) f ^ p := by exact?

-- RH.Plans.TriangleFamily.riemann_lebesgue_cos
example : ∀ {h : ℝ → ℝ}, ContinuousOn h (Set.Icc 0 Real.pi) → Filter.Tendsto (fun (M : ℕ) => ∫ (p : ℝ) in 0..Real.pi, h p * Real.cos (2 * ↑M * p)) Filter.atTop (nhds 0) := by exact?

-- RH.Plans.TriangleFamily.sinc_pos_of_mem
example : ∀ {q : ℝ}, 0 ≤ q → q ≤ Real.pi / 2 → 0 < Real.sinc q := by exact?

-- RH.Plans.TriangleFamily.icosahedral_euler
example : 60 * (1 / 2 + 1 / 3 + 1 / 5 - 1) = 2 := by exact?

-- RH.Plans.TriangleFamily.sum_Ioo_eq_range
example : ∀ {M : Type u_1} [inst : AddCommMonoid M] (f : ℕ → M) (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.Ioo 0 n, f k = ∑ i ∈ Finset.range (n - 1), f (i + 1) := by exact?

-- RH.Plans.TriangleFamily.continuous_dslope_sinh
example : Continuous (dslope Real.sinh 0) := by exact?

-- RH.Plans.TriangleFamily.Scattering.differentiableAt_Gammaℝ
example : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ Complex.Gammaℝ s := by exact?

-- RH.Plans.TriangleFamily.Scattering.ne_one_one_sub
example : ∀ {r : ℝ}, r ≠ 0 → 1 - 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.TriangleFamily.sin_sq_sub_sin_sq'
example : ∀ (A B : ℝ), Real.sin A ^ 2 - Real.sin B ^ 2 = Real.sin (A + B) * Real.sin (A - B) := by exact?

-- RH.Plans.TriangleFamily.Scattering.re_one_add
example : ∀ (r : ℝ), (1 + 2 * ↑r * Complex.I).re = 1 := by exact?

-- RH.Plans.TriangleFamily.defect_term_le
example : ∀ {x q : ℝ}, 0 ≤ x → 0 < q → q < Real.pi → Real.sinh (x * q) * Real.sinh (x * (Real.pi - q)) / (Real.sin q * Real.cosh (Real.pi * x)) ≤ Real.pi * x / 2 := by exact?

-- RH.Plans.TriangleFamily.Scattering.ne_zero_two_mul
example : ∀ {r : ℝ}, r ≠ 0 → 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.TriangleFamily.Scattering.ne_zero_one_add
example : ∀ {r : ℝ}, r ≠ 0 → 1 + 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.re_one_sub
example : ∀ (r : ℝ), (1 - 2 * ↑r * Complex.I).re = 1 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.ne_one_one_sub
example : ∀ {r : ℝ}, r ≠ 0 → 1 - 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.re_one_add
example : ∀ (r : ℝ), (1 + 2 * ↑r * Complex.I).re = 1 := by exact?

-- RH.Plans.TriangleGeometric.sum_Ioo_eq_range
example : ∀ {M : Type u_1} [inst : AddCommMonoid M] (f : ℕ → M) (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.Ioo 0 n, f k = ∑ i ∈ Finset.range (n - 1), f (i + 1) := by exact?

-- RH.Plans.TriangleGeometric.csc_mean_limit
example : Filter.Tendsto (fun (n : ℕ) => 1 / (2 * ↑n) * ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (Real.pi * ↑k / ↑n) - Real.log ↑n / Real.pi) Filter.atTop (nhds ((Real.eulerMascheroniConstant + Real.log 2 - Real.log Real.pi) / Real.pi)) := by exact?

-- RH.Plans.TriangleGeometric.defect_summand
example : ∀ (r q : ℝ), 0 < q → q < Real.pi → 0 ≤ Real.sinh (r * q) * Real.sinh (r * (Real.pi - q)) / Real.sin q / Real.cosh (Real.pi * r) ∧ Real.sinh (r * q) * Real.sinh (r * (Real.pi - q)) / Real.sin q / Real.cosh (Real.pi * r) ≤ Real.pi * |r| / 2 := by exact?

-- RH.Plans.TriangleGeometric.E_eq
example : ∀ (r p : ℝ), Real.sinh (r * p) * Real.sinh (r * (Real.pi - p)) = (Real.cosh (Real.pi * r) - Real.cosh (r * (Real.pi - 2 * p))) / 2 := by exact?

-- RH.Plans.TriangleGeometric.cot_sub_inv_bound
example : ∀ {x : ℝ}, 0 < x → x ≤ 1 → |Real.cos x / Real.sin x - 1 / x| ≤ 2 * x / 3 := by exact?

-- RH.Plans.TriangleGeometric.sinc_pos_of_mem
example : ∀ {q : ℝ}, 0 ≤ q → q ≤ Real.pi / 2 → 0 < Real.sinc q := by exact?

-- RH.Plans.TriangleGeometric.min_le_half_pi_sin
example : ∀ {q : ℝ}, 0 ≤ q → q ≤ Real.pi → Min.min q (Real.pi - q) ≤ Real.pi / 2 * Real.sin q := by exact?

-- RH.Plans.TriangleGeometric.csc_sum_eq
example : ∀ (n : ℕ), ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (Real.pi * ↑k / ↑n) = ∑ k ∈ Finset.Ioo 0 n, Real.cos (Real.pi * ↑k / (2 * ↑n)) / Real.sin (Real.pi * ↑k / (2 * ↑n)) := by exact?

-- continuous_dslope_sinh
example : Continuous (dslope Real.sinh 0) := by exact?

-- csc_sum_eq
example : ∀ (n : ℕ), ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (Real.pi * ↑k / ↑n) = ∑ k ∈ Finset.Ioo 0 n, Real.cos (Real.pi * ↑k / (2 * ↑n)) / Real.sin (Real.pi * ↑k / (2 * ↑n)) := by exact?

-- E_eq
example : ∀ (r p : ℝ), Real.sinh (r * p) * Real.sinh (r * (Real.pi - p)) = (Real.cosh (Real.pi * r) - Real.cosh (r * (Real.pi - 2 * p))) / 2 := by exact?

-- cot_sum_zero
example : ∀ (n : ℕ), ∑ k ∈ Finset.Ioo 0 n, Real.cos (Real.pi * ↑k / ↑n) / Real.sin (Real.pi * ↑k / ↑n) = 0 := by exact?

-- cos_half_plus
example : ∀ (a x : ℝ), Complex.cos ((↑a + ↑x * Complex.I) / 2) = ↑(Real.cos (a / 2) * Real.cosh (x / 2)) - ↑(Real.sin (a / 2) * Real.sinh (x / 2)) * Complex.I := by exact?

-- digamma_re_series
example : ∀ (r : ℝ), HasSum (fun (j : ℕ) => r ^ 2 / ((↑j + 1 / 2) * ((↑j + 1 / 2) ^ 2 + r ^ 2))) ((1 / 2 + ↑r * Complex.I).digamma.re + 2 * Real.log 2 + Real.eulerMascheroniConstant) := by exact?

-- cos_half_sum
example : ∀ (a x : ℝ), Complex.cos ((↑a + ↑x * Complex.I) / 2) + Complex.cos ((↑a - ↑x * Complex.I) / 2) = ↑(2 * Real.cos (a / 2) * Real.cosh (x / 2)) := by exact?

-- riemann_sum_tendsto
example : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 1) → Filter.Tendsto (fun (n : ℕ) => 1 / ↑n * ∑ k ∈ Finset.range n, φ ((↑k + 1) / ↑n)) Filter.atTop (nhds (∫ (x : ℝ) in 0..1, φ x)) := by exact?
