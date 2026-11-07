import Mathlib
import Theorems
import Vendor
import Definitions
set_option maxHeartbeats 200000
set_option autoImplicit false
universe u_1 u_2 u_3 u_4 u

-- RH.AttackCurves.closed_iff_trace_bound
example : ∀ {ι : Type u_1} [inst : Fintype ι] (α : ι → ℂ) (σ : ι → ι) (q : ℝ), 0 < q → (∀ (i : ι), α (σ i) * α i = ↑q) → ((∀ (i : ι), ‖α i‖ = √q) ↔ ∃ (C : ℝ), ∀ (n : ℕ), 1 ≤ n → ‖∑ i : ι, α i ^ n‖ ≤ C * √q ^ n) := by exact?

-- RH.AttackCurves.re_div_one_sub_gt
example : ∀ {w : ℂ}, ‖w‖ < 1 → -(1 / 2) < (w / (1 - w)).re := by exact?

-- RH.AttackCurves.trace_bound_of_closed
example : ∀ {ι : Type u_1} [inst : Fintype ι] (α : ι → ℂ) (q : ℝ), (∀ (i : ι), ‖α i‖ = √q) → ∀ (n : ℕ), ‖∑ i : ι, α i ^ n‖ ≤ ↑(Fintype.card ι) * √q ^ n := by exact?

-- RH.Plans.Companion.primeComb_smul
example : ∀ (x c : ℝ) (g : ℝ → ℝ), RH.Thesis.primeComb x (c • g) = c ^ 2 * RH.Thesis.primeComb x g := by exact?

-- RH.Plans.Companion.isWindow_smul
example : ∀ (c : ℝ) {y : ℝ} {g : ℝ → ℝ}, RH.Thesis.IsWindow y g → RH.Thesis.IsWindow y (c • g) := by exact?

-- RH.Plans.Companion.sqrt_pow_eq
example : ∀ (x : ℝ), 0 ≤ x → ∀ (k : ℕ), √(x ^ k) = √x ^ k := by exact?

-- RH.Plans.Companion.comb_aux
example : ∀ (c A : ℝ) {n : ℝ}, 0 < n → c / √n * A = c / (2 * n) * (2 * √n * A) := by exact?

-- RH.Plans.Companion.integral_mul_shift_neg
example : ∀ {g : ℝ → ℝ} (t : ℝ), ∫ (w : ℝ), g w * g (w - t) = RH.Thesis.autocorr g t := by exact?

-- RH.Plans.Companion.isWindow_sub
example : ∀ {y : ℝ} {a b : ℝ → ℝ}, RH.Thesis.IsWindow y a → RH.Thesis.IsWindow y b → RH.Thesis.IsWindow y (a - b) := by exact?

-- RH.FoldOrbits.zeta_ne_zero_of_re_nonpos
example : ∀ {s : ℂ}, s.re ≤ 0 → (¬∃ (n : ℕ), s = -2 * (↑n + 1)) → riemannZeta s ≠ 0 := by exact?

-- RH.FoldOrbits.discriminant_funcEq
example : ∀ (s : ℂ), ModularForm.Λ (Mathlib.Meta.NormNum.isNat_lt_true (Mathlib.Meta.NormNum.isNat_ofNat ℤ (Eq.refl 0)) (Mathlib.Meta.NormNum.isNat_ofNat ℤ (Eq.refl 12)) (Eq.refl Bool.false)) CuspForm.discriminant (12 - s) = ModularForm.Λ (Mathlib.Meta.NormNum.isNat_lt_true (Mathlib.Meta.NormNum.isNat_ofNat ℤ (Eq.refl 0)) (Mathlib.Meta.NormNum.isNat_ofNat ℤ (Eq.refl 12)) (Eq.refl Bool.false)) CuspForm.discriminant s := by exact?

-- RH.Plans.Horn.Scattering.ne_zero_one_sub
example : ∀ {r : ℝ}, r ≠ 0 → 1 - 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.Horn.Scattering.ne_zero_two_mul
example : ∀ {r : ℝ}, r ≠ 0 → 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.Horn.vonMangoldt_sq_weight
example : ∀ (n : ℕ), ArithmeticFunction.vonMangoldt (n ^ 2) / √↑(n ^ 2) = ArithmeticFunction.vonMangoldt n / ↑n := by exact?

-- RH.Plans.Horn.Scattering.ne_one_two_mul
example : ∀ {r : ℝ}, r ≠ 0 → 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.HornWick.Arch.digamma_conj
example : ∀ (z : ℂ), ((starRingEnd ℂ) z).digamma = (starRingEnd ℂ) z.digamma := by exact?

-- RH.Plans.HornWick.Ladder.golden_s
example : ∀ {R : Type u_1} [inst : CommRing R] {G : R}, G ^ 2 + G - 1 = 0 → (G ^ 2) ^ 2 - 3 * G ^ 2 + 1 = 0 := by exact?

-- RH.Plans.HornWick.Arch.digamma_reflect
example : ∀ (z : ℂ), 0 < z.re → z.re < 1 → z.digamma - (1 - z).digamma = -(↑Real.pi * Complex.cos (↑Real.pi * z) / Complex.sin (↑Real.pi * z)) := by exact?

-- RH.Plans.HornWick.Ladder.golden_factor
example : ∀ (s : ℝ), s ^ 2 - 3 * s + 1 = (s - Real.goldenRatio ^ 2) * (s - Real.goldenConj ^ 2) := by exact?

-- RH.Plans.HornWick.Arch.digamma_dup
example : ∀ (s : ℂ), 0 < s.re → s.digamma + (s + 1 / 2).digamma = 2 * (2 * s).digamma - 2 * Complex.log 2 := by exact?

-- RH.LadderRing.discriminant_eq_thetaE8_cube_sub_E6_sq
example : ∀ (z : UpperHalfPlane), ModularForm.discriminant z = (RH.DLadder.thetaE8MF z ^ 3 - ModularForm.E₆ z ^ 2) / 1728 := by exact?

-- RH.LadderRing.levelOne_generated
example : ∀ (k : ℤ) (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k), ∃ (P : MvPolynomial (Fin 2) ℂ), ∀ (z : UpperHalfPlane), f z = (MvPolynomial.eval ![RH.DLadder.thetaE8MF z, ModularForm.E₆ z]) P := by exact?

-- RH.Plans.RHCurves.nonres_3
example : ∀ (a : ZMod 3), a * a ≠ 2 := by exact?

-- RH.Plans.RHCurves.nonres_11
example : ∀ (a : ZMod 11), a * a ≠ 2 := by exact?

-- TestC.nrd_eq_normSq
example : ∀ (q : Quaternion ℚ), QuaternionAlgebra.nrd q = Quaternion.normSq q := by exact?

-- TestA.rh_of_eichlerGram_even
example : ∀ {p : ℕ} (B : RH.BrandtTower p), (∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → RH.WeilParity.ArchIntegrable (RH.WeilParity.conv g g)) → ∀ (ve : (ℝ → ℝ) → Fin B.H → ℂ), (∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → (∀ (u : ℝ), g (-u) = g u) → RH.WeilParity.weil (RH.WeilParity.conv g g) = (B.ip (ve g) (ve g)).re) → RiemannHypothesis := by exact?

-- TestD.heckeW_photonFree
example : ∀ {x : ℝ} {g : ℝ → ℝ} (p : ℕ), 0 < p → RH.Thesis.IsWindow x g → RH.Thesis.poleMoment g = 0 → RH.Thesis.poleMoment (RH.NaturalHodge.heckeW p g) = 0 := by exact?

-- TestA.hpf_of_hGe
example : ∀ {p : ℕ} (B : RH.BrandtTower p) (ve : (ℝ → ℝ) → Fin B.H → ℂ), (∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → (∀ (u : ℝ), g (-u) = g u) → RH.WeilParity.weil (RH.WeilParity.conv g g) = (B.ip (ve g) (ve g)).re) → ∀ (g : ℝ → ℝ), RH.WeilParity.IsTest g → (∀ (u : ℝ), g (-u) = g u) → RH.Thesis.poleMoment g = 0 → 0 ≤ RH.WeilParity.weil (RH.WeilParity.conv g g) := by exact?

-- TestE.hmat_of_widenCore
example : ∀ {n : ℕ} (φ : ℕ → ℝ → ℝ), (∀ (k : ℕ), RH.Thesis.IsWindow (↑n + 1) (φ k)) → RH.ConnectWeil.WidenCore n → ∀ (N : ℕ), RH.ConnectWeil.PFMat ↑n fun (i : Fin N) => φ ↑i := by exact?

-- RH.Paths.Scattering.casimir_im'
example : ∀ (s : ℂ), (RH.Thesis.GraphCasimir.casimir s).im = s.im * (1 - 2 * s.re) := by exact?

-- RH.Paths.Scattering.deriv_ofReal_cpow_eventually
example : ∀ (s : ℂ) {y : ℝ}, 0 < y → (deriv fun (t : ℝ) => ↑t ^ s) =ᶠ[nhds y] fun (t : ℝ) => s * ↑t ^ (s - 1) := by exact?

-- RH.Paths.Scattering.zeta_zero_strip
example : ∀ {ρ : ℂ}, riemannZeta ρ = 0 → (¬∃ (n : ℕ), ρ = -2 * (↑n + 1)) → ρ ≠ 1 → 0 < ρ.re ∧ ρ.re < 1 := by exact?

-- RH.Paths.Scattering.hasSum_row_unfold
example : ∀ {F : ℝ → ℂ}, MeasureTheory.Integrable F MeasureTheory.MeasureSpace.volume → ∀ {m : ℕ}, 0 < m → HasSum (fun (n : ℤ) => ∫ (x : ℝ) in 0..1, F (↑m * x + ↑n)) (∫ (u : ℝ), F u) := by exact?

-- RH.Paths.Scattering.integrable_inv_sq_add_sq_cpow
example : ∀ {s : ℂ}, 1 / 2 < s.re → ∀ {c : ℝ}, 0 < c → MeasureTheory.Integrable (fun (x : ℝ) => ↑(x ^ 2 + c ^ 2) ^ (-s)) MeasureTheory.MeasureSpace.volume := by exact?

-- RH.Paths.Scattering.Λ_two_mul_eventually_ne
example : ∀ (s : ℂ), 2 * s ≠ 0 → 2 * s ≠ 1 → ∀ᶠ (z : ℂ) in nhdsWithin s {s}ᶜ, completedRiemannZeta (2 * z) ≠ 0 := by exact?

-- RH.Paths.Scattering.rh_iff_zeta_two_mul
example : RiemannHypothesis ↔ ∀ (s : ℂ), 0 < s.re → s.re < 1 / 2 → riemannZeta (2 * s) = 0 → s.re = 1 / 4 := by exact?

-- RH.Paths.Scattering.zeta_eq_zero_iff_Λ
example : ∀ {s : ℂ}, 0 < s.re → (riemannZeta s = 0 ↔ completedRiemannZeta s = 0) := by exact?

-- RH.Plans.SheetSwap.sl2_pow_five
example : ∀ {F : Type u_1} [inst : Field F] (A : Matrix (Fin 2) (Fin 2) F), A.det = 1 → A.trace ^ 2 + A.trace - 1 = 0 → A ^ 5 = 1 := by exact?

-- RH.Plans.SheetSwap.instFactForallNeRatHPowOfNatHAddHMul_scan
example : Fact (∀ (r : ℚ), r ^ 2 ≠ 5 + 0 * r) := by exact?

-- RH.Plans.SheetSwap.W_gold2
example : RH.Thesis.FLT167.frobMat.mulVec RH.Thesis.GoldenFive.gold2 = -RH.Thesis.GoldenFive.gold2 := by exact?

-- RH.Plans.SheetSwap.W_comm_B
example : RH.Thesis.FLT167.frobMat * RH.Thesis.GoldenFive.brandt167 = RH.Thesis.GoldenFive.brandt167 * RH.Thesis.FLT167.frobMat := by exact?

-- RH.Plans.SheetSwap.GD.harmonic_golden_pair
example : ∀ {c : ℝ}, 1 ≤ c → 1 / (c - Real.goldenRatio⁻¹ / 2) = (c + 1 / 4) / (c ^ 2 + c / 2 - 1 / 4) + 1 / (4 * (c ^ 2 + c / 2 - 1 / 4)) * √5 ∧ 1 / (c - -(Real.goldenRatio / 2)) = (c + 1 / 4) / (c ^ 2 + c / 2 - 1 / 4) - 1 / (4 * (c ^ 2 + c / 2 - 1 / 4)) * √5 := by exact?

-- RH.Plans.SheetSwap.W_gold1
example : RH.Thesis.FLT167.frobMat.mulVec RH.Thesis.GoldenFive.gold1 = -RH.Thesis.GoldenFive.gold1 := by exact?

-- RH.Plans.SheetSwap.lin_mul
example : ∀ {K : Type u_1} {A : Type u_2} [inst : Field K] [inst_1 : Ring A] [inst_2 : Algebra K A] (X : A), X * X = 1 - X → ∀ (a b c d : K), (a • 1 + b • X) * (c • 1 + d • X) = (a * c + b * d) • 1 + (a * d + b * c - b * d) • X := by exact?

-- RH.Plans.SheetSwap.GD.phi_inv_eq
example : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 := by exact?

-- RH.Plans.SheetSwap.brandt167_eq
example : RH.Thesis.GoldenFive.brandt167 = RH.Thesis.Ramanujan167.brandt167 := by exact?

-- RH.Plans.SheetSwap.no_sqrt5
example : ∀ (r : ℚ), r ^ 2 ≠ 5 + 0 * r := by exact?

-- RH.Plans.StepanovChase.adams_comp
example : ∀ (m n : ℕ) (f : Polynomial ℤ), (Polynomial.expand ℤ m) ((Polynomial.expand ℤ n) f) = (Polynomial.expand ℤ (m * n)) f := by exact?

-- RH.Plans.StepanovChase.hasseDeriv_X_pow_ne_zero_charZero
example : ∀ {F : Type u_1} [inst : Field F] [CharZero F] {q b : ℕ}, b ≤ q → (Polynomial.hasseDeriv b) (Polynomial.X ^ q) ≠ 0 := by exact?

-- RH.Plans.TriangleFamily.min_le_half_pi_sin
example : ∀ {q : ℝ}, 0 ≤ q → q ≤ Real.pi → Min.min q (Real.pi - q) ≤ Real.pi / 2 * Real.sin q := by exact?

-- RH.Plans.TriangleFamily.dslope_sinh_mul
example : ∀ (x : ℝ), dslope Real.sinh 0 x * x = Real.sinh x := by exact?

-- RH.Plans.TriangleFamily.bring_euler
example : 120 * (1 - 1 / 2 - 1 / 4 - 1 / 5) = 2 * 4 - 2 := by exact?

-- RH.Plans.TriangleFamily.Scattering.ne_one_two_mul
example : ∀ {r : ℝ}, r ≠ 0 → 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.TriangleFamily.csc_mean_limit
example : Filter.Tendsto (fun (n : ℕ) => 1 / (2 * ↑n) * ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (Real.pi * ↑k / ↑n) - Real.log ↑n / Real.pi) Filter.atTop (nhds ((Real.eulerMascheroniConstant + Real.log 2 - Real.log Real.pi) / Real.pi)) := by exact?

-- RH.Plans.TriangleFamily.defect_summand
example : ∀ (r q : ℝ), 0 < q → q < Real.pi → 0 ≤ Real.sinh (r * q) * Real.sinh (r * (Real.pi - q)) / Real.sin q / Real.cosh (Real.pi * r) ∧ Real.sinh (r * q) * Real.sinh (r * (Real.pi - q)) / Real.sin q / Real.cosh (Real.pi * r) ≤ Real.pi * |r| / 2 := by exact?

-- RH.Plans.TriangleFamily.dirichlet_sin
example : ∀ (p : ℝ) (M : ℕ), Real.sin p * ∑ j ∈ Finset.range M, Real.sin (↑(2 * j + 1) * p) = Real.sin (↑M * p) ^ 2 := by exact?

-- RH.Plans.TriangleFamily.sinh_le_mul_cosh'
example : ∀ {a : ℝ}, 0 ≤ a → Real.sinh a ≤ a * Real.cosh a := by exact?

-- RH.Plans.TriangleFamily.E_eq
example : ∀ (r p : ℝ), Real.sinh (r * p) * Real.sinh (r * (Real.pi - p)) = (Real.cosh (Real.pi * r) - Real.cosh (r * (Real.pi - 2 * p))) / 2 := by exact?

-- RH.Plans.TriangleFamily.cot_sub_inv_bound
example : ∀ {x : ℝ}, 0 < x → x ≤ 1 → |Real.cos x / Real.sin x - 1 / x| ≤ 2 * x / 3 := by exact?

-- RH.Plans.TriangleFamily.digamma_re_series
example : ∀ (r : ℝ), HasSum (fun (j : ℕ) => r ^ 2 / ((↑j + 1 / 2) * ((↑j + 1 / 2) ^ 2 + r ^ 2))) ((1 / 2 + ↑r * Complex.I).digamma.re + 2 * Real.log 2 + Real.eulerMascheroniConstant) := by exact?

-- RH.Plans.TriangleGeometric.Scattering.ne_zero_one_add
example : ∀ {r : ℝ}, r ≠ 0 → 1 + 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.ne_one_two_mul
example : ∀ {r : ℝ}, r ≠ 0 → 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.ne_zero_one_sub
example : ∀ {r : ℝ}, r ≠ 0 → 1 - 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.ne_zero_two_mul
example : ∀ {r : ℝ}, r ≠ 0 → 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.TriangleGeometric.sinh_le_mul_cosh'
example : ∀ {a : ℝ}, 0 ≤ a → Real.sinh a ≤ a * Real.cosh a := by exact?

-- RH.Plans.TriangleGeometric.continuous_dslope_sinh
example : Continuous (dslope Real.sinh 0) := by exact?

-- RH.Plans.TriangleGeometric.sin_sq_sub_sin_sq'
example : ∀ (A B : ℝ), Real.sin A ^ 2 - Real.sin B ^ 2 = Real.sin (A + B) * Real.sin (A - B) := by exact?

-- RH.Plans.TriangleGeometric.mem_integerComplement_of_im_ne
example : ∀ {z : ℂ}, z.im ≠ 0 → z ∈ Complex.integerComplement := by exact?

-- RH.Plans.TriangleGeometric.digamma_re_series
example : ∀ (r : ℝ), HasSum (fun (j : ℕ) => r ^ 2 / ((↑j + 1 / 2) * ((↑j + 1 / 2) ^ 2 + r ^ 2))) ((1 / 2 + ↑r * Complex.I).digamma.re + 2 * Real.log 2 + Real.eulerMascheroniConstant) := by exact?

-- RH.Plans.TriangleGeometric.dslope_sinh_mul
example : ∀ (x : ℝ), dslope Real.sinh 0 x * x = Real.sinh x := by exact?

-- RH.Plans.TriangleGeometric.riemann_lebesgue_cos
example : ∀ {h : ℝ → ℝ}, ContinuousOn h (Set.Icc 0 Real.pi) → Filter.Tendsto (fun (M : ℕ) => ∫ (p : ℝ) in 0..Real.pi, h p * Real.cos (2 * ↑M * p)) Filter.atTop (nhds 0) := by exact?

-- cos_half_minus
example : ∀ (a x : ℝ), Complex.cos ((↑a - ↑x * Complex.I) / 2) = ↑(Real.cos (a / 2) * Real.cosh (x / 2)) + ↑(Real.sin (a / 2) * Real.sinh (x / 2)) * Complex.I := by exact?

-- ellipticKernel_fourier
example : ∀ (a x : ℝ), |a| < Real.pi → MeasureTheory.Integrable (fun (r : ℝ) => Real.cosh (a * r) / Real.cosh (Real.pi * r) * Real.cos (x * r)) MeasureTheory.MeasureSpace.volume ∧ ∫ (r : ℝ), Real.cosh (a * r) / Real.cosh (Real.pi * r) * Real.cos (x * r) = 2 * Real.cos (a / 2) * Real.cosh (x / 2) / (Real.cosh x + Real.cos a) := by exact?

-- cos_half_prod
example : ∀ (a x : ℝ), Complex.cos ((↑a + ↑x * Complex.I) / 2) * Complex.cos ((↑a - ↑x * Complex.I) / 2) = ↑((Real.cosh x + Real.cos a) / 2) := by exact?

-- cosh_sub_cos_eq
example : ∀ (x φ : ℝ), Real.cosh x - Real.cos φ = 2 * ‖Complex.sinh ((↑x + ↑φ * Complex.I) / 2)‖ ^ 2 := by exact?

-- re_inv_ofReal_add
example : ∀ (a r : ℝ), (1 / (↑a + ↑r * Complex.I)).re = a / (a ^ 2 + r ^ 2) := by exact?

-- sinc_pos_of_mem
example : ∀ {q : ℝ}, 0 ≤ q → q ≤ Real.pi / 2 → 0 < Real.sinc q := by exact?

-- integral_E_sin_odd
example : ∀ (r : ℝ) (n : ℕ), Odd n → ∫ (p : ℝ) in 0..Real.pi, Real.sinh (r * p) * Real.sinh (r * (Real.pi - p)) * Real.sin (↑n * p) = 4 * r ^ 2 * Real.cosh (Real.pi * r) / (↑n * (↑n ^ 2 + 4 * r ^ 2)) := by exact?

-- integrable_of_ofReal
example : ∀ (h : ℝ → ℝ), MeasureTheory.Integrable (fun (r : ℝ) => ↑(h r)) MeasureTheory.MeasureSpace.volume → MeasureTheory.Integrable h MeasureTheory.MeasureSpace.volume := by exact?
