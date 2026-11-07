import Mathlib
import Theorems
import Vendor
import Definitions
set_option maxHeartbeats 200000
set_option autoImplicit false
universe u_1 u_2 u_3 u_4 u

-- RH.AttackCurves.power_sum_vanishes_roots_of_unity
example : ∀ {K : ℕ}, 2 ≤ K → ∀ {n : ℕ}, 0 < n → n < K → ∀ (R : ℂ), ∑ j ∈ Finset.range K, (R * Complex.exp (2 * ↑Real.pi * Complex.I / ↑K) ^ j) ^ n = 0 := by exact?

-- RH.AttackCurves.rankin_closure
example : ∀ {ι : Type u_1} [inst : Fintype ι] (α : ι → ℂ) (M C : ℝ), 0 < M → (∀ (n : ℕ), 1 ≤ n → ‖∑ i : ι, α i ^ n‖ ≤ C * M ^ n) → ∀ (i : ι), ‖α i‖ ≤ M := by exact?

-- RH.AttackCurves.eis_even_form
example : ∀ (m : ℕ), 1 ≤ m → ∀ (u : ℂ), (∀ (n : ℕ), 2 * ↑m - u ≠ -↑n) → 2 * ↑m - u ≠ 1 → (2 * ↑Real.pi) ^ (-(2 * ↑m + u)) * Complex.Gamma (2 * ↑m + u) * riemannZeta (2 * ↑m + u) * riemannZeta (1 - (2 * ↑m - u)) = 2 * (-1) ^ m * ((2 * ↑Real.pi) ^ (4 * m))⁻¹ * Complex.cos (↑Real.pi * u / 2) * Complex.Gamma (2 * ↑m + u) * Complex.Gamma (2 * ↑m - u) * riemannZeta (2 * ↑m + u) * riemannZeta (2 * ↑m - u) := by exact?

-- RH.Plans.Companion.weilForm_smul
example : ∀ (x c : ℝ) (g : ℝ → ℝ), RH.Thesis.weilForm x (c • g) = c ^ 2 * RH.Thesis.weilForm x g := by exact?

-- RH.Plans.Companion.poleMoment_smul
example : ∀ (c : ℝ) (g : ℝ → ℝ), RH.Thesis.poleMoment (c • g) = c * RH.Thesis.poleMoment g := by exact?

-- RH.Plans.Companion.poleMoment_sub
example : ∀ {y : ℝ} {a b : ℝ → ℝ}, RH.Thesis.IsWindow y a → RH.Thesis.IsWindow y b → RH.Thesis.poleMoment (a - b) = RH.Thesis.poleMoment a - RH.Thesis.poleMoment b := by exact?

-- RH.Plans.Companion.isWindow_zero
example : ∀ (y : ℝ), RH.Thesis.IsWindow y 0 := by exact?

-- RH.Plans.Companion.isWindow_continuous
example : ∀ {x : ℝ} {g : ℝ → ℝ}, RH.Thesis.IsWindow x g → Continuous g := by exact?

-- RH.FoldOrbits.levelOne_funcEq
example : ∀ {k : ℤ} (hk : 0 < k) (f : CuspForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k) (s : ℂ), ModularForm.Λ hk f (↑k - s) = Complex.I ^ k * ModularForm.Λ hk f s := by exact?

-- RH.FoldOrbits.term_pow_eq
example : ∀ (m : ℕ) (w : ℂ), LSeries.term (fun (n : ℕ) => ↑((ArithmeticFunction.pow m) n)) w = LSeries.term (fun (n : ℕ) => ↑(ArithmeticFunction.zeta n)) (w - ↑m) := by exact?

-- RH.FoldOrbits.levelOne_L_zero_iff
example : ∀ {k : ℤ} (hk : 0 < k) (f : CuspForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k) {s : ℂ}, 0 < s.re → (ModularForm.L hk f s = 0 ↔ ModularForm.Λ hk f s = 0) := by exact?

-- RH.Plans.Horn.Scattering.ne_zero_one_add
example : ∀ {r : ℝ}, r ≠ 0 → 1 + 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.Horn.Scattering.re_one_add
example : ∀ (r : ℝ), (1 + 2 * ↑r * Complex.I).re = 1 := by exact?

-- RH.Plans.Horn.digamma_line_shift
example : ∀ (r : ℝ), (1 / 2 + ↑r * Complex.I).digamma = (1 / 4 + (↑(2 * r) - Complex.I / 2) / 2 * Complex.I).digamma := by exact?

-- RH.Plans.Horn.Scattering.ne_one_one_sub
example : ∀ {r : ℝ}, r ≠ 0 → 1 - 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.HornWick.Arch.re_cot_quarter
example : ∀ (τ : ℝ), (Complex.cos (↑Real.pi * (1 / 4 + ↑τ / 2 * Complex.I)) / Complex.sin (↑Real.pi * (1 / 4 + ↑τ / 2 * Complex.I))).re = 1 / Real.cosh (Real.pi * τ) := by exact?

-- RH.Plans.HornWick.Cusp.photon_hyperbolic
example : ∀ {ℓ : ℝ}, 0 < ℓ → ℓ ≠ 1 → 4 < (ℓ + 1) ^ 2 / ℓ := by exact?

-- RH.Plans.HornWick.Cusp.lt_edge_iff
example : ∀ {t d : ℝ}, 0 < d → (t ^ 2 / d < 4 ↔ |t| < 2 * √d) := by exact?

-- RH.Plans.HornWick.Arch.re_log_two
example : (Complex.log 2).re = Real.log 2 := by exact?

-- RH.Plans.HornWick.Ladder.quad_of_inverse
example : ∀ {A : Type u_1} [inst : Ring A] {y z : A}, z * y = 1 → ∀ {t : ℤ}, y + z = ↑t → y * y = t • y - 1 • 1 := by exact?

-- RH.LadderRing.discriminant_eq_thetaE8_cube_sub_E6_sq_graded
example : (DirectSum.of (ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range) 12) (ModularFormClass.modularForm CuspForm.discriminant) = (1 / 1728) • ((DirectSum.of (ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range) 4) RH.DLadder.thetaE8MF ^ 3 - (DirectSum.of (ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range) 6) ModularForm.E₆ ^ 2) := by exact?

-- RH.LadderRing.split_off_discriminant
example : ∀ (a b : ℕ) (k : ℤ), ↑a * 4 + ↑b * 6 = k → ∀ (f : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range k), ∃ (g : ModularForm (Matrix.SpecialLinearGroup.mapGL ℝ).range (k - 12)), ∀ (z : UpperHalfPlane), f z = (PowerSeries.coeff 0) (UpperHalfPlane.qExpansion 1 ⇑f) * (RH.DLadder.thetaE8MF z ^ a * ModularForm.E₆ z ^ b) + ModularForm.discriminant z * g z := by exact?

-- RH.Plans.RHCurves.nonres_7
example : ∀ (a : ZMod 7), a * a ≠ 3 := by exact?

-- RH.Plans.RHCurves.riemann_hurwitz
example : 60 * (1 - 1 / 2 - 1 / 3 - 1 / 5) = 2 * 0 - 2 ∧ 168 * (1 - 1 / 2 - 1 / 3 - 1 / 7) = 2 * 3 - 2 ∧ 48 * (1 - 1 / 2 - 1 / 3 - 1 / 8) = 2 * 2 - 2 := by exact?

-- TestA.ip_re_nonneg
example : ∀ {p : ℕ} (B : RH.BrandtTower p) (v : Fin B.H → ℂ), 0 ≤ (B.ip v v).re := by exact?

-- TestG.weil_stepanov_of_hec
example : ∀ {F : Type u_1} [inst : Field F] [inst_1 : Fintype F] [DecidableEq F] (f : Polynomial F), Odd (Fintype.card F) → 3 ≤ f.natDegree → f.coeff 0 ≠ 0 → (¬∃ (g : Polynomial (AlgebraicClosure F)), Polynomial.map (Algebra.algebraMap F (AlgebraicClosure F)) f = g ^ 2) → 16 * f.natDegree ^ 2 ≤ Fintype.card F → |↑(Nat.card { p : F × F // p.2 ^ 2 = Polynomial.eval p.1 f }) - ↑(Fintype.card F)| ≤ 8 * ↑f.natDegree * (↑(Fintype.card F).sqrt + 1) := by exact?

-- TestE.photonFree_of_leeYang_stages
example : ∀ (a : ℕ → ℝ), (∀ (p : ℕ), Nat.Prime p → a p ^ 2 ≤ 4 * ↑p) → ∀ (L : ℂ → ℂ), AnalyticOnNhd ℂ L {s : ℂ | 1 / 2 < s.re} → L 2 ≠ 0 → (∀ (s : ℂ), 1 / 2 < s.re → s ≠ 1 → riemannZeta s = 0 → L s = 0) → TendstoLocallyUniformlyOn (RH.LeeYangHurwitz.stage a) L Filter.atTop {s : ℂ | 1 / 2 < s.re} → RH.Thesis.PhotonFree.PhotonFreePositivity := by exact?

-- TestD.bridge_B_U_heckeW
example : ∀ (CB : RH.CascadeBridge.CascadeBridge) (i : CB.ι) (x : ℝ), 1 < x → ∀ p ∈ (CB.L i).primes, ∀ (g h g' h' : ↥(CB.vis i x)), ↑g' = RH.NaturalHodge.heckeW p ↑g → ↑h' = RH.NaturalHodge.heckeW p ↑h → ((CB.L i).B ((CB.U i x) g')) ((CB.U i x) h) = ((CB.L i).B ((CB.U i x) g)) ((CB.U i x) h') := by exact?

-- RH.Paths.Scattering.casimir_resonance_parabola
example : ∀ (s : ℂ), s.re ≠ 1 / 2 → (RH.Thesis.GraphCasimir.casimir s).re = s.re * (1 - s.re) + (RH.Thesis.GraphCasimir.casimir s).im ^ 2 / (1 - 2 * s.re) ^ 2 := by exact?

-- RH.Paths.Scattering.casimir_resonance_on_line
example : ∀ (γ : ℝ), RH.Thesis.GraphCasimir.casimir ((1 / 2 + ↑γ * Complex.I) / 2) = ↑(3 / 16 + γ ^ 2 / 4) + ↑(γ / 4) * Complex.I := by exact?

-- RH.Paths.Scattering.re_half_of_normSq
example : ∀ (s : ℂ), Complex.normSq (2 ^ (-s)) = 1 / 2 → s.re = 1 / 2 := by exact?

-- RH.Paths.Scattering.graph_floor_167
example : ∀ (v : Fin 15 → ℝ) (lam : ℝ), (RH.Thesis.Ramanujan167.brandt167.map Int.cast).mulVec v = lam • v → (fun (i : Fin 15) => ↑(RH.Thesis.Ramanujan167.mass167 i)) ⬝ᵥ v = 0 → v ≠ 0 → ∀ (s : ℂ), 2 * (2 ^ (-s)) ^ 2 - ↑lam * 2 ^ (-s) + 1 = 0 → (RH.Thesis.GraphCasimir.casimir s).im = 0 ∧ 1 / 4 ≤ (RH.Thesis.GraphCasimir.casimir s).re := by exact?

-- RH.Paths.Scattering.casimir_floor_iff'
example : ∀ (s : ℂ), (RH.Thesis.GraphCasimir.casimir s).im = 0 ∧ 1 / 4 ≤ (RH.Thesis.GraphCasimir.casimir s).re ↔ s.re = 1 / 2 := by exact?

-- RH.Paths.Scattering.casimir_parabola_iff
example : ∀ {s : ℂ}, s.re < 1 / 2 → ((RH.Thesis.GraphCasimir.casimir s).re = 3 / 16 + 4 * (RH.Thesis.GraphCasimir.casimir s).im ^ 2 ↔ s.re = 1 / 4) := by exact?

-- RH.Paths.Scattering.casimir_re'
example : ∀ (s : ℂ), (RH.Thesis.GraphCasimir.casimir s).re = s.re - s.re ^ 2 + s.im ^ 2 := by exact?

-- RH.Paths.Scattering.hasDerivAt_ofReal_cpow'
example : ∀ (s : ℂ) {y : ℝ}, 0 < y → HasDerivAt (fun (t : ℝ) => ↑t ^ s) (s * ↑y ^ (s - 1)) y := by exact?

-- RH.Plans.Screw.lerch_summable
example : ∀ {z : ℝ}, 0 ≤ z → z ≤ 1 → Summable fun (k : ℕ) => z ^ k / (↑k + 1 / 4) ^ 2 := by exact?

-- RH.Plans.SheetSwap.GD.sub_alpha_ne
example : ∀ {c : ℝ}, 1 ≤ c → c - Real.goldenRatio⁻¹ / 2 ≠ 0 := by exact?

-- RH.Plans.SheetSwap.GD.harmonic_denominator
example : ∀ (c : ℝ), (c - Real.goldenRatio⁻¹ / 2) * (c - -(Real.goldenRatio / 2)) = c ^ 2 + c / 2 - 1 / 4 := by exact?

-- RH.Plans.SheetSwap.GD.sqrt5_sq
example : √5 ^ 2 = 5 := by exact?

-- RH.Plans.SheetSwap.sl2_trace_sq
example : ∀ {F : Type u_1} [inst : Field F] (A : Matrix (Fin 2) (Fin 2) F), A.det = 1 → (A ^ 2).trace = A.trace ^ 2 - 2 := by exact?

-- RH.Plans.SheetSwap.GD.phi_eq_sqrt
example : Real.goldenRatio = (1 + √5) / 2 := by exact?

-- RH.Plans.SheetSwap.neg_sqrt5_mul
example : -√5 * -√5 = 5 := by exact?

-- RH.Plans.SheetSwap.sqrt5_lift_prop
example : √5 * √5 = 5 • 1 + 0 • √5 := by exact?

-- RH.Plans.SheetSwap.GD.cos_four_pi_div_five
example : Real.cos (4 * Real.pi / 5) = -((1 + √5) / 4) := by exact?

-- RH.Plans.SheetSwap.coxE8_phi30
example : RH.Thesis.GoldenFive.coxE8 ^ 8 + RH.Thesis.GoldenFive.coxE8 ^ 7 - RH.Thesis.GoldenFive.coxE8 ^ 5 - RH.Thesis.GoldenFive.coxE8 ^ 4 - RH.Thesis.GoldenFive.coxE8 ^ 3 + RH.Thesis.GoldenFive.coxE8 + 1 = 0 := by exact?

-- RH.Plans.StepanovChase.product_formula_step
example : ∀ {M N : ℤ}, M ∣ N → |N| < M → N = 0 := by exact?

-- RH.Plans.StepanovChase.adams_comm
example : ∀ (m n : ℕ) (f : Polynomial ℤ), (Polynomial.expand ℤ m) ((Polynomial.expand ℤ n) f) = (Polynomial.expand ℤ n) ((Polynomial.expand ℤ m) f) := by exact?

-- RH.Plans.TriangleFamily.Scattering.ne_one_one_add
example : ∀ {r : ℝ}, r ≠ 0 → 1 + 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.TriangleFamily.riemann_sum_tendsto
example : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 1) → Filter.Tendsto (fun (n : ℕ) => 1 / ↑n * ∑ k ∈ Finset.range n, φ ((↑k + 1) / ↑n)) Filter.atTop (nhds (∫ (x : ℝ) in 0..1, φ x)) := by exact?

-- RH.Plans.TriangleFamily.Scattering.logDeriv_Gammaℝ
example : ∀ {s : ℂ}, 0 < s.re → logDeriv Complex.Gammaℝ s = -(1 / 2) * ↑(Real.log Real.pi) + 1 / 2 * (s / 2).digamma := by exact?

-- RH.Plans.TriangleFamily.Scattering.ne_zero_one_sub
example : ∀ {r : ℝ}, r ≠ 0 → 1 - 2 * ↑r * Complex.I ≠ 0 := by exact?

-- RH.Plans.TriangleFamily.Scattering.re_one_sub
example : ∀ (r : ℝ), (1 - 2 * ↑r * Complex.I).re = 1 := by exact?

-- RH.Plans.TriangleFamily.sinh_mul_sinh_le
example : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → Real.sinh a * Real.sinh b ≤ a * Real.cosh (a + b) := by exact?

-- RH.Plans.TriangleFamily.csc_sum_eq
example : ∀ (n : ℕ), ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (Real.pi * ↑k / ↑n) = ∑ k ∈ Finset.Ioo 0 n, Real.cos (Real.pi * ↑k / (2 * ↑n)) / Real.sin (Real.pi * ↑k / (2 * ↑n)) := by exact?

-- RH.Plans.TriangleFamily.defect_term_nonneg
example : ∀ {x q : ℝ}, 0 ≤ x → 0 < q → q < Real.pi → 0 ≤ Real.sinh (x * q) * Real.sinh (x * (Real.pi - q)) / (Real.sin q * Real.cosh (Real.pi * x)) := by exact?

-- RH.Plans.TriangleFamily.re_inv_ofReal_add
example : ∀ (a r : ℝ), (1 / (↑a + ↑r * Complex.I)).re = a / (a ^ 2 + r ^ 2) := by exact?

-- RH.Plans.TriangleFamily.mem_integerComplement_of_im_ne
example : ∀ {z : ℂ}, z.im ≠ 0 → z ∈ Complex.integerComplement := by exact?

-- RH.Plans.TriangleFamily.integral_E_sin_odd
example : ∀ (r : ℝ) (n : ℕ), Odd n → ∫ (p : ℝ) in 0..Real.pi, Real.sinh (r * p) * Real.sinh (r * (Real.pi - p)) * Real.sin (↑n * p) = 4 * r ^ 2 * Real.cosh (Real.pi * r) / (↑n * (↑n ^ 2 + 4 * r ^ 2)) := by exact?

-- RH.Plans.TriangleFamily.cot_sum_zero
example : ∀ (n : ℕ), ∑ k ∈ Finset.Ioo 0 n, Real.cos (Real.pi * ↑k / ↑n) / Real.sin (Real.pi * ↑k / ↑n) = 0 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.ne_one_one_add
example : ∀ {r : ℝ}, r ≠ 0 → 1 + 2 * ↑r * Complex.I ≠ 1 := by exact?

-- RH.Plans.TriangleGeometric.Scattering.logDeriv_Gammaℝ
example : ∀ {s : ℂ}, 0 < s.re → logDeriv Complex.Gammaℝ s = -(1 / 2) * ↑(Real.log Real.pi) + 1 / 2 * (s / 2).digamma := by exact?

-- RH.Plans.TriangleGeometric.Scattering.differentiableAt_Gammaℝ
example : ∀ {s : ℂ}, 0 < s.re → DifferentiableAt ℂ Complex.Gammaℝ s := by exact?

-- RH.Plans.TriangleGeometric.dirichlet_sin
example : ∀ (p : ℝ) (M : ℕ), Real.sin p * ∑ j ∈ Finset.range M, Real.sin (↑(2 * j + 1) * p) = Real.sin (↑M * p) ^ 2 := by exact?

-- RH.Plans.TriangleGeometric.re_inv_ofReal_add
example : ∀ (a r : ℝ), (1 / (↑a + ↑r * Complex.I)).re = a / (a ^ 2 + r ^ 2) := by exact?

-- RH.Plans.TriangleGeometric.sinh_mul_sinh_le
example : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → Real.sinh a * Real.sinh b ≤ a * Real.cosh (a + b) := by exact?

-- RH.Plans.TriangleGeometric.defect_term_nonneg
example : ∀ {x q : ℝ}, 0 ≤ x → 0 < q → q < Real.pi → 0 ≤ Real.sinh (x * q) * Real.sinh (x * (Real.pi - q)) / (Real.sin q * Real.cosh (Real.pi * x)) := by exact?

-- RH.Plans.TriangleGeometric.defect_term_le
example : ∀ {x q : ℝ}, 0 ≤ x → 0 < q → q < Real.pi → Real.sinh (x * q) * Real.sinh (x * (Real.pi - q)) / (Real.sin q * Real.cosh (Real.pi * x)) ≤ Real.pi * x / 2 := by exact?

-- RH.Plans.TriangleGeometric.integral_E_sin_odd
example : ∀ (r : ℝ) (n : ℕ), Odd n → ∫ (p : ℝ) in 0..Real.pi, Real.sinh (r * p) * Real.sinh (r * (Real.pi - p)) * Real.sin (↑n * p) = 4 * r ^ 2 * Real.cosh (Real.pi * r) / (↑n * (↑n ^ 2 + 4 * r ^ 2)) := by exact?

-- RH.Plans.TriangleGeometric.cot_sum_zero
example : ∀ (n : ℕ), ∑ k ∈ Finset.Ioo 0 n, Real.cos (Real.pi * ↑k / ↑n) / Real.sin (Real.pi * ↑k / ↑n) = 0 := by exact?

-- RH.Plans.TriangleGeometric.riemann_sum_tendsto
example : ∀ {φ : ℝ → ℝ}, ContinuousOn φ (Set.Icc 0 1) → Filter.Tendsto (fun (n : ℕ) => 1 / ↑n * ∑ k ∈ Finset.range n, φ ((↑k + 1) / ↑n)) Filter.atTop (nhds (∫ (x : ℝ) in 0..1, φ x)) := by exact?

-- csc_mean_limit
example : Filter.Tendsto (fun (n : ℕ) => 1 / (2 * ↑n) * ∑ k ∈ Finset.Ioo 0 n, 1 / Real.sin (Real.pi * ↑k / ↑n) - Real.log ↑n / Real.pi) Filter.atTop (nhds ((Real.eulerMascheroniConstant + Real.log 2 - Real.log Real.pi) / Real.pi)) := by exact?

-- dirichlet_sin
example : ∀ (p : ℝ) (M : ℕ), Real.sin p * ∑ j ∈ Finset.range M, Real.sin (↑(2 * j + 1) * p) = Real.sin (↑M * p) ^ 2 := by exact?

-- cot_sub_inv_bound
example : ∀ {x : ℝ}, 0 < x → x ≤ 1 → |Real.cos x / Real.sin x - 1 / x| ≤ 2 * x / 3 := by exact?

-- riemann_lebesgue_cos
example : ∀ {h : ℝ → ℝ}, ContinuousOn h (Set.Icc 0 Real.pi) → Filter.Tendsto (fun (M : ℕ) => ∫ (p : ℝ) in 0..Real.pi, h p * Real.cos (2 * ↑M * p)) Filter.atTop (nhds 0) := by exact?

-- sum_Ioo_eq_range
example : ∀ {M : Type u_1} [inst : AddCommMonoid M] (f : ℕ → M) (n : ℕ), 1 ≤ n → ∑ k ∈ Finset.Ioo 0 n, f k = ∑ i ∈ Finset.range (n - 1), f (i + 1) := by exact?

-- dslope_sinh_mul
example : ∀ (x : ℝ), dslope Real.sinh 0 x * x = Real.sinh x := by exact?

-- sech_fourier
example : ∀ (ω : ℂ), |ω.re| < Real.pi → MeasureTheory.Integrable (fun (r : ℝ) => Complex.exp (ω * ↑r) / ↑(Real.cosh (Real.pi * r))) MeasureTheory.MeasureSpace.volume ∧ ∫ (r : ℝ), Complex.exp (ω * ↑r) / ↑(Real.cosh (Real.pi * r)) = 1 / Complex.cos (ω / 2) := by exact?

-- sin_sq_sub_sin_sq'
example : ∀ (A B : ℝ), Real.sin A ^ 2 - Real.sin B ^ 2 = Real.sin (A + B) * Real.sin (A - B) := by exact?
