> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Intake hole map (2026-10-31; Tom: "have you generated the graph, looked at the solution and the sorries")

Scope: the thesis's own Lean (`intake/raw/thesis_rh/lean_rh_final/{RiemannHypothesis,ClassicalRH,RHClose}`, 1316 modules;
SpherePacking, PrimeNumberTheoremAnd and FLTPort excluded) and the OpenAI-bridge RH chain
(`intake/raw/openai_bridge/lean/OAI/Thesis/RHProof`, 29 modules). A hole is a code-level `sorry` or `axiom` (comments
and docstrings stripped). 69 holes in 36 thesis files; the OAI chain closes `RiemannHypothesis` only through
`axiom weil_is_lee_yang_partition_holds` (Main.lean:158).

## Classification
- **RH-strength (the one missing statement in another form):** `Closed.stability_theorem_2026 : StabilityHypothesis`,
  `domination_2026`, `tower_limit_identity_2026`, `ScatteringRigidity.scattering_route_pinning_lemma : StabilityHypothesis`,
  `TowerLimitClosed.atomic_zero_side`, `Close.window_certificate_exists(')`, `Retirement.transport`,
  `Retirement.geometric_prime_sieve_discharge` (the leaf itself), the mirror-mode payments (`Close.payment_mirror(_full)`,
  `Collapse.mirror_margin_eventually_nonneg`, `PaymentRegimes.mirrorMargin_*`, `Retirement.mirrorModePaid_*`),
  `BrandtTowerWitness.scaffold_stable_tower_law(_deep)`, `FiniteBornPositivity.scaffold_born_tower_transfer`,
  `WickFunctionalEquation.weil_positivity_implies_rh`, `MarkovReflection.rh_from_markov`, `WeilExplicit.li_criterion`,
  `ramanujan_dominance_implies_li_positivity`, `WeilFromPhysics.sigma_localization_from_resolvent`; OAI:
  `weil_is_lee_yang_partition_holds`, and the docstring's "Lemma L: A_λ ≥ 0 at the archimedean place" for every λ.
- **Sphere packing → RH bridges, assumed:** `GeometricDeligne.sphere_packing_ramanujan_bridge`,
  `GeometricRH.geometric_prime_sieve` (both take `SpherePackingConstant 8 = E8Packing.density` and conclude an RH-type
  statement by axiom); OAI Route 2 needs "CKMRV extension to d = 32", open.
- **Literature inputs not in Mathlib:** `HeckeOperator.{eichler_selberg_trace, jacquet_langlands, eichler_selberg_zeta_transfer}`
  and its `sorry` defs, `OnoSaad.*`, `CascadeHecke.brandt_167` (+ trace literals), `KestenMcKay.km_log_potential_formula`,
  `WeilExplicit.weil_explicit_formula`, `Confluence.ExplicitFormulaAxiom.explicit_formula_windows`,
  `ExplicitFormula.explicit_formula_windows_weighted`, `MembershipTarget.brs_corollary_1_1`,
  `LeibnizChebyshev.scaffold_squareWaveConverges`, `DeBruijnBudget.deBruijn_budget_{poly,prod}`, `WaveClose.*`,
  `SupersingularTowerInput.*`, `Zeta5Input.irrational_realZetaFive`.
- **Already proved here:** `WeilForm.weil_criterion_windows` (axiom in the thesis) is the sealed
  `RH.Thesis.weil_criterion_windows_proved` (unit 11).
- **Technique limits, recorded by the thesis itself:** `HeisenbergGate.fourth_moment_no_gain`, `EnvelopeDecomposition.*`,
  `PaymentTeeth.*`, `PaymentFG.sign_ineq`, `Certificate.nearBlock_nonneg`, `KnifeConstruction/KnifeT34` (the converse
  windows), `TheSwingBathtub` (the envelope stops at x ≈ 1.19; K(π/log 2) < 0).
- **"Thermodynamic" modules** (`BrandtGraphEntropy`, `GraphRelativeEntropy`, `EvolvingBrandtEntropy`, `CasimirHeat`,
  `Framework/Riemann/BekensteinEntropy`): no holes; finite-level facts (detailed balance and entropy monotonicity on the
  level-167 Brandt graph, the strip Casimir 1/4 − Δ²); no hole above depends on them.

## The one certain, formalizable result on the map
The OAI docstring lists "λ < √2: PROVEN [Connes–Consani 2021]" for Lemma L (Weil positivity, archimedean place, test
functions on [λ⁻¹, λ]). In this repository's coordinates λ² = x, so λ < √2 is x < 2: it is exactly the interval
(x₀, 2) that `RH.Thesis.Base.photonFree_base` does not reach (LIVE_PROOF §0.0′). It is the base, not the step.

## Update (2026-10-31, the LSP grind; intake/raw/plans_2026-10-31/sonnet_grind/)
Proved at the pin, pure trio (checked by the coordinator with lean_verify): `RH.Thesis.SonnetGrind.autocorr_abs_le`
(the stitch: |A_g(t)| ≤ (∫_{[−a,a−t]} g²)^½ (∫_{[t−a,a]} g²)^½, a = log x / 2) and `autocorr_eq_zero_of_log_lt`;
`fourth_moment_no_gain` (HeisenbergGate's hole, statement unchanged); `SquareWave.squareWaveConverges`
(LeibnizChebyshev's axiom `scaffold_squareWaveConverges`, statement unchanged). Constructed: `hurwitzClassNumber`
(reduced forms; Kronecker–Hurwitz checked n ≤ 12). Judged false: `Certificate.nearBlock_nonneg` (the source's own
receipt 165), `PaymentFG.sign_ineq` (non-constructive, via Littlewood; no small counterexample, numerically positive
to L = 17). Reclassification to check: `ExplicitFormula.explicit_formula_windows_weighted` is, per the thesis's
SORRY_CENSUS_2026-08-31.md, byte-identical to the proved `Assembly.explicit_formula_windows_weighted` (blocked by an
import cycle), not a literature input (not verified here).

## Raw list (file:line: kind | declaration head)
RiemannHypothesis/BrandtTowerWitness.lean:360: AXIOM | axiom scaffold_Tm167 : ∃ Tm : ℕ → Matrix (Fin 15) (Fin 15) ℝ, (∀ m, (Tm m).IsHermitian) ∧ Tm 2 = S2_167 
RiemannHypothesis/BrandtTowerWitness.lean:395: AXIOM | axiom scaffold_stable_tower_law : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ bl : ℕ → BrandtLevel,
RiemannHypothesis/BrandtTowerWitness.lean:452: AXIOM | axiom scaffold_stable_tower_law_deep : ∀ x : ℝ, bathtubThreshold ≤ x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ bl : ℕ → BrandtLevel,
RiemannHypothesis/Certificate.lean:83: sorry | lemma nearBlock_nonneg {x : ℝ} (hx : 1 < x) {g : ℝ → ℝ} (hg : IsWindow x g) : 0 ≤ nearBlock x g := by
RiemannHypothesis/Close.lean:64: sorry | lemma payment_mirror : ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L, 2 * primeComb (Real.exp L) (Payment.mirrorMode (Real.exp L) hx)
RiemannHypothesis/Close.lean:80: sorry | lemma payment_mirror_full : ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L, 0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) := by
RiemannHypothesis/Close.lean:199: sorry | theorem window_certificate_exists : ∀ x : ℝ, 1 < x → Nonempty (WindowCertificate x) := by sorry
RiemannHypothesis/Close.lean:217: sorry | theorem window_certificate_exists' : ∀ x : ℝ, 1 < x → Nonempty (WindowCertificate' x) := by sorry
RiemannHypothesis/Closed.lean:71: AXIOM | axiom stability_theorem_2026 : StabilityHypothesis  
RiemannHypothesis/Closed.lean:107: AXIOM | axiom tower_limit_identity_2026 : ∀ x : ℝ, 1 < x → TowerLimit.TowerLimitIdentity x 
RiemannHypothesis/Closed.lean:140: AXIOM | axiom domination_2026 : DominationHypothesis  
RiemannHypothesis/Collapse.lean:685: sorry | theorem mirror_margin_eventually_nonneg : ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L, 0 ≤ 2 * poleMoment (Payment.mirrorMode (Real.exp L) hx) ^ 2
RiemannHypothesis/EnvelopeDecomposition.lean:278: sorry | lemma smooth_growth_domination : ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ L₁ L₂ : ℝ, L₀ ≤ L₁ → L₁ ≤ L₂ → (∀ n : ℕ, 2 ≤ n → ¬ (Real.log n ∈ Set.Ioc L₁ L₂)) →
RiemannHypothesis/EnvelopeDecomposition.lean:438: sorry | lemma envelope_anchor : ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ n₀ ∧ c ≤ marginT (Real.log n₀) := by refine ⟨22026, 3 / 10, by norm_num, by norm_num, ?_⟩
RiemannHypothesis/EnvelopeDecomposition.lean:484: sorry | lemma envelope_tooth_step : ∀ n : ℕ, 1 ≤ n → marginT (Real.log n) ≤ marginT (Real.log (n + 1)) := by sorry
RiemannHypothesis/ExplicitFormula.lean:28: sorry | theorem explicit_formula_windows_weighted : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, IsWindow x g → Summable (fun ρ : XiZeros =>
RiemannHypothesis/FiniteBornPositivity.lean:282: AXIOM | axiom scaffold_born_tower_transfer : ∀ x : ℝ, bathtubThreshold ≤ x → ∀ g : ℝ → ℝ, IsWindow x g → ∃ bl : ℕ → BrandtLevel,
RiemannHypothesis/HeisenbergGate.lean:252: sorry | theorem fourth_moment_no_gain (M P V₀ ε : ℝ) (hM : 0 < M) (hP : 0 < P) (hV₀ : 0 ≤ V₀) (hε : 0 < ε) : ∃ f : ℝ → ℝ, (∀ τ, 0 ≤ f τ) ∧ (∀ τ, f τ ≤ M) ∧
RiemannHypothesis/KnifeConstruction.lean:1948: sorry | theorem exists_window_weilForm_neg (ρ₀ : ℂ) (hξ : xi ρ₀ = 0) (hσ : ρ₀.re ≠ 1 / 2) (hγ : ρ₀.im ≠ 0) : ∃ x : ℝ, 1 < x ∧ ∃ g : ℝ → ℝ, IsWindow x g ∧ weilForm x g < 0 := by
RiemannHypothesis/KnifeT34.lean:751: sorry | theorem exists_window_weilForm_neg_recentered (hT2 : ∀ (a μ x : ℝ) (hx : 1 < x), 0 < a → ∃ B : ℝ, 0 ≤ B ∧ ∀ ρ : ℂ, ρ.re ∈ Set.Icc (0:ℝ) 1 →
RiemannHypothesis/LeibnizChebyshev.lean:105: AXIOM | axiom scaffold_squareWaveConverges : ∀ θ : ℝ, Real.cos θ ≠ 0 → Filter.Tendsto (fun N => squareWavePartialSum N θ) Filter.atTop
RiemannHypothesis/PaymentFG.lean:123: sorry | lemma sign_ineq (T : Finset ℕ) (L : ℝ) (hL : (1 : ℝ) ≤ L) (hteeth : ∀ n ∈ T, (2 : ℕ) ≤ n ∧ Real.log n ≤ L) : 0 ≤ MsharpDeriv T combW L := by
RiemannHypothesis/PaymentRegimes.lean:45: sorry | lemma mirrorMargin_large : ∃ L₁ : ℝ, ∀ L : ℝ, L₁ ≤ L → ∀ hx : 1 < Real.exp L, 0 ≤ mirrorMargin L hx := by
RiemannHypothesis/PaymentRegimes.lean:61: sorry | lemma mirrorMargin_small : ∀ L : ℝ, 0 < L → Real.exp L < 2 → ∀ hx : 1 < Real.exp L, 0 ≤ mirrorMargin L hx := by
RiemannHypothesis/PaymentRegimes.lean:75: sorry | lemma mirrorMargin_middle (a b : ℝ) (ha : 0 < a) : ∀ L ∈ Set.Icc a b, ∀ hx : 1 < Real.exp L, 0 ≤ mirrorMargin L hx := by
RiemannHypothesis/PaymentTeeth.lean:153: sorry | lemma anchor_data : ∃ (n₀ : ℕ) (c : ℝ), 0 < c ∧ 2 ≤ n₀ ∧ c ≤ marginT (Real.log (n₀ : ℝ)) := by  
RiemannHypothesis/PaymentTeeth.lean:162: sorry | lemma between_teeth_domination (n₀ : ℕ) : BetweenTeethDomination n₀ := by  
RiemannHypothesis/Retirement.lean:230: sorry | theorem mirrorModePaid_small : ∀ L : ℝ, 0 < L → Real.exp L < 2 → ∀ hx : 1 < Real.exp L, 0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) := by
RiemannHypothesis/Retirement.lean:244: sorry | theorem mirrorModePaid_middle (a b : ℝ) (ha : 0 < a) : ∀ L ∈ Set.Icc a b, ∀ hx : 1 < Real.exp L, 0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) := by
RiemannHypothesis/Retirement.lean:453: sorry | theorem transport : Transport.TransportHypothesis := by  
RiemannHypothesis/Retirement.lean:639: sorry | theorem geometric_prime_sieve_discharge : ∀ s : ℂ, (1 : ℝ) / 2 < s.re → riemannZeta s ≠ 0 := by intro s hs
RiemannHypothesis/ScatteringRigidity.lean:240: sorry | theorem scattering_route_pinning_lemma : StabilityHypothesis := by sorry 
RiemannHypothesis/TowerLimitClosed.lean:417: sorry | theorem atomic_zero_side : AtomicZeroSide := by sorry 
RiemannHypothesis/WeilForm.lean:119: AXIOM | axiom weil_criterion_windows : StabilityHypothesis → ∀ s : ℂ, IsNontrivialZero s → s.re = 1 / 2 
ClassicalRH/CascadeHecke.lean:80: AXIOM | axiom brandt_167 : HeckeSystem 15  
ClassicalRH/CascadeHecke.lean:108: AXIOM | axiom cascade_pairing_22 : (brandt_167.T 2 * brandt_167.T 7).trace = 22 ∧ (brandt_167.T 3 * brandt_167.T 5).trace = 22
ClassicalRH/CascadeHecke.lean:113: AXIOM | axiom cascade_pairing_16 : (brandt_167.T 2 * brandt_167.T 5).trace = 16 ∧ (brandt_167.T 3 * brandt_167.T 7).trace = 16
ClassicalRH/GeometricDeligne.lean:110: AXIOM | axiom sphere_packing_ramanujan_bridge :  (SpherePackingConstant 8 = E8Packing.density) →
ClassicalRH/GeometricRH.lean:153: AXIOM | axiom geometric_prime_sieve :  (SpherePackingConstant 8 = E8Packing.density) →
ClassicalRH/KestenMcKay.lean:701: AXIOM | axiom km_log_potential_formula (q : ℝ) (hq : 1 < q) (θ : ℝ) : ∫ x in Set.Icc (-2 * Real.sqrt q) (2 * Real.sqrt q), Real.log |2 * Real.cos θ - x / Real.sqrt q| * kmDensity q x =
ClassicalRH/MarkovReflection.lean:205: AXIOM | axiom rh_from_markov :  (∀ {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (k : ℕ),
ClassicalRH/OnoSaad.lean:43: sorry | noncomputable def hurwitzClassNumber (D : ℕ) : ℚ := sorry  
ClassicalRH/OnoSaad.lean:67: sorry | noncomputable def eichlerSelbergTrace (p q : ℕ) : ℚ :=  
ClassicalRH/OnoSaad.lean:78: AXIOM | axiom trace_decomposition (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) : (q : ℚ) + 1 + eichlerSelbergTrace p q =
ClassicalRH/OnoSaad.lean:78: sorry | axiom trace_decomposition (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) : (q : ℚ) + 1 + eichlerSelbergTrace p q =
ClassicalRH/OnoSaad.lean:93: AXIOM | axiom ramanujan_from_trace (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) : ∀ (eigenvalues : Fin (p / 12 + 1) → ℝ),
ClassicalRH/OnoSaad.lean:136: AXIOM | axiom ono_saad_transfer : (∀ (q : ℝ), 0 < q → ∀ (a : ℝ), a ^ 2 - 4 * q ≤ 0 → ∀ u : ℂ, ‖u‖ < 1 / Real.sqrt q → q * u ^ 2 - a * u + 1 ≠ 0) →
ClassicalRH/WeilExplicit.lean:156: AXIOM | axiom weil_explicit_formula (f : WeilTestFunction) : ∃ (correction : ℂ), ∀ (zeros : Finset ℂ),
ClassicalRH/WeilExplicit.lean:221: AXIOM | axiom li_criterion : (∀ n : ℕ, 0 < n → ∀ (zeros : Finset ℂ), (∀ ρ ∈ zeros, IsNontrivialZero ρ) →
ClassicalRH/WeilExplicit.lean:252: AXIOM | axiom ramanujan_dominance_implies_li_positivity :  (∀ (q : ℝ), 0 < q →
ClassicalRH/WeilFromPhysics.lean:140: AXIOM | axiom sigma_localization_from_resolvent :  (∀ β : ℝ, 3 < β →
ClassicalRH/WickFunctionalEquation.lean:121: AXIOM | axiom weil_positivity_implies_rh :  (∀ (q : ℝ), q ≠ 0 → ∀ (lam : ℝ) (u : ℂ), u ≠ 0 →
ClassicalRH/Confluence/ExplicitFormulaAxiom.lean:24: AXIOM | axiom explicit_formula_windows : ∀ x : ℝ, 1 < x → ∀ g : ℝ → ℝ, StabilityTheorem.IsWindow x g → Summable (fun ρ : {s : ℂ // Transport.IsNontrivialZero s} =>
ClassicalRH/Confluence/MembershipTarget.lean:124: AXIOM | axiom brs_corollary_1_1 : ∀ f : SchwartzMap ℝ ℂ, HasVanishingInterpolationData f → f = 0 
ClassicalRH/Confluence/StabilityTheorem.lean:121: AXIOM | axiom weil_criterion_windows : StabilityHypothesis → ∀ s : ℂ, Transport.IsNontrivialZero s → s.re = 1 / 2 
ClassicalRH/Routes/HeckeOperator.lean:58: sorry | noncomputable def heckeOperator (p q : ℕ) : Module.End ℂ (S₂ p) := sorry  
ClassicalRH/Routes/HeckeOperator.lean:71: AXIOM | axiom eichler_selberg_trace (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) : ∃ (n : ℕ) (eigenvalues : Fin n → ℝ),
ClassicalRH/Routes/HeckeOperator.lean:82: sorry | noncomputable def cuspDim (p : ℕ) : ℕ := sorry  
ClassicalRH/Routes/HeckeOperator.lean:88: sorry | noncomputable def brandtMatrix (p q : ℕ) : Matrix (Fin (cuspDim p + 1)) (Fin (cuspDim p + 1)) ℤ := sorry 
ClassicalRH/Routes/HeckeOperator.lean:104: AXIOM | axiom jacquet_langlands (p q : ℕ) (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p ≠ q) (μ : ℂ) : (heckeOperator p q).HasEigenvalue μ ↔
ClassicalRH/Routes/HeckeOperator.lean:120: AXIOM | axiom eichler_selberg_zeta_transfer : ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → riemannZeta s * riemannZeta (s - 1) ≠ 0
RHClose/DeBruijnBudget.lean:485: sorry | theorem deBruijn_budget_poly (f : ℝ[X]) (hf0 : 0 < f.eval 1) (hroots : ∀ x : ℂ, aeval x f = 0 → x.im = 0 ∧ x.re < 0) (lam : ℝ) (hlam : 0 < lam) (hbudget : (derivative f).eval 1 / f.eval 1 ≤ 2 * lam) :
RHClose/DeBruijnBudget.lean:508: sorry | theorem deBruijn_budget_prod (c : ℕ → ℝ) (hc : ∀ ν, 0 < c ν) (hsum : Summable c) (lam : ℝ) (hlam : 0 < lam) (hbudget : ∑' ν, c ν / (1 + c ν) ≤ 2 * lam) : ∀ z : ℂ, budgetTransform lam (fun u => ∏' ν, (1 + c ν * Real.cosh u)) z = 0 → z.im = 0 := by
RHClose/SupersingularTowerInput.lean:35: sorry | def tower (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) : InvolutedHeckeTower (ssH q) q := sorry  
RHClose/SupersingularTowerInput.lean:38: sorry | def metric (q : ℕ) [Fact q.Prime] (hq5 : 5 ≤ q) : HeckeEichlerMetric (tower q hq5) := sorry  end
RHClose/SupersingularTowerInput.lean:77: sorry | theorem ss_fixedPair_limit : ∀ i j : ℕ × ℕ, i ∈ RHClose.TwistedVFixedPairLimit.ValidTooth → j ∈ RHClose.TwistedVFixedPairLimit.ValidTooth → Tendsto (fun k => RHClose.BrandtVEdgeTrace.vClassError (towerSeq k) i.1 j.1 i.2 j.2) atTop (nhds 0) := by
RHClose/WaveClose.lean:51: sorry | theorem waveAvg_realRooted_all : ∀ a : ℝ, 0 < a → ∀ z : ℂ, waveAvg a Xi_line z = 0 → z.im = 0 := by  
RHClose/WaveClose.lean:69: sorry | theorem stripApprox_lt_half : ∃ Δ : ℝ, 0 ≤ Δ ∧ Δ < 1 / 2 ∧ StripApprox Δ Xi_line := by  
RHClose/Zeta5Input.lean:29: sorry | theorem irrational_realZetaFive : Irrational realZetaFive := by sorry 
