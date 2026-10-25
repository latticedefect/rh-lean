# Library Inventory for the RH Proof Formalization

## Sphere-Packing-Lean (imported, 828 files, sorry-free)

### What we USE
- `LinearProgrammingBound` — dimension-generic LP bound
- `EqualityCaseVanishing` — tightness → vanishing at lattice points
- `Dim8.MainTheorem` — E₈ optimal
- `Dim24.MainTheorem` — Leech optimal + unique
- `leech_rootless`, `leech_evenNormSq`, `leech_unimodular`
- `ModularForm.dimension_level_one` — dim formula at level 1
- `E4_q_exp_zero` (=1), `E4_q_exp_one` (=240), `Delta_q_one_term` (=1)
- `E4_ne_zero`, `E6_ne_zero`
- `CuspForms_iso_Modforms` — S_k ≅ M_{k-12} via Δ

### CohnElkies/LPBound.lean (600 lines, read in full)

The Cohn-Elkies linear programming bound. The proof structure:

**Nonnegativity (lines 78-136):**
- `f_nonneg_at_zero` — f(0).re ≥ 0 by Fourier inversion: f(0) = ∫ 𝓕f ≥ 0
- `f_zero_pos` — f(0).re > 0: if f(0)=0 then ∫𝓕f=0, but 𝓕f≥0 continuous
  so 𝓕f=0, contradicting f≠0 via Fourier inversion. Uses
  `Continuous.integral_zero_iff_zero_of_nonneg`.

**The calculation (lines 138-577):**
- `calc_aux_1` — Σ_x Σ_y f(x-y) ≤ N·f(0) (sign condition: f(x-y)≤0
  when ||x-y||≥1=separation)
- `calc_steps_part1` — applies POISSON SUMMATION:
  N·f(0) ≥ (1/covol) Σ_m 𝓕f(m)·|Σ_x exp(2πi⟨x,m⟩)|²
  THE KEY STEP: transforms spatial packing sum to dual-lattice sum.
  Under the log dictionary: von Mangoldt sum → zero sum.
- `calc_steps_part2` — drops nonzero terms (all nonneg since 𝓕f≥0):
  ≥ N²·𝓕f(0)/covol (the m=0 term)
- Combining: f(0)/𝓕f(0) ≥ N/covol → density ≤ f(0)/𝓕f(0)·vol(ball)
- `LinearProgrammingBound'` — for one packing (heavy ENNReal)
- `LinearProgrammingBound` — sup over all periodic packings

### CohnElkies/Prereqs.lean (120 lines, read in full)
- `PoissonSummation_Lattices` — Σ_{ℓ∈Λ} f(v+ℓ) =
  (1/covol) Σ_{m∈Λ*} 𝓕f(m)·exp(2πi⟨v,m⟩)
  The EXPLICIT FORMULA in additive form.
- `fourierInversion` — 𝓕⁻(𝓕f) = f for Schwartz functions
- `integral_zero_iff_zero_of_nonneg` — continuous nonneg integrable
  with ∫=0 ⟹ f=0

### CohnElkies/EqualityCaseVanishing.lean (670 lines, key theorems read)
- `tight_forces_fourier_re_mul_norm_expSum_sq_eq_zero_of_ne_zero` —
  when LP is TIGHT (N·f(0) = N²·𝓕f(0)/covol), every nonzero dual term
  𝓕f(m)·|expSum(m)|² = 0. The inequality becomes equality, so all
  dropped nonneg terms must be zero.
- `tight_forces_of_sub_re_eq_zero` — tightness ⟹ f(x-y).re = 0 for
  distinct centers x,y. VANISHING ON LATTICE DIFFERENCES.
  Under the log dictionary: Lemma L at equality ⟹ magic function
  vanishes at all prime-pair differences ⟹ zeros on critical line.

### ModularForms/FG/Basic.lean (140 lines, read in full)
Defines the key functions:
- **F = (E₂·E₄ - E₆)²** — weight 24, real on imaginary axis
- **G = H₂³·(2H₂² + 5H₂H₄ + 5H₄²)** — from Jacobi theta
- **L₁₀ = (DF)·G - F·(DG)** — the Wronskian (weight 34)
- **FmodGReal = F/G on imaginary axis** — ratio whose limit = 18/π²
- F_holo, G_holo, L₁₀_holo — holomorphicity
- F_eq_FReal, G_eq_GReal — real-valued on imaginary axis

### ModularForms/FG/Positivity.lean (220 lines, read in full)
- **F_pos** — F > 0 on imaginary axis. Proof: E₂E₄-E₆ = 720·Σ n·σ₃(n)·q^n,
  each term positive (n>0, σ₃>0, q^n>0), sum converges, square is positive.
- **G_pos** — G > 0 on imaginary axis. Proof: H₂>0, H₄>0 (from theta
  positivity), polynomial 2a²+5ab+5b² positive for a,b>0.
- These feed into FG_inequality_1 (F+cG>0) and FG_inequality_2 (F-cG<0)
  in Inequalities.lean (already read).

### ModularForms/FG/Inequalities.lean (624 lines, read in full)
- **FmodG_antitone** — F/G strictly decreasing on (0,∞)
  Proof: deriv(F/G) < 0, from L₁₀ > 0 (antiSerreDerPos)
- **FmodG_rightLimitAt_zero** — F/G → 18/π² as t→0⁺
  Proof: F transform formula + G transform via S-action + limits
- **FG_inequality_1** — F + 18/π²·G > 0 (trivially, both positive)
- **FG_inequality_2** — F - 18/π²·G < 0 (F/G < 18/π² by monotonicity)
- A_E_resToImagAxis_inv, F_resToImagAxis_inv, G_resToImagAxis_inv —
  S-transformation formulas on imaginary axis
- The c = 18/π² appears as the LIMITING constant of the ratio F/G

### Dim8/MagicFunction/a/Basic.lean (330 lines, read first 130)
The magic function `a` built from 6 contour integrals:
- 6 complex integrands Φ₁',...,Φ₆' involving φ₀''(-1/(z±1))·(z±1)²·exp(πirz)
  (φ₀'' = E₄-related Eisenstein derivative)
- Reparametrized via paths z₁',...,z₆' (vertical/horizontal segments)
- a(r) = I₁'(r²) + ... + I₆'(r²) where Iⱼ' = ∫₀¹ Φⱼ dt
- The 6 paths trace a contour around the fundamental domain boundary

For d=32: same 6-path structure with weight-16 Eisenstein derivative
replacing φ₀'' (E₁₆ data instead of E₄).

### Dim8/MagicFunction/b/Basic.lean (80 lines, read)
Same 6-contour structure as a, using ψT' and ψI' (from Psi.lean)
instead of φ₀''. b(x) = J₁'(x) + ... + J₆'(x).

### Dim8/MagicFunction/a/Eigenfunction/FourierPermutations.lean (70 lines, read in full)
**eig_a : 𝓕 a = a** — Fourier eigenfunction with eigenvalue +1.
Proof: 𝓕 PERMUTES the 6 integrals:
- 𝓕(I₁+I₂) = I₃+I₄ (contour deformation + Fourier)
- 𝓕(I₃+I₄) = I₁+I₂ (radial inversion: 𝓕² = id for radial Schwartz)
- 𝓕(I₅) = I₆, 𝓕(I₆) = I₅ (same)
The permutation IS the S-transformation z↦-1/z on contour integrals.
Modular invariance of E₄ ⟹ Fourier eigenvector property.

### Dim8/MagicFunction/b/Eigenfunction/FourierPermutations.lean (70 lines, read)
**eig_b : 𝓕 b = -b** — Fourier eigenfunction with eigenvalue **-1**.
Key difference: the permutation picks up a SIGN:
- 𝓕(J₁+J₂) = -(J₃+J₄) (minus!)
- 𝓕(J₃+J₄) = -(J₁+J₂)
- 𝓕(J₅) = -J₆, 𝓕(J₆) = -J₅
The sign comes from ψ's parity under S-transformation vs φ₀''.

**Why this matters for the magic function g:**
g = c₁·a + c₂·b. Since 𝓕a = a and 𝓕b = -b:
  𝓕g = c₁·a - c₂·b
The +1 eigenspace (a) stays, the -1 eigenspace (b) flips.
The constants c₁ = πI/8640, c₂ = I/(240π) are chosen so:
  g(0) = 1 and 𝓕g(0) = 1.
For d=32: same ±1 decomposition with weight-16 analogs.

### Dim8/MagicFunction/g/ — files already read
- g/Basic.lean — g = (πI/8640)·a - (I/(240π))·b, g(0)=1, 𝓕g(0)=1
- g/CohnElkies/SignConditions.lean — g_nonpos + fourier_g_nonneg
- g/CohnElkies/IneqA.lean — A(t) < 0 via F+cG>0 and Δ>0
- g/CohnElkies/IneqB.lean — B(t) > 0 via F-cG<0 and Δ>0

### CohnElkies/PoissonSummationGeneral.lean (310 lines, read key parts)
- `dualLattice` — the dual ℤ-lattice wrt Euclidean inner product
- `A` — the linear equivalence ℝ^d → ℝ^d sending standard basis to L-basis
- `map_standardLattice_eq` — A maps ℤ^d to L
- `map_standardLattice_adjointSymm_eq_dualSubmodule` — adjoint inverse maps ℤ^d to L*
- **`poissonSummation_lattice`** — THE THEOREM:
  Σ_{ℓ∈L} f(v+ℓ) = (1/covol(L)) · Σ_{m∈L*} 𝓕f(m)·exp(2πi⟨v,m⟩)
  Proof: transport from standard-lattice Poisson via linear equivalence A.
  Under the log dictionary: THIS IS THE EXPLICIT FORMULA.

### Dim24/MainTheorem.lean (43 lines, read in full)
- **SpherePackingConstant_eq_leech_density** — optimality
- **MainTheorem** — optimality AND uniqueness: every optimal periodic
  packing is isometric to scaled Leech. Uses Uniqueness.RigidityClassify.

### Dim24/Uniqueness/LatticeInvariants.lean (83 lines, read in full)
Defines: EvenNormSq, Integral, Rootless, Unimodular on Submodule ℤ ℝ²⁴.
- **integral_of_evenNormSq** — even norms ⟹ integral (polarization)
- **leech_evenNormSq** — Leech has even squared norms
- **leech_rootless** — no nonzero v with ‖v‖²=2 (from leech_norm_lower_bound: ‖v‖≥2)
- **leech_unimodular** — covolume = 1 (from leech_covolume)

### Dim8/E8/Basic.lean (120 lines, read first 80)
- **E8Matrix** — explicit 8×8 matrix with rows forming E₈ basis
- **E8Matrix_unimodular** — det = 1
- **E8_integral, E8_integral_self** — integral and even lattice
- **E8Lattice, E8Packing** — as Lean objects
- **E8Packing_density** — π⁴/384

### ModularForms/Delta/Basic.lean (120 lines, read in full)
- **Δ = q·∏(1-qⁿ)²⁴** — explicit infinite product
- **Delta_eq_eta_pow** — Δ = η²⁴
- **Δ_ne_zero** — nonvanishing on ℍ (from eta_nonzero)
- **Discriminant_S_invariant, Discriminant_T_invariant** — modularity
- **Δ_S_transform** — Δ(-1/z) = z¹²·Δ(z)

### ModularForms/Eta.lean (130 lines, read in full)
- **η = exp(2πiz/24)·∏(1-exp(2πi(n+1)z))** — product definition
- **eta_nonzero_on_UpperHalfPlane** — η ≠ 0
- **eta_logDeriv** — logDeriv η = πI/12 · E₂
  Connects multiplicative (eta product) to additive (Eisenstein).
  RH analog: -ζ'/ζ = L(Λ,s) connects Euler product to von Mangoldt.
- **eta_DifferentiableAt_UpperHalfPlane** — differentiability
- **eta_equality** — S-transformation law

### ModularForms/JacobiTheta.lean (1300+ lines, read key sections)
Definitions: Θ₂ = Σexp(πi(n+½)²τ), Θ₃ = Σexp(πin²τ), Θ₄ = Σ(-1)ⁿexp(πin²τ).
H₂ = Θ₂⁴, H₃ = Θ₃⁴, H₄ = Θ₄⁴.

**Imaginary axis:**
- Θ₂_imag_axis_real, Θ₂_imag_axis_pos — real positive (Gaussian sum)
- Θ₄_imag_axis_real — real
- H₂_imag_axis_pos — positive (4th power of positive)
- H₄_imag_axis_pos — positive (from H₂ via S-transform)

**S and T actions (the modular structure):**
- H₂|T = -H₂ (sign from exp(πi/4)⁴ = -1)
- H₃|T = H₄, H₄|T = H₃ (T swaps Θ₃ ↔ Θ₄)
- H₂|S = -H₄ (via jacobiTheta₂_functional_equation)
- H₃|S = -H₃ (self-dual with sign)
- H₄|S = -H₂
- All invariant under Γ(2) generators α=T², β

**The Jacobi identity: H₂ + H₄ = H₃**
The fourth powers of the three theta functions are linearly dependent.

**Delta product: Δ = (H₂·H₃·H₄)²/256**
Proved by: thetaDeltaFun is a weight-12 cusp form with correct q-leading
coefficient, hence = Δ by dim S₁₂ = 1 (dimension formula).

These identities power the sign condition proof: G = H₂³(2H₂²+5H₂H₄+5H₄²)
uses the theta structure, and F = (E₂E₄-E₆)² uses the Eisenstein structure.
The FG inequalities connect the two through the Wronskian L₁₀.

### ModularForms/Derivative.lean (1329 lines, read in full)

**The D operator (line 36):** D F(z) = (2πi)⁻¹ · d/dz(F∘ofComplex)(z)

**Operator algebra (lines 79-288):** D_add, D_sub, D_mul (Leibniz),
D_sq, D_cube, D_smul, D_neg, D_const, D_differentiable. Full calculus.
D_qexp_term: D(a·qⁿ) = n·a·qⁿ (q·d/dq action on q-series).
D_qexp_tsum: D commutes with convergent q-series (termwise differentiation
via hasDerivAt_tsum_fun + uniform convergence bounds).

**Serre derivative (line 290):** serre_D k F = D F - (k/12)·E₂·F
serre_D_add, serre_D_sub, serre_D_smul, serre_D_mul (Leibniz with k₁+k₂).
Maps weight k to weight k+2.

**D_slash (line 400, 90 lines):** THE DERIVATIVE ANOMALY:
D(F|_k γ) = (DF)|_{k+2} γ - k·(2πi)⁻¹·(c/(cz+d))·(F|_k γ)
The anomaly involves E₂'s quasi-modular correction. Proved via
product rule + chain rule + Möbius derivative d/dz[(az+b)/(cz+d)] = 1/(cz+d)².

**E₂_slash (line 491):** E₂|_2 γ = E₂ + 12·(2πi)⁻¹·(c/(cz+d))
The quasi-modular transformation. E₂ is NOT modular — it picks up a
correction proportional to c/(cz+d).

**serre_D_slash_equivariant (line 522):**
serre_D k F |_{k+2} γ = serre_D k (F|_k γ)
THE Serre derivative IS equivariant. The E₂ correction in serre_D
EXACTLY CANCELS the anomaly in D_slash. This is WHY serre_D maps
modular forms to modular forms.

**deriv_resToImagAxis_eq (line 588):** d/dt F(it) = -2π·(DF)(it)
Chain rule on the imaginary axis.

**antiDerPos (line 634):** If DF > 0 on imaginary axis and F eventually > 0,
then F > 0 everywhere on imaginary axis. Proof: d/dt F(it).re < 0
(strictly decreasing), eventually positive → always positive.

**D_Delta_eq_E₂_mul_Delta (line 655):** D(Δ) = E₂·Δ
Proof: logDeriv(η²⁴) = 24·logDeriv(η) = 24·πI/12·E₂ = 2πI·E₂.

**antiSerreDerPos (line 704):** THE KEY TOOL.
If serre_D k F > 0 on imaginary axis and F eventually > 0,
then F > 0 everywhere on imaginary axis.
Proof: integrating factor Δ^{-k/12} converts Serre derivative to
ordinary D-derivative, then apply antiDerPos.
THIS proves L₁₀ > 0 → FmodG_antitone → the sign conditions.

**The Ramanujan equations (lines 1047-1329):**
- ramanujan_E₂': serre_D 1 E₂ = -(1/12)·E₄
  Proof: package as weight-4 modular form, limit -(1/12) at ∞,
  hence = -(1/12)E₄ by Liouville (dim M₄ = 1).
- ramanujan_E₄': serre_D 4 E₄ = -(1/3)·E₆
- ramanujan_E₆': serre_D 6 E₆ = -(1/2)·E₄²
- ramanujan_E₂: D E₂ = (1/12)(E₂²-E₄)
- ramanujan_E₄: D E₄ = (1/3)(E₂E₄-E₆)
- ramanujan_E₆: D E₆ = (1/2)(E₂E₆-E₄²)

For d=32: the Serre derivative and antiSerreDerPos machinery carry
over unchanged. The Ramanujan equations at weight 16 would express
D(E₁₆) in terms of weight-18 combinations. The key: the constant
c₃₂ = lim F₃₂/G₃₂ would be computed by the same limit argument
as FmodG_rightLimitAt_zero.

### What we SHOULD use (not yet connected)
- `poissonSummation_lattice` — already documented above, THE bridge
- `FG_inequality_1`, `FG_inequality_2` — THE sign conditions (F+cG>0, F-cG<0 with c=18/π²)
- `A_neg` — A(t) < 0 for t > 0 (sign condition for g nonpos)
- `B_pos` — B(t) > 0 for t > 0 (sign condition for Fourier g nonneg)
- `g_nonpos_of_norm_sq_ge_two` — g(x).re ≤ 0 for ‖x‖²≥2
- `fourier_g_nonneg` — (𝓕g)(x).re ≥ 0 for all x
- `FmodG_antitone` — F/G is decreasing on (0,∞) — THE monotonicity
- `FmodG_rightLimitAt_zero` — F/G → 18/π² as t→0⁺ — THE limiting constant
- `Delta_imag_axis_pos` — Δ positive on imaginary axis
- `F_pos`, `G_pos` — F and G positive on imaginary axis
- `E₄_S_transform`, `E₆_S_transform` — S-transformation laws
- `Ek_q_exp` — general Eisenstein q-expansion for any even weight k ≥ 4
- `E_k_q_expansion` — full q-expansion with σ_{k-1} coefficients
- `sigma_bound` — σ_k(n) ≤ n^{k+1}
- `Delta_eq_eta_pow` — Δ = η²⁴
- `eta_nonzero_on_UpperHalfPlane` — η(z) ≠ 0
- `eta_logDeriv` — log derivative of η = πi/12 · E₂
- `jacobi_identity` — H₂ + H₄ = H₃
- `Delta_eq_H₂_H₃_H₄` — Δ = H₂·H₃·H₄ product
- `ramanujan_E₂`, `ramanujan_E₄`, `ramanujan_E₆` — Ramanujan equations (Serre derivatives)
- `D_Delta_eq_E₂_mul_Delta` — D(Δ) = E₂·Δ
- `SL2Z_generate` — SL₂(ℤ) = ⟨S, T⟩
- `dim_gen_cong_levels` — dimension formula for congruence subgroup levels
- `Delta_q_exp_two` — Δ[q²] = -24 (= τ(2))
- `bernoulli'_six` — B'₆ = 1/42

### The d=32 path via SP
The d=8 proof goes: define g = (πI/8640)·a - (I/(240π))·b, prove A(t)<0 and B(t)>0
via F+cG>0 and F-cG<0 with c=18/π², then feed into LinearProgrammingBound.

For d=32: same structure with weight-16 modular forms replacing weight-4.
- F₃₂, G₃₂ from E₁₆ and Δ·E₄ (weight 16)
- c₃₂ = lim F₃₂/G₃₂ as t→0⁺ (analogous to 18/π²)
- The monotonicity FmodG_antitone carries over (same Serre derivative argument)
- The sign conditions follow from the same pattern

## RiemannHypothesisCurves (ref, v4.26, sorry-free)

### Main theorem
`riemann_hypothesis_hec` — |q - #{y²=f(x)}| < 5m√q
Full Stepanov proof, 641 lines, sorry-free.

### The proof chain (read in full)

**HasseDerivatives.lean** (628 lines):
- `hasseDerivOp F k` — the k-th Hasse derivative operator on Polynomial F
- `hasseLeibniz_general` — generalized Leibniz rule for Hasse derivs of
  products of r polynomials (the multivariate chain rule)
- `hasseDerivOp_X_sub_C_pow` — D^k((X-a)^r) = C(r,k)·(X-a)^{r-k}
  (the binomial formula for Hasse derivatives)
- `hasseDerivOp_pow_dvd` — g^{r-k} | D^k(g^r) (divisibility)
- `hasseDerivOp_mul_pow_dvd` — g^{r-k} | D^k(f·g^r) (with extra factor)
- `hasse_formulas` — combines above with degree bounds on the quotient
- `hasse_divisibility` — THE KEY LEMMA: if D^k(f)(a) = 0 for all k < ℓ,
  then (X-a)^ℓ | f. Proved via Taylor expansion at a.

**StepanovAuxiliary.lean** (450+ lines, read in full):
- `auxiliary_derivatives` (lines 1-149) — decomposes D^k(f^ℓ·r_j) =
  rjk·f^{ℓ-k} and D^k(f^{ℓ+c}·s_j) = sjk·f^{ℓ+c-k} with degree
  bounds deg(rjk), deg(sjk) ≤ d + k(m-1). Heavy WithBot arithmetic
  tracking degrees through division.
- `hasseDerivOp_mul_Xqpow` (lines 151-280) — THE FROBENIUS COMMUTATION:
  D^k(P·X^{jq}) = D^k(P)·X^{jq} when k < q. Proof: C(jq, i) = 0 in F
  for 0 < i < q because (1+X)^q = 1+X^q in char p (the intermediate
  binomial coefficients vanish). This is the characteristic-p magic that
  makes Stepanov work — it has NO analog over ℝ/ℂ. Under the log
  dictionary, the analog is: Poisson summation commutes with
  differentiation (which holds by Fubini, without char-p).
- `stepanov_form` (lines 282-450) — assembles: D^k(R) = f^{ℓ-k} ·
  Σ_j(rjk_j + sjk_j·f^c)·X^{jq}. Factors out f^{ℓ-k}, uses the
  Frobenius commutation. The exponent identity ℓ+c-k = c+(ℓ-k) is
  proved by careful natural number subtraction.

**StepanovSystem.lean** (1000 lines, read in full):

The linear system construction and existence proof.

*Dimension counting (lines 1-570):*
- `stepanov_sigma_degree_bound_fin` — degree of sigma-sum ≤ J-1+d+k(m-1)
- `stepanov_system_constraint_count` — Σ_{k<ℓ}(J+d+k(m-1)) constraints,
  bounded by ℓJ + ℓd + ℓ(ℓ-1)(m-1)/2 (Gauss sum formula for k(m-1))
- `stepanov_monotone_in_J` — the dimension gap is monotone in J
- `stepanov_twoD_sub_ell_pos` — 2d - ℓ + 2 > 0 (positivity check)
- `stepanov_system_dimension_inequality_nat` — 2J·⌈(q-m)/2⌉ > B
  (the dimension of the solution space exceeds the constraint count)
- `exists_nonzero_solution_of_finrank_lt` — THE LINEAR ALGEBRA:
  if finrank(W) < finrank(V) then ∃ v ≠ 0 with L(v) = 0.
  Proof: ker(L) ≠ ⊥ because finrank(range L) ≤ finrank(W) < finrank(V)
  and finrank(V) = finrank(range L) + finrank(ker L).
- `stepanov_dimension_inequality_ceil` — specializes to our parameters

*The Hasse quotient map (lines 640-760):*
- `stepanovHasseQuotMap` — the LINEAR MAP sending polynomial p to
  D^k(p·f^r) / f^{r-k}. Defined via EuclideanDomain.div after
  proving divisibility (hasseDerivOp_mul_pow_dvd).
- `stepanovHasseQuotMap_mul` — Q(p)·f^{r-k} = D^k(p·f^r) (reconstruction)
- `stepanovHasseQuotMap_eq_div` — Q(p) = D^k(p·f^r) / f^{r-k} (definition)
- `stepanovHasseQuotMap_natDegree_le` — deg(Q(p)) ≤ d + k(m-1)
- `finrank_stepanov_constraint_space` — finrank(W) = Σ(J+d+k(m-1))

*The existence theorem (lines 762-998):*
- `stepanov_system_has_solution` — THE MAIN THEOREM. Constructs:
  V = Fin(2J) → degreeLT(d+1) (solution space: pairs (r_j, s_j))
  W = ∀ k:Fin ℓ, degreeLT(J+d+k(m-1)) (constraint space)
  L : V →ₗ W (the sigma-map: sends (r_j,s_j) to the Hasse quotient sums)
  Then: dim(W) < dim(V) → ker(L) ≠ 0 → extract nonzero (r_j, s_j).
  
  The sigma-map (lines 812-816): for each k, sum over j of
  (rjk_j + a·sjk_j)·X^j where rjk_j = D^k(f^ℓ·r_j)/f^{ℓ-k}.
  
  Degree bound (lines 817-845): sigma_k has degree ≤ J-1+d+k(m-1)
  (uses stepanov_sigma_degree_bound_fin + stepanovHasseQuotMap_natDegree_le)
  
  Extraction (lines 880-916): from kernel vector v, define r_j and s_j
  as ℕ → Polynomial F by projecting v onto the left/right Fin(J) blocks.
  Nonzero: if all (r_j,s_j)=0 then v=0, contradiction.
  Degree: each r_j, s_j has degree ≤ d (from degreeLT(d+1) membership).
  
  Vanishing (lines 916-998): L(v) = 0 means sigma_k evaluated at any
  curve point x gives 0. 52 lines of careful sum-rewriting to connect
  the abstract linear map output to the concrete Hasse derivative
  evaluation at field elements.

- `stepanov_constructed_nonzero` (line 1000) — wrapper that combines
  `stepanov_system_has_solution` with `stepanov_nonzero` to get R ≠ 0

**StepanovVanishing.lean** (59 lines, read in full):
- `stepanov_vanishing_roots` — if f(x) = 0 then D^k(f^ℓ · g)(x) = 0
  for all k < ℓ. Proof: f^{ℓ-k} | D^k(f^ℓ·g), and f(x)=0 kills f^{ℓ-k}.
- `stepanov_vanishing_nonzeros` — if f(x)≠0 and f(x)^c = a, then
  D^k(R)(x) = 0. Uses the Frobenius identity x^q = x (FiniteField.pow_card)
  to simplify X^{jq} terms, then applies the system's vanishing condition.

**StepanovNonSquare.lean** (549 lines, key theorems read):
- `stepanov_square_from_eq` — if f = g², extract g from the polynomial
- `stepanov_nonzero_shift_preserves` — nonzero-ness preserved under shifts
- `coefficient_transformation_shift` — coefficient bookkeeping for shifts
- `triangular_inversion_shift` — triangular system inversion
- `stepanov_nonzero_frobenius_mod` — Frobenius reduction modulo char p
- `stepanov_nonzero` — R is nonzero when f is nonsquare over the
  algebraic closure. THE KEY: if R = 0 then f would be a perfect square,
  contradicting the hypothesis. This is where the nonsquare condition
  enters — it's used ONCE, here, and nowhere else in the proof.

**StepanovDegreeBounds.lean** (58 lines, read in full):
- `stepanov_polynomial_natDegree_le` — deg(R) ≤ ℓm + d + cm + (J-1)q
  Proof: deg(f^ℓ) ≤ ℓm, each term (r_j + s_j·f^c)·X^{jq} has degree
  ≤ d + cm + jq, the sum over j < J has max degree at j = J-1.

**StepanovPolynomial.lean** (283 lines, read in full):
- `S_a` — the set {x : f(x)=0 or f(x)^c = a} (the evaluation set)
- `stepanov_polynomial` — THE ASSEMBLY: constructs R = f^ℓ · Σ_j((r_j +
  s_j·f^c)·X^{jq}) and proves: (1) R≠0, (2) deg(R) < mq + ℓq/2 + ℓ²m,
  (3) D^k(R)(x) = 0 for all x ∈ S_a, all k < ℓ.
  The degree bound uses careful rational arithmetic: parameter
  J = ⌈ℓ/2 + ℓ²m/q⌉ controls the number of terms, and the core bound
  core < mq follows from 6(mq - B₂) = q(m-3) + 3(m-2) > 0 (needs m≥3).

**RiemannHypothesisHEC.lean** (641 lines, read in full):
- `hasse_vanishing_card_bound` — if R vanishes to order ℓ at all points
  of S, then |S| ≤ deg(R)/ℓ. THE COUNTING ARGUMENT: Hasse divisibility
  gives (X-a)^ℓ | R for each a ∈ S, pairwise coprime → ∏(X-a)^ℓ | R,
  so |S|·ℓ ≤ deg(R).
- `ceil_sqrt_le_div_three` — ⌈√q⌉ ≤ q/3 for q ≥ 15
- `riemann_hypothesis_stepanov_bound` — |S_a| < q/2 + 2m·⌈√q⌉ per shift
  (composition: stepanov_polynomial + hasse_vanishing_card_bound + degree bound)
- `riemann_hypothesis_upper_bound` — N < q + 4m·⌈√q⌉ (each curve point
  projects to S_1, with ≤ 2 preimages per fiber → N ≤ 2|S_1|)
- `curve_count_ge_two_times_N1` — N ≥ 2·|{x : f(x)^c = 1, f(x)≠0}|
  (each nonzero square has exactly 2 square roots; fiber counting)
- `partition_N1_eq_q_sub_S_neg1` — |{f(x)^c=1}| = q - |S_{-1}|
  (Euler criterion partition: f(x)^{(q-1)/2} = ±1 or 0)
- `riemann_hypothesis_lower_bound` — N > q - 4m·⌈√q⌉ (from upper bound
  on S_{-1} via the same Stepanov method with shift a=-1)
- `riemann_hypothesis_hec` — combines upper+lower into |q-N| < 5m√q
  (the 5 comes from 4m·⌈√q⌉ ≤ 4m·(√q+1) < 5m·√q when q > 6m)

The char=2 case is handled separately: the Frobenius endomorphism gives
a bijection {(x,y) : y²=f(x)} ≃ F_q, so N = q exactly and |q-N| = 0.

### Connection to the proof chain
The Weil bound IS the function-field RH via the Bombieri-Stepanov method.
The degree constraint on R = the LP sign condition (polynomial can't be too
large). The vanishing at curve points = the LP equality case (function
vanishes at lattice points). Under the log dictionary: Stepanov over F_q
becomes Cohn-Elkies over ℝ^d. The counting |S| ≤ deg(R)/ℓ becomes the
LP bound SpherePackingConstant ≤ f(0)/𝓕f(0).

## strongpnt (ref, v4.21, sorry-free, 1077+ lemmas)

### PNT3_RiemannZeta.lean (650 lines, read in full)

The zeta ratio identity and the zeta lower bound.

**The Euler product chain:**
- `p_s_abs_1` — |p⁻ˢ| < 1 for Re(s) > 1 (the fundamental estimate)
- `zetaEulerprod` — ζ(s) = ∏'_p (1-p⁻ˢ)⁻¹, wraps Mathlib
- `one_minus_p_s_neq_0` — 1-p⁻ˢ ≠ 0 (from |p⁻ˢ| < 1)
- `abs_zeta_prod_prime` — |ζ(s)| = ∏'_p |1-p⁻ˢ|⁻¹

**The zeta ratio identity (THE Liouville connection, receipt 155):**
- `zeta_ratio_prod` — ζ(2s)/ζ(s) as ratio of two Euler products
- `prod_of_ratios_simplified` — ratio of ∏a/∏b = ∏(a/b) via ℂˣ units
  group (the key algebraic step: lift to units, divide, project back)
- `ratio_invs` — (1-z²)⁻¹/(1-z)⁻¹ = (1+z)⁻¹ when |z|<1
  (uses diff_of_squares: 1-z² = (1-z)(1+z))
- `zeta_ratio_identity` — **ζ(2s)/ζ(s) = ∏'_p (1+p⁻ˢ)⁻¹** for Re(s)>1
  This IS the Liouville Dirichlet series Σλ(n)/nˢ = ζ(2s)/ζ(s) seen
  through the Euler product. Receipt 155 uses this to show: finite
  Euler products are blind to ζ-zeros (the structural reason the
  fixed-S theorem is provable).

**The zeta lower bound:**
- `abs_term_inv_bound` — per-prime: (1+p^{-3/2})⁻¹ ≤ |1-p^{-(3/2+it)}|⁻¹
- `multipliable_positive_inv_powers` — ∏(1+p^{-r})⁻¹ converges for r>1
  (via summability of log series)
- `abs_zeta_inequality` — product inequality via NNReal lifting (65 lines
  of careful NNReal↔ℝ conversion to use ordered product comparison)
- `abs_zeta_ratio_eval` — |ζ(3)/ζ(3/2)| = ∏_p (1+p^{-3/2})⁻¹ (real)
- `zeta_lower_bound` — **|ζ(3)/ζ(3/2)| ≤ |ζ(3/2+it)| for all t**
  This is a uniform lower bound on ζ on the line Re=3/2.

**NNReal machinery (lines 415-517):** Careful lifting of product
inequalities from ℝ to NNReal and back. `multipliable_real_to_nnreal`,
`nnreal_coe_tprod_eq_tprod_coe`, `nnreal_tprod_le_coe`. This handles
comparing infinite products of positive reals via the ordered topology.

### PNT5_Strong.lean (read first 100 lines)
- `ChebyshevPsi` — ψ(x) = Σ_{n≤x} Λ(n) (definition)
- `LogDerivativeDirichlet` — -ζ'/ζ(s) = Σ Λ(n)/nˢ for Re(s)>1
  (wraps Mathlib's `LSeries_vonMangoldt_eq_deriv_riemannZeta_div`)
- `SmoothedChebyshev` — the smoothed ψ via Mellin inversion
- `lem_abelSummation` — Abel summation (summation by parts)

### ZetaZeroFree.lean
- `ZetaNoZerosOn1Line'` — ζ(1+it) ≠ 0 for all t ∈ ℝ
- `ZetaNoZerosInBox'` — zero-free region: ∃σ<1, ζ(σ'+it)≠0 for σ'≥σ,|t|≤T

### Connection to the proof chain
- `zeta_ratio_identity` IS receipt 155's structural point. At finite S,
  P_S(s) = ∏_{p∈S}(1+p⁻ˢ)⁻¹ is pole-free everywhere — no critical
  zeros. The zeros are a pure S→∞ emergence.
- `LogDerivativeDirichlet` IS our σ-localization
- `lem_abelSummation` IS the tool for the D(H)↔R_mix seam (summation
  by parts transfers the polylog bound through smooth positive weights)
- `zeta_lower_bound` gives quantitative control on ζ away from Re=1
- The Strong PNT IS the one-loop statement formalized

## Mathlib (imported, v4.28)

### LSeries (all in NumberTheory/LSeries/)
- `vonMangoldt_nonneg` — Λ(n) ≥ 0 (our OS-3)
- `LSeries_vonMangoldt_eq` — L(Λ,s) = -ζ'/ζ (our σ-localization)
- `LSeries_vonMangoldt_eq_deriv_riemannZeta_div` — same, sharper form
- `LSeries_positive` — nonneg coefficients + a₁>0 → positive L-value
- `riemannZeta_ne_zero_of_one_le_re` — ζ≠0 for Re≥1
- `riemannZeta_eulerProduct` — Euler product (Tendsto form)
- `riemannZeta_eulerProduct_hasProd` — HasProd form
- `riemannZeta_eulerProduct_tprod` — tprod form
- `completedRiemannZeta_one_sub` — functional equation ξ(1-s)=ξ(s)
- `riemannZeta_zero` — ζ(0) = -1/2
- `riemannZeta_two` — ζ(2) = π²/6
- `riemannZeta_neg_nat_eq_bernoulli` — ζ(-k) = Bernoulli values
- `riemannZeta_neg_two_mul_nat_add_one` — trivial zeros
- `MellinEqDirichlet.hasSum_mellin` — Mellin = Dirichlet series
- `DirichletCharacter.LSeries_eulerProduct` — Euler product for Dirichlet L-functions
- `LFunction_eq_LSeries` — L-function = L-series for Re>1
- `differentiableAt_LFunction` — L-functions are differentiable
- Chebyshev: `psi_nonneg`, `psi_mono`, `Nat.Primes.not_summable_one_div`

### Complex Analysis
- `norm_le_of_forall_mem_frontier_norm_le` — maximum modulus principle
- `norm_eqOn_of_isPreconnected_of_isMaxOn` — constant modulus on connected open

### Golden Ratio (NumberTheory/Real/GoldenRatio)
- `goldenRatio_sq` — φ²=φ+1
- `goldenRatio_mul_goldenConj` — φψ=-1
- `goldenRatio_add_goldenConj` — φ+ψ=1
- `goldenRatio_sub_goldenConj` — φ-ψ=√5
- `goldenRatio_irrational`

### Riemannian Geometry (Geometry/Manifold/Riemannian/)
- `IsRiemannianManifold` — class definition
- Basic tangent space norms, energy integrals
- No Ricci flow or curvature tensor yet

### Adeles (NumberTheory/NumberField/)
- `AdeleRing` — the adele ring of a number field
- `InfiniteAdeleRing` — infinite adeles
- `FiniteAdeleRing` — finite adeles
