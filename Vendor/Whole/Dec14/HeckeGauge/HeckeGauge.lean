import Vendor.Whole.Dec14.HeckeAngleLaw.HeckeAngleLaw
import Vendor.Whole.Dec14.FrobeniusCouplings.FrobeniusCouplings
import Vendor.Nov11.IharaKM
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# HeckeGauge: the gauge theory whose class law is the Hecke angle law

Tom, 2026-12-14: "put it all in the tree".

`RH.HeckeAngleLaw` proves that the Hecke angle law of the `(q + 1)`-regular tree (Kesten–McKay; Serre's `p`-adic
Plancherel measure) is the `SU(2)` class law with one adjoint letter of fugacity `r = 1/q`:
`μ_q = (1 − r²) · Haar / det_adj(1 − rV)`, with letter `1 − 2r cos 2θ + r² = (1 − r)² + 4r sin²θ`. Here that law is read
as a gauge theory, in five parts.

1. **Kazakov–Migdal on a cycle** (`RH.IharaKM`'s graph model, Matsuura–Ohta arXiv:2204.06424). With adjoint links
   `U ⊗ U†` at the diagonal torus element `diag(e^{iθ}, e^{−iθ})` (`torus`, `linkAd_torus`) and Matsuura–Ohta's tuning
   `m² = 1 + (deg − 1)u²`, the gKM operator `M − uA_U` is diagonal over the four adjoint phases `0, 2θ, −2θ, 0`, and
   * on the one-loop graph `C₁` (`km_loop_eq`, `km_loop_det`): `det(M − uA_U) = ((1 − r)² letter(r, θ))²`, `r = u`;
   * on the two-site cycle `C₂` with link angles `a`, `b` (`km_two_eq`, `km_two_det`):
     `det(M − uA_U) = ((1 − r)² letter(r, a + b))²`, `r = u²`; only the holonomy `a + b` enters;
   * through `RH.IharaKM.gKM_unitary_vendored` the same numbers are the extended Ihara determinants
     `det(1 − uW_U) = ζ_G(u; U)⁻¹` (`loop_ihara`, `two_ihara`);
   * so `law r = Haar · (1 + r)(1 − r)² · det(M − uA_U)^{−1/2}` (`law_eq_km_loop`, `law_eq_km_two`), and the Hecke angle
     law is this at `r = 1/q` (`plancherel_eq_km_loop` at `u = 1/q`, `plancherel_eq_km_two` at `u = q^{−1/2}`).
   * **Ihara–Bass in the hopping variable** (`ihara_factor_hopping`): `1 − uλ + qu² = (1 + qu²)(1 − zλ)`,
     `z = u/(1 + qu²)`. The vacuum's factor `(1 − u)(1 − qu)` vanishes at the Ihara pole `u = 1/q`
     (`vacuum_factor_pole`), where `z = 1/(q + 1) = κ_c` (`hopping_at_pole`), the critical surface of
     `RH.FrobeniusCouplings` at one prime (`pole_cusp_gap_hopping`). There every Ramanujan cusp mode has
     `1 − λ/q + 1/q = (q + 1 − λ)/q ≥ (√q − 1)²/q` (`cusp_factor_pole`, `cusp_gap_pole`), the boost against the rotation
     (`cusp_factor_pole_boost`).
2. **The Hecke weight as a plaquette action** (`weight`, `action`). `μ_q = Haar · w` with `w = (1 + r)/letter`
   (`law_eq_haar_mul_weight`, `plancherel_eq_haar_mul_weight`), and
   * `w = Σ_j r^j χ_{2j}(θ)`, absolutely convergent at every angle for `|r| < 1` (`hasSum_weight`, from the partial sums
     `letter_mul_partialSum`);
   * the normalised coefficients `⟨χ_k⟩/(k + 1)` are `q^{−j}/(2j + 1)` at `k = 2j` and `0` at odd `k`, all `≥ 0`
     (`normCoeff_even`, `normCoeff_odd`, `normCoeff_nonneg`); the top one is spin 1, `1/(3q)` (`normCoeff_two`,
     `normCoeff_le_two`), and every nontrivial one is below `1/3` at every `q > 1` (`normCoeff_lt_third`): never weak
     coupling;
   * `w` is blind to the centre, `w(π − θ) = w(θ)` (`weight_pi_sub`), a function of the adjoint character alone,
     `w = (1 + r)/(1 + r + r² − r χ_adj)` (`weight_eq_adjoint`): an `SO(3)` theory;
   * **the 2D strip in character space** (`stripEigen`, `strip_gap`, `stripEigen_le`, `stripEigen_odd`): with sector
     eigenvalues `c_k^L` for `L` plaquettes, the trivial sector is `1`, the odd sectors `0`, every nontrivial sector at
     most the spin-1 one, and `log(λ₀/λ₂) = L log(3q)`.
3. **The class-route core with the Hecke link law** (ym_gap's `ClassDefect`, cited). The top letter is `a = 1/(3q)`
   (`abs_normCoeff_le_topLetter`), `a² ≤ κ = 4q/(q + 1)²` for `q ≥ 1` (`topLetter_sq_le_kappa`), so
   `max(κ, a²) = κ = sech² η` (`rate_eq`). Hence `ρ² ≤ max(κ, a²)` forces `ρ ≤ sech η` (`rho_le_sech`), a mass
   `−log ρ ≥ log cosh η` (`log_cosh_le_mass`), and no correlation slower than `sech η` (`not_slow`). ym_gap's decay rate
   `−½ log max(max(κ, a²), ½)` is at most `log cosh η` (`decayRate_le_log_cosh`), equal to it when `(q + 1)² ≤ 8q`
   (`decayRate_eq_log_cosh`; `q = 2, 3, 5`) and `½ log 2` when `8q ≤ (q + 1)²` (`decayRate_floor`; `q = 7`).
4. **The swing of the weight** (`hecke_weight_mem`, `hecke_weight_min`, `hecke_weight_max`): `μ_q/Haar` ranges over
   `[q/(q + 1), q(q + 1)/(q − 1)²]`, attained at `θ = π/2` and `θ = 0`; the ratio is `coth² η` (`hecke_swing`). With
   `K = ½ log coth η` (`dualCoupling`), `tanh K = 1/q` (`tanh_dualCoupling`), the ratio is `e^{4K}`
   (`hecke_swing_exp`), and the action swings by `4K` (`hecke_action_swing`).
5. **Colour, the cheap parts.** The rank-2 vacuum is the boost's spin-1 character: `q² + q + 1 = q χ₂(η) =
   q(1 + 2 cosh 2η)` (`rank2_vacuum`, `rank2_vacuum_cosh`). The centre `ω = e^{2πi/3}` of `SU(3)` (`centreSU3`) leaves
   each adjoint letter factor `1 − r z_i/z_j` unchanged (`adjoint_letter_centre`) and multiplies a monomial of degree
   `d` by `ω^d` (`monomial_centre`); a function of triality `t` with `3 ∤ t` has zero average against any law the centre
   fixes (`integral_eq_zero_of_twist`, `zero_triality`). The `SU(2)` case, centre `−1` and the odd moments, is
   `RH.HeckeAngleLaw.moment_odd`.

What is not proved here. The cycle `C_n` for general `n` (`r = uⁿ`) is checked numerically only (receipt
`2026-12-14_hecke_gauge`); `C₁` and `C₂` are proved. The Gaussian integral over the scalars and the Haar integral over the
links are not formalised (as in `RH.IharaKM`); a general `SU(2)` element enters only through its torus angle. That the 2D
strip transfer matrix acts on the spin-`k/2` sector by `c_k` per plaquette is the standard 2D character expansion
(Migdal 1975; Drouffe–Zuber 1983), cited: here only its character-space arithmetic is proved. ym_gap's
`ClassDefect.rateL_ge_of_slow` (`ρ² ≤ max(κ, a²)` for a class model) is cited, not imported; here is its real-number core
with the Hecke letter. The `SU(3)` one-letter partition function `1/((1 − r²)(1 − r³))` and its moments are computed
numerically (receipt `2026-12-14_su3_letter`), not proved: they need Weyl integration on the 2-torus.

Sources: `new-physics/thesis_final` Chapter 9 §9.6 (`09_strong_yangmills_qed_precision/chapter.md`, lines 3926–3934:
Matsuura–Ohta's tuned graph Kazakov–Migdal model as a matrix-weighted extended Ihara zeta), Chapter 5 §5.5.5 item (xxvi)
(`05_brandt_hamiltonian/chapter.md`, lines 4577–4618: the Plancherel measure as the one-adjoint-letter integrand),
Chapter 9 §9.3.7 (lines 898–918: the critical hopping `κ_c = 1/(q + 1)` and the cusp Hessians). Imports `RH.HeckeAngleLaw`,
`RH.FrobeniusCouplings`, `RH.IharaKM` and Mathlib, at rh-lean's pin.
-/

set_option autoImplicit false

namespace RH.HeckeGauge

open Real RH.BoostRotation RH.ClassGaugeBridge RH.HeckeAngleLaw Filter Topology

/-! ## 1. Kazakov–Migdal on a cycle -/

section Cycle

open Matrix RH.IharaKM

/-- The signs of the two torus weights: `+1, −1`. -/
noncomputable def torusSign : Fin 2 → ℝ := ![1, -1]

/-- **The diagonal torus element** `diag(e^{iθ}, e^{−iθ})` of `SU(2)`. -/
noncomputable def torus (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i => Complex.exp ((torusSign i * θ : ℝ) * Complex.I)

/-- The phases of the adjoint link `U ⊗ U†` at the torus element: `(s_i − s_j) θ`, that is `0, 2θ, −2θ, 0`. -/
noncomputable def adjPhase (θ : ℝ) (ij : Fin 2 × Fin 2) : ℝ := (torusSign ij.1 - torusSign ij.2) * θ

theorem star_exp_I (x : ℝ) : star (Complex.exp (x * Complex.I)) = Complex.exp ((-x : ℝ) * Complex.I) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I]

theorem exp_I_mul_exp_neg_I (x : ℝ) :
    Complex.exp (x * Complex.I) * Complex.exp ((-x : ℝ) * Complex.I) = 1 := by
  rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero

theorem torus_mem_unitary (θ : ℝ) : torus θ ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, torus, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1; funext i
  simp only [Pi.star_apply, star_exp_I]
  exact exp_I_mul_exp_neg_I _

/-- The torus element has determinant `1`: it lies in `SU(2)`. -/
theorem torus_det (θ : ℝ) : (torus θ).det = 1 := by
  rw [torus, det_diagonal, Fin.prod_univ_two]
  simp only [torusSign, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_one_mul]
  exact exp_I_mul_exp_neg_I θ

/-- **The adjoint link at the torus element is diagonal**, with the phases `e^{i(s_i − s_j)θ}`. -/
theorem linkAd_torus (θ : ℝ) :
    linkAd (torus θ) = diagonal fun ij => Complex.exp ((adjPhase θ ij : ℝ) * Complex.I) := by
  unfold linkAd torus
  rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_kronecker_diagonal]
  congr 1; funext ij
  simp only [Pi.star_apply, star_exp_I, ← Complex.exp_add, adjPhase]
  congr 1; push_cast; ring

/-- The inverse of a diagonal matrix of phases is the diagonal of the opposite phases. -/
theorem diagonal_exp_inv {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : ι → ℝ) :
    (diagonal fun i => Complex.exp ((φ i : ℝ) * Complex.I))⁻¹ =
      diagonal fun i => Complex.exp ((-φ i : ℝ) * Complex.I) := by
  apply inv_eq_right_inv
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  exact exp_I_mul_exp_neg_I _

theorem linkAd_torus_inv (θ : ℝ) :
    (linkAd (torus θ))⁻¹ = diagonal fun ij => Complex.exp ((-adjPhase θ ij : ℝ) * Complex.I) := by
  rw [linkAd_torus, diagonal_exp_inv]

/-- **The one-loop graph**: one site, one link from it to itself; the cycle `C₁`, degree `2`. -/
def loopGraph : Graph Unit Unit := ⟨fun _ => (), fun _ => ()⟩

theorem deg_loopGraph (v : Unit) : deg loopGraph v = 2 := by
  simp [deg, loopGraph]

/-- On a phase `e^{iφ}`: `1 + u² − u(e^{iφ} + e^{−iφ}) = 1 − 2u cos φ + u²`. -/
theorem phase_entry (u φ : ℝ) :
    1 + ((2 : ℂ) - 1) * (u : ℂ) ^ 2 -
        u * (Complex.exp (φ * Complex.I) + Complex.exp ((-φ : ℝ) * Complex.I)) =
      ((1 - 2 * u * cos φ + u ^ 2 : ℝ) : ℂ) := by
  have h := Complex.two_cos (φ : ℂ)
  push_cast
  linear_combination (u : ℂ) * h

/-- **The gKM operator on the loop at the torus element is diagonal**: at the tuning `m² = 1 + u²`,
`M − uA_U = diag(1 − 2u cos φ + u²)` over the four adjoint phases `φ ∈ {0, 2θ, −2θ, 0}`. -/
theorem km_loop_eq (u θ : ℝ) :
    kmMass (κ := Fin 2 × Fin 2) loopGraph (u : ℂ) - (u : ℂ) • A loopGraph (fun _ => linkAd (torus θ)) =
      diagonal fun iv : (Fin 2 × Fin 2) × Unit => ((1 - 2 * u * cos (adjPhase θ iv.1) + u ^ 2 : ℝ) : ℂ) := by
  ext ⟨i, v⟩ ⟨j, w⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, A_apply_vendored, linkAd_torus_inv, linkAd_torus]
  rcases v with ⟨⟩
  rcases w with ⟨⟩
  by_cases hij : i = j
  · subst hij
    simp only [kmMass, diagonal_apply, deg_loopGraph, and_self, if_true,
      Finset.univ_unique, Finset.sum_singleton, smul_eq_mul, Nat.cast_ofNat]
    rw [← phase_entry]
  · have h2 : ((i, ()) : (Fin 2 × Fin 2) × Unit) ≠ (j, ()) := fun h => hij (Prod.ext_iff.1 h).1
    simp [kmMass, hij, h2, loopGraph]

/-- **Kazakov–Migdal on the loop**: at the diagonal torus element and Matsuura–Ohta's tuning,
`det(M − uA_U) = ((1 − u)² (1 − 2u cos 2θ + u²))²`. -/
theorem km_loop_det (u θ : ℝ) :
    (kmMass (κ := Fin 2 × Fin 2) loopGraph (u : ℂ) - (u : ℂ) • A loopGraph (fun _ => linkAd (torus θ))).det =
      (((1 - u) ^ 2 * letter u θ) ^ 2 : ℝ) := by
  rw [km_loop_eq, det_diagonal]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_two, Finset.univ_unique, Finset.prod_singleton, adjPhase,
    torusSign, Matrix.cons_val_zero, Matrix.cons_val_one]
  unfold letter
  push_cast
  have h1 : Complex.cos (((1 : ℂ) - 1) * θ) = 1 := by simp
  have h2 : Complex.cos (((-1 : ℂ) - (-1)) * θ) = 1 := by simp
  have h3 : Complex.cos (((1 : ℂ) - (-1)) * θ) = Complex.cos (2 * θ) := by ring_nf
  have h4 : Complex.cos (((-1 : ℂ) - 1) * θ) = Complex.cos (2 * θ) := by
    rw [show ((-1 : ℂ) - 1) * θ = -(2 * θ) by ring, Complex.cos_neg]
  rw [h1, h2, h3, h4]
  ring

/-- **The extended Ihara zeta of the loop at the torus element**, through `RH.IharaKM.gKM_unitary_vendored`:
`ζ(u; U)⁻¹ = det(1 − uW_U) = ((1 − u)² (1 − 2u cos 2θ + u²))²`. -/
theorem loop_ihara (u θ : ℝ) (hu : 1 - u ^ 2 ≠ 0) :
    (1 - (u : ℂ) • W loopGraph (fun _ => linkAd (torus θ))).det = (((1 - u) ^ 2 * letter u θ) ^ 2 : ℝ) := by
  have hu' : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hu
  have h := gKM_unitary_vendored loopGraph (fun _ => torus θ) (fun _ => torus_mem_unitary θ) (u : ℂ) hu'
  rw [km_loop_det] at h
  simp only [Fintype.card_unit] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ hu') h).symm

theorem km_loop_det_re (u θ : ℝ) :
    (kmMass (κ := Fin 2 × Fin 2) loopGraph (u : ℂ) - (u : ℂ) • A loopGraph (fun _ => linkAd (torus θ))).det.re =
      ((1 - u) ^ 2 * letter u θ) ^ 2 := by
  rw [km_loop_det, Complex.ofReal_re]

/-- **The one-letter law from the Kazakov–Migdal determinant on the loop**:
`law r θ = Haar · (1 + r)(1 − r)² · det(M − rA_U)^{−1/2}`. -/
theorem law_eq_km_loop {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    law r θ = haar θ * (1 + r) * (1 - r) ^ 2 /
      √(kmMass (κ := Fin 2 × Fin 2) loopGraph (r : ℂ) -
        (r : ℂ) • A loopGraph (fun _ => linkAd (torus θ))).det.re := by
  have hL := letter_pos hr θ
  have h1 : 0 < 1 - r := by linarith [(abs_lt.1 hr).2]
  rw [km_loop_det_re, sqrt_sq (by positivity)]
  unfold law
  field_simp

/-- **The Hecke angle law is the Kazakov–Migdal integrand on the loop at `u = 1/q`**. -/
theorem plancherel_eq_km_loop {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    plancherel q θ = haar θ * (1 + q⁻¹) * (1 - q⁻¹) ^ 2 /
      √(kmMass (κ := Fin 2 × Fin 2) loopGraph ((q⁻¹ : ℝ) : ℂ) -
        ((q⁻¹ : ℝ) : ℂ) • A loopGraph (fun _ => linkAd (torus θ))).det.re :=
  law_eq_km_loop (abs_inv_lt_one hq) θ

/-! ### Two sites: the cycle `C₂`, `r = u²` -/

/-- **The two-site cycle** `C₂`: links `0 → 1` and `1 → 0`. -/
def twoGraph : Graph (Fin 2) (Fin 2) := ⟨id, fun e => e + 1⟩

theorem twoGraph_s (e : Fin 2) : twoGraph.s e = e := rfl

theorem twoGraph_t (e : Fin 2) : twoGraph.t e = e + 1 := rfl

theorem deg_twoGraph (v : Fin 2) : deg twoGraph v = 2 := by
  fin_cases v <;> decide

/-- The links of `C₂`: the torus element of angle `a` on the first, of angle `b` on the second; the holonomy round the
cycle is the torus element of angle `a + b`. -/
noncomputable def twoLinks (a b : ℝ) (e : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  linkAd (torus (if e = 0 then a else b))

/-- The `2 × 2` block of the gKM operator on `C₂` in one adjoint direction `k`. -/
noncomputable def twoBlock (u a b : ℝ) (k : Fin 2 × Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1 + (u : ℂ) ^ 2, -(u * (Complex.exp ((adjPhase a k : ℝ) * Complex.I) +
      Complex.exp ((-adjPhase b k : ℝ) * Complex.I)));
    -(u * (Complex.exp ((adjPhase b k : ℝ) * Complex.I) + Complex.exp ((-adjPhase a k : ℝ) * Complex.I))),
      1 + (u : ℂ) ^ 2]

/-- **The gKM operator on `C₂` splits over the adjoint directions** into the blocks `twoBlock`. -/
theorem km_two_eq (u a b : ℝ) :
    kmMass (κ := Fin 2 × Fin 2) twoGraph (u : ℂ) - (u : ℂ) • A twoGraph (twoLinks a b) =
      (blockDiagonal (twoBlock u a b)).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _) := by
  ext ⟨i, v⟩ ⟨j, w⟩
  rw [Matrix.sub_apply, Matrix.smul_apply, A_apply_vendored, submatrix_apply, Equiv.prodComm_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, Prod.swap_prod_mk, blockDiagonal_apply]
  simp only [twoLinks, linkAd_torus, diagonal_exp_inv, diagonal_apply, Fin.sum_univ_two, twoGraph_s, twoGraph_t,
    kmMass, deg_twoGraph, Prod.mk.injEq, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    fin_cases v <;> fin_cases w <;> simp [twoBlock]
    all_goals (try ring_nf)
    all_goals simp
  · fin_cases v <;> fin_cases w <;> simp [hij]

theorem twoBlock_det (u a b : ℝ) (k : Fin 2 × Fin 2) :
    (twoBlock u a b k).det = ((1 - 2 * u ^ 2 * cos (adjPhase a k + adjPhase b k) + (u ^ 2) ^ 2 : ℝ) : ℂ) := by
  rw [twoBlock, det_fin_two_of]
  set x := adjPhase a k
  set y := adjPhase b k
  have h1 := exp_I_mul_exp_neg_I x
  have h2 := exp_I_mul_exp_neg_I y
  have h3 : Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; push_cast; ring_nf
  have h4 : Complex.exp ((-x : ℝ) * Complex.I) * Complex.exp ((-y : ℝ) * Complex.I) =
      Complex.exp (-(((x + y : ℝ) : ℂ) * Complex.I)) := by rw [← Complex.exp_add]; push_cast; ring_nf
  have h5 := Complex.two_cos ((x + y : ℝ) : ℂ)
  push_cast at h1 h2 h3 h4 h5 ⊢
  rw [neg_mul] at h5
  linear_combination (-(u : ℂ) ^ 2) * h1 + (-(u : ℂ) ^ 2) * h2 + (-(u : ℂ) ^ 2) * h3 + (-(u : ℂ) ^ 2) * h4 +
    ((u : ℂ) ^ 2) * h5

/-- **Kazakov–Migdal on `C₂`**: with links of angles `a`, `b` (holonomy `a + b`),
`det(M − uA_U) = ((1 − r)² (1 − 2r cos 2(a + b) + r²))²` at `r = u²`. -/
theorem km_two_det (u a b : ℝ) :
    (kmMass (κ := Fin 2 × Fin 2) twoGraph (u : ℂ) - (u : ℂ) • A twoGraph (twoLinks a b)).det =
      (((1 - u ^ 2) ^ 2 * letter (u ^ 2) (a + b)) ^ 2 : ℝ) := by
  rw [km_two_eq, det_submatrix_equiv_self, det_blockDiagonal]
  simp only [twoBlock_det, Fintype.prod_prod_type, Fin.prod_univ_two, adjPhase, torusSign, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  unfold letter
  push_cast
  have h1 : Complex.cos (((1 : ℂ) - 1) * a + ((1 : ℂ) - 1) * b) = 1 := by simp
  have h2 : Complex.cos (((-1 : ℂ) - (-1)) * a + ((-1 : ℂ) - (-1)) * b) = 1 := by simp
  have h3 : Complex.cos (((1 : ℂ) - (-1)) * a + ((1 : ℂ) - (-1)) * b) = Complex.cos (2 * (a + b)) := by ring_nf
  have h4 : Complex.cos (((-1 : ℂ) - 1) * a + ((-1 : ℂ) - 1) * b) = Complex.cos (2 * (a + b)) := by
    rw [show ((-1 : ℂ) - 1) * a + ((-1 : ℂ) - 1) * b = -(2 * (a + b)) by ring, Complex.cos_neg]
  rw [h1, h2, h3, h4]
  ring

/-- **The extended Ihara zeta of `C₂`** through `RH.IharaKM.gKM_unitary_vendored`:
`det(1 − uW_U) = ((1 − u²)² (1 − 2u² cos 2(a + b) + u⁴))²`, a function of the holonomy `a + b` and of `u²` only. -/
theorem two_ihara (u a b : ℝ) (hu : 1 - u ^ 2 ≠ 0) :
    (1 - (u : ℂ) • W twoGraph (twoLinks a b)).det = (((1 - u ^ 2) ^ 2 * letter (u ^ 2) (a + b)) ^ 2 : ℝ) := by
  have hu' : (1 : ℂ) - (u : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hu
  have h := gKM_unitary_vendored twoGraph (fun e => torus (if e = 0 then a else b)) (fun _ => torus_mem_unitary _)
    (u : ℂ) hu'
  have k := km_two_det u a b
  unfold twoLinks at k ⊢
  rw [k] at h
  exact (mul_left_cancel₀ (pow_ne_zero _ hu') h).symm

/-- **The one-letter law from Kazakov–Migdal on `C₂`**: at `r = u²`,
`law r (a + b) = Haar · (1 + r)(1 − r)² · det(M − uA_U)^{−1/2}`. -/
theorem law_eq_km_two {u : ℝ} (hu : |u ^ 2| < 1) (a b : ℝ) :
    law (u ^ 2) (a + b) = haar (a + b) * (1 + u ^ 2) * (1 - u ^ 2) ^ 2 /
      √(kmMass (κ := Fin 2 × Fin 2) twoGraph (u : ℂ) - (u : ℂ) • A twoGraph (twoLinks a b)).det.re := by
  have hL := letter_pos hu (a + b)
  have h1 : 0 < 1 - u ^ 2 := by linarith [(abs_lt.1 hu).2]
  rw [km_two_det, Complex.ofReal_re, sqrt_sq (by positivity)]
  unfold law
  field_simp

/-- **The Hecke angle law from `C₂`** at `u = q^{−1/2}`, `r = u² = 1/q`. -/
theorem plancherel_eq_km_two {q : ℝ} (hq : 1 < q) (a b : ℝ) :
    plancherel q (a + b) = haar (a + b) * (1 + q⁻¹) * (1 - q⁻¹) ^ 2 /
      √(kmMass (κ := Fin 2 × Fin 2) twoGraph (((√q)⁻¹ : ℝ) : ℂ) -
        (((√q)⁻¹ : ℝ) : ℂ) • A twoGraph (twoLinks a b)).det.re := by
  have hq0 : 0 < q := by linarith
  have hu : ((√q)⁻¹) ^ 2 = q⁻¹ := by rw [inv_pow, sq_sqrt hq0.le]
  have h := law_eq_km_two (u := (√q)⁻¹) (by rw [hu]; exact abs_inv_lt_one hq) a b
  rw [hu] at h
  exact h

end Cycle

/-! ### Ihara–Bass in the hopping variable -/

/-- **Ihara–Bass's local factor in the hopping variable**: with `z = u/(1 + qu²)`,
`1 − uλ + qu² = (1 + qu²)(1 − zλ)`. -/
theorem ihara_factor_hopping (q u lam : ℝ) (h : 1 + q * u ^ 2 ≠ 0) :
    1 - u * lam + q * u ^ 2 = (1 + q * u ^ 2) * (1 - u / (1 + q * u ^ 2) * lam) := by
  have e : (1 + q * u ^ 2) * (u / (1 + q * u ^ 2)) = u := by field_simp
  rw [mul_sub, mul_one, ← mul_assoc, e]; ring

/-- The vacuum's factor: `1 − u(q + 1) + qu² = (1 − u)(1 − qu)`. -/
theorem vacuum_factor (q u : ℝ) : 1 - u * (q + 1) + q * u ^ 2 = (1 - u) * (1 - q * u) := by ring

/-- **The Ihara pole**: the vacuum's factor vanishes at `u = 1/q`. -/
theorem vacuum_factor_pole {q : ℝ} (hq : q ≠ 0) : 1 - q⁻¹ * (q + 1) + q * q⁻¹ ^ 2 = 0 := by
  field_simp; ring

/-- **The Ihara pole is the critical hopping**: at `u = 1/q`, `z = u/(1 + qu²) = 1/(q + 1) = κ_c`. -/
theorem hopping_at_pole {q : ℝ} (hq : 0 < q) : q⁻¹ / (1 + q * q⁻¹ ^ 2) = 1 / (q + 1) := by
  field_simp

/-- At the pole a cusp mode's factor is `(q + 1 − λ)/q`. -/
theorem cusp_factor_pole {q : ℝ} (hq : q ≠ 0) (lam : ℝ) : 1 - q⁻¹ * lam + q * q⁻¹ ^ 2 = ((q + 1) - lam) / q := by
  field_simp; ring

/-- **At the Ihara pole every Ramanujan cusp mode is gapped**: `1 − λ/q + 1/q = (q + 1 − λ)/q ≥ (√q − 1)²/q`. -/
theorem cusp_gap_pole {q lam : ℝ} (hq : 0 < q) (hR : lam ≤ 2 * √q) :
    (√q - 1) ^ 2 / q ≤ 1 - q⁻¹ * lam + q * q⁻¹ ^ 2 := by
  rw [cusp_factor_pole hq.ne']
  exact div_le_div_of_nonneg_right (gap_ge hq hR) hq.le

/-- At the pole, the cusp factor as boost against rotation: `(2√q/q)(cosh η − cos θ)` for `λ = 2√q cos θ`. -/
theorem cusp_factor_pole_boost {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    1 - q⁻¹ * (2 * √q * cos θ) + q * q⁻¹ ^ 2 = 2 * √q * (cosh (rapidity q) - cos θ) / q := by
  rw [cusp_factor_pole hq.ne', gap_eq hq]

/-- **The pole's hopping is on the critical surface of `RH.FrobeniusCouplings`** (one prime), and there every
Ramanujan cusp mode has `1 − zλ ≥ z(√q − 1)²`. -/
theorem pole_cusp_gap_hopping {q lam : ℝ} (hq : 0 < q) (hR : lam ≤ 2 * √q) :
    (q⁻¹ / (1 + q * q⁻¹ ^ 2)) * (q + 1) = 1 ∧
      (q⁻¹ / (1 + q * q⁻¹ ^ 2)) * (√q - 1) ^ 2 ≤ 1 - (q⁻¹ / (1 + q * q⁻¹ ^ 2)) * lam := by
  rw [hopping_at_pole hq]
  have hs : 1 / (q + 1) * (q + 1) = 1 := by field_simp
  refine ⟨hs, ?_⟩
  have h := RH.FrobeniusCouplings.multi_prime_gap (Finset.univ : Finset Unit) (fun _ => q) (fun _ => 1 / (q + 1))
    (fun _ => lam) (by simpa using hs) (fun _ _ => hq) (fun _ _ => by positivity) (fun _ _ => hR)
  simpa using h

/-! ## 2. The Hecke weight as a plaquette action -/

/-- **The Hecke plaquette weight**: the Hecke class law over Haar, `w = (1 + r)/(1 − 2r cos 2θ + r²)`. -/
noncomputable def weight (r θ : ℝ) : ℝ := (1 + r) / letter r θ

theorem law_eq_haar_mul_weight (r θ : ℝ) : law r θ = haar θ * weight r θ := by
  unfold law weight; ring

theorem plancherel_eq_haar_mul_weight (q θ : ℝ) : plancherel q θ = haar θ * weight q⁻¹ θ :=
  law_eq_haar_mul_weight q⁻¹ θ

/-- The adjoint character: `χ₂ = 1 + 2 cos 2θ`. -/
theorem su2Char_two (θ : ℝ) : su2Char 2 θ = 1 + 2 * cos (2 * θ) := by
  have h := su2Char_shift_zero θ
  rw [su2Char_zero] at h
  linarith

/-- **The letter is a function of the adjoint character**: `1 − 2r cos 2θ + r² = 1 + r + r² − r χ₂(θ)`. -/
theorem letter_eq_adjoint (r θ : ℝ) : letter r θ = 1 + r + r ^ 2 - r * su2Char 2 θ := by
  rw [su2Char_two]; unfold letter; ring

/-- The partial sums of the character expansion: `letter · Σ_{j ≤ N} r^j χ_{2j} = 1 + r − r^{N+1} χ_{2N+2} + r^{N+2} χ_{2N}`. -/
theorem letter_mul_partialSum (r θ : ℝ) (N : ℕ) :
    letter r θ * ∑ j ∈ Finset.range (N + 1), r ^ j * su2Char (2 * j) θ =
      1 + r - r ^ (N + 1) * su2Char (2 * N + 2) θ + r ^ (N + 2) * su2Char (2 * N) θ := by
  induction N with
  | zero =>
    have h := su2Char_shift_zero θ
    rw [su2Char_zero] at h
    norm_num [su2Char_zero]
    unfold letter
    linear_combination (-r) * h
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h := su2Char_shift (2 * N) θ
    rw [show 2 * (N + 1) = 2 * N + 2 by ring, show 2 * N + 2 + 2 = 2 * N + 4 by ring]
    unfold letter
    linear_combination (-r ^ (N + 2)) * h

theorem norm_term_le (r θ : ℝ) (n : ℕ) :
    ‖r ^ n * su2Char (2 * n) θ‖ ≤ 2 * ((n : ℝ) * |r| ^ n) + |r| ^ n := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hc := abs_su2Char_le (2 * n) θ
  push_cast at hc
  have hp : 0 ≤ |r| ^ n := by positivity
  nlinarith

theorem tendsto_term {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    Tendsto (fun n : ℕ => r ^ n * su2Char (2 * n) θ) atTop (𝓝 0) := by
  have h1 := tendsto_self_mul_const_pow_of_lt_one (abs_nonneg r) hr
  have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg r) hr
  refine squeeze_zero_norm (norm_term_le r θ) ?_
  simpa using (h1.const_mul 2).add h2

theorem summable_norm_term {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    Summable fun n : ℕ => ‖r ^ n * su2Char (2 * n) θ‖ := by
  have hr' : ‖|r|‖ < 1 := by rwa [Real.norm_eq_abs, abs_abs]
  have h1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * |r| ^ n := summable_pow_mul_geometric_of_norm_lt_one 1 hr'
  have h2 : Summable fun n : ℕ => |r| ^ n := summable_geometric_of_lt_one (abs_nonneg r) hr
  simp only [pow_one] at h1
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_term_le r θ) ((h1.mul_left 2).add h2)

/-- **The character expansion of the Hecke weight**: for `|r| < 1` and every angle,
`(1 + r)/(1 − 2r cos 2θ + r²) = Σ_j r^j χ_{2j}(θ)`, absolutely convergent. -/
theorem hasSum_weight {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    HasSum (fun j : ℕ => r ^ j * su2Char (2 * j) θ) (weight r θ) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm (summable_norm_term hr θ), ← tendsto_add_atTop_iff_nat 1]
  have hL := (letter_pos hr θ).ne'
  have he := tendsto_term hr θ
  have he1 : Tendsto (fun n : ℕ => r ^ (n + 1) * su2Char (2 * (n + 1)) θ) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 he
  have key : (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), r ^ j * su2Char (2 * j) θ) =
      fun n => (1 + r - r ^ (n + 1) * su2Char (2 * (n + 1)) θ + r ^ 2 * (r ^ n * su2Char (2 * n) θ)) /
        letter r θ := by
    funext n
    rw [eq_div_iff hL, mul_comm, letter_mul_partialSum, show 2 * (n + 1) = 2 * n + 2 by ring]
    ring
  rw [key]
  have := (((tendsto_const_nhds (x := 1 + r)).sub he1).add (he.const_mul (r ^ 2))).div_const (letter r θ)
  simpa [weight] using this

/-- **The weight is blind to the centre**: `w(π − θ) = w(θ)` (the centre `−1` of `SU(2)` sends the class angle `θ` to
`π − θ`). -/
theorem weight_pi_sub (r θ : ℝ) : weight r (π - θ) = weight r θ := by
  have hc : cos (2 * (π - θ)) = cos (2 * θ) := by
    rw [cos_two_mul, cos_pi_sub, neg_sq, ← cos_two_mul]
  unfold weight letter; rw [hc]

/-- **An `SO(3)` weight**: `w = (1 + r)/(1 + r + r² − r χ_adj)`, a function of the adjoint character alone. -/
theorem weight_eq_adjoint (r θ : ℝ) : weight r θ = (1 + r) / (1 + r + r ^ 2 - r * su2Char 2 θ) := by
  unfold weight; rw [letter_eq_adjoint]

/-! ### The normalised character coefficients -/

/-- The normalised spin-`k/2` coefficient of the Hecke class law: `⟨χ_k⟩_{μ_q}/(k + 1)`. -/
noncomputable def normCoeff (q : ℝ) (k : ℕ) : ℝ := (∫ θ in (0 : ℝ)..π, su2Char k θ * plancherel q θ) / (k + 1)

theorem normCoeff_eq {q : ℝ} (hq : 1 < q) (k : ℕ) :
    normCoeff q k = if Even k then q⁻¹ ^ (k / 2) / (k + 1) else 0 := by
  unfold normCoeff; rw [plancherel_moment_pow hq]; split_ifs <;> simp

/-- **Even sectors**: `c_{2j} = q^{−j}/(2j + 1)`. -/
theorem normCoeff_even {q : ℝ} (hq : 1 < q) (j : ℕ) : normCoeff q (2 * j) = q⁻¹ ^ j / (2 * j + 1) := by
  rw [normCoeff_eq hq, if_pos (even_two_mul j), Nat.mul_div_cancel_left j (by norm_num)]; push_cast; ring

/-- **Odd sectors**: `c_{2j+1} = 0`. -/
theorem normCoeff_odd {q : ℝ} (hq : 1 < q) (j : ℕ) : normCoeff q (2 * j + 1) = 0 := by
  rw [normCoeff_eq hq, if_neg (Nat.not_even_two_mul_add_one j)]

theorem normCoeff_nonneg {q : ℝ} (hq : 1 < q) (k : ℕ) : 0 ≤ normCoeff q k := by
  rw [normCoeff_eq hq]
  have : 0 < q⁻¹ := inv_pos.2 (by linarith)
  split_ifs <;> positivity

theorem normCoeff_zero {q : ℝ} (hq : 1 < q) : normCoeff q 0 = 1 := by
  simpa using normCoeff_even hq 0

theorem normCoeff_two {q : ℝ} (hq : 1 < q) : normCoeff q 2 = 1 / (3 * q) := by
  have := normCoeff_even hq 1
  norm_num at this ⊢
  rw [this]; ring

/-- **The top letter is spin 1**: every nontrivial normalised coefficient is at most `c₂ = 1/(3q)`. -/
theorem normCoeff_le_two {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) : normCoeff q k ≤ normCoeff q 2 := by
  rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hj : 1 ≤ j := by omega
    rw [normCoeff_even hq, normCoeff_two hq]
    have h0 : 0 < q⁻¹ := inv_pos.2 (by linarith)
    have h1 : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
    have hp : q⁻¹ ^ j ≤ q⁻¹ := by simpa using pow_le_pow_of_le_one h0.le h1 hj
    have hj3 : (3 : ℝ) ≤ 2 * j + 1 := by
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      linarith
    calc q⁻¹ ^ j / (2 * j + 1) ≤ q⁻¹ / (2 * j + 1) := by gcongr
      _ ≤ q⁻¹ / 3 := by gcongr
      _ = 1 / (3 * q) := by ring
  · rw [normCoeff_odd hq]; exact normCoeff_nonneg hq 2

/-- **Never weak coupling**: every nontrivial normalised coefficient is below `1/3`, at every `q > 1` (a weak-coupling
law has them all near `1`). -/
theorem normCoeff_lt_third {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) : normCoeff q k < 1 / 3 := by
  refine lt_of_le_of_lt (normCoeff_le_two hq hk) ?_
  rw [normCoeff_two hq]
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-! ### The 2D strip in character space -/

/-- The strip eigenvalue of the spin-`k/2` sector for `L` plaquettes per time slice: `c_k^L`. -/
noncomputable def stripEigen (q : ℝ) (L k : ℕ) : ℝ := normCoeff q k ^ L

theorem stripEigen_zero {q : ℝ} (hq : 1 < q) (L : ℕ) : stripEigen q L 0 = 1 := by
  simp [stripEigen, normCoeff_zero hq]

theorem stripEigen_odd {q : ℝ} (hq : 1 < q) {L : ℕ} (hL : L ≠ 0) (j : ℕ) : stripEigen q L (2 * j + 1) = 0 := by
  simp [stripEigen, normCoeff_odd hq, hL]

theorem stripEigen_le {q : ℝ} (hq : 1 < q) (L : ℕ) {k : ℕ} (hk : 1 ≤ k) : stripEigen q L k ≤ stripEigen q L 2 :=
  pow_le_pow_left₀ (normCoeff_nonneg hq k) (normCoeff_le_two hq hk) L

/-- **The strip gap in character space is `L log(3q)`**. -/
theorem strip_gap {q : ℝ} (hq : 1 < q) (L : ℕ) :
    log (stripEigen q L 0 / stripEigen q L 2) = L * log (3 * q) := by
  rw [stripEigen_zero hq, stripEigen, normCoeff_two hq, one_div_pow, one_div_one_div, log_pow]

/-! ## 3. The class-route core with the Hecke link law -/

/-- ym_gap's between-class contraction at degree `q + 1`: `κ = 4q/(q + 1)²`. -/
noncomputable def kappa (q : ℝ) : ℝ := 4 * q / (q + 1) ^ 2

/-- The top nontrivial letter of the Hecke link law: `1/(3q)`. -/
noncomputable def topLetter (q : ℝ) : ℝ := 1 / (3 * q)

theorem normCoeff_two_eq_topLetter {q : ℝ} (hq : 1 < q) : normCoeff q 2 = topLetter q := normCoeff_two hq

theorem abs_normCoeff_le_topLetter {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 1 ≤ k) : |normCoeff q k| ≤ topLetter q := by
  rw [abs_of_nonneg (normCoeff_nonneg hq k), ← normCoeff_two_eq_topLetter hq]
  exact normCoeff_le_two hq hk

/-- **`a² ≤ κ`**: `(1/(3q))² ≤ 4q/(q + 1)²` for `q ≥ 1`. -/
theorem topLetter_sq_le_kappa {q : ℝ} (hq : 1 ≤ q) : topLetter q ^ 2 ≤ kappa q := by
  unfold topLetter kappa
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (q + 1) ^ 2 ≤ (2 * q) ^ 2 := by nlinarith
  have h2 : 0 ≤ q * q * (q - 1) := by have : 0 ≤ q - 1 := by linarith
                                      positivity
  nlinarith

/-- **The Hecke class rate is the squared time dilation**: `max(κ, a²) = κ = sech² η`. -/
theorem rate_eq {q : ℝ} (hq : 1 ≤ q) : max (kappa q) (topLetter q ^ 2) = 1 / cosh (rapidity q) ^ 2 := by
  rw [max_eq_left (topLetter_sq_le_kappa hq)]
  exact kappa_eq_sech_sq (by linarith)

/-- **ρ ≤ sech η**: a correlation rate `ρ` with `ρ² ≤ max(κ, a²)` is at most the time dilation. -/
theorem rho_le_sech {q ρ : ℝ} (hq : 1 ≤ q) (h : ρ ^ 2 ≤ max (kappa q) (topLetter q ^ 2)) :
    ρ ≤ 1 / cosh (rapidity q) := by
  rw [rate_eq hq, ← one_div_pow] at h
  by_contra h'
  rw [not_le] at h'
  have hs : 0 ≤ 1 / cosh (rapidity q) := (one_div_pos.2 (cosh_pos _)).le
  nlinarith

/-- **The mass is at least the rapidity's `log cosh`**: `−log ρ ≥ log cosh η`. -/
theorem log_cosh_le_mass {q ρ : ℝ} (hq : 1 ≤ q) (hρ : 0 < ρ) (h : ρ ^ 2 ≤ max (kappa q) (topLetter q ^ 2)) :
    log (cosh (rapidity q)) ≤ -log ρ := by
  have h1 := log_le_log hρ (rho_le_sech hq h)
  rw [one_div, log_inv] at h1
  linarith

/-- **No class model on correlations slower than the time dilation**: `ρ > sech η` is incompatible with
`ρ² ≤ max(κ, a²)`. -/
theorem not_slow {q ρ : ℝ} (hq : 1 ≤ q) (h : 1 / cosh (rapidity q) < ρ) :
    ¬ ρ ^ 2 ≤ max (kappa q) (topLetter q ^ 2) := fun h' =>
  absurd (rho_le_sech hq h') (not_le.2 h)

theorem log_one_div_sq_cosh (q : ℝ) : -(1 / 2) * log (1 / cosh (rapidity q) ^ 2) = log (cosh (rapidity q)) := by
  rw [show 1 / cosh (rapidity q) ^ 2 = (cosh (rapidity q) ^ 2)⁻¹ from one_div _, log_inv, log_pow]
  push_cast; ring

/-- **The decay rate is at most `log cosh η`**: `−½ log max(max(κ, a²), ½) ≤ log cosh η` for `q ≥ 1`. -/
theorem decayRate_le_log_cosh {q : ℝ} (hq : 1 ≤ q) :
    -(1 / 2) * log (max (max (kappa q) (topLetter q ^ 2)) (1 / 2)) ≤ log (cosh (rapidity q)) := by
  rw [rate_eq hq, ← log_one_div_sq_cosh q]
  have hpos : 0 < 1 / cosh (rapidity q) ^ 2 := by have := cosh_pos (rapidity q); positivity
  have := log_le_log hpos (le_max_left (1 / cosh (rapidity q) ^ 2) (1 / 2))
  linarith

/-- **When `κ ≥ ½` the decay rate is `log cosh η`**: for `(q + 1)² ≤ 8q` (`q = 2, 3, 5`). -/
theorem decayRate_eq_log_cosh {q : ℝ} (hq : 1 ≤ q) (h8 : (q + 1) ^ 2 ≤ 8 * q) :
    -(1 / 2) * log (max (max (kappa q) (topLetter q ^ 2)) (1 / 2)) = log (cosh (rapidity q)) := by
  have hk : 1 / 2 ≤ kappa q := by
    unfold kappa; rw [le_div_iff₀ (by positivity)]; linarith
  rw [max_eq_left (topLetter_sq_le_kappa hq), max_eq_left hk, kappa, kappa_eq_sech_sq (by linarith),
    log_one_div_sq_cosh]

/-- **When `κ ≤ ½` the floor `½` binds**: for `8q ≤ (q + 1)²` (`q ≥ 7` among primes) the decay rate is `½ log 2`,
below `log cosh η`. -/
theorem decayRate_floor {q : ℝ} (hq : 1 ≤ q) (h8 : 8 * q ≤ (q + 1) ^ 2) :
    -(1 / 2) * log (max (max (kappa q) (topLetter q ^ 2)) (1 / 2)) = log 2 / 2 := by
  have hk : kappa q ≤ 1 / 2 := by
    unfold kappa; rw [div_le_iff₀ (by positivity)]; linarith
  rw [max_eq_left (topLetter_sq_le_kappa hq), max_eq_right hk, one_div, log_inv]; ring

/-- At `q = 2` (`κ = 8/9`) the decay rate is `log cosh η`. -/
theorem decayRate_two :
    -(1 / 2) * log (max (max (kappa 2) (topLetter 2 ^ 2)) (1 / 2)) = log (cosh (rapidity 2)) :=
  decayRate_eq_log_cosh (by norm_num) (by norm_num)

/-- At `q = 3` (`κ = 3/4`) the decay rate is `log cosh η`. -/
theorem decayRate_three :
    -(1 / 2) * log (max (max (kappa 3) (topLetter 3 ^ 2)) (1 / 2)) = log (cosh (rapidity 3)) :=
  decayRate_eq_log_cosh (by norm_num) (by norm_num)

/-- At `q = 5` (`κ = 5/9`) the decay rate is `log cosh η`. -/
theorem decayRate_five :
    -(1 / 2) * log (max (max (kappa 5) (topLetter 5 ^ 2)) (1 / 2)) = log (cosh (rapidity 5)) :=
  decayRate_eq_log_cosh (by norm_num) (by norm_num)

/-- At `q = 7` (`κ = 7/16 < ½`) the floor binds: the decay rate is `½ log 2`. -/
theorem decayRate_seven : -(1 / 2) * log (max (max (kappa 7) (topLetter 7 ^ 2)) (1 / 2)) = log 2 / 2 :=
  decayRate_floor (by norm_num) (by norm_num)

/-! ## 4. The swing of the weight -/

theorem letter_ge {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : (1 - r) ^ 2 ≤ letter r θ := by
  rw [letter_eq]; nlinarith [sq_nonneg (sin θ)]

theorem letter_le {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : letter r θ ≤ (1 + r) ^ 2 := by
  rw [letter_eq]; nlinarith [sin_sq_le_one θ]

theorem weight_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) : weight r θ ≤ (1 + r) / (1 - r) ^ 2 := by
  unfold weight
  have : 0 < (1 - r) ^ 2 := by have : 0 < 1 - r := by linarith
                               positivity
  exact div_le_div_of_nonneg_left (by linarith) this (letter_ge hr0 θ)

theorem weight_ge {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) : 1 / (1 + r) ≤ weight r θ := by
  have hL := letter_pos (abs_lt.2 ⟨by linarith, hr1⟩) θ
  have h : 1 / (1 + r) = (1 + r) / (1 + r) ^ 2 := by field_simp
  rw [h]; unfold weight
  exact div_le_div_of_nonneg_left (by linarith) hL (letter_le hr0 θ)

theorem weight_at_zero (r : ℝ) : weight r 0 = (1 + r) / (1 - r) ^ 2 := by
  unfold weight letter; norm_num; ring_nf

theorem weight_at_pi_div_two (r : ℝ) (hr : r ≠ -1) : weight r (π / 2) = 1 / (1 + r) := by
  have h1 : 1 + r ≠ 0 := fun h => hr (by linarith)
  unfold weight letter
  rw [show 2 * (π / 2) = π by ring, cos_pi, show 1 - 2 * r * (-1) + r ^ 2 = (1 + r) ^ 2 by ring]
  field_simp

/-- **The swing of the Hecke weight**: `q/(q + 1) ≤ μ_q/Haar ≤ q(q + 1)/(q − 1)²`. -/
theorem hecke_weight_mem {q : ℝ} (hq : 1 < q) (θ : ℝ) :
    q / (q + 1) ≤ weight q⁻¹ θ ∧ weight q⁻¹ θ ≤ q * (q + 1) / (q - 1) ^ 2 := by
  have hq0 : 0 < q := by linarith
  have h0 : 0 ≤ q⁻¹ := (inv_pos.2 hq0).le
  have h1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have e1 : 1 / (1 + q⁻¹) = q / (q + 1) := by field_simp
  have e2 : (1 + q⁻¹) / (1 - q⁻¹) ^ 2 = q * (q + 1) / (q - 1) ^ 2 := by
    have : q - 1 ≠ 0 := by linarith
    field_simp
  exact ⟨e1 ▸ weight_ge h0 h1 θ, e2 ▸ weight_le h0 h1 θ⟩

theorem hecke_weight_max {q : ℝ} (hq : 1 < q) : weight q⁻¹ 0 = q * (q + 1) / (q - 1) ^ 2 := by
  rw [weight_at_zero]
  have : q - 1 ≠ 0 := by linarith
  have : q ≠ 0 := by linarith
  field_simp

theorem hecke_weight_min {q : ℝ} (hq : 1 < q) : weight q⁻¹ (π / 2) = q / (q + 1) := by
  have hq0 : 0 < q := by linarith
  rw [weight_at_pi_div_two _ (by have := inv_pos.2 hq0; linarith)]
  field_simp

/-- **The swing is `coth² η`**: `max/min = ((q + 1)/(q − 1))² = (1/tanh η)²`. -/
theorem hecke_swing {q : ℝ} (hq : 1 < q) :
    (q * (q + 1) / (q - 1) ^ 2) / (q / (q + 1)) = (1 / tanh (rapidity q)) ^ 2 := by
  have hq0 : 0 < q := by linarith
  rw [tanh_rapidity hq0]
  have : q - 1 ≠ 0 := by linarith
  field_simp

/-- `tanh(½ log x) = (x − 1)/(x + 1)`. -/
theorem tanh_half_log {x : ℝ} (hx : 0 < x) : tanh (log x / 2) = (x - 1) / (x + 1) := by
  have he : exp (log x / 2) ^ 2 = x := by
    rw [← exp_nat_mul]; push_cast
    rw [show (2 : ℝ) * (log x / 2) = log x by ring, exp_log hx]
  have hp := exp_pos (log x / 2)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  rw [div_eq_div_iff (by positivity) (by linarith)]
  field_simp
  linear_combination (2 : ℝ) * he

/-- **The dual coupling** `K = ½ log coth η`. -/
noncomputable def dualCoupling (q : ℝ) : ℝ := log (1 / tanh (rapidity q)) / 2

/-- **`tanh K = 1/q`**. -/
theorem tanh_dualCoupling {q : ℝ} (hq : 1 < q) : tanh (dualCoupling q) = q⁻¹ := by
  have hq0 : 0 < q := by linarith
  unfold dualCoupling
  rw [tanh_rapidity hq0]
  have h1 : 0 < q - 1 := by linarith
  rw [tanh_half_log (by positivity)]
  field_simp
  ring

/-- **The swing is `e^{4K}`**. -/
theorem hecke_swing_exp {q : ℝ} (hq : 1 < q) :
    (q * (q + 1) / (q - 1) ^ 2) / (q / (q + 1)) = exp (4 * dualCoupling q) := by
  have hq0 : 0 < q := by linarith
  have h1 : 0 < q - 1 := by linarith
  have hy : 0 < 1 / tanh (rapidity q) := by rw [tanh_rapidity hq0]; positivity
  rw [hecke_swing hq, dualCoupling, show 4 * (log (1 / tanh (rapidity q)) / 2) =
    log ((1 / tanh (rapidity q)) ^ 2) by rw [log_pow]; push_cast; ring, exp_log (by positivity)]

/-- **The Hecke plaquette action** `S = −log w`, so that the Boltzmann weight is `e^{−S} = w`. -/
noncomputable def action (r θ : ℝ) : ℝ := -log (weight r θ)

theorem weight_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) : 0 < weight r θ :=
  div_pos (by linarith [(abs_lt.1 hr).1]) (letter_pos hr θ)

theorem exp_neg_action {r : ℝ} (hr : |r| < 1) (θ : ℝ) : exp (-action r θ) = weight r θ := by
  rw [action, neg_neg, exp_log (weight_pos hr θ)]

/-- **The swing of the action is `4K`**: `S(π/2) − S(0) = 4K`, `tanh K = 1/q`. -/
theorem hecke_action_swing {q : ℝ} (hq : 1 < q) : action q⁻¹ (π / 2) - action q⁻¹ 0 = 4 * dualCoupling q := by
  have hr := abs_inv_lt_one hq
  rw [action, action, hecke_weight_min hq, hecke_weight_max hq, ← log_exp (4 * dualCoupling q),
    ← hecke_swing_exp hq]
  have hq0 : 0 < q := by linarith
  have h1 : 0 < q - 1 := by linarith
  have hA : 0 < q * (q + 1) / (q - 1) ^ 2 := by positivity
  have hB : 0 < q / (q + 1) := by positivity
  rw [log_div hA.ne' hB.ne']
  ring

/-! ## 5. Colour -/

/-- **The rank-2 vacuum is the boost's spin-1 character**: `q² + q + 1 = q · χ₂(η)`. -/
theorem rank2_vacuum {q : ℝ} (hq : 0 < q) : q ^ 2 + q + 1 = q * boostChar 2 (rapidity q) := by
  have h := vacuum_eq_boostChar hq 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add] at h
  rw [sq_sqrt hq.le] at h
  linarith

/-- The boost's spin-1 character: `B₂(η) = 1 + 2 cosh 2η`. -/
theorem boostChar_two (η : ℝ) : boostChar 2 η = 1 + 2 * cosh (2 * η) := by
  simp only [boostChar, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  push_cast
  rw [show ((2 : ℝ) - 2 * 0) * η = 2 * η by ring, show ((2 : ℝ) - 2 * 1) * η = 0 by ring,
    show ((2 : ℝ) - 2 * 2) * η = -(2 * η) by ring, cosh_zero, cosh_neg]
  ring

/-- **The rank-2 vacuum in the boost's variables**: `q² + q + 1 = q (1 + 2 cosh 2η)`. -/
theorem rank2_vacuum_cosh {q : ℝ} (hq : 0 < q) : q ^ 2 + q + 1 = q * (1 + 2 * cosh (2 * rapidity q)) := by
  rw [rank2_vacuum hq, boostChar_two]

/-! ### The centre and triality -/

open MeasureTheory in
/-- **A twisted function has zero average**: if a measure-preserving `T` multiplies `f` by `ω ≠ 1`, then
`∫ f dμ = 0`. -/
theorem integral_eq_zero_of_twist {α : Type*} [MeasurableSpace α] {μ : Measure α} (T : α ≃ᵐ α)
    (hT : MeasurePreserving T μ μ) {f : α → ℂ} {ω : ℂ} (hω : ω ≠ 1) (hf : ∀ x, f (T x) = ω * f x) :
    ∫ x, f x ∂μ = 0 := by
  have h := hT.integral_comp' f
  simp only [hf, integral_const_mul] at h
  have h2 : (ω - 1) * ∫ x, f x ∂μ = 0 := by linear_combination h
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (sub_eq_zero.1 h3) hω
  · exact h3

/-- The generator of the centre `ℤ/3` of `SU(3)`: `ω = e^{2πi/3}`. -/
noncomputable def centreSU3 : ℂ := Complex.exp (2 * π * Complex.I / 3)

theorem centreSU3_pow_eq_one_iff (t : ℕ) : centreSU3 ^ t = 1 ↔ 3 ∣ t := by
  have h := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  push_cast at h
  exact h.pow_eq_one_iff_dvd t

theorem centreSU3_ne_zero : centreSU3 ≠ 0 := Complex.exp_ne_zero _

/-- **The adjoint letter of `SU(3)` is blind to the centre**: each factor `1 − r z_i/z_j` of
`det_adj(1 − rV)` on the torus is unchanged by `z ↦ ωz`. -/
theorem adjoint_letter_centre (r : ℂ) (z : Fin 3 → ℂ) (i j : Fin 3) :
    1 - r * (centreSU3 * z i) / (centreSU3 * z j) = 1 - r * z i / z j := by
  rw [mul_div_assoc, mul_div_mul_left _ _ centreSU3_ne_zero, ← mul_div_assoc]

/-- **Triality of a monomial**: `z ↦ ωz` multiplies `∏ z_i^{a_i}` by `ω^{Σ a_i}`; the fundamental character
`z₁ + z₂ + z₃` has triality `1`, the adjoint (in `z_i/z_j`) triality `0`. -/
theorem monomial_centre (a : Fin 3 → ℕ) (z : Fin 3 → ℂ) :
    ∏ i, (centreSU3 * z i) ^ a i = centreSU3 ^ (∑ i, a i) * ∏ i, z i ^ a i := by
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

open MeasureTheory in
/-- **Zero triality**: against a law fixed by the centre, a function of triality `t` (the centre multiplies it by
`ω^t`) has zero average unless `3 ∣ t`. -/
theorem zero_triality {α : Type*} [MeasurableSpace α] {μ : Measure α} (T : α ≃ᵐ α)
    (hT : MeasurePreserving T μ μ) {w χ : α → ℂ} {t : ℕ} (ht : ¬ 3 ∣ t)
    (hw : ∀ x, w (T x) = w x) (hχ : ∀ x, χ (T x) = centreSU3 ^ t * χ x) : ∫ x, χ x * w x ∂μ = 0 :=
  integral_eq_zero_of_twist T hT (fun h => ht ((centreSU3_pow_eq_one_iff t).1 h)) fun x => by
    rw [hχ, hw]; ring

end RH.HeckeGauge
