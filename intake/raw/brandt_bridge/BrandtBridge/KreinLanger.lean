import Mathlib
import BrandtBridge.PencilGaps
import BrandtBridge.TowerEvolution

/-!
# Krein–Langer framing of the Brandt flow: realisations, positivity and "at most one negative square" (2026-10-24)

Port of `openai-math/lean/OAI/Bridge/KreinLanger.lean` to the Mathlib-only tree (2026-10-25). `HilbertPolya.Tower`,
`coefficient_bound` and `LemmaA` come from `BrandtBridge.TowerEvolution` (where `LemmaA` is stated against a `Target`).

Tom: "put it in Lean please" (look for a `v`). For a window form `Q(g, h)` on test functions, a **realisation** is a
vector `e₀` and a one-parameter group `U(t)` of form-isometries with `Q(g, h) = [ĝ(U) e₀, ĥ(U) e₀]`, equivalently
the kernel `K(t) = [e₀, U(t) e₀]`. In a Hilbert space (the Eichler metric `ip`) a realisation forces positivity; in
a Pontryagin space with one negative square (the pencil metric `pen ℓ`) it forces "at most one negative square".

## What is proved here (standard axioms only; Deligne at the prime `ℓ` enters through the `ramanujan` field)

* **The Hamiltonian** `ham ℓ = (ℓ+1)·1 − T ℓ` is `ip`-self-adjoint (`ham_selfAdjoint_ip`), kills the photon at a prime
  `ℓ ∤ p` (`ham_photon`), and has cusp spectrum in `[(√ℓ−1)², (√ℓ+1)²]` (`ham_cusp_bounds`: the mass gap, at every
  level and prime, straight from the `ramanujan` field).
* **Hecke commutation**: `T ℓ` commutes with every `T n`, `n > 0` (`T_comm_prime`, from `T_mul`/`T_rec`; `T 0` is
  unconstrained by the structure, so `n = 0` is excluded), hence `ham ℓ` does (`ham_comm_T`), and `ham ℓ` commutes with
  the Fricke involution `W = T p` (`ham_comm_W`).
* **The flow** `flow ℓ t = e^{itH_ℓ}` is the `HilbertPolya.Tower.evolution` of the tower `hamTower`: unitary on the
  Euclidean model, a group (`flow_add`, `flow_zero`), commuting with every `Op n` (`flow_comm_T`) and with `Op p`
  (`flow_comm_W`). Transported to the Brandt module (`flowV`): `ip`-isometric (`flowV_ip_isometry`), pencil-isometric
  (`flowV_pen_isometry`), a group (`flowV_add`, `flowV_zero`), fixing the photon (`flowV_photon`, the stationary
  phase), commuting with `T n` and `W` (`flowV_comm_T`, `flowV_comm_W`). The matrix coefficients obey
  `‖⟪u, e^{itH} v⟫‖ ≤ ‖u‖‖v‖` (`flow_coefficient_bound`, from `HilbertPolya.coefficient_bound`).
* **W** is an `ip`-unitary involution and a pencil isometry (`W_sq`, `W_ip_isometry`, `W_pen_isometry`).
* **Krein–Langer, the easy direction.** For any pencil-isometric `U` (no group law needed for the count), the kernel
  matrix `K i j = [U(t i) e₀, U(t j) e₀]_ℓ` is Hermitian with at most one negative eigenvalue
  (`kernel_card_negEigen_le_one`) and stationary (`kernelMat_stationary`, from the semigroup law). In the Eichler
  metric it is positive semidefinite (`kernel_posSemidef`, `kernelMatIp_stationary`). Instantiated for the Brandt
  flow: `brandtFlow_kernel_card_negEigen_le_one`, `brandtFlow_kernelMat_stationary`, `brandtFlow_kernel_posSemidef`.
* **Realisations** (`EichlerRealisation`, `PencilRealisation`): an Eichler realisation of the window form gives
  `WindowPositive` (`windowPositive_of_eichlerRealisation`, through `PencilGaps.windowPositive_of_eichlerGram_pol`) and
  positive semidefiniteness on every finite family (`eichlerRealisation_posSemidef`); a pencil realisation gives
  `κ ≤ 1` on every finite family (`pencilRealisation_card_negEigen_le_one`).

## What is NOT proved

* The converse (Krein–Langer's hard theorem: a kernel with at most `κ` negative squares has a realisation in a
  Pontryagin space `Π_κ`), and whether any Hecke-built generator `A = Σ c_ℓ (ℓ+1 − T_ℓ)` realises the Weil kernel:
  that is under numerical test in `research/sage_2026-10-24/find_v/`. Nothing here constructs `v` or `e₀`.
  (As recorded in `PencilGaps`, the diagonal-only Eichler hypothesis is vacuous; the realisation here is polarized.)
* Real combinations `Σ c_ℓ H_ℓ` are not stated separately: each `H_ℓ` is `ip`-self-adjoint, so any real combination is
  too, and the tower/flow construction `flowOf`-style applies verbatim; only the single-`ℓ` case is written out.

## Relation to `HilbertPolya.LemmaA`

`flow ℓ t` is by definition `(hamTower B (fun _ => ℓ)).evolution 0 t`, i.e. exactly `HilbertPolya.Tower.evolution`.
`LemmaA` asks for the signal `x^{½+c} · signal(x)` to be a limit of matrix coefficients `⟪u k, e^{i log x · A_k} v k⟫`
of such flows; a realisation `Q(g,h) = [ĝ(U) e₀, ĥ(U) e₀]` is the same shape with the matrix coefficient taken in
the form `[·,·]`. `flow_coefficient_bound` is the uniform unitary bound that `signal_isBigO_of_lemmaA` uses.
-/

namespace BrandtBridge

noncomputable section
open scoped BigOperators
open Complex Matrix
open scoped ComplexOrder

namespace Bridge.KreinLanger
open Bridge.BrandtTower

variable {p : ℕ} (B : BrandtTower p)

/-! ### 1. The Hamiltonian -/

/-- `H_ℓ = (ℓ+1)·1 − T_ℓ`. -/
def ham (ℓ : ℕ) : Matrix (Fin B.H) (Fin B.H) ℂ := ((ℓ : ℂ) + 1) • (1 : Matrix (Fin B.H) (Fin B.H) ℂ) - B.T ℓ

lemma ham_mulVec (ℓ : ℕ) (u : Fin B.H → ℂ) : ham B ℓ *ᵥ u = ((ℓ : ℂ) + 1) • u - B.T ℓ *ᵥ u := by
  simp [ham, Matrix.sub_mulVec, Matrix.smul_mulVec]

theorem ham_selfAdjoint_ip (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    B.ip (ham B ℓ *ᵥ u) v = B.ip u (ham B ℓ *ᵥ v) := by
  rw [ham_mulVec, ham_mulVec, ip_sub_left, ip_sub_right, ip_smul_left, ip_smul_right,
    B.ip_mulVec_left]
  have : (starRingEnd ℂ) ((ℓ : ℂ) + 1) = (ℓ : ℂ) + 1 := by simp
  rw [this]

theorem ham_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    ham B ℓ *ᵥ photon B.H = 0 := by
  rw [ham_mulVec, B.T_photon ℓ hℓ hℓp, sub_self]

theorem ham_cusp_bounds (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (w : Fin B.H → ℂ)
    (hw : B.ip (photon B.H) w = 0) :
    ((Real.sqrt ℓ - 1) ^ 2) * ‖B.toE w‖ ^ 2 ≤ (B.ip w (ham B ℓ *ᵥ w)).re ∧
      (B.ip w (ham B ℓ *ᵥ w)).re ≤ ((Real.sqrt ℓ + 1) ^ 2) * ‖B.toE w‖ ^ 2 := by
  have hram := B.ramanujan ℓ hℓ hℓp w hw
  have hram' : ‖B.ip w (B.T ℓ *ᵥ w)‖ ≤ 2 * Real.sqrt ℓ * (B.ip w w).re := hram
  have hre : (B.ip w (B.T ℓ *ᵥ w)).re ≤ ‖B.ip w (B.T ℓ *ᵥ w)‖ := Complex.re_le_norm _
  have hre' : -‖B.ip w (B.T ℓ *ᵥ w)‖ ≤ (B.ip w (B.T ℓ *ᵥ w)).re := by
    have := Complex.abs_re_le_norm (B.ip w (B.T ℓ *ᵥ w))
    linarith [neg_abs_le (B.ip w (B.T ℓ *ᵥ w)).re]
  have hs : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt (by positivity)
  have hn : (B.ip w w).re = ‖B.toE w‖ ^ 2 := B.ip_self_re_eq w
  have hmain : (B.ip w (ham B ℓ *ᵥ w)).re = ((ℓ : ℝ) + 1) * ‖B.toE w‖ ^ 2 -
      (B.ip w (B.T ℓ *ᵥ w)).re := by
    rw [ham_mulVec, ip_sub_right, ip_smul_right, Complex.sub_re, ← hn]
    have : (((ℓ : ℂ) + 1) * B.ip w w).re = ((ℓ : ℝ) + 1) * (B.ip w w).re := by
      have e : ((ℓ : ℂ) + 1) = (((ℓ : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
      rw [e, Complex.re_ofReal_mul]
    rw [this]
  rw [hn] at hram'
  rw [hmain]
  constructor
  · nlinarith
  · nlinarith

/-! ### 3. W -/

theorem W_sq : B.T p * B.T p = 1 := B.T_level_sq

theorem W_ip_isometry (u v : Fin B.H → ℂ) :
    B.ip (B.T p *ᵥ u) (B.T p *ᵥ v) = B.ip u v := by
  rw [B.ip_mulVec_left, Matrix.mulVec_mulVec, B.T_level_sq, Matrix.one_mulVec]

theorem W_pen_isometry (ℓ : ℕ) (u v : Fin B.H → ℂ) :
    B.pen ℓ (B.T p *ᵥ u) (B.T p *ᵥ v) = B.pen ℓ u v := by
  have h : ∀ x : Fin B.H → ℂ, B.T ℓ *ᵥ (B.T p *ᵥ x) = B.T p *ᵥ (B.T ℓ *ᵥ x) := by
    intro x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← B.T_level_comm ℓ]
  simp only [pen, h, W_ip_isometry]


/-! ### 2a. Hecke commutation -/

lemma T_comm_self_pow (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (k : ℕ) :
    Commute (B.T ℓ) (B.T (ℓ ^ k)) ∧ Commute (B.T ℓ) (B.T (ℓ ^ (k + 1))) := by
  induction k with
  | zero => exact ⟨by simp [B.T_one], by simp⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [B.T_rec ℓ k hℓ hℓp]
    exact ((Commute.refl _).mul_right ih.2).sub_right (ih.1.smul_right _)

/-- **`T ℓ` commutes with every `T n`, `n > 0`**, for a prime `ℓ` prime to the level. (`T 0` is unconstrained by the
structure fields, so `n = 0` is excluded.) -/
theorem T_comm_prime (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) :
    ∀ n : ℕ, 0 < n → Commute (B.T ℓ) (B.T n) := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow q k hq hk =>
    intro _
    by_cases hqℓ : q = ℓ
    · subst hqℓ; exact (T_comm_self_pow B q hq hℓp k).1
    · have hc : Nat.Coprime ℓ (q ^ k) := ((Nat.coprime_primes hℓ hq).2 (Ne.symm hqℓ)).pow_right k
      have h1 := B.T_mul ℓ (q ^ k) hc
      have h2 := B.T_mul (q ^ k) ℓ hc.symm
      rw [mul_comm] at h2
      unfold Commute SemiconjBy
      rw [← h1, ← h2]
  | zero => intro h; exact absurd h (lt_irrefl 0)
  | one => intro _; simp [B.T_one]
  | coprime a b ha hb hab iha ihb =>
    intro _
    rw [B.T_mul a b hab]
    exact (iha (by omega)).mul_right (ihb (by omega))

/-- Hecke commutation for the Hamiltonian. -/
theorem ham_comm_T (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (n : ℕ) (hn : 0 < n) :
    Commute (ham B ℓ) (B.T n) := by
  unfold ham
  exact ((Commute.one_left _).smul_left _).sub_left (T_comm_prime B ℓ hℓ hℓp n hn)

/-- The Fricke involution commutes with the Hamiltonian (at every `ℓ`). -/
theorem ham_comm_W (ℓ : ℕ) : Commute (ham B ℓ) (B.T p) := by
  unfold ham
  exact ((Commute.one_left _).smul_left _).sub_left (B.T_level_comm ℓ).symm

/-! ### 2b. The flow -/

/-- A Brandt-module matrix `M`, transported to the Euclidean model: `toE ∘ M ∘ fromE`. (`Op n = opM (T n)`.) -/
def opM (M : Matrix (Fin B.H) (Fin B.H) ℂ) :
    EuclideanSpace ℂ (Fin B.H) →ₗ[ℂ] EuclideanSpace ℂ (Fin B.H) :=
  B.toE ∘ₗ Matrix.mulVecLin M ∘ₗ B.fromE

lemma opM_T (n : ℕ) : opM B (B.T n) = B.Op n := rfl

lemma opM_toE (M : Matrix (Fin B.H) (Fin B.H) ℂ) (v : Fin B.H → ℂ) :
    opM B M (B.toE v) = B.toE (M *ᵥ v) := by
  simp [opM, fromE_toE]

lemma opM_mul (M N : Matrix (Fin B.H) (Fin B.H) ℂ) : opM B (M * N) = opM B M * opM B N := by
  apply LinearMap.ext
  intro x
  have : x = B.toE (B.fromE x) := (B.toE_fromE x).symm
  rw [this, Module.End.mul_apply, opM_toE, opM_toE, opM_toE, Matrix.mulVec_mulVec]

lemma opM_commute {M N : Matrix (Fin B.H) (Fin B.H) ℂ} (h : Commute M N) :
    Commute (opM B M) (opM B N) := by
  unfold Commute SemiconjBy
  rw [← opM_mul, ← opM_mul, h.eq]

/-- Self-adjointness for `ip` of a matrix gives a symmetric operator in the Euclidean model. -/
lemma opM_isSymmetric (M : Matrix (Fin B.H) (Fin B.H) ℂ)
    (hM : ∀ u v, B.ip (M *ᵥ u) v = B.ip u (M *ᵥ v)) : (opM B M).IsSymmetric := by
  intro x y
  have := hM (B.fromE x) (B.fromE y)
  rw [ip_eq_inner, ip_eq_inner, toE_fromE] at this
  have hx : opM B M x = B.toE (M *ᵥ B.fromE x) := by rw [← opM_toE, toE_fromE]
  have hy : opM B M y = B.toE (M *ᵥ B.fromE y) := by rw [← opM_toE, toE_fromE]
  rw [hx, hy]
  rw [toE_fromE] at this
  exact this

/-- The Brandt tower of generators `k ↦ (ℓ k + 1) − T (ℓ k)` as a `HilbertPolya.Tower` on the Euclidean model. -/
def hamTower (ℓ : ℕ → ℕ) : Bridge.HilbertPolya.Tower (EuclideanSpace ℂ (Fin B.H)) where
  A k := LinearMap.toContinuousLinearMap (opM B (ham B (ℓ k)))
  selfAdjoint k := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    exact opM_isSymmetric B _ (ham_selfAdjoint_ip B (ℓ k))

/-- **The flow** `e^{itH_ℓ}`: the `ip`-unitary evolution of the Hamiltonian `H_ℓ = (ℓ+1) − T_ℓ`. -/
def flow (ℓ : ℕ) (t : ℝ) : unitary (EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) :=
  (hamTower B fun _ => ℓ).evolution 0 t

lemma flow_coe (ℓ : ℕ) (t : ℝ) :
    (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) =
      NormedSpace.exp (Complex.I • ((t : ℂ) • LinearMap.toContinuousLinearMap (opM B (ham B ℓ)))) :=
  Bridge.HilbertPolya.Tower.evolution_coe _ 0 t

/-- The flow commutes with any operator commuting with the generator. -/
theorem flow_comm_of_commute (ℓ : ℕ) (t : ℝ) (N : Matrix (Fin B.H) (Fin B.H) ℂ)
    (h : Commute (ham B ℓ) N) :
    Commute (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (LinearMap.toContinuousLinearMap (opM B N)) := by
  rw [flow_coe]
  refine Commute.exp_left ?_
  refine Commute.smul_left (Commute.smul_left ?_ _) _
  have := opM_commute B h
  apply ContinuousLinearMap.ext
  intro x
  exact LinearMap.congr_fun this.eq x

/-- **The Brandt flow commutes with every Hecke operator `T n`** (`n > 0`, `ℓ` prime to the level):
`flow ℓ t ∘ Op n = Op n ∘ flow ℓ t`. -/
theorem flow_comm_T (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (t : ℝ) (n : ℕ) (hn : 0 < n) :
    Commute (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (LinearMap.toContinuousLinearMap (B.Op n)) :=
  flow_comm_of_commute B ℓ t (B.T n) (ham_comm_T B ℓ hℓ hℓp n hn)

/-- **The Brandt flow commutes with the Fricke involution `W = T p`.** -/
theorem flow_comm_W (ℓ : ℕ) (t : ℝ) :
    Commute (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (LinearMap.toContinuousLinearMap (B.Op p)) :=
  flow_comm_of_commute B ℓ t (B.T p) (ham_comm_W B ℓ)

set_option synthInstance.maxHeartbeats 400000 in
/-- The group law `e^{i(s+t)H} = e^{isH} e^{itH}`. -/
theorem flow_add (ℓ : ℕ) (s t : ℝ) : flow B ℓ (s + t) = flow B ℓ s * flow B ℓ t := by
  apply Subtype.ext
  show (flow B ℓ (s + t) : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) =
    (flow B ℓ s : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) * (flow B ℓ t)
  rw [flow_coe, flow_coe, flow_coe]
  have hc : Commute (Complex.I • ((s : ℂ) • LinearMap.toContinuousLinearMap (opM B (ham B ℓ))))
      (Complex.I • ((t : ℂ) • LinearMap.toContinuousLinearMap (opM B (ham B ℓ)))) :=
    Commute.smul_left (Commute.smul_right (Commute.smul_left (Commute.smul_right (Commute.refl _) _) _) _) _
  rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (𝔸 := EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) hc
    ((NormedSpace.expSeries_radius_eq_top ℂ (EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))).symm ▸ edist_lt_top _ _)]
  congr 1
  apply ContinuousLinearMap.ext
  intro x
  simp only [_root_.add_apply, _root_.smul_apply]
  push_cast
  module

theorem flow_zero (ℓ : ℕ) : flow B ℓ 0 = 1 := by
  apply Subtype.ext
  show (flow B ℓ 0 : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) = 1
  rw [flow_coe, Complex.ofReal_zero]
  have h0 : (Complex.I • ((0 : ℂ) • LinearMap.toContinuousLinearMap (opM B (ham B ℓ)))) = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [h0, NormedSpace.exp_zero]

/-! ### 2c. The flow on the Brandt module -/

lemma exp_apply_of_ker {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (X : E →L[ℂ] E) (x : E) (hx : X x = 0) : NormedSpace.exp X x = x := by
  have hs : Summable fun n : ℕ => ((n.factorial : ℂ)⁻¹) • X ^ n :=
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) X).of_norm
  rw [NormedSpace.exp_eq_tsum ℂ]
  have := (ContinuousLinearMap.apply ℂ E x).map_tsum hs
  simp only [ContinuousLinearMap.apply_apply] at this
  rw [this, tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp [pow_succ, hx]

/-- The flow transported back to the Brandt module `ℂ^H` (a linear map for each time). -/
def flowV (ℓ : ℕ) (t : ℝ) : (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ) :=
  B.fromE ∘ₗ (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)).toLinearMap ∘ₗ B.toE

lemma flowV_apply (ℓ : ℕ) (t : ℝ) (u : Fin B.H → ℂ) :
    flowV B ℓ t u = B.fromE ((flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (B.toE u)) := rfl

lemma toE_flowV (ℓ : ℕ) (t : ℝ) (u : Fin B.H → ℂ) :
    B.toE (flowV B ℓ t u) = (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H))
      (B.toE u) := by
  rw [flowV_apply, toE_fromE]

/-- **The Brandt flow is `ip`-unitary** (Eichler metric). -/
theorem flowV_ip_isometry (ℓ : ℕ) (t : ℝ) (u v : Fin B.H → ℂ) :
    B.ip (flowV B ℓ t u) (flowV B ℓ t v) = B.ip u v := by
  rw [ip_eq_inner, ip_eq_inner, toE_flowV, toE_flowV]
  exact Unitary.inner_map_map (flow B ℓ t) _ _

/-- The group law on the Brandt module. -/
theorem flowV_add (ℓ : ℕ) (s t : ℝ) : flowV B ℓ (s + t) = flowV B ℓ s ∘ₗ flowV B ℓ t := by
  apply LinearMap.ext
  intro u
  rw [LinearMap.comp_apply, flowV_apply, flowV_apply, flowV_apply, toE_fromE, flow_add]
  rfl

theorem flowV_zero (ℓ : ℕ) : flowV B ℓ 0 = LinearMap.id := by
  apply LinearMap.ext
  intro u
  rw [flowV_apply, flow_zero]
  simp [fromE_toE]

/-- The flow on the Brandt module commutes with any matrix commuting with the generator. -/
theorem flowV_comm_of_commute (ℓ : ℕ) (t : ℝ) (N : Matrix (Fin B.H) (Fin B.H) ℂ)
    (h : Commute (ham B ℓ) N) (u : Fin B.H → ℂ) :
    flowV B ℓ t (N *ᵥ u) = N *ᵥ flowV B ℓ t u := by
  have hc := (flow_comm_of_commute B ℓ t N h).eq
  have h1 := congrArg (fun F => F (B.toE u)) hc
  simp only [mul_apply_eq_comp] at h1
  have hop : ∀ x : EuclideanSpace ℂ (Fin B.H), (LinearMap.toContinuousLinearMap (opM B N)) x = opM B N x :=
    fun x => rfl
  rw [hop] at h1
  have h2 : B.toE (flowV B ℓ t (N *ᵥ u)) = B.toE (N *ᵥ flowV B ℓ t u) := by
    calc B.toE (flowV B ℓ t (N *ᵥ u)) = _ := toE_flowV B ℓ t _
      _ = (flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) (opM B N (B.toE u)) := by
          rw [opM_toE]
      _ = opM B N ((flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) (B.toE u)) := h1
      _ = opM B N (B.toE (flowV B ℓ t u)) := by rw [toE_flowV]
      _ = _ := opM_toE B N _
  have := congrArg B.fromE h2
  rwa [fromE_toE, fromE_toE] at this

/-- **The flow commutes with `T n` on the Brandt module.** -/
theorem flowV_comm_T (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (t : ℝ) (n : ℕ) (hn : 0 < n)
    (u : Fin B.H → ℂ) : flowV B ℓ t (B.T n *ᵥ u) = B.T n *ᵥ flowV B ℓ t u :=
  flowV_comm_of_commute B ℓ t _ (ham_comm_T B ℓ hℓ hℓp n hn) u

/-- **The flow commutes with the Fricke involution on the Brandt module.** -/
theorem flowV_comm_W (ℓ : ℕ) (t : ℝ) (u : Fin B.H → ℂ) :
    flowV B ℓ t (B.T p *ᵥ u) = B.T p *ᵥ flowV B ℓ t u :=
  flowV_comm_of_commute B ℓ t _ (ham_comm_W B ℓ) u

/-- **The photon is the stationary phase**: `H_ℓ 𝟙 = 0` gives `e^{itH_ℓ} 𝟙 = 𝟙`. -/
theorem flowV_photon (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (t : ℝ) :
    flowV B ℓ t (photon B.H) = photon B.H := by
  have hker : (Complex.I • ((t : ℂ) • LinearMap.toContinuousLinearMap (opM B (ham B ℓ)))) (B.toE (photon B.H)) = 0 := by
    have : (LinearMap.toContinuousLinearMap (opM B (ham B ℓ))) (B.toE (photon B.H)) = 0 := by
      show opM B (ham B ℓ) (B.toE (photon B.H)) = 0
      rw [opM_toE, ham_photon B ℓ hℓ hℓp]
      exact map_zero B.toE
    simp [this]
  rw [flowV_apply, flow_coe, exp_apply_of_ker _ _ hker, fromE_toE]

/-- **Pencil isometry of the Brandt flow** at any prime `ℓ'` prime to the level (the pencil `pen ℓ'` is built from
`T ℓ'`, which commutes with the flow). -/
theorem flowV_pen_isometry (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (ℓ' : ℕ) (hℓ'0 : 0 < ℓ') (t : ℝ)
    (u v : Fin B.H → ℂ) : B.pen ℓ' (flowV B ℓ t u) (flowV B ℓ t v) = B.pen ℓ' u v := by
  simp only [pen, ← flowV_comm_T B ℓ hℓ hℓp t ℓ' hℓ'0, flowV_ip_isometry]

/-! ### 4. Kernels of isometric orbits -/

section Kernel
variable {m : ℕ}

/-- The pencil kernel matrix of the orbit `t ↦ U t e₀` at times `t i`: `K i j = [U (t i) e₀, U (t j) e₀]_ℓ`. -/
def kernelMat (ℓ : ℕ) (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => B.pen ℓ (U (t i) e₀) (U (t j) e₀)

/-- The Eichler kernel matrix of the orbit. -/
def kernelMatIp (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => B.ip (U (t i) e₀) (U (t j) e₀)

/-- **Stationarity.** For a pencil-isometric group (only the semigroup law is used),
`K i j = [e₀, U (t j − t i) e₀]`: the kernel depends on the time difference only. -/
theorem kernelMat_stationary (ℓ : ℕ) (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ))
    (hiso : ∀ s u v, B.pen ℓ (U s u) (U s v) = B.pen ℓ u v)
    (hgrp : ∀ s s', U (s + s') = U s ∘ₗ U s') (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMat B ℓ U e₀ t i j = B.pen ℓ e₀ (U (t j - t i) e₀) := by
  have h : U (t j) e₀ = U (t i) (U (t j - t i) e₀) := by
    have := hgrp (t i) (t j - t i)
    rw [add_sub_cancel] at this
    rw [this]; rfl
  simp only [kernelMat, Matrix.of_apply]
  rw [h, hiso]

/-- **Krein–Langer, the easy direction.** The kernel matrix of a pencil-isometric orbit is Hermitian with at most one
negative eigenvalue: it is the pencil Gram matrix of the vectors `U (t i) e₀`. (No group law is needed.) -/
theorem kernel_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    ∃ hK : (kernelMat B ℓ U e₀ t).IsHermitian,
      (Finset.univ.filter fun i => hK.eigenvalues i < 0).card ≤ 1 :=
  Bridge.PencilGaps.pencilGram_card_negEigen_le_one B ℓ hℓ hℓp hH (fun i => U (t i) e₀)

/-- **The Eichler version.** The kernel matrix of an orbit in the Hilbert space (Eichler metric) is positive
semidefinite. -/
theorem kernel_posSemidef (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ)) (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    (kernelMatIp B U e₀ t).PosSemidef := by
  have h := Matrix.posSemidef_gram ℂ (fun i => B.toE (U (t i) e₀))
  have e : kernelMatIp B U e₀ t = Matrix.gram ℂ (fun i => B.toE (U (t i) e₀)) := by
    ext i j
    simp [kernelMatIp, Matrix.gram, B.ip_eq_inner]
  rw [e]; exact h

/-- Stationarity for the Eichler kernel of an `ip`-isometric semigroup. -/
theorem kernelMatIp_stationary (U : ℝ → (Fin B.H → ℂ) →ₗ[ℂ] (Fin B.H → ℂ))
    (hiso : ∀ s u v, B.ip (U s u) (U s v) = B.ip u v)
    (hgrp : ∀ s s', U (s + s') = U s ∘ₗ U s') (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMatIp B U e₀ t i j = B.ip e₀ (U (t j - t i) e₀) := by
  have h : U (t j) e₀ = U (t i) (U (t j - t i) e₀) := by
    have := hgrp (t i) (t j - t i)
    rw [add_sub_cancel] at this
    rw [this]; rfl
  simp only [kernelMatIp, Matrix.of_apply]
  rw [h, hiso]

end Kernel

/-! ### 5. Realisations -/

/-- An **Eichler realisation** of a form `Q` on test functions: `Q g h = ⟪v g, v h⟫`. -/
def EichlerRealisation (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) : Prop :=
  ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ), ∀ g h, Q g h = B.ip (v g) (v h)

/-- A **pencil realisation** of `Q` at the prime `ℓ`: `Q g h = [v g, v h]_ℓ`. -/
def PencilRealisation (ℓ : ℕ) (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) : Prop :=
  ∃ v : (ℝ → ℝ) → (Fin B.H → ℂ), ∀ g h, Q g h = B.pen ℓ (v g) (v h)

open Bridge.WeilWindow Bridge.WeilParity in
/-- **An Eichler realisation of the window form forces `WindowPositive`.** -/
theorem windowPositive_of_eichlerRealisation (a a' : ArithmeticFunction ℂ) (k : ℝ → ℝ) (N : ℕ)
    (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) (hQ : EichlerRealisation B Q)
    (hwin : ∀ g h : ℝ → ℝ, IsTest g → IsTest h → (∀ u, Real.log N / 2 ≤ |u| → g u = 0) →
      (∀ u, Real.log N / 2 ≤ |u| → h u = 0) → weilOf a a' k (conv g h) = Q g h) :
    WindowPositive a a' k N := by
  obtain ⟨v, hv⟩ := hQ
  exact Bridge.PencilGaps.windowPositive_of_eichlerGram_pol B a a' k N v
    fun g h hg hh hgs hhs => by rw [hwin g h hg hh hgs hhs, hv]

/-- **A pencil realisation forces `κ ≤ 1` on every finite family of test functions.** -/
theorem pencilRealisation_card_negEigen_le_one (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (hH : 0 < B.H)
    (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) (hQ : PencilRealisation B ℓ Q) {m : ℕ} (g : Fin m → (ℝ → ℝ)) :
    ∃ hH' : (Matrix.of fun i j => Q (g i) (g j) : Matrix (Fin m) (Fin m) ℂ).IsHermitian,
      (Finset.univ.filter fun i => hH'.eigenvalues i < 0).card ≤ 1 := by
  obtain ⟨v, hv⟩ := hQ
  have e : (Matrix.of fun i j => Q (g i) (g j) : Matrix (Fin m) (Fin m) ℂ) =
      Matrix.of fun i j => B.pen ℓ (v (g i)) (v (g j)) := by
    ext i j; simp [hv]
  rw [e]
  exact Bridge.PencilGaps.pencilGram_card_negEigen_le_one B ℓ hℓ hℓp hH (fun i => v (g i))

/-- **An Eichler realisation forces positive semidefiniteness on every finite family.** -/
theorem eichlerRealisation_posSemidef (Q : (ℝ → ℝ) → (ℝ → ℝ) → ℂ) (hQ : EichlerRealisation B Q)
    {m : ℕ} (g : Fin m → (ℝ → ℝ)) :
    (Matrix.of fun i j => Q (g i) (g j) : Matrix (Fin m) (Fin m) ℂ).PosSemidef := by
  obtain ⟨v, hv⟩ := hQ
  have h := Matrix.posSemidef_gram ℂ (fun i => B.toE (v (g i)))
  have e : (Matrix.of fun i j => Q (g i) (g j) : Matrix (Fin m) (Fin m) ℂ) =
      Matrix.gram ℂ (fun i => B.toE (v (g i))) := by
    ext i j
    simp [Matrix.gram, ← B.ip_eq_inner, hv]
  rw [e]; exact h

/-! ### 6. The Brandt flow as a realisation datum -/

/-- The matrix coefficients of the Brandt flow are bounded by the vector norms (`HilbertPolya.coefficient_bound`). -/
theorem flow_coefficient_bound (ℓ : ℕ) (t : ℝ) (u v : EuclideanSpace ℂ (Fin B.H)) :
    ‖inner ℂ u ((flow B ℓ t : EuclideanSpace ℂ (Fin B.H) →L[ℂ] EuclideanSpace ℂ (Fin B.H)) v)‖ ≤ ‖u‖ * ‖v‖ :=
  Bridge.HilbertPolya.coefficient_bound (hamTower B fun _ => ℓ) 0 t u v

/-- The Brandt flow's pencil kernel `[e₀, e^{iτH_ℓ} e₀]_{ℓ'}` is stationary. -/
theorem brandtFlow_kernelMat_stationary (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓp : Nat.Coprime ℓ p) (ℓ' : ℕ) (hℓ'0 : 0 < ℓ')
    {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMat B ℓ' (flowV B ℓ) e₀ t i j = B.pen ℓ' e₀ (flowV B ℓ (t j - t i) e₀) :=
  kernelMat_stationary B ℓ' (flowV B ℓ) (fun s u v => flowV_pen_isometry B ℓ hℓ hℓp ℓ' hℓ'0 s u v)
    (flowV_add B ℓ) e₀ t i j

/-- **The Brandt flow's pencil kernel has at most one negative square.** -/
theorem brandtFlow_kernel_card_negEigen_le_one (ℓ ℓ' : ℕ) (hℓ' : ℓ'.Prime) (hℓ'p : Nat.Coprime ℓ' p)
    (hH : 0 < B.H) {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    ∃ hK : (kernelMat B ℓ' (flowV B ℓ) e₀ t).IsHermitian,
      (Finset.univ.filter fun i => hK.eigenvalues i < 0).card ≤ 1 :=
  kernel_card_negEigen_le_one B ℓ' hℓ' hℓ'p hH (flowV B ℓ) e₀ t

/-- **The Brandt flow's Eichler kernel is stationary and positive semidefinite.** -/
theorem brandtFlow_kernelMatIp_stationary (ℓ : ℕ) {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) (i j : Fin m) :
    kernelMatIp B (flowV B ℓ) e₀ t i j = B.ip e₀ (flowV B ℓ (t j - t i) e₀) :=
  kernelMatIp_stationary B (flowV B ℓ) (flowV_ip_isometry B ℓ) (flowV_add B ℓ) e₀ t i j

theorem brandtFlow_kernel_posSemidef (ℓ : ℕ) {m : ℕ} (e₀ : Fin B.H → ℂ) (t : Fin m → ℝ) :
    (kernelMatIp B (flowV B ℓ) e₀ t).PosSemidef :=
  kernel_posSemidef B (flowV B ℓ) e₀ t

end Bridge.KreinLanger
end
end BrandtBridge

#print axioms BrandtBridge.Bridge.KreinLanger.ham_mulVec
#print axioms BrandtBridge.Bridge.KreinLanger.ham_selfAdjoint_ip
#print axioms BrandtBridge.Bridge.KreinLanger.ham_photon
#print axioms BrandtBridge.Bridge.KreinLanger.ham_cusp_bounds
#print axioms BrandtBridge.Bridge.KreinLanger.W_sq
#print axioms BrandtBridge.Bridge.KreinLanger.W_ip_isometry
#print axioms BrandtBridge.Bridge.KreinLanger.W_pen_isometry
#print axioms BrandtBridge.Bridge.KreinLanger.T_comm_self_pow
#print axioms BrandtBridge.Bridge.KreinLanger.T_comm_prime
#print axioms BrandtBridge.Bridge.KreinLanger.ham_comm_T
#print axioms BrandtBridge.Bridge.KreinLanger.ham_comm_W
#print axioms BrandtBridge.Bridge.KreinLanger.opM_T
#print axioms BrandtBridge.Bridge.KreinLanger.opM_toE
#print axioms BrandtBridge.Bridge.KreinLanger.opM_mul
#print axioms BrandtBridge.Bridge.KreinLanger.opM_commute
#print axioms BrandtBridge.Bridge.KreinLanger.opM_isSymmetric
#print axioms BrandtBridge.Bridge.KreinLanger.flow_coe
#print axioms BrandtBridge.Bridge.KreinLanger.flow_comm_of_commute
#print axioms BrandtBridge.Bridge.KreinLanger.flow_comm_T
#print axioms BrandtBridge.Bridge.KreinLanger.flow_comm_W
#print axioms BrandtBridge.Bridge.KreinLanger.flow_add
#print axioms BrandtBridge.Bridge.KreinLanger.flow_zero
#print axioms BrandtBridge.Bridge.KreinLanger.exp_apply_of_ker
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_apply
#print axioms BrandtBridge.Bridge.KreinLanger.toE_flowV
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_ip_isometry
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_add
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_zero
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_comm_of_commute
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_comm_T
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_comm_W
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_photon
#print axioms BrandtBridge.Bridge.KreinLanger.flowV_pen_isometry
#print axioms BrandtBridge.Bridge.KreinLanger.kernelMat_stationary
#print axioms BrandtBridge.Bridge.KreinLanger.kernel_card_negEigen_le_one
#print axioms BrandtBridge.Bridge.KreinLanger.kernel_posSemidef
#print axioms BrandtBridge.Bridge.KreinLanger.kernelMatIp_stationary
#print axioms BrandtBridge.Bridge.KreinLanger.windowPositive_of_eichlerRealisation
#print axioms BrandtBridge.Bridge.KreinLanger.pencilRealisation_card_negEigen_le_one
#print axioms BrandtBridge.Bridge.KreinLanger.eichlerRealisation_posSemidef
#print axioms BrandtBridge.Bridge.KreinLanger.flow_coefficient_bound
#print axioms BrandtBridge.Bridge.KreinLanger.brandtFlow_kernelMat_stationary
#print axioms BrandtBridge.Bridge.KreinLanger.brandtFlow_kernel_card_negEigen_le_one
#print axioms BrandtBridge.Bridge.KreinLanger.brandtFlow_kernelMatIp_stationary
#print axioms BrandtBridge.Bridge.KreinLanger.brandtFlow_kernel_posSemidef
