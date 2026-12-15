-- MOVED from intake/raw/plans_2026-11-21/theta_lifts/ThetaLifts.lean@b75b7a677 (whole file, raw).
import Vendor.Nov17.LatticeClasses
import Vendor.Whole.Nov19.BoundGivesHeat

/-!
# ThetaLifts: the outside tree's theta lifts on our modular forms

Tom, 2026-11-21: "we should have the same theta lifts on the modular forms".

The outside tree's `UpperTheory.TP.TLiftK` lifts an automorphic representation of a definite unitary group `U(X)`, `X` an
`n`-dimensional Hermitian space over a CM field `E/F` with Gram matrix `1`, to `U(W)` for every skew-Hermitian `W` of large
dimension `d`. The lift has archimedean weights given by `IsLiftWt`, and at every split place its local component is the
local theta correspondent (`LocPair`). This file puts the three pieces of that statement on our objects.

* **The equal-rank lift on every level.** A `YangMills.HalfStepFamily` (the left ideal classes of a definite quaternion order,
  `count` the Brandt matrix at `q`) has the theta series `θ_{ij} = Σ_n B_n(i, j) qⁿ`. `thetaCoeff F v w` is the `q`-th
  coefficient of `Σ m_i v_i w_j θ_{ij}` and `normCoeff` the first. `thetaCoeff_comm`: the lift is symmetric (Eichler's
  balance). `thetaCoeff_one`: the genus average has coefficient `(q + 1) Σ mᵢ`, the Eisenstein coefficient (Siegel–Weil at
  `q`). `thetaCoeff_eigen`: an eigenvector lifts to the form with eigenvalue `λ`. `ramanujan_iff_theta`: the family's
  bound of Ramanujan is the lift's coefficient bound `θ_q(Bu, u) ≤ 4q θ₁(u, u)` on mass-zero `u`. This is the form the
  every-level bound from the FLT statements (`RH.FLTRamanujan.Levels.ramanujan_every_level`) takes, and the form the
  pencil doors use.
* **The split places of the stable-range lift.** From rank `n` to rank `n + r` the unramified theta correspondence adds to the
  normalized Satake parameters the string `ℓ^{(r−1)/2 − j}`, `j < r`. `liftTrace` is the lifted Hecke trace at `ℓᵏ`.
  `stringParam_mul_symm`: the string is closed under `x ↦ 1/x`. `one_lt_stringParam_zero`: for `r ≥ 2` its top parameter
  exceeds `1`, so a lift of growing rank is never tempered. `liftTrace_ge`: the lifted trace at `ℓᵏ` is at least
  `ℓ^{k(r−1)/2} − |src k|`. Its non-tempered exponents `(r − 1)/2 − j` lie in `½ℤ`.
* **ζ against the string lattice.** `rh_iff_exponent_in_half_lattice`: `RiemannHypothesis` holds exactly when every zero `ρ`
  of `ξ` has its exponent `Re ρ − ½` in `½ℤ`, the lattice of the lifts' exponents. This is equivalent only because the strip
  `0 < Re ρ < 1` meets `½ℤ + ½` only at `½`. It names the open input on the lifts' lattice and proves nothing about zeros.
* **The Hermitian plane of the icosians.** `quaternion_normSq_hermitian`: in Hamilton's quaternions over any field,
  `x = a + b j` with `a = x.re + x.imI i`, `b = x.imJ + x.imK i` in `F(i)` has reduced norm `N(a) + N(b)`. The icosian
  algebra over `ℚ(√5)` is the Hermitian plane with Gram matrix `1` over `ℚ(√5, i)`, the `n = 2` source `TLiftK` takes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThetaLifts

open Finset YangMills

/-! ## The equal-rank lift on every level -/

section EqualRank

variable {ι : Type*} [Fintype ι] (F : HalfStepFamily ι)

/-- The half-step operator: the Brandt matrix at `q` acting on a function of the classes. -/
def hecke (u : ι → ℝ) : ι → ℝ := fun i => ∑ j, (F.count i j : ℝ) * u j

/-- **The theta lift's coefficient at `q`**: `θ_q(v, w) = Σ_i m_i v_i Σ_j count i j w_j`. -/
def thetaCoeff (v w : ι → ℝ) : ℝ := ∑ i, F.mass i * v i * hecke F w i

/-- **The theta lift's coefficient at `1`**: `θ₁(v, w) = Σ_i m_i v_i w_i` (`B₁` the identity). -/
def normCoeff (v w : ι → ℝ) : ℝ := ∑ i, F.mass i * v i * w i

/-- **The lift is symmetric** (Eichler's balance `m_i B(i, j) = m_j B(j, i)`). -/
theorem thetaCoeff_comm (v w : ι → ℝ) : thetaCoeff F v w = thetaCoeff F w v := by
  unfold thetaCoeff hecke
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hb := F.balance i j
  calc F.mass i * v i * ((F.count i j : ℝ) * w j) = (F.mass i * (F.count i j : ℝ)) * v i * w j := by ring
    _ = (F.mass j * (F.count j i : ℝ)) * v i * w j := by rw [hb]
    _ = F.mass j * w j * ((F.count j i : ℝ) * v i) := by ring

/-- **Siegel–Weil at `q`**: the genus average lifts to coefficient `(q + 1) Σ mᵢ`, the Eisenstein coefficient `σ₁(q)`. -/
theorem thetaCoeff_one : thetaCoeff F (fun _ => 1) (fun _ => 1) = ((F.q : ℝ) + 1) * ∑ i, F.mass i := by
  unfold thetaCoeff hecke
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hw : (∑ j, (F.count i j : ℝ)) = (F.q : ℝ) + 1 := by exact_mod_cast F.ward i
  simp only [mul_one, hw]
  ring

/-- **An eigenvector lifts to the eigenform**: `B v = λ v` gives `θ_q(v, v) = λ θ₁(v, v)`. -/
theorem thetaCoeff_eigen (v : ι → ℝ) (lam : ℝ) (hv : ∀ i, hecke F v i = lam * v i) :
    thetaCoeff F v v = lam * normCoeff F v v := by
  unfold thetaCoeff normCoeff
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [hv i]; ring

/-- `Σ mᵢ (B u)ᵢ² = θ_q(B u, u)`. -/
theorem sum_sq_hecke (u : ι → ℝ) :
    ∑ i, F.mass i * (∑ j, (F.count i j : ℝ) * u j) ^ 2 = thetaCoeff F (hecke F u) u := by
  unfold thetaCoeff
  exact Finset.sum_congr rfl fun i _ => by unfold hecke; ring

/-- **The bound of Ramanujan is the lift's coefficient bound**: `θ_q(Bu, u) ≤ 4q θ₁(u, u)` on mass-zero `u`. -/
theorem ramanujan_iff_theta : F.Ramanujan ↔
    ∀ u : ι → ℝ, (∑ i, F.mass i * u i = 0) → thetaCoeff F (hecke F u) u ≤ 4 * (F.q : ℝ) * normCoeff F u u := by
  unfold HalfStepFamily.Ramanujan
  have hn : ∀ u : ι → ℝ, normCoeff F u u = ∑ i, F.mass i * u i ^ 2 := fun u =>
    Finset.sum_congr rfl fun i _ => by ring
  simp_rw [sum_sq_hecke, hn]

end EqualRank

/-! ## The split places of the stable-range lift -/

/-- The `j`-th parameter of the string the lift from rank `n` to `n + r` adds at a split prime `ℓ`: `ℓ^{(r−1)/2 − j}`. -/
def stringParam (ℓ : ℝ) (r j : ℕ) : ℝ := ℓ ^ (((r : ℝ) - 1) / 2 - j)

/-- The lifted Hecke trace at `ℓᵏ`: the source's trace plus the string's. -/
def liftTrace (src : ℕ → ℝ) (ℓ : ℝ) (r k : ℕ) : ℝ := src k + ∑ j ∈ range r, stringParam ℓ r j ^ k

/-- The string is closed under `x ↦ 1/x`: the parameters `j` and `r − 1 − j` multiply to `1`. -/
theorem stringParam_mul_symm {ℓ : ℝ} (hℓ : 0 < ℓ) {r j : ℕ} (hj : j < r) :
    stringParam ℓ r j * stringParam ℓ r (r - 1 - j) = 1 := by
  unfold stringParam
  rw [← Real.rpow_add hℓ]
  have : ((r - 1 - j : ℕ) : ℝ) = (r : ℝ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [this]
  convert Real.rpow_zero ℓ using 2
  ring

/-- **A lift of growing rank is never tempered**: for `r ≥ 2` the top parameter `ℓ^{(r−1)/2}` exceeds `1`. -/
theorem one_lt_stringParam_zero {ℓ : ℝ} (hℓ : 1 < ℓ) {r : ℕ} (hr : 2 ≤ r) : 1 < stringParam ℓ r 0 := by
  unfold stringParam
  apply Real.one_lt_rpow hℓ
  have : (2 : ℝ) ≤ r := by exact_mod_cast hr
  push_cast
  linarith

/-- **The lifted trace carries the string's top term**: `liftTrace src ℓ r k ≥ ℓ^{k(r−1)/2} − |src k|` for `r ≥ 1`. -/
theorem liftTrace_ge (src : ℕ → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    stringParam ℓ r 0 ^ k - |src k| ≤ liftTrace src ℓ r k := by
  unfold liftTrace
  have hnn : ∀ j ∈ range r, 0 ≤ stringParam ℓ r j ^ k := fun j _ =>
    pow_nonneg (Real.rpow_nonneg hℓ.le _) k
  have h0 : stringParam ℓ r 0 ^ k ≤ ∑ j ∈ range r, stringParam ℓ r j ^ k :=
    Finset.single_le_sum hnn (Finset.mem_range.2 (by omega))
  have := neg_abs_le (src k)
  linarith

/-! ## ζ against the string lattice -/

/-- **RH holds exactly when every zero's exponent `Re ρ − ½` lies in `½ℤ`, the lattice of the lifts' exponents.** -/
theorem rh_iff_exponent_in_half_lattice :
    _root_.RiemannHypothesis ↔ ∀ u : RH.Thesis.Xi.XiZeros, ∃ m : ℤ, 2 * (u.val.re - 1 / 2) = m := by
  constructor
  · intro hRH u
    obtain ⟨hz, h0, h1⟩ := (RH.Thesis.Xi.xi_zero_iff u.val).1 u.property
    have hre : u.val.re = 1 / 2 := by
      refine hRH u.val hz ?_ ?_
      · rintro ⟨k, hk⟩
        have := congrArg Complex.re hk
        simp at this
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      · rintro h'
        rw [h'] at h1; norm_num at h1
    exact ⟨0, by rw [hre]; norm_num⟩
  · intro h
    apply RH.riemann_hypothesis_of_zeta_ne_zero
    intro s hs hz
    have hs1 : s.re < 1 := by
      by_contra hge; exact riemannZeta_ne_zero_of_one_le_re (not_lt.1 hge) hz
    have hxi : RH.Thesis.Xi.xi s = 0 := (RH.Thesis.Xi.xi_zero_iff s).2 ⟨hz, by linarith, hs1⟩
    obtain ⟨m, hm⟩ := h ⟨s, hxi⟩
    have hlo : (0 : ℝ) < m := by simp only at hm; rw [← hm]; linarith
    have hhi : (m : ℝ) < 1 := by simp only at hm; rw [← hm]; linarith
    have h1 : (0 : ℤ) < m := by exact_mod_cast hlo
    have h2 : m < (1 : ℤ) := by exact_mod_cast hhi
    omega

/-! ## The Hermitian plane of the icosians -/

/-- **Hamilton's quaternions are the Hermitian plane with Gram matrix `1` over `F(i)`**: `x = a + b j` with
`a = x.re + x.imI i`, `b = x.imJ + x.imK i` has reduced norm `N(a) + N(b)`. -/
theorem quaternion_normSq_hermitian {K : Type*} [Field K] (x : Quaternion K) :
    Quaternion.normSq x = (x.re ^ 2 + x.imI ^ 2) + (x.imJ ^ 2 + x.imK ^ 2) := by
  rw [Quaternion.normSq_def']
  ring

end RH.ThetaLifts

end

#print axioms RH.ThetaLifts.thetaCoeff_comm
#print axioms RH.ThetaLifts.thetaCoeff_one
#print axioms RH.ThetaLifts.thetaCoeff_eigen
#print axioms RH.ThetaLifts.ramanujan_iff_theta
#print axioms RH.ThetaLifts.stringParam_mul_symm
#print axioms RH.ThetaLifts.one_lt_stringParam_zero
#print axioms RH.ThetaLifts.liftTrace_ge
#print axioms RH.ThetaLifts.rh_iff_exponent_in_half_lattice
#print axioms RH.ThetaLifts.quaternion_normSq_hermitian
