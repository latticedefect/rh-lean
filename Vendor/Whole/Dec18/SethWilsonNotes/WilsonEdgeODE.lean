import Vendor.Whole.Dec16.WilsonBessel.WilsonBessel

/-!
# The one-link Wilson ratio below the Hecke edge at every spin

At every coupling matched at spin ½ (`r1 β = sech η`, `β, η > 0`), the spin-`k/2` one-link Wilson ratio is strictly
below the Hecke edge for every `k ≥ 2`: `decayRatio k β < heckeEdge k η` (`wilsonBelowEdgeFromThree`, and so
`RH.WilsonHecke.WilsonBelowEdge`, `wilsonBelowEdge`). With the tree's other half this is the chain
`0 < W_k < H_k < W₁ᵏ` (`wilson_sandwich`); at the bridge coupling `β*(q)` of `RH.ClassGaugeBridge` the Wilson ratio is
below the Ramanujan-edge ratio `a_k(2√q)/a_k(q + 1)` at every spin past ½ (`wilson_lt_edge_couplingStar`).

On the proof path: this discharges the open hypothesis of the doors `RH.WilsonBessel.wilsonBelowEdge_of_fromThree` and
`RH.WilsonHecke.sandwich_of_wilsonBelowEdge`, the comparison of the one-link SU(2) gauge law with the Hecke step at `q`
beyond spin ½ (the class–gauge bridge).

The route is Seth Schultz's comparison along `x = 2β`, carried out on the tree's Bessel integrals `bJ`:

* **Chebyshev side.** `cu n c = U_n(c)` and `cv n c = U_n'(c)` by their recursions (`hasDerivAt_cu`), with
  `U_n(cosh η) = boostChar n η` (`cu_cosh`). On `c ≥ 1`: `U_n ≥ 1` (`cu_ge_one`), the identity
  `(n + 1)U_{n+1} = (n + 2)c U_n + (c² − 1)U_n'` (`cu_K`), and Seth's two bounds on `c U_n'/U_n`:
  `n U_n ≤ c U_n'` (`cu_L`) and `3c U_n' ≤ n(n + 2) U_n` (`cu_U`), each by a two-step induction.
* **Along `x`.** `c(x) = 1/m(x)`, `m = J₂/J₁` (`cX`), `p = m' = 1 − m² − 3m/x ≥ 0` (`pX_nonneg`, from `r1_strictMono`),
  `H_k(x) = (k + 1)/U_k(c(x))` (`hX`), and `Φ_k = x^{k+1}(J₁ H_k − J_{k+1})` (`phiX`). Its derivative is
  `Φ_{n+1}' = x^{n+2} J₁ G_n + x Φ_n` (`hasDerivAt_phiX`) with `G_n ≥ 0` (`gX_nonneg`, from the two bounds and the
  identity). `Φ₂ > 0` is `RH.WilsonBessel.gW_pos` (`phiX_two_pos`); `Φ_k → 0` at `0⁺` (`tendsto_phiX`); so every
  `Φ_k` with `k ≥ 2` is positive (`phiX_pos`), which is `W_k < H_k`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WilsonEdgeODE

open Real RH.BoostRotation RH.ClassGaugeBridge RH.HeckeAngleLaw RH.WilsonHecke RH.WilsonBessel Set Filter Topology

/-! ## The Chebyshev polynomials of the second kind, by their recursion -/

/-- **`U_n(c)`**, the Chebyshev polynomial of the second kind. -/
def cu : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, c => 2 * c
  | n + 2, c => 2 * c * cu (n + 1) c - cu n c

/-- **`U_n'(c)`**, the product rule applied to the recursion. -/
def cv : ℕ → ℝ → ℝ
  | 0, _ => 0
  | 1, _ => 2
  | n + 2, c => 2 * cu (n + 1) c + 2 * c * cv (n + 1) c - cv n c

theorem cu_zero (c : ℝ) : cu 0 c = 1 := rfl
theorem cu_one (c : ℝ) : cu 1 c = 2 * c := rfl
theorem cu_succ_succ (n : ℕ) (c : ℝ) : cu (n + 2) c = 2 * c * cu (n + 1) c - cu n c := rfl
theorem cv_zero (c : ℝ) : cv 0 c = 0 := rfl
theorem cv_one (c : ℝ) : cv 1 c = 2 := rfl
theorem cv_succ_succ (n : ℕ) (c : ℝ) :
    cv (n + 2) c = 2 * cu (n + 1) c + 2 * c * cv (n + 1) c - cv n c := rfl

/-- **`cv n` is the derivative of `cu n`**, everywhere. -/
theorem hasDerivAt_cu (c : ℝ) : ∀ n : ℕ, HasDerivAt (cu n) (cv n c) c
  | 0 => by
    have e : cu 0 = fun _ => (1 : ℝ) := funext fun _ => rfl
    rw [e]; exact hasDerivAt_const c 1
  | 1 => by
    have e : cu 1 = fun y => 2 * y := funext fun _ => rfl
    rw [e, cv_one]; simpa using (hasDerivAt_id' c).const_mul (2 : ℝ)
  | n + 2 => by
    have e : cu (n + 2) = fun y => 2 * y * cu (n + 1) y - cu n y := funext fun _ => rfl
    rw [e, cv_succ_succ]
    have h := (((hasDerivAt_id' c).const_mul (2 : ℝ)).mul (hasDerivAt_cu c (n + 1))).sub (hasDerivAt_cu c n)
    refine h.congr_deriv ?_
    ring

/-- **At `c = cosh η` the recursion is the boost character**: `U_n(cosh η) = boostChar n η`. -/
theorem cu_cosh (η : ℝ) : ∀ n : ℕ, cu n (cosh η) = boostChar n η
  | 0 => by rw [cu_zero, boostChar_zero]
  | 1 => by rw [cu_one, boostChar_one]
  | n + 2 => by rw [cu_succ_succ, boostChar_succ_succ, cu_cosh η n, cu_cosh η (n + 1)]

/-- **`U_n ≥ 1` and nondecreasing in `n`** on `c ≥ 1`. -/
theorem cu_ge_one {c : ℝ} (hc : 1 ≤ c) : ∀ n : ℕ, 1 ≤ cu n c ∧ cu n c ≤ cu (n + 1) c
  | 0 => by rw [cu_zero, cu_one]; constructor <;> linarith
  | n + 1 => by
    obtain ⟨h1, h2⟩ := cu_ge_one hc n
    refine ⟨by linarith, ?_⟩
    rw [cu_succ_succ]
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (by linarith : (0 : ℝ) ≤ cu (n + 1) c)]

/-- **The derivative identity** `(n + 1) U_{n+1} = (n + 2) c U_n + (c² − 1) U_n'`, at every `c`. -/
theorem cu_K (c : ℝ) : ∀ n : ℕ,
    ((n : ℝ) + 1) * cu (n + 1) c = ((n : ℝ) + 2) * c * cu n c + (c ^ 2 - 1) * cv n c
  | 0 => by rw [cu_one, cu_zero, cv_zero]; push_cast; ring
  | 1 => by rw [cu_succ_succ, cu_one, cu_zero, cv_one]; push_cast; ring
  | n + 2 => by
    have K0 := cu_K c n
    have K1 := cu_K c (n + 1)
    have R : cu (n + 2) c = 2 * c * cu (n + 1) c - cu n c := rfl
    have e3 : cu (n + 2 + 1) c = 2 * c * cu (n + 2) c - cu (n + 1) c := rfl
    rw [e3, cv_succ_succ]
    push_cast at K1 ⊢
    linear_combination 2 * c * K1 - K0 - ((n : ℝ) + 2) * c * R

/-- **`c U_{n+1}' − U_n' = (n + 1) U_{n+1}`**, at every `c`. -/
theorem cv_J (c : ℝ) : ∀ n : ℕ, c * cv (n + 1) c - cv n c = ((n : ℝ) + 1) * cu (n + 1) c
  | 0 => by rw [cv_one, cv_zero, cu_one]; push_cast; ring
  | n + 1 => by
    have J0 := cv_J c n
    have K1 := cu_K c (n + 1)
    have e : cv (n + 1 + 1) c = 2 * cu (n + 1) c + 2 * c * cv (n + 1) c - cv n c := rfl
    rw [e]
    push_cast at K1 ⊢
    linear_combination c * J0 - K1

/-- **`U_{n+2}' = U_n' + 2(n + 2) U_{n+1}`**. -/
theorem cv_V (c : ℝ) (n : ℕ) : cv (n + 2) c = cv n c + 2 * ((n : ℝ) + 2) * cu (n + 1) c := by
  have J0 := cv_J c n
  rw [cv_succ_succ]
  linear_combination 2 * J0

/-- **Seth's lower bound** `n U_n ≤ c U_n'` on `c ≥ 1` (`c U_n'/U_n ≥ n`). -/
theorem cu_L {c : ℝ} (hc : 1 ≤ c) : ∀ n : ℕ, (n : ℝ) * cu n c ≤ c * cv n c
  | 0 => by rw [cv_zero]; simp
  | 1 => by rw [cu_one, cv_one]; push_cast; nlinarith
  | n + 2 => by
    have L0 := cu_L hc n
    have hu := (cu_ge_one hc n).1
    rw [cv_V, cu_succ_succ]
    push_cast
    nlinarith

/-- **`(n + 2) U_n ≤ (n + 1) c U_{n+1}`** on `c ≥ 1`. -/
theorem cu_Q {c : ℝ} (hc : 1 ≤ c) (n : ℕ) : ((n : ℝ) + 2) * cu n c ≤ ((n : ℝ) + 1) * c * cu (n + 1) c := by
  have K := cu_K c n
  have L := cu_L hc n
  have hu := (cu_ge_one hc n).1
  have hc0 : 0 < c := by linarith
  have hv : 0 ≤ cv n c := by
    have : 0 ≤ c * cv n c := le_trans (mul_nonneg (Nat.cast_nonneg n) (by linarith)) L
    exact nonneg_of_mul_nonneg_right (by linarith [this]) hc0 |> fun h => by nlinarith
  have h1 : 0 ≤ c * (c ^ 2 - 1) * cv n c := mul_nonneg (mul_nonneg hc0.le (by nlinarith)) hv
  have h2 : ((n : ℝ) + 2) * cu n c ≤ ((n : ℝ) + 2) * c ^ 2 * cu n c := by
    have : (1 : ℝ) ≤ c ^ 2 := by nlinarith
    have hn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hn (by linarith : (0 : ℝ) ≤ cu n c))]
  have e : ((n : ℝ) + 1) * c * cu (n + 1) c = ((n : ℝ) + 2) * c ^ 2 * cu n c + c * (c ^ 2 - 1) * cv n c := by
    linear_combination c * K
  linarith

/-- **Seth's upper bound** `3c U_n' ≤ n(n + 2) U_n` on `c ≥ 1` (`c U_n'/U_n ≤ n(n + 2)/3`). -/
theorem cu_U {c : ℝ} (hc : 1 ≤ c) : ∀ n : ℕ, 3 * c * cv n c ≤ (n : ℝ) * ((n : ℝ) + 2) * cu n c
  | 0 => by rw [cv_zero]; simp
  | 1 => by rw [cu_one, cv_one]; push_cast; nlinarith
  | n + 2 => by
    have U0 := cu_U hc n
    have Q := cu_Q hc n
    rw [cv_V, cu_succ_succ]
    push_cast
    have hn : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
    nlinarith [mul_nonneg hn (sub_nonneg.2 Q)]

/-! ## Along `x = 2β` -/

/-- **`c(x) = 1/m(x)`**, `m = J₂/J₁ = mR`: `cosh η` at the coupling matched at spin ½. -/
def cX (x : ℝ) : ℝ := 1 / mR x

/-- **`p(x) = m'(x) = 1 − m² − 3m/x`**. -/
def pX (x : ℝ) : ℝ := 1 - mR x ^ 2 - 3 * mR x / x

/-- **The Hecke edge at spin `k/2` along `x`**: `(k + 1)/U_k(c(x))`. -/
def hX (k : ℕ) (x : ℝ) : ℝ := ((k : ℝ) + 1) / cu k (cX x)

/-- **Seth's comparison function** `Φ_k(x) = x^{k+1}(J₁(x) H_k(x) − J_{k+1}(x))`. -/
def phiX (k : ℕ) (x : ℝ) : ℝ := x ^ (k + 1) * (bJ 1 x * hX k x - bJ (k + 1) x)

/-- The derivative of the edge along `x`: `(k + 1) U_k'(c) c² p / U_k(c)²`. -/
def hXd (k : ℕ) (x : ℝ) : ℝ := ((k : ℝ) + 1) * cv k (cX x) * cX x ^ 2 * pX x / cu k (cX x) ^ 2

/-- **Seth's comparison term** `G_n = H_{n+1}' + ((n + 3)/x + m) H_{n+1} − H_n`. -/
def gX (n : ℕ) (x : ℝ) : ℝ := hXd (n + 1) x + (((n : ℝ) + 3) / x + mR x) * hX (n + 1) x - hX n x

theorem one_lt_cX {x : ℝ} (hx : 0 < x) : 1 < cX x := by
  unfold cX
  rw [lt_div_iff₀ (mR_pos hx), one_mul]
  exact mR_lt_one hx

theorem mR_eq_inv_cX (x : ℝ) : mR x = 1 / cX x := by
  unfold cX; rw [one_div_one_div]

/-- **`m' ≥ 0`**: `m(x) = r1(x/2)` and `r1` is increasing (`RH.ClassGaugeBridge.r1_strictMono`). -/
theorem pX_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ pX x := by
  have hd : HasDerivAt (fun y => r1 (y / 2)) (pX x) x := by
    refine (hasDerivAt_mR hx).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [r1_eq_mR (half_pos hy)]
    congr 1; ring
  exact hd.nonneg_of_monotone (r1_strictMono.monotone.comp fun a b hab => by
    show a / 2 ≤ b / 2
    linarith)

theorem hasDerivAt_cX {x : ℝ} (hx : 0 < x) : HasDerivAt cX (-(cX x ^ 2 * pX x)) x := by
  have hm := mR_pos hx
  have h := (hasDerivAt_mR hx).inv hm.ne'
  have e : cX = fun y => (mR y)⁻¹ := funext fun y => by unfold cX; rw [one_div]
  rw [e]
  refine h.congr_deriv ?_
  unfold pX
  field_simp

theorem cu_cX_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < cu k (cX x) := by
  linarith [(cu_ge_one (one_lt_cX hx).le k).1]

theorem hasDerivAt_hX (k : ℕ) {x : ℝ} (hx : 0 < x) : HasDerivAt (hX k) (hXd k x) x := by
  have hu := cu_cX_pos k hx
  have h1 := (hasDerivAt_cu (cX x) k).comp x (hasDerivAt_cX hx)
  have h2 := (hasDerivAt_const x ((k : ℝ) + 1)).div h1 hu.ne'
  refine h2.congr_deriv ?_
  unfold hXd
  simp only [Function.comp_apply]
  field_simp
  ring

/-- **The derivative of `Φ`**: `Φ_{n+1}' = x^{n+2} J₁ G_n + x Φ_n`. -/
theorem hasDerivAt_phiX (n : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (phiX (n + 1)) (x ^ (n + 2) * bJ 1 x * gX n x + x * phiX n x) x := by
  have hx0 : x ≠ 0 := hx.ne'
  have hJ1pos := bJ_pos 1 hx
  have hP := hasDerivAt_pow (n + 2) x
  have hJ1 := hasDerivAt_bJ 1 hx0
  have hJ := hasDerivAt_bJ (n + 2) hx0
  have hH := hasDerivAt_hX (n + 1) hx
  have hrec : x * (bJ (n + 1) x - bJ (n + 3) x) = 2 * ((n : ℝ) + 2) * bJ (n + 2) x := by
    have h := bJ_rec (n + 1) x
    push_cast at h
    linear_combination h
  have h := hP.mul ((hJ1.mul hH).sub hJ)
  have e : phiX (n + 1) = fun y => y ^ (n + 2) * (bJ 1 y * hX (n + 1) y - bJ (n + 2) y) := by
    funext y; rfl
  rw [e]
  refine h.congr_deriv ?_
  have key : ((n + 2 : ℕ) : ℝ) * x ^ (n + 2 - 1) * (bJ 1 x * hX (n + 1) x - bJ (n + 2) x) +
      x ^ (n + 2) * ((bJ (1 + 1) x + ((1 : ℕ) : ℝ) / x * bJ 1 x) * hX (n + 1) x + bJ 1 x * hXd (n + 1) x -
        (bJ (n + 2 + 1) x + ((n + 2 : ℕ) : ℝ) / x * bJ (n + 2) x)) -
      (x ^ (n + 2) * bJ 1 x * gX n x + x * phiX n x) =
      x ^ (n + 1) * (x * (bJ (n + 1) x - bJ (n + 3) x) - 2 * ((n : ℝ) + 2) * bJ (n + 2) x) := by
    unfold gX phiX mR
    rw [show n + 2 - 1 = n + 1 by omega]
    push_cast
    field_simp
    ring
  rw [hrec, sub_self, mul_zero, sub_eq_zero] at key
  exact key

/-- **`G_n ≥ 0`**: the `p`-part by `(n + 2)U_{n+1} ≤ c U_{n+1}'` (`cu_L`), the rest by the identity `cu_K` and
`3c U_n' ≤ n(n + 2)U_n` (`cu_U`). -/
theorem gX_nonneg (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 ≤ gX n x := by
  have hc : 1 < cX x := one_lt_cX hx
  have hp : 0 ≤ pX x := pX_nonneg hx
  have hm : mR x = 1 / cX x := mR_eq_inv_cX x
  set c := cX x with hcdef
  have hc0 : 0 < c := by linarith
  have hix : 1 / x = (c ^ 2 - 1 - pX x * c ^ 2) / (3 * c) := by
    unfold pX; rw [hm]; field_simp; ring
  have hU : 0 < cu (n + 1) c := by linarith [(cu_ge_one hc.le (n + 1)).1]
  have hUp : 0 < cu n c := by linarith [(cu_ge_one hc.le n).1]
  have hU0 : cu (n + 1) c ≠ 0 := hU.ne'
  have hUp0 : cu n c ≠ 0 := hUp.ne'
  have hK := cu_K c n
  have hL := cu_L hc.le (n + 1)
  have hUb := cu_U hc.le n
  have e : gX n x = ((n : ℝ) + 2) * pX x * c * (3 * c * cv (n + 1) c - ((n : ℝ) + 3) * cu (n + 1) c) /
        (3 * cu (n + 1) c ^ 2) +
      (((n : ℝ) + 2) * cu n c * (((n : ℝ) + 3) * (c ^ 2 - 1) + 3) - 3 * c * ((n : ℝ) + 1) * cu (n + 1) c) /
        (3 * c * cu (n + 1) c * cu n c) := by
    unfold gX hXd hX
    rw [← hcdef, hm, show ((n : ℝ) + 3) / x = ((n : ℝ) + 3) * (1 / x) by ring, hix]
    simp only [Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  set U := cu (n + 1) c
  set V := cv (n + 1) c
  set Up := cu n c
  set Vp := cv n c
  set N := ((n : ℝ) + 2) * Up * (((n : ℝ) + 3) * (c ^ 2 - 1) + 3) - 3 * c * ((n : ℝ) + 1) * U with hN
  have hN' : N = (c ^ 2 - 1) * ((n : ℝ) * ((n : ℝ) + 2) * Up - 3 * c * Vp) := by
    rw [hN]; linear_combination (-3 * c) * hK
  rw [e]
  apply add_nonneg
  · apply div_nonneg _ (by positivity)
    push_cast at hL
    have : 0 ≤ 3 * c * V - ((n : ℝ) + 3) * U := by nlinarith
    positivity
  · apply div_nonneg _ (by positivity)
    rw [hN']
    exact mul_nonneg (by nlinarith) (by linarith)

/-! ## `Φ_k > 0` for every `k ≥ 2` -/

theorem continuous_bJ (n : ℕ) : Continuous (bJ n) := by
  rw [continuous_iff_continuousAt]
  intro x
  cases n with
  | zero => exact (hasDerivAt_bJ_zero x).continuousAt
  | succ n => exact (hasDerivAt_bJ_succ n x).continuousAt

theorem hX_pos (k : ℕ) {x : ℝ} (hx : 0 < x) : 0 < hX k x := by
  unfold hX; exact div_pos (by positivity) (cu_cX_pos k hx)

theorem hX_le (k : ℕ) {x : ℝ} (hx : 0 < x) : hX k x ≤ (k : ℝ) + 1 := by
  unfold hX
  rw [div_le_iff₀ (cu_cX_pos k hx)]
  have := (cu_ge_one (one_lt_cX hx).le k).1
  nlinarith

/-- **`Φ_k → 0` at `0⁺`**: `|Φ_k(y)| ≤ y^{k+1}((k + 1)|J₁(y)| + |J_{k+1}(y)|)`. -/
theorem tendsto_phiX (k : ℕ) : Tendsto (phiX k) (𝓝[>] 0) (𝓝 0) := by
  have hc1 := continuous_bJ 1
  have hck := continuous_bJ (k + 1)
  have hb : Tendsto (fun y : ℝ => y ^ (k + 1) * (((k : ℝ) + 1) * |bJ 1 y| + |bJ (k + 1) y|))
      (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun y : ℝ => y ^ (k + 1) * (((k : ℝ) + 1) * |bJ 1 y| + |bJ (k + 1) y|)) := by
      fun_prop
    have h := hcont.tendsto 0
    simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  apply squeeze_zero_norm' _ hb
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hy0 : 0 < y := hy
  have h0 := hX_pos k hy0
  have h1 := hX_le k hy0
  unfold phiX
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (pow_pos hy0 _)]
  apply mul_le_mul_of_nonneg_left _ (pow_pos hy0 _).le
  calc |bJ 1 y * hX k y - bJ (k + 1) y| ≤ |bJ 1 y * hX k y| + |bJ (k + 1) y| := abs_sub _ _
    _ = |bJ 1 y| * hX k y + |bJ (k + 1) y| := by rw [abs_mul, abs_of_pos h0]
    _ ≤ ((k : ℝ) + 1) * |bJ 1 y| + |bJ (k + 1) y| := by nlinarith [abs_nonneg (bJ 1 y)]

/-- **A function with positive derivative on `(0, ∞)` and limit `0` at `0⁺` is positive there.** -/
theorem pos_of_deriv_pos {f f' : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (hpos : ∀ x, 0 < x → 0 < f' x) (hlim : Tendsto f (𝓝[>] 0) (𝓝 0)) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have hmono : StrictMonoOn f (Ioi 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
    · exact fun y hy => (hd y hy).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Ioi] at hy
      rw [(hd y hy).deriv]
      exact hpos y hy
  have hx2 : 0 < x / 2 := half_pos hx
  have h2 : 0 ≤ f (x / 2) := by
    apply le_of_tendsto hlim
    filter_upwards [Ioo_mem_nhdsGT hx2] with y hy
    exact (hmono hy.1 hx2 hy.2).le
  have h3 : f (x / 2) < f x := hmono hx2 hx (by linarith)
  linarith

/-- **Spin 1**: `Φ₂ > 0`, from `RH.WilsonBessel.gW_pos`. -/
theorem phiX_two_pos {x : ℝ} (hx : 0 < x) : 0 < phiX 2 x := by
  have hc := one_lt_cX hx
  have hm := mR_eq_inv_cX x
  set c := cX x with hcdef
  have hc0 : 0 < c := by linarith
  have hJ1 := bJ_pos 1 hx
  have hG := gW_pos hx
  unfold gW at hG
  rw [hm] at hG
  have key : x * c * (c ^ 2 - 1) < 4 * c ^ 2 - 1 := by
    have h3 : 0 < c ^ 3 := by positivity
    have : 0 < (1 / c * (4 - (1 / c) ^ 2) - x * (1 - (1 / c) ^ 2)) * c ^ 3 := mul_pos hG h3
    have e : (1 / c * (4 - (1 / c) ^ 2) - x * (1 - (1 / c) ^ 2)) * c ^ 3 =
        4 * c ^ 2 - 1 - x * c * (c ^ 2 - 1) := by
      field_simp
    linarith
  have hd : 0 < 4 * c ^ 2 - 1 := by nlinarith
  have h2 : bJ 2 x = bJ 1 x / c := by
    have : bJ 2 x / bJ 1 x = 1 / c := hm
    field_simp at this ⊢; linarith
  have r1 := bJ_rec 1 x
  push_cast at r1
  have h3 : bJ 3 x = bJ 1 x - 4 * bJ 2 x / x := by field_simp; linarith
  have hcu : cu 2 c = 4 * c ^ 2 - 1 := by rw [cu_succ_succ, cu_one, cu_zero]; ring
  have e : phiX 2 x = x ^ 3 * (bJ 1 x * (4 * ((4 * c ^ 2 - 1) - x * c * (c ^ 2 - 1)))) /
      (c * x * (4 * c ^ 2 - 1)) := by
    unfold phiX hX
    rw [← hcdef, hcu, show 2 + 1 = 3 from rfl, h3, h2]
    push_cast
    field_simp
    ring
  rw [e]
  apply div_pos _ (by positivity)
  have : 0 < 4 * ((4 * c ^ 2 - 1) - x * c * (c ^ 2 - 1)) := by linarith
  positivity

/-- **`Φ_k > 0` for every `k ≥ 2` and `x > 0`**: by induction, `Φ_{k+1}' = x^{k+2}J₁G + xΦ_k > 0`. -/
theorem phiX_pos : ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 < phiX (n + 2) x
  | 0, _, hx => phiX_two_pos hx
  | n + 1, x, hx => by
    have ih := phiX_pos n
    refine pos_of_deriv_pos (f := phiX (n + 2 + 1))
      (f' := fun y => y ^ (n + 2 + 2) * bJ 1 y * gX (n + 2) y + y * phiX (n + 2) y)
      (fun y hy => hasDerivAt_phiX (n + 2) hy) (fun y hy => ?_) (tendsto_phiX _) hx
    have h1 : 0 ≤ y ^ (n + 2 + 2) * bJ 1 y * gX (n + 2) y :=
      mul_nonneg (mul_nonneg (pow_pos hy _).le (bJ_pos 1 hy).le) (gX_nonneg (n + 2) hy)
    have h2 : 0 < y * phiX (n + 2) y := mul_pos hy (ih y hy)
    linarith

/-- **`W_k < H_k` along `x`**, every `k ≥ 2`. -/
theorem wilson_lt_hX {k : ℕ} (hk : 2 ≤ k) {x : ℝ} (hx : 0 < x) : bJ (k + 1) x / bJ 1 x < hX k x := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have h := phiX_pos n x hx
  unfold phiX at h
  have hJ1 := bJ_pos 1 hx
  have hd : 0 < bJ 1 x * hX (n + 2) x - bJ (n + 2 + 1) x := (mul_pos_iff_of_pos_left (pow_pos hx _)).1 h
  rw [div_lt_iff₀ hJ1]
  linarith

/-! ## The open half, closed -/

/-- **`W_k < H_k` from spin 3/2 on**, at every coupling matched at spin ½. -/
theorem wilsonBelowEdgeFromThree : WilsonBelowEdgeFromThree := by
  intro β η hβ hη hr k hk
  have hx : 0 < 2 * β := by positivity
  have hc : cX (2 * β) = cosh η := by
    unfold cX; rw [← r1_eq_mR hβ, hr, one_div_one_div]
  rw [decayRatio_eq k hβ]
  have h := wilson_lt_hX (by omega : 2 ≤ k) hx
  unfold hX at h
  rw [hc, cu_cosh] at h
  exact h

/-- **Seth Schultz's other half**: `0 < W_k < H_k` for every `k ≥ 2`. -/
theorem wilsonBelowEdge : WilsonBelowEdge := wilsonBelowEdge_of_fromThree wilsonBelowEdgeFromThree

/-- **The full chain** `0 < W_k < H_k < W₁ᵏ` at every coupling matched at spin ½, every `k ≥ 2`. -/
theorem wilson_sandwich {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hr : r1 β = 1 / cosh η) {k : ℕ} (hk : 2 ≤ k) :
    0 < decayRatio k β ∧ decayRatio k β < heckeEdge k η ∧ heckeEdge k η < decayRatio 1 β ^ k :=
  sandwich_of_wilsonBelowEdge wilsonBelowEdge hβ hη hr hk

/-- **At the bridge coupling `β*(q)`**, for every `q > 1` and `k ≥ 2`: the Wilson ratio is below the Ramanujan-edge
ratio `a_k(2√q)/a_k(q + 1)`, which is below the `k`-th power of the spin-½ ratio. -/
theorem wilson_lt_edge_couplingStar {q : ℝ} (hq : 1 < q) {k : ℕ} (hk : 2 ≤ k) :
    decayRatio k (couplingStar q) < heckePow q (2 * √q) k / heckePow q (q + 1) k ∧
      heckePow q (2 * √q) k / heckePow q (q + 1) k < decayRatio 1 (couplingStar q) ^ k := by
  have hη := rapidity_pos hq
  obtain ⟨-, hr⟩ := couplingStar_spec hq
  have hβ : 0 < couplingStar q := by
    have hb := (couplingStar_bounds hq).1
    have : 0 < 3 / 2 * (1 / cosh (rapidity q)) := by positivity
    linarith
  rw [edge_ratio (by linarith) k]
  exact ⟨(wilson_sandwich hβ hη hr hk).2.1, (wilson_sandwich hβ hη hr hk).2.2⟩

end RH.WilsonEdgeODE
