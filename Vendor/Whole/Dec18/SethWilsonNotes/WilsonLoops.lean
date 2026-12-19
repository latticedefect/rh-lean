import Vendor.Whole.Dec18.SethWilsonNotes.WilsonEdgeODE

/-!
# Planar Wilson loops of a class law: the area law, and its tensions against the Hecke edge

A central law on SU(2) is read through its class angle (`ClassLaw`: an expectation on functions of the angle). Two such
laws compose by the conjugation average (`ClassLaw.conv`, `conjAvg`): the angle `γ` with
`cos γ = cos α cos β − t sin α sin β`, `t` uniform on `[−1, 1]`. For SU(2) this is the angle law of `x · u y u⁻¹`, `u`
Haar (Archimedes on S²); here it is the definition. The character product formula
`½∫₋₁¹ U_k(cos α cos β − t sin α sin β) dt = U_k(cos α) U_k(cos β)/(k + 1)` (`conjAvg_cu`) makes the spin-`k/2` ratio
`⟨χ_k⟩/(k + 1)` multiplicative (`ClassLaw.ratio_conv`). So the `(n + 1)`-fold composition has ratio `ratioⁿ⁺¹`
(`ClassLaw.ratio_pow`): the area law. In 2D lattice gauge theory, after axial gauge fixing, a planar Wilson loop is
such an ordered product of independent plaquette variables.

* **Wilson.** For the one-link Wilson law `e^{2β cos θ} sin²θ dθ / Z` (`wilsonLaw`) the ratio is `decayRatio k β`
  (`wilsonLaw_ratio`), so a loop through `A` plaquettes has ratio `W_k(β)^A` (`wilson_area_law`), with string tension
  `σ_k = −log W_k` (`tension`, `wilson_area_law_exp`).
* **Hecke.** For the Hecke angle law of `RH.HeckeAngleLaw` (`heckeLaw`, Kesten–McKay) the ratio is `e^{−kη}/(k + 1)` at
  even `k` and `0` at odd `k` (`heckeLaw_ratio`): its fundamental loops vanish, and its adjoint loops decay at
  `log(3q)` per plaquette (`hecke_adjoint_area_law`), the tension of `RH.HeckeGauge.strip_gap`.
* **Joined at the bridge coupling.** At `β*(q)` the Wilson fundamental tension is `log((q + 1)/(2√q))`, the log of
  the trivial eigenvalue over the Ramanujan bound (`tension_one_couplingStar`); at every coupling matched at spin ½ the
  Hecke-edge tension lies strictly between `k σ₁` and `σ_k` (`tension_between`, from
  `RH.WilsonEdgeODE.wilson_sandwich`).

On the proof path: these state the one-link comparison of `RH.ClassGaugeBridge`, `RH.WilsonEdgeODE` and
`RH.HeckeAngleLaw` as statements about Wilson loops of class laws.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WilsonLoops

open Real RH.BoostRotation RH.ClassGaugeBridge RH.HeckeAngleLaw RH.WilsonHecke RH.WilsonBessel RH.WilsonEdgeODE

/-! ## The characters as the Chebyshev recursion -/

/-- **`χ_k(θ) = U_k(cos θ)`**. -/
theorem su2Char_eq_cu (θ : ℝ) : ∀ k : ℕ, su2Char k θ = cu k (cos θ)
  | 0 => by rw [su2Char_zero, cu_zero]
  | 1 => by rw [su2Char_one, cu_one]
  | k + 2 => by rw [su2Char_succ_succ, cu_succ_succ, su2Char_eq_cu θ k, su2Char_eq_cu θ (k + 1)]

theorem cu_cos_mul_sin (θ : ℝ) (k : ℕ) : cu k (cos θ) * sin θ = sin (((k : ℝ) + 1) * θ) := by
  rw [← su2Char_eq_cu, su2Char_mul_sin]

theorem cu_neg (c : ℝ) : ∀ k : ℕ, cu k (-c) = (-1) ^ k * cu k c
  | 0 => by simp [cu_zero]
  | 1 => by rw [cu_one, cu_one]; ring
  | k + 2 => by rw [cu_succ_succ, cu_succ_succ, cu_neg c k, cu_neg c (k + 1)]; ring

theorem cu_at_one : ∀ k : ℕ, cu k 1 = (k : ℝ) + 1
  | 0 => by rw [cu_zero]; simp
  | 1 => by rw [cu_one]; norm_num
  | k + 2 => by rw [cu_succ_succ, cu_at_one k, cu_at_one (k + 1)]; push_cast; ring

theorem continuous_cu (k : ℕ) : Continuous (cu k) :=
  continuous_iff_continuousAt.2 fun c => (hasDerivAt_cu c k).continuousAt

/-! ## The character product formula -/

/-- **The conjugation average** of a function of `cos γ`: `½ ∫₋₁¹ f(cos α cos β − t sin α sin β) dt` (for SU(2), the
expectation of `f(cos γ)`, `γ` the class angle of `x · u y u⁻¹`, `x` of angle `α`, `y` of angle `β`, `u` Haar). -/
def conjAvg (f : ℝ → ℝ) (α β : ℝ) : ℝ := (1 / 2) * ∫ t in (-1 : ℝ)..1, f (cos α * cos β - t * (sin α * sin β))

theorem conjAvg_const_mul (c : ℝ) (f : ℝ → ℝ) (α β : ℝ) :
    conjAvg (fun z => c * f z) α β = c * conjAvg f α β := by
  unfold conjAvg; rw [intervalIntegral.integral_const_mul]; ring

/-- The two ends of the conjugation average: `cos(α ∓ β)`. -/
theorem conjAvg_arg_mem (α β : ℝ) {t : ℝ} (ht : t ∈ Set.uIcc (-1 : ℝ) 1) :
    -1 ≤ cos α * cos β - t * (sin α * sin β) ∧ cos α * cos β - t * (sin α * sin β) ≤ 1 := by
  rw [Set.uIcc_of_le (by norm_num)] at ht
  obtain ⟨h1, h2⟩ := ht
  have e : cos α * cos β - t * (sin α * sin β) = (1 - t) / 2 * cos (α - β) + (1 + t) / 2 * cos (α + β) := by
    rw [cos_sub, cos_add]; ring
  rw [e]
  have a1 := neg_one_le_cos (α - β)
  have a2 := cos_le_one (α - β)
  have b1 := neg_one_le_cos (α + β)
  have b2 := cos_le_one (α + β)
  have p1 : 0 ≤ (1 - t) / 2 := by linarith
  have p2 : 0 ≤ (1 + t) / 2 := by linarith
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a2 p1, mul_le_mul_of_nonneg_left b2 p2,
    mul_le_mul_of_nonneg_left a1 p1, mul_le_mul_of_nonneg_left b1 p2]

/-- **The SU(2) character product formula**: `⟨χ_k(x u y u⁻¹)⟩_u = χ_k(x) χ_k(y)/(k + 1)`, in the angles. -/
theorem conjAvg_cu (k : ℕ) (α β : ℝ) :
    conjAvg (cu k) α β = cu k (cos α) * cu k (cos β) / ((k : ℝ) + 1) := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  by_cases hs : sin α * sin β = 0
  · unfold conjAvg
    simp only [hs, mul_zero, sub_zero, intervalIntegral.integral_const, smul_eq_mul]
    have e2 : ((1 : ℝ) - -1) = 2 := by norm_num
    rw [e2]
    have hunit : ∀ θ : ℝ, sin θ = 0 → cos θ = 1 ∨ cos θ = -1 := by
      intro θ h
      have := sin_sq_add_cos_sq θ
      rw [h] at this
      have h1 : (cos θ - 1) * (cos θ + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · left; linarith
      · right; linarith
    rcases mul_eq_zero.1 hs with h | h
    · rcases hunit α h with h1 | h1
      · rw [h1, one_mul, cu_at_one]; field_simp
      · rw [h1, neg_one_mul, cu_neg, show (-1 : ℝ) = -(1 : ℝ) by norm_num, cu_neg 1, cu_at_one]
        field_simp
    · rcases hunit β h with h1 | h1
      · rw [h1, mul_one, cu_at_one]; field_simp
      · rw [h1, mul_neg_one, cu_neg, show (-1 : ℝ) = -(1 : ℝ) by norm_num, cu_neg 1, cu_at_one]
        field_simp
  · set s := sin α * sin β with hsdef
    have hsa : sin α ≠ 0 := fun h => hs (by rw [hsdef, h, zero_mul])
    have hsb : sin β ≠ 0 := fun h => hs (by rw [hsdef, h, mul_zero])
    -- substitute t = (cos α cos β − cos γ)/s, γ from α − β to α + β
    have hsub : ∫ t in (-1 : ℝ)..1, cu k (cos α * cos β - t * s) =
        ∫ γ in (α - β)..(α + β), cu k (cos α * cos β - ((cos α * cos β - cos γ) / s) * s) * (sin γ / s) := by
      have h := intervalIntegral.integral_comp_mul_deriv (a := α - β) (b := α + β)
        (f := fun γ => (cos α * cos β - cos γ) / s) (f' := fun γ => sin γ / s)
        (g := fun t => cu k (cos α * cos β - t * s))
        (fun γ _ => by
          have := ((hasDerivAt_cos γ).const_sub (cos α * cos β)).div_const s
          simpa using this)
        (by fun_prop) ((continuous_cu k).comp (by fun_prop))
      simp only [Function.comp_def] at h
      rw [h]
      have ha : (cos α * cos β - cos (α - β)) / s = -1 := by
        rw [cos_sub, hsdef]; field_simp; ring
      have hb : (cos α * cos β - cos (α + β)) / s = 1 := by
        rw [cos_add, hsdef]; field_simp; ring
      rw [ha, hb]
    have hcos : ∀ γ : ℝ, cu k (cos α * cos β - ((cos α * cos β - cos γ) / s) * s) * (sin γ / s) =
        sin (((k : ℝ) + 1) * γ) / s := by
      intro γ
      rw [show cos α * cos β - ((cos α * cos β - cos γ) / s) * s = cos γ by field_simp; ring]
      rw [mul_div_assoc', cu_cos_mul_sin]
    simp_rw [hcos] at hsub
    rw [intervalIntegral.integral_div] at hsub
    have hsin : ∫ γ in (α - β)..(α + β), sin (((k : ℝ) + 1) * γ) =
        (cos (((k : ℝ) + 1) * (α - β)) - cos (((k : ℝ) + 1) * (α + β))) / ((k : ℝ) + 1) := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => sin x) hk.ne', integral_sin, smul_eq_mul]
      field_simp
    have hcd : cos (((k : ℝ) + 1) * (α - β)) - cos (((k : ℝ) + 1) * (α + β)) =
        2 * sin (((k : ℝ) + 1) * α) * sin (((k : ℝ) + 1) * β) := by
      rw [show ((k : ℝ) + 1) * (α - β) = ((k : ℝ) + 1) * α - ((k : ℝ) + 1) * β by ring,
        show ((k : ℝ) + 1) * (α + β) = ((k : ℝ) + 1) * α + ((k : ℝ) + 1) * β by ring, cos_sub, cos_add]
      ring
    unfold conjAvg
    rw [hsub, hsin, hcd, ← cu_cos_mul_sin α k, ← cu_cos_mul_sin β k, hsdef]
    field_simp

/-! ## Class laws and their convolution -/

/-- **A central law on SU(2), read through its class angle**: an expectation on functions of the angle, linear in
scalars. -/
structure ClassLaw where
  /-- The expectation of a function of the class angle. -/
  E : (ℝ → ℝ) → ℝ
  E_smul : ∀ (c : ℝ) (g : ℝ → ℝ), E (fun θ => c * g θ) = c * E g

namespace ClassLaw

/-- **The spin-`k/2` ratio** `⟨χ_k⟩/(k + 1)`. -/
def ratio (L : ClassLaw) (k : ℕ) : ℝ := L.E (fun θ => cu k (cos θ)) / ((k : ℝ) + 1)

/-- **Convolution** by the conjugation average (for SU(2), the class law of `x · u y u⁻¹`, `x ∼ L`, `y ∼ M`, `u` Haar,
all independent). -/
def conv (L M : ClassLaw) : ClassLaw where
  E g := L.E (fun α => M.E (fun β => conjAvg (fun z => g (arccos z)) α β))
  E_smul c g := by
    have h1 : ∀ α, (fun β => conjAvg (fun z => c * g (arccos z)) α β) =
        fun β => c * conjAvg (fun z => g (arccos z)) α β :=
      fun α => funext fun β => conjAvg_const_mul c (fun z => g (arccos z)) α β
    simp only [h1, M.E_smul, L.E_smul]

/-- **The spin-`k/2` ratio is multiplicative under convolution** (the character product formula). -/
theorem ratio_conv (L M : ClassLaw) (k : ℕ) : (L.conv M).ratio k = L.ratio k * M.ratio k := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hcos : ∀ α β : ℝ, conjAvg (fun z => cu k (cos (arccos z))) α β = conjAvg (cu k) α β := by
    intro α β
    unfold conjAvg
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    obtain ⟨h1, h2⟩ := conjAvg_arg_mem α β ht
    simp only [cos_arccos h1 h2]
  have hinner : ∀ α : ℝ, M.E (fun β => conjAvg (fun z => cu k (cos (arccos z))) α β) =
      cu k (cos α) / ((k : ℝ) + 1) * M.E (fun β => cu k (cos β)) := by
    intro α
    have e : (fun β => conjAvg (fun z => cu k (cos (arccos z))) α β) =
        fun β => cu k (cos α) / ((k : ℝ) + 1) * cu k (cos β) := by
      funext β; rw [hcos, conjAvg_cu]; ring
    rw [e, M.E_smul]
  have houter : (L.conv M).E (fun θ => cu k (cos θ)) =
      M.E (fun β => cu k (cos β)) / ((k : ℝ) + 1) * L.E (fun α => cu k (cos α)) := by
    show L.E (fun α => M.E (fun β => conjAvg (fun z => cu k (cos (arccos z))) α β)) = _
    have e : (fun α => M.E (fun β => conjAvg (fun z => cu k (cos (arccos z))) α β)) =
        fun α => M.E (fun β => cu k (cos β)) / ((k : ℝ) + 1) * cu k (cos α) := by
      funext α; rw [hinner]; ring
    rw [e, L.E_smul]
  unfold ratio
  rw [houter]
  field_simp

/-- **The ordered product of `n + 1` independent copies**. -/
def pow (L : ClassLaw) : ℕ → ClassLaw
  | 0 => L
  | n + 1 => (L.pow n).conv L

/-- **The area law**: the ratio of the ordered product of `n + 1` copies is the `(n + 1)`-th power of the ratio. -/
theorem ratio_pow (L : ClassLaw) (k : ℕ) : ∀ n : ℕ, (L.pow n).ratio k = L.ratio k ^ (n + 1)
  | 0 => by simp [pow]
  | n + 1 => by
    show ((L.pow n).conv L).ratio k = _
    rw [ratio_conv, ratio_pow L k n]; ring

end ClassLaw

/-! ## The one-link Wilson law -/

/-- **The one-link Wilson law** `e^{2β cos θ} sin²θ dθ / Z(β)` as a class law. -/
def wilsonLaw (β : ℝ) : ClassLaw where
  E g := (∫ θ in (0 : ℝ)..π, g θ * classWeight β θ) / classZ β
  E_smul c g := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]
    ring

/-- **Its spin-`k/2` ratio is the decay ratio** `W_k(β)`. -/
theorem wilsonLaw_ratio (β : ℝ) (k : ℕ) : (wilsonLaw β).ratio k = decayRatio k β := by
  unfold ClassLaw.ratio wilsonLaw decayRatio classMoment
  simp only [← su2Char_eq_cu]
  rw [div_div, mul_comm (classZ β)]

/-- **The Wilson area law**: the `(n + 1)`-fold composition of the one-link law has ratio `W_k(β)^{n+1}`. -/
theorem wilson_area_law (β : ℝ) (k n : ℕ) : ((wilsonLaw β).pow n).ratio k = decayRatio k β ^ (n + 1) := by
  rw [ClassLaw.ratio_pow, wilsonLaw_ratio]

/-- **The string tension at spin `k/2`**: `σ_k(β) = −log W_k(β)`. -/
def tension (k : ℕ) (β : ℝ) : ℝ := -Real.log (decayRatio k β)

/-- **The area law as an exponential**: the ratio of a loop through `A = n + 1` plaquettes is `e^{−σ_k A}`. -/
theorem wilson_area_law_exp {β : ℝ} (hβ : 0 < β) (k n : ℕ) :
    ((wilsonLaw β).pow n).ratio k = exp (-(tension k β * ((n : ℝ) + 1))) := by
  rw [wilson_area_law, tension, neg_mul, neg_neg, ← exp_log (decayRatio_pos k hβ), ← exp_nat_mul, exp_log
    (decayRatio_pos k hβ)]
  push_cast
  ring_nf

/-- **At the bridge coupling the fundamental tension is the log of the Hecke ratio**: `σ₁(β*(q)) = log((q + 1)/(2√q))`,
the trivial eigenvalue `q + 1` over the Ramanujan bound `2√q`. -/
theorem tension_one_couplingStar {q : ℝ} (hq : 1 < q) :
    tension 1 (couplingStar q) = Real.log ((q + 1) / (2 * √q)) := by
  have h := (couplingStar_spec hq).2
  unfold tension
  rw [show decayRatio 1 (couplingStar q) = r1 (couplingStar q) from rfl, h, one_div, Real.log_inv, neg_neg,
    cosh_rapidity (by linarith)]

/-- **The Hecke-edge tension lies strictly between**: at every coupling matched at spin ½ and every `k ≥ 2`,
`k σ₁ < −log H_k < σ_k`. -/
theorem tension_between {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) (hr : r1 β = 1 / cosh η) {k : ℕ} (hk : 2 ≤ k) :
    (k : ℝ) * tension 1 β < -Real.log (heckeEdge k η) ∧ -Real.log (heckeEdge k η) < tension k β := by
  obtain ⟨h0, h1, h2⟩ := wilson_sandwich hβ hη hr hk
  have hW1 : 0 < decayRatio 1 β := decayRatio_pos 1 hβ
  have hH : 0 < heckeEdge k η := heckeEdge_pos k η
  unfold tension
  constructor
  · have := Real.log_lt_log hH h2
    rw [Real.log_pow] at this
    linarith
  · have := Real.log_lt_log h0 h1
    linarith

/-! ## The Hecke angle law -/

/-- **The Hecke angle law** of the `(q + 1)`-regular tree (Kesten–McKay) as a class law. -/
def heckeLaw (q : ℝ) : ClassLaw where
  E g := ∫ θ in (0 : ℝ)..π, g θ * plancherel q θ
  E_smul c g := by
    simp only [mul_assoc, intervalIntegral.integral_const_mul]

/-- **Its spin-`k/2` ratio**: `e^{−kη}/(k + 1)` at even `k`, `0` at odd `k` (centre-blind). -/
theorem heckeLaw_ratio {q : ℝ} (hq : 1 < q) (k : ℕ) :
    (heckeLaw q).ratio k = if Even k then exp (-(k * rapidity q)) / ((k : ℝ) + 1) else 0 := by
  unfold ClassLaw.ratio heckeLaw
  simp only [← su2Char_eq_cu]
  rw [plancherel_decay hq k]

/-- **The Hecke area law**: the `(n + 1)`-fold composition has ratio `(e^{−kη}/(k + 1))^{n+1}` at even `k`, `0` at odd. -/
theorem hecke_area_law {q : ℝ} (hq : 1 < q) (k n : ℕ) :
    ((heckeLaw q).pow n).ratio k = (if Even k then exp (-(k * rapidity q)) / ((k : ℝ) + 1) else 0) ^ (n + 1) := by
  rw [ClassLaw.ratio_pow, heckeLaw_ratio hq]

/-- **Fundamental Hecke loops vanish**: the odd ratios are zero at every area. -/
theorem hecke_fundamental_loop {q : ℝ} (hq : 1 < q) (n : ℕ) : ((heckeLaw q).pow n).ratio 1 = 0 := by
  rw [hecke_area_law hq]
  simp

/-- **Adjoint Hecke loops decay at `log(3q)` per plaquette**: ratio `(1/(3q))^{n+1}`. -/
theorem hecke_adjoint_area_law {q : ℝ} (hq : 1 < q) (n : ℕ) :
    ((heckeLaw q).pow n).ratio 2 = (1 / (3 * q)) ^ (n + 1) := by
  rw [hecke_area_law hq]
  have he : exp (-((2 : ℕ) * rapidity q)) = q⁻¹ := by
    push_cast
    rw [show -(2 * rapidity q) = -Real.log q by unfold rapidity; ring, exp_neg, exp_log (by linarith)]
  rw [if_pos (by decide), he]
  congr 1
  push_cast
  field_simp
  ring

end RH.WilsonLoops
