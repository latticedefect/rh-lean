import Vendor.Whole.Dec14.CMCorners.CMCorners
import Vendor.Whole.Dec14.HorizonFreeEnergy.HorizonFreeEnergy
import Vendor.Whole.Nov07.KerrComplexTime

/-!
# The Hecke black holes

The Frobenius pair of a Hecke eigenvalue `λ` at `q` is a pair of horizons: the hole `M = λ/4`, `a = √q/2` has horizon
function `r² − 2Mr + a² = ¼((2r)² − λ(2r) + q)`. Its three regimes are `λ² > 4q` (two real horizons), `λ² = 4q`
(one double horizon, extremal) and `λ² < 4q` (no real horizon, over-extremal); a tempered eigenvalue `2√q cos θ` is
over-extremal, with complex horizons `√q e^{±iθ}/2` on the circle `|r| = a`. One-spin Myers–Perry holes have a
horizon when `2|a| ≤ μ` (`D = 4`), when `a² < μ` (`D = 5`), and for every spin, exactly one, when `D ≥ 6`.
Turok's `j = 0` universe and every term of Eichler's trace formula are complex horizons of over-extremal holes; the
one-prime charged primon gas converges exactly below the small AdS hole.
-/

namespace RH.HeckeHoles

open Real RH.HorizonHecke

/-! ## 1. The Hecke quadratic -/

/-- **No real root exactly below the edge**: `x² − λx + q` has no real root iff `λ² < 4q`. -/
theorem quad_no_root_iff (lam q : ℝ) : (∀ x : ℝ, x ^ 2 - lam * x + q ≠ 0) ↔ lam ^ 2 < 4 * q := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    apply h ((lam + √(lam ^ 2 - 4 * q)) / 2)
    have hs := sq_sqrt (show 0 ≤ lam ^ 2 - 4 * q by linarith)
    linear_combination (1 / 4 : ℝ) * hs
  · intro h x hx
    nlinarith [sq_nonneg (2 * x - lam)]

/-- **Two real roots exactly above the edge**: `x² − λx + q` has two distinct real roots iff `4q < λ²`. -/
theorem quad_two_roots_iff (lam q : ℝ) :
    (∃ x₁ x₂ : ℝ, x₁ ≠ x₂ ∧ x₁ ^ 2 - lam * x₁ + q = 0 ∧ x₂ ^ 2 - lam * x₂ + q = 0) ↔ 4 * q < lam ^ 2 := by
  constructor
  · rintro ⟨x₁, x₂, hne, h₁, h₂⟩
    have hsum : (x₁ - x₂) * (x₁ + x₂ - lam) = 0 := by linear_combination h₁ - h₂
    have hs : x₁ + x₂ - lam = 0 := (mul_eq_zero.1 hsum).resolve_left (sub_ne_zero.2 hne)
    have hd : 2 * x₁ - lam ≠ 0 := by
      intro h0
      apply hne
      linarith
    have hpos : 0 < (2 * x₁ - lam) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hd))
    nlinarith
  · intro h
    have hp : 0 < √(lam ^ 2 - 4 * q) := sqrt_pos.2 (by linarith)
    have hs := sq_sqrt (show 0 ≤ lam ^ 2 - 4 * q by linarith)
    refine ⟨(lam + √(lam ^ 2 - 4 * q)) / 2, (lam - √(lam ^ 2 - 4 * q)) / 2, ?_, ?_, ?_⟩
    · intro h'
      linarith
    · linear_combination (1 / 4 : ℝ) * hs
    · linear_combination (1 / 4 : ℝ) * hs

/-- **One double root exactly on the edge**: `x² − λx + q = (x − x₀)²` for some `x₀` iff `λ² = 4q`. -/
theorem quad_double_root_iff (lam q : ℝ) :
    (∃ x₀ : ℝ, ∀ x, x ^ 2 - lam * x + q = (x - x₀) ^ 2) ↔ lam ^ 2 = 4 * q := by
  constructor
  · rintro ⟨x₀, h⟩
    have h1 := h 1
    have h2 := h (-1)
    have h0 := h 0
    have hx : x₀ = lam / 2 := by linear_combination (1 / 4 : ℝ) * (h1 - h2)
    rw [hx] at h0
    linear_combination (-4 : ℝ) * h0
  · intro h
    refine ⟨lam / 2, fun x => ?_⟩
    linear_combination (-1 / 4 : ℝ) * h

/-! ## 2. The Kerr hole of an eigenvalue -/

/-- The Kerr horizon function `r² − 2Mr + a²`. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- On the hole `M = λ/4`, `a = √q/2` the horizon function is the Hecke quadratic at `2r`, divided by 4. -/
theorem kerrDelta_hole {q : ℝ} (hq : 0 ≤ q) (lam r : ℝ) :
    kerrDelta (lam / 4) (√q / 2) r = ((2 * r) ^ 2 - lam * (2 * r) + q) / 4 := by
  unfold kerrDelta
  rw [div_pow, sq_sqrt hq]
  ring

/-- `r` is a horizon of the hole of `λ` iff `2r` is a Frobenius root, a root of `z² − λz + q`. -/
theorem kerrDelta_hole_eq_zero_iff {q : ℝ} (hq : 0 ≤ q) (lam r : ℝ) :
    kerrDelta (lam / 4) (√q / 2) r = 0 ↔ (2 * r) ^ 2 - lam * (2 * r) + q = 0 := by
  rw [kerrDelta_hole hq]
  constructor <;> intro h <;> linarith

/-- **Over-extremal is below the edge**: the hole of `λ` has no real horizon iff `λ² < 4q`. -/
theorem hole_no_horizon_iff {q : ℝ} (hq : 0 ≤ q) (lam : ℝ) :
    (∀ r : ℝ, kerrDelta (lam / 4) (√q / 2) r ≠ 0) ↔ lam ^ 2 < 4 * q := by
  rw [← quad_no_root_iff]
  constructor
  · intro h x hx
    apply h (x / 2)
    rw [kerrDelta_hole_eq_zero_iff hq]
    rw [show 2 * (x / 2) = x by ring]
    exact hx
  · intro h r hr
    exact h (2 * r) ((kerrDelta_hole_eq_zero_iff hq lam r).1 hr)

/-- **Sub-extremal is above the edge**: the hole of `λ` has two distinct real horizons iff `4q < λ²`. -/
theorem hole_two_horizons_iff {q : ℝ} (hq : 0 ≤ q) (lam : ℝ) :
    (∃ r₁ r₂ : ℝ, r₁ ≠ r₂ ∧ kerrDelta (lam / 4) (√q / 2) r₁ = 0 ∧ kerrDelta (lam / 4) (√q / 2) r₂ = 0) ↔
      4 * q < lam ^ 2 := by
  rw [← quad_two_roots_iff]
  constructor
  · rintro ⟨r₁, r₂, hne, h₁, h₂⟩
    refine ⟨2 * r₁, 2 * r₂, fun h => hne (by linarith), ?_, ?_⟩
    · exact (kerrDelta_hole_eq_zero_iff hq lam r₁).1 h₁
    · exact (kerrDelta_hole_eq_zero_iff hq lam r₂).1 h₂
  · rintro ⟨x₁, x₂, hne, h₁, h₂⟩
    refine ⟨x₁ / 2, x₂ / 2, fun h => hne (by linarith), ?_, ?_⟩
    · rw [kerrDelta_hole_eq_zero_iff hq, show 2 * (x₁ / 2) = x₁ by ring]
      exact h₁
    · rw [kerrDelta_hole_eq_zero_iff hq, show 2 * (x₂ / 2) = x₂ by ring]
      exact h₂

/-- **Extremal is the edge**: the hole of `λ` has one double horizon, `Δ = (r − r₀)²`, iff `λ² = 4q`. -/
theorem hole_extremal_iff {q : ℝ} (hq : 0 ≤ q) (lam : ℝ) :
    (∃ r₀ : ℝ, ∀ r, kerrDelta (lam / 4) (√q / 2) r = (r - r₀) ^ 2) ↔ lam ^ 2 = 4 * q := by
  rw [← quad_double_root_iff]
  constructor
  · rintro ⟨r₀, h⟩
    refine ⟨2 * r₀, fun x => ?_⟩
    have := h (x / 2)
    rw [kerrDelta_hole hq, show 2 * (x / 2) = x by ring] at this
    linear_combination 4 * this
  · rintro ⟨x₀, h⟩
    refine ⟨x₀ / 2, fun r => ?_⟩
    rw [kerrDelta_hole hq, h]
    ring

/-- The record's horizons `r± = M ± √(M² − a²)` of the hole of `λ` are zeros of its horizon function when `4q ≤ λ²`. -/
theorem kerrDelta_rp_rm_hole {q lam : ℝ} (hq : 0 < q) (h : 4 * q ≤ lam ^ 2) :
    kerrDelta (lam / 4) (√q / 2) (RH.KerrComplexTime.rp (lam / 4) (√q / 2)) = 0 ∧
      kerrDelta (lam / 4) (√q / 2) (RH.KerrComplexTime.rm (lam / 4) (√q / 2)) = 0 := by
  have hs := sq_sqrt (show 0 ≤ lam ^ 2 - 4 * q by linarith)
  rw [RH.FabricEntropy.rp_hole hq, RH.FabricEntropy.rm_hole hq, kerrDelta_hole hq.le, kerrDelta_hole hq.le]
  unfold RH.FabricEntropy.frobA RH.FabricEntropy.frobB
  constructor <;> linear_combination (1 / 16 : ℝ) * hs

/-- **A tempered eigenvalue is over-extremal**: `λ = 2√q cos θ` with `sin θ ≠ 0` is strictly below the edge, so its hole
has no real horizon. -/
theorem tempered_overExtremal {q θ : ℝ} (hq : 0 < q) (hθ : sin θ ≠ 0) :
    (2 * √q * cos θ) ^ 2 < 4 * q ∧ ∀ r : ℝ, kerrDelta (2 * √q * cos θ / 4) (√q / 2) r ≠ 0 := by
  have hss : √q ^ 2 = q := sq_sqrt hq.le
  have hs : 0 < sin θ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hθ))
  have he : (2 * √q * cos θ) ^ 2 = 4 * q * (1 - sin θ ^ 2) := by
    linear_combination (4 * cos θ ^ 2) * hss + (4 * q) * sin_sq_add_cos_sq θ
  have hlt : (2 * √q * cos θ) ^ 2 < 4 * q := by
    rw [he]
    nlinarith [mul_pos hq hs]
  exact ⟨hlt, (hole_no_horizon_iff hq.le _).2 hlt⟩

/-- **The complex horizons of a tempered eigenvalue**: for `θ ∈ [0, π]`, `r = √q e^{iθ}/2` solves the horizon equation of
the hole of `λ = 2√q cos θ`, and `|r| = a = √q/2`. -/
theorem tempered_horizon {q θ : ℝ} (hq : 0 ≤ q) (h0 : 0 ≤ θ) (hπ : θ ≤ π) :
    ((√q : ℂ) * Complex.exp (θ * Complex.I) / 2) ^ 2 -
        2 * ((2 * √q * cos θ / 4 : ℝ) : ℂ) * ((√q : ℂ) * Complex.exp (θ * Complex.I) / 2) +
        ((√q / 2 : ℝ) : ℂ) ^ 2 = 0 ∧
      ‖(√q : ℂ) * Complex.exp (θ * Complex.I) / 2‖ = √q / 2 := by
  have hss : √q ^ 2 = q := sq_sqrt hq
  have hA : (2 * √q * cos θ) ^ 2 ≤ 4 * q := by
    have : (2 * √q * cos θ) ^ 2 = 4 * q * cos θ ^ 2 := by
      rw [mul_pow, mul_pow, hss]
      ring
    rw [this]
    nlinarith [cos_sq_le_one θ]
  have h1 := (RH.FabricEntropy.complex_horizon hq hA).1
  rw [RH.FabricEntropy.attractor_polar hq h0 hπ] at h1
  refine ⟨h1, ?_⟩
  rw [norm_div, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg q)]
  norm_num

/-- **The edge is extremal**: at `λ = 2√q` the horizon function is `(r − √q/2)²`. -/
theorem edge_extremal (q r : ℝ) :
    kerrDelta (2 * √q / 4) (√q / 2) r = (r - √q / 2) ^ 2 := by
  unfold kerrDelta
  ring

/-- **The photon is sub-extremal**: at `λ = q + 1` the horizons are `q/2` and `1/2`, and the hole is extremal only at
`q = 1`. -/
theorem photon_hole {q : ℝ} (hq : 0 ≤ q) :
    kerrDelta ((q + 1) / 4) (√q / 2) (q / 2) = 0 ∧ kerrDelta ((q + 1) / 4) (√q / 2) (1 / 2) = 0 ∧
      ((q + 1) ^ 2 = 4 * q ↔ q = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [kerrDelta_hole hq]
    ring
  · rw [kerrDelta_hole hq]
    ring
  · constructor
    · intro h
      have h2 : (q - 1) ^ 2 = 0 := by linear_combination h
      have := pow_eq_zero_iff (two_ne_zero) |>.1 h2
      linarith
    · rintro rfl
      norm_num

/-! ## 3. Myers–Perry, one spin, by dimension -/

/-- **`D = 4`**: the one-spin horizon function `r² + a² − μr` is Kerr's with `M = μ/2`, and for `μ > 0` it has a positive
root iff `4a² ≤ μ²`. -/
theorem mp4_horizon_iff {μ a : ℝ} (hμ : 0 < μ) :
    (∀ r, r ^ 2 + a ^ 2 - μ * r = kerrDelta (μ / 2) a r) ∧
      ((∃ r > 0, r ^ 2 + a ^ 2 - μ * r = 0) ↔ 4 * a ^ 2 ≤ μ ^ 2) := by
  refine ⟨fun r => by unfold kerrDelta; ring, ?_⟩
  constructor
  · rintro ⟨r, -, hr⟩
    nlinarith [sq_nonneg (2 * r - μ)]
  · intro h
    have hs := sq_sqrt (show 0 ≤ μ ^ 2 - 4 * a ^ 2 by linarith)
    refine ⟨(μ + √(μ ^ 2 - 4 * a ^ 2)) / 2, by positivity, ?_⟩
    linear_combination (1 / 4 : ℝ) * hs

/-- **`D = 5`**: the one-spin horizon function `r² + a² − μ` has a positive root iff `a² < μ`. -/
theorem mp5one_horizon_iff {μ a : ℝ} : (∃ r > 0, r ^ 2 + a ^ 2 - μ = 0) ↔ a ^ 2 < μ := by
  constructor
  · rintro ⟨r, hr, h⟩
    nlinarith
  · intro h
    refine ⟨√(μ - a ^ 2), sqrt_pos.2 (by linarith), ?_⟩
    rw [sq_sqrt (by linarith)]
    ring

/-- **`D ≥ 6`, no extremality bound**: for `n ≥ 1` (`D = n + 5`) and `μ > 0`, the one-spin horizon function
`r² + a² − μ/rⁿ` has exactly one positive root, for every spin `a`. -/
theorem mpHigh_exists_unique {n : ℕ} (hn : 1 ≤ n) {μ : ℝ} (hμ : 0 < μ) (a : ℝ) :
    ∃! r : ℝ, 0 < r ∧ r ^ 2 + a ^ 2 - μ / r ^ n = 0 := by
  set g : ℝ → ℝ := fun r => r ^ n * (r ^ 2 + a ^ 2) with hg
  have hcont : ContinuousOn g (Set.Icc 0 (μ + 1)) := by
    apply Continuous.continuousOn
    fun_prop
  have hg0 : g 0 = 0 := by
    simp [hg, zero_pow (by omega : n ≠ 0)]
  have hR : 1 ≤ μ + 1 := by linarith
  have hgR : μ ≤ g (μ + 1) := by
    have h1 : 1 ≤ (μ + 1) ^ n := one_le_pow₀ hR
    have h2 : μ + 1 ≤ (μ + 1) ^ 2 := by nlinarith
    have h3 : (μ + 1) ^ 2 ≤ (μ + 1) ^ n * ((μ + 1) ^ 2 + a ^ 2) := by
      nlinarith [sq_nonneg a, sq_nonneg (μ + 1)]
    simp only [hg]
    linarith
  obtain ⟨r, ⟨hr0, -⟩, hr⟩ :=
    intermediate_value_Icc (by linarith) hcont (show μ ∈ Set.Icc (g 0) (g (μ + 1)) from ⟨by rw [hg0]; exact hμ.le, hgR⟩)
  have hrpos : 0 < r := by
    rcases hr0.lt_or_eq with h | h
    · exact h
    · rw [← h, hg0] at hr
      linarith
  have hrn : r ^ n ≠ 0 := pow_ne_zero _ hrpos.ne'
  have key : r ^ 2 + a ^ 2 - μ / r ^ n = 0 := by
    simp only [hg] at hr
    rw [← hr]
    field_simp
    ring
  refine ⟨r, ⟨hrpos, key⟩, fun r' ⟨hr', e'⟩ => ?_⟩
  exact RH.KerrComplexTime.myersPerry_at_most_one_horizon n hr' hrpos e' key

/-! ## 4. Five dimensions, two spins: the tempered window -/

/-- **The two-spin hole is over-extremal exactly in the tempered window**: `mp5` (the Hecke quadratic with `λ = μ − a² − b²`,
`q = (ab)²`) has no real root iff `λ² < 4q`, iff `(|a| − |b|)² < μ < (|a| + |b|)²`. -/
theorem mp5_tempered_iff (μ a b : ℝ) :
    ((∀ x, RH.HorizonFreeEnergy.mp5 μ a b x ≠ 0) ↔ (μ - a ^ 2 - b ^ 2) ^ 2 < 4 * (a * b) ^ 2) ∧
      ((μ - a ^ 2 - b ^ 2) ^ 2 < 4 * (a * b) ^ 2 ↔ (|a| - |b|) ^ 2 < μ ∧ μ < (|a| + |b|) ^ 2) := by
  refine ⟨?_, ?_⟩
  · rw [← quad_no_root_iff]
    constructor <;> intro h x hx <;> apply h x <;> rw [RH.HorizonFreeEnergy.mp5_eq_hecke] at * <;> exact hx
  · have hab : (a * b) ^ 2 = (|a| * |b|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs, sq_abs]
    have hfac : (μ - a ^ 2 - b ^ 2) ^ 2 - 4 * (a * b) ^ 2 =
        (μ - (|a| + |b|) ^ 2) * (μ - (|a| - |b|) ^ 2) := by
      rw [hab, ← sq_abs a, ← sq_abs b]
      ring
    have hle : μ - (|a| + |b|) ^ 2 ≤ μ - (|a| - |b|) ^ 2 := by
      nlinarith [abs_nonneg a, abs_nonneg b, mul_nonneg (abs_nonneg a) (abs_nonneg b)]
    constructor
    · intro h
      have hneg : (μ - (|a| + |b|) ^ 2) * (μ - (|a| - |b|) ^ 2) < 0 := by linarith
      rcases mul_neg_iff.1 hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd (h2.trans_le' (by linarith)) (by linarith)
      · exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      have : (μ - (|a| + |b|) ^ 2) * (μ - (|a| - |b|) ^ 2) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith

/-! ## 5. Turok's universes, the CM corners and Eichler's terms on the holes -/

open RH.CMCorners

/-- **On the unit circle Turok's `x` is the trace plus 2**: for `A² ≤ 4`, `turokX` of the attractor of `(A, 1)` is
`A + 2`. -/
theorem turokX_attractor_unit {A : ℝ} (hA : A ^ 2 ≤ 4) :
    turokX (RH.FabricEntropy.attractor A 1) = (A : ℂ) + 2 := by
  have hr := RH.FabricEntropy.attractor_root (A := A) (q := 1) (by linarith)
  have h0 : RH.FabricEntropy.attractor A 1 ≠ 0 := by
    intro h
    rw [h] at hr
    simp at hr
  unfold turokX
  rw [div_eq_iff h0]
  push_cast at hr
  linear_combination hr

/-- **Turok's `j = 0` universe is the complex horizon of an over-extremal hole**: the attractor of `(1, 1)`, read as Turok's
modulus, gives `x = 3` and `j = 0`; half of it solves the horizon equation of `M = 1/4`, `a = 1/2`, and `M < a`. -/
theorem turok_j_zero_corner :
    turokX (RH.FabricEntropy.attractor 1 1) = 3 ∧ jTurok (3 : ℂ) = 0 ∧
      (RH.FabricEntropy.attractor 1 1 / 2) ^ 2 - 2 * ((1 / 4 : ℝ) : ℂ) * (RH.FabricEntropy.attractor 1 1 / 2) +
        ((√1 / 2 : ℝ) : ℂ) ^ 2 = 0 ∧ (1 / 4 : ℝ) ^ 2 < (√1 / 2) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [attractor_one_add_ρ]
    simpa using turokX_one_add_ρ
  · unfold jTurok
    norm_num
  · exact (RH.FabricEntropy.complex_horizon (by norm_num) (by norm_num)).1
  · exact (RH.FabricEntropy.overExtremal_iff (by norm_num)).2 (by norm_num)

/-- **The `j = 1728` corner is reached by the Legendre modulus `−1`, not by the point `i`**: Turok's `x` at the attractor
`i` of `(0, 1)` is `2`, where `j = 128`; at `m = −1` it is `0`, where `j = 1728`. -/
theorem turok_j1728_corner :
    turokX (RH.FabricEntropy.attractor 0 1) = 2 ∧ jTurok (2 : ℂ) = 128 ∧ jTurok (turokX (-1 : ℂ)) = 1728 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : RH.FabricEntropy.attractor 0 1 = Complex.I := by
      apply Complex.ext <;> norm_num [RH.FabricEntropy.attractor]
    rw [h]
    unfold turokX
    rw [div_eq_iff Complex.I_ne_zero]
    ring_nf
    simp [Complex.I_sq]
  · unfold jTurok
    norm_num
  · rw [turokX_neg_one]
    unfold jTurok
    norm_num

/-- **Each term of Eichler's trace formula is an over-extremal hole**: for `s² < 4n`, half the attractor of `(s, n)` solves
the horizon equation of `M = s/4`, `a = √n/2`, and `M² < a²`. -/
theorem eichler_term_overExtremal {s : ℤ} {n : ℕ} (h : s ^ 2 < 4 * n) :
    (RH.FabricEntropy.attractor s n / 2) ^ 2 - 2 * (((s : ℝ) / 4 : ℝ) : ℂ) * (RH.FabricEntropy.attractor s n / 2) +
        ((√(n : ℝ) / 2 : ℝ) : ℂ) ^ 2 = 0 ∧ ((s : ℝ) / 4) ^ 2 < (√(n : ℝ) / 2) ^ 2 := by
  have h' : ((s : ℝ)) ^ 2 < 4 * (n : ℝ) := by exact_mod_cast h
  exact ⟨(RH.FabricEntropy.complex_horizon (Nat.cast_nonneg n) h'.le).1,
    (RH.FabricEntropy.overExtremal_iff (Nat.cast_nonneg n)).2 h'⟩

/-! ## 6. The primon gas stops at the small AdS hole -/

/-- **The one-prime charged primon gas converges exactly below the small AdS hole**: in `AdS_{d+1}` (`q = degree d`), for
`λ > 0` with `4q ≤ λ²` and `ρ ≥ 0`, the gas of the Frobenius pair is summable iff `ρ < 1/α`, and `1/α` is the small hole
at `λ`, inside `1/√q`. -/
theorem gas_below_small_hole {d lam ρ : ℝ} (hd : 2 < d) (hl : 0 < lam) (h : 4 * degree d ≤ lam ^ 2) (hρ : 0 ≤ ρ) :
    (Summable (RH.FabricEntropy.gas (RH.FabricEntropy.frobA (degree d) lam) (RH.FabricEntropy.frobB (degree d) lam) ρ) ↔
        ρ < 1 / RH.HorizonFreeEnergy.frobAlpha (degree d) lam) ∧
      hecke d (1 / RH.HorizonFreeEnergy.frobAlpha (degree d) lam) = lam ∧
      1 / RH.HorizonFreeEnergy.frobAlpha (degree d) lam ≤ 1 / √(degree d) := by
  have hq := degree_pos hd
  have hA : RH.FabricEntropy.frobA (degree d) lam = RH.HorizonFreeEnergy.frobAlpha (degree d) lam := by
    rw [RH.FabricEntropy.frobA_eq_temps hq]
    rfl
  obtain ⟨-, hs, hle, -⟩ := RH.HorizonFreeEnergy.large_small_holes hd hl h
  refine ⟨?_, hs, hle⟩
  rw [← hA]
  exact (RH.FabricEntropy.gas_hole hq hl h hρ).1

/-! ## 7. Six dimensions: Igata's critical spin is past the ring-mode onset -/

/-- **A one-spin six-dimensional hole at or above Igata's critical spin is past the ring-mode onset**: if
`a³ ≥ (15√(2√10 − 5)/4)μ` (Igata's stable-orbit threshold, `a* ≈ 1.6281 μ^{1/3}`) then `a³ > 1.572³ μ`
(the onset of the ring-shaped ultraspinning mode). -/
theorem igata_past_ring_onset {μ a : ℝ} (hμ : 0 < μ) (ha : 15 * √(2 * √10 - 5) / 4 * μ ≤ a ^ 3) :
    (1.572 : ℝ) ^ 3 * μ < a ^ 3 := by
  have h10 : (3.16 : ℝ) < √10 := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have h2 : (1.14 : ℝ) < √(2 * √10 - 5) := by
    rw [lt_sqrt (by norm_num)]
    linarith
  have hc : (1.572 : ℝ) ^ 3 < 15 * √(2 * √10 - 5) / 4 := by
    norm_num
    linarith
  nlinarith

end RH.HeckeHoles
