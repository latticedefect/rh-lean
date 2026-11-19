import Mathlib
import Theorems.Thm_Thermo47_eunits_mem
import Theorems.Thm_Thermo47_eunits_card
import Theorems.Thm_RH_DLadder_Low_grh_strip_of_d2_lines
import Theorems.Thm_RH_DLadder_Low_d2_lines_of_rh
import Theorems.Thm_RH_DimensionCollapse_rh_of_strip
import Theorems.Thm_RH_EisChain_riemannHypothesis_of_Leta0_ne_zero
import Theorems.Thm_RH_PhotonSector_Leta0_differentiableAt
import Theorems.Thm_RH_PhotonSector_chiNeg3_ne_one

/-!
# The jitterbug's states: one motion on the unit circle of `ℤ[ω]`

The jitterbug's 12 points are `(0, ±x, ±y)` and their cyclic shifts with `x² − xy + y² = 1`, the norm of `x + yω` in
`ℤ[ω]` (`normSq_eis`). Its 8 triangles stay equilateral with side `√(2(x² − xy + y²))` at every stage (`triangle_rigid`).
The face twist (the angle of a triangle about its `[111]` axis from the cuboctahedron, resp. the octahedron) is the angle of
`1 + tω` from the unit `1 + ω`, resp. `1` (`faceTwist_cub`, `faceTwist_oct`, `t = y/x`), so the motion is the rotation of
the unit circle of `ℤ[ω]`, and its integer states are the record's six Eisenstein units (`int_states`, `eunits_eq`): the
two with `xy ≠ 0` are cuboctahedra, the four with `xy = 0` octahedra.

Each colour (a `{100}` plane) holds a rectangle `2x × 2y`. Along the motion (stage `t > 0`, `stageX`, `stageY`) its shape
is `t`, its action `log t` (`action`) and its area `4t/(t² − t + 1)` (`area_eq`). The mirror `t ↦ 1/t` (the `{110}`
reflection, `config_mirror`) reverses the action and keeps the area (`action_inv`, `area_inv`); the cuboctahedron
`t = 1` is its fixed point, where the area is largest (`area_le`). At the two ends the action runs to `±∞` and the area to
`0` (`action_atTop`, `action_zero`, `area_atTop`, `area_zero`), and the two end states are one octahedron (`ends_meet`).
The golden states: `faceTwist_golden`, `faceTwist_golden_oct`, `area_golden`.

The door (§5): at the cuboctahedron the colour rectangle is the square lattice `2ℤ × 2ℤ`, whose regularised theta is the
record's `D = 2` spectrum at `2u` (`colourSpectrum_cub`), so its Mellin transform is `2^{−s}` times the `D = 2` one
(`mellin_colourSpectrum_cub`), and the sealed `RH.DLadder.Low.grh_strip_of_d2_lines` gives
`riemannHypothesis_of_cuboct_lines`: if the cuboctahedron state's spectrum has its zeros in `0 < Re s < 2` on `Re s = 1`,
RH holds. With the sealed `d2_lines_of_rh` this is an equivalence with RH and GRH for `L(χ₋₄)` (`cuboct_lines_iff`).

The ρ door (§0, §6): the triangles are equilateral at every stage, so their lattice is `ℤ[ω]` with the jitterbug's norm.
`Hex.r_eq` counts its points of each norm, `#{a + bω : a² − ab + b² = n} = 6 ∑_{d ∣ n} χ₋₃(d)` for every `n ≥ 1` (the
record had `n ≤ 13`, `Thermo47.theta_A2_dirichlet`), so the triangle state's spectrum `∑ r(n) n^{−s}` is `6 L(η₀)` for
`Re s > 1` (`triSpectrum_eq`), `L(η₀) = ζ · L(·, χ₋₃)` the record's photon target. `triangle_state_iff`: a zero-free
continuation of that spectrum to `Re s > 1/2` (off `1`) exists exactly when `L(η₀)` has no zeros on `Re s > 1/2`; and
`riemannHypothesis_of_triangle_state` closes through the sealed `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero`. So the
two corner states of the motion carry the record's two imaginary-quadratic routes: the square (`τ = i`) the `D = 2` rung,
`4 ζ · L(·, χ₋₄)` of `ℚ(i)`; the triangles (`τ = ρ`) `ℚ(√−3)`'s photon target.
-/

/-! ## 0. The hexagonal count (`RH.JitterbugStates.Hex`)

`ℤ[ω]` as pairs `a + bω` with `ω² = −1 − ω`, its norm `a² − ab + b²` (the jitterbug's), a Euclidean domain by rounded
division; then `r_eq`: `#{a + bω : a² − ab + b² = n} = 6 ∑_{d ∣ n} χ₋₃(d)` for `n ≥ 1`, by the route of the record's
two-square count (`RH.DLadder.Low.r_eq`): `3` ramified, `p ≡ 2 (mod 3)` inert, `p ≡ 1 (mod 3)` split, coprime
multiplicativity. -/

namespace RH.JitterbugStates.Hex

/-- `a + bω` with `ω² = −1 − ω`. -/
@[ext] structure EZ where
  re : ℤ
  im : ℤ
deriving DecidableEq

namespace EZ

instance : Zero EZ := ⟨⟨0, 0⟩⟩
instance : One EZ := ⟨⟨1, 0⟩⟩
instance : Add EZ := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg EZ := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Mul EZ := ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re - z.im * w.im⟩⟩

@[simp] lemma zero_re : (0 : EZ).re = 0 := rfl
@[simp] lemma zero_im : (0 : EZ).im = 0 := rfl
@[simp] lemma one_re : (1 : EZ).re = 1 := rfl
@[simp] lemma one_im : (1 : EZ).im = 0 := rfl
@[simp] lemma add_re (z w : EZ) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : EZ) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : EZ) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : EZ) : (-z).im = -z.im := rfl
@[simp] lemma mul_re (z w : EZ) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : EZ) : (z * w).im = z.re * w.im + z.im * w.re - z.im * w.im := rfl

instance addCommGroup : AddCommGroup EZ := by
  refine
  { sub := fun a b => a + -b
    nsmul := @nsmulRec EZ ⟨0⟩ ⟨(· + ·)⟩
    zsmul := @zsmulRec EZ ⟨0⟩ ⟨(· + ·)⟩ ⟨Neg.neg⟩ (@nsmulRec EZ ⟨0⟩ ⟨(· + ·)⟩)
    add_assoc := ?_
    zero_add := ?_
    add_zero := ?_
    neg_add_cancel := ?_
    add_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp [add_comm, add_left_comm]

@[simp] lemma sub_re (z w : EZ) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : EZ) : (z - w).im = z.im - w.im := rfl

instance addGroupWithOne : AddGroupWithOne EZ :=
  { EZ.addCommGroup with
    natCast := fun n => ⟨n, 0⟩
    intCast := fun n => ⟨n, 0⟩
    natCast_zero := by ext <;> rfl
    natCast_succ := fun n => by ext <;> simp
    intCast_ofNat := fun n => by ext <;> rfl
    intCast_negSucc := fun n => by ext <;> rfl }

instance commRing : CommRing EZ := by
  refine
  { EZ.addGroupWithOne with
    npow := @npowRec EZ ⟨1⟩ ⟨(· * ·)⟩
    add_comm := ?_
    left_distrib := ?_
    right_distrib := ?_
    zero_mul := ?_
    mul_zero := ?_
    mul_assoc := ?_
    one_mul := ?_
    mul_one := ?_
    mul_comm := ?_ } <;>
  intros <;>
  ext <;>
  simp <;>
  ring

@[simp] lemma natCast_re (n : ℕ) : (n : EZ).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : EZ).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : EZ).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : EZ).im = 0 := rfl

/-- The conjugate `a + bω̄ = (a − b) − bω`. -/
def cj (z : EZ) : EZ := ⟨z.re - z.im, -z.im⟩

@[simp] lemma cj_re (z : EZ) : (cj z).re = z.re - z.im := rfl
@[simp] lemma cj_im (z : EZ) : (cj z).im = -z.im := rfl

lemma cj_mul (z w : EZ) : cj (z * w) = cj z * cj w := by ext <;> simp <;> ring
lemma cj_cj (z : EZ) : cj (cj z) = z := by ext <;> simp
lemma cj_natCast (n : ℕ) : cj (n : EZ) = n := by ext <;> simp

/-- The norm `a² − ab + b²`. -/
def norm (z : EZ) : ℤ := z.re ^ 2 - z.re * z.im + z.im ^ 2

lemma norm_mk (a b : ℤ) : norm ⟨a, b⟩ = a ^ 2 - a * b + b ^ 2 := rfl

lemma mul_cj (z : EZ) : z * cj z = (norm z : EZ) := by
  ext <;> simp only [mul_re, mul_im, cj_re, cj_im, intCast_re, intCast_im, norm] <;> ring

lemma norm_mul (z w : EZ) : norm (z * w) = norm z * norm w := by simp [norm]; ring

lemma norm_cj (z : EZ) : norm (cj z) = norm z := by simp [norm]; ring

lemma norm_natCast (n : ℕ) : norm (n : EZ) = (n : ℤ) ^ 2 := by simp [norm]

lemma norm_intCast (n : ℤ) : norm (n : EZ) = n ^ 2 := by simp [norm]

lemma four_norm (z : EZ) : 4 * norm z = (2 * z.re - z.im) ^ 2 + 3 * z.im ^ 2 := by simp [norm]; ring

lemma norm_nonneg (z : EZ) : 0 ≤ norm z := by
  have := four_norm z
  nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]

lemma norm_eq_zero {z : EZ} : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h4 := four_norm z
    rw [h] at h4
    have him : z.im = 0 := by nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg z.im]
    have hre : z.re = 0 := by rw [him] at h4; nlinarith [sq_nonneg z.re]
    ext <;> simp [hre, him]
  · rintro rfl; rfl

instance : Nontrivial EZ := ⟨⟨0, 1, by decide⟩⟩

instance : NoZeroDivisors EZ where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} h := by
    have := congrArg norm h
    rw [norm_mul, show EZ.norm (0 : EZ) = 0 from rfl] at this
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl (norm_eq_zero.mp h)
    · exact Or.inr (norm_eq_zero.mp h)

instance : IsDomain EZ := NoZeroDivisors.to_isDomain EZ

lemma intCast_dvd_intCast {m n : ℤ} : (m : EZ) ∣ (n : EZ) ↔ m ∣ n := by
  constructor
  · rintro ⟨c, hc⟩
    have h1 := congrArg EZ.re hc
    have h2 := congrArg EZ.im hc
    simp at h1 h2
    rcases eq_or_ne m 0 with rfl | hm
    · simp at h1; exact ⟨0, by simp [h1]⟩
    · exact ⟨c.re, by linarith⟩
  · rintro ⟨c, rfl⟩
    exact ⟨(c : EZ), by ext <;> simp⟩

lemma norm_le_norm_mul_left (a : EZ) {b : EZ} (hb : b ≠ 0) : norm a ≤ norm (a * b) := by
  rw [norm_mul]
  have h1 : 0 < norm b := lt_of_le_of_ne (norm_nonneg b) (fun h => hb (norm_eq_zero.mp h.symm))
  nlinarith [norm_nonneg a]

/-! ### Division with rounding -/

/-- Rounded division `round(A/n)` for `n > 0`. -/
def rdiv (A n : ℤ) : ℤ := (2 * A + n) / (2 * n)

lemma rdiv_bound (A n : ℤ) (hn : 0 < n) : -n ≤ 2 * (A - n * rdiv A n) ∧ 2 * (A - n * rdiv A n) ≤ n := by
  have h2n : 0 < 2 * n := by positivity
  have hq := Int.mul_ediv_add_emod (2 * A + n) (2 * n)
  have hr0 := Int.emod_nonneg (2 * A + n) h2n.ne'
  have hr1 := Int.emod_lt_of_pos (2 * A + n) h2n
  unfold rdiv
  constructor <;> nlinarith

/-- The quotient: round `x · ȳ / N(y)` coordinatewise. -/
def div (x y : EZ) : EZ := ⟨rdiv (x * cj y).re (norm y), rdiv (x * cj y).im (norm y)⟩

instance : Div EZ := ⟨div⟩

instance : Mod EZ := ⟨fun x y => x - y * (x / y)⟩

lemma mod_def (x y : EZ) : x % y = x - y * (x / y) := rfl

lemma norm_mod_lt (x : EZ) {y : EZ} (hy : y ≠ 0) : norm (x % y) < norm y := by
  set n := norm y with hn
  have hn0 : 0 < n := lt_of_le_of_ne (norm_nonneg y) (fun h => hy (norm_eq_zero.mp h.symm))
  set q := x / y with hq
  set p := x * cj y with hp
  have hqre : q.re = rdiv p.re n := rfl
  have hqim : q.im = rdiv p.im n := rfl
  obtain ⟨u1, u2⟩ := rdiv_bound p.re n hn0
  obtain ⟨v1, v2⟩ := rdiv_bound p.im n hn0
  rw [← hqre] at u1 u2
  rw [← hqim] at v1 v2
  have key : (x % y) * cj y = p - q * (n : EZ) := by
    rw [mod_def, hp, hq, hn]
    have hm := mul_cj y
    calc (x - y * (x / y)) * cj y = x * cj y - (x / y) * (y * cj y) := by ring
      _ = _ := by rw [hm]
  have hnorm : norm (x % y) * n = norm (p - q * (n : EZ)) := by
    rw [← key, norm_mul, norm_cj]
  have e : norm (p - q * (n : EZ)) =
      (p.re - n * q.re) ^ 2 - (p.re - n * q.re) * (p.im - n * q.im) + (p.im - n * q.im) ^ 2 := by
    simp [norm]; ring
  set a := p.re - n * q.re
  set b := p.im - n * q.im
  have hab : 4 * (a ^ 2 - a * b + b ^ 2) ≤ 3 * n ^ 2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * a) (by linarith : (0 : ℤ) ≤ n + 2 * a),
      mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * b) (by linarith : (0 : ℤ) ≤ n + 2 * b),
      mul_nonneg (by linarith : (0 : ℤ) ≤ n - 2 * a) (by linarith : (0 : ℤ) ≤ n - 2 * b),
      mul_nonneg (by linarith : (0 : ℤ) ≤ n + 2 * a) (by linarith : (0 : ℤ) ≤ n + 2 * b)]
  have h4 : 4 * (norm (x % y) * n) ≤ 3 * n ^ 2 := by rw [hnorm, e]; exact hab
  nlinarith [norm_nonneg (x % y)]

lemma div_zero' (x : EZ) : x / 0 = 0 := by
  show div x 0 = 0
  ext <;> simp [div, rdiv, norm]

instance : EuclideanDomain EZ :=
  { EZ.commRing, (inferInstance : Nontrivial EZ) with
    quotient := (· / ·)
    remainder := (· % ·)
    quotient_zero := div_zero'
    quotient_mul_add_remainder_eq := fun x y => by rw [mod_def]; ring
    r := fun a b => (norm a).natAbs < (norm b).natAbs
    r_wellFounded := (measure (Int.natAbs ∘ norm)).wf
    remainder_lt := fun x y hy => by
      have h := norm_mod_lt x hy
      have h0 := norm_nonneg (x % y)
      show (norm (x % y)).natAbs < (norm y).natAbs
      omega
    mul_left_not_lt := fun a b hb => by
      have h := norm_le_norm_mul_left a hb
      have h0 := norm_nonneg a
      show ¬ (norm (a * b)).natAbs < (norm a).natAbs
      omega }

lemma isUnit_iff_norm_eq_one {z : EZ} : IsUnit z ↔ norm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h := congrArg norm u.mul_inv
    rw [norm_mul, show norm 1 = 1 from rfl] at h
    have h0 := norm_nonneg (u : EZ)
    have h1 := norm_nonneg (↑u⁻¹ : EZ)
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h with h' | h' <;> [exact h'; omega]
  · intro h
    have h1 : z * cj z = 1 := by rw [mul_cj, h]; rfl
    exact ⟨⟨z, cj z, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

end EZ

/-! ## The count of elements of a given norm -/

open EZ

/-- Additivity of the conjugate. -/
lemma cj_add (z w : EZ) : cj (z + w) = cj z + cj w := by ext <;> simp <;> ring

lemma norm_dvd_norm {x y : EZ} (h : x ∣ y) : norm x ∣ norm y := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨norm c, norm_mul _ _⟩

lemma cj_dvd_iff {a z : EZ} : a ∣ cj z ↔ cj a ∣ z := by
  constructor
  · rintro ⟨w, h⟩
    exact ⟨cj w, by rw [← cj_cj z, h, cj_mul]⟩
  · rintro ⟨w, h⟩
    exact ⟨cj w, by rw [h, cj_mul, cj_cj]⟩

lemma dvd_or_cj_dvd {a z : EZ} (ha : Prime a) (h : a ∣ ((norm z : ℤ) : EZ)) : a ∣ z ∨ cj a ∣ z := by
  rw [← mul_cj] at h
  rcases ha.dvd_or_dvd h with h | h
  · exact Or.inl h
  · exact Or.inr (cj_dvd_iff.mp h)

/-- The elements of norm `k` (a finite box of lattice points). -/
noncomputable def S (k : ℕ) : Finset EZ :=
  ((Finset.Icc (-(2 * k : ℤ)) (2 * k) ×ˢ Finset.Icc (-(2 * k : ℤ)) (2 * k)).filter
    (fun p : ℤ × ℤ => p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 = (k : ℤ))).image (fun p => (⟨p.1, p.2⟩ : EZ))

lemma mem_S {k : ℕ} {z : EZ} : z ∈ S k ↔ norm z = k := by
  unfold S
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨p, ⟨_, h⟩, rfl⟩
    rw [norm_mk]; exact h
  · intro h
    have h' : z.re ^ 2 - z.re * z.im + z.im ^ 2 = k := h
    have hk : (0 : ℤ) ≤ k := by positivity
    refine ⟨(z.re, z.im), ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, h'⟩, rfl⟩ <;>
      nlinarith [sq_nonneg (2 * z.re - z.im), sq_nonneg (2 * z.im - z.re)]

/-- `r k = #{z ∈ ℤ[ω] : N z = k} = #{(a, b) ∈ ℤ² : a² − ab + b² = k}`. -/
noncomputable def r (k : ℕ) : ℕ := (S k).card

/-- The six units `±1, ±ω, ±ω²` (`ω² = −1 − ω`). -/
def U6 : Finset EZ := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, 1⟩, ⟨-1, -1⟩}

lemma S_one : S 1 = U6 := by
  ext z
  rw [mem_S]
  unfold U6
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have h' : z.re ^ 2 - z.re * z.im + z.im ^ 2 = 1 := h
    have h1 : z.re ≤ 2 := by nlinarith [sq_nonneg (2 * z.im - z.re)]
    have h2 : -2 ≤ z.re := by nlinarith [sq_nonneg (2 * z.im - z.re)]
    have h3 : z.im ≤ 2 := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    have h4 : -2 ≤ z.im := by nlinarith [sq_nonneg (2 * z.re - z.im)]
    obtain ⟨a, b⟩ := z
    simp only at h' h1 h2 h3 h4
    interval_cases a <;> interval_cases b <;> simp_all [EZ.ext_iff]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> rfl

lemma r_one : r 1 = 6 := by
  unfold r; rw [S_one]; rfl

lemma card_S_of_dvd {c : EZ} {d k : ℕ} (hc : norm c = d) (hd : 0 < d)
    (h : ∀ z ∈ S (d * k), c ∣ z) : r (d * k) = r k := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [show EZ.norm (0 : EZ) = 0 from rfl] at hc; omega
  have e : S (d * k) = (S k).image (fun w => c * w) := by
    ext z
    simp only [Finset.mem_image, mem_S]
    constructor
    · intro hz
      obtain ⟨w, rfl⟩ := h z (mem_S.mpr hz)
      refine ⟨w, ?_, rfl⟩
      rw [norm_mul, hc] at hz
      have : (d : ℤ) * norm w = d * k := by push_cast at hz; exact hz
      exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this
    · rintro ⟨w, hw, rfl⟩
      rw [norm_mul, hc, hw]; push_cast; rfl
  unfold r
  rw [e]
  exact Finset.card_image_of_injective _ (mul_right_injective₀ hc0)

lemma zmod3_sum : ∀ x y : ZMod 3, x ^ 2 - x * y + y ^ 2 = 0 → x + y = 0 := by decide

/-- `r(3k) = r(k)`: every element of norm `3k` is divisible by `1 − ω` (norm 3). -/
lemma r_three_mul (k : ℕ) : r (3 * k) = r k := by
  refine card_S_of_dvd (c := ⟨1, -1⟩) (d := 3) rfl (by norm_num) ?_
  intro z hz
  rw [mem_S] at hz
  have h' : z.re ^ 2 - z.re * z.im + z.im ^ 2 = 3 * (k : ℤ) := by
    have := hz; push_cast at this; exact this
  have h0 : ((z.re ^ 2 - z.re * z.im + z.im ^ 2 : ℤ) : ZMod 3) = 0 := by
    rw [h', ZMod.intCast_zmod_eq_zero_iff_dvd]; exact ⟨k, by push_cast; ring⟩
  push_cast at h0
  have h1 := zmod3_sum _ _ h0
  have h2 : ((z.re + z.im : ℤ) : ZMod 3) = 0 := by push_cast; exact h1
  obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h2
  push_cast at ht
  refine ⟨⟨z.re - t, t⟩, ?_⟩
  ext
  · simp
  · simp; linarith

lemma r_three_pow (e : ℕ) : r (3 ^ e) = 6 := by
  induction e with
  | zero => simpa using r_one
  | succ e ih => rw [pow_succ, mul_comm, r_three_mul, ih]

lemma natCast_ne_zero {p : ℕ} (hp : p ≠ 0) : (p : EZ) ≠ 0 := fun h => hp (by
  have := congrArg EZ.re h
  simpa using this)

lemma aux_one {p x : ℤ} (hp : 2 ≤ p) (hx : 0 ≤ x) (h : p * x = 1) : False := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0] at h; simp at h
  · nlinarith

lemma not_isUnit_natCast {p : ℕ} (hp : p.Prime) : ¬ IsUnit (p : EZ) := by
  rw [isUnit_iff_norm_eq_one, norm_natCast]
  have := hp.two_le
  intro h
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast this
  nlinarith

/-- A norm dividing `p²` is `1`, `p` or `p²`. -/
lemma norm_dvd_sq {p : ℕ} (hp : p.Prime) {a : EZ} (h : norm a ∣ (p : ℤ) ^ 2) :
    norm a = 1 ∨ norm a = p ∨ norm a = (p : ℤ) ^ 2 := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨i, hi, hassoc⟩ := (dvd_prime_pow hpI 2).1 h
  rcases Int.associated_iff.mp hassoc with h1 | h1
  · interval_cases i <;> simp_all
  · exfalso
    have h0 := norm_nonneg a
    have : (0 : ℤ) < (p : ℤ) ^ i := by have := hp.pos; positivity
    linarith

lemma prime_of_norm {p : ℕ} (hp : p.Prime) {x : EZ} (hx : norm x = p) : Prime x := by
  refine Irreducible.prime ⟨?_, ?_⟩
  · rw [isUnit_iff_norm_eq_one, hx]
    have := hp.two_le
    omega
  · intro a b hab
    have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have : (p : ℤ) = norm a * norm b := by rw [← hx, hab, norm_mul]
    rcases hpI.irreducible.isUnit_or_isUnit this with h | h
    · left; rw [isUnit_iff_norm_eq_one]
      rcases Int.isUnit_iff.mp h with h | h
      · exact h
      · have := norm_nonneg a; omega
    · right; rw [isUnit_iff_norm_eq_one]
      rcases Int.isUnit_iff.mp h with h | h
      · exact h
      · have := norm_nonneg b; omega

/-! ### `p ≡ 2 mod 3`: inert -/

lemma zmod3_ne_two : ∀ x y : ZMod 3, x ^ 2 - x * y + y ^ 2 ≠ 2 := by decide

lemma norm_ne_of_two {p : ℕ} (hp2 : p % 3 = 2) (z : EZ) : norm z ≠ p := by
  intro h
  have h0 : ((norm z : ℤ) : ZMod 3) = 2 := by
    rw [h, Int.cast_natCast, ← ZMod.natCast_mod, hp2]; rfl
  simp only [EZ.norm] at h0
  push_cast at h0
  exact zmod3_ne_two _ _ h0

lemma prime_two {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) : Prime (p : EZ) := by
  refine Irreducible.prime ⟨not_isUnit_natCast hp, ?_⟩
  intro a b hab
  have hn : norm a * norm b = (p : ℤ) ^ 2 := by rw [← norm_mul, ← hab, norm_natCast]
  rcases norm_dvd_sq hp ⟨norm b, hn.symm⟩ with h | h | h
  · exact Or.inl (isUnit_iff_norm_eq_one.mpr h)
  · exact absurd h (norm_ne_of_two hp2 a)
  · right
    rw [isUnit_iff_norm_eq_one]
    rw [h] at hn
    have hp0 : (p : ℤ) ^ 2 ≠ 0 := by have := hp.pos; positivity
    exact mul_left_cancel₀ hp0 (by rw [hn, mul_one])

lemma dvd_two {p k : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) {z : EZ} (hz : z ∈ S (p * k)) :
    (p : EZ) ∣ z := by
  have hpr := prime_two hp hp2
  have h : (p : EZ) ∣ ((norm z : ℤ) : EZ) := by
    rw [mem_S.mp hz]; exact ⟨k, by push_cast; ring⟩
  rcases dvd_or_cj_dvd hpr h with h | h
  · exact h
  · simpa [cj_natCast] using h

lemma r_sq_two {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) (k : ℕ) : r (p * p * k) = r k := by
  refine card_S_of_dvd (c := (p : EZ)) (d := p * p) ?_ (Nat.mul_pos hp.pos hp.pos) ?_
  · rw [norm_natCast]; push_cast; ring
  · intro z hz
    rw [mul_assoc] at hz
    exact dvd_two hp hp2 hz

lemma r_prime_two {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) : r p = 0 := by
  unfold r
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  obtain ⟨w, rfl⟩ := dvd_two (k := 1) hp hp2 (by simpa using hz)
  have hn := mem_S.mp hz
  rw [norm_mul, norm_natCast] at hn
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hw := norm_nonneg w
  have hp0 : (p : ℤ) ≠ 0 := by omega
  have : (p : ℤ) * ((p : ℤ) * norm w) = p * 1 := by rw [mul_one]; linear_combination hn
  exact (aux_one h2 hw (mul_left_cancel₀ hp0 this)).elim

lemma r_pow_two {p : ℕ} (hp : p.Prime) (hp2 : p % 3 = 2) (e : ℕ) :
    r (p ^ (2 * e)) = 6 ∧ r (p ^ (2 * e + 1)) = 0 := by
  induction e with
  | zero => exact ⟨by simpa using r_one, by simpa using r_prime_two hp hp2⟩
  | succ e ih =>
    have h1 : p ^ (2 * (e + 1)) = p * p * p ^ (2 * e) := by ring
    have h2 : p ^ (2 * (e + 1) + 1) = p * p * p ^ (2 * e + 1) := by ring
    rw [h1, h2, r_sq_two hp hp2, r_sq_two hp hp2]
    exact ih

/-! ### `p ≡ 1 mod 3`: split -/

lemma exists_cube_root {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 3 = 1) :
    ∃ a : ℤ, (p : ℤ) ∣ a ^ 2 + a + 1 := by
  have h3 : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units]; have := hpf.out.two_le; omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card 3 h3
  have hg3 : g ^ 3 = 1 := by rw [← hg]; exact pow_orderOf_eq_one g
  have hg1 : g ≠ 1 := by intro h; rw [h, orderOf_one] at hg; norm_num at hg
  set x : ZMod p := (g : ZMod p) with hx
  have hx3 : x ^ 3 = 1 := by rw [hx, ← Units.val_pow_eq_pow_val, hg3, Units.val_one]
  have hx1 : x ≠ 1 := by
    intro h; apply hg1; ext; rw [← hx, h, Units.val_one]
  have hxx : x ^ 2 + x + 1 = 0 := by
    have e : (x - 1) * (x ^ 2 + x + 1) = x ^ 3 - 1 := by ring
    rw [hx3, sub_self] at e
    rcases mul_eq_zero.mp e with h | h
    · exact absurd (sub_eq_zero.mp h) hx1
    · exact h
  refine ⟨(x.val : ℤ), ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val]
  exact hxx

lemma exists_pi {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 3 = 1) : ∃ π : EZ, norm π = p := by
  obtain ⟨a, c, hc⟩ := exists_cube_root hp1
  have hp := hpf.out
  have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hnp : ¬ Prime (p : EZ) := by
    intro hpr
    have hdiv : (p : EZ) ∣ ((norm ⟨a, -1⟩ : ℤ) : EZ) := ⟨(c : EZ), by
      ext
      · simp only [intCast_re, mul_re, natCast_re, natCast_im, intCast_im, norm_mk]; linarith
      · simp⟩
    rcases dvd_or_cj_dvd hpr hdiv with ⟨w, hw⟩ | ⟨w, hw⟩
    · have := congrArg EZ.im hw
      simp at this
      exact aux_one h2 (by nlinarith) (show (p : ℤ) * (-w.im) = 1 by linarith) |>.elim
    · have := congrArg EZ.im hw
      simp [cj_natCast] at this
      exact aux_one h2 (by nlinarith) (show (p : ℤ) * (-w.im) = 1 by linarith) |>.elim
  have hirr : ¬ Irreducible (p : EZ) := fun h => hnp h.prime
  have hex : ∃ x y : EZ, (p : EZ) = x * y ∧ ¬ IsUnit x ∧ ¬ IsUnit y := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply hirr
    refine ⟨not_isUnit_natCast hp, fun x y hxy => ?_⟩
    by_cases hx : IsUnit x
    · exact Or.inl hx
    · exact Or.inr (hcon x y hxy hx)
  obtain ⟨x, y, hxy, hx, hy⟩ := hex
  have hn : norm x * norm y = (p : ℤ) ^ 2 := by rw [← norm_mul, ← hxy, norm_natCast]
  rcases norm_dvd_sq hp ⟨norm y, hn.symm⟩ with h | h | h
  · exact absurd (isUnit_iff_norm_eq_one.mpr h) hx
  · exact ⟨x, h⟩
  · exfalso
    rw [h] at hn
    have hp0 : (p : ℤ) ^ 2 ≠ 0 := by positivity
    exact hy (isUnit_iff_norm_eq_one.mpr (mul_left_cancel₀ hp0 (by rw [hn, mul_one])))

section PrimeOne

variable {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 3 = 1) {π : EZ} (hπ : norm π = p)

omit hpf in
include hπ in
lemma cj_norm : norm (cj π) = p := by rw [norm_cj, hπ]

omit hpf in
include hπ in
lemma mul_cj_eq : π * cj π = (p : EZ) := by rw [mul_cj, hπ]; rfl

include hp1 hπ in
lemma not_cj_dvd : ¬ cj π ∣ π := by
  intro h
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpf.out
  have h2 := hpf.out.two_le
  have h1 : cj π ∣ ((2 * π.re - π.im : ℤ) : EZ) := by
    have := dvd_add h (dvd_refl (cj π))
    convert this using 1
    ext <;> simp only [intCast_re, intCast_im, add_re, add_im, cj_re, cj_im] <;> ring
  have h3 : cj π ∣ (⟨π.im, 2 * π.im⟩ : EZ) := by
    have := dvd_sub h (dvd_refl (cj π))
    convert this using 1
    ext <;> simp only [sub_re, sub_im, cj_re, cj_im] <;> ring
  have n1 : (p : ℤ) ∣ (2 * π.re - π.im) ^ 2 := by
    have := norm_dvd_norm h1
    rwa [cj_norm hπ, norm_intCast] at this
  have n2 : (p : ℤ) ∣ 3 * π.im ^ 2 := by
    have := norm_dvd_norm h3
    rw [cj_norm hπ, norm_mk] at this
    convert this using 1; ring
  have hp3 : ¬ (p : ℤ) ∣ 3 := by
    intro hd
    have hd' : p ∣ 3 := by exact_mod_cast hd
    have := (Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_three).mp hd'
    omega
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro hd
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have := (Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp hd'
    omega
  have hb : (p : ℤ) ∣ π.im := by
    rcases hpI.dvd_or_dvd n2 with h | h
    · exact absurd h hp3
    · exact hpI.dvd_of_dvd_pow h
  have hc : (p : ℤ) ∣ 2 * π.re - π.im := hpI.dvd_of_dvd_pow n1
  have ha : (p : ℤ) ∣ π.re := by
    have : (p : ℤ) ∣ 2 * π.re := by
      have := dvd_add hc hb
      simpa using this
    rcases hpI.dvd_or_dvd this with h | h
    · exact absurd h hp2
    · exact h
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  have hn : π.re ^ 2 - π.re * π.im + π.im ^ 2 = p := hπ
  rw [hs, ht] at hn
  have hp0 : (2 : ℤ) ≤ p := by exact_mod_cast h2
  have hp00 : (p : ℤ) ≠ 0 := by omega
  have hq : (p : ℤ) * ((p : ℤ) * (s ^ 2 - s * t + t ^ 2)) = p * 1 := by linear_combination hn
  have hnn : 0 ≤ s ^ 2 - s * t + t ^ 2 := norm_nonneg ⟨s, t⟩
  exact aux_one hp0 hnn (mul_left_cancel₀ hp00 hq)

include hp1 hπ in
lemma dvd_of_cj_dvd_mul {w : EZ} (h : cj π ∣ π * w) : cj π ∣ w := by
  have hpr : Prime (cj π) := prime_of_norm hpf.out (cj_norm hπ)
  rcases hpr.dvd_or_dvd h with h | h
  · exact absurd h (not_cj_dvd hp1 hπ)
  · exact h

omit hpf in
include hπ in
lemma norm_mul_eq (w : EZ) : norm (π * w) = p * norm w := by rw [norm_mul, hπ]

omit hpf in
include hπ in
lemma norm_cj_mul_eq (w : EZ) : norm (cj π * w) = p * norm w := by rw [norm_mul, cj_norm hπ]

include hπ in
lemma S_pk (k : ℕ) :
    S (p * k) = (S k).image (fun w => π * w) ∪ (S k).image (fun w => cj π * w) := by
  have hpr : Prime π := prime_of_norm hpf.out hπ
  ext z
  simp only [Finset.mem_union, Finset.mem_image, mem_S]
  constructor
  · intro hz
    have h : π ∣ ((norm z : ℤ) : EZ) := by
      rw [hz]
      refine ⟨cj π * k, ?_⟩
      rw [← mul_assoc, mul_cj_eq hπ]; push_cast; rfl
    rcases dvd_or_cj_dvd hpr h with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine Or.inl ⟨w, ?_, rfl⟩
      rw [norm_mul_eq hπ] at hz
      exact mul_left_cancel₀ (by exact_mod_cast hpf.out.ne_zero : (p : ℤ) ≠ 0) (by exact_mod_cast hz)
    · refine Or.inr ⟨w, ?_, rfl⟩
      rw [norm_cj_mul_eq hπ] at hz
      exact mul_left_cancel₀ (by exact_mod_cast hpf.out.ne_zero : (p : ℤ) ≠ 0) (by exact_mod_cast hz)
  · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [norm_mul_eq hπ, hw]; push_cast; rfl
    · rw [norm_cj_mul_eq hπ, hw]; push_cast; rfl

include hp1 hπ in
lemma inter_pk (k : ℕ) :
    (S (p * k)).image (fun w => π * w) ∩ (S (p * k)).image (fun w => cj π * w) =
      (S k).image (fun y => (p : EZ) * y) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_image, mem_S]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, ⟨w', hw', h'⟩⟩
    have hd : cj π ∣ π * w := ⟨w', h'.symm⟩
    obtain ⟨y, rfl⟩ := dvd_of_cj_dvd_mul hp1 hπ hd
    refine ⟨y, ?_, ?_⟩
    · rw [norm_cj_mul_eq hπ] at hw
      exact mul_left_cancel₀ (by exact_mod_cast hpf.out.ne_zero : (p : ℤ) ≠ 0) (by exact_mod_cast hw)
    · rw [← mul_cj_eq hπ]; ring
  · rintro ⟨y, hy, rfl⟩
    refine ⟨⟨cj π * y, ?_, ?_⟩, ⟨π * y, ?_, ?_⟩⟩
    · rw [norm_cj_mul_eq hπ, hy]; push_cast; rfl
    · rw [← mul_assoc, mul_cj_eq hπ]
    · rw [norm_mul_eq hπ, hy]; push_cast; rfl
    · rw [← mul_assoc, mul_comm (cj π), mul_cj_eq hπ]

include hp1 hπ in
lemma inter_one_empty :
    (S 1).image (fun w => π * w) ∩ (S 1).image (fun w => cj π * w) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro z hz
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hz
  obtain ⟨⟨w, hw, rfl⟩, ⟨w', hw', h'⟩⟩ := hz
  obtain ⟨y, rfl⟩ := dvd_of_cj_dvd_mul hp1 hπ (⟨w', h'.symm⟩ : cj π ∣ π * w)
  rw [mem_S, norm_cj_mul_eq hπ] at hw
  have := hpf.out.two_le
  have h1 : (p : ℤ) * norm y = 1 := by exact_mod_cast hw
  exact aux_one (by exact_mod_cast this) (norm_nonneg y) h1

end PrimeOne

lemma r_rec_one {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 3 = 1) (k : ℕ) :
    r (p * (p * k)) + r k = 2 * r (p * k) := by
  obtain ⟨π, hπ⟩ := exists_pi hp1
  have hπ0 : π ≠ 0 := by rintro rfl; rw [show EZ.norm (0 : EZ) = 0 from rfl] at hπ; have := hpf.out.pos; omega
  have hπ0' : cj π ≠ 0 := by
    intro h; apply hπ0; rw [← cj_cj π, h]; rfl
  have h := Finset.card_union_add_card_inter ((S (p * k)).image (fun w => π * w))
    ((S (p * k)).image (fun w => cj π * w))
  rw [← S_pk hπ, inter_pk hp1 hπ,
    Finset.card_image_of_injective _ (mul_right_injective₀ hπ0),
    Finset.card_image_of_injective _ (mul_right_injective₀ hπ0'),
    Finset.card_image_of_injective _ (mul_right_injective₀ (natCast_ne_zero hpf.out.ne_zero))] at h
  unfold r
  omega

lemma r_prime_one {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 3 = 1) : r p = 12 := by
  obtain ⟨π, hπ⟩ := exists_pi hp1
  have hπ0 : π ≠ 0 := by rintro rfl; rw [show EZ.norm (0 : EZ) = 0 from rfl] at hπ; have := hpf.out.pos; omega
  have hπ0' : cj π ≠ 0 := by
    intro h; apply hπ0; rw [← cj_cj π, h]; rfl
  have h := Finset.card_union_add_card_inter ((S 1).image (fun w => π * w))
    ((S 1).image (fun w => cj π * w))
  rw [← S_pk hπ, inter_one_empty hp1 hπ,
    Finset.card_image_of_injective _ (mul_right_injective₀ hπ0),
    Finset.card_image_of_injective _ (mul_right_injective₀ hπ0')] at h
  have h6 : r 1 = 6 := r_one
  have : r (p * 1) = 12 := by unfold r at h6 ⊢; simp at h ⊢; omega
  simpa using this

lemma r_pow_one {p : ℕ} [hpf : Fact p.Prime] (hp1 : p % 3 = 1) (e : ℕ) :
    r (p ^ e) = 6 * (e + 1) ∧ r (p ^ (e + 1)) = 6 * (e + 2) := by
  induction e with
  | zero => exact ⟨by simpa using r_one, by simp [r_prime_one hp1]⟩
  | succ e ih =>
    refine ⟨by simpa using ih.2, ?_⟩
    have h := r_rec_one hp1 (p ^ e)
    have e1 : p * (p * p ^ e) = p ^ (e + 1 + 1) := by ring
    have e2 : p * p ^ e = p ^ (e + 1) := by ring
    rw [e1, e2, ih.1, ih.2] at h
    omega

/-! ### Multiplicativity -/

lemma mul_cj_one {c : EZ} (hc : c ∈ S 1) : c * cj c = 1 := by
  rw [mul_cj, mem_S.mp hc]; rfl

lemma exists_factor {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {z : EZ} (hz : z ∈ S (m * n)) :
    ∃ a ∈ S m, ∃ b ∈ S n, a * b = z := by
  set g := EuclideanDomain.gcd z (m : EZ) with hg
  have hg1 : g ∣ z := EuclideanDomain.gcd_dvd_left _ _
  have hg2 : g ∣ (m : EZ) := EuclideanDomain.gcd_dvd_right _ _
  have hzn : norm z = (m : ℤ) * n := by rw [mem_S.mp hz]; push_cast; ring
  obtain ⟨w, hw⟩ := hg1
  have hgz : norm g ∣ (m : ℤ) * n := by rw [← hzn, hw, norm_mul]; exact dvd_mul_right _ _
  have hgm : norm g ∣ (m : ℤ) * m := by
    have := norm_dvd_norm hg2
    rwa [norm_natCast, sq] at this
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hmn
  have h1 : norm g ∣ (m : ℤ) := by
    have e : (m : ℤ) = u * ((m : ℤ) * m) + v * ((m : ℤ) * n) := by linear_combination (m : ℤ) * huv.symm
    rw [e]
    exact dvd_add (dvd_mul_of_dvd_right hgm _) (dvd_mul_of_dvd_right hgz _)
  have h2 : (m : ℤ) ∣ norm g := by
    have hb := EuclideanDomain.gcd_eq_gcd_ab z (m : EZ)
    rw [← hg] at hb
    set x := EuclideanDomain.gcdA z (m : EZ)
    set y := EuclideanDomain.gcdB z (m : EZ)
    have hzz : z * cj z = (m : EZ) * n := by
      rw [mul_cj, hzn]; push_cast; ring
    have e : ((norm g : ℤ) : EZ) = ((m : ℤ) : EZ) *
        (n * (x * cj x) + z * x * cj y + y * cj z * cj x + m * y * cj y) := by
      rw [← mul_cj, hb]
      simp only [cj_add, cj_mul, cj_natCast]
      push_cast
      linear_combination (x * cj x) * hzz
    have : ((m : ℤ) : EZ) ∣ ((norm g : ℤ) : EZ) := ⟨_, e⟩
    exact intCast_dvd_intCast.mp this
  have hgn : norm g = m := Int.dvd_antisymm (norm_nonneg g) (by positivity) h1 h2
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨g, mem_S.mpr hgn, w, ?_, hw.symm⟩
  rw [mem_S]
  rw [hw, norm_mul, hgn] at hzn
  have := mul_left_cancel₀ hm0 (show (m : ℤ) * norm w = m * n by linarith)
  exact_mod_cast this

lemma fiber_unique {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) {a b a' b' : EZ}
    (ha : a ∈ S m) (hb' : b' ∈ S n) (ha' : a' ∈ S m)
    (h : a * b = a' * b') : ∃ c ∈ S 1, a' = a * c ∧ b = c * b' := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hmn
  have hcop : IsCoprime a b' := by
    refine ⟨u * cj a, v * cj b', ?_⟩
    have e1 : a * cj a = (m : EZ) := by rw [mul_cj, mem_S.mp ha]; rfl
    have e2 : b' * cj b' = (n : EZ) := by rw [mul_cj, mem_S.mp hb']; rfl
    have : ((u * m + v * n : ℤ) : EZ) = 1 := by rw [huv]; rfl
    push_cast at this
    linear_combination this + (u : EZ) * e1 + (v : EZ) * e2
  have hd : a ∣ a' := hcop.dvd_of_dvd_mul_right ⟨b, by rw [← h]⟩
  obtain ⟨c, rfl⟩ := hd
  have ha0 : a ≠ 0 := by
    rintro rfl
    have := mem_S.mp ha
    rw [show EZ.norm (0 : EZ) = 0 from rfl] at this
    omega
  refine ⟨c, ?_, rfl, ?_⟩
  · rw [mem_S]
    have h1 := mem_S.mp ha'
    rw [norm_mul, mem_S.mp ha] at h1
    have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast hm.ne'
    have := mul_left_cancel₀ hm0 (show (m : ℤ) * norm c = m * 1 by linarith)
    simpa using this
  · apply mul_left_cancel₀ ha0
    rw [h]; ring

lemma r_mul {m n : ℕ} (hm : 0 < m) (hmn : Nat.Coprime m n) : r m * r n = 6 * r (m * n) := by
  have hfib : ∀ z ∈ S (m * n),
      ((S m ×ˢ S n).filter (fun x : EZ × EZ => x.1 * x.2 = z)).card = 6 := by
    intro z hz
    obtain ⟨a0, ha0, b0, hb0, rfl⟩ := exists_factor hm hmn hz
    have ha00 : a0 ≠ 0 := by
      rintro rfl
      have := mem_S.mp ha0
      rw [show EZ.norm (0 : EZ) = 0 from rfl] at this
      omega
    have e : (S m ×ˢ S n).filter (fun x : EZ × EZ => x.1 * x.2 = a0 * b0) =
        (S 1).image (fun c => (a0 * c, cj c * b0)) := by
      ext ⟨a', b'⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha', hb'⟩, h⟩
        obtain ⟨c, hc, h1, h2⟩ := fiber_unique hm hmn ha0 hb' ha' h.symm
        refine ⟨c, hc, h1.symm, ?_⟩
        rw [h2, ← mul_assoc, mul_comm (cj c), mul_cj_one hc, one_mul]
      · rintro ⟨c, hc, rfl, rfl⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · rw [mem_S, norm_mul, mem_S.mp ha0, mem_S.mp hc]; simp
        · rw [mem_S, norm_mul, norm_cj, mem_S.mp hc, mem_S.mp hb0]; simp
        · calc a0 * c * (cj c * b0) = a0 * b0 * (c * cj c) := by ring
            _ = a0 * b0 := by rw [mul_cj_one hc, mul_one]
    rw [e, Finset.card_image_of_injective]
    · exact r_one
    · intro c c' h
      simp only [Prod.mk.injEq] at h
      exact mul_left_cancel₀ ha00 h.1
  have h := Finset.card_eq_sum_card_fiberwise (f := fun x : EZ × EZ => x.1 * x.2)
    (s := S m ×ˢ S n) (t := S (m * n)) (fun x hx => by
      simp only [Finset.mem_coe, Finset.mem_product] at hx ⊢
      rw [mem_S, norm_mul, mem_S.mp hx.1, mem_S.mp hx.2]; push_cast; rfl)
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_product, smul_eq_mul] at h
  unfold r
  rw [h]; ring

/-! ### Assembly: `r n = 6 ∑_{d ∣ n} χ₋₃(d)` -/

section Assemble

open ArithmeticFunction

/-- `χ₋₃`, the record's `Thermo47.chi3`: `0, 1, −1` for `d ≡ 0, 1, 2 (mod 3)`. -/
def chi3 (d : ℕ) : ℤ := if d % 3 = 0 then 0 else if d % 3 = 1 then 1 else -1

lemma chi3_mul (m n : ℕ) : chi3 (m * n) = chi3 m * chi3 n := by
  unfold chi3
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hn : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rw [Nat.mul_mod]
  rcases hm with hm | hm | hm <;> rcases hn with hn | hn | hn <;> simp [hm, hn]

lemma chi3_pow (p j : ℕ) : chi3 (p ^ j) = chi3 p ^ j := by
  induction j with
  | zero => simp [chi3]
  | succ j ih => rw [pow_succ, chi3_mul, ih, pow_succ]

/-- `χ₋₃` as an arithmetic function with values in `ℚ`. -/
def chi3A : ArithmeticFunction ℚ := ⟨fun n => (chi3 n : ℚ), by simp [chi3]⟩

lemma chi3A_apply (n : ℕ) : chi3A n = (chi3 n : ℚ) := rfl

lemma chi3A_mult : chi3A.IsMultiplicative := by
  refine ⟨by simp [chi3A_apply, chi3], fun {m n} _ => ?_⟩
  simp [chi3A_apply, chi3_mul]

/-- `r n / 6` as an arithmetic function. -/
noncomputable def g6 : ArithmeticFunction ℚ :=
  ⟨fun n => if n = 0 then 0 else (r n : ℚ) / 6, by simp⟩

lemma g6_apply {n : ℕ} (hn : n ≠ 0) : g6 n = (r n : ℚ) / 6 := by
  simp [g6, hn]

lemma g6_mult : g6.IsMultiplicative := by
  refine ⟨by simp [g6_apply, r_one], fun {m n} hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [g6]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [g6]
  rw [g6_apply (by positivity), g6_apply hm.ne', g6_apply hn.ne']
  have := r_mul hm hmn
  have h : (r m : ℚ) * r n = 6 * r (m * n) := by exact_mod_cast this
  linarith

lemma sum_neg_one_pow (e : ℕ) : ∑ j ∈ Finset.range (2 * e), (-1 : ℚ) ^ j = 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [show 2 * (e + 1) = 2 * e + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    simp [pow_succ, pow_mul]

lemma F_prime_pow (p e : ℕ) (hp : p.Prime) :
    ((↑(ArithmeticFunction.zeta) : ArithmeticFunction ℚ) * chi3A) (p ^ e) =
      ∑ j ∈ Finset.range (e + 1), (chi3 p : ℚ) ^ j := by
  rw [coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [chi3A_apply, chi3_pow]
  push_cast
  rfl

lemma g6_eq : g6 = (↑(ArithmeticFunction.zeta) : ArithmeticFunction ℚ) * chi3A := by
  rw [ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _ g6_mult _
    (isMultiplicative_zeta.natCast.mul chi3A_mult)]
  intro p i hp
  have : Fact p.Prime := ⟨hp⟩
  rw [F_prime_pow p i hp, g6_apply (pow_ne_zero _ hp.ne_zero)]
  by_cases h3 : p = 3
  · subst h3
    have hc : (chi3 3 : ℚ) = 0 := by simp [chi3]
    rw [hc, r_three_pow]
    induction i with
    | zero => simp
    | succ i ih => simp [Finset.sum_range_succ']
  · have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
      have h0 : p % 3 ≠ 0 := by
        intro h0
        have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
      omega
    rcases hmod with h1 | h2
    · have hc : (chi3 p : ℚ) = 1 := by simp [chi3, h1]
      rw [hc, (r_pow_one h1 i).1]
      simp
    · have hc : (chi3 p : ℚ) = -1 := by simp [chi3, h2]
      rw [hc]
      obtain ⟨e, rfl | rfl⟩ := Nat.even_or_odd' i
      · rw [(r_pow_two hp h2 e).1, Finset.sum_range_succ, sum_neg_one_pow]
        simp [pow_mul]
      · rw [(r_pow_two hp h2 e).2, Finset.sum_range_succ, Finset.sum_range_succ, sum_neg_one_pow]
        simp [pow_succ, pow_mul]

/-- **The hexagonal count.** For `n ≥ 1`, `#{(a, b) ∈ ℤ² : a² − ab + b² = n} = 6 ∑_{d ∣ n} χ₋₃(d)`. -/
theorem r_eq (n : ℕ) (hn : 0 < n) : (r n : ℤ) = 6 * ∑ d ∈ n.divisors, chi3 d := by
  have h := DFunLike.congr_fun g6_eq n
  rw [g6_apply hn.ne', coe_zeta_mul_apply] at h
  have h' : (r n : ℚ) = 6 * ∑ d ∈ n.divisors, ((chi3 d : ℤ) : ℚ) := by
    simp only [chi3A_apply] at h
    linarith
  exact_mod_cast h'

end Assemble

end RH.JitterbugStates.Hex

namespace RH.JitterbugStates

open Complex Filter Topology
open scoped goldenRatio

/-! ## 1. The motion -/

/-- `ω = e^{2πi/3} = −1/2 + i√3/2`. -/
noncomputable def ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩

/-- The point `x + yω` of the plane of `ℤ[ω]`. -/
noncomputable def eis (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * ω

/-- The jitterbug's norm `x² − xy + y²`, the record's `Thermo47.enorm` read over `ℝ`. -/
def jnorm (x y : ℝ) : ℝ := x ^ 2 - x * y + y ^ 2

lemma sqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

lemma den_pos (t : ℝ) : 0 < t ^ 2 - t + 1 := by nlinarith [sq_nonneg (t - 1 / 2)]

/-- `|x + yω|² = x² − xy + y²`: the jitterbug's curve `x² − xy + y² = 1` is the unit circle of `ℤ[ω]`. On the jitterbug
route this puts the motion on the record's Eisenstein norm. -/
theorem normSq_eis (x y : ℝ) : Complex.normSq (eis x y) = jnorm x y := by
  have h3 := sqrt3_sq
  simp only [eis, ω, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, jnorm]
  linear_combination (y ^ 2 / 4) * h3

/-- Squared distance in `ℝ³`. -/
def d2 (p q : Fin 3 → ℝ) : ℝ := ∑ i, (p i - q i) ^ 2

/-- Corner on the `x`-free axis pair of the triangle with signs `e₁, e₂, e₃`: `(0, e₂x, e₃y)`. -/
def cornerA (x y e₂ e₃ : ℝ) : Fin 3 → ℝ := ![0, e₂ * x, e₃ * y]
/-- `(e₁y, 0, e₃x)`. -/
def cornerB (x y e₁ e₃ : ℝ) : Fin 3 → ℝ := ![e₁ * y, 0, e₃ * x]
/-- `(e₁x, e₂y, 0)`. -/
def cornerC (x y e₁ e₂ : ℝ) : Fin 3 → ℝ := ![e₁ * x, e₂ * y, 0]

/-- Each of the 8 triangles `(0, e₂x, e₃y), (e₁y, 0, e₃x), (e₁x, e₂y, 0)` (`eᵢ = ±1`) has all three sides of square length
`2(x² − xy + y²)`: on the curve every triangle is rigid. On the jitterbug route this is why the motion is one parameter. -/
theorem triangle_rigid (x y e₁ e₂ e₃ : ℝ) (h₁ : e₁ ^ 2 = 1) (h₂ : e₂ ^ 2 = 1) (h₃ : e₃ ^ 2 = 1) :
    d2 (cornerA x y e₂ e₃) (cornerB x y e₁ e₃) = 2 * jnorm x y ∧
      d2 (cornerB x y e₁ e₃) (cornerC x y e₁ e₂) = 2 * jnorm x y ∧
      d2 (cornerC x y e₁ e₂) (cornerA x y e₂ e₃) = 2 * jnorm x y := by
  simp only [d2, cornerA, cornerB, cornerC, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, jnorm]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination y ^ 2 * h₁ + x ^ 2 * h₂ + (y - x) ^ 2 * h₃
  · linear_combination (y - x) ^ 2 * h₁ + y ^ 2 * h₂ + x ^ 2 * h₃
  · linear_combination x ^ 2 * h₁ + (y - x) ^ 2 * h₂ + y ^ 2 * h₃

lemma re_twist_cub (t : ℝ) : (eis 1 t * (starRingEnd ℂ) (eis 1 1)).re = (1 + t) / 2 := by
  have h3 := sqrt3_sq
  simp only [eis, ω, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_one, Complex.one_re, Complex.one_im]
  linear_combination (t / 4) * h3

lemma re_twist_oct (t : ℝ) : (eis 1 t * (starRingEnd ℂ) (eis 1 0)).re = (2 - t) / 2 := by
  simp only [eis, ω, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.conj_re,
    Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_one, Complex.one_re, Complex.one_im,
    Complex.ofReal_zero, Complex.zero_re, Complex.zero_im]
  ring

/-- The face twist from the cuboctahedron: `cos²` of the angle of `1 + tω` from the unit `1 + ω` is
`(1 + t)²/(4(t² − t + 1))`, the thesis's face-twist formula for the triangle `(1, t, 0), (t, 0, 1), (0, 1, t)`. On the
jitterbug route: the twist is the rotation of `ℤ[ω]`'s unit circle. -/
theorem faceTwist_cub (t : ℝ) :
    (eis 1 t * (starRingEnd ℂ) (eis 1 1)).re ^ 2 / (Complex.normSq (eis 1 t) * Complex.normSq (eis 1 1)) =
      (1 + t) ^ 2 / (4 * (t ^ 2 - t + 1)) := by
  rw [re_twist_cub, normSq_eis, normSq_eis]
  have hD : (1 : ℝ) ^ 2 - 1 * t + t ^ 2 = t ^ 2 - t + 1 := by ring
  simp only [jnorm, hD, mul_one]
  have := (den_pos t).ne'
  field_simp
  ring

/-- The face twist from the octahedron: the angle of `1 + tω` from the unit `1` has `cos² = (2 − t)²/(4(t² − t + 1))`. -/
theorem faceTwist_oct (t : ℝ) :
    (eis 1 t * (starRingEnd ℂ) (eis 1 0)).re ^ 2 / (Complex.normSq (eis 1 t) * Complex.normSq (eis 1 0)) =
      (2 - t) ^ 2 / (4 * (t ^ 2 - t + 1)) := by
  rw [re_twist_oct, normSq_eis, normSq_eis]
  have hD : (1 : ℝ) ^ 2 - 1 * t + t ^ 2 = t ^ 2 - t + 1 := by ring
  have h1 : (1 : ℝ) ^ 2 - 1 * 0 + 0 ^ 2 = 1 := by norm_num
  simp only [jnorm, hD, h1, mul_one]
  have := (den_pos t).ne'
  field_simp
  ring

lemma inv_gold_eq : φ⁻¹ = φ - 1 := by
  rw [Real.inv_goldenRatio]
  linarith [Real.goldenRatio_add_goldenConj]

/-- At the golden stage `t = φ` (the icosahedron) the twist from the cuboctahedron has `cos² = (7 + 3√5)/16`. -/
theorem faceTwist_golden : (1 + φ) ^ 2 / (4 * (φ ^ 2 - φ + 1)) = (7 + 3 * Real.sqrt 5) / 16 := by
  have h := Real.goldenRatio_sq
  have h2 : φ ^ 2 - φ + 1 = 2 := by rw [h]; ring
  rw [h2]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [Real.goldenRatio]
  linear_combination (1 / 32) * h5

/-- At the other golden stage `t = 1/φ` the twist from the octahedron has `cos² = 5/8`. -/
theorem faceTwist_golden_oct : (2 - φ⁻¹) ^ 2 / (4 * (φ⁻¹ ^ 2 - φ⁻¹ + 1)) = 5 / 8 := by
  have h := Real.goldenRatio_sq
  have hlt : φ < 2 := by
    rw [Real.goldenRatio]
    have : Real.sqrt 5 < 3 := by
      rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  rw [inv_gold_eq]
  have hden : 4 * ((φ - 1) ^ 2 - (φ - 1) + 1) = 8 * (2 - φ) := by linear_combination 4 * h
  have hnum : (2 - (φ - 1)) ^ 2 = 5 * (2 - φ) := by linear_combination h
  rw [hden, hnum, mul_div_mul_right _ _ (show (2 - φ) ≠ 0 by linarith)]

/-! ## 2. The integer states -/

/-- The integer stages of the motion are the record's Eisenstein units: `x² − xy + y² = 1` over `ℤ` exactly on
`Thermo47.eunits`. On the jitterbug route: the resting states are the units. -/
theorem int_states (z : ℤ × ℤ) : jnorm z.1 z.2 = 1 ↔ z ∈ Thermo47.eunits := by
  rw [Thermo47.eunits_mem, Thermo47.enorm, jnorm]
  constructor <;> intro h <;> exact_mod_cast h

/-- The six units: `(1,1), (−1,−1)` (the cuboctahedron, `xy ≠ 0`) and `(1,0), (0,1), (−1,0), (0,−1)` (the octahedron). -/
theorem eunits_eq : Thermo47.eunits = {(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)} := by decide

/-- There are six integer states (the record's `Thermo47.eunits_card`). -/
theorem six_states : Thermo47.eunits.card = 6 := Thermo47.eunits_card

/-! ## 3. Configurations, the mirror and the two ends -/

/-- The 12 points `(0, ±x, ±y)` and their cyclic shifts. -/
def config (x y : ℝ) : Set (Fin 3 → ℝ) :=
  {v | ∃ a b : ℝ, (a = x ∨ a = -x) ∧ (b = y ∨ b = -y) ∧ (v = ![0, a, b] ∨ v = ![b, 0, a] ∨ v = ![a, b, 0])}

/-- The mirror: exchanging `x` and `y` is the reflection swapping the second and third coordinates (a `{110}`
reflection). On the jitterbug route: the mirror is the twist run backwards. -/
theorem config_mirror (x y : ℝ) (v : Fin 3 → ℝ) : v ∈ config y x ↔ ![v 0, v 2, v 1] ∈ config x y := by
  have key : ∀ p q r : ℝ, v = ![p, q, r] ↔ ![v 0, v 2, v 1] = ![p, r, q] := by
    intro p q r
    constructor
    · rintro rfl; rfl
    · intro h
      funext i
      fin_cases i
      · simpa using congrFun h 0
      · simpa using congrFun h 2
      · simpa using congrFun h 1
  simp only [config, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ha, hb, hv⟩
    refine ⟨b, a, hb, ha, ?_⟩
    rcases hv with hv | hv | hv
    · exact Or.inl ((key _ _ _).1 hv)
    · exact Or.inr (Or.inr ((key _ _ _).1 hv))
    · exact Or.inr (Or.inl ((key _ _ _).1 hv))
  · rintro ⟨a, b, ha, hb, hw⟩
    refine ⟨b, a, hb, ha, ?_⟩
    rcases hw with hw | hw | hw
    · exact Or.inl ((key 0 b a).2 hw)
    · exact Or.inr (Or.inr ((key b a 0).2 hw))
    · exact Or.inr (Or.inl ((key a 0 b).2 hw))

/-- The two ends of the motion are one state: the configuration at `(1, 0)` equals the one at `(0, 1)` (the
octahedron). On the jitterbug route: the far ends of the action (`±∞`) meet. -/
theorem ends_meet : config 1 0 = config 0 1 := by
  ext v
  simp only [config, Set.mem_ofPred_eq, neg_zero, or_self]
  constructor
  · rintro ⟨a, b, ha, rfl, hv⟩
    refine ⟨0, a, rfl, ha, ?_⟩
    rcases hv with hv | hv | hv
    · exact Or.inr (Or.inr hv)
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
  · rintro ⟨a, b, rfl, hb, hv⟩
    refine ⟨b, 0, hb, rfl, ?_⟩
    rcases hv with hv | hv | hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
    · exact Or.inl hv

/-! ## 4. Shape, action and area along the motion -/

/-- The stage with shape `t`: `x = 1/√(t² − t + 1)`. -/
noncomputable def stageX (t : ℝ) : ℝ := 1 / Real.sqrt (t ^ 2 - t + 1)
/-- `y = t/√(t² − t + 1)`. -/
noncomputable def stageY (t : ℝ) : ℝ := t / Real.sqrt (t ^ 2 - t + 1)

/-- Every stage is on the curve: `x² − xy + y² = 1`. -/
lemma sqrtDen (t : ℝ) :
    ∃ s : ℝ, s = Real.sqrt (t ^ 2 - t + 1) ∧ s ^ 2 = t ^ 2 - t + 1 ∧ s ≠ 0 :=
  ⟨_, rfl, Real.sq_sqrt (den_pos t).le, (Real.sqrt_pos.2 (den_pos t)).ne'⟩

theorem stage_on_curve (t : ℝ) : jnorm (stageX t) (stageY t) = 1 := by
  obtain ⟨s, hsd, hs, hne⟩ := sqrtDen t
  simp only [jnorm, stageX, stageY, ← hsd]
  field_simp
  linear_combination -hs

/-- The shape of the stage's colour rectangle: `y/x = t`. -/
theorem stage_shape (t : ℝ) : stageY t / stageX t = t := by
  obtain ⟨s, hsd, -, hne⟩ := sqrtDen t
  simp only [stageX, stageY, ← hsd]
  field_simp

/-- The action of the stage: the hyperbolic length `log t` of the colour rectangle's path from the square. -/
noncomputable def action (t : ℝ) : ℝ := Real.log t

/-- The mirror reverses the action. -/
theorem action_inv (t : ℝ) : action t⁻¹ = -action t := Real.log_inv t

/-- The action vanishes at the cuboctahedron. -/
theorem action_one : action 1 = 0 := Real.log_one

/-- One end of the motion: the action runs to `+∞` (UV). -/
theorem action_atTop : Tendsto action atTop atTop := Real.tendsto_log_atTop

/-- The other end: the action runs to `−∞` (IR). -/
theorem action_zero : Tendsto action (𝓝[>] 0) atBot :=
  Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ fun _ hx => (Set.mem_Ioi.1 hx).ne')

/-- The area `2x · 2y` of the stage's colour rectangle. -/
noncomputable def area (t : ℝ) : ℝ := 4 * stageX t * stageY t

theorem area_eq (t : ℝ) : area t = 4 * t / (t ^ 2 - t + 1) := by
  obtain ⟨s, hsd, hs, hne⟩ := sqrtDen t
  simp only [area, stageX, stageY, ← hsd]
  rw [← hs]
  field_simp

/-- The area is at most 4, its value at the cuboctahedron: the square is the most expanded state. -/
theorem area_le (t : ℝ) : area t ≤ 4 := by
  rw [area_eq, div_le_iff₀ (den_pos t)]
  nlinarith [sq_nonneg (t - 1)]

theorem area_one : area 1 = 4 := by rw [area_eq]; norm_num

/-- The mirror keeps the area. -/
theorem area_inv (t : ℝ) (ht : 0 < t) : area t⁻¹ = area t := by
  rw [area_eq, area_eq]
  have := den_pos t
  field_simp
  ring

/-- At the icosahedron `t = φ` the area is `2φ`. -/
theorem area_golden : area φ = 2 * φ := by
  rw [area_eq, show φ ^ 2 - φ + 1 = 2 by rw [Real.goldenRatio_sq]; ring]
  ring

lemma area_cont : Continuous fun t : ℝ => 4 * t / (t ^ 2 - t + 1) :=
  (continuous_const.mul continuous_id).div (by fun_prop) fun t => (den_pos t).ne'

/-- The area collapses at the IR end. -/
theorem area_zero : Tendsto area (𝓝[>] 0) (𝓝 0) := by
  have h := area_cont.tendsto 0
  simp only [mul_zero, zero_div] at h
  rw [show area = fun t => 4 * t / (t ^ 2 - t + 1) from funext area_eq]
  exact h.mono_left nhdsWithin_le_nhds

/-- The area collapses at the UV end. -/
theorem area_atTop : Tendsto area atTop (𝓝 0) := by
  have h := (area_cont.tendsto 0).comp tendsto_inv_atTop_zero
  simp only [mul_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp]
  rw [← area_eq, area_inv t ht]

/-- The branch point of the record's sheet swap `s(x, y) = (x, x − y)`: `(2/√3, 1/√3)` is on the curve, the two sheets
meet there (`4 − 3x² = 0`) and `s` fixes it; its shape is `t = 1/2`. -/
theorem branch_point :
    jnorm (2 / Real.sqrt 3) (1 / Real.sqrt 3) = 1 ∧ 4 - 3 * (2 / Real.sqrt 3) ^ 2 = 0 ∧
      2 / Real.sqrt 3 - 1 / Real.sqrt 3 = 1 / Real.sqrt 3 := by
  have h3 := sqrt3_sq
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  refine ⟨?_, ?_, by ring⟩
  · simp only [jnorm]; field_simp; linarith
  · field_simp; linarith

/-- Turok's modulus `j(X) = 256 (X − 3)³/(X − 4)` (the thesis's chapter 4) at the states: `0` and `9/2` (the square,
`j = 1728`), `3` (the isotropic triangles, `j = 0`), `36` (the `1 : 2` rectangle, `j = 287496 = 66³`). -/
noncomputable def turokJ (X : ℝ) : ℝ := 256 * (X - 3) ^ 3 / (X - 4)

theorem turokJ_values :
    turokJ 0 = 1728 ∧ turokJ (9 / 2) = 1728 ∧ turokJ 3 = 0 ∧ turokJ 36 = 287496 ∧ (287496 : ℝ) = 66 ^ 3 := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩ <;> norm_num [turokJ]

/-- Hartnoll–Yang's scale factors in their eq. (3): `β₁ = e^T x/(√2 y)`, `β₂ = e^T (1 − x)/(√2 y)`,
`β₃ = e^T (x(x − 1) + y²)/(√2 y)` at `τ = x + iy`. -/
noncomputable def beta1 (T x y : ℝ) : ℝ := Real.exp T * x / (Real.sqrt 2 * y)
noncomputable def beta2 (T x y : ℝ) : ℝ := Real.exp T * (1 - x) / (Real.sqrt 2 * y)
noncomputable def beta3 (T x y : ℝ) : ℝ := Real.exp T * (x * (x - 1) + y ^ 2) / (Real.sqrt 2 * y)

/-- On the curvature wall `Re τ = 0`: `β₁ = 0` and `β₂/β₃ = 1/y²`. With `τ = it` the colour rectangle's shape, the
rectangle's sides squared are Hartnoll–Yang's two nonzero scale factors' ratio. -/
theorem hartnoll_wall (T y : ℝ) (hy : 0 < y) : beta1 T 0 y = 0 ∧ beta2 T 0 y / beta3 T 0 y = 1 / y ^ 2 := by
  have he := Real.exp_pos T
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  refine ⟨by simp [beta1], ?_⟩
  simp only [beta2, beta3]
  field_simp
  ring

/-! ## 5. The door: the cuboctahedron state carries the `D = 2` rung -/

open RH.DLadder.Low

/-- The colour rectangle's form on its lattice `2xℤ × 2yℤ`: `(a, b) ↦ 4x²a² + 4y²b²`. -/
def rectForm (x y : ℝ) (v : Z2Nz) : ℝ := 4 * x ^ 2 * (v.1.1 : ℝ) ^ 2 + 4 * y ^ 2 * (v.1.2 : ℝ) ^ 2

/-- The colour rectangle's regularised spectrum: `∑_{v ≠ 0} e^{−π u² Q(v)}` minus its pole `1/(4xy u²)` (`4xy` is the
area). -/
noncomputable def colourSpectrum (x y u : ℝ) : ℝ :=
  RH.E8Absorption.periodized (rectForm x y) u - (4 * x * y * u ^ 2)⁻¹

/-- At the cuboctahedron (`x = y = 1`, the square `2ℤ × 2ℤ`) the colour spectrum is the record's `D = 2` spectrum at `2u`.
On the jitterbug route: this is the state the `D = 2` door reads. -/
theorem colourSpectrum_cub (u : ℝ) : colourSpectrum 1 1 u = P2reg (2 * u) := by
  unfold colourSpectrum P2reg periodizedReg RH.E8Absorption.periodized RH.E8Absorption.thetaP rectForm Q2 N2
  congr 1
  · congr 1
    funext v
    congr 1
    ring
  · ring

/-- Its Mellin transform is `2^{−s}` times the `D = 2` one. -/
theorem mellin_colourSpectrum_cub (s : ℂ) :
    mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s =
      ((2 : ℝ) : ℂ) ^ (-s) • mellin (fun u => ((P2reg u : ℝ) : ℂ)) s := by
  simp only [colourSpectrum_cub]
  exact mellin_comp_mul_left (fun u => ((P2reg u : ℝ) : ℂ)) s two_pos

/-- The cuboctahedron state's lines give the `D = 2` lines. -/
theorem d2_lines_of_cuboct_lines
    (h : ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1) :
    ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((P2reg u : ℝ) : ℂ)) s = 0 → s.re = 1 :=
  fun s h0 h1 hz => h s h0 h1 (by rw [mellin_colourSpectrum_cub, hz, smul_zero])

/-- **The door.** If the cuboctahedron state's spectrum has every zero in `0 < Re s < 2` on `Re s = 1`, then RH. Through
the sealed `RH.DLadder.Low.grh_strip_of_d2_lines` and `RH.DimensionCollapse.rh_of_strip`; its open input is the
cuboctahedron state's lines. -/
theorem riemannHypothesis_of_cuboct_lines
    (h : ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1) :
    RiemannHypothesis := by
  have hz := (grh_strip_of_d2_lines (d2_lines_of_cuboct_lines h)).1
  exact RH.DimensionCollapse.rh_of_strip fun ρ hζ h0 h1 => hz ρ h0 h1 hζ

/-- RH and GRH for `L(χ₋₄)` give the cuboctahedron state's lines (the sealed `d2_lines_of_rh`). -/
theorem cuboct_lines_of_rh (hRH : RiemannHypothesis)
    (hL : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2) :
    ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1 := by
  intro s h0 h1 hz
  rw [mellin_colourSpectrum_cub] at hz
  have h2 : ((2 : ℝ) : ℂ) ^ (-s) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num)]
    exact Complex.exp_ne_zero _
  exact d2_lines_of_rh hRH hL h0 h1 ((smul_eq_zero.mp hz).resolve_left h2)

/-- RH together with GRH for `L(χ₋₄)` is equivalent to the cuboctahedron state's lines. -/
theorem cuboct_lines_iff :
    (RiemannHypothesis ∧
        ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → DirichletCharacter.LFunction chiC ρ = 0 → ρ.re = 1 / 2) ↔
      ∀ s : ℂ, 0 < s.re → s.re < 2 → mellin (fun u => ((colourSpectrum 1 1 u : ℝ) : ℂ)) s = 0 → s.re = 1 :=
  ⟨fun h => cuboct_lines_of_rh h.1 h.2,
    fun h => ⟨riemannHypothesis_of_cuboct_lines h, (grh_strip_of_d2_lines (d2_lines_of_cuboct_lines h)).2⟩⟩

/-! ## 6. The ρ door: the triangles' lattice carries the photon target `L(η₀)` -/

/-- The record's `χ₋₃` (`RH.PhotonSector.chiNeg3`) at `n` is `Hex.chi3 n`. -/
lemma chiNeg3_natCast (n : ℕ) : RH.PhotonSector.chiNeg3 (n : ZMod 3) = (Hex.chi3 n : ℂ) := by
  have hmod : (n : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := (ZMod.natCast_mod n 3).symm
  have h2 : quadraticChar (ZMod 3) 2 = -1 := by decide
  rw [hmod]
  unfold RH.PhotonSector.chiNeg3 Hex.chi3
  rw [MulChar.ringHomComp_apply]
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h | h | h <;> rw [h] <;> simp [h2]

/-- The triangle state's spectrum: the shell counts `r(n) = #{a + bω : a² − ab + b² = n}` of the lattice of the
jitterbug's norm (its equilateral triangles' lattice, `τ = ρ`) as a Dirichlet series `∑_{n ≥ 1} r(n) n^{−s}`. -/
noncomputable def triSpectrum (s : ℂ) : ℂ := LSeries (fun n => (Hex.r n : ℂ)) s

/-- For `Re s > 1` the triangle state's spectrum is `6 L(η₀) = 6 ζ(s) L(s, χ₋₃)`, by the hexagonal count `Hex.r_eq`.
On the `ℚ(√−3)` route: the ρ state's spectrum is the record's photon target. -/
theorem triSpectrum_eq {s : ℂ} (hs : 1 < s.re) : triSpectrum s = 6 * RH.PhotonSector.Leta0 s := by
  have hconv : ∀ {n : ℕ}, n ≠ 0 → (Hex.r n : ℂ) =
      ((6 : ℂ) • LSeries.convolution 1 (fun n : ℕ => RH.PhotonSector.chiNeg3 (n : ZMod 3))) n := by
    intro n hn
    rw [Pi.smul_apply, smul_eq_mul, LSeries.convolution_def]
    simp only [Pi.one_apply, one_mul]
    have hs := Nat.sum_divisorsAntidiagonal' (fun _ b => RH.PhotonSector.chiNeg3 (b : ZMod 3)) (n := n)
    rw [hs]
    have hc : ((Hex.r n : ℤ) : ℂ) = ((6 * ∑ d ∈ n.divisors, Hex.chi3 d : ℤ) : ℂ) := by
      rw [Hex.r_eq n (Nat.pos_of_ne_zero hn)]
    push_cast at hc
    rw [hc]
    congr 1
    exact Finset.sum_congr rfl fun d _ => (chiNeg3_natCast d).symm
  unfold triSpectrum
  rw [LSeries_congr hconv, LSeries_smul, LSeries_convolution' (LSeriesSummable_one_iff.mpr hs)
    (DirichletCharacter.LSeriesSummable_of_one_lt_re _ hs), LSeries_one_eq_riemannZeta hs,
    ← DirichletCharacter.LFunction_eq_LSeries _ hs]
  unfold RH.PhotonSector.Leta0
  ring

/-- `L(η₀)` does not vanish at `s = 1` (Mathlib's `ζ(1) ≠ 0` and `L(1, χ₋₃) ≠ 0`). -/
lemma Leta0_one_ne_zero : RH.PhotonSector.Leta0 1 ≠ 0 := by
  unfold RH.PhotonSector.Leta0
  exact mul_ne_zero riemannZeta_one_ne_zero
    (DirichletCharacter.LFunction_apply_one_ne_zero RH.PhotonSector.chiNeg3_ne_one)

/-- A continuation `F` of the triangle state's spectrum, differentiable on `Re s > 1/2` off `s = 1`, is `6 L(η₀)`
there (the identity theorem on three convex half-strips). -/
theorem triangle_continuation_eq (F : ℂ → ℂ)
    (hF : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ F s)
    (hFeq : ∀ s : ℂ, 1 < s.re → F s = triSpectrum s) :
    ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → F s = 6 * RH.PhotonSector.Leta0 s := by
  let G : ℂ → ℂ := fun s => 6 * RH.PhotonSector.Leta0 s
  have hG : ∀ s : ℂ, s ≠ 1 → DifferentiableAt ℂ G s := fun s hs =>
    (RH.PhotonSector.Leta0_differentiableAt hs).const_mul 6
  have hgt : ∀ s : ℂ, 1 < s.re → F s = G s := fun s hs => by rw [hFeq s hs, triSpectrum_eq hs]
  have hre1 : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : ∀ z : ℂ, 1 < z.re → F =ᶠ[𝓝 z] G := fun z hz =>
    Filter.eventuallyEq_of_mem (hre1.mem_nhds hz) fun w hw => hgt w hw
  have key : ∀ U : Set ℂ, IsOpen U → Convex ℝ U → (∀ s ∈ U, 1 / 2 < s.re ∧ s ≠ 1) →
      ∀ z₀ ∈ U, F =ᶠ[𝓝 z₀] G → Set.EqOn F G U := by
    intro U hU hc hsub z₀ hz₀ hfg
    have hFa : AnalyticOnNhd ℂ F U := DifferentiableOn.analyticOnNhd
      (fun s hs => (hF s (hsub s hs).1 (hsub s hs).2).differentiableWithinAt) hU
    have hGa : AnalyticOnNhd ℂ G U := DifferentiableOn.analyticOnNhd
      (fun s hs => (hG s (hsub s hs).2).differentiableWithinAt) hU
    exact hFa.eqOn_of_preconnected_of_eventuallyEq hGa hc.isPreconnected hz₀ hfg
  have hhalf : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  let A₁ : Set ℂ := {s | 1 / 2 < s.re} ∩ {s | 0 < s.im}
  let A₂ : Set ℂ := {s | 1 / 2 < s.re} ∩ {s | s.im < 0}
  let A₃ : Set ℂ := {s | 1 / 2 < s.re} ∩ {s | s.re < 1}
  have hA₁o : IsOpen A₁ := hhalf.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hA₂o : IsOpen A₂ := hhalf.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hA₃o : IsOpen A₃ := hhalf.inter (isOpen_lt Complex.continuous_re continuous_const)
  have ne1_im : ∀ s : ℂ, s.im ≠ 0 → s ≠ 1 := fun s h hs => h (by rw [hs]; simp)
  have h₁ : Set.EqOn F G A₁ := key A₁ hA₁o ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_gt _))
    (fun s hs => ⟨hs.1, ne1_im s (ne_of_gt hs.2)⟩) (2 + Complex.I) (by norm_num [A₁])
    (hev _ (by norm_num))
  have h₂ : Set.EqOn F G A₂ := key A₂ hA₂o ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _))
    (fun s hs => ⟨hs.1, ne1_im s (ne_of_lt hs.2)⟩) (2 - Complex.I) (by norm_num [A₂])
    (hev _ (by norm_num))
  have hz₃ : (3 / 4 + Complex.I : ℂ) ∈ A₁ := by norm_num [A₁]
  have h₃ : Set.EqOn F G A₃ := key A₃ hA₃o ((convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt _))
    (fun s hs => ⟨hs.1, fun h => by have := hs.2; rw [h] at this; simp at this⟩) (3 / 4 + Complex.I)
    (by norm_num [A₃]) (Filter.eventuallyEq_of_mem (hA₁o.mem_nhds hz₃) h₁)
  intro s hs h1
  by_cases hgt1 : 1 < s.re
  · exact hgt s hgt1
  · rcases lt_trichotomy s.im 0 with him | him | him
    · exact h₂ ⟨hs, him⟩
    · have hlt : s.re < 1 := by
        rcases lt_or_eq_of_le (not_lt.mp hgt1) with h | h
        · exact h
        · exact absurd (Complex.ext (by simpa using h) (by simpa using him)) h1
      exact h₃ ⟨hs, hlt⟩
    · exact h₁ ⟨hs, him⟩

/-- **The ρ door, as an equivalence.** The triangle state's spectrum has a continuation to `Re s > 1/2` (off `s = 1`)
with no zeros there exactly when `L(η₀) = ζ · L(·, χ₋₃)` has no zeros on `Re s > 1/2`. On the `ℚ(√−3)` route: the
right side is the input of the sealed `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero`. -/
theorem triangle_state_iff :
    (∃ F : ℂ → ℂ, (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ F s) ∧
        (∀ s : ℂ, 1 < s.re → F s = triSpectrum s) ∧ (∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → F s ≠ 0)) ↔
      ∀ s : ℂ, 1 / 2 < s.re → RH.PhotonSector.Leta0 s ≠ 0 := by
  constructor
  · rintro ⟨F, hF, hFeq, hF0⟩ s hs
    by_cases h1 : s = 1
    · rw [h1]; exact Leta0_one_ne_zero
    · have h0 := hF0 s hs h1
      rw [triangle_continuation_eq F hF hFeq s hs h1] at h0
      exact right_ne_zero_of_mul h0
  · intro h
    exact ⟨fun s => 6 * RH.PhotonSector.Leta0 s,
      fun s _ h1 => (RH.PhotonSector.Leta0_differentiableAt h1).const_mul 6,
      fun s hs => (triSpectrum_eq hs).symm,
      fun s hs _ => mul_ne_zero (by norm_num) (h s hs)⟩

/-- **The ρ door.** If the triangle state's spectrum continues to `Re s > 1/2` (off `s = 1`) with no zeros there, RH.
Through `triangle_state_iff` and the sealed `RH.EisChain.riemannHypothesis_of_Leta0_ne_zero` (the `ℚ(√−3)` route's
close onto `RH.riemann_hypothesis_of_zeta_ne_zero`); its open input is that continuation's zero-freeness. -/
theorem riemannHypothesis_of_triangle_state (F : ℂ → ℂ)
    (hF : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ F s)
    (hFeq : ∀ s : ℂ, 1 < s.re → F s = triSpectrum s)
    (hF0 : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → F s ≠ 0) : RiemannHypothesis :=
  RH.EisChain.riemannHypothesis_of_Leta0_ne_zero (triangle_state_iff.mp ⟨F, hF, hFeq, hF0⟩)

end RH.JitterbugStates

#print axioms RH.JitterbugStates.triangle_rigid
#print axioms RH.JitterbugStates.faceTwist_cub
#print axioms RH.JitterbugStates.faceTwist_golden_oct
#print axioms RH.JitterbugStates.int_states
#print axioms RH.JitterbugStates.config_mirror
#print axioms RH.JitterbugStates.ends_meet
#print axioms RH.JitterbugStates.area_atTop
#print axioms RH.JitterbugStates.hartnoll_wall
#print axioms RH.JitterbugStates.riemannHypothesis_of_cuboct_lines
#print axioms RH.JitterbugStates.cuboct_lines_iff
#print axioms RH.JitterbugStates.Hex.r_eq
#print axioms RH.JitterbugStates.triSpectrum_eq
#print axioms RH.JitterbugStates.triangle_state_iff
#print axioms RH.JitterbugStates.riemannHypothesis_of_triangle_state
