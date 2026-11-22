import TopKerr
import RH_DeepEquiv
import RungsTouch

/-!
# The outside tree's `GL_d` on the dimension ladder

On the ladder of a prime `g` (its Kerr hole, horizons `g/2` and `½`) the photon at `i` touches has energy `gⁱ + 1` and
momentum `gⁱ − 1`, on the mass shell `E² − P² = 4gⁱ` (`mass_shell`). Its rapidity is `i · touch (g + 1)` (`energy_touch`,
`momentum_touch`), and `i` touches is the rung `D = 2i + 2`, whose horizons are `i + ½` and `½` (`rung_of_touches`).

The outside tree's construction uses Green's classification of the cuspidal characters of `GL_d(𝔽_g)`. Their degree is the
product of the photon's momenta on the rungs `4, 6, …, 2d` (`green_degree_ladder`). The top factor is the rung `D = 2d`
(`green_top_rung`). `GL₁` sits on the bottom rung `D = 2`, where the touch is `0` and the photon is at rest (`gl_one_rest`). That
is the rung of deep RH for the Dirichlet characters (`gl_one_deepRH`).

The flip `g ↦ −g` keeps the momenta of the even rungs and turns those of the odd rungs into minus the energies (`flip_odd`,
`flip_even`). On the whole ladder it carries the momentum product to the alternating product `Π (gⁱ − (−1)ⁱ)`
(`flip_ladder`). The rest rung `i = 0` is even, so the flip leaves it fixed.
-/

set_option autoImplicit false

namespace RH.GreenLadder

open RH.TouchStep

/-- The photon's energy at `i` touches on the ladder of `g`: `gⁱ + 1`. -/
def energy (g : ℝ) (i : ℕ) : ℝ := g ^ i + 1

/-- The photon's momentum at `i` touches on the ladder of `g`: `gⁱ − 1`. -/
def momentum (g : ℝ) (i : ℕ) : ℝ := g ^ i - 1

/-- **The mass shell**: `E² − P² = 4gⁱ`, the invariant mass `2√(gⁱ)` at every rung. -/
theorem mass_shell (g : ℝ) (i : ℕ) : energy g i ^ 2 - momentum g i ^ 2 = 4 * g ^ i := by
  unfold energy momentum; ring

theorem two_sqrt_pow_cosh {x : ℝ} (hx : 0 < x) (n : ℕ) :
    2 * Real.sqrt x ^ n * Real.cosh (n * (Real.log x / 2)) = x ^ n + 1 := by
  have hs : Real.exp (Real.log x / 2) = Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
    congr 1
    ring
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_nat_mul, hs]
  have hs0 : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hn : (0 : ℝ) < Real.sqrt x ^ n := pow_pos hs0 n
  have hxn : x ^ n = (Real.sqrt x ^ 2) ^ n := by rw [hsq]
  rw [hxn]
  field_simp
  ring

/-- **The energy is the photon's `cosh` at `i` touches**: `gⁱ + 1 = 2√gⁱ cosh(i · touch (g + 1))` for `g > 1`. -/
theorem energy_touch {g : ℝ} (hg : 1 < g) (i : ℕ) :
    energy g i = 2 * Real.sqrt g ^ i * Real.cosh (i * touch (g + 1)) := by
  rw [touch_eq (by linarith), add_sub_cancel_right, two_sqrt_pow_cosh (by linarith) i]; rfl

/-- **The momentum is the photon's `sinh` at `i` touches**: `gⁱ − 1 = 2√gⁱ sinh(i · touch (g + 1))` for `g > 1`. -/
theorem momentum_touch {g : ℝ} (hg : 1 < g) (i : ℕ) :
    momentum g i = 2 * Real.sqrt g ^ i * Real.sinh (i * touch (g + 1)) := by
  rw [touch_eq (by linarith), add_sub_cancel_right, RH.AlpoTopKerr.two_sqrt_pow_sinh (by linarith) i]; rfl

/-- **`i` touches is the rung `D = 2i + 2`**: its hole (`M = (2i + 2)/4`, `a = √(2i + 1)/2`) has horizons `i + ½` and `½`, a
gap of `i`, for `i ≥ 1`. -/
theorem rung_of_touches (i : ℕ) (hi : 1 ≤ i) :
    RH.KerrComplexTime.rp ((((2 * i + 1 : ℕ) : ℝ) + 1) / 4) (Real.sqrt ((2 * i + 1 : ℕ) : ℝ) / 2) = i + 1 / 2 ∧
      RH.KerrComplexTime.rm ((((2 * i + 1 : ℕ) : ℝ) + 1) / 4) (Real.sqrt ((2 * i + 1 : ℕ) : ℝ) / 2) = 1 / 2 := by
  have hp : (1 : ℝ) < ((2 * i + 1 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast hi
    push_cast; linarith
  obtain ⟨h1, h2⟩ := RH.Bootstrap.Kerr.rung_horizons hp
  refine ⟨?_, h2⟩
  rw [h1]; push_cast; ring

/-- **Green's degrees are the photon's momenta up the ladder**: for a prime `g` and `d ≥ 1`, the cuspidal characters of
`GL_d(𝔽_g)` (Green's classification, from the outside tree) have degree `Π_{1 ≤ i < d} (gⁱ − 1)`, the product of the photon's
momenta on the rungs `4, 6, …, 2d`. On the proof path: the outside construction's `GL_d` read as the ladder up to rung `2d`. -/
theorem green_degree_ladder (g : ℕ) [hg : Fact g.Prime] (L : GlobalTheory.GLq.LabelDatum g) (d : ℕ) (hd : 0 < d) :
    ∃ τ : Polynomial (ZMod g) → GlobalTheory.GLq.Gn g d → ℂ,
      (∀ P, GlobalTheory.GLq.IsPrimeLab d P → GlobalTheory.GLq.IsCuspOf L P (τ P) ∧
        τ P 1 = ∏ i ∈ Finset.Ico 1 d, ((momentum g i : ℝ) : ℂ)) ∧
      (∀ P P', GlobalTheory.GLq.IsPrimeLab d P → GlobalTheory.GLq.IsPrimeLab d P' → τ P = τ P' → P = P') ∧
      ∀ χ : GlobalTheory.GLq.Gn g d → ℂ, GlobalTheory.GLq.IsCusp χ → ∃ P, GlobalTheory.GLq.IsPrimeLab d P ∧ χ = τ P := by
  obtain ⟨τ, h1, h2, h3⟩ := RH.AlpoTopKerr.green_degree_touch g L d hd
  refine ⟨τ, fun P hP => ⟨(h1 P hP).1, ?_⟩, h2, h3⟩
  rw [(h1 P hP).2]
  have hg1 : (1 : ℝ) < g := by exact_mod_cast hg.out.one_lt
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [momentum_touch hg1 i]

/-- **The top factor of `GL_d` is the rung `2d`**: for `d ≥ 2` it is the photon's momentum at `d − 1` touches, and `d − 1`
touches is the rung whose horizons are `d − ½` and `½`. -/
theorem green_top_rung {g : ℝ} (hg : 1 < g) (d : ℕ) (hd : 2 ≤ d) :
    momentum g (d - 1) = 2 * Real.sqrt g ^ (d - 1) * Real.sinh ((d - 1 : ℕ) * touch (g + 1)) ∧
      RH.KerrComplexTime.rp ((((2 * (d - 1) + 1 : ℕ) : ℝ) + 1) / 4) (Real.sqrt ((2 * (d - 1) + 1 : ℕ) : ℝ) / 2) =
        (d - 1 : ℕ) + 1 / 2 :=
  ⟨momentum_touch hg (d - 1), (rung_of_touches (d - 1) (by omega)).1⟩

/-- **`GL₁` is the rest rung**: at `0` touches the photon has momentum `0` and energy `2`, its whole mass, and the bottom rung
`D = 2` has touch `0` (its horizons meet). -/
theorem gl_one_rest (g : ℝ) : momentum g 0 = 0 ∧ energy g 0 = 2 ∧ touch 2 = 0 := by
  refine ⟨by simp [momentum], by norm_num [energy], RH.RungsTouch.touch_two⟩

/-- **The rest rung is deep RH's**: `GL₁` sits at the rest rung, and under `EveryCharacter` deep RH for the Dirichlet
characters there (the sharp Euler product at every non-zero point of the line) is `DeepRHPrimitive`. -/
theorem gl_one_deepRH (h : RH.AlpoClose.EveryCharacter) (g : ℝ) :
    (momentum g 0 = 0 ∧ touch 2 = 0) ∧
      ((∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ t : ℝ,
        DirichletCharacter.LFunction χ (RH.ZeroDist.sPt t) ≠ 0 → RH.DeepEquiv.SharpEuler χ t) ↔
        RH.DeepEquiv.DeepRHPrimitive) :=
  ⟨⟨(gl_one_rest g).1, (gl_one_rest g).2.2⟩, RH.DeepEquiv.deepRH_iff h⟩

/-- **The flip on an odd rung**: `momentum (−g) i = −energy g i` for odd `i`. -/
theorem flip_odd (g : ℝ) {i : ℕ} (hi : Odd i) : momentum (-g) i = -energy g i := by
  unfold momentum energy; rw [hi.neg_pow]; ring

/-- **The flip on an even rung**: `momentum (−g) i = momentum g i` for even `i`. -/
theorem flip_even (g : ℝ) {i : ℕ} (hi : Even i) : momentum (-g) i = momentum g i := by
  unfold momentum; rw [hi.neg_pow]

/-- **The flip on the whole ladder**: `Π_{1 ≤ i ≤ d} (gⁱ − (−1)ⁱ) = Π_{1 ≤ i ≤ d} (−1)ⁱ (momentum (−g) i)`: the momentum
product of the flipped ladder, up to signs, alternates the energies (odd rungs) and the momenta (even rungs). -/
theorem flip_ladder (g : ℝ) (d : ℕ) :
    ∏ i ∈ Finset.Icc 1 d, (g ^ i - (-1) ^ i) = ∏ i ∈ Finset.Icc 1 d, ((-1) ^ i * momentum (-g) i) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold momentum
  rcases Nat.even_or_odd i with he | ho
  · rw [he.neg_one_pow, he.neg_pow]; ring
  · rw [ho.neg_one_pow, ho.neg_pow]; ring

end RH.GreenLadder
