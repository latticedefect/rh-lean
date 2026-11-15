import TransferTail

/-!
V307 KernelDilation (source candidate; structural identity only).

No estimate is claimed and no RH node moves. Over the pinned V282 kernel
`kW x w a = (Σ_{n ∈ blk} n^{-1/2} - √a Σ_{n ∈ blk} 1/n) / a` and the V298 projection
`ktilde x w n = kW x w n - b x w (log n - logMean x w)`, this file records the exact
child-kernel dilation identity of `CODEX_RESULT_P3C.md`:

`ktilde x w (s n) = c · ktilde (x/s) w n + rho / n + etaCoeff · log n + kappa`

with `c = H / (√s H_y)`, `rho = A / s - c A_y`, `etaCoeff = c b_y - b`,
`kappa = b (mu - log s) - c b_y mu_y`, where `A, H, mu, b` are the parent half-mass,
inverse mass, log mean and projection coefficient and `A_y, H_y, mu_y, b_y` the child
ones at `y = x / s`. The only hypotheses are `0 < x`, `0 < s`, `0 < n` and a nonempty
child block (which gives `0 < H_y`); no `256 ≤ x / s`, no nonzero variance.
The sharp cutoff is untouched: the identity is pointwise in `n`.
-/

noncomputable section
open Finset

namespace DesertTargetAudit.V307

/-- Parent half-mass `A = Σ_{n ∈ blk} n^{-1/2}`, exactly the first sum in `V282.kW`. -/
def halfMass (x w : ℝ) : ℝ := ∑ n ∈ V282.blk x w, (n : ℝ) ^ (-(1 / 2 : ℝ))

/-- Inverse mass `H = Σ_{n ∈ blk} 1 / n`, exactly the second sum in `V282.kW`. -/
def invMass (x w : ℝ) : ℝ := ∑ n ∈ V282.blk x w, (1 : ℝ) / n

/-- `c_s = H / (√s H_y)`. -/
def c (x w : ℝ) (s : ℕ) : ℝ := invMass x w / (Real.sqrt s * invMass (x / s) w)

/-- `rho_s = A / s - c_s A_y`. -/
def rho (x w : ℝ) (s : ℕ) : ℝ := halfMass x w / s - c x w s * halfMass (x / s) w

/-- `eta_s = c_s b_y - b` (named `etaCoeff` to avoid the arithmetic `eta` of
`ParityDifference`). -/
def etaCoeff (x w : ℝ) (s : ℕ) : ℝ := c x w s * V298.b (x / s) w - V298.b x w

/-- `kappa_s = b (mu - log s) - c_s b_y mu_y`. -/
def kappa (x w : ℝ) (s : ℕ) : ℝ :=
  V298.b x w * (V298.logMean x w - Real.log s) -
    c x w s * V298.b (x / s) w * V298.logMean (x / s) w

theorem kW_eq_mass (x w : ℝ) (a : ℕ) :
    V282.kW x w a = (halfMass x w - Real.sqrt a * invMass x w) / a := rfl

theorem ktilde_eq (x w : ℝ) (n : ℕ) :
    V298.ktilde x w n = V282.kW x w n - V298.b x w * (Real.log n - V298.logMean x w) := rfl

/-- A nonempty block at a positive height has positive inverse mass. -/
theorem invMass_pos {y w : ℝ} (hy : 0 < y) (hJ : (V282.blk y w).Nonempty) :
    0 < invMass y w := by
  unfold invMass
  apply Finset.sum_pos _ hJ
  intro n hn
  have hn0 := V282.pos_of_mem_blk hy hn
  positivity

/-- The underlying field identity with `s = t²`, `n = u²`, `t = √s`, `u = √n`. -/
theorem dilation_algebra (A H Ay Hy mu muy b by_ s n t u Ls Ln : ℝ)
    (hts : t * t = s) (hun : u * u = n) (ht : t ≠ 0) (hu : u ≠ 0) (hHy : Hy ≠ 0) :
    (A - t * u * H) / (s * n) - b * (Ls + Ln - mu) =
      H / (t * Hy) * ((Ay - u * Hy) / n - by_ * (Ln - muy)) +
        (A / s - H / (t * Hy) * Ay) / n + (H / (t * Hy) * by_ - b) * Ln +
        (b * (mu - Ls) - H / (t * Hy) * by_ * muy) := by
  subst hts hun
  field_simp
  ring

/-- Exact child-kernel dilation identity (P3'-C), for all `s, n > 0` and any nonempty
child block; the kernel is evaluated pointwise, so no membership of `s * n` in the parent
block is required. No estimate is involved. -/
theorem ktilde_mul {x w : ℝ} {s n : ℕ} (hx : 0 < x) (hs : 0 < s) (hn : 0 < n)
    (hJ : (V282.blk (x / s) w).Nonempty) :
    V298.ktilde x w (s * n) =
      c x w s * V298.ktilde (x / s) w n + rho x w s / n +
        etaCoeff x w s * Real.log n + kappa x w s := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hHy : 0 < invMass (x / s) w := invMass_pos (div_pos hx hs0) hJ
  rw [ktilde_eq, ktilde_eq, kW_eq_mass, kW_eq_mass, c, rho, etaCoeff, kappa]
  push_cast
  rw [Real.sqrt_mul hs0.le, Real.log_mul hs0.ne' hn0.ne']
  exact dilation_algebra (halfMass x w) (invMass x w) (halfMass (x / s) w) (invMass (x / s) w)
    (V298.logMean x w) (V298.logMean (x / s) w) (V298.b x w) (V298.b (x / s) w) s n
    (Real.sqrt s) (Real.sqrt n) (Real.log s) (Real.log n)
    (Real.mul_self_sqrt hs0.le) (Real.mul_self_sqrt hn0.le)
    (Real.sqrt_ne_zero'.mpr hs0) (Real.sqrt_ne_zero'.mpr hn0) hHy.ne'

end DesertTargetAudit.V307
