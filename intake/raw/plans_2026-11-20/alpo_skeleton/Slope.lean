import Core
import KerrFactor

/-!
# AlpoSkeleton.Slope — the slope engine below the per-unit inequality, reduced, on our objects and our Kerr holes

Fourth pass on the skeleton. Below `Core.unit_bound_on_windows` the outside tree proves the per-unit inequality
"inert-prime count `≤` main term `+` error" by `each_unit_bound_statement`
(`Formalism/SizeWindowBrackets/ChainSlopeWindows/LevelOfCongruence.lean:175`), real-number algebra on the eleven conjuncts
of `SizeData₂` (`Formalism/SizeWindowBrackets/SChain.lean:17`, fields in
`Formalism/RankGapBounds/MeanBoundSecondForm.lean`). Here:

* §1 `SlopeChain`: their engine with four links. `Losses` (the count is at most the gains plus a loss), `SlopesN` (the gains
  raise the kernel lattice's slope), `SlopeIneq` (Bost: the slope of the source of a nonzero map is at most the target's
  slope plus the map's height), `DIV` (the height against the main term; their `Count`, `EComp`, `Slopes` folded in).
  `SlopeChain.ask_le` is their `each_unit_bound_statement`.
* §2 At rank one over `ℤ` the slope inequality is the product formula, the record's
  `RH.StepanovM5.sum_mult_log_le_log_abs` (`slopeIneq_rank_one`, `SlopeChain.ofInt`).
* §3 `InertAuxM`: the rank-one slope chain at the inert-prime count of `Core`: a nonzero integer whose divisibility
  dominates `m · ask` and whose size is `m · main + E`. `InertAuxM.sub_le` and `unitBoundAt_of_inertAux` give Core's
  `UnitBoundAt` from it.
* §4 On windows: `InertAuxOnWindows`, the door `unitBoundOnWindows_of_inertAux`, and `windowBound_of_inertAux`,
  `everyCharacter_of_inertAux`, `riemannHypothesis_of_inertAux`. Node (`sorry`): `inert_aux_on_windows`.
* §5 The inert primes as Kerr holes (`RH.KerrFactor`, `RH.Bootstrap.Kerr`): `inert_pair_kerr`, `kap_inert_pow`,
  `kap_split_pow`.
-/

set_option autoImplicit false

namespace RH.AlpoSkeleton.Slope

open RH.AlpoSkeleton RH.AlpoSkeleton.Core

noncomputable section

/-! ## §1 The engine with four links -/

/-- **The slope chain at one unit.** `ask` the count, `gain` its gains at the inert places, `muN` the kernel lattice's
slope, `muM` the frame's, `fo` the frame offset, `height` the height of the auxiliary map, `muCC` the target's slope,
`main` the main term, `err` and `loss` the errors, with four inequalities between them. On the proof path it is the
mechanism that proves the per-unit inequality. -/
structure SlopeChain where
  ask : ℝ
  gain : ℝ
  loss : ℝ
  muN : ℝ
  muM : ℝ
  fo : ℝ
  height : ℝ
  muCC : ℝ
  main : ℝ
  err : ℝ
  /-- The count is at most the gains plus a loss. -/
  losses : ask - gain ≤ loss
  /-- The gains raise the slope of the kernel lattice. -/
  slopesN : muM + gain + fo ≤ muN
  /-- The slope inequality: the kernel's slope is at most the target's plus the map's height. -/
  slopeIneq : muN - height ≤ muCC
  /-- The height against the main term. -/
  div : muCC + height - fo ≤ muM + main + err

/-- **The count along a slope chain**: it is at most the main term plus the errors. On the proof path it is the
per-unit inequality's deduction. -/
theorem SlopeChain.ask_le (c : SlopeChain) : c.ask ≤ c.main + c.err + c.loss := by
  have h1 := c.losses
  have h2 := c.slopesN
  have h3 := c.slopeIneq
  have h4 := c.div
  linarith

/-! ## §2 Rank one over `ℤ`: the slope inequality is the product formula -/

/-- **The slope inequality at rank one over `ℤ`.** For a nonzero integer `Z` divisible by `p^{mult p}` at the primes of
`S`, the gains `Σ mult p · log p` are at most the height `log |Z|`. On the proof path it fills the slope link of a rank-one
chain. -/
theorem slopeIneq_rank_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (mult : ℕ → ℕ) {Z : ℤ} (hZ : Z ≠ 0)
    (h : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ Z) :
    ∑ p ∈ S, (mult p : ℝ) * Real.log p - Real.log |(Z : ℝ)| ≤ 0 := by
  have := RH.StepanovM5.sum_mult_log_le_log_abs hS mult hZ h
  linarith

/-- **A nonzero integer as a slope chain.** The gains are `Σ mult p · log p`, the kernel's slope is the gains, the height is
`log |Z|`, the frame and target slopes are `0`; the count condition is `Losses` with no loss and the size condition is
`DIV`. -/
def SlopeChain.ofInt {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (mult : ℕ → ℕ) {Z : ℤ} (hZ : Z ≠ 0)
    (h : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ Z) (ask main err : ℝ)
    (hc : ask ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p) (hs : Real.log |(Z : ℝ)| ≤ main + err) : SlopeChain where
  ask := ask
  gain := ∑ p ∈ S, (mult p : ℝ) * Real.log p
  loss := 0
  muN := ∑ p ∈ S, (mult p : ℝ) * Real.log p
  muM := 0
  fo := 0
  height := Real.log |(Z : ℝ)|
  muCC := 0
  main := main
  err := err
  losses := by linarith
  slopesN := by linarith
  slopeIneq := slopeIneq_rank_one hS mult hZ h
  div := by linarith

/-! ## §3 The inert auxiliary integer at Core's count -/

variable (Λ : Level)

/-- **An inert auxiliary integer at `x`, of multiplicity `m`.** A nonzero integer divisible by `p^{mult p}` for the primes of
`S`, whose divisibility dominates `m` times the inert-prime count `ask Λ ξ x 1` (weights `kap`: twice the level's class
weight at the odd powers of the inert primes, `kap_inert_pow`) and whose size is `m` times the main term plus `E`. On the
proof path it is the rank-one slope chain that gives Core's per-unit inequality. -/
structure InertAuxM (ξ : PChar) (x : ℝ) (m : ℕ) (E : ℝ) where
  S : Finset ℕ
  prime : ∀ p ∈ S, p.Prime
  mult : ℕ → ℕ
  Z : ℤ
  ne_zero : Z ≠ 0
  dvd : ∀ p ∈ S, ((p ^ mult p : ℕ) : ℤ) ∣ Z
  count : (m : ℝ) * ask Λ ξ x 1 ≤ ∑ p ∈ S, (mult p : ℝ) * Real.log p
  size : Real.log |(Z : ℝ)| ≤ m * main Λ ξ x 1 + E

/-- The inert auxiliary integer's slope chain. -/
def InertAuxM.slopeChain {ξ : PChar} {x : ℝ} {m : ℕ} {E : ℝ} (A : InertAuxM Λ ξ x m E) : SlopeChain :=
  SlopeChain.ofInt A.prime A.mult A.ne_zero A.dvd _ _ _ A.count A.size

/-- **The balance from an inert auxiliary integer**: `Gm x − Tw x ≤ E/m`, by the slope chain and `ask − main = Gm − Tw`
at unit weight. On the proof path it turns the integer into a bound on the level's `Gm` less the host's characters. -/
theorem InertAuxM.sub_le {ξ : PChar} {x E : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : 0 < m) (A : InertAuxM Λ ξ x m E) :
    Λ.Gm x - Tw Λ ξ x ≤ E / m := by
  have h : (m : ℝ) * ask Λ ξ x 1 ≤ m * main Λ ξ x 1 + E + 0 := (A.slopeChain Λ).ask_le
  have hb := ask_sub_main Λ ξ (w := 1) (y := x) one_pos hx
  simp only [one_mul] at hb
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ hmR, ← hb]
  have e : (ask Λ ξ x 1 - main Λ ξ x 1) * m = m * ask Λ ξ x 1 - m * main Λ ξ x 1 := by ring
  rw [e]
  linarith

/-- **The per-unit inequality from an inert auxiliary integer** with excess `2 m x^{1/2+Cε}` and `m` in the multiplicity
window. On the proof path it fills `UnitBoundAt` at `x`. -/
theorem unitBoundAt_of_inertAux (ξ : PChar) {C ε x : ℝ} (m : ℕ) (hm : MultWindow ε x m) (hC : 0 ≤ C) (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (hx : 3 ≤ x) (hbig : 26 ≤ x ^ (3 * ε / 8))
    (A : InertAuxM Λ ξ x m (2 * m * x ^ ((1 : ℝ) / 2 + C * ε))) : UnitBoundAt Λ ξ C ε x := by
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hmR : (1 : ℝ) ≤ m := (Real.one_le_rpow hx1 (by linarith)).trans hm.1
  have hm0 : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
  refine unitBoundAt_of_le Λ ξ m hm hC hε hε2 hx hbig ?_
  have h := InertAuxM.sub_le Λ (by linarith) hm0 A
  have e : 2 * (m : ℝ) * x ^ ((1 : ℝ) / 2 + C * ε) / m = 2 * x ^ ((1 : ℝ) / 2 + C * ε) := by
    field_simp
  rwa [e] at h

/-! ## §4 On windows -/

/-- Inert auxiliary integers on windows at `ψ`: for small `ε`, windows `[Y, Y^{3/2}]` beyond every point on which, at every
real host good on the window, each `x` has a multiplicity `m` in the window `[x^{1/2−ε}, x^{1/2+ε/2}]` and an inert
auxiliary integer of excess `2 m x^{1/2+Cε}`. -/
def InertAuxOnWindows (ψ : PChar) : Prop :=
  ∃ C ε₁ : ℝ, 0 ≤ C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ε < ε₁ → ∀ y : ℝ, ∃ Y : ℝ, y ≤ Y ∧
    ∀ ξ : PChar, ξ.IsReal → (∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) → HostAt (Level.cyc ψ) ξ ε x) →
      ∀ x : ℝ, Y ≤ x → x ≤ Y ^ ((3 : ℝ) / 2) →
        ∃ m : ℕ, MultWindow ε x m ∧ Nonempty (InertAuxM (Level.cyc ψ) ξ x m (2 * m * x ^ ((1 : ℝ) / 2 + C * ε)))

/-- **Door: the per-unit inequality on windows from inert auxiliary integers on windows.** -/
theorem unitBoundOnWindows_of_inertAux (ψ : PChar) (h : InertAuxOnWindows ψ) : UnitBoundOnWindows ψ := by
  obtain ⟨C, ε₁, hC, hε₁, hε₁2, h⟩ := h
  refine ⟨C, ε₁, hε₁, fun ε hε hεl y => ?_⟩
  have hε8 : 0 < 3 * ε / 8 := by positivity
  obtain ⟨y0, hy0⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hε8).eventually_ge_atTop (26 : ℝ))
  obtain ⟨Y, hyY, hY⟩ := h ε hε hεl (max y (max y0 3))
  refine ⟨Y, (le_max_left _ _).trans hyY, fun ξ hξ hH x h1 h2 => ?_⟩
  obtain ⟨m, hm, ⟨A⟩⟩ := hY ξ hξ hH x h1 h2
  have hYx : max y (max y0 3) ≤ x := hyY.trans h1
  have hx3 : 3 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hYx
  have hx0 : y0 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hYx
  exact unitBoundAt_of_inertAux (Level.cyc ψ) ξ m hm hC hε (by linarith) hx3 (hy0 x hx0) A

/-- **Door: the bound on windows from the hosts and inert auxiliary integers.** -/
theorem windowBound_of_inertAux (hH : ∀ ψ, HostOnWindows ψ) (hI : ∀ ψ, InertAuxOnWindows ψ) : WindowBound :=
  windowBound_of_nodes hH fun ψ => unitBoundOnWindows_of_inertAux ψ (hI ψ)

/-- **Door: `EveryCharacter` (the GRH root's statement) from the hosts and inert auxiliary integers**, through the
windowed Landau step `formB_strip_cyc` and `imprimitive`. -/
theorem everyCharacter_of_inertAux (hH : ∀ ψ, HostOnWindows ψ) (hI : ∀ ψ, InertAuxOnWindows ψ) :
    RH.AlpoClose.EveryCharacter :=
  imprimitive (zeroFreeAll_of_windows formB_strip_cyc (windowBound_of_inertAux hH hI))

/-- **Door: RH from the hosts and inert auxiliary integers.** -/
theorem riemannHypothesis_of_inertAux (hH : ∀ ψ, HostOnWindows ψ) (hI : ∀ ψ, InertAuxOnWindows ψ) :
    RiemannHypothesis :=
  RH.AlpoClose.riemannHypothesis_of_everyCharacter (everyCharacter_of_inertAux hH hI)

/-- **Node: inert auxiliary integers on windows.** For every primitive `ψ`, on windows and at every real host good on
the window, a nonzero integer whose divisibility at the primes dominates `m` times the inert-prime count of `ψ`'s cyclic
level and whose size is `m` times the main term plus `2 m x^{1/2+Cε}`, with `m` in `[x^{1/2−ε}, x^{1/2+ε/2}]`. On the proof
path it is the construction the slope layer's doors apply. -/
theorem inert_aux_on_windows (ψ : PChar) : InertAuxOnWindows ψ := sorry

/-- **N4 through the slope layer**: `host_on_windows`, `inert_aux_on_windows`. -/
theorem windowBound_slope : WindowBound := windowBound_of_inertAux host_on_windows inert_aux_on_windows

/-- **N0 through the slope layer**: `host_on_windows`, `inert_aux_on_windows`. -/
theorem riemannHypothesis_slope : RiemannHypothesis :=
  riemannHypothesis_of_inertAux host_on_windows inert_aux_on_windows

/-! ## §5 The inert primes as Kerr holes -/

/-- **An inert prime's two Kerr holes are the hole of `p²` at the doubled angle.** For `p > 0` and `|u| = 1`, the prograde
factor `1 − u/√p` and the retrograde factor `1 + u/√p` (the host's value `ξ(p) = −1` reverses the spin) multiply to
the Euler factor of `p²` at `u²`: `|1 − u/√p|² |1 + u/√p|² = (4/p²)(M(p²) − a(p²) Re u²)` with `M(q) = (q + 1)/4`,
`a(q) = √q/2`, the Kerr denominator at `p²`. On the proof path it is the Kerr reading of an inert prime: the host's
local factor carries it only through `p²`, and the count `ask` carries the odd powers (`kap_inert_pow`). -/
theorem inert_pair_kerr {p : ℝ} (hp : 0 < p) (u : ℂ) (hu : ‖u‖ = 1) :
    Complex.normSq (1 - u / (Real.sqrt p : ℂ)) * Complex.normSq (1 - (-u) / (Real.sqrt p : ℂ))
      = 4 / p ^ 2 * ((p ^ 2 + 1) / 4 - Real.sqrt (p ^ 2) / 2 * (u ^ 2).re) := by
  have hu2 : ‖u ^ 2‖ = 1 := by rw [norm_pow, hu, one_pow]
  have hk := RH.KerrFactor.euler_factor_normSq (p := p ^ 2) (by positivity) (u ^ 2) hu2
  rw [← hk, ← Complex.normSq_mul]
  congr 1
  have hs : Real.sqrt (p ^ 2) = p := Real.sqrt_sq hp.le
  have hsp : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp.le]
  have hs0 : (Real.sqrt p : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hp).ne'
  rw [hs, ← hsp]
  field_simp
  ring

/-- **The count's weight at the powers of an inert prime.** For a real host with `ξ(p) = −1`,
`kap(p^i) = (1 − (−1)^i)` times the level's class weight: twice it at the odd powers, `0` at the even ones. On the proof
path it says which prime powers the inert auxiliary integer must carry. -/
theorem kap_inert_pow (ξ : PChar) (hξ : ξ.IsReal) {p : ℕ} (hp : ξ.val p = -1) (i : ℕ) :
    kap Λ ξ (p ^ i) = (1 - (-1 : ℝ) ^ i) * (1 + ∑ φ ∈ Λ.Nt, Λ.wt φ * (φ.val (p ^ i)).re) := by
  rw [kap_eq_inert Λ ξ hξ]
  congr 1
  have e : ξ.val (p ^ i) = (ξ.val p) ^ i := by
    unfold PChar.val
    rw [Nat.cast_pow, map_pow]
  rw [e, hp]
  congr 1
  rw [show ((-1 : ℂ) ^ i) = (((-1 : ℝ) ^ i : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]

/-- **The count's weight at a split prime is `0`.** For a real host with `ξ(p) = 1`, `kap(p^i) = 0`: the prograde holes
are not counted. -/
theorem kap_split_pow (ξ : PChar) (hξ : ξ.IsReal) {p : ℕ} (hp : ξ.val p = 1) (i : ℕ) : kap Λ ξ (p ^ i) = 0 := by
  rw [kap_eq_inert Λ ξ hξ]
  have e : ξ.val (p ^ i) = (ξ.val p) ^ i := by
    unfold PChar.val
    rw [Nat.cast_pow, map_pow]
  rw [e, hp, one_pow, Complex.one_re, sub_self, zero_mul]

end

end RH.AlpoSkeleton.Slope

#print axioms RH.AlpoSkeleton.Slope.SlopeChain.ask_le
#print axioms RH.AlpoSkeleton.Slope.slopeIneq_rank_one
#print axioms RH.AlpoSkeleton.Slope.InertAuxM.sub_le
#print axioms RH.AlpoSkeleton.Slope.unitBoundAt_of_inertAux
#print axioms RH.AlpoSkeleton.Slope.unitBoundOnWindows_of_inertAux
#print axioms RH.AlpoSkeleton.Slope.windowBound_of_inertAux
#print axioms RH.AlpoSkeleton.Slope.everyCharacter_of_inertAux
#print axioms RH.AlpoSkeleton.Slope.riemannHypothesis_of_inertAux
#print axioms RH.AlpoSkeleton.Slope.windowBound_slope
#print axioms RH.AlpoSkeleton.Slope.riemannHypothesis_slope
#print axioms RH.AlpoSkeleton.Slope.inert_pair_kerr
#print axioms RH.AlpoSkeleton.Slope.kap_inert_pow
#print axioms RH.AlpoSkeleton.Slope.kap_split_pow
