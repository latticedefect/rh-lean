import Skeleton

/-!
# ProfileZ: the distance-profile door, its twisted form at every cyclic level, and the Möbius identity that makes it exact

Tom, 2026-11-21: "you're missing something on the plaquette", "try all 3 they might be the same things to be honest",
"yes we have twist and mobius everyhwere already in the lean wire it up".

Every product of integer differences is `Z = Π_{d ≤ D} d^{R d}` for a distance profile `R`, and only `R` matters.
`size R D = Σ_{d ≤ D} R d · log d` is `log Z`, and `Dq R D q = Σ_{d ≤ D, q ∣ d} R d` is the profile's mass on the multiples
of `q`; `size_eq`: `size R D = Σ_{q ≤ D} Λ q · Dq R D q` (from `Σ_{q ∣ d} Λ q = log d`).

* `count_le_size`: for any weight `c`, if `m c(q) (x/q − 1)⁺ ≤ Dq R D q` for every `2 ≤ q ≤ D` (no knowledge of the
  primes), then `m · SC c x ≤ size R D`, where `SC c x = Σ_{n ≤ x} Λ(n) c(n)(x/n − 1)` (`RH.FamilyDoor.SC`). With `c = 1` it
  bounds `Sz`, so `Gz` (`gz_le_of_profile`); with the cyclic level's weight `levelWeight ψ` (the twists by the characters of
  the level, `RH.FamilyDoor.cfam`) it bounds the level count.
* `levelAuxM_of_profile`: a natural-number profile with those inequalities at the level's weight is an auxiliary integer
  (`Z = Π d^{R d}`, `mult = Z.factorization`); `windowBound_of_profiles`, `everyCharacter_of_profiles`,
  `riemannHypothesis_of_profiles`: profiles on windows at excess `m x^{1/2+ε}` give the bound on windows, `EveryCharacter`
  (the GRH root's statement) and RH.
* `sz_eq_sum_moebius`: `Sz x = Σ_{j ≤ x} μ(j) · Sl(x/j)` with `Sl y = Σ_{d ≤ y} log d · (y/d − 1)` (from `Λ = log * μ`): the
  Möbius profile meets the door with equality, so the door loses nothing, and the bound it needs is a one-sided bound on
  this smoothed Möbius sum.

Node (`sorry`): `profile_on_windows`.
-/

set_option autoImplicit false

namespace RH.ProfileZ

open RH.GzDoor RH.AlpoSkeleton Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

/-- The profile's mass on the multiples of `q` up to `D`. -/
noncomputable def Dq (R : ℕ → ℝ) (D q : ℕ) : ℝ := ∑ d ∈ (Icc 1 D).filter (q ∣ ·), R d

/-- `log Z` for `Z = Π_{d ≤ D} d^{R d}`. -/
noncomputable def size (R : ℕ → ℝ) (D : ℕ) : ℝ := ∑ d ∈ Icc 1 D, R d * Real.log d

/-- **The size is the von Mangoldt sum of the masses on multiples.** `Σ_{d ≤ D} R d log d = Σ_{q ≤ D} Λ q · Dq R D q`. On the
proof path it is the identity that turns per-modulus inequalities into a bound on the prime count. -/
theorem size_eq (R : ℕ → ℝ) (D : ℕ) : size R D = ∑ q ∈ Icc 1 D, (Λ q : ℝ) * Dq R D q := by
  unfold size Dq
  have h1 : ∀ d ∈ Icc 1 D, R d * Real.log d = ∑ q ∈ d.divisors, (Λ q : ℝ) * R d := by
    intro d _
    rw [← vonMangoldt_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  rw [Finset.sum_congr rfl h1]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_comm' ?_
  intro d q
  simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd1, hdD⟩, hqd, hd0⟩
    have hq0 : 0 < q := Nat.pos_of_dvd_of_pos hqd (by omega)
    exact ⟨⟨⟨hd1, hdD⟩, hqd⟩, ⟨hq0, (Nat.le_of_dvd (by omega) hqd).trans hdD⟩⟩
  · rintro ⟨⟨⟨hd1, hdD⟩, hqd⟩, _⟩
    exact ⟨⟨hd1, hdD⟩, hqd, by omega⟩

/-- **The weighted door.** For any weight `c`, if `m · c(q) · (x/q − 1)⁺ ≤ Dq R D q` for every `2 ≤ q ≤ D` and `x ≤ D`, then
`m · SC c x ≤ size R D`. On the proof path it is the auxiliary bound with no knowledge of the primes, for `ζ` (`c = 1`) and
for the twisted counts of every level (`c = levelWeight ψ`). -/
theorem count_le_size (R : ℕ → ℝ) (D : ℕ) (c : ℕ → ℝ) {x m : ℝ} (hx : 0 ≤ x) (hxD : x ≤ D)
    (h : ∀ q ∈ Icc 2 D, m * c q * max (x / q - 1) 0 ≤ Dq R D q) :
    m * RH.FamilyDoor.SC c x ≤ size R D := by
  rw [size_eq]
  unfold RH.FamilyDoor.SC
  rw [Finset.mul_sum]
  have hfl : ⌊x⌋₊ ≤ D := Nat.floor_le_of_le hxD
  have hsub : Icc 1 ⌊x⌋₊ ⊆ Icc 1 D := Finset.Icc_subset_Icc le_rfl hfl
  have hterm : ∀ n ∈ Icc 1 ⌊x⌋₊, m * ((Λ n : ℝ) * c n * (x / n - 1)) ≤ (Λ n : ℝ) * Dq R D n := by
    intro n hn
    obtain ⟨hn1, hnx⟩ := Finset.mem_Icc.1 hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n = 1 := by omega
      subst this; simp
    · have hnD : n ∈ Icc 2 D := Finset.mem_Icc.2 ⟨h2, hnx.trans hfl⟩
      have hnR : (n : ℝ) ≤ x := (Nat.cast_le.2 hnx).trans (Nat.floor_le hx)
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hge : 0 ≤ x / n - 1 := by rw [sub_nonneg, le_div_iff₀ hn0]; linarith
      have hmax : max (x / n - 1) 0 = x / n - 1 := max_eq_left hge
      have := h n hnD
      rw [hmax] at this
      have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
      nlinarith
  have hnonneg : ∀ n ∈ Icc 1 D, n ∉ Icc 1 ⌊x⌋₊ → 0 ≤ (Λ n : ℝ) * Dq R D n := by
    intro n hn hnot
    obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.1 hn
    have hxn : ⌊x⌋₊ < n := by
      by_contra hc; exact hnot (Finset.mem_Icc.2 ⟨hn1, by omega⟩)
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have : n = 1 := by omega
      subst this; simp
    · have hlt : x < n := Nat.lt_of_floor_lt hxn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hle : x / n - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hn0]; linarith
      have := h n (Finset.mem_Icc.2 ⟨h2, hnD⟩)
      rw [max_eq_right hle, mul_zero] at this
      exact mul_nonneg vonMangoldt_nonneg this
  calc ∑ n ∈ Icc 1 ⌊x⌋₊, m * ((Λ n : ℝ) * c n * (x / n - 1))
      ≤ ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℝ) * Dq R D n := Finset.sum_le_sum hterm
    _ ≤ ∑ n ∈ Icc 1 D, (Λ n : ℝ) * Dq R D n := Finset.sum_le_sum_of_subset_of_nonneg hsub hnonneg

/-- `SC` at the weight `1` is `Sz`. -/
theorem SC_one (x : ℝ) : RH.FamilyDoor.SC (fun _ => (1 : ℝ)) x = Sz x := by
  unfold RH.FamilyDoor.SC Sz; simp

/-- **The door at `ζ`.** A profile with `m (x/q − 1)⁺ ≤ Dq R D q` for every `2 ≤ q ≤ D` gives
`Gz x ≤ size R D / m − x log x + (1 + γ) x`. On the proof path it is N4 at the trivial character from a profile. -/
theorem gz_le_of_profile (R : ℕ → ℝ) (D : ℕ) {x m : ℝ} (hx : 0 ≤ x) (hxD : x ≤ D) (hm : 0 < m)
    (h : ∀ q ∈ Icc 2 D, m * max (x / q - 1) 0 ≤ Dq R D q) :
    Gz x ≤ size R D / m - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x := by
  have h' : ∀ q ∈ Icc 2 D, m * (fun _ => (1 : ℝ)) q * max (x / q - 1) 0 ≤ Dq R D q := by
    intro q hq; simpa using h q hq
  have hc := count_le_size R D (fun _ => (1 : ℝ)) hx hxD h'
  rw [SC_one] at hc
  have : Sz x ≤ size R D / m := by rw [le_div_iff₀ hm]; linarith
  unfold Gz; linarith

/-! ## The twisted door at the cyclic level, into the auxiliary slot -/

/-- The cyclic level's weight `c(n) = (6o + 2) + Σ_{χ ∈ Nt} 2 Re χ(n)`: the twists by the level's characters. -/
noncomputable def levelWeight (ψ : PChar) : ℕ → ℝ :=
  RH.FamilyDoor.cfam (N := fun i : (Level.cyc ψ).Nt => i.1.N) (fun i => i.1.χ) (6 * (Level.cyc ψ).o + 2) (fun _ => 1)

theorem levelCount_eq (ψ : PChar) (x : ℝ) : levelCount ψ x = RH.FamilyDoor.SC (levelWeight ψ) x := rfl

/-- The integer `Π_{d ≤ D} d^{R d}` of a natural-number profile. -/
def Zof (R : ℕ → ℕ) (D : ℕ) : ℕ := ∏ d ∈ Icc 1 D, d ^ R d

theorem Zof_pos (R : ℕ → ℕ) (D : ℕ) : 0 < Zof R D :=
  Finset.prod_pos fun d hd => pow_pos (by have := (Finset.mem_Icc.1 hd).1; omega) _

theorem log_Zof (R : ℕ → ℕ) (D : ℕ) : Real.log (Zof R D) = size (fun d => (R d : ℝ)) D := by
  unfold Zof size
  rw [Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  · intro d hd
    have hd0 : d ≠ 0 := by have := (Finset.mem_Icc.1 hd).1; omega
    exact_mod_cast pow_ne_zero (R d) hd0

/-- **A natural-number profile with the level's inequalities is an auxiliary integer.** If `m c(q)(x/q − 1)⁺ ≤ Dq R D q` at
the level's weight for every `2 ≤ q ≤ D`, `x ≤ D`, and `size R D ≤ m · levelMain ψ x + E`, then `LevelAuxM ψ x m E` with
`Z = Π d^{R d}`. On the proof path it fills the level's auxiliary slot from a profile. -/
theorem levelAuxM_of_profile {ψ : PChar} {x E : ℝ} {m : ℕ} (R : ℕ → ℕ) (D : ℕ) (hx : 0 ≤ x) (hxD : x ≤ D)
    (h : ∀ q ∈ Icc 2 D, (m : ℝ) * levelWeight ψ q * max (x / q - 1) 0 ≤ Dq (fun d => (R d : ℝ)) D q)
    (hs : size (fun d => (R d : ℝ)) D ≤ (m : ℝ) * levelMain ψ x + E) :
    Nonempty (LevelAuxM ψ x m E) := by
  set Z := Zof R D with hZ
  have hZ0 : 0 < Z := Zof_pos R D
  have hlog : Real.log Z = ∑ p ∈ Z.primeFactors, (Z.factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]; rfl
  have hcount : (m : ℝ) * levelCount ψ x ≤ ∑ p ∈ Z.primeFactors, (Z.factorization p : ℝ) * Real.log p := by
    rw [← hlog, hZ, log_Zof, levelCount_eq]
    exact count_le_size _ D _ hx hxD h
  refine ⟨⟨Z.primeFactors, fun p hp => Nat.prime_of_mem_primeFactors hp, Z.factorization, (Z : ℤ),
    by exact_mod_cast hZ0.ne', fun p _ => ?_, hcount, ?_⟩⟩
  · exact_mod_cast Nat.ordProj_dvd Z p
  · have : |((Z : ℤ) : ℝ)| = (Z : ℝ) := by push_cast; exact abs_of_pos (by exact_mod_cast hZ0)
    rw [this, hZ, log_Zof]
    exact hs

/-- At `x` there is a natural-number profile with the level's inequalities and size at most `m (levelMain + x^{1/2+ε})`. -/
def ProfileAt (ψ : PChar) (ε x : ℝ) : Prop :=
  ∃ (D m : ℕ) (R : ℕ → ℕ), 0 < m ∧ x ≤ D ∧
    (∀ q ∈ Icc 2 D, (m : ℝ) * levelWeight ψ q * max (x / q - 1) 0 ≤ Dq (fun d => (R d : ℝ)) D q) ∧
    size (fun d => (R d : ℝ)) D ≤ (m : ℝ) * levelMain ψ x + (m : ℝ) * x ^ ((1 : ℝ) / 2 + ε)

/-- **Door: profiles on windows give the bound on windows (N4).** -/
theorem windowBound_of_profiles
    (h : ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε → HasWindows {x | ProfileAt ψ ε x} (3 / 2)) : WindowBound :=
  windowBound_of_levelAux fun ψ ε hε => (h ψ ε hε).mono (x0 := 0) fun _ hx ⟨D, m, R, hm, hxD, hq, hs⟩ =>
    ⟨m, hm, levelAuxM_of_profile R D hx hxD hq hs⟩

/-- **Door: profiles on windows give `EveryCharacter`**, the GRH root's statement, through the proved windowed Landau
step. -/
theorem everyCharacter_of_profiles
    (h : ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε → HasWindows {x | ProfileAt ψ ε x} (3 / 2)) : RH.AlpoClose.EveryCharacter :=
  imprimitive (zeroFreeAll_of_windows formB_strip_cyc (windowBound_of_profiles h))

/-- **Door: profiles on windows give Mathlib's `RiemannHypothesis`.** -/
theorem riemannHypothesis_of_profiles
    (h : ∀ ψ : PChar, ∀ ε : ℝ, 0 < ε → HasWindows {x | ProfileAt ψ ε x} (3 / 2)) : RiemannHypothesis :=
  RH.AlpoClose.riemannHypothesis_of_everyCharacter (everyCharacter_of_profiles h)

/-! ## The Möbius identity: the door is exact -/

/-- `Sl y = Σ_{d ≤ y} log d · (y/d − 1)`: the smooth kernel of the Möbius form of `Sz`. -/
noncomputable def Sl (y : ℝ) : ℝ := ∑ d ∈ Icc 1 ⌊y⌋₊, Real.log d * (y / d - 1)

/-- `Λ(n) = Σ_{b ∣ n} log(n/b) μ(b)` (Mathlib's `log * μ = Λ`). -/
theorem vonMangoldt_eq_sum_moebius (n : ℕ) :
    (Λ n : ℝ) = ∑ b ∈ n.divisors, Real.log ((n / b : ℕ) : ℝ) * (μ b : ℝ) := by
  rw [← log_mul_moebius_eq_vonMangoldt, mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun a b => (log a : ℝ) * ((μ : ArithmeticFunction ℝ) b))]
  simp [log_apply, intCoe_apply]

/-- **The Möbius form of the prime count.** `Sz x = Σ_{j ≤ x} μ(j) · Sl(x/j)`. On the proof path it says that the Möbius
profile `R*(d) = Σ_j μ(j)(x/(jd) − 1)⁺` meets the profile door with equality (its size is this sum), so the door loses
nothing, and N4 at the trivial character is a one-sided bound on this smoothed Möbius sum less `x log x − (1 + γ)x`. -/
theorem sz_eq_sum_moebius (x : ℝ) : Sz x = ∑ j ∈ Icc 1 ⌊x⌋₊, (μ j : ℝ) * Sl (x / j) := by
  set N := ⌊x⌋₊ with hN
  unfold Sz
  have e1 : ∑ n ∈ Icc 1 N, (Λ n : ℝ) * (x / n - 1)
      = ∑ n ∈ Icc 1 N, ∑ b ∈ n.divisors, (μ b : ℝ) * (Real.log ((n / b : ℕ) : ℝ) * (x / n - 1)) := by
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [vonMangoldt_eq_sum_moebius, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [e1]
  have e2 : ∑ n ∈ Icc 1 N, ∑ b ∈ n.divisors, (μ b : ℝ) * (Real.log ((n / b : ℕ) : ℝ) * (x / n - 1))
      = ∑ b ∈ Icc 1 N, ∑ n ∈ (Icc 1 N).filter (b ∣ ·),
          (μ b : ℝ) * (Real.log ((n / b : ℕ) : ℝ) * (x / n - 1)) := by
    refine Finset.sum_comm' ?_
    intro n b
    simp only [Finset.mem_Icc, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, hbn, hn0⟩
      have hb0 : 0 < b := Nat.pos_of_dvd_of_pos hbn (by omega)
      exact ⟨⟨⟨h1, h2⟩, hbn⟩, hb0, (Nat.le_of_dvd (by omega) hbn).trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, hbn⟩, _⟩
      exact ⟨⟨h1, h2⟩, hbn, by omega⟩
  rw [e2]
  refine Finset.sum_congr rfl fun b hb => ?_
  obtain ⟨hb1, hbN⟩ := Finset.mem_Icc.1 hb
  have hb0 : 0 < b := by omega
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb0.ne'
  rw [← Finset.mul_sum]
  congr 1
  unfold Sl
  rw [Nat.floor_div_natCast, ← hN]
  refine Finset.sum_nbij' (fun n => n / b) (fun a => a * b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, hbn⟩ := hn
    simp only [Finset.mem_Icc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hbn) hb0, Nat.div_le_div_right h2⟩
  · intro a ha
    simp only [Finset.mem_Icc] at ha
    obtain ⟨h1, h2⟩ := ha
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_pos (by omega) hb0, (Nat.le_div_iff_mul_le hb0).1 h2⟩, dvd_mul_left b a⟩
  · intro n hn
    simp only [Finset.mem_filter] at hn
    exact Nat.div_mul_cancel hn.2
  · intro a _
    exact Nat.mul_div_cancel a hb0
  · intro n hn
    simp only [Finset.mem_filter] at hn
    have hcast : ((n / b : ℕ) : ℝ) = (n : ℝ) / b := Nat.cast_div hn.2 hbR
    rw [hcast]
    have hn0 : (n : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hn.1).1; exact_mod_cast (show n ≠ 0 by omega)
    congr 1
    field_simp

/-- `Gz` in Möbius form: `Gz x = Σ_{j ≤ x} μ(j) Sl(x/j) − x log x + (1 + γ)x`. -/
theorem gz_eq_moebius (x : ℝ) :
    Gz x = ∑ j ∈ Icc 1 ⌊x⌋₊, (μ j : ℝ) * Sl (x / j) - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x := by
  unfold Gz; rw [sz_eq_sum_moebius]

/-- **Door: a one-sided bound on the smoothed Möbius sum gives RH.** If for every `ε > 0`,
`Σ_{j ≤ x} μ(j) Sl(x/j) − x log x + (1 + γ)x ≤ C x^{1/2+ε}` for all large `x`, then Mathlib's `RiemannHypothesis`, by the
sealed `RH.GzDoor.riemannHypothesis_of_Gz_bound`. On the proof path it is N4 at the trivial character written as a Möbius
reader, next to the sealed Mertens door `RH.OneSided.riemannHypothesis_of_oneSided_mertens`. -/
theorem riemannHypothesis_of_moebius_bound
    (h : ∀ ε : ℝ, 0 < ε → ∃ C X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
      ∑ j ∈ Icc 1 ⌊x⌋₊, (μ j : ℝ) * Sl (x / j) - x * Real.log x + (1 + Real.eulerMascheroniConstant) * x
        ≤ C * x ^ (1 / 2 + ε)) : RiemannHypothesis :=
  riemannHypothesis_of_Gz_bound 1 (Or.inl rfl) fun ε hε => by
    obtain ⟨C, X0, hC⟩ := h ε hε
    exact ⟨C, X0, fun x hx => by rw [one_mul, gz_eq_moebius]; exact hC x hx⟩

/-! ## The node -/

/-- **Node: profiles on windows.** For every primitive `ψ` and `ε > 0`, the points `x` carrying a natural-number distance
profile with the level's inequalities `m c(q)(x/q − 1)⁺ ≤ Dq` at every modulus and size at most `m(levelMain + x^{1/2+ε})`
have windows `[Y, Y^{3/2}]`. On the proof path it is N4 in its sharpest auxiliary form: by `sz_eq_sum_moebius` the Möbius
profile meets the inequalities with equality, so the node is a one-sided bound on a smoothed Möbius sum. -/
theorem profile_on_windows (ψ : PChar) (ε : ℝ) (hε : 0 < ε) : HasWindows {x | ProfileAt ψ ε x} (3 / 2) := sorry

/-- `EveryCharacter` from the node. -/
theorem everyCharacter_profileZ : RH.AlpoClose.EveryCharacter := everyCharacter_of_profiles profile_on_windows

end RH.ProfileZ

#print axioms RH.ProfileZ.size_eq
#print axioms RH.ProfileZ.count_le_size
#print axioms RH.ProfileZ.gz_le_of_profile
#print axioms RH.ProfileZ.levelAuxM_of_profile
#print axioms RH.ProfileZ.windowBound_of_profiles
#print axioms RH.ProfileZ.everyCharacter_of_profiles
#print axioms RH.ProfileZ.riemannHypothesis_of_profiles
#print axioms RH.ProfileZ.vonMangoldt_eq_sum_moebius
#print axioms RH.ProfileZ.sz_eq_sum_moebius
#print axioms RH.ProfileZ.gz_eq_moebius
#print axioms RH.ProfileZ.riemannHypothesis_of_moebius_bound
#print axioms RH.ProfileZ.everyCharacter_profileZ
