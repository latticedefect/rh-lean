import Vendor.Whole.Dec18.TurokCmHartnollMp.Glue

/-!
# The glue over all places

Hartnoll–Yang's reflection `∏_ν Γ_ν Γ̄_ν = 1` (their eq. 120) is not an absolutely convergent infinite product. `Γ_p`
mixes `p^{−s}` with `p^{s−1}`, and no `s` makes both summable over the primes. Two infinite products over all places do
exist, and this module builds both.

**On the half line: the product over all places as a limit.**
* `partialGlue μ θ s N` is `Γ_∞` times `Γ_p` over the primes `p ≤ N`. Every one is a pure phase (`partialGlue_phase`).
* So any limit of the partial products is a phase (`limit_phase`), and a limit along a subsequence always exists, on the
  unit circle (`cluster_phase`, by compactness).
* If the product over all primes converges in Mathlib's unconditional sense, its value is a phase (`tprod_phase`), and
  so is `Γ_∞` times it (`all_places_phase`).

**For `Re s > 1`: the Euler product over all primes converges.**
* For real `θ_p`, `∏_p (1 − e^{iθ_p}p^{−s})` over every prime is multipliable, since `∑_p p^{−Re s} < ∞`
  (`euler_multipliable`, from Mathlib's `Nat.Primes.summable_rpow`).
* Conjugation is the chirality swap at every place at once:
  `conj ∏_p (1 − e^{iθ_p}p^{−s}) = ∏_p (1 − e^{−iθ_p}p^{−s̄})` (`euler_chirality`).
* With ∞ (`global_time_reversal`): `conj(Γ_ℝ(s + μ)·∏_p (1 − e^{iθ_p}p^{−s})) = Γ_ℝ(s̄ + μ̄)·∏_p (1 − e^{−iθ_p}p^{−s̄})`.

The functional equation that relates `s` to `1 − s` across the half line, the analytic continuation of these products,
is not proved here.
-/

set_option autoImplicit false

namespace RH.GlueAll

open Complex Filter Topology
open RH.Glue

/-! ## 1. On the half line: the product over all places as a limit -/

/-- `Γ_∞(s)·∏_{p ≤ N prime} Γ_p(s)`. -/
noncomputable def partialGlue (μ : ℂ) (θ : ℕ → ℝ) (s : ℂ) (N : ℕ) : ℂ :=
  gammaR μ s / gammaR ((starRingEnd ℂ) μ) (1 - s) *
    ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, gammaP (θ p) p s

/-- **Every partial product over the places is a pure phase** on `Re s = ½`. -/
theorem partialGlue_phase {μ s : ℂ} {θ : ℕ → ℝ} (h : s.re = 1 / 2) (hne : gammaR μ s ≠ 0)
    (hd : ∀ p : ℕ, p.Prime → 1 - exp (θ p * I) * ((p : ℝ) : ℂ) ^ (-s) ≠ 0) (N : ℕ) :
    ‖partialGlue μ θ s N‖ = 1 :=
  adelic_phase _ θ (fun _ hp => (Finset.mem_filter.1 hp).2.pos) h hne
    (fun p hp => hd p (Finset.mem_filter.1 hp).2)

/-- **A limit of phases is a phase.** -/
theorem limit_phase {u : ℕ → ℂ} (hu : ∀ N, ‖u N‖ = 1) {L : ℂ} (h : Tendsto u atTop (𝓝 L)) : ‖L‖ = 1 := by
  have h1 : Tendsto (fun N => ‖u N‖) atTop (𝓝 ‖L‖) := (continuous_norm.tendsto L).comp h
  simp only [hu] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

/-- **The product over all places has a limit point on the unit circle**: some subsequence of the partial products
converges, and its limit is a phase. -/
theorem cluster_phase {u : ℕ → ℂ} (hu : ∀ N, ‖u N‖ = 1) :
    ∃ L : ℂ, ‖L‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 L) := by
  obtain ⟨L, -, φ, hφ, hL⟩ := tendsto_subseq_of_bounded (x := u) (Metric.isBounded_sphere (x := (0 : ℂ)) (r := 1))
    (fun N => by simp [hu N])
  exact ⟨L, limit_phase (fun N => hu (φ N)) hL, φ, hφ, hL⟩

/-- **The product over all primes, where it converges, is a phase**: if `∏_p Γ_p(s)` has the value `a` in Mathlib's
unconditional sense on `Re s = ½`, then `‖a‖ = 1`. -/
theorem tprod_phase {θ : ℕ → ℝ} {s : ℂ} (h : s.re = 1 / 2)
    (hd : ∀ p : Nat.Primes, 1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s) ≠ 0) {a : ℂ}
    (ha : HasProd (fun p : Nat.Primes => gammaP (θ p) (p : ℕ) s) a) : ‖a‖ = 1 := by
  have hm := ha.map (normHom : ℂ →*₀ ℝ) continuous_norm
  have hf : ((normHom : ℂ →*₀ ℝ) ∘ fun p : Nat.Primes => gammaP (θ p) (p : ℕ) s) = fun _ => 1 := by
    funext p
    simp only [Function.comp, normHom_apply]
    exact RH.SelbergHalf.gammaP_phase (by exact_mod_cast p.2.pos) h (hd p)
  rw [hf] at hm
  have := hm.unique hasProd_one
  simpa using this

/-- **All places**: `Γ_∞` times the product over all primes, where it converges, is a phase on `Re s = ½`. -/
theorem all_places_phase {μ : ℂ} {θ : ℕ → ℝ} {s : ℂ} (h : s.re = 1 / 2) (hne : gammaR μ s ≠ 0)
    (hd : ∀ p : Nat.Primes, 1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s) ≠ 0) {a : ℂ}
    (ha : HasProd (fun p : Nat.Primes => gammaP (θ p) (p : ℕ) s) a) :
    ‖gammaR μ s / gammaR ((starRingEnd ℂ) μ) (1 - s) * a‖ = 1 := by
  rw [norm_mul, gammaInf_phase h hne, tprod_phase h hd ha, one_mul]

/-! ## 2. For `Re s > 1`: the Euler product over all primes -/

/-- `∑_p ‖p^{−s}‖ < ∞` for `Re s > 1`. -/
theorem summable_prime_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes => ‖(((p : ℕ) : ℝ) : ℂ) ^ (-s)‖) := by
  have e : (fun p : Nat.Primes => ‖(((p : ℕ) : ℝ) : ℂ) ^ (-s)‖) = fun p : Nat.Primes => ((p : ℕ) : ℝ) ^ (-s.re) := by
    funext p
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast p.2.pos)]
    simp
  rw [e]
  exact Nat.Primes.summable_rpow.2 (by linarith)

/-- **The Euler product over all primes converges** for `Re s > 1` and real `θ_p`. -/
theorem euler_multipliable (θ : ℕ → ℝ) {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun p : Nat.Primes => 1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s)) := by
  have hsum : Summable (fun p : Nat.Primes => -(exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s))) := by
    apply Summable.of_norm
    refine (summable_prime_cpow hs).congr fun p => ?_
    rw [norm_neg, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have := Complex.multipliable_one_add_of_summable hsum
  simpa [sub_eq_add_neg] using this

/-- `conj (1 − e^{iθ}x^{−s}) = 1 − e^{−iθ}x^{−s̄}` for `x > 0`. -/
theorem conj_factor (θ : ℝ) {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (starRingEnd ℂ) (1 - exp (θ * I) * (x : ℂ) ^ (-s)) = 1 - exp (-(θ * I)) * (x : ℂ) ^ (-(starRingEnd ℂ) s) := by
  rw [map_sub, map_one, map_mul, ← Complex.exp_conj, conj_pos_cpow hx, map_neg]
  congr 3
  simp [Complex.conj_ofReal]

/-- **Conjugation is the chirality swap at every place at once**:
`conj ∏_p (1 − e^{iθ_p}p^{−s}) = ∏_p (1 − e^{−iθ_p}p^{−s̄})`, over all primes, for `Re s > 1`. -/
theorem euler_chirality (θ : ℕ → ℝ) {s : ℂ} (hs : 1 < s.re) :
    (starRingEnd ℂ) (∏' p : Nat.Primes, (1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s))) =
      ∏' p : Nat.Primes, (1 - exp (-(θ p * I)) * (((p : ℕ) : ℝ) : ℂ) ^ (-(starRingEnd ℂ) s)) := by
  rw [(euler_multipliable θ hs).map_tprod (starRingEnd ℂ) Complex.continuous_conj]
  congr 1
  funext p
  exact conj_factor (θ p) (by exact_mod_cast p.2.pos) s

/-- **Time reversal over all places, with ∞**: conjugation sends `Γ_ℝ(s + μ)·∏_p (1 − e^{iθ_p}p^{−s})` to
`Γ_ℝ(s̄ + μ̄)·∏_p (1 − e^{−iθ_p}p^{−s̄})`. -/
theorem global_time_reversal (μ : ℂ) (θ : ℕ → ℝ) {s : ℂ} (hs : 1 < s.re) :
    (starRingEnd ℂ) (gammaR μ s * ∏' p : Nat.Primes, (1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s))) =
      gammaR ((starRingEnd ℂ) μ) ((starRingEnd ℂ) s) *
        ∏' p : Nat.Primes, (1 - exp (-(θ p * I)) * (((p : ℕ) : ℝ) : ℂ) ^ (-(starRingEnd ℂ) s)) := by
  rw [map_mul, gammaR_conj, euler_chirality θ hs]

/-! ## 3. The seam -/

/-- **The glue over all places.**
- On `Re s = ½` every partial product `Γ_∞ ∏_{p ≤ N} Γ_p` is a phase, so any limit or subsequential limit is a phase, and
  one always exists; where the product over all primes converges, it and `Γ_∞` times it are phases.
- For `Re s > 1` the Euler product over all primes converges, and conjugation swaps the chiralities at every place and
  at ∞ at once. -/
theorem glue_all :
    (∀ {μ s : ℂ} {θ : ℕ → ℝ}, s.re = 1 / 2 → gammaR μ s ≠ 0 →
      (∀ p : ℕ, p.Prime → 1 - exp (θ p * I) * ((p : ℝ) : ℂ) ^ (-s) ≠ 0) →
        (∀ N, ‖partialGlue μ θ s N‖ = 1) ∧
          ∃ L : ℂ, ‖L‖ = 1 ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (partialGlue μ θ s ∘ φ) atTop (𝓝 L)) ∧
      (∀ {μ : ℂ} {θ : ℕ → ℝ} {s : ℂ}, s.re = 1 / 2 → gammaR μ s ≠ 0 →
        (∀ p : Nat.Primes, 1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s) ≠ 0) → ∀ {a : ℂ},
          HasProd (fun p : Nat.Primes => gammaP (θ p) (p : ℕ) s) a →
            ‖gammaR μ s / gammaR ((starRingEnd ℂ) μ) (1 - s) * a‖ = 1) ∧
      (∀ (θ : ℕ → ℝ) {s : ℂ}, 1 < s.re →
        Multipliable (fun p : Nat.Primes => 1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s))) ∧
      (∀ (μ : ℂ) (θ : ℕ → ℝ) {s : ℂ}, 1 < s.re →
        (starRingEnd ℂ) (gammaR μ s * ∏' p : Nat.Primes, (1 - exp (θ p * I) * (((p : ℕ) : ℝ) : ℂ) ^ (-s))) =
          gammaR ((starRingEnd ℂ) μ) ((starRingEnd ℂ) s) *
            ∏' p : Nat.Primes, (1 - exp (-(θ p * I)) * (((p : ℕ) : ℝ) : ℂ) ^ (-(starRingEnd ℂ) s))) :=
  ⟨fun h hne hd => ⟨partialGlue_phase h hne hd, cluster_phase (partialGlue_phase h hne hd)⟩,
    fun h hne hd _ ha => all_places_phase h hne hd ha, fun θ _ hs => euler_multipliable θ hs,
    fun μ θ _ hs => global_time_reversal μ θ hs⟩

end RH.GlueAll
