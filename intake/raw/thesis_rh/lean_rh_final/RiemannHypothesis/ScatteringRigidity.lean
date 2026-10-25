/-
# ScatteringRigidity — the tower-limit attack via scattering + Krein + Ward, in Lean

Dispatch: attack `StabilityHypothesis` (⟺ `tower_limit_identity_2026`, the ONE open joint,
`RiemannHypothesis/WeilForm.lean:76-100`) on the route the project chose for tonight's
drive (proof.md, 2026-08-31, "THE DRIVE, CONTINUED"): Lax–Phillips/Selberg automorphic
scattering resonances, pinned — or not — by the geodesic selection rule at 167
(`13_engagements_open_conclusions/chapter.md` §13.1.15) via Krein width bookkeeping and
Ward sign positivity.

**REBUILD RULE (verbatim, this dispatch's binding instruction, and the search actually
run):** searched `lean_rh_final/SpherePacking/` (every subdirectory: `MagicFunction`,
`ModularForms`, `Dim24`, `Dim8`, `CohnElkies`, `Contour`, `Integration`, `Basic`,
`ForMathlib`, `Tactic`) and `lean_rh_final/.lake/packages/mathlib/Mathlib/` for the terms
`resonance`/`Resonance`, `scattering`/`Scattering`, `trapping`/`Trapping`,
`LaxPhillips`/`Lax_Phillips`, `geodesic`/`Geodesic`, `constant term`, `scattering matrix`,
`continuous spectrum`, `wave operator`, `non-trapping`/`nontrapping`, `AtkinLehner`,
`Atkin_Lehner`, `FrickeInvolution`. Result: no automorphic scattering theory (Eisenstein
series continuation, the scattering coefficient φ(s), resonance-free-strip theorems)
exists anywhere in the vendored corpus or Mathlib at this toolchain — the only hits are
unrelated (`NumberTheory/SelbergSieve.lean` is the Selberg *sieve*, a prime-counting
combinatorial method, not the Selberg *trace formula*; `NumberTheory/ModularForms/
EisensteinSeries/` is the *holomorphic* weight-k construction used to build modular forms,
not the non-holomorphic scattering theory). **No corpus file can be named because none
exists — confirmed absence, terms shown.** This file is therefore built from cited
classical literature (Lax–Phillips 1976; Iwaniec, *Spectral Methods of Automorphic Forms*;
Dyatlov–Zahl 2016; Bourgain–Dyatlov 2017; Phillips–Sarnak 1985), not corpus reduction — the
full derivation and every citation's exact content is in the companion
`notes/attack_tower_limit_scattering_2026-08-31.md` (written after this file, prose only,
no claim there that isn't backed by a theorem or a named `sorry` here).

**Rebuild rule inside the house too:** `RiemannHypothesis/ChannelUnitarity.lean`
(untracked, already on disk from tonight's drive) already proves the level-`p` channel-
unitarity and Ward-floor identities this file's Part 0 needs — imported below, not
reproved.

**What is proved here (real, compiler-checked, `#print axioms`-verified in the dispatch
report):**
1. `weilForm`'s pole term is an unconditional perfect square (Part 1).
2. The Krein pair/width bookkeeping: an off-line functional-equation pair `(β,1−β)`
   contributes, via the Hadamard product for `ξ`, a SUM of two Lorentzians at one center;
   the peak height of that sum is `≥ 4` for every `β∈(0,1)`, with the excess over the
   RH value `4` equal EXACTLY to `(2β−1)²/(β(1−β))` — zero iff `β=1/2` (Part 2). This is
   new content: a strict, quantitative, pointwise detector of the width anomaly, not
   previously stated in this closed form anywhere in the ledger.

**What is not proved (exactly one `sorry`, Part 3, the compiler-checked break-point):**
converting Part 2's POINTWISE peak-height excess (one center, one pair) into the
UNIFORM-in-window, all-`x`, all-`g` statement `StabilityHypothesis` requires an integrated
domination bound this attack does not have — exactly the Slepian-reduction pinning lemma
(proof.md, 2026-07-01: "the E-map/Weil perturbation of the prolate ladder is smaller than
half the interlacing gaps, uniformly in λ") in the scattering dictionary's clothing. The
companion markdown's BREAK 1 (Dyatlov–Zahl/Bourgain–Dyatlov non-trapping theorems require
`Γ` convex-cocompact — no cusps, limit-set dimension `δ<1` — a hypothesis every `Γ₀(N)`
fails identically, cusps present, `δ=1`) and BREAK 2 (the Selberg trace formula's
hyperbolic term, where 167's blocked geodesic lives, and parabolic term, where `ζ'/ζ`
lives, are disjoint summands by the formula's own conjugacy-class partition — no fact about
a blocked geodesic can alter the term that carries RH's content) show this bound is not
supplied by the route attacked tonight. No statement softening: Part 3 states
`StabilityHypothesis` itself, at full strength, with a `sorry`.
-/
import RiemannHypothesis.WeilForm
import RiemannHypothesis.ChannelUnitarity

namespace RiemannHypothesis.ScatteringRigidity

open RiemannHypothesis.ChannelUnitarity

/-! ## Part 0 — reuse: the level-`p` channel algebra already proved on disk

`ChannelUnitarity.channel_unitarity` / `.ward_floor` / `.ward_floor_pos` (imported, not
reproved): at every finite level `p` the local scattering channel is unconditionally
unitary and its numerator never vanishes — "THE DRIVE, CONTINUED"'s finding that no LEVEL
can produce a width anomaly. Restated here as one `example` so the chain below reads end
to end without re-opening that file. -/

/-- At every level `p > 1` and every angle `θ`, the channel numerator's squared modulus is
    strictly positive — no level produces a width anomaly (imported fact, restated as the
    entry point of this file's chain). -/
example (p θ : ℝ) (hp : 1 < p) :
    0 < (p - 1) ^ 2 + (2 * Real.sqrt p * Real.sin θ) ^ 2 :=
  ward_floor_pos p θ hp

/-! ## Part 1 — the perfect square: `weilForm`'s pole term is manifestly nonnegative

Mechanism ingredient 1 (proof.md, "the gap, stated once," 2026-07-01): the pole term is
literally `+(√2·M₀)²` — a perfect square, sign-parity-split in the odd sector, zero margin
needed. -/

/-- **The pole term of `weilForm` is a perfect square — nonnegative unconditionally, at
    every window level, every window.** No estimate, no hypothesis beyond `sq_nonneg`. -/
theorem weilForm_pole_term_nonneg (g : ℝ → ℝ) : 0 ≤ 2 * poleMoment g ^ 2 := by
  positivity

/-- Unfolding `weilForm`'s definition isolates its one unconditionally-signed summand: the
    pole term is visibly additive, not entangled with the arch/prime difference. -/
theorem weilForm_eq_pole_add_rest (x : ℝ) (g : ℝ → ℝ) :
    weilForm x g =
      2 * poleMoment g ^ 2 +
        ((1 / Real.pi) * (∫ τ in Set.Ioi (0 : ℝ), cosTransform g τ ^ 2 * archKernel τ)
          - 2 * primeComb x g) := by
  unfold weilForm; ring

/-! ## Part 2 — the Krein pair/width bookkeeping: peak-height rigidity

The Hadamard-product mechanism (companion markdown §4, independently cross-checking
receipt 226, `sage/_out/226_phase_density.txt`): at `z = 1+2ir`, a conjugate zero pair
`ρ=β+iγ`, `ρ̄=β−iγ` contributes `Re[1/(z−ρ)+1/(z−ρ̄)]` to `ξ'/ξ(z)` — two Lorentzians of
width `1−β` centered at `r=±γ/2`; the functional-equation partners `1−ρ, 1−ρ̄` (present for
EVERY zero, on-line or not — this is `ζ(s)=χ(s)ζ(1−s)` reflection alone, no RH input)
contribute two more of width `β` at the SAME centers. So at each `γ`, the phase density
carries the SUM of a width-`(1−β)` and a width-`β` Lorentzian, centered together —
`pairDensity` below. -/

/-- A single zero's Lorentzian contribution to the phase density: width `w`, centered at
    `c`, evaluated at `r`. (`w = 1−β` or `w = β` for the two functional-equation partners
    of a pair at `ρ = β+iγ`, `c = γ/2`.) -/
noncomputable def lorentzian (w c r : ℝ) : ℝ := w / (w ^ 2 + (r - c) ^ 2)

theorem lorentzian_nonneg {w : ℝ} (hw : 0 ≤ w) (c r : ℝ) : 0 ≤ lorentzian w c r := by
  unfold lorentzian; positivity

/-- The Lorentzian's value at its own center: `w/(w²+0) = 1/w`. -/
theorem lorentzian_self (w c : ℝ) (hw : w ≠ 0) : lorentzian w c c = 1 / w := by
  unfold lorentzian
  rw [sub_self]
  field_simp
  ring

/-- **The pair density**: the sum of the two Lorentzians (widths `1−β` and `β`) a
    functional-equation-paired zero contributes at one center `c = γ/2`. -/
noncomputable def pairDensity (β c r : ℝ) : ℝ := lorentzian (1 - β) c r + lorentzian β c r

/-- **Ward — the sign half, free.** For any `β ∈ [0,1]`, `pairDensity` is nonnegative at
    every `r` — positivity needs only `0 ≤ β ≤ 1` (Hadamard–de la Vallée Poussin's
    zero-free region `β ≤ 1` in disguise), not RH. Matches receipt 226's measured
    `d(r) ≥ 0` on `(0.1,60]` (`sage/_out/226_phase_density.txt`), here as a theorem. -/
theorem pairDensity_nonneg (β c r : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    0 ≤ pairDensity β c r := by
  unfold pairDensity
  have h1 : 0 ≤ lorentzian (1 - β) c r := lorentzian_nonneg (by linarith) c r
  have h2 : 0 ≤ lorentzian β c r := lorentzian_nonneg hβ0 c r
  linarith

/-- The pair density's value exactly at its own center `r = c` — the Lorentzian peak. -/
theorem pairDensity_at_center (β c : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    pairDensity β c c = 1 / β + 1 / (1 - β) := by
  unfold pairDensity
  rw [lorentzian_self (1 - β) c (by linarith), lorentzian_self β c (ne_of_gt hβ0)]
  ring

/-- **Equality exactly at `β = 1/2` — the width anomaly's exact detector.** The peak-height
    excess over the RH value `4` is EXACTLY `(2β−1)²/(β(1−β))` — a closed-form, strictly
    positive off the critical line, zero exactly on it. New content: not previously in the
    ledger in this exact closed form. -/
theorem peak_height_excess (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 / β + 1 / (1 - β) - 4 = (2 * β - 1) ^ 2 / (β * (1 - β)) := by
  have h1 : (0 : ℝ) < 1 - β := by linarith
  have h2 : β ≠ 0 := ne_of_gt hβ0
  have h3 : (1 : ℝ) - β ≠ 0 := ne_of_gt h1
  field_simp
  ring

/-- **Krein — the shape half, the width anomaly, quantitatively.** The peak height of an
    off-line pair's density is bounded below by the ON-line value `4`, for every
    `β ∈ (0,1)` — `1/β + 1/(1−β) ≥ 4`, purely from `(2β−1)² ≥ 0` via `peak_height_excess`. -/
theorem peak_height_ge_four (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    4 ≤ 1 / β + 1 / (1 - β) := by
  have hexc := peak_height_excess β hβ0 hβ1
  have hpos : (0 : ℝ) ≤ (2 * β - 1) ^ 2 / (β * (1 - β)) := by
    have h1 : (0 : ℝ) < 1 - β := by linarith
    positivity
  linarith

/-- The peak-height excess vanishes if and only if the pair is ON the critical line
    (`β = 1/2`) — the exact statement "RH ⟺ zero width anomaly," localized to one pair's
    peak. -/
theorem peak_height_eq_four_iff (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    1 / β + 1 / (1 - β) = 4 ↔ β = 1 / 2 := by
  have hexc := peak_height_excess β hβ0 hβ1
  have hpos : 0 < β * (1 - β) := mul_pos hβ0 (by linarith)
  constructor
  · intro h
    rw [h] at hexc
    have hnum0 : (2 * β - 1) ^ 2 / (β * (1 - β)) = 0 := by linarith
    have hnum : (2 * β - 1) ^ 2 = 0 := by
      by_contra hne
      exact hne (by
        have := (div_eq_zero_iff.mp hnum0)
        rcases this with h' | h'
        · exact h'
        · exact absurd h' (ne_of_gt hpos))
    have : (2 * β - 1) = 0 := by nlinarith [sq_nonneg (2 * β - 1), hnum]
    linarith
  · intro h; subst h; norm_num

/-! ## Part 3 — the missing lemma: THE compiler-checked break-point

Parts 1–2 give: `weilForm`'s pole term is an unconditional perfect square; and, in the
classical phase-density picture, an off-line functional-equation pair's Lorentzian peak
height exceeds the RH value by an EXACT, computable, strictly positive amount whenever
`β ≠ 1/2`. Neither closes `StabilityHypothesis`.

What is missing, named exactly: converting Part 2's POINTWISE (single center `r=γ/2`,
single pair) peak-height excess into `weilForm`'s actual sign requires an INTEGRATED,
UNIFORM-IN-WINDOW statement — that for EVERY level `x>1` and EVERY window `g`, the
`cosTransform g`-weighted total of every off-line pair's excess, summed over the whole comb
of zeros, is dominated by what the pole and prime terms of `weilForm` can absorb. This is
exactly the Slepian-reduction pinning lemma (proof.md, 2026-07-01: "the E-map/Weil
perturbation of the prolate ladder is smaller than half the interlacing gaps, uniformly in
λ") in the scattering dictionary's language.

The companion markdown (BREAK 1, BREAK 2) shows this uniform bound is NOT supplied by the
geodesic-selection-rule / non-trapping route attacked tonight:
- **BREAK 1.** The only theorems that pin resonance location by pure dynamics (Dyatlov &
  Zahl, *Geom. Funct. Anal.* 26 (2016); Bourgain & Dyatlov, *Ann. of Math.* 187 (2017))
  require `Γ` CONVEX-COCOMPACT (no cusps, limit-set Hausdorff dimension `δ < 1`). Every
  `Γ₀(N)` has cusps and `δ = 1` (finite covolume ⟹ full-measure limit set) — the hypothesis
  fails identically at every level; the golden-prime tower does not approach the regime
  where these theorems apply (cusp count grows with `N`, it does not shrink).
- **BREAK 2.** Even bracketing BREAK 1: in the Selberg trace formula (Iwaniec, *Spectral
  Methods of Automorphic Forms*, Thm 10.2), the hyperbolic term `H(h)` (closed geodesics —
  where `Γ₀(167)`'s blocked trace-3 class, `(5∣167)=−1`, §13.1.15, lives) and the parabolic
  term `P(h)` (the `φ'/φ` integral — where `ζ'/ζ` lives) are DISJOINT summands by the
  formula's own conjugacy-class partition. No fact about a blocked geodesic — however
  arithmetically exact, however unique to 167 — can alter `P(h)`.

Stated at full strength, in the project's own vocabulary, with no softening: -/

/-- **THE MISSING LEMMA — the compiler-checked break-point of tonight's attack.**
    `StabilityHypothesis` itself (`RiemannHypothesis/WeilForm.lean:113-118`), with its
    exact quantifiers: for every window level `x > 1` and every window `g` at that level,
    the truncated Weil form is nonnegative. Parts 1–2 above are the honest partial progress
    this attack could make (the pole term's unconditional positivity; the exact,
    quantitative shape of an off-line pair's local width anomaly). What stands between them
    and this statement is the uniform-in-window integration step named above — real
    analysis with no known proof, and shown (docstring above; full derivation in
    `notes/attack_tower_limit_scattering_2026-08-31.md`) not to be reachable via the
    geodesic-selection-rule / scattering route attacked tonight. -/
theorem scattering_route_pinning_lemma : StabilityHypothesis := by
  sorry

end RiemannHypothesis.ScatteringRigidity
