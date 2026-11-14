# The widening step in Levinson's form: the Weil form as a stationary form

Tom 2026-11-13: "Yes, do that" (to: write up the entropy run, then take that Levinson form into Lean), "okay so we should ave
more now with yangg mills". Context: hint H97 and its run `compute/receipts/2026-11-04_weil_levinson` (written up the same day);
`plans_2026-11-03/door_widen/` NOTES R2 and ATTEMPTS #13 ("Krein extension / Schur-parameter flow … stuck at formalisation …
nothing in the repo"); `plans_2026-11-03/screw/`; `plans_2026-11-11/ym_positivity/`.

## What is in the file

`LevinsonStep.lean`, namespace `RH.LevinsonStep`, compiled by `test.sh` (`LevinsonStep.out`: no errors, no warnings, every
theorem printed has `[propext, Classical.choice, Quot.sound]`); a row of `scripts/intake_modules.tsv`.

**The object.** `IsBump a b u`: `u` smooth, zero outside `[a, b]`, not required to be even. The stationary Weil form

    weilS u = 2 M₊(u) M₋(u) + (1/π) ∫₀^∞ (C_u(τ)² + S_u(τ)²) k(τ) dτ − 2 Σ_n Λ(n) n^{−1/2} A_u(log n),

`M_± = ∫ u e^{±w/2}` (`poleP`, the sealed `poleMoment`), `C_u`, `S_u` the cosine and sine transforms, `k` the sealed `archKernel`,
`A_u` the sealed `autocorr`, the comb over every `n` (`combS`; a finite sum on every `IsBump`, `combS_eq_sum`).

| theorem | statement |
|---|---|
| `weilS_shift` | `weilS (u(· − t)) = weilS u`: translation invariant |
| `weilS_neg` | invariant under `w ↦ −w` |
| `weilS_eq_weilForm` | on an even window of level `x` it is the sealed `weilForm x` |
| `weilS_quad`, `weilS_add_smul` | quadratic along every line: `W(u + t v) = W(u) + 2t B(u, v) + t² W(v)`, `B = weilSB` the polar pairing (integrability of the archimedean term through the even part, a window, and the even antiderivative of the odd part, `OddPrimeTwo`'s `isWindow_anti`, `integrableOn_tau_sq`) |
| `weilS_sector` | `W(u) = W(u_even) + W(u_odd)` for `u` supported in `[−c, c]` |
| `statPos_of_sectors` | `StatPos (log x)` from the even positivity `∀ g, IsWindow x g → 0 ≤ weilForm x g` and `OddPos x` |
| **`statPos_iff_cross`** | **Levinson's step.** For `L ≤ L' < 2L` and `StatPos L`: `StatPos L' ↔ Cross L L'` |
| `stability_of_statPos` | `StatPos` at every length gives the sealed `StabilityHypothesis` |
| `riemannHypothesis_of_cross` | `StatPos (log m)` (`m ≥ 2`) and `Cross (log n) (log (n + 1))` for every `n ≥ m` give RH |
| **`riemannHypothesis_of_oddPos_three_of_cross`** | `OddPos 3` and `Cross (log n) (log (n + 1))` for every `n ≥ 3` give RH (the even sector at level 3 is the sealed `weilForm_nonneg_of_le_seven_halves`) |

`OddSectorTwo.lean`, namespace `RH.OddSectorTwo`, compiled by `test_h3.sh` against `.lake/intake_build/` and
`.lake/intake_build_h3/` (`OddSectorTwo.out`: no errors, no warnings, standard axioms); a row of `scripts/intake_modules.tsv`
together with the six `door_h3_level_two` modules it imports:

| theorem | statement |
|---|---|
| **`oddSector_two_ge`** | `(15267/312500) ∫ g² ≤ weilS g` for every odd window `g` of level 2: the odd sector at level 2, pole term included |
| `oddPos_two`, `statPos_log_two` | `OddPos 2`; `StatPos (log 2)` (with the sealed even positivity at level 2) |
| **`riemannHypothesis_of_cross_two`** | `Cross (log n) (log (n + 1))` for every `n ≥ 2` gives RH, nothing else assumed |
| `weilS_odd_two_eq` | for an odd window of level 2, `weilS g = archPair (log 2) (2A_g) + ∫₀^{log 2} 2cosh(y/2) · 2A_g`: the door's pairing of `2A_g`; no prime is read |
| `form_ge'` | for a cosine series `Φ(y) = Σ_k 4L c_k cos(πky/L)` on `[0, L]` with `c_k ≥ 0` summable: `4L Σ c_k (c₀ + ω_k/2 + π_k) ≤ archPair L Φ + ∫₀ᴸ 2cosh(y/2) Φ` for `c₀ ≤ c_L`, `ω_k ≤ W_k`, `π_k ≤ p_k` |
| `odd_diag_ge` | for continuous `G` supported in `[0, log 2]` and odd about the midpoint: `(15267/312500) ∫ G² ≤ 4L Σ_k ‖f̂_k‖² (c₀ + ω_k/2 + π_k)` with `RH.DoorH3`'s certified `c₀`, `ω`, `π` |

How it is proved: `plans_2026-11-12/door_h3_level_two/`'s proof of `RH.DoorH3.oddBound_two`, which reads its coefficient vector
only through the vector's function, restated for a function `G` (`coefG`, `hasSum_Phi`, `hasSum_coefG`, `coefG_odd`,
`int_cos_even`, `int_sin_odd`, `coefG_psi`, `coefG_zero`; `levy_ge'`, `hasSum_pole'`, `form_ge'`; `low_modes'`, `odd_diag_ge`: that
folder's proofs with the substitution, on its general lemmas `hasSum_convStar_self`, `cs_bound`, `gram` and its certificate
`cert_quad`, `omF_le`, `pF_le`, `c0_le`). The join to the stationary form is new: an odd window `g` of level 2 is `h′` for the
even window `h = anti 2 g`, `2A_g = A_h + A_{h″} − A_{h+h″}` (`autocorr_polar`), so the archimedean pairing and the pole density of
`2A_g` come from `ArchLevy`'s `arch_eq_archPair` and `two_poleMoment_sq` on the three even windows (`archPair_polar`,
`pole_polar`), with the pole moments of `h′`, `h″` by parts (`poleMoment_deriv_window`, `poleP_deriv_window`,
`poleMoment_deriv2_window`) and the comb zero at the boundary lag `log 2` (`bump_autocorr_far_le`).

`StatPos L`: `0 ≤ weilS u` for every `IsBump 0 L u` (by `weilS_shift`, on every interval of length `L`).
`OddPos x`: `0 ≤ weilS g` for every odd window `g` of level `x`; there `weilS g = −2 M₊(g)² + (1/π)∫ S_g² k − 2 Σ Λ(n) n^{−1/2} A_g(log n)`,
the odd-sector form with its pole term, which is negative there (not stated in Lean as an identity with `oddFormM`).
`Cross L L'`: `B(u, v)² ≤ W(u) W(v)` for every `u` supported in `[0, L]` and `v` supported in `[L' − L, L']`.

## The step, in words

A function supported in `[0, L']` is a sum `u + v` with `u` supported in `[0, L]` and `v` in `[L' − L, L']` (a smooth cutoff in
the overlap, which is why `L' < 2L` is needed). The form is nonnegative on `u` by the level-`L` hypothesis and on `v` by the same
hypothesis and translation invariance. So positivity at `L'` is exactly the Cauchy–Schwarz inequality between the two copies. In
the sealed even-window formulation the level hypothesis is used once, on the centred copy, and the new directions are an edge
shell (`door_widen` ATTEMPTS #8); here it is used twice and what is left is one cross pairing, which reads the kernel only at
lags the level-`L` hypothesis does not constrain together with the overlap. In Levinson's recursion this is `|γ_k| ≤ 1`.

## What the run says about the two sectors (receipt `2026-11-04_weil_levinson`, RESULTS "Reading" 3)

`γ_k < 1` is the even sector, `γ_k > −1` the odd sector. The comb × 1.01 is lost in the even sector with the odd sector still
positive; the comb × 0.99 and the missing prime 5 are lost in the odd sector with the even sector still positive. The sealed live
path (`widen_core_ge_three`) is the even sector alone; the odd sector appears in this door as `OddPos 3` and inside `Cross`.

## The cross term, explicit (`CrossPairing.lean`, namespace `RH.CrossPairing`)

Tom 2026-11-13: "Yes, do that" (to: put the cross pairing's explicit form, pole, trivial zeros, primes, into Lean). Compiled by
`test_h3.sh` (`CrossPairing.out`: no errors, no warnings, standard axioms); a row of `scripts/intake_modules.tsv`.

| theorem | statement |
|---|---|
| **`archS_bump`** | for every smooth `f` supported in `[a, b]`: `(1/π) ∫₀^∞ (C_f² + S_f²) k = archPair (b − a) (2A_f)`, the Lévy form `c_L · 2A_f(0) + ½ ∫₀ᴸ w(y)(2A_f(0) − 2A_f(y)) dy` of the door, now without evenness (the even part by `ArchLevy`'s `arch_eq_archPair`, the odd part through its even antiderivative, `archS_odd`; `A_f = A_{even} + A_{odd}`, `autocorr_sector`; translation) |
| `weilSB_of_disjoint` | `u` supported in `[a₁, b₁]`, `v` in `[a₂, b₂]`, `b₁ < a₂`, `X(y) = ∫ u(w) v(w + y) dw`, `L = b₂ − a₁`: `B(u, v) = M₊(u)M₋(v) + M₊(v)M₋(u) − ½ ∫₀ᴸ w(y) X(y) dy − Σ_n Λ(n) n^{−1/2} X(log n)` |
| `integral_crossCorr_exp` | `∫ X(y) e^{cy} dy = (∫ u e^{−cw})(∫ v e^{cz})`: the pole moments are the exponential moments of `X` at `c = ±½` |
| `crossK_eq`, `hasSum_trivial` | at `y > 0`: `e^{y/2} + e^{−y/2} − ½ w(y) = e^{y/2} − e^{−5y/2}/(1 − e^{−2y})` (the first term of the Lévy weight cancels the pole's `e^{−y/2}`), and `e^{−5y/2}/(1 − e^{−2y}) = Σ_{m ≥ 1} e^{−(2m + ½)y}` |
| **`weilSB_of_disjoint_kernel`** | `B(u, v) = ∫₀ᴸ (e^{y/2} − e^{−5y/2}/(1 − e^{−2y})) X(y) dy − Σ_n Λ(n) n^{−1/2} X(log n)` |

Reading (by hand, not in Lean): with `x = e^y` the kernel is `x^{−1/2} d(x − ½ log(1 − x^{−2}) − ψ(x))`, the smooth part of von
Mangoldt's explicit formula minus the prime counting measure. So the pairing of two pieces that do not overlap is their
cross-correlation integrated against the explicit formula's error measure; each term is a pairing of a functional of the left
piece with a functional of the right piece (the pole: `M₋(u) M₊(v)`; the `m`-th trivial zero: `(∫ u e^{(2m+½)w})(∫ v e^{−(2m+½)z})`;
a prime power `n`: the left piece against the right piece shifted by `log n`).

What it does not cover: in `Cross L L'` the two copies overlap, and on the overlap the diagonal of the form (`k(0)` and the
Lévy singularity at lag 0) enters. The formula applies to the parts with disjoint supports, e.g. the left end `[0, L' − L)`
against the right end `(L, L']`: for the step `n → n + 1` their lags lie in `(log(n²/(n + 1)), log(n + 1)]`, which holds at
most the prime powers `n` and `n + 1` (by hand).

## The door is an equivalence (`LevinsonEquiv.lean`, namespace `RH.LevinsonEquiv`)

Tom 2026-11-13: "Keep building", "read while you build". Compiled by `test_thesis.sh` against `.lake/intake_build/` and the thesis
layout `.lake/intake_thesis/` (`LevinsonEquiv.out`: no errors, no warnings, standard axioms); a row of
`scripts/intake_modules.tsv` (search `thesis`).

| theorem | statement |
|---|---|
| `weilS_odd_eq` | for an odd window `g` of level `x`, `h = anti x g`: `weilS g = (W_x(h) + W_x(h″) − W_x(h + h″)) / 2`, at every level (primes included) |
| **`oddPos_of_rh`** | RH gives `OddPos x` for every `x > 1`: the odd sector with its pole term |
| **`rh_iff_statPos`** | RH ⇔ `StatPos L` for every `L > 0`: Weil's criterion on functions that need not be even |
| `cross_of_rh` | RH gives `Cross (log n) (log (n + 1))` for every `n ≥ 2` |
| **`rh_iff_base_and_cross`** | RH ⇔ `StatPos (log 2)` and `Cross (log n) (log (n + 1))` for every `n ≥ 2` |

How: the thesis's explicit formula on windows (`RiemannHypothesis.Assembly.explicit_formula_windows_weighted`, public in the thesis
layout; inside the sealed solution of `stability_of_rh` it is private) writes `W_x(f)` of an even window as
`Σ_ρ m_ρ Re ∫ A_f(w) e^{(ρ−½)w} dw`; on the line each term is `m_ρ C_f(γ)²`, and `C_h² + C_{h″}² − C_{h+h″}² = 2γ² C_h²`
(`tau_sq_mul_sq`), so the odd form is `Σ_ρ m_ρ γ² C_h(γ)² ≥ 0`. The thesis's definitions equal the sealed `RH.Thesis` ones by `rfl`.

Two files, one equivalence: this file imports the thesis layout and cannot be imported together with `OddSectorTwo.lean` or
`CrossPairing.lean` (they import the level-three vendor modules, which declare thesis names again). So "RH ⇔ the cross
inequalities for every `n ≥ 2`" is two theorems: `cross_of_rh` here and `riemannHypothesis_of_cross_two` in `OddSectorTwo.lean`
(or `rh_iff_base_and_cross` here with `statPos_log_two` there). For this, `LevinsonStep.lean` no longer imports the level-three
theorem: `RH.LevinsonStep.riemannHypothesis_of_oddPos_three_of_cross` is now declared in `OddSectorTwo.lean` (same name), and the
general lemmas on odd functions and the pole moments of derivatives are in `LevinsonStep.lean`.

## Open inputs (the attack points)

1. `Cross (log n) (log (n + 1))` for every `n ≥ 2` (`riemannHypothesis_of_cross_two`). Given the step below it, it is equivalent
   to stationary positivity at `log (n + 1)` (`statPos_iff_cross`), so it is the widening step for both sectors: RH-strength,
   the same as the leaf. It is the only open input of the door.
2. The base is proved: `statPos_log_two` (2026-11-13, Tom: "Do the port"). It is a base, below the wall by the 10-30 rule: it
   removes a hypothesis and does not touch the cross inequalities. What was checked before the port (the routes that do not
   work): `plans_2026-11-12/odd_prime_two/`'s margin `7/1000` (the odd sector without its pole term at `11/5`) does not cover
   the pole term, whose sharp Cauchy–Schwarz bound is `2(sinh a − a)∫g² = 0.01396 ∫g²` at level 2 (`a = ½ log 2`); and from
   the sealed even sector alone, for odd `g`, `g − g(· − r)` is even about `r/2`, so even positivity at the larger level gives
   `W(g) ≥ B(g, g(· − r))`, not `W(g) ≥ 0` (by hand): the two sectors are separate constraints at each level.

RH implies `StatPos` at every length (`RH.LevinsonEquiv.statPos_of_rh`), so the door's hypotheses are equivalent to RH in Lean.

## The Yang–Mills submission against this step (read, not wired)

`yangmills_ym/…/YM/OS/Flow.lean` (`symmetrical`, `enough`, `contract`), read end to end: on the Hilbert space of a
reflection-positive kernel the time translations `T_t` satisfy `⟨T_t p, T_u q⟩ = ⟨p, T_{t+u} q⟩` and have bounded orbits, and then
`‖T_t p‖² = ⟨p, T_{2t} p⟩ ≤ ‖p‖ · sup_s ‖T_s p‖` gives `‖T_t p‖ ≤ ‖p‖`: a contraction from positivity on a translation-invariant
half-space plus a bound. `Cross` is also a contraction between two copies exchanged by a symmetry (the reflection about the
midpoint of `[0, L']`). What the argument needs and the Weil form does not supply:
* a domain that is positive and invariant under the translations. Here positivity is known on a window of length `L`, which
  translation moves; on all lengths it is RH;
* the Weil form's reflected pairing `W(θu, v)` is not positive (`W(θu, u) = ¼[W(u + θu) − W(u − θu)]`, the even form minus the
  odd form), so the half-line with the reflected form is not the positive domain either (as `door_cascade` found: the
  reflection is the grading);
* the bound: `W(u, u(· − t))` bounded in `t` is the prime number theorem's error term at RH strength (the pole's `e^{t/2}` is
  cancelled by the primes near `e^t`; classical, by the explicit formula, not in Lean).
The same doubling works for the symmetrised translations `C_s = ½(τ_s + τ_{−s})` (the Hecke operators on windows, multiplier
`cos(γ s)`), since `C_s² = ½(C_{2s} + 1)`: on a positive invariant domain bounded orbits give `‖C_s‖ ≤ 1`. Not written in Lean:
there is no domain to apply it to. The positivity calculus (`NNKernel`, Kolmogorov) applies to `weilSB` once `StatPos` holds; the
kernel statement (`StatPos L ↔ NNKernel` on `IsBump 0 L`) is not written (it needs the Gram form of `weilS_quad` for finite sums).

## Not done

`door_h3_level_two/EvenTrial.lean` is not a row of the module list (nothing here imports it). The discrete (Toeplitz) recursion itself (prediction errors `E_k`, reflection coefficients) is not in Lean: the step is stated
for whole intervals. No density statement joins B-spline spans (the run) to `StatPos`. Not frozen.
