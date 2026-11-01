# counting/ — the thermal / counting picture of RH, chased in Lean (2026-11-01)

Tom: "is A just the flip rate of temperature and prime just half flips, maybe lined-up half flips where the prime
resonance come from", "is Riemann just counting how many blackholes can be aligned half flips", "chase all of this".

`Counting.lean` compiles at the pin (`lake env lean`, 0 errors, 0 warnings), has **no `sorry`**, and uses no
`axiom`/`native_decide`/`#eval`/`unsafe`/`extern`/`implemented_by`/`partial def`. Every headline theorem prints
`[propext, Classical.choice, Quot.sound]` (19 checked, list below). Intake only: not a module, not sealed, not in the
ledger, nothing committed.

## What is proved (all sorry-free)

**A. Thermal throat** (`RH.Counting.A`)
- `throat_eq_thermal`, `throat_is_thermal`: the sealed `⟨ξ, U_x ξ⟩ = 1/√cosh x` equals `thermal (1/4) x = (cosh x)^(-2h)`, h = 1/4.
- `cosh_eq_neg_I_mul_sinh_add` (cosh z = −i sinh(z + iπ/2)), `sinh_add_half`, `cosh_add_half`, `cosh_add_pi_I` / `sinh_add_pi_I`
  (full shift iπ is a sign flip), `two_half_flips` (two half shifts = one flip, from the half-shift identities).
- `thermal_even`, `thermal_pos`, `thermal_zero`.

**B. Thermal floor = smooth zero density** (`RH.Counting.B`)
- Continuity of `digamma` on Re > 0, of `archKernel`; `phase t = ∫₀ᵗ ½ Re ψ(¼+is/2) ds`, `theta t = phase t − (t/2) log π`
  (globally continuous, C¹ — not `Complex.arg`, which jumps).
- `theta_hasDerivAt`, **`archKernel_eq_two_thetaDeriv : archKernel τ = 2 * deriv theta τ`** for every τ; `theta_zero`; `theta_odd`
  (via `digamma_conj` from `deriv_conj_conj`).
- **`gamma_eq_polar : Γ(¼+it/2) = ‖Γ‖ · exp(i(θ(t) + (t/2) log π))`** — this is what makes `theta` the Riemann–Siegel phase
  (proved by an ODE argument: `Γ e^{-iΦ} e^{C}` has derivative 0, `C = ∫ ½ Im ψ`).
- `theta_eq_rsTheta_add_int`: `θ t = rsTheta t + 2πk`, k ∈ ℤ — `theta` is a continuous branch of the sealed Kerr `rsTheta`.
- `Door2Verbatim` (B′): Door 2's Part B (`primeSym`, `weilKernel`, `autocorr_fourier`, `primeComb_fourier`, `weilForm_fourier`) copied
  verbatim (intake files are not modules; one cross-reference renamed). It compiles here, so it is checked, not assumed.
- `weilKernel_eq_two_thetaDeriv`; **`weilForm_thermal : weilForm x g = (2/π) ∫₀^∞ ĝ² (θ′ − P_x)`** (window of level x, pole moment 0);
  `weilForm_floor_sub_flips : weilForm = floorTerm g − flipTerm x g` (integrability of both pieces proved);
  **`rh_iff_floor_ge_flips : RiemannHypothesis ↔ ∀ x>1, ∀ pole-free window g of level x, flipTerm x g ≤ floorTerm g`** (via sealed
  `leaf_iff_photonFree`).

**C. Hardy's flip function** (`RH.Counting.C`)
- `completedRiemannZeta_critical_im`: Λ(½+it) is real. `Zr t := Re Λ(½+it)`, `Zr_eq`, **`Zr_even`** (flip-symmetric),
  **`zeta_critical_zero_iff : ζ(½+it) = 0 ↔ Zr t = 0`**.
- Beyond the brief: `gammaℝ_critical : Γℝ(½+it) = A(t) e^{iθ(t)}` with `A = π^{-1/4}‖Γ(¼+it/2)‖ > 0`; Hardy's `Z`:
  `hardy_real : e^{iθ} ζ(½+it) = Z(t)` is real; `zeta_critical_polar : ζ(½+it) = e^{−iθ} Z(t)`; `Zr_eq_amp_mul_hardyZ : Zr = A·Z`;
  `zeta_critical_zero_iff_hardyZ`. So ζ on the line is a pure phase `e^{−iθ}` (the thermal floor) times a real flip function.

**D. Counting** (`RH.Counting.D`)
- `zerosUpTo T`, `onLineUpTo T`, `N T`, `N₀ T` (`Set.ncard`, **distinct** nontrivial zeros, 0 < Im ρ ≤ T).
- `zerosUpTo_finite` (sealed `finite_zeros_of_isCompact` for ξ on a closed ball + `xi_zero_iff`; no Hadamard needed), `N₀_le_N`.
- `rh_iff_strip` (Mathlib RH ↔ every zero in the open strip has Re = ½, via sealed `Hub.leaf_iff_mathlibRH`, `xi_one_sub`).
- **`rh_iff_count : _root_.RiemannHypothesis ↔ ∀ T > 0, N₀ T = N T`** (Mathlib's `RiemannHypothesis`; uses `xiZero_im_ne_zero` and `xi_conj`
  to reduce to the upper half plane).
- **`even_off_line : Even (N T − N₀ T)`** (new): off-line zeros come in mirror pairs ρ ↔ 1 − ρ̄ (sealed `reflect`), a fixed-point-free
  involution on a finite set.

Axiom lines (scratch copy of the file with `#print axioms`, since deleted): `throat_is_thermal`, `two_half_flips`, `cosh_add_pi_I`,
`archKernel_eq_two_thetaDeriv`, `theta_odd`, `gamma_eq_polar`, `theta_eq_rsTheta_add_int`, `weilForm_thermal`,
`weilForm_floor_sub_flips`, `rh_iff_floor_ge_flips`, `completedRiemannZeta_critical_im`, `Zr_even`, `zeta_critical_zero_iff`,
`hardy_real`, `zeta_critical_zero_iff_hardyZ`, `zerosUpTo_finite`, `rh_iff_strip`, `rh_iff_count`, `even_off_line` all:
`[propext, Classical.choice, Quot.sound]`.

## Remaining sorries
**None.** The finiteness lemma the brief expected to be a marked `sorry` was available directly (`finite_zeros_of_isCompact` + `xi_zero_iff`).

## Not done (stated, not formalised)
- Riemann–von Mangoldt `N(T) = θ(T)/π + 1 + S(T)` is a docstring remark only. It is the natural next node: the argument principle (sealed
  `RH_ArgumentPrinciple_*`) on the rectangle, with `gamma_eq_polar` already giving the exact Γ-factor phase change `θ(T)` along `Re s = ½`.
  It needs multiplicities (`N` here counts distinct zeros; the two agree unless a zero is multiple) and a continuous-argument definition of `S`.
- The 41 percent figure (Selberg positive proportion, Levinson 1/3, Conrey 40.77 percent, ~41 percent after Bui–Conrey–Young) is a docstring remark only.
- Hardy's Z being even, `A` even, and the sign-change count of `Z` are not proved.
- No `lake build`, no seal, no ledger row, no `statements.lock` entry (intake only).

## Interpretation versus theorem (honest)
| Tom's statement | In Lean |
|---|---|
| "A is the flip rate of temperature" | **Theorem:** `archKernel = 2 θ'`; `θ'/π` is the smooth zero density; `θ` is the phase of the Γ-factor on the line (`gamma_eq_polar`). **Interpretation:** that `θ'` is a "temperature flip rate". The Unruh/Bisognano–Wichmann β = 2π story is docstring only. What is proved is the shape: the throat correlator `(cosh x)^(-1/2)` and the KMS-style half-shift `cosh z = −i sinh(z + iπ/2)`. |
| "prime = half flips" | **Theorem:** the Weil form is exactly `floor − (prime sum)` (`weilForm_floor_sub_flips`) and RH is exactly "floor ≥ prime sum on every pole-free window" (`rh_iff_floor_ge_flips`). **Interpretation:** each cosine `cos(τ log n)` is a "half flip". A cosine is a rotation, not a sign flip; the sign flips live in Hardy's Z (`Zr` changes sign at odd-order zeros). |
| "lined-up half flips are the resonance" | **Not formalised.** It reads as: `P_x(τ)` is large only when `τ log n ≈ 0 mod 2π` for many n at once. That is a Diophantine statement about `P_x`; nothing here bounds `P_x`. |
| "Riemann is counting how many can be aligned" | **Theorem:** `rh_iff_count` (RH ⇔ N₀ = N for all T) and `even_off_line` (misaligned zeros come in mirror pairs). This is a true restatement of RH. |

## Verdict
The picture is **structurally right and now Lean-checked in its algebraic skeleton**: the arch kernel is exactly twice the
phase velocity of the Γ-factor (a global C¹ branch, tied to the sealed `rsTheta`), ζ on the line is `e^{−iθ}` times a real,
even flip function, the Weil form is exactly thermal floor minus prime sum, and RH is exactly "the floor is never beaten"
(equivalently, "every zero up to every height is aligned"). It is **not progress toward RH**: `rh_iff_count` is a logical
restatement (finite counts plus the pairing already in the sealed `isNontrivialZero_reflect`), and `rh_iff_floor_ge_flips`
is the known photon-free positivity in new notation (the only new input is the identification `k = 2θ'` and the continuous branch).
Neither bounds the prime sum, which is the whole difficulty; "lined-up half flips" would have to be turned into such a bound.
Cheapest high-value follow-up: formalise Riemann–von Mangoldt with the sealed argument principle, which makes `θ(T)/π` literally
the thermal floor of the zero count and `S(T)` literally the prime half-flip fluctuation.

## Process notes
- Checked with `lake env lean intake/raw/plans_2026-11-01/counting/Counting.lean` one file at a time (about 6 s); no `lake build`.
  The post-bash hook printed pre-existing `LOCK: Theorems/... not in statements.lock` lines for unit 26 / Nov 01 theorems; unrelated
  to this folder, and not touched.
- Imports: `Mathlib` plus sealed `Theorems.*` oleans and `Vendor.Nov01.WeilBridge` / `ConnectWeil` (Door 2's own list).
