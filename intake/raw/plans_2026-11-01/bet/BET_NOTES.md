# BET_NOTES: split the Weil form by frequency (2026-11-01)

Tom: "why don't you test your bet in lean and see". File: `Bet.lean` (this folder). It compiles with `lake env lean`
(no errors, three linter warnings), contains **no `sorry`**, and every theorem listed below depends only on
`[propext, Classical.choice, Quot.sound]` (`#print axioms`, scratch copy of the file, deleted afterwards). Door 2's
Fourier identity is copied verbatim into `RH.Bet.D2` (intake files cannot import each other). It uses the sealed
`archKernel_ge_partial`, `archKernel_zero_gt2`, `plancherel_window`, `integrable_cosTransform_sq` and the
Vendor `ConnectWeil` / `WeilBridge` lemmas.

## Verdict

**The bet fails, and fails exactly where it was feared.**

* S1 is true, provable, and has an explicit threshold. It is the *easy* part.
* S3, as stated, is **equivalent** to photon-free positivity at that level (proved). So the split removes nothing.
* S2 in the only form that could close the argument (a leakage constant `U_T ≥ (κ/m) L_T`) is **false** (proved):
  one fixed smooth even photon-free window violates it for every level `x ≥ e^8` and every cut `T ≥ T₀`, with `T₀`
  independent of `x`. The reason is the one in the brief: `T(x)` is astronomically large, so windows of support
  `log x / 2` *can* put essentially all their energy below `T(x)`. The uncertainty principle is true but its
  constant is `e^{-2Tℓ}`, hopelessly smaller than the `O(1/log T)` that is needed.
* So S1 + S2 do **not** leave a statement smaller than RH. What is left is S3 = photon-free positivity, now
  restricted to the "low-frequency" subspace `ĝ ⊂ [0, T(x)]`, whose effective dimension is `~ T(x) log x / π`
  (about `10^5` at `x = 2`, `10^34` at `x = 100`).

## 1. Frequency-split identity (proved)

`IR x T g = (1/π)∫_{(0,T]} ĝ² (k − 2P_x)`, `UV x T g = (1/π)∫_{(T,∞)} ĝ² (k − 2P_x)`.

* `integrableOn_sq_weilKernel`: `ĝ²·(k − 2P_x)` is integrable on `(0,∞)` (the integrability that sat inside
  Door 2's proof, now exported).
* `weilForm_split`: for a window of level `x` with zero pole moment and any `T ≥ 0`, `weilForm x g = IR x T g + UV x T g`.
* `UV_tendsto_zero`, `IR_tendsto_weilForm`: for each fixed window `UV_T → 0` and `IR_T → W_x(g)` as `T → ∞`.
  Fixed windows carry no information at high frequency; in particular `W_x(g) = lim_T IR_T(g)`.

## 2. S1, UV dominance (proved), explicit `T(x)`

* `termK_ge_half`: for `n + 1/4 ≤ τ/2`, `termK n τ ≥ 1/(2(n+1))` (Lorentzian estimate `a ≤ s ⟹ 1/a − a/(a²+s²) ≥ 1/(2a)`).
* `archKernel_ge_log`: **`k(τ) ≥ −5.39 + ½ log(τ/2)` for all `τ > 0`.** Proof: sealed `archKernel_ge_partial`
  with `N = ⌊τ/2⌋`, the half-harmonic bound above, `log(N+1) ≤ H_N`, and the sealed `k(0) > −5.39`.
  (The true growth is `log(τ/2π)`; the ½ is the price of the cheap estimate. Taking the exact coefficient would
  need a sharper Lorentzian sum; it does not change the verdict.)
* `abs_primeSym_le`: `|P_x(τ)| ≤ S(x) := Σ_{n≤x} Λ(n)/√n`.
* **`Tcut x = 2·exp(10.78 + 4·S(x))`**, and `S1_uv_dominance`: `τ ≥ Tcut x ⟹ 2P_x(τ) ≤ k(τ)`; more precisely
  `weilKernel_ge_mLow`: for `τ ≥ T`, `k − 2P_x ≥ m_x(T) := −5.39 − 2S(x) + ½ log(T/2)`, and `m_x(T(x)) = 0`.
* `weilKernel_ge_floor`: on all `τ ≥ 0`, `k − 2P_x ≥ −κ(x)`, `κ(x) = 5.39 + 2S(x)` (the IR floor; sharp at `τ = 0`
  where `P_x(0) = S(x)` and `k(0) ≈ −5.37`).
* `Sx_le`: `S(x) ≤ 2√x·log x`, so `T(x) ≤ 2 exp(10.78 + 8√x log x)` (rigorous; the prime number theorem gives
  `S ~ 2√x`, i.e. `log T(x) ~ 8√x`. Tom's estimate `e^{4√x}` is the sharp-coefficient value; we lose a factor 2
  in the exponent).

Numbers (computed outside Lean from the definition of `S`, Python on the integers; these are not Lean facts):

| x | S(x) | log10 T(x) | ℓ = ½ log x | log10 of c = Tℓ | κ(x) |
|---|---|---|---|---|---|
| 2 | 0.49 | 5.8 | 0.35 | 5.4 | 6.4 |
| 10 | 3.54 | 11.1 | 1.15 | 11.2 | 12.5 |
| 100 | 16.9 | 34.3 | 2.30 | 34.7 | 39.2 |
| 1000 | 60.5 | 110.1 | 3.45 | 110.6 | 126.4 |
| 10^4 | 197.5 | 348.0 | 4.61 | 348.7 | 400.3 |

## 3. S3 is photon-free positivity (proved)

`Kneg x τ = max(2P_x − k, 0)`, `Kpos x τ = max(k − 2P_x, 0)`, `PFAt x` = photon-free positivity at level `x`.
`S3 x T := ∀ photon-free window g of level x, ∫_{(0,T]} ĝ² Kneg ≤ ∫_{(0,∞)} ĝ² Kpos`.

* `weilForm_posneg`: `W_x(g) = (1/π)(∫_{(0,∞)} ĝ² Kpos − ∫_{(0,∞)} ĝ² Kneg)`.
* `S3_of_pfAt`: `PFAt x ⟹ S3 x T` for every `T ≥ 0`.
* `pfAt_of_S3`: if `T ≥ Tcut x` then `S3 x T ⟹ PFAt x` (S1 makes `Kneg = 0` above `T`, so the left side is the
  whole negative energy).
* **`S3_iff_pfAt`**: for `T ≥ Tcut x`, `S3 x T ↔ PFAt x`. And `photonFree_iff_S3`:
  `PhotonFreePositivity ↔ ∀ x > 1, S3 x (Tcut x)` (the sealed definition).
* Local version (right side also over `(0,T]`): `IR_nonneg_iff_local` says it is `0 ≤ IR_T(g)`; with `UV ≥ 0` (S1)
  `pfAt_of_IR_nonneg` shows `IR_T ≥ 0` on photon-free windows is *sufficient* for `PFAt x`. It is a priori stronger.
  (Not claimed equivalent. By §5 below, on concentrated windows the gap between `W` and `IR` is negligible, so
  it is nearly equivalent in practice.)

This confirms the known risk precisely: unquantified S3 is the whole problem, with nothing removed.

## 4. S2, what is needed, and why it is false

**What the bet needs (stated and used in Lean).** `weilForm_ge_energy`: for a photon-free window and any `T > 0`,

`π·W_x(g) ≥ m_x(T)·U_T(g) − κ(x)·L_T(g)`, `U_T = ∫_{(T,∞)} ĝ²`, `L_T = ∫_{(0,T]} ĝ²`.

`LeakAt x T` := every photon-free window of level `x` has `κ(x) L_T ≤ m_x(T) U_T`, i.e. `U_T ≥ (κ/m) L_T`.
`pfAt_of_S1_S2`: `LeakAt x T ⟹ PFAt x` (for `T > 0`). This is the full content of "S1 + S2 ⟹ RH at level x";
it is proved, so the reduction is sound. Note `κ/m` is not small: at `T = T(x)^2` it is `~ 0.97..0.997`
(Python: x = 10, 100, 1000), and `κ/m ≈ 2κ/log T` only decays like `1/log T`. The window class is compactly
supported in `[−ℓ, ℓ]`, `ℓ = log x / 2`, in the angular normalisation `ĝ(τ) = ∫ g cos(τ w)`.

**Is such a bound true in the abstract?** For fixed `(ℓ, T)` and the class "supported in `[−ℓ, ℓ]`", the best constant is
`inf U_T/L_T = (1−λ)/λ` where `λ` is the top eigenvalue of the time-band limiting operator on `L²[−ℓ,ℓ]`
(kernel `sin(T(w−w'))/(π(w−w'))`, Slepian's `c = Tℓ`). It is positive: a Hilbert-Schmidt operator whose
eigenvalue 1 would produce an entire function with compact support. (Classical; not formalised.) So a leakage
bound *does* exist for each `(x,T)`. It is just useless:

* Slepian / Fuchs asymptotics (cited, not checked in Lean): `1 − λ_n(c) ~ √π 2^{3n+2} c^{n+1/2} e^{−2c} / n!` as `c → ∞`.
  Even functions are `n` even; the pole-moment condition is one linear constraint, so by min-max the photon-free even
  sector still reaches at least `λ_2`. Hence `inf U_T/L_T ≲ 128 √π c^{5/2} e^{−2c}` (up to smoothing, which only
  costs an arbitrarily small amount since smooth windows are dense in `L²[−ℓ,ℓ]`).
* Required constant: `κ/m = O(1)` (about 1 at `T = T(x)^2`).
* With `c = T(x)·log x / 2`: `log10 c = 5.4` at `x = 2`, `34.7` at `x = 100`, `110.6` at `x = 1000`.
  So the true leakage constant is `e^{−2c}` with `c ≥ 10^5`, against a requirement of about 1.
  The comparison fails by a factor `e^{c}` and no improvement of `T` (taking it larger) helps: increasing `T` increases `c`.
* Landau-Widom: the number of prolate eigenvalues in `(ε, 1−ε)` is `(1/π²) log((1−ε)/ε) log c + o(log c)`; the number
  above `1/2` is `(2/π) c + O(log c)`. So the space of windows whose energy is `1 − ε` inside `[0, T]` has dimension
  `≈ (2/π) T ℓ = T log x / π`: `~ 1.5·10^5` at `x = 2`, `~ 10^{34.5}` at `x = 100`. The "UV tail" is a codimension-zero
  nothing in this regime; the whole problem lives on an enormous low-frequency space.

**What is proved in Lean (no analysis beyond Plancherel and integrability).**

* `no_uniform_leakage`: for any nonzero window `G` and any `c > 0`, eventually in `T`, `U_T(G) < c·L_T(G)`.
  (No leakage constant independent of `T`.)
* **`energy_violation`**: for a nonzero window `G`, there is `T₀` (depending on `G` alone) such that for **all `x` and all
  `T ≥ T₀`**, `m_x(T)·U_T(G) < κ(x)·L_T(G)`. Proof: `m_x(T)·U_T ≤ ∫_{(T,∞)} ĝ²(k + 5.39) → 0` because `ĝ² k` is integrable
  (this gives the *rate* `U_T = o(1/log T)` without any Fourier decay estimate), while `κ L_T → κ π∫G² > 0`.
* `exists_photonFree_window` (`B1`, `B2`, `G0 = M(B2)·B1 − M(B1)·B2`, smooth even bumps, `M` the pole moment):
  a nonzero photon-free window exists at every level `x ≥ e^8`. Explicit and sorry-free.
* **`bet_S2_fails`**: there is `T₀ > 0` such that for every `x ≥ e^8` and every `T ≥ T₀`, `¬ LeakAt x T`.
  Combined with `pfAt_of_S1_S2`: **S1 + S2 can never certify photon-free positivity at any level `x ≥ e^8`
  when the cut is `≥ T₀`**, and since `T(x) ≥ 2e^{10.78} ≈ 9.6·10^4` always (`S ≥ 0`), this covers every cut S1 allows
  as soon as `T(x) ≥ T₀`.

**Honest limit of what Lean shows here.** `T₀ = T₀(G0)` is an existence statement (a limit), not a number. I did not
compute it. Heuristically, `ĝ0` for these Gevrey-type bumps has tail beyond `τ ~ 10^3` already far below `10^{-100}`, so `T₀`
should be well below `9.6·10^4`; but that is not certified. What *is* certified is that every `x` with `T(x) ≥ T₀`
(all large `x`; `T(x) → ∞` with `S(x) → ∞`, the divergence of `S` is not proved here) is covered. Also, `¬ LeakAt` refutes
the *sufficient condition* `pfAt_of_S1_S2`; it does not say `PFAt x` is false (it is true for `x ≤ 17/10`, sealed, and expected
true). The crude floor `−κ` is attained only at `τ ≈ 0`, where photon-free windows are suppressed (`g = Qh ⟹ ĝ = (1/4+τ²)ĥ`),
so a *weighted* IR estimate could hold even though the unweighted one fails; but then the content is the photon gap itself,
i.e. S3, not an uncertainty principle.

## 5. Why nothing smaller is left

* S1 says: negativity of `k − 2P_x` lives only in `τ < T(x)`. (A zero at height `> T(x)` cannot be seen at level `x`.)
  True and now Lean-checked, but `T(x)` is `10^6` already at `x = 2`.
* For any fixed window `W_x(g) = lim IR_T(g)` (`IR_tendsto_weilForm`): after the cut, the UV remainder is a vanishing
  perturbation on the windows that matter. The restricted form on `ĝ ⊂ [0,T(x)]` has effective rank `~ T(x) log x/π`.
* The leakage inequality is exactly what would turn "restricted to low frequency" into "small perturbation". It is false.
  So the reduction path is: RH(level x) ⟺ S3 ⟺ positivity of the IR-truncated form on a space of dimension `~10^5`..`10^{34}`.
  This is not smaller than RH in any useful sense. At `x = 2` it is finite and *conceivably* checkable (dimension
  `1.5·10^5`), but it does not scale in `x` (dimension `~ exp(8√x)`).
* **Net:** the bet has been tested; S1 holds, S2 does not, and S3 is the problem. The one thing the experiment
  adds is a clean formulation: `PhotonFreePositivity ↔ ∀ x > 1, S3 x (Tcut x)` and the proof that no energy-only leakage
  argument can bridge S1 to S3.

## 6. Tom's Brandt UV/IR material (read-only; asked to say what applies)

None of these supplies S1, S2, or the IR inequality for the Weil form. They are graph-level (15-vertex Brandt module
`B2(167)`) splits; the Weil split above is in a continuous frequency `τ`. Item by item:

1. `intake/raw/thesis_other/experiments/sage/ch15_ym/246_brandt_gj_thermal_uv_split.sage`. It splits the resolvent
   `K = (β*I − B_q)^{-1}` into core/shed vertex blocks (shed hard-coded as `{0,11,12}` at `q=2`, a placeholder `[0]`
   at `q=3`, and "first 3 vertices (approximation)" for the tower) and reports `‖K_bridge‖/‖K_core‖ < 0.01`.
   This is a split in *position* (vertex subsets), not in spectral frequency, and the smallness of the bridge block is
   what a Neumann series gives when `β* = 137.036` (or `9.97`) is large compared to the degree `q+1`; it is not a UV
   dominance or uncertainty phenomenon. It supplies no analogue of S1 (no threshold above which a kernel is
   pointwise positive: here `K` is positive on the whole spectrum because `β* > q+1`, so there is no IR region at all),
   none of S2 (no time/frequency localisation, no window class), and no IR inequality.
2. `intake/raw/thesis_rh/Riemann Hypothesis as Vacuum Stability -- The Confluence on B2(167).md`, §6.2: `L = 3I − B_2` has a
   one-dimensional kernel at every level (the Eisenstein / photon direction, matched with removal of ζ's pole) and gap
   `≥ (√2 − 1)^2 = 3 − 2√2` on its complement (the Ramanujan / Deligne bound). This is the **finite analogue of
   photon-free positivity** (positivity of `L` off the photon direction): the same structure as `PFAt` (pole moment
   zero) and as the Krein/Hodge-index formulations in `paths/`. It is a *usable analogue of the target statement*, and
   it shows what supplies positivity in the graph case: an external arithmetic input (Deligne's bound for weight-2
   Hecke eigenforms), not a frequency split. For zeta the corresponding input is RH itself. It does not provide
   S1 (no UV region: finitely many eigenvalues, the spectral gap is uniform), S2 (no uncertainty principle needed or
   available), or an IR inequality for the Weil form; its role is to confirm that the photon-free positivity is the
   right object and that in the one case with a proof, the proof is arithmetic, not analytic-leakage.
3. `intake/raw/thesis_rh/lean_rh_final/RHClose/EvolvingBrandtEntropy.lean`. Detailed balance and a dissipation identity for
   reverse relative entropy under symmetric time-dependent edge multipliers on the 15-vertex Brandt graph. Its own
   docstring says it makes no claim about "a UV/IR interpretation, or RH", and its theorems
   (`evolvingBrandt_detailed_balance`, `hasDerivAt_evolvingBrandtWeightedLogBarrier`, `..._nonpos`) are about monotone entropy
   under a rate matrix. Nothing there bears on S1, S2, or the IR inequality.

One weak possible use: the finite Brandt case is a place to test the *shape* of the verdict (a finite spectral
problem where "S3 = PFP" is again tautological and the gap comes from Deligne). I did not pursue it.

## Reproduce

`lake env lean intake/raw/plans_2026-11-01/bet/Bet.lean` (one run, a few seconds). The three warnings are an unused
variable name, an unused hypothesis name and an unused simp argument. `#print axioms` was run on a scratch copy
appended with `#print axioms` lines; the scratch copy was deleted.
