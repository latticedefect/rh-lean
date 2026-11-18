# zero_side_minima — the photon-free minima λ(x) read from the zeros (hint H104, 2026-11-17)

From the H102–H106 read (Tom: "see if there is any number theory and stuff I had worked out for RH that could be useful that got
flattened or disproved in thesis final", "putting stuff in hints is a good idea", "yeah make tasks for all of these and get them in").
Builds on `../zero_model/` (another session's, same day: zero side against prime side on two smooth windows; not repeated).

**Verdict (read this first).** The frame-bound reading holds, and it is already sealed in Lean on the live path's own objects:
`RH.EFBridge.weilForm_eq_onLine_add_offLine` (the form on a window = on-line zero sum + off-line sum) and the door
`RH.EFBridge.riemannHypothesis_iff_offLine_zero` (RH ⟺ the off-line sum vanishes on every pole-free window), with the same
`RH.Thesis.IsWindow`, `poleMoment`, `weilForm` that `RH.Thesis.Transfer.PFLevel` is made of (`Vendor/Whole/Nov05/EFBridge.lean`,
`dag/ROUTES.md`). Everything below computes the on-line sum, i.e. assumes the off-line sum is 0, which is the open input:
**it does not reduce `widen_core_ge_three` and enters no door.** I checked the Lean side only after computing (Tom: "have you
checked what we have and if it intergrates", "not just test this in lean this s not what you were suppsoed to do"). What is left
of use: why level certificates cannot be stacked (§5: the margin falls like `Φ(½ log x)⁴ ≈ x⁹e^{−4πx}`), two corrections that
wait for a receipt (§2 basis resolution, §4 the lock's limit), and numbers for the null-kernel route of §7.

All numbers are quick tests in `scratch/` (not receipts; commands in `scratch/log.txt`). The registered run
`compute/receipts/2026-11-17_zero_side_minima/` (proposal 5f0817713) was stopped before completion on Tom's word; it has no
results, so nothing here is cited on `dag/STATE.md` or `LIVE_PROOF.md`. No Lean in this folder.

## 1. The model
Even windows `g = Σ vᵢ P_{2i}(w/a)` on `[−a, a]`, `a = ½ log x`, widen_budget's basis. On a pole-free window the full Weil form is
`Z(v) = 2 Σ_{γ>0} ĝ(γ)²`, with `ĝᵢ(t) = 2a(−1)^i j_{2i}(at)` (spherical Bessel), pole vector `cᵢ = 2a·i_{2i}(a/2) = ĝᵢ(i/2)`,
`G = a·diag(2/(4i+1))`. widen_budget's photon-free matrix is exactly `A₀ = Z − 2ccᵀ`; so `λ(x) = min Z/G on cᵀv = 0`: the lower
frame bound of the zeros' exponentials `cos(γw)` on the window, cut by the pole. The two sides agreeing is the explicit formula, not
a test.

**The tail.** Zeros `1 … N` alone do not reproduce `λ`: the truncated minimiser uses the missing zeros (scratch `zs.py`: at
`J = 80, x = 3`, `λ_N/λ = 4·10⁻¹²⁰` at `N = 80`, `0.64` at `N = 1500`, and its minimiser has `Z_∞`-value `7100 λ`). Above zero `N`
the zeros are replaced by the smooth density `log(t/2π)/2π`, integrated exactly in the basis (finite Bessel expansion; the
oscillatory moments by their asymptotic series), from `T₀` with `N_s(T₀) = N`. At a prime power `x` one more term is needed: the
zero density's `−(Λ(x)/π√x) cos(t log x)`, the only term of the explicit formula's fluctuation that resonates with `ĝ²`'s frequency
`2a = log x` (Landau's `Σ_{γ≤T} x^{iγ} ≈ −TΛ(x)/2π√x`). Without it `x = 3` is off by `1.6·10⁻³`, with it by `3·10⁻⁶` (scratch,
`J = 20`). This is the one place the primes enter the zero side.

## 2. Q1 — reproduction
Zeros `1 … 3000` (height ≤ 3534, `zetazero`, 45 digits) plus the tail model reproduce widen_budget's prime-side `λ(x)` at
`x = 3 … 10`, `J = 60, 80`, to `|rel| ≤ 8·10⁻⁶` (scratch `zs2_prime.stdout`).
How the tail is bounded: (i) at `J ≤ 80` exactly, by the identity: the true minimiser's tail above zero 3000 is
`vᵀ(Z_∞ − Z_3000)v/λ = 0.31% (x = 3) … 2.2% (x = 10)`, and the smooth model gets it to `≤ 4·10⁻⁴` of itself; (ii) at every `J`,
`N = 1500` against `3000`: `λ` moves by `≤ 4·10⁻⁵` (control C5); (iii) the tail decays like `g(a)²·log T/(πT)`, `g(a)` the
minimiser's value at the window edge, `g(a)² ≈ (2 … 15)λ`.

Because the zero side needs no autocorrelation cache, it runs past widen_budget's `J = 80`:

| x | J = 80 (photon_lock) | J = 120 | J = 160 | J = 160 vs 80 |
|---|---|---|---|---|
| 3 | 9.4510e-4 | 9.4495e-4 | 9.4488e-4 | −0.02% |
| 4 | 9.8549e-8 | 9.8401e-8 | 9.8355e-8 | −0.20% |
| 5 | 3.1263e-12 | 3.1116e-12 | 3.1066e-12 | −0.63% |
| 6 | 8.1821e-17 | 8.0971e-17 | 8.0552e-17 | −1.6% |
| 7 | 1.0528e-21 | 1.0431e-21 | 1.0382e-21 | −1.4% |
| 8 | 1.3682e-26 | 1.3402e-26 | 1.3315e-26 | −2.7% |
| 9 | 1.2765e-31 | 1.2154e-31 | 1.1999e-31 | −6.0% |
| 10 | 1.4144e-36 | 1.3387e-36 | 1.3190e-36 | −6.7% |
| 11 | 1.2186e-41 | 1.0714e-41 | 1.0545e-41 | −13% |
| 12 | 1.2090e-46 | 8.9239e-47 | 8.6322e-47 | −29% |

`J = 120 → 160` still moves `λ` by `0.01%` at `x = 3` and `1.3 … 3.3%` at `x = 9 … 12`. The bases are nested, so every entry is
an upper bound of the window's infimum. photon_lock resolved its ratio `q` in `J`, not `λ` itself: `dag/STATE.md` §3's
"resolved between `J = 60` and `80`" holds for `λ` only at `x ≲ 5`.

## 3. Q2 — which zeros carry λ(x) (`J = 120`, scratch `an2.stdout`)
Share of zero `n`: `sₙ = 2ĝ_min(γₙ)²/λ`.
* **The first zero does not dominate; it is annihilated.** `s₁ = 3·10⁻³` at `x = 3`, `5·10⁻⁷` at 4, … `1.3·10⁻⁴⁵` at 12:
  `s₁/λ = 3 … 15`, i.e. `ĝ_min(γ₁) ≈ (1 … 3)·λ`. The minimiser puts a transform zero within `O(λ)` of `γ₁` (the breathing
  ladder's picture, `2026-11-12_breathing_ladder`, seen here at every level to 12), and likewise at the next few zeros.
* **The weight sits at the zero nearest height `4πx`** from `x = 7` on (largest share at zero #24, 27, 35, 40, 48, 53, heights
  87.4, 94.7, 111.9, 122.9, 139.7, 150.1 against `4πx` = 88.0, 100.5, 113.1, 125.7, 138.2, 150.8); at `x = 3 … 6` a little below
  (#4, 7, 13, 16). `4πx` is twice the decay rate of `Φ` at the window edge (§4: `−Φ′(a)/Φ(a) ≈ 2πx`).
* **Many zeros carry it, more as `x` grows:** half of `λ` needs 3, 8, 8, 12, 10, 17, 14, 25, 18, 25 zeros (by size) at
  `x = 3 … 12`; 90% needs 31, 81, 106, 171, 173, 258, 273, 353, 369, 423; participation ratio 7.6 … 53, close to `N(4πx)` from
  `x = 7`. Zeros above height 3534 carry `0.3% … 2.6%` (the edge tail of §2).

## 4. Q3 — the photon_lock ratio
`q = λ_PF/λ₁ = c₀²/(c₀² + c₁²)` (photon_lock's H3) with `c_k = ĝ_{u_k}(i/2) = ∫u_k cosh(w/2)` for the full form's two lowest
eigenvectors. In the sampling problem those two have a limit:
* `u₀ → Φ/‖Φ‖`, **Riemann's `Φ(u) = Σ (2π²n⁴e^{9u/2} − 3πn²e^{5u/2})e^{−πn²e^{2u}}`, the inverse transform of `Ξ`**: overlap
  `0.99289, 0.99650, 0.99794, 0.99864, 0.99904, 0.99928, 0.99944, 0.99956` at `x = 3 … 10` (`J = 80`, scratch `phi_test.py`).
  `Ξ` vanishes at every zero, so `Φ` cut to the window is near-null; this is the record's "kernel of ξ" (`2026-11-17_kernel_null_overlap`,
  HO1, to `x = 4`: `0.99653`), here to `x = 12`.
* `u₁ → P₁`, the Gram–Schmidt of `Φ″` (transform `−t²Ξ`) against `Φ`: overlap `0.9697 … 0.99748` at `x = 3 … 10`.
* Then `|c₁/c₀| → r∞ = (¼ + m₁)/√(m₂ − m₁²)`, `m_k = ∫t^{2k}Ξ(t)²dt/∫Ξ(t)²dt`: `m₁ = 10.2076`, `m₂ = 299.665`,
  **`r∞ = 0.747979`, `q∞ = 1/(1 + r∞²) = 0.641243`** (the `¼` is `(i/2)²` with its sign: the pole sits at `t = i/2`).
  The measured `|c₁/c₀|` falls `0.7510 → 0.7499` from `x = 6` to 12 and `q` rises `0.63935 → 0.64009`; `q(11), q(12)` are above
  `16/25` and resolved in `J` to `10⁻⁵`. **So `16/25` is not the lock: it is passed near `x ≈ 10.7` on the way to `0.6412`,
  a number fixed by the second and fourth moments of `Ξ²`.** The "4 : 3" is `0.748`, not `3/4`. The approach is slow
  (`q∞ − q = 1.9·10⁻³` at 6, `1.2·10⁻³` at 12); the pole moments approach their limits `|c₀| → ξ(0)/(2‖Φ‖) = 0.8842`,
  `|c₁| → 0.6614` from below (`0.8647`, `0.6487` at `x = 10`). That the limit exists is a reading from overlaps, not a proof.

## 5. Q4 — the law (fits on `x = 4 … 10`, `J = 160`; scratch `law_J160.stdout`)
`λ` falls exponentially in `x`, not in `a`:
* **L1, one constant: `λ(x) ≈ 222·Φ̂(½ log x)⁴`**, `Φ̂ = Φ/‖Φ‖` (rms of `log` residual 0.13, i.e. ±14%, over `x = 4 … 10`).
  Predicts **`x = 11: 9.7·10⁻⁴²`, `x = 12: 7.5·10⁻⁴⁷`**, against the zero side at `J = 160` `1.05·10⁻⁴¹`, `8.6·10⁻⁴⁷` (ratios 0.92,
  0.87; the `J = 160` values are themselves upper bounds still moving 1.6%, 3.3% from `J = 120`). Since
  `Φ(a) ≈ 2π² x^{9/4} e^{−πx}`, this is `λ ∝ x⁹ e^{−4πx}`.
* L2 `C x^b e^{−4πx}`: `b = 9.64`, predicts 1.10, 1.09 of the zero side. L5 with a free rate: `e^{−12.81x}` against
  `4π = 12.566`.
* **Slepian/prolate with a fixed band fails:** concentration in a band `Ω` costs `e^{−2aΩ} = x^{−Ω}`, a power of `x`; fitted,
  it misses `x = 11, 12` by `1.5·10⁴` and `3.4·10⁶` (rms 3.4). A band that fits would have to grow like `x/log x`. (The record's
  prolate negatives, `2026-11-12_prolate_harmonics` and `sturm_commutator`, found the low states prolate-shaped with band near
  `γ₁` but the eigenvalues not prolate; this is why: the ground state is `Φ`, whose cost is its value at the window's edge.)
* The rest of the spectrum keeps the same scale: `λ₀ ≈ 0.30·Φ̂(a)⁴/x⁴` (0.25 … 0.36 at `x = 4 … 12`) and
  `λ₁/λ₀ ≈ (0.5 … 1.0)·(2πx)⁴` (from `Φ″(a) ≈ (2πx)²Φ(a)`), and `λ_PF ≈ q∞λ₁`.
The law is in zero positions alone in the sense that `Φ` is the transform of `Ξ(t) = Ξ(0)Π(1 − t²/γ²)` (Hadamard); `Φ` is
evaluated here by its theta series, not by a product over zeros. The constant (`≈ 220`, and its ±14% level-to-level wobble) is
fitted, not derived; why the exponent is `4` (second order in the edge defect `Φ(a)`, not first) is not derived either.

## 6. What it would do to the record (not done: no receipt)
If a receipt repeats them: `dag/STATE.md` §3's "resolved between `J = 60` and `80`" holds for photon_lock's ratio `q`, not for
`λ` past `x ≈ 5` (§2's table); §7's lock line: the limit is `q∞ = 0.6412` from `Ξ`'s moments, not `16/25` (§4); `LIVE_PROOF.md`
§8: a fixed-band Slepian law fails (§5), the first zero does not dominate (§3), zeros without a tail model do not give `λ` (§1).
The registered generator is `compute/sage/zero_side_minima/zero_side_minima.py` (smoke-tested), proposal committed.

## 7. What this does not say, and where the Lean side is
It presupposes the zeros on the line to 3534 (the off-line sum of the sealed identity set to 0) and uses the smooth density above:
it explains the margins and proves nothing; no level becomes easier. It does say how small each level's certificate margin is and why (`λ ∝ Φ(a)⁴`), and that per-level
certificates cannot be stacked: the margin falls like `e^{−4πx}`. The Lean statements this touches already have a home:
the form on windows as the explicit formula and the kernel of `ξ` as a null vector of the whole-line form (`plans_2026-11-17/real_axis_door/`,
`LocalisedLimit.lean`, being built by another session; doors `RH.Connections.NullWindow.groundState_pairing`,
`riemannHypothesis_of_nearNull_overlap_rate`). This folder's overlaps (§4) are numbers for that door's rate hypothesis; no door
is entered here. What that route lacks is Lean, not numbers: `KernelTransform` (`∫Φ(u)e^{zu}du = ξ(½ + z)`, Riemann's formula) and
the cut-kernel limit (its NOTES §8, steps 2–5).

Record read for this: `dag/STATE.md` §§1–4, 7; `compute/INDEX.md` (searched for zero side, explicit formula, frame, Slepian,
prolate, sampling, per zero, Vandermonde, Φ, Pólya, ξ, kernel, ground state: found `prolate_harmonics`, `sturm_commutator`,
`kernel_null_overlap`, `letter_trial_distance`, `centred_envelope`, `sampled_polya`, `breathing_ladder`); `LIVE_PROOF.md` §8's
photon_lock entry; `thesis_final/14_number_theory/README.md` (032 audit). After computing: `dag/ROUTES.md`, `dag/graph.jsonl`, `dag/routes.jsonl`, `dag/intake_graph.jsonl` (searched for the explicit
formula on windows, `offLineSum`, `NullWindow`), `plans_2026-11-17/real_axis_door/NOTES.md` §8. Not read: `dag/viewer/`, `dag/triage/`.

## Files (`scratch/`)
`zeros.py`, `zeros.json` (zeros 1–3200, 45 digits; zeros 1–30 against LMFDB 2·10⁻³¹) · `zs.py` (zero side without tail model,
with prime side; `prime_J60_80.jsonl`, `an1.py`, `an1.stdout`) · `tail.py` (smooth and resonant tail matrices) · `zs2.py`
(zeros + tail; `zs2_prime.jsonl`, `zs2_zero.jsonl`, `zs2_zero160.jsonl`, `an2.py`, `an2.stdout`) · `shapes.py` (`shapes.stdout`)
· `phi_test.py`, `phi2_test.py`, `xi_moments.py` (§4) · `law.py` (`law_J120.stdout`, `law_J160.stdout`) · `smoke/data/ctl.json` (the
generator's smoke test; not registered values) · `log.txt`. The `.jsonl` outputs were deleted after the summaries (10 MB; they regenerate).
