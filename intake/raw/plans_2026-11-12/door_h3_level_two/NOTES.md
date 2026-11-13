# The door's H3 at ζ level 2: the bottom of `qWeil 2` is in the even sector

Seven files (namespace `RH.DoorH3`), each compiled at the pin by `test.sh` against `.lake/intake_build/` (oleans written to
`.lake/intake_build_h3/`), in the order Parity, Fourier, LevelTwoForm, Bounds, OddSector, Certificate, EvenTrial. Every `.out`
has no errors and no warnings; every printed theorem depends on `[propext, Classical.choice, Quot.sound]`. No `sorry`, no
`native_decide`; the rational checks are `decide +kernel`. Sealed inputs: `archKernel_zero_gt_sharp` (`k(0) > −5.381`) and
`archKernel_zero_lt_sharp` (`k(0) < −5.356`); intake inputs: `Prop41`, `ArchLevy` (`levyW_hasSum`), `WireConnes`.

## What is proved (Lean)

| statement | what it says |
|---|---|
| `qWeil_symm`, `qWeil_neg_neg` | for `x > 1`, `qWeil x` is symmetric and `qWeil x (−m) (−n) = qWeil x m n` (from `specialQ_qWeil`) |
| `qForm_split` | `v·Q_N v = e·Q_N e + o·Q_N o`, `e`, `o` the even and odd parts of `v` (`x > 1`) |
| `odd_part_le`, `even_trial_of_oddBound` | with `OddBound x c` and `lamStar x < c`: near-minimisers have odd part `≤ excess/(c − lamStar x)`; even unit vectors reach below `lamStar x + ε` for every `ε > 0` |
| `hasSum_conj_mul_fourierCoeffOn` | polarised Parseval on `(a, b]` |
| `hasSum_phiV`, `hasSum_coef` | for `f = Σ v_j U_j` and `0 ≤ y ≤ L`: `Φ(y) = Σ_k 4L‖f̂_k‖² cos(πky/L)`, `f̂_k` the Fourier coefficients on `(0, 2L]`; `Σ_k ‖f̂_k‖² = v·v/(2L)` |
| `form_two`, `form_two_ge` | at `x = 2` the prime comb drops (`Φ(log 2) = 0`); `4L Σ_k ‖f̂_k‖²(c₀ + ω_k/2 + π_k) ≤ v·Q_N v` for any bounded `c₀ ≤ c_L`, `ω_k ≤ W_k = ∫₀ᴸ w(1 − cos(πk·/L))`, `π_k ≤ p_k = ∫₀ᴸ 2cosh(y/2) cos(πky/L)` |
| `levyW_eq`, `levyW_ge`, `levyW_le` | `w(y) = 1/(2sinh(y/2)) + 1/(2cosh(y/2))`; `1/y + 1/2 − y/24 − y²/16 ≤ w(y)` on `(0, 2]`, `w(y) ≤ 1/y + 1/2 − y/26` on `(0, 1]` |
| `Cin_ge`, `Cin_le`, `Si_ge`, `levyCos_ge`, `poleCos_eq` | Taylor bounds for `Cin`, `Si`; `W_k ≥ Cin(π|k|) + R_k` (`R_k` closed); `p_k = 4 sinh(L/2)(−1)^k/(1 + 4(πk/L)²)` |
| `coef_odd_psi`, `coef_odd_zero`, `gram`, `cs_bound` | for odd `v`: `‖f̂_{±k}‖² = (∫ hψ_k)²/(4L²)` (`h = Im f`, `ψ_k` = cos for odd `k`, sin for even `k`), `‖f̂_0‖² = 0`; the Gram matrix of `ψ_1, ψ_2, …` is `L(½δ + B/π)`; Cauchy–Schwarz against a Gram certificate |
| **`oddBound_two`** | **`OddBound 2 (15267/312500)`: every odd `u` (`u (−i) = −u i`) on every `{−N, …, N}` has `0.0488544 · u·u ≤ u·Q_N u`, `Q = qWeil 2`** |
| **`v0_energy`** | `v₀ = (−3/8, 1, −3/8)` (even): `v₀·Q_1 v₀ < 0.0488544 · v₀·v₀` (rigorous Rayleigh bound `≤ 0.041847`) |
| **`lamStar_two_lt`** | `lamStar 2 < 15267/312500` |
| **`even_trial_two`** | for every `ε > 0` an even unit `u` on some `{−N, …, N}` with `u·Q_N u < lamStar 2 + ε`: the energy half of H3 at `x = 2` |
| **`odd_part_two`** | `15267/312500 − lamStar 2 > 0` and `(15267/312500 − lamStar 2)·o·o ≤ v·Q_N v − lamStar 2 · v·v` for every `v` |

So the odd sector's infimum is at least `0.0488544` and the form's bottom `lamStar 2` is below it: no odd vector, and no
sequence of nearly odd vectors, reaches the bottom; every near-minimiser is nearly even.

## How the odd bound is proved

Since `f` vanishes off `[0, L]`, its autocorrelation on `[0, L]` is that of the period-`2L` extension, so the door's form at
level 2 is diagonal in that Fourier basis: `v·Q v = 4L Σ_k ‖f̂_k‖² d_k`, `d_k = c_L + W_k/2 + p_k` (only `≥` is used for the Lévy
part). Rational lower bounds `δ_k ≤ d_k` (`c₀ = −149257/125000`; `Cin(kπ)` from `cinTab`, `k ≤ 7`; `R_k`, `p_k` from closed forms
with `π ∈ (3.141592, 3.141593)`, `log 2 ∈ (0.6931471803, 0.6931471808)`, `√2 ∈ (1.41421356, 1.41421357)`) are constant
`δ_t = 502017/625000` for `|k| ≥ 7`. For odd `v`, `Σ_k ‖f̂_k‖² δ_k = δ_t v·v/(2L) − Σ_{k=1}^{6} m_k(‖f̂_k‖² + ‖f̂_{−k}‖²)`,
`m_k = δ_t − δ_k`, and the low modes are bounded through Cauchy–Schwarz by the matrix inequality `Γ ⪯ λ' M⁻¹` (`Γ` the Gram
matrix of `ψ_1 … ψ_6` over `L`, `λ' = 1947/2500`), certified by an exact `LDLᵀ` of `F − tG` at both ends of `t = 1/π`
(`cert_ldl_t0`, `cert_ldl_t1`; positive pivots), the form being affine in `t`. Result `2(δ_t − λ') = 15267/312500`.

Data: `gen_cert.py` (exact `Fraction` arithmetic, standard library) writes `cert_data.txt` and `cert_lean.txt` (the `certF`,
`certG`, LDL blocks, pasted verbatim into `Certificate.lean`).

## Numbers against the measurement

`door_ground_states` (J = 64 Legendre, x = 2): even `μ₁ = 1.33·10⁻³`, odd `μ₁ = 7.31·10⁻²`. Here: odd sector `≥ 0.0489`
(proved; the same Fourier method with exact `d_k` gives 0.0568 at `K = 5` and converges to 0.073 as `K` grows); even trial vector
`v₀` Rayleigh `≤ 0.0418` (proved; its true value is 0.00757). The Fourier-diagonal matrix reproduces the receipt's spectra
(even 0.00132, odd 0.0753 at `N = 80` in the `U_n` basis).

## What remains of H3 at level 2

H3 also asks the even trial vectors to be close to the door's ground state `ξ` (`Σ_j (extZ u j − ξ j)² < ε²`). That needs a
ground state: H2 at level 2 (a gap `δ > 0` above `lamStar 2` on `ξ^⊥`) and the existence of `ξ` in `ℓ²`. Given H2,
`odd_part_two` and `even_trial_two` show the near-minimisers are nearly even and approach `ξ` up to sign; this step is not
formalised. Other levels: the same method applies at any `x ≤ 2` with no prime in the window; above 2 the prime comb adds
`−Λ(n)n^{−1/2} cos(πk log n/L)` to `d_k`.

Not frozen; nothing in `dag/` or `intake/MANIFEST.md` touched.
