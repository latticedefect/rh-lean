# zero_side_minima — proposal (registered 2026-11-17, before the registered run)

Hint H104 (`dag/plans/2026-10-26_hints_register.md`; from the read of `new-physics/fresh_start/` against
`thesis_final/14_number_theory/`, Tom: "see if there is any number theory and stuff I had worked out for RH that could be useful
that got flattened or disproved in thesis final", "putting stuff in hints is a good idea", "yeah make tasks for all of these and
get them in"). The photon-free minima `λ(x)` of `dag/STATE.md` §3 (`2026-11-01_widen_budget`, `2026-11-15_photon_lock`) read as
the lower frame bound of the zeros' exponentials on the window `[−a, a]`, `a = ½ log x`, cut by the pole constraint.

## What is known (seen before this registration)
Quick tests in `intake/raw/plans_2026-11-17/zero_side_minima/scratch/` (not receipts; every number below was seen):
* `zs.py`, `zs2.py`: with zeros `1 … 3000` (mpmath `zetazero`, 45 digits) and the smooth Riemann–von Mangoldt density above
  them, plus, at a prime-power level, the one resonant term `−(Λ(x)/π√x) cos(t log x)` of the zero density, the zero side gives
  widen_budget's `λ(x)` to `|rel| ≤ 8·10⁻⁶` at `x = 3 … 10`, `J = 60, 80`. Zeros alone (no tail) do not: the truncated
  minimiser uses the missing tail (`λ_N/λ` down to `10⁻¹²⁰` at `N = J`, `0.64` at `N = 1500`, `J = 80`, `x = 3`).
* `λ(x)` at `J = 100, 120, 160` (zero side): `J = 120` lower than `J = 80` by `1.6·10⁻⁴ … 5.3%` at `x = 3 … 10`; `J = 160`
  lower than `J = 120` by `1.3 … 3.3%` at `x = 9 … 12`.
* Per-zero shares of the minimiser (`J = 120`): zero 1 carries `3 … 15` times `λ(x)` of it (`3·10⁻³` at `x = 3`, `1.3·10⁻⁴⁵`
  at 12); the largest share sits at the zero nearest `4πx` from `x = 7` on; 90% needs `31 … 423` zeros (by size) at `x = 3 … 12`;
  the zeros above 3534 carry `0.3 … 2.6%`.
* `phi_test.py`, `phi2_test.py`, `xi_moments.py`: the full form's lowest eigenvector `u₀` has overlap `0.9929 … 0.99956` with
  Riemann's `Φ` (inverse transform of `Ξ`) at `x = 3 … 10`, `J = 80`; `u₁` has `0.970 … 0.9975` with the Gram–Schmidt of `Φ″`
  against `Φ`; from the moments `m₁ = ⟨t²⟩ = 10.2076`, `m₂ = ⟨t⁴⟩ = 299.665` of `Ξ(t)² dt`, `r∞ = (¼ + m₁)/√(m₂ − m₁²) =
  0.747979`, `q∞ = 1/(1 + r∞²) = 0.641243`; photon_lock's `q` rises toward it at `x = 6 … 12`.
* `law.py` (fit `x = 4 … 10`, `J = 120`): `λ = K·Φ̂(a)⁴` (one constant, `K = 224`) predicts `x = 11, 12` at `0.91, 0.85` of the
  zero side; `C x^b e^{−4πx}` gives `b = 9.66`; a free rate gives `12.81` (against `4π = 12.566`); a power of `x` (fixed-band
  Slepian, `e^{−2aΩ} = x^{−Ω}`) misses by `10⁴ … 10⁶`.

## The question
From the zeros alone (and the smooth density above the last zero used), at the integer levels `x = 3 … 12`: does the zero side
reproduce `λ(x)`; which zeros carry it; is the photon_lock ratio `q = λ_PF/λ₁` the limit fixed by `Ξ`'s moments rather than `16/25`;
and does a law in Riemann's `Φ(½ log x)` predict `x = 11, 12`?

## Objects (fixed before the run)
* Basis `P_{2i}(w/a)`, `i < J`, on `[−a, a]`; `e_i(t) = 2a(−1)^i j_{2i}(at)` (spherical Bessel, Miller's recurrence where
  `at ≤ 1.3·(2J−2) + 30`, forward recurrence above); `G = a·diag(2/(4i+1))`; pole vector `c_i = 2a·i_{2i}(a/2)`.
* Zeros `γ₁ … γ₃₀₀₁` by `mpmath.zetazero` at 45 digits (written to `data/zeros.json`).
* `Z(N) = 2 Σ_{n ≤ N} e(γ_n)e(γ_n)ᵀ + T_s(T₀)`, `T₀ ∈ (γ_N, γ_{N+1})` with `N_s(T₀) = N`, `N_s(t) = (t/2π) log(t/2πe) + 7/8`;
  `T_s = 2∫_{T₀}^∞ e eᵀ ρ dt`, `ρ = log(t/2π)/2π`, exactly in the basis (finite Bessel expansion, asymptotic series of the
  oscillatory moments); at a prime power `x`, plus `2∫_{T₀}^∞ e eᵀ (−Λ(x)/(π√x)) cos(2at) dt`. `N = 1500, 3000`.
* `λ_zs = min Z(3000)/G on cᵀv = 0` (widen_budget's `cmin`, imported unchanged); the full form's three lowest eigenvalues relative to
  `G`, eigenvectors `u₀, u₁` (unit `G`-norm), `c₀ = cᵀu₀`, `c₁ = cᵀu₁`, `q = λ_zs/λ₁`.
* Prime side (`J = 60, 80` only, widen_budget's cache `wb_cache80.json`, 300 nodes): `λ_prime = cmin(A₀, G, c)`.
* Decomposition: `s_n = 2ĝ_v(γ_n)²/λ_zs` for the photon-free minimiser `v` of `Z(3000)`, and the tail share `vᵀT v/λ_zs`.
* `Φ(u) = Σ_n (2π²n⁴e^{9u/2} − 3πn²e^{5u/2}) e^{−πn²e^{2u}}` (even; evaluated at `|u|`), `Φ̂ = Φ/‖Φ‖_{L²(ℝ)}`; on the window:
  `O₀ = |⟨u₀, Φ̂⟩|`, `P₁ =` Gram–Schmidt of `Φ″` against `Φ` (normalised on the window), `O₁ = |⟨u₁, P₁⟩|`.
* `m_k = ∫ t^{2k} Ξ(t)² dt / ∫ Ξ(t)² dt`, `r∞ = (¼ + m₁)/√(m₂ − m₁²)`, `q∞ = 1/(1 + r∞²)`.
* Levels `x = 3 … 12`; `J = 60, 80` (prime and zero side, `x ≤ 10`), `100, 120, 160` (zero side); 150 digits.
* Laws, fitted by least squares in `log λ` on `x = 4 … 10` with `λ_zs` at `J = 160`: L1 `log λ = 4 log Φ̂(a) + C`; L2
  `log λ = C + b log x − 4πx`; L3 `log λ = C + b log x`; L5 `log λ = C + bx + c log x`.

## Hypotheses and decision rules
* **H1 (reproduction):** at `J = 60` and `80`, every `x = 3 … 10`: `|λ_zs/λ_prime − 1| ≤ 10⁻⁴`.
* **H2 (which zeros), at `J = 160`:** (a) `s₁/λ ≤ 30` at every `x`; (b) the zero with the largest share has
  `|γ − 4πx| ≤ 0.12·4πx` at every `x = 7 … 12`; (c) zeros `1 … 3000` carry at least `0.95` of `λ` at every `x`;
  (d) `K90(12) ≥ 4·K90(4)`, `K90` the number of zeros, taken by size, that carry 90% of `λ`.
* **H3 (the lock is `Ξ`'s):** (a) `O₀` and `O₁` increase with `x` on `5 … 12` (`J = 160`), with `O₀(10) ≥ 0.9995` and
  `O₁(10) ≥ 0.997`; (b) `q∞ − q(x) > 0` at every `x = 5 … 12` and `q∞ − q(12) ≤ 0.7·(q∞ − q(6))`; (c) `q(12) − 16/25` exceeds
  three times `|q_{160}(12) − q_{120}(12)|`.
* **H4 (the law):** (a) L1 predicts `x = 11` and `12` within a factor `1.5` of `λ_zs`; (b) L3 misses `x = 11` or `12` by more
  than a factor 10; (c) L5's rate satisfies `|b + 4π| ≤ 0.1·4π`.
* **Reported with no threshold:** `λ_zs` at every `J` and `|λ_{160}/λ_{80} − 1|` (the basis resolution of `dag/STATE.md` §3's
  ladder); `K50`, `K90`, the participation ratio, the share centroid, `s₁`; `c₀, c₁` against `∫Φ̂ cosh(w/2)`, `∫P₁ cosh(w/2)`;
  `λ₀ x⁴/Φ̂(a)⁴` and `λ₁/(λ₀ (2πx)⁴)`; every law's parameters and predictions.
* VERDICT: POS if H1–H4 hold and the controls pass; NEG if H1 fails; MIXED if H1 holds and one of H2–H4 fails;
  INCONCLUSIVE if a control fails.

## Controls
* **C1:** `G` and `c` of widen_budget's `level` equal the closed forms to `10⁻¹⁴⁰` (`J = 60, 80`).
* **C2:** the Bessel recurrence equals `mpmath.besselj` to `10⁻¹⁴⁰` at three zeros, every eighth order, at every `(x, J)`.
* **C3:** `λ_prime` equals photon_lock's stored `lam_pf` to `10⁻²⁵` relative (`J = 60, 80`, `x = 3 … 10`).
* **C4:** the tail matrices equal direct quadrature to `10⁻²⁰` relative at `J = 4`, `x = 3, 10`, `T₀ = 200`.
* **C5:** `|λ_zs(1500)/λ_zs(3000) − 1| ≤ 10⁻⁴` at every `(x, J)`.
* **C6:** 20 zeros recomputed at 60 digits agree with the 45-digit ones to `10⁻⁴⁰` (45 significant digits on ordinates up to
  3534; set before registration after the generator's smoke test gave `4.07·10⁻⁴²`, over a first threshold of `10⁻⁴²` that did
  not allow for the ordinates' size); the first six agree with `2026-11-12_breathing_ladder_2/data/zeros.json` to `10⁻¹³`.

## What the run does not say
It presupposes the zeros on the line up to height 3534 (verified far beyond) and uses the smooth density above; it explains the
size of the margins and proves nothing; `λ` at any finite `J` is an upper bound of the window's infimum (the bases are nested).
`Φ` is evaluated by its theta series, not by a product over zeros; that it is determined by the zeros is Hadamard's product for `Ξ`.
