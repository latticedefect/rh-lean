# linear_gram — proposal (registered 2026-11-14, before any computation)

Tom: "what about gross matrixs", "did we make a mistake based on what we leanr", "Yes, register it" (to: a Gram test with the
map from windows to level vectors linear in the window). Context: the sealed height Gram `⟨T_m v, T_n v⟩`
(`RH.Thesis.DeBruijnBudget.heightGram_posSemidef`, `heightGram_eigen_sq`), the sealed Born–height door
(`RH.Thesis.BornHeight.nonempty_construction_iff`), the intake door `RH.YMPositivity.rh_of_brandt_realisations` (maps of windows into
Brandt modules whose Gram kernels converge to the Weil kernel give RH; the map is the missing input), the sealed local identity
`RH.LocalWeil.pen_orbit_eq` and the sealed definition `RH.LocalWeil.FrickeParityGram`.

## What the earlier runs tested (read 2026-11-14 from their receipts)
* `pontryagin_index` F and `gram_dual` (2026-10-24): one vector per basis function, `v_i = Σ_n A_ii(log n) n^{−1/2} B(n)P` with
  `A_ii` the autocorrelation of `g_i` ("The recipe is quadratic in g"). Its Gram is quartic in the window; the Weil form is
  quadratic. Their "bil" form is a comb with the level's coefficients in place of `Λ(n)`, not a Gram.
* `fricke_parity` (2026-10-26): `FrickeParityGram` (linear, free coefficients, one prime's powers `ℓ^j < N`): false by rank.
* `fricke_parity_v2` (2026-10-29): free coefficients fit any positive definite target, and a random spectrum fits identically
  (a tautology); the fixed linear maps do not fit the odd window form: `g(sH₂)P` and its heat and complex-time versions
  (F1–F3), and F4 `v_g = Σ g(s log n) n^{−1/2} T(n)P` over 7-smooth `n < N` with no shift, `d ≥ 0.39`, the random control equal
  or better.
So a fixed linear multiplicative map has been run once (F4): for `P_η` only, on the odd span only, on 7-smooth `n` only, with
the samples at `s log n ≥ 0` (a fitted scale `s`, no shift, so lag 0 sits at `mn = 1`), and with the Fricke sectors at 1013 and
5003 only (no `W` at 20021). This run is the same kind of map on every integer of the window, placed so that lag 0 sits at the
edge of the level's window, on even and odd spans, with both sectors at every level and with the trivial row and the photon.
It is registered as a new test of the Gross Gram, not as a rerun.

## The question
Lay the window across the Hecke indices: a window `g` (support `[−L/2, L/2]`, `L = log N`, `N = p // 108`) is sampled at
`u_n = log n − a − L/2`, and `v_g = Σ_n g(u_n) n^{−σ} B(n)P`, linear in `g`. Its Gram is
`𝒢(g, h) = Σ_{m,n} g(u_m) h(u_n) (mn)^{−σ} Σ_{d | (m,n)} d·G(mn/d²)`, `G(k) = ⟨P, B(k)P⟩`, positive by construction.
For even or odd windows the pair `(m, n)` sits at lag `±(u_m + u_n) = log(mn) − (2a + L)`, so lag 0 is `mn = e^{2a+L}`:
with `a = 0` it is the edge `mn = N` of the level's window (below it `G(k) = 6a_η(k)`, above it the level's own coefficients
and the Fricke dual, whose first term is at 47 and 186 for `N = 46, 185`). **Does this Gram, or its Fricke sectors, or its pencil form, reproduce the
pole-free Weil form on the window span?**

## Objects (fixed before the run)
* Levels `p = 5003, 20021` (all candidates), `50021` (`a = 0`, Eichler forms only); `N = 46, 185, 463`.
* Brandt side, by the method of `intake/raw/research/sage_2026-10-24/brandt_rows/rows_data.sage`: the three `D = −108` CM cells,
  `M(k)` on the CM block for `k ≤ NMAX = 23200, 374600, 214419`; rows `χ_r(x_j) = ω^{rj}`, `G_rs(k) = Σ conj(χ_r) M(k) χ_s`;
  `P_η~` (r = 1), `P₀~` (r = 0), the photon `1` (`B(n)1 = σ(n)1`, `⟨1,1⟩ = (p−1)/24`). `W = B(p)`, `W P_η~ = phase·P_η̄~`,
  `phase = G_21(p)/6` (as `gram_dual`). Integer arithmetic for the kernels.
* Candidates: `σ ∈ {½, 1}`; `a ∈ {0, a*}`, `a* = ½ log(108/4π²)` (lag 0 at `mn = p/4π²`, the centre of the level's functional
  equation); `n` over all integers with `e^a < n < e^{a+L}`. Forms:
  `𝒢` (Eichler Gram); `𝒢^± = ½(𝒢 ± 𝒢^W)`, `𝒢^W(g,h) = Re⟨v_g, W v_h⟩` (the Grams of the two Fricke sectors, each positive);
  `𝒫₂(g,h) = ⟨v_g, (8 − B(2)²) v_h⟩ = 6𝒢 − ⟨v_g, B(4) v_h⟩` (pencil). For `P_η~`: `𝒢, 𝒢⁺, 𝒢⁻, 𝒫₂`; for `P₀~` and the photon:
  `𝒢, 𝒫₂`. No free coefficient except one scalar.
* Targets, with the conventions of `pontryagin_index` (`joint_weil.py`): `Q_η = Arch₁₀₈ − Comb_η` for `P_η~`; `Q_Z₀` and `Q_ζ`
  (pole removed) for `P₀~` and the photon. Spans: cosine (`cos(2πkw/L)β`, `k = 0..15`) and sine (`sin(2πkw/L)β`, `k = 1..15`).
* Distance: `d = min_c ‖Q~ − cX~‖_F / ‖Q~‖_F` in `L²`-orthonormal coordinates. Both sides are bilinear, so `d` does not
  depend on the basis of the span.
* Null: 200 draws of a random spectrum (300 eigen-systems, `a_f(q)` uniform in `[−2√q, 2√q]` at every prime, extended by the
  weight-2 Hecke relations; weights `6|z|²`, `z` a random unit vector; Fricke signs `±1`; for `P₀~` the true photon component
  is kept), the same maps and forms. Seed 20261114.

## Disclosure
Read before this registration: the receipts above with their tables; `hecke_generator`, `dual_remainder`, `gross_waldspurger`,
`weight_aspect`; the stored `data_5003.json` was opened to see its layout (`M(1), M(2), M(46), M(47)` printed). Nothing has been
computed for this recipe at any level. Derived on paper, unchecked: for `mn < N` the kernel is
`Σ_{d | (m,n)} d·a_η(mn/d²) = Σ_{j | (m,n)} e(j) a_η(m/j) a_η(n/j)`, `e = id * (μχ₋₃)`, `e(q^i) = q^i − χ₋₃(q) q^{i−1} > 0`; so
the part of `𝒢` inside the level's window is `6 Σ_j e(j) Φ_j ⊗ Φ_j` with `Φ_j(g) = Σ_n g(u_{jn}) (jn)^{−σ} a_η(n)`, which does
not depend on `p` and uses values of `L(η)`'s coefficients only.

## HYPOTHESES
H1 (the Gram): for `P_η~`, one candidate (one choice of `σ`, `a` and form, the same at every level) has `d ≤ 0.1` against `Q_η`
at 20021 on both spans, `d(20021) < d(5003)` on both spans, and `d` below every null draw at 5003 and at 20021 on both spans.
H2 (the pole): for `P₀~` or the photon, one candidate has the same against `Q_Z₀` or against `Q_ζ`; for a pencil candidate
also exactly one negative square, with mirror cosine `≥ 0.9` on the cosine span.
H3 (the edge; evaluated only if some candidate has `d < 0.3`): that candidate's `d` is at least `0.05` below the `d` of its
part inside the window (`mn/d² < N`) and of its part outside, and at least `0.05` below the same candidate built from the
other level's rows on this level's window.

## WHAT WOULD REFUTE
H1: every `P_η~` candidate has `d ≥ 0.1` against `Q_η` at both levels on both spans (Tom's rule of 2026-10-29: NEG is
`d ≥ 0.1` for every variant). H2: the same for `P₀~` and the photon against both targets. H3: the full candidate is not
`0.05` below both parts, or not `0.05` below the wrong-level control.

## Verdict rule
H1, H2: positive if the HYPOTHESIS holds, negative if its refutation holds; a candidate with `d < 0.1` that is not below the
null or does not improve with the level makes the verdict MIXED, reported as "fits without Brandt information". H3 as stated.
A failed control makes the parts that use it inconclusive. Reported without a rule: every candidate's `d` at every level and
span with its null percentile; `d` against the pieces `Arch₁₀₈`, `−Comb`, `−Pole`; inertias; the inside and outside parts
separately; the best nonnegative combination of `𝒢⁺`, `𝒢⁻`; `d` at 50021 for the `a = 0` Eichler forms.

My prediction: negative on H1 and H2, every `d ≥ 0.3`, the null overlapping. Reasons: the fixed maps of 2026-10-29; the paper
identity above (inside the window the Gram is a sum of squares of values, with no zero and no archimedean term in it); outside
the window the coefficients are lattice counts on an additive scale `(k − N)/N`.

## Controls
* C1 (Brandt side): the Deuring window `G_11(k) = 6a_η(k)`, `k < N`, and `G_12(k) = 0`, `k ≤ N`, at each level (`a_η` from
  the Euler product); the Hecke relation `⟨B(m)P, B(n)P⟩ = Σ_d d·G(mn/d²)` against vectors built from full theta columns for
  `m, n ≤ 60` at 5003, to `10⁻⁹`; the paper identity of the Disclosure, exactly, for every `mn < N`. If the paper identity
  fails, the reasons given for my prediction are withdrawn.
* C2 (targets): inertia of `Q_η`, `Q_Z₀`, `Q_ζ` on the cosine span `(16,0,0)`, `(15,0,1)`, `(15,0,1)` at `N = 46, 185`
  (`pontryagin_index` A, B; zero eigenvalues at the float floor allowed as there); the lowest `L²`-eigenvalue of `Q_η` on the
  sine span `0.0847` (`N = 46`) and `7.17·10⁻⁷` (`N = 185`) to three digits (`fricke_parity_v2`).
* C3 (basis): after a random invertible change of basis of the span (seed 20261114) every linear candidate's `d` agrees to
  `10⁻⁸`. The 2026-10-24 quadratic recipe is run through the same check and its spread reported.
* C4 (old numbers): the quadratic recipe, `P_η~`, `Pen₂`, cosine span, against `Q_η`: `0.940` (5003), `0.895` (20021) to
  `±0.005` (`pontryagin_index` F, repeated in `gram_dual` D); F4 of `fricke_parity_v2` (its map, its `s` grid, Eichler, `η` unsplit, sine span) from these rows:
  its stored `d` at 5003 and 20021 to `±0.01`.
* C5 (the null and the wrong level), as under Objects and H3.

## NODES
None in the DAG. Context: the sealed and intake statements named at the top. No statement is edited.

Script: `compute/sage/linear_gram/linear_gram.sage`, written after this proposal is committed; the intake files it reuses
(`rows_data.sage`, `joint_weil.py`, `pontryagin_windows.py`) are read end to end first. Cap 45 min.
