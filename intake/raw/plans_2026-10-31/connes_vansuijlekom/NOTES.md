# Connes–van Suijlekom, Theorem 6.1 — what is formalized (intake, not built)

Sources read: Connes 2026 §§5–6 (`new-physics/.../connes2026.md`) and Tom's notes
(`READING_NOTES_2026-06-30_connes.md`); the paper itself, arXiv:2511.23257 (html rendering), §§1–6.
Both Lean files here are intake, not built by `lake`; they were checked with the lean-lsp server
(`Finite.lean` imports Mathlib only; `Full.lean` also imports the two sealed Hurwitz Theorems).

Files: `Finite.lean` (step ii, self-contained), `Full.lean` (= `Finite.lean` + steps iii and the reduction).

## 1. The finite statement (step ii) — the paper's Theorem 5.6

Basis: `U_n(x) = L^{-1/2} e^{2πinx/L}` of `L²([0,L])` (the paper works on `[0,L]`, not `[-L/2,L/2]`; the two are
conjugate by the translation `x ↦ x + L/2`, which multiplies `η̂` by a unit exponential and does not move zeros.
Evenness of `η` on `[-L/2,L/2]` is `ξ(L-x) = ξ(x)` on `[0,L]`, i.e. `ξ_{-k} = ξ_k` for the coefficients).

**The special form (Prop. 4.1, 4.2).** For a distribution `D` on `[0,L]` and `ψ(x) = (1/π)∫₀ᴸ sin(2πx(1-y/L)) D(y) dy`,
the matrix of the form `Q(f,g) = D̃(f* ∗ g)` is `q_{mn} = (ψ(m)-ψ(n))/(m-n)` (`m ≠ n`), `q_{nn} = ψ'(n)`.
On `{-N..N}`: `q_{ii} = a_i`, `q_{ij} = (b_i - b_j)/(i - j)`, `a_{-i} = a_i`, `b_{-i} = -b_i` (a Toeplitz-free,
"divided-difference" matrix; it is *not* Toeplitz plus Hankel). Equivalent commutator form (Lemma 5.1):
with `D e_j = j e_j`, `β = Σ b_j e_j`, `η = Σ e_j`:  `[D, Q] = |β⟩⟨η| − |η⟩⟨β|`, i.e. `(i-j) Q_{ij} = b_i - b_j`.

**Statement.** `Q` real symmetric, positive semidefinite, of this form, with `ker Q = ℝξ` one-dimensional and `ξ` even
(`γξ = ξ`, `γ e_j = e_{-j}`). Then (i) every root of `P(s) = Σ_k ξ_k Π_{j≠k}(j - s)` is real and
(ii) `ξ̂(z) = ∫₀¹ (Σ_k ξ_k e^{2πikt}) e^{-izt} dt` (entire) has only real zeros.
"Lowest eigenvector even" = apply this to `Q - λ·1` (λ the simple minimum eigenvalue; the shift keeps the form,
`a_i ↦ a_i - λ`). The shift is implicit in the paper's §6 ("positive"); I made it explicit.

**Proof used (my own determinant-free variant of the paper's Lemmas 5.1–5.3).**
1. `Σξ ≠ 0`: else `c = Σ b ξ = 0` (b odd, ξ even), `Q(x∘ξ) = cη − (Ση ξ)β = 0`, so `x∘ξ ∈ ℝξ`, so `ξ` is supported at one
   node, which parity forces to be `0`, contradicting `Σξ = 0`. Normalize `Σξ = 1`.
2. `Q(x∘ξ) = cη − β` with `c = Σ bξ` (from the commutator relation and `Qξ = 0`).
3. `D' w = x∘w − (Σw)(x∘ξ)` is `Q`-selfadjoint: `⟨u,QD'w⟩ = ⟨w,QD'u⟩` (this is Lemma 5.2).
4. If `P(s) = 0` with `Im s ≠ 0`, put `v_j = x_jξ_j/(x_j - s)`. Then `Σv = 1` and `D'v = sv`. Split `v = a + ic`:
   `D'a = r a − t c`, `D'c = r c + t a` (`s = r + it`). Selfadjointness gives `t(aQa + cQc) = 0`; positivity gives
   `Qa = Qc = 0`, so `a = ξ`, `c = 0`, and `t a = 0` forces `t = 0`. Contradiction.
5. (ii): `∫₀¹ e^{(2πik - iz)t} dt = (e^{-iz} − 1)/(i(2πk − z))` for `Im z ≠ 0`, so
   `ξ̂(z) = ((e^{-iz} − 1)/(2πi)) · P(z/2π)/Π_j(j − z/2π)`; the prefactor has no zero off `ℝ`.

The only place `a_{-i} = a_i` could enter is the parity of `ker Q`; the proof above uses only `b` odd and `ξ` even.

## 2. The limit statement (step iii) and the repo's Hurwitz lemmas

Paper, Thm 6.1 proof: (1) trig polynomials are a core; (2) pick even unit trig polynomials `η_ε → ξ` with
`⟨η_ε|η_ε⟩_Q < λ + ε`; (3) `Q_N` (restriction to `E_N`, supported in `{-N..N}`) has the Prop. 4.2 form;
(4) spectral gap `δ`: on `E_N ∩ ξ^⊥` the form is `≥ λ+δ`; (5) min-max: second eigenvalue of `Q_N` is `≥ λ+δ`, lowest is simple;
(6) `‖ξ - ξ_N‖ ≤ ε + √(ε/δ)` (the paper writes `ε/δ` once and `√(ε/δ)` later; the correct bound is the root);
(7) `ξ_N` is even for small `ε` (an odd ground state would be orthogonal to `ξ`); (8) `ξ̂_N → ξ̂` locally uniformly
(Cauchy–Schwarz on `[0,1]`: `|ξ̂_N(z) − ξ̂(z)| ≤ e^{|Im z|}‖ξ_N − ξ‖₂`), so by Hurwitz the zeros of `ξ̂` are real.

How it plugs in. `ξ̂_N` is entire and has no zero in `U₊ = {Im z > 0}` and none in `U₋ = {Im z < 0}`. Apply
`RH.Hurwitz.hurwitz_ne_zero` (`U` open, preconnected; `F_n` differentiable and zero-free on `U`; locally uniform
convergence on `U`; one point `z₁` with `f z₁ ≠ 0`) twice. The local form `hurwitz_ne_zero_local` is not needed (zero-freeness is
global on each half-plane). The three Re `s` > ½ lemmas (`ne_zero_of_locally_zeroFree_limit`, `ne_zero_of_zeroFree_limit`,
`riemannHypothesis_of_zeroFree_limit`) are the same statement in the coordinate `z = i(s − ½)` (`Re s > ½ ⟺ Im z > 0`, critical line ⟷ ℝ).
`ne_zero_of_zeroFree_limit` is used verbatim in `limit_critical_line`. `riemannHypothesis_of_zeroFree_limit` additionally
needs the link `ζ(s) = 0 ⟹ L(s) = 0` for the limit `L`; for the Connes route `L(s) = ĝ(i(s − ½))` with `ĝ` the transform of
`k = E(h)`, i.e. `Ξ`; that identification (Connes §6.4–6.5) is the open convergence `θ_x → k`, not part of 6.1.

## 3. Status (second pass: `approx_step` is proved; `theorem_6_1` is sorry-free)

PROVED (axioms `propext, Classical.choice, Quot.sound`, `lean_verify`): the finite theorem (`theorem_5_6`, `theorem_5_6_eig`);
the Hurwitz transfer (`limit_real_zeros`, `limit_critical_line`); and now the whole approximation step in the coefficient picture:
* `rayleigh_ritz` (finite min-max via `Matrix.IsHermitian.eigenvectorBasis`: lowest eigenvalue simple, in `[lam, lam+ε)`,
  `δ(1-(u·f)²) < ε`; the gap `λ_i ≥ lam+δ` comes from the 2-plane `span{e_{i₀}, e_i}` meeting `w^⊥`);
* `even_of_simple` (γ-symmetry + simplicity + closeness to an even trial vector forces `γf = f`), `psd_sub_of_lower`, `ground_state_step`;
* `hk_sq_bound`, `summable_mul_bound`, `tendstoLocallyUniformlyOn_ftl2` (ℓ² convergence of coefficients gives locally uniform convergence
  of `Σ ξ_k (e^{-iz}-1)/(i(2πk-z))` on `{Im z ≠ 0}`; the uniform kernel bound is `‖h_z(k)‖² ≤ B/(1+k²)` on compacts);
* `approx_step` (H1 form bound, H2 gap on `ξ^⊥`, H3 even trial vectors, all stated for the truncations `Q_N`), `ftl2_neg` (even `ξ` gives
  `ξ̂(-z) = e^{iz} ξ̂(z)`), and
* `theorem_6_1`: every zero of `ftl2 ξ(z) = Σ ξ_k (e^{-iz}-1)/(i(2πk-z))` is real. The only side hypothesis besides H1-H3, `ξ` even and
  `ξ ∈ ℓ²` is `hU`: `ftl2 ξ` is not identically zero on the upper half-plane.

NOT formalized (honest list; none is a `sorry` in `Full.lean`):
1. `hU` from `ξ ≠ 0`. Elementary: if `ftl2 ξ = 0` on `Im z > 0` then `Σ_k ξ_k y/(y²+4π²(k-m)²) = 0` at `z = 2πm + iy`; multiplying by `y` and
   letting `y → 0` (dominated convergence, dominating sequence `|ξ_k| min(1, 1/(4π²(k-m)²))`) gives `ξ_m = 0`.
2. The identification `ftl2 ξ(z) = ∫₀¹ g(t) e^{-izt} dt` for `g ∈ L²[0,1]` with Fourier coefficients `ξ` (L² Fourier series: `hasSum_fourier_series_L2` plus
   the interval-to-`AddCircle` transfer). `theorem_6_1` is stated for the series transform; the earlier function-picture statement is
   `theorem_6_1_of_approx` (L¹ convergence of the polynomials to `g`).
3. That the infinite matrix `q` of the Weil-type form satisfies `SpecialQ`, H1, H2, H3 (Prop. 4.1 for a distribution `D`; core and
   isolated-simple ground state). These are the hypotheses of Theorem 6.1 itself, not consequences.

Sanity example by hand (not in Lean): `N = 1`, order `(-1,0,1)`, `Q = [[3,1,1],[1,½,1],[1,1,3]]` is of the form (`b_1 = 1`),
PSD, `ker Q = ℝ(1,-4,1)`; `P(s) = 4 − 2s²`, roots `±√2`.

## 4. Application to the repo's `weilForm x` (Definitions/Def_RH_Thesis_WeilForm.lean)

With `L = log x` and centered log coordinate `w` (windows live on `[-L/2, L/2]`), the three pieces of
`W_x(g) = 2M₀(g)² + (1/π)∫₀^∞ ĝ(τ)² k(τ) dτ − 2Σ_{n≤x} Λ(n)n^{-1/2} A_g(log n)` are, on **even** `g`, exactly forms with
translation-invariant kernels `D̃(w − w')`:
* primes: `D̃_p(t) = −Σ_{n≤x} Λ(n)n^{-1/2}(δ_{log n} + δ_{-log n})`, supported in `|t| ≤ log x = L` (this is the exact truncation);
* pole: `2cosh(t/2)` since `∫∫ g(w)g(w')2cosh((w−w')/2) = 2(∫g e^{-w/2})(∫g e^{w/2}) = 2M₀²` for even `g`;
* archimedean: `K(t) = (1/2π)∫ k(τ)e^{iτt}dτ`, an even distribution (`k(τ) ~ log τ`), restricted to `|t| ≤ L`.
So the kernel *is* of the form `D̃(w − w')`, `D̃` even on `[-L, L]`, on `L²([-L/2, L/2])`. Caveats: (1) on the whole `L²` the
pole term of the translation-invariant form is `2M₋M₊`, which equals `2M₀²` only on even `g`; on odd `g` it is `−2M₋² ≤ 0`, so the
odd sector is *not* what `weilForm` computes and can in principle host the ground state. (2) `weilForm` is only tested on smooth even
windows; the self-adjoint operator needs the closure of the form (bounded below: `k` is bounded below, primes and pole are bounded;
compact resolvent, so "isolated" is automatic). Open for it: **simplicity** of the lowest eigenvalue, and **evenness** of the ground
state, i.e. `λ_min(even sector = weilForm) < λ_min(odd sector with the −2M₋² pole)`; Connes (§6.6) lists exactly these. Note `weilForm` itself
only sees the even sector, so its minimum being simple does not by itself give the global hypothesis. After 6.1 the real obstacle is
the convergence `θ_x → E(h)` (§6.6(b)), which no statement in this directory touches.

## 5. Addendum 2026-11-08 (pointer; the text above is left as written)

Tom: "lets get all of this into intake please". The paper was re-read from the PDF (`literature/papers/connes2025quadraticforms.pdf`,
note `connes2025quadraticforms.md`) and the items above marked as not formalized were done in
`intake/raw/plans_2026-11-08/connes_quadratic/` (see its NOTES.md; all standard axioms, `.out` files beside each `.lean`):
- §3 item 1 (`hU` from `ξ ≠ 0`): `Gaps.lean` `hU_of_ne_zero`; moreover H3 alone forces `ξ ≠ 0` (`ne_zero_of_H3`), so the sealed
  `theorem_6_1`'s `hU` is redundant (`theorem_6_1''`).
- §3 item 2 (`ftl2` as the transform of an L² function): `Gaps.lean` `ftOn01_eq_ftl2` (for `z ∉ 2πℤ`) and `theorem_6_1_L2`. Found:
  the sealed `hk (2πm) k = 0` for every `k`, so `ftl2 ξ (2πm) = 0` for every `ξ` (extra real zeros; no sealed conclusion is wrong,
  but `ftl2` is not the paper's `ξ̂` on `2πℤ`).
- §3 item 3 (the Weil form as `SpecialQ`, H1): `Prop41.lean` (`specialQ_qWeil`: the whole Weil kernel, the archimedean term as a
  finite-part distribution with the Lévy weight; `H1_weil` at the infimum of the Rayleigh quotients; `theorem_6_1_weil`) and
  `ArchLevy.lean` (`weilForm_eq_pairing_convStar`: on windows `weilForm x` is the same pairing). This confirms §4's reading,
  with its odd-sector caveat: H1 is for the unconstrained form on all trigonometric polynomials.
- §2 step 6: the PDF (p. 13) has `‖β‖² ≤ ε/δ` and then `√(ε/δ)`, correctly; the "typo" recorded there came from the HTML rendering.
- Not in the 2026-10-31 scope, now also in Lean: Cor. 1.1 (Toeplitz kernel polynomials have their zeros on the unit circle),
  `Toeplitz.lean`.
