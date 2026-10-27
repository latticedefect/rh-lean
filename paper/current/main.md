# The finite level as one object

*The η row of the Brandt module at prime level p ≡ 2 (mod 3): identities, refutations, Lean state and conjectures, as
recorded on 2026-10-26.*

Working draft (`paper/current/main.md`; first written on branch `paper/2026-10-26-identities` from `main` @ de50f30, then
addended on branch `paper/2026-10-26-addendum` from `main` @ 13d750b). The addendum lands the `w_in_strip` and
`diagonal_shells` receipts, adds §12 (`far_left_zeros`), records unit 6 as sealed and the hints register at 84. Not a frozen
version; a version is frozen only at a milestone, which is Tom's call.

## 0. What this is and is not

This is a record of identities about one finite object: the η row of the Brandt module of prime level p ≡ 2 (mod 3), seen
from the three CM(−108) points. Each identity is either numerically exact in a receipt (exact arithmetic in Sage, or
floating point to a stated precision, at stated levels) or a Lean statement whose state is given with it. Most were found on 2026-10-26, in eleven
experiments, each with a packaged receipt.

None of it moves the open leaf `RH.zeta_ne_zero_of_half_lt_re` (∀ s, ½ < Re s → ζ(s) ≠ 0; blueprint
`thm:zeta-ne-zero-half`; `by sorry`), which the sealed `RH.riemann_hypothesis_of_zeta_ne_zero` turns into Mathlib's
`RiemannHypothesis`. The η row belongs to the L(η) component of the DAG (LIVE_PROOF §0.1, component 2 and unit 3), which by
the recorded decision does not connect to the root: its target L(η) = ζ_{ℚ(∛2)}/ζ is entire and ζ is not. Every statement
below is about how a finite level approaches L(η) and how the level's data are organised.

Words with fixed meanings here (docs/TRUST.md and the receipts' verdict lines):

- **sealed**: a statement in `Theorems/` closed by `p2m_exact_reverting @P2MW.S_<id>.solution` from a generated solution,
  tagged `sealed/<id>`; checked by the Lean kernel on `propext`, `Classical.choice`, `Quot.sound`.
- **Gate A**: a statement confirmed by Tom after a blind read-back, frozen in `statements.lock`, still `by sorry`. That it
  means what its prose says is the auditor's reading and Tom's confirmation; no tool checks that. Where prose and Lean
  differ, the Lean is what is stated.
- **TEST**: a receipt in which the stated identity held at the stated levels and precision. This is Sage output; TRUST.md
  does not trust it as proof until a `Certificates/` file checks it in the kernel, and none here has been.
- **NEG**: a receipt in which the hypothesis as registered before the run was refuted. Each is in LIVE_PROOF §8 under
  2026-10-26.
- **post-hoc**: found after the pre-registered test failed or passed, and checked on the same levels.

Receipts cited (each folder has RESULTS.md and RUN.md; RUN.md lists what was not done):

| key | folder | verdict word (for the registered hypothesis) |
|---|---|---|
| `sector_split` | `compute/receipts/2026-10-26_sector_split/` | negative; the sector identity TEST, one sign corrected |
| `fricke_parity` | `compute/receipts/2026-10-26_fricke_parity/` | negative; the exact split TEST |
| `gross_waldspurger` | `compute/receipts/2026-10-26_gross_waldspurger/` | negative; I1–I6 TEST |
| `front_law` | `compute/receipts/2026-10-26_front_law/` (with `THESIS_READ.md`) | negative; the front law TEST |
| `shell_lattice` | `compute/receipts/2026-10-26_shell_lattice/` | negative; the lattice derivation TEST |
| `diagonal_shells` | `compute/receipts/2026-10-26_diagonal_shells/` | negative; the diagonal closed form, the zero rule, S and G TEST |
| `w_in_strip` | `compute/receipts/2026-10-26_w_in_strip/` | negative |
| `far_left_zeros` | `compute/receipts/2026-10-26_far_left_zeros/` | positive for the connection; NEG for uniform scaling and the two-term heuristic (§12) |
| `ward_identity`, `hecke_generator`, `kappa_resonance` | `compute/receipts/2026-10-26_<key>/` | negative (§9.2) |
| `dh_control`, `dual_remainder` | `compute/receipts/2026-10-25_<key>/` | positive; negative (§9.2, §12, §13) |

## 1. The objects

**The level.** p is prime, p ≡ 2 (mod 3). The Brandt module of the definite quaternion algebra ramified at p and ∞ has H
classes, Brandt matrices B(n) and the Eichler inner product ⟨·,·⟩; W = B(p) is the Fricke (Atkin–Lehner) involution. Levels
used: 167, 197, 1013, 5003, 10007, 20021, 50021, 100019, six levels near 29000, fifteen primes between 1019 and 1889
(`diagonal_shells`), a survey of 174 primes (150 < p < 2600) and one of 503 primes (167 ≤ p < 20000).

**The CM points and the η row.** O = ℤ[6ω] has discriminant −108, class number 3 and O^× = ±1. Its optimal embeddings give
three CM cells a ∈ {0, 1, 2}. The η row is P_η = Σ_a ω^a e_a, with η the primitive cubic ring class character of O and
‖P_η‖² = 6 (two units per cell). It has no photon component (the photon is the all-ones vector; ⟨𝟙, P_η⟩ = 0 is character
orthogonality). The rows are

  S(n) = ⟨P_η, B(n) P_η⟩,  D(n) = ⟨P_η, B(n) W P_η⟩.

**The window.** N₀ = ⌊p/108⌋ + 1. For 1 ≤ n < N₀, S(n) = 6a_η(n) and D(n) = 0 (the Deuring window; LIVE_PROOF §7.14 rows 8,
10). The first n with S(n) ≠ 6a_η(n), the first with D(n) ≠ 0 and the first where the two Fricke sectors differ are all
exactly N₀ at 1013, 5003, 20021 (N₀ = 10, 47, 186; `fricke_parity`).

**The target.** L = L(η, s) = Σ a_η(n)n^{−s} = ζ_{ℚ(∛2)}(s)/ζ(s): weight 1, conductor 108, root number +1, critical line
Re s = ½.

**The completed functions.** θ_S(t) = Σ_n S(n) e^{−2πnt/√p}, and Λ_S(s) = ∫₁^∞ θ_S(t)t^{s−1}dt − ∫₁^∞ θ_D(t)t^{1−s}dt (the
Lean `completed`); Λ_D is the same with S and D exchanged. The level's own line is Re s = 1. The target completed at the
level's scale is Φ(s) = 6Γ(s)(√p/2π)^s L(η, s). F = Λ_S/(6(√p/2π)^sΓ(s)) is the level's normalised function (the Lean
`StripLevel.F`, with c = 6).

**The level error.** E(s) = Λ_S(s) − Φ(s) = 6(√p/2π)^sΓ(s)(F(s) − L(s)). It is the Mellin transform over (0, ∞) of the edge
theta g = θ_S − 6θ_η (`front_law`; the sealed `F_sub_L_eq`, rearranged).

**Lean names** (all on `main`; blueprint labels in brackets):

- `RH.CMStrip.StripLevel` (structure, `Definitions/Def_RH_CMStrip_StripLevel.lean`): spectral data w_f ≥ 0, Σ w_f = 6,
  λ_f(1) = 1, |λ_f(n)| ≤ d(n)√n; a CM window coeff(n) = c·a(n) for n < N; a dual D with D(n) = 0 for n < N and
  ‖D(n)‖ ≤ 6n^{3/2}; and the field `fricke`, θ_coeff(1/y) = −y²θ_D(y). These are fields; no `StripLevel` is constructed in
  the repository.
- `RH.CMStrip.StripLevel.Lam` (abbrev, `Def_RH_CMStrip_Lam`): Λ = completed coeff D q.
- `RH.CMStrip.F_sub_L_eq` (sealed, `thm:strip-f-sub-l-eq`): F − L as three Mellin integrals.
- `RH.CMStrip.norm_F_sub_L_le` (sealed, `thm:strip-norm-f-sub-l-le`): an explicit bound on ‖F − L‖ whose decaying factor is
  exp(−N/(4·scale q)), scale q = √q/2π.
- `RH.CMStrip.completed_swap` (sealed, `thm:cmstrip-completed-swap`): completed coeff D q s = −completed D coeff q (2 − s).
- `RH.BrandtTower.exists_cusp_spectral_data_full` (sealed, `thm:brandt-spectral-data-full`): for a cusp vector P, weights
  w_f ≥ 0 with Σ w_f = ⟨P,P⟩, λ_f(1) = 1, the Deligne bound and ⟨P, T(n)P⟩ = Σ w_f λ_f(n); no W eigenvalue, no L-value.
- The level explicit formula, all sealed: `RH.CMStrip.StripLevel.level_explicit_formula`, `level_explicit_formula_edges`,
  `level_explicit_formula_edges_conductor`, `level_explicit_formula_edges_unconditional`, `exists_level_explicit_formula`
  (a good height T ∈ [T₀, T₀+1], no hypothesis left), `logDeriv_Lam_right` (Λ′/Λ = log(√q/2π) + ψ(s) − Σ Λ_a(n)n^{−s} for
  Re s > 9/2); and `RH.CMStrip.F_eq_conductor_form` (sealed), the left half-plane with effective conductor q/N₀.

Two conventions to keep apart: D in the Lean is −D as Sage stores it (§3); and the receipts' edge parameter
X = 2π√p/108 is not the Lean's `scale q` = √p/2π.

## 2. The S₃ structure and the weights

Source: `gross_waldspurger` unless stated.

The three CM cells carry the permutation representation 1 ⊕ ρ of S₃ = Gal(ℚ(ω, ∛2)/ℚ), the Galois group of the ring class
field of O; η is the primitive cubic ring class character, ρ = Ind η the standard 2-dimensional representation, and
L(η) = L(ρ). W = B(p) acts on the three cells as Frob_p. For p ≡ 2 (mod 3) this is a reflection: W fixes one cell and swaps
the other two, at all 174 primes surveyed (167: cells 7 ↔ 8, 14 fixed; 197: 10 ↔ 11, 14 fixed).

**(I1)** W x_η = ζ₃·x̄_η, exactly in ℚ(ω) at 167 and 197. Hence D(1) = ⟨P_η, WP_η⟩ = 0, and the masses of P_η on the W = +1
and W = −1 eigenspaces are (S(1) ± S(p))/2 = 3 and 3 (exact at 167 and 197; 3.000000000000 in float64 at 5003). The
half/half split is tr ρ(Frob_p) = a_η(p) = 0.

**(I3)** For every Hecke eigenform f of weight 2 and level p,

  w_f(P_η) = (2π√108/p) · L(f ⊗ ρ_η, 1) / L(Sym²f, 2),

with L(f ⊗ ρ_η, s) = L(f_K ⊗ η, s) of degree 4 and conductor 108²p², and root number +1 for every f. With R_η = w_f(P_η)·L(Sym²f, 2)/L(f ⊗ ρ_η, 1), the claim is that R_η is the same for all f.
At 167 (14 embeddings) R_η·p = 65.2967756 against 2π√108 = 65.2967771, relative spread 1.6e−7; at 197 (16 forms) the spread is
1.3e−5, and 3.9e−8 without the one form with w = 7e−5. Every L-function used passes PARI's `lfuncheckfeq` at −17 or below.
I3 was not computed at 5003 (417 forms).

**(I4)** Gross's formula on the trivial character, reproduced with a receipt. For the j = 0 cell x₁ (CM by ℤ[ω], D = −3),
w_f(x₁) = (3π√108/p)·L(f, 1)L(f ⊗ χ₋₃, 1)/L(Sym²f, 2). This vanishes exactly on every form with ε_f = −1. R₁·p = 97.9451632
(167) and 97.9451645 (197) against 3π√108 = 97.94517, and R_η/R₁ = 0.6666661 and 0.6666659 against the predicted 2/3. This
is the 2026-10-18 measurement whose script was lost. It was about Gross's vector on the trivial character, not about P_η.

**Two families of root numbers.** The central values that w_f measures, L(f ⊗ ρ_η, 1), all have root number +1, which is
why no η weight vanishes. The functions the level sums, L(f, s), have root number ε_f, the W eigenvalue: +1 on mass 3 and
−1 on mass 3. The earlier reading "one root number, a common sign" (§9) took the first family's sign for the second's.

**The golden pair.** At 167 the W = −1 cusp space is the golden orbit (dimension 2, a₂ ∈ {1/φ, −φ}), and P_η puts the
weights w = (3/5)(2 − a₂) = (3/2)(1 ± 1/√5) = 2.1708, 0.8292 on it. **(I6)** The Galois element σ = Frob₂ (√5 ↦ −√5) swaps
them (w ↦ 3 − w). σ commutes with W, and W = −1 on both forms, so σ is not W. At 197 the W = −1 half is 197a (weight 3/5) and
a quintic orbit (total 12/5), with no conjugate pair; at 5003 it is one orbit of degree 194 (mass 3). That the golden pair is
the W = −1 sector is a dimension accident at 167. (I2, P₀ = (T₃ − 1)T₂x₁/3, is exact at 167 and 197 and to 5.2e−13 at 5003;
it is not used below.)

**Lean, Gate A on main.**

```lean
theorem fricke_pairing_eq_zero {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, (starRingEnd ℂ) (ω ^ k.val) * ω ^ (σ k).val = 0
theorem fricke_mass_eq_half {ω : ℂ} (hω : IsPrimitiveRoot ω 3) {σ : Equiv.Perm (ZMod 3)} (hσ : σ.IsSwap) :
    ∑ k : ZMod 3, ‖(ω ^ k.val + ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2 ∧
      ∑ k : ZMod 3, ‖(ω ^ k.val - ω ^ (σ k).val) / 2‖ ^ 2 = 3 / 2
```

(`RH.CMPoints.fricke_pairing_eq_zero`, `RH.CMPoints.fricke_mass_eq_half`.) These are the character arithmetic behind I1
with unit weights: the total is 3 = 3/2 + 3/2, while the receipts' 3 / 3 uses weight 2 per cell (‖P_η‖² = 6). Neither
mentions a Fricke operator or the Brandt inner product; the read-back records this as the author's stated choice. The third
is `RH.BrandtTower.exists_cusp_spectral_data_signed` (`thm:brandt-spectral-data-signed`): the five conjuncts of
`exists_cusp_spectral_data_full`, verbatim, plus ε_f ∈ {±1}, λ_f(p) = ε_f and ⟨P, T(n)T(p)P⟩ = Σ_f w_f ε_f λ_f(n). Here ε_f
is the eigenvalue of T p, which is a_p = −w_p; the read-back raised the naming risk and the docstring now says so. I3 and I4
are not in Lean and are out of reach at the pin (`dag/plans/2026-10-26_lean_candidates.md` item 7).

## 3. The Fricke sectors

Let e = U^{1/2}P_η (Eichler-orthonormal coordinates), e^± = (e ± We)/2 and s^±(n) = ⟨e^±, B(n)e^±⟩. Then

  S = s₊ + s₋,  D = s₊ − s₋.

This is exact at 167 and 1013 (`sector_split`), and holds to 1.4e−14, 7.1e−14 and 1.1e−13 out to n = 360, 8648 and 137640 at
1013, 5003 and 20021 (`fricke_parity`). So S is the trace over the two Fricke sectors and D is the W-weighted trace. Below N₀
the sectors carry the same row: s₊(n) = s₋(n) = 3a_η(n) at all five levels (`sector_split`), with max |s₊ − s₋| ≤ 9e−16
(`fricke_parity`). The dual window D(n) = 0 is this equality.

**The sign.** The eigenvalue of W = B(p) on a newform is a_p = −w_p = +ε_f, the root number of L(f, s). This was matched to
Sage's modular symbols at 167 (factors of dimension 2 with W = −1 and 12 with W = +1) and 1013 (36 with W = −1, 48 with
W = +1) (`sector_split`). The sector functions Λ^± = (Λ_S ± Λ_D)/2 satisfy Λ⁺(2 − s) = +Λ⁺(s) and Λ⁻(2 − s) = −Λ⁻(s): the
A-independence error is 5e−18 to 3e−17 at five levels, against 0.97 to 1.9 for the wrong sign. So Λ_S(s) = +Λ_D(2 − s) with D
as Sage stores it. The sealed `completed_swap` has a minus sign because D_Lean = −D_Sage: the Lean is consistent, and the
convention differs. The forced central zero is in the W = −1 sector: Λ⁻(1) = 0, while Λ⁺(1) = Λ_S(1) = 11.43, 24.64, 55.02,
110.07, 173.98 at 167, 1013, 5003, 20021, 50021.

**On the line.** Λ⁺(1 + it) = Re Λ_S(1 + it) and Λ⁻(1 + it) = i·Im Λ_S(1 + it); the other part is 0 to machine precision
(`sector_split`). Gate A on main, in the Lean convention:

```lean
theorem Lam_re_im_on_line (t : ℝ) :
    (L.Lam (1 + t * I) - completed L.D L.coeff L.q (1 + t * I)) / 2 = ((L.Lam (1 + t * I)).re : ℂ) ∧
      (L.Lam (1 + t * I) + completed L.D L.coeff L.q (1 + t * I)) / 2 =
        I * ((L.Lam (1 + t * I)).im : ℂ)
```

(`RH.CMStrip.StripLevel.Lam_re_im_on_line`, `thm:cmstrip-striplevel-lam-re-im-on-line`.) The read-back derived it from the
real fields w and λ, from `fricke` (which makes θ_D real on (0, ∞)) and from the built-in swap. It has no functional-equation
content, and with the opposite signs it would be false.

**The zeros.** Every zero of Λ⁺ and of Λ⁻ with 0 < Re s < 2, 0 < Im s ≤ 40 lies on Re s = 1: 44/43, 55/55, 65/65, 74/74 and
80/80 at 167, 1013, 5003, 20021 and 50021, against L(η)'s 41 zeros and the conductor-p smooth counts 44.7 … 81.0
(`sector_split`). None lies at ½ + iγ_η or 1 + iγ_η (median distance to the nearest γ_η 0.19–0.26, against mean spacing
0.50–0.93). The sector zeros follow the zeros of the real and imaginary parts of Φ(1 + it), up to a front that grows with p.
L(η)'s zeros are produced by the sum Λ⁺ + Λ⁻ and carried by neither sector. Line-zeroing to t = 40 holds as well for 34
control sectors of 17 random photon-free vectors at 167, 1013 and 5003.

**Hermite–Biehler.** On (0, 40], the zeros of A(t) = Λ⁺(1 + it) and B(t) = Λ⁻(1 + it)/i interlace except at 167, where
N₀ = 2 and the window holds only n = 1. There, 12 failures bracket exactly the six zeros of Λ_S with Re s ≥ 1. There is no
failure at 1013, 5003, 20021 or 50021 (`sector_split`). Random photon-free controls interlace too, so at these heights
interlacing is generic for photon-free Brandt vectors. What the η window does is keep Λ_S's zeros to the left of Re s = 1:
their largest real part is 0.903 at 1013 and 0.716 at 5003, against 0.946–1.031 and 0.888–0.953 for the controls.

**The conductor and the ghost** (`fricke_parity`). Each Λ^± is self-dual, with the full Γ-factor and conductor p. Their zero
counts follow conductor p to within one zero: 31/30 against the smooth 30.8 at 1013 (T = 25), 28/28 against 28.4 at 5003
(T = 20), 14/14 against 14.3 at 20021 (T = 10). The drop from conductor p to p/N₀ ≈ 108 (the sealed `F_eq_conductor_form`)
is the leading log-derivative of D = s₊ − s₋, the difference of the sectors, and is in neither sector. The Brandt pencil
4q − S(q)² has no negative direction on the W = −1 eigenspace and exactly one on W = +1 (the photon). That is forced, and
sealed as `RH.LocalWeil.pen_frickeOdd_nonneg`. P_η has no photon component, so both Fricke sectors of the η orbit are
positive semidefinite in the Eichler, Pen₂ and Pen₃ metrics at 1013, 5003 and 20021.

## 4. The window edge

Let m = 108N₀ − p and let r_K(m) be the number of ideals of ℤ[ω] of norm m. Then

  D(N₀) = 2·r_K(m),  S(N₀) = 6a_η(N₀) + 2a_η(m),

and the same holds for every n with 108n < 2p: 1073/1073 for D and for S at the 174 primes p ≡ 2 (mod 3), 167 ≤ p ≤ 2591
(`gross_waldspurger`, I5). It also holds in the cached rows at 5003 (m = 73: D = 4, S = −2), 20021 (m = 67: D = 4, S = −2)
and 50021 (m = 91 = 7·13: D = 8, S = 2). Over the 174 primes D(N₀) takes the values 0, 2, 4, 6, 8 at 15, 19, 121, 10 and 9
of them. Equivalently, s₊(N₀) − 3a_η(N₀) = Σ_{N𝔞=m}(1 + η(𝔞)) ≥ 0 and s₋(N₀) − 3a_η(N₀) = −Σ_{N𝔞=m}(1 − η(𝔞)) ≤ 0.

**A correction.** `fricke_parity` measured s₊(N₀) = +1 and s₋(N₀) = −3 (so S(N₀) = −2, D(N₀) = 4) at 1013, 5003 and 20021,
and recorded the pair as unexplained, the same at all three levels. It is the value at 88 of the 174 primes, and one of nine
other pairs at the other 86; at 50021 it is (5, −3). At 1013, 5003 and 20021, m = 67, 73, 67 is a split prime with
a_η(m) = −1. The pair is not a law; I5 explains it, and the `fricke_parity` receipt carries the supersession line.

**The reading** (the `gross_waldspurger` agent's derivation). S sees only the class-group-invariant part of the CM block of
B(n), and D only its orientation-reversing part. D(n) = 0 below N₀ says that B(n) commutes with the class-group action
below the Gross–Zagier norm p/108, and D(N₀) counts the first orientation-reversing homomorphisms. The all-k extension
Σ_k r_K(k)·r_K(108n − pk) fails at k ≥ 2 (D 1180/1218, S 1214/1218); §6 gives the reason.

## 5. The edge and the front

Source: `front_law` unless stated.

E is the Mellin transform of g = θ_S − 6θ_η over (0, ∞). This is the sealed `F_sub_L_eq` rearranged; three evaluations agree
to 1e−12…1e−15 at 5003–20021.

**One shell.** With X = 2π√p/108, g(t) is close to C·t^{−1}e^{−X(t+1/t)}. The exponent of t, read at t = 1, is 0.9997, 1.0000,
1.0000, 1.0000, 1.0002 at 5003, 10007, 20021, 50021, 100019. Since ∫₀^∞ t^{s−2}e^{−X(t+1/t)}dt = 2K_{s−1}(2X),

  E(s) ≈ 2C(p)·K_{s−1}(4π√p/108),

to 4e−4, 6e−6, 2e−7 and 1e−6 at 5003, 10007, 20021 and 50021 for t < 2X. K_{it}(2X) is real, so on Re s = 1 the leading error
enters only Λ⁺. To first order, a zero of Λ⁺ (of Λ⁻) moves from the phase point of Φ by −Re E (−Im E) divided by |Φ|φ′. Here
φ′ = log(√p/2π) + Re ψ(1 + it) + ∂_t arg L(η, 1 + it) is the archimedean term of the sealed `logDeriv_Lam_right`. Prediction
over measurement is 0.980–1.015 (median 1.0000) over 267 zeros at five levels.

**The turning point.** K_{it}(2X) is evanescent for t < 2X and oscillates beyond it. The turning point is
t = 2X = 4π√p/108 = 0.1164√p. Below it the error decays; above it, the error no longer grows (the first-order displacement has
median 2.6–7.7e−3 on (2X, 2X + 4)). The record's front 0.0741√p = 8√p/108 (5.24, 10.48, 16.57 at 5003, 20021, 50021) was
never measured. It is (2/π)·2X, the tangent of the true exponent at t = 0, and the "> 20" quoted with it is the top of a
certificate box. The measured fronts are of two kinds:
- F2, the first height with |F − L| ≥ 10⁻⁶ at σ = ½: none (5003), 3.11 (20021) and 9.71 (50021); from E, 3.15 and 9.73.
- F3, the first sector zero displaced by δ. At δ = 1e−6 for Λ⁺: 0.69, 1.75, 6.50, 14.53, 23.87 at 5003, 10007, 20021, 50021,
  100019, that is 0.08 to 0.65 of 2X.

Both F2 and F3 are functionals of E.

**C(p).** |C|/√(p/108) depends only on p mod 27: 1.58432 (p ≡ 8), 1.14721 (≡ 14), 2.38863 (≡ 17) and 3.5745 (≡ 11), read at
five levels. It was predicted before the levels were built at six unseen levels (29033, 29303, 29147, 29201, 29123, 29231)
and came true to 5 digits (differences 5.9e−7 … 2.6e−6). C is the same for the trivial row and the η row: −10.776 against
−10.783 at 5003, and equal to 5 digits at the four larger levels. `front_law` found the sign of C fixed neither by p mod 27
nor by any small Legendre symbol. `shell_lattice` derives it (§6): |C| is set by p mod 27 and, within a class mod 27, the sign
by p mod 4.

**Collisions.** The registered rule is NEG. It was tested on the symmetric photon level Ξ_p, and said: a close pair leaves the
line when the level error exceeds half the gap, and separates back as p grows. The unsigned rule gives 7, 7, 8, 4 and 0 false
positives at 5003, 10007, 20021, 50021 and 100019 (t ≤ 26). Pairs are not monotone in p:
- 11.25/11.33: off the line at 5003, on it at 10007;
- 6.80/6.88: on at 5003, off at 10007;
- 24.93/25.01: on at 20021, off at 50021.

What decides is the sign. A pair leaves the line only when the error has the sign opposite to the hump of Λ_* between the two
zeros, and exceeds it. With the closed-form error this sign rule has no false positive or false negative at 10007 (t ≤ 17.5),
at 20021, 50021, 100019 (t ≤ 26), and at 5003 (t ≤ 16). At the smallest levels it fails beyond 1.5 to 2 times the turning
point. Collisions also occur below the turning point: 6.80 < 11.64 at 10007, 15.70 < 16.46 at 20021, 24.93 < 26.02 at 50021.

**The sealed bound.** The decaying factor of `norm_F_sub_L_le` is exp(−N/(4·scale q)). With scale q = √p/2π and N ≈ p/108,
this is exp(−(π/2)√p/108), one eighth of the true exponent 4π√p/108. With its target-theta term set to zero, it certifies no
10⁻⁶ front at any p ≤ 10⁶ (its value at t = 0 is 2.2e6 … 7.4e6 at the five levels). It first falls below 10⁻⁶ at p = 7.7e6.

## 6. The shell swap and the lattice

**Parity** (`front_law`, `THESIS_READ.md`; checked by hand and to 12 digits). On the theta side, s ↦ 2 − s is
ι: g(u) ↦ u⁻²g(1/u). For real g on Re s = 1, Re E is the Mellin transform of (g + ιg)/2 and i·Im E is that of (g − ιg)/2, so an
ι-fixed edge has Im E ≡ 0. The one-shell form is ι-fixed, which is why it gives no Λ⁻ front: a parity fact, not an
approximation. (Λ⁻ fronts do exist: 5.77, 11.76, 19.11, 38.29 at δ = 1e−6 at 5003, 10007, 20021, 50021.)

The ι-odd part is the next pair of shells. ι sends the term u⁻¹e^{−X(ju + m/u)} to (m, j); it fixes (1,1) and swaps
(1,4) ↔ (4,1). The pair's Mellin factor at s = 1 + it is 2i·sin(t log 2), with Bessel argument 4X, so

  Im E(1 + it) ≈ 2(c₁₄ − c₄₁)·sin(t log 2)·K_{it}(8π√p/108),

with nodes at t = πk/log 2 = 4.53, 9.06, … that do not depend on p. This was found post-hoc. Prediction over measurement is
1.0000 (IQR 0.99996–1.00001) at 50021 and 0.9967–1.0001 at 20021.

**Lean, Gate A on main.**

```lean
theorem inv_eq (g : ℝ → ℂ) (s : ℂ) :
    mellin (fun u : ℝ => (u : ℂ)⁻¹ ^ 2 * g u⁻¹) s = mellin g (2 - s)
theorem im_eq_zero_of_inv_fixed (g : ℝ → ℝ) (hg : ∀ u : ℝ, 0 < u → u⁻¹ ^ 2 * g u⁻¹ = g u) (t : ℝ) :
    (mellin (fun u : ℝ => (g u : ℂ)) (1 + t * I)).im = 0
```

(`RH.Mellin.inv_eq`, `RH.Mellin.im_eq_zero_of_inv_fixed`; `thm:mellin-inv-eq`, `thm:mellin-im-eq-zero-of-inv-fixed`.) The
auditor proved both in a scratch snippet from Mathlib's `mellin_cpow_smul` and `mellin_comp_inv`. They carry no convergence
content, because Mathlib's `mellin` is 0 where the integrand is not integrable. That ι is W on the level's edge is not stated
(`dag/plans/2026-10-26_lean_candidates.md` item 1; `intake/LOG.md`).

**The lattice** (`shell_lattice`). Let L_ab = I_a·conj(I_b) be the 9 Hom lattices between the three CM(−108) cells. With
μ_a² = −27, σ(x) = μ_a x μ_b⁻¹ splits L_ab ⊗ ℚ into two planes:
- a CM plane (σ = +1), a primitive form of discriminant −108;
- a J plane (σ = −1), which in units p/108 is again a primitive form of discriminant −108.

Poisson summation on the CM plane only gives exactly

  θ_S(u) − 6θ_η(u) = u⁻¹ Σ_{j,m≥1} c_jm e^{−X(ju + m/u)},  c_jm = √(p/108)·Σ_{a,b} ζ₃^{b−a} Σ_{β: j} Σ_{ξ: m} e(ξ·c_ab(β)),

and so E(s) = Σ 2c_jm (m/j)^{(s−1)/2} K_{s−1}(2X√(jm)). The edge is the theta of the rank-4 lattice (J plane) ⊕ (dual CM
plane), of signature (2,2), glued over ℚ(ζ₅₄). The full four-dimensional Poisson summation is the Fricke map (thesis
script 70 at 167, LIVE_PROOF §7.14 row 2). The edge is the half-Poisson, and ι moves it from the CM plane to the J plane. This
was checked exactly at 13 levels. The lattice series reproduces the measured edge on u ∈ [1/3, 3] to 2.9e−15 (167) … 2.5e−7
(100019), with nothing fitted, and g(1)e^{2X} equals the measured C to 1.3e−16 (167) … 1.3e−8 (100019).

**Closed forms.** With b² ≡ −p (mod 27) and b ≡ (p − 1)/2 (mod 2):

  c₁₁ = 4√(p/108)·cos(πb/27),  c₁₄ = 8√(p/108)·cos(2πb/27),  c₄₁ = −c₁₄/2,  so Δ = c₁₄ − c₄₁ = 12√(p/108)·cos(2πb/27).

These hold exactly in ℚ(ζ₅₄) at 503/503 primes 167 ≤ p < 20000, covering all 18 classes mod 108. κ(p mod 27) = 4|cos(πb/27)|
reproduces `front_law`'s four values. It takes 9 values on the 9 classes, and it is a quadratic Gauss-sum-type quantity, not
the cubic residue symbol of p, 2 or 3.
- c₁₁ is carried by the one diagonal pair (a, a) that has both a principal J plane and a principal dual CM plane. Its weight
  is ζ₃⁰ = 1, so c₁₁ does not see the character row, which is why C_photon = C_η.
- That carrier is the W-fixed cell at 13/13 levels. This is read off, not derived.
- The sign of C is set by the parity of b, that is by p mod 4 within a class mod 27. All 13 signs are reproduced, including
  29033 (+) and 29303 (−), both ≡ 8 mod 27.
- The whole table depends only on p mod 108. At each of 12 levels it is σ_a(table at 5003) for one σ_a ∈ Gal(ℚ(ζ₅₄)/ℚ),
  times ±1 on the entries with j and m both odd.

**No (1,3) shell.** j and m run over the values of primitive forms of discriminant −108: {1, 4, 7, 9, 13, 16, 19, 25, 27,
28, …}. 3 is not among them, because a form [3, b, c] of discriminant −108 is imprimitive. The cause is the conductor 6 of
ℤ[6ω]. In the data, |c₁₃|/√(p/108) < 2e−11 at 5003. The same reason accounts for the k ≥ 2 failure of §4: the ℤ[ω] counts
r_K(k) are nonzero at k = 3, while the disc −108 shell counts vanish there. This supersedes the attribution to "the Möbius
correction for non-optimal embeddings" in `gross_waldspurger`.

**The thesis's shells.** `THESIS_READ.md` finds the thesis sentence "the two shells swap in the involution" in two other
senses, neither about this edge. One is the two Elser–Sloane shells of the golden fold of E₈ under √5 ↦ −√5: a different
involution on different shells. The other is script 70 at 167 (Poisson = Fricke on Hom lattices, with the W = −1 sector on
the swapped cells): the same mechanism, at one level. The orchestrator's reading H80 was that the run's swap and the
thesis's √5 ↦ −√5 are one conjugation, the same at the real place and different over ℚ. It is NEG on five counts:
- there is no split rank-2 sublattice with norm form jm;
- ℚ(√5) never occurs: 5 is inert in ℚ(ω), and the coefficients lie in ℚ(ζ₂₇)⁺;
- the plane of a single term is split over ℚ exactly when jm is a square, so both kinds occur;
- ℚ(√d) ⊗ ℝ = ℝ ⊕ ℝ holds for every such plane, so the real-place coincidence is generic;
- the map exchanging the planes is Fricke/Poisson, not Galois.

What stands of H80: the window is the definite CM theta, and the edge an indefinite (2,2) Siegel theta whose Mellin transform
is K-Bessel.

## 7. The diagonal and the swap ratio

Source: `diagonal_shells`, receipt `compute/receipts/2026-10-26_diagonal_shells/`. It computes c_jm exactly in
ℚ(ζ₅₄) for j, m ≤ 100 at 19 levels covering all 18 classes mod 108 (167, 1013, 5003, fifteen primes between 1019 and 1889,
and 20021). The four exact checks of `shell_lattice` pass at each level, and the tables agree with `shell_lattice` on their
overlap.

**The diagonal is not empty.** The conjecture that c_jj = 0 for j > 1 is false.
- c_jj ≠ 0 at all 19 levels for j = 1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97.
- c_jj = 0 for j = 4, 9, 16, 27, 28, 36, 49, 52, 63, 64, 76, 81, 100.

A closed form was found after the run and is exact at all 19 levels:

  c_jj = λ(j)·σ_j(c₁₁) = λ(j)·4√(p/108)·cos(πjb/27).

λ is multiplicative on the j seen, with λ(ℓ) = 2a_η(ℓ) at the split primes seen:
- λ(ℓ) = −2 at primes ℓ ≡ 1 mod 3 where 2 is not a cube (7, 13, 19, 37, 61, 67, 73, 79, 97);
- λ(ℓ) = +4 where 2 is a cube (31, 43);
- λ(25) = 1 and λ(49) = 0.

λ is fitted to 14 values, not derived. The ι-fixed part of the edge therefore has infinitely many shells, not one.

**The zero rule.** The rule was frozen after reading only 167, 1013 and 5003. On the 27 × 27 square of values ≤ 100:

  c_jm = 0 ⇔ (2 | j and 2 | m) or (9 | j and 9 | m) or j = 27 or m ∈ {16, 49, 64, 81}.

It is exact on all 729 cells at the 16 held-out levels, with 194 zeros at each. Every zero is a cancellation over the class
group. Let Q_k be the sum of the pair sums P_ab over b − a ≡ k (mod 3). Then Q₁ = Q₂ at every (j, m), so
c_jm/√(p/108) = Q₀ − Q₁, and c_jm = 0 exactly when Q₀ = Q₁ = Q₂. A zero shell is equidistributed over Cl(ℤ[6ω]) ≅ ℤ/3: the
1 + ζ₃ + ζ₃² = 0 of the η row. No zero comes from a single pair's sum; all 194 zeros at 5003 have nonzero pair sums.

For m prime to 6, a column vanishes exactly when a_η(m) = 0. This column law was pre-registered beyond 100 and holds at 5003
to m ≤ 1000: 169 and 361 vanish and 961 does not, as predicted. The 2- and 3-adic parts of the rule are read off, not derived.

**5 and 25.** 5 is never a shell index: it is inert in ℚ(ω) and prime to 108. 25 crosses the swap freely:
c_{25j,m} = c_{j,25m} (derived before the run, exact at 19 levels), and c_{25j,25m} = σ₂₅(c_jm). The pair (1,25)/(25,1) is
ι-symmetric, with c_{1,25} = c_{25,1} = σ₅(c₁₁) ≠ 0, so it feeds Re E and never Im E.

**The swap ratio** (post-hoc). ρ(j, m) = c_mj/c_jm is rational and the same at all 19 levels for 161 of the 213 swapped
pairs. For m prime to 6 it is multiplicative:
- ρ(1, ℓ) = −2 when 2 is not a cube mod ℓ;
- ρ(1, ℓ) = +1 when 2 is a cube mod ℓ (31, 43);
- ρ(1, 4) = −1/2, which is c₄₁ = −c₁₄/2, and ρ(1, 25) = 1.

The ι-odd part (1 − ρ)c_{1m} of the pair (1, m)/(m, 1) feeds Im E at frequency ½ log m. It vanishes exactly at m = 25, 31 and
43. The cubic residue symbol of 2 enters here, where it did not enter κ. As a check against the measured edge, c₁₇ and c₇₁
agree with the reading at 5003 to 2.4e−11 and 2.0e−12 (relative).

## 8. W in the strip

Source: `w_in_strip`, receipt `compute/receipts/2026-10-26_w_in_strip/`; levels 5003 and 20021.

Let E^±(s) = (E(s) ± E(2 − s))/2. These are the Mellin transforms of g^± = (g ± ιg)/2. For u ≥ 1 the `fricke` field gives
g^± = θ_{S^± − 3a}(u) ∓ 3√(p/108)·u⁻¹θ_a(up/108), with S^± = (S ± D)/2; both coefficient vectors vanish on the window. So E^±
are finite sums of incomplete Gamma functions, evaluated in 256-bit and 384-bit arithmetic. On the line, E⁺(1 + it) = Re E
and E⁻(1 + it) = i·Im E, to 2.7e−13 and 1.5e−13 of |E|; this is what `im_eq_zero_of_inv_fixed` states.

**What Pólya gives.** For x > 0, K_ν(x) as a function of ν has zeros only on Re ν = 0 (Pólya 1926; checked here as winding
0.0000 for x = 2X and 4X at both levels). So the transform of a single shell, 2C·K_{s−1}(2X), has zeros only on Re s = 1. So
does the odd pair, 2Δ·sinh((s − 1)log 2)·K_{s−1}(4X), by Pólya together with the zeros of sinh. Below the turning points E^±
are these single terms to 1e−3…1e−6. There, E⁺ has no zeros on the line (its first is at 11.995 at 5003 and 21.229 at 20021),
and E⁻ vanishes only at the sinh nodes.

**What breaks it.** The (1,4)/(4,1) pair enters E⁺ as 2Σ·cosh((s − 1)log 2)·K_{s−1}(4X), with Σ = c₁₄ + c₄₁. Off the line its
modulus grows like 2^{|σ−1|}, and a sum of two K's with different arguments has zeros where the two terms balance. Off-line
zeros of E^± were found:
- 5003, E⁻: 0.0425 + 32.8794i and 1.9575 + 32.8794i, inside the registered box (winding 1; mpmath gives |E⁻| = 7e−36 there
  against 1e−22 nearby), and a second pair at 0.6233 + 50.7044i.
- 20021, E⁻: none in the box to t = 40, but pairs inside the strip at 0.6744 + 55.5048i, 0.3451 + 63.3686i and
  0.0724 + 66.7477i.
- 20021, E⁺: a pair at −0.0136 + 31.2113i, 0.0136 outside the strip.

The two-term model places the 20021 E⁺ zero to 2e−5 in Re s (post-hoc; checked at two measured zeros only: at 5003 it
gives −0.558 + 18.765i against the measured −0.429 + 18.404i). So "the W-parity parts of the edge are line-zeroed" holds
only in the single-shell range, which grows like √p.

**The level's off-line zeros.** Φ was computed independently of E. At every zero of Λ_S (39 at 5003, 40 at 20021),
Φ + E⁺ + E⁻ = 0 to ≤ 2.4e−12 of the largest piece at 5003 and ≤ 2.0e−9 at 20021. Below about 2X the zero is a balance of Φ
and E⁺. Take the four off-line zeros of Λ_S at 5003 (0.534 + 7.201i, 0.557 + 8.648i, 0.560 + 9.825i, 0.470 + 10.725i): there
|Φ| = |E⁺| to 0.07–5.8% (0.006–5.8% over the seven zeros with t ≤ 10.73), and arg E⁺ − arg Φ = π to 0.051. At the zeros below
about 2X, |E⁻|/|E⁺| is 6e−4…7e−2 at 5003, and 2e−7…5.6e−2 at 20021 (the 21 zeros with t ≤ 24.1, phase to 0.030). Above 2X
the three pieces are of comparable size. None of the three vanishes at a zero of Λ_S (the smallest piece-to-largest ratio at
5003 is 6.2e−4; at 20021, 16 of the 40 zeros have E⁻ below 1e−3 of the largest, the smallest 2.1e−7).

**The control.** The random photon-free vectors at 5003 have no window and so no target: for them E = Λ_S, and E^± are their
sectors. All their zeros in the box are on Re s = 1, 65/65 per sector. The η row's own sectors Λ^± are line-zeroed too
(`sector_split`). The η edge parts E^± = Λ^± − Φ^± are not: subtracting the target is what breaks line-zeroing.

## 9. What was refuted

### 9.1 About the η row's finite level

| reading (where it stood) | what holds instead | receipt |
|---|---|---|
| the level weights have one root number; 𝒮_p = Σ w_f L(f,s) is a positive combination with a common sign (LIVE_PROOF §0.4 item 3, §7.5, §7.9–7.11) | Gross's e_D (trivial character) has weight 0 on ε = −1, but P_η has mass 3/3; the central values in w_f all have root number +1, while the summed L(f, s) have ε_f = ±1 | `sector_split`, `gross_waldspurger` |
| the W eigenvalue on a newform is −ε_f (the brief) | a_p = −w_p = +ε_f; D_Lean = −D_Sage | `sector_split` |
| each Fricke sector carries L(η)'s zeros at ½ + iγ_η ("zeros moving to ½" sector by sector) | every sector zero is on Re s = 1 to t = 40, none at ½ + iγ_η; L(η)'s zeros belong to the sum | `sector_split` |
| the one-root-number sectors are Davenport–Heilbronn above the front; the 5003 strip zeros are few-term concentrations | sectors line-zeroed to t = 40; top three terms carry 0.067–0.084 of Σ\|t_f\|, as at random strip points | `sector_split`, `gross_waldspurger` |
| a close pair leaves the line when the error exceeds half the gap, and separates back as p grows | the sign rule; pairs not monotone in p | `front_law` |
| the fronts 5.2, 10.5, > 20 are measurements | the formula 8√p/108 and a certificate-box top; turning point 0.116√p | `front_law` |
| the conductor drop lives in the Fricke-even channel; a Fricke sector of the η row carries the ghost | both sectors have conductor p, the −log N₀ is in D; the η orbit is ghost-free in both sectors | `fricke_parity` |
| `FrickeParityGram` (the Fricke-parity Gram recipe) | false at 1013, 5003, 20021 for every Fricke-odd row and coefficient map (rank 15 against M ≤ 8) | `fricke_parity` |
| s₊(N₀) = +1, s₋(N₀) = −3 at every level | I5; (1, −3) at 88 of 174 primes, (5, −3) at 50021 | `gross_waldspurger` |
| the run's shells and the thesis's are one conjugation (ℚ(√5), same at the real place) | different objects: a (2,2) Siegel theta over ℚ(ζ₅₄); Fricke, not Galois | `shell_lattice` |
| κ(p mod 27) is the cubic residue symbol of p | κ = 4\|cos(πb/27)\| | `shell_lattice` |
| a (1,3) shell is expected if the shells are ℤ[ω]-ideal norms | none: the conductor 6 of ℤ[6ω] | `shell_lattice` |
| the k ≥ 2 failure of I5's extension is the Möbius correction for non-optimal embeddings | ℤ[ω] counts against disc −108 shell counts (the exact k ≥ 2 terms not computed) | `shell_lattice` |
| c_jj = 0 for every j > 1, so the ι-fixed part of the edge is the single shell (1,1) (registered before the run) | c_jj = λ(j)σ_j(c₁₁), nonzero for 14 of 27 values ≤ 100, exact at 19 levels; the smallest counterexample is c₇₇ = −2σ₇(c₁₁), and c₂₅,₂₅ = σ₂₅(c₁₁) was derived before the run | `diagonal_shells` |
| every zero of the W-parity parts E^± of the edge in 0 < Re s < 2 is on Re s = 1 ("W in the strip is obvious"; registered before the run) | off-line zeros at 5003 (0.0425 + 32.8794i, inside the registered box; 0.6233 + 50.7044i) and 20021 (t ≥ 55.5; a pair of E⁺ 0.0136 outside the strip at t = 31.2); Pólya protects each single shell, not their sum | `w_in_strip` |
| the far zeros of Λ_S sit where consecutive ideal-count terms balance, Re w ≈ N₀·log\|D(n+1)/D(n)\| (two-term heuristic); the polynomial approximation in e^{−w/N₀} | 1 of 23 zeros within 0.5 (the values are 13.52, 19.06, 32.58); the polynomial puts 20 points at Re w 5.1–6.1 where the zeros reach 17.9; the zeros are those of the full ideal-count series (§12) | `far_left_zeros` |
| the far-left zeros march left linearly in p, with height spacing 2πN₀ | a law per residue class m₀ = 108N₀ − p in τ = w/N₀: median Re w 7.35, 7.66, 8.62 on a fixed band; 5 zeros in the scaled box at 50021 (m₀ = 91); mean spacing 52 against 295 at 5003; weights 8.3e13, 1.1e114, 4.5e113, not monotone in p | `far_left_zeros` |

### 9.2 Other negatives of 2026-10-26 (not about the η row's finite level)

- `ward_identity`: "Ward centering, the Grassmann counterterm and the photon renormalisation are one subtraction in three
  coats" is NEG at 167, 1013, 5003. The one exact identity is 1 − P^{1−s} = −(s − 1)∂ₛK_{log P}(s), which is a tautology once
  ∂ₛK is computed. The Brandt photon line is ζ(s)ζ(s − 1)(1 − p^{1−s}).
- `hecke_generator`: the window kernel's Krein–Langer generator does not lie in the Hecke algebra in any form tried (167,
  1013, 5003).
- `kappa_resonance`: "primes are resonances" is NEG. κ conservation holds, and is automatic for a continuous pencil with
  positive Gram.
- The audit of `dual_remainder` (LIVE_PROOF §8, 2026-10-26, `dag/plans/2026-10-26_dual_remainder_audit.md`): no massaged
  window form is both new and strong enough. On window-supported test functions, the level's form is decided by its far-left
  zeros (Re s down to −18.2 at 5003; these are the zeros of §12).

## 10. What is in Lean

**Sealed, used above** (each `p2m_exact_reverting` on main, tag `sealed/<id>`): `RH.CMStrip.F_sub_L_eq`,
`RH.CMStrip.norm_F_sub_L_le`, `RH.CMStrip.completed_swap`, `RH.CMStrip.F_eq_conductor_form`,
`RH.BrandtTower.exists_cusp_spectral_data_full`, `RH.CMStrip.StripLevel.level_explicit_formula`,
`RH.CMStrip.StripLevel.level_explicit_formula_edges`, `RH.CMStrip.StripLevel.level_explicit_formula_edges_conductor`,
`RH.CMStrip.StripLevel.level_explicit_formula_edges_unconditional`, `RH.CMStrip.StripLevel.exists_level_explicit_formula`,
`RH.CMStrip.StripLevel.logDeriv_Lam_right`, `RH.LocalWeil.pen_frickeOdd_nonneg`, `RH.CMStrip.strip_tendsto`,
`RH.CMStrip.strip_zeroFree_iff_at`, `RH.BrandtProbe.brandt_rows_zeroFree_iff`; and in component 1,
`RH.riemann_hypothesis_of_zeta_ne_zero`. They rest on the structures `RH.CMStrip.StripLevel` and `BrandtTower`, whose fields
are inputs and are never constructed here. The axiom line of `lake build FinalCheck` is last recorded in LIVE_PROOF §0.1 as
`[propext, sorryAx, Classical.choice, Quot.sound]`, the `sorryAx` being the open leaf. No build was run for this draft.

**Gate A on main: the shell-swap statements** (`replan/shell-swap`, merged; read-back `dag/readbacks/2026-10-26_shell_swap.md`).

| statement | reads as (blind auditor) | auditor's note |
|---|---|---|
| `RH.Mellin.inv_eq` | M[u⁻²g(1/u)](s) = M[g](2 − s) for every g : ℝ → ℂ and s | true; proved in scratch Lean; no convergence content |
| `RH.Mellin.im_eq_zero_of_inv_fixed` | a real ι-fixed g has a real Mellin transform on Re s = 1 | true; proved in scratch Lean; not vacuous (u⁻¹e^{−(u+1/u)} gives 2K_{it}(2)) |
| `RH.CMPoints.fricke_pairing_eq_zero` | Σ_k conj(ω^k)ω^{σk} = 0 for any transposition σ of ZMod 3 | true (1 + ω + ω² = 0); not tied to a Fricke operator or the Brandt inner product |
| `RH.CMPoints.fricke_mass_eq_half` | the σ-even and σ-odd parts of ω^k each have squared norm 3/2 | true; total 3 with unit weights, not 6 (docstring clarified) |
| `RH.BrandtTower.exists_cusp_spectral_data_signed` | `_full` plus ε_f = ±1, λ_f(p) = ε_f, ⟨P, T(n)T(p)P⟩ = Σ w_f ε_f λ_f(n) | true; a strict strengthening of `_full`; ε_f is the T p eigenvalue = a_p = −w_p (docstring made explicit) |
| `RH.CMStrip.StripLevel.Lam_re_im_on_line` | (Λ_S − Λ_D)/2 = Re Λ_S and (Λ_S + Λ_D)/2 = i·Im Λ_S on Re s = 1 | true; forced by real w, λ and `fricke`; opposite signs false |

No statement changed after the read-back. These statements have no source declaration, so their solutions cannot be
generated by skeleton subtraction. How they will be produced is to be settled before Gate B.

**Sealed: unit 6, the Bessel cluster** (Gate A read-back `dag/readbacks/2026-10-26_unit6_bessel.md`; Gate B on main in d8643a5,
`intake/LOG.md`, 2026-10-26; tags `sealed/RH_Bessel_*`, 15).
- The unit is one Definitions bundle, `Def_RH_Bessel` (`besselKernel`, `besselKernel_def`), with
  `besselKernel ν x = ∫₀^∞ e^{−x(t+t⁻¹)/2}t^{ν−1}dt`, which is 2K_ν(x) for x > 0 (and 0 for x ≤ 0, where Mathlib's integral takes
  the junk value), and 15 statements. All are ported from the Prove2me FLT `LanglandsTunnell.ArchBessel` cluster, up to the
  namespace root (`RH.Bessel`), and they form a separate component: `FinalCheck` is unchanged, since the root's import closure
  holds no Bessel module.
- With k = besselKernel, ∫₀^∞ u^{s−2}e^{−X(u+1/u)}du = k_{s−1}(2X) holds by definition. Two of the 15 are what the front law's
  Bessel form needs. `RH.Bessel.ArchBessel.integrableOn_exp_neg_mul_add_inv_mul_cpow` says the integrand is integrable for
  every index ν and every x > 0, so the integral is not Mathlib's junk 0. `RH.Bessel.ArchBessel.mellin_besselKernel_eq_mul_Gamma_mul_Gamma`
  says that for |Re ν| < Re s, `MellinConvergent` holds for k_ν and `mellin` k_ν s = 2^{s−1}Γ((s+ν)/2)Γ((s−ν)/2), the transform
  in x. The rest of the unit is Mellin uniqueness, the index recurrence, the derivative and the Bessel ODE, ∃ x > 0 with
  k_ν(x) ≠ 0, a second integral form, the Mellin transform of k_μk_ν, two Beta-type integrals, Mellin convergence and
  positivity at real s for w^N e^{−b(w²+w⁻²)}, and the Whittaker-pair and Rankin–Selberg statements that import the
  definition.
- It does not contain k_{−ν} = k_ν, any asymptotics or turning point, or Pólya's theorem.
- The blind read-back was done: none vacuous, none false, none a Mathlib restatement.
- Gate B: the 15 solutions are the first accepted Prove2me submissions, generated by the pipeline with the platform's option
  lines dropped. All build at the default heartbeat budget (no split, no raise); `#p2m_type_eq` holds 15/15; `#print axioms` is
  `[propext, Classical.choice, Quot.sound]` for all 15 solutions and all 15 statements. The 15 tags are on main.

**Candidates not yet stated.**
- ι = W on the level's edge (lean_candidates item 1, left out of the shell-swap Gate A).
- `norm_F_sub_L_le` sharpened to the rate e^{−4π√p/108} (item 5).
- The symmetry and asymptotics of K (item 6).
- Pólya in Mellin form: for X > 0 and Re s ≠ 1, mellin (u ↦ u⁻¹e^{−X(u+1/u)}) s ≠ 0 (`w_in_strip`, candidate 1).
- The odd pair 4·sinh((s − 1)log 2)·K_{s−1}(4X) vanishes only on Re s = 1 (`w_in_strip`, candidate 2).
- The half-Poisson identity, which needs a rank-2 version of Mathlib's `Complex.tsum_exp_neg_quadratic` (`shell_lattice`).
- A `decide` certificate that 5 represents 0 only trivially for the three disc −108 forms (`diagonal_shells`).
- I5 as a statement, with the r_K values as `decide` certificates; and its consequence that Λ_S has zeros with
  Re s ≤ 2 − c(m₀)·N₀ (`far_left_zeros`, §12).
- D(N₀) = 2r_K(108N₀ − p) as a certificate at 167, once Brandt matrices exist in Lean (they do not at the pin).
- The `ward_identity` statements, uncompiled in that receipt's `identity.lean.txt`.

One statement must not be made: "every zero of E^± in 0 < Re s < 2 lies on Re s = 1". It is false at 5003 (§8).

## 11. Conjectures with their evidence

The hints register (`dag/plans/2026-10-26_hints_register.md`, Counts block) has 84 hints (H1–H76, H78–H85; H77 is a note and
is not counted): 20 untested, 59 touched (9 of them partial), 5 superseded. H78, H81, H82, H83 and H85 are among the
untested; H84 is touched.

**H78: the level function as a twisted harmonic first moment.** By I3, 𝒮_p(s) = Σ_f w_f L(f, s) =
(2π√108/p)·Σ_f [L(f ⊗ ρ_η, 1)/L(Sym²f, 2)]·L(f, s). Read this way, the window S(n) = 6a_η(n) for n < p/108 says that the
twisted first moment equals its main term with no error below the Gross–Zagier norm, and I5 is the first error term. The
window, the Fricke dual and the positivity (`RowFamily.window`, `DualRow`, `exists_cusp_spectral_data_full`, three separate
inputs in the Lean) would then be one object: S₃ on the CM points, plus Waldspurger with sign +1.
- For: I3 at 30 forms and two levels to 1e−7, with the explicit constant; I4 with the predicted 2/3; I1 and I5 exact at 174
  primes; and the 3/3 split, D(1) = 0, the fixed cell, the edge at p/108 and D(N₀) all follow from the one structure
  (`gross_waldspurger`). I5 also holds for every n with 108n < 2p at 5003, 20021, 50021: 46, 185, 463 values, 0 mismatches
  (`far_left_zeros`).
- Against: nothing connects the moment to where the zeros are. The terms show no few-term structure at the 5003 strip zeros.
  w_f ≥ 0 was already a theorem, so moving the weights to L-values gives no new sign. The k ≥ 2 terms (n ≥ 2N₀) are not
  pinned down (§6 gives only why the naive form fails); `far_left_zeros` shows they are not needed for Re w ≥ 8.
- Literature not yet checked: the exact averages of Michel–Ramakrishnan and Feigon–Whitehouse are the likely source, and
  neither paper is in `literature/` or has been read.

**H81: the general w_jm.** For every prime p ≡ 2 (mod 3),
E_p(s) = Σ_{j,m} 2√(p/108)·w_jm(p mod 108)·(m/j)^{(s−1)/2}·K_{s−1}(4π√(jmp)/108). Here w_jm ∈ ℤ[ζ₅₄] ∩ ℝ would be given by a
finite Weil-representation (theta-lift) formula on the discriminant forms of the two disc −108 planes.
- For: the series is exact (`shell_lattice`); c₁₁, c₁₄, c₄₁ are in closed form with 503/503 holdout; the Galois covariance in
  p mod 108 holds at 12 levels; and c_jj = λ(j)σ_j(c₁₁) with the frozen zero rule exact at 16 held-out levels
  (`diagonal_shells`).
- Against: the general w_jm is not written down. That the carrier is the W-fixed cell is read off, not derived. λ(j) is
  fitted, and the 2- and 3-adic zeros are read off. The D row was not computed.

**H82: the Φ + E⁺ balance as the mechanism of the level's off-line zeros.** Entered in the register (untested) with the
`w_in_strip` receipt. Below the turning point 2X, the off-line zeros of Λ_S are where the W-even edge error E⁺ cancels the
target Φ, with E⁻ a correction of 6e−4 to 7e−2 of E⁺ at 5003.
- For: the four 5003 zeros (|Φ| = |E⁺| to 0.07–5.8%, phase difference π to 0.051), the seven zeros with t ≤ 10.73 at 5003 and
  the 21 with t ≤ 24.1 at 20021; Φ + E⁺ + E⁻ = 0 at all 39 and 40 zeros of Λ_S, with Φ computed independently of E.
- Against, or open: it describes the zero and does not predict where zeros fall. Below 2X it may be a tautology (Λ_S = 0 with
  E⁻ negligible forces Φ + E⁺ = 0); the content would be the smallness of E⁻, and that no piece vanishes. It does not say why
  Φ and E⁺ are opposite in phase. Above 2X all three pieces are comparable. Two levels, heights ≤ 40. The far-left zeros of §12
  are a different range of zeros and play no part in the balance.

**H83: the swap ratio by the cubic symbol of 2, and 5 on the swap's fixed locus.** In `diagonal_shells` (post-hoc for the
ratio and the diagonal), ρ(1, ℓ) = −2 when 2 is not a cube mod ℓ and +1 when it is (31, 43); λ(ℓ) = 2a_η(ℓ) on the diagonal;
c_{25j,m} = c_{j,25m} and c_{25j,25m} = σ₂₅(c_jm). Conjectured for every inert prime ℓ ∤ 108p in place of 5, and for ρ(1, ℓ) at
every split ℓ.
- For: ρ is rational and level-independent for 161 of 213 swapped pairs, and multiplicative for m prime to 6 (ρ(1, 91) = 4);
  S and G were derived before the run and are exact at 19 levels; the ι-odd part vanishes exactly at m = 25, 31, 43; the zero
  rule was frozen on three levels and is exact on 729 cells at 16 more; the column law was confirmed beyond 100 by
  pre-registered predictions.
- Against: λ and ρ are fitted (14 values of λ), not derived; the 2- and 3-adic zero rules are read off; S and G are tested only
  at ℓ = 5; only 31 and 43 represent the cube case below 100; the other 52 swapped pairs (examples with 9 | m) are irrational
  and level-dependent; one row (η), no D row.

**H84: the far-left zeros as the ideal-count series** (§12). Registered before the run: the far zeros of Λ_S are the zeros of
the Dirichlet series of the ideal counts of 108n − p, at Re w ≈ N₀·log|D(n+1)/D(n)| with height spacing ≈ 2πN₀, scaling with
N₀, so they march left linearly in p and their window weights grow.
- For: 23 of 23 zeros at 5003 from the cached row and from the 30-term series (Re w ≥ 8 within 0.025); 23 of 23 and 46 of 46 at
  20021 and 50021 for Re w ≥ 19.8 and ≥ 20; I5 exact over its range at three levels; the photon row has none; the weights grow
  from 8.3e13 to 1.1e114.
- Against: the two-term balance, the height spacing, the polynomial approximation at 5003 and uniform scaling in p are NEG
  (§9.1); the law holds per class m₀ (H85), and the weight is not monotone in p.
- Touched: positive for the connection, NEG for the scaling.

**H85: the theta limit.** With τ = w/N₀ the far-left zeros converge to the zeros of the m₀ mod 108 component of the weight-1
theta series of ℤ[ω]; the obstruction to a uniform window positivity is this arithmetic object and grows with p. Conjectured
for every prime p ≡ 2 (mod 3).
- For: convergence at m₀ = 73 and 67 with error halving per doubling of N₀ (max |τ − τ_∞| 0.32 → 0.0018 and 0.70 → 0.0013); the
  zero-free bounds track the classes (x_max/N₀ = 0.6235, 0.6251, 0.3484 against 0.600, 0.619, 0.346); all 18 classes computed.
- Against: a proof sketch (dominated convergence and Hurwitz) that assumes I5 for every p, verified at three levels here and at
  the first window break at 174 primes; the theta identification is checked only through r_K; no completeness certificate;
  Re w < 5 and large heights not searched; the k ≥ 2 terms unknown; the window form not recomputed beyond 5003.

## 12. The far-left zeros and the obstruction

Source: `far_left_zeros`, receipt `compute/receipts/2026-10-26_far_left_zeros/`; the prediction (LIVE_PROOF §0.4 item 10, H84)
was registered before the run, after Tom's "is the far left windows just 2 and 3".

**What `dual_remainder` found.** At 5003 the level's own window form is indefinite (κ = 3 on the cosine span, λ_min = −1.53e13)
because of 34 far-left zeros of Λ_S, Re s ∈ [−18.2, −3.3]. The dominant one, s = −12.20 + 145.6i, weighs 8.3e13.

**The connection.** The zeros of Λ_S at s = 2 − w are the zeros of P_D(w) = Σ_{n≥N₀} D(n)n^{−w} (`fricke`, `completed`, the sign
of `sector_split`); the far-left ones are its zeros at Re w ∈ [5, 20]. For large Re w, P_D is its first terms past the window,
the ideal-count law I5: D(n) = 2·r_K(108n − p) for 108n < 2p. I5 now holds over its whole range at three levels.

| | 5003 | 20021 | 50021 |
|---|---|---|---|
| N₀, m₀ = 108N₀ − p | 47, 73 | 186, 67 | 464, 91 |
| I5 values checked, mismatches | 46, 0 | 185, 0 | 463, 0 |
| zeros, full row against series | 23 of 23 (Re w ≥ 8 within 0.025) | 23 of 23 (Re w ≥ 19.8, to 1.2e−5) | 46 of 46 (Re w ≥ 20, to 3.7e−5) |
| zeros on Re w ∈ [5, 20]; median Re w | 23; 7.35 | 76; 7.66 | 202; 8.62 |
| zeros in the scaled box | 23 | 23 | 5 |
| no zero with Re s below | −27.3 | −114.3 | −159.6 |
| dominant weight, cosine span | 8.3e13 | 1.1e114 | 4.5e113 |

At 5003 all 23 zeros of the `dual_remainder` receipt on [5, 20] × (0, 1200] are reproduced from the cached row to 1.2e−13 (count
23, so the receipt missed none). The 30-term series alone, with no Brandt data, has 23 zeros there. Every zero with Re w ≥ 8
(11 of them) is within 0.025 of the full row's, all 23 within 0.334, and the match improves with Re w (median |Δw| 0.19 on
[5, 6), 2e−4 on [16, 20)).

**The law per class.** With m₀ = 108N₀ − p, D(N₀ + k)/D(N₀) = r_K(m₀ + 108k)/r_K(m₀) does not depend on p. For τ = w/N₀ the
series tends to Σ_k r_K(m₀ + 108k)e^{−kτ}/r_K(m₀), the m₀ mod 108 component of the weight-1 theta series of ℤ[ω], and by
Hurwitz the zeros converge to its zeros. Measured: max |τ − τ_∞| goes 0.32 → 0.0018 (m₀ = 73) and 0.70 → 0.0013 (m₀ = 67) as N₀
goes 47 → about 2·10⁴, halving per doubling from N₀ = 1000 on. The 18 classes (m₀ ≡ 1 mod 6) each have 8 to 20 limit zeros per
period. Along a class the zeros recede linearly in p.

**Refuted.** (1) Uniform "march left linearly in p": the band median is 7.35, 7.66, 8.62, and 50021 has 5 zeros in the scaled
box because m₀ = 91 = 7·13 gives D(N₀) = 8 against neighbours of 4. (2) The two-term heuristic Re w ≈ N₀·log|D(n+1)/D(n)|: 1 of
23 zeros within 0.5. (3) The height spacing 2πN₀: the mean spacing is 52 at 5003 against 295. (4) The polynomial approximation
at 5003: it puts 20 points at Re w 5.1 to 6.1, where the zeros reach 17.9.

**The weights.** 8.3e13 → 1.1e114 → 4.5e113: the obstruction grows by about a hundred orders of magnitude and is not monotone in
p, because the class m₀ sets the constants. The photon row's dual has no zero on the box: it has no window, so this is an
η-row phenomenon.

**What it means.** The far-left zeros are not the Ward zeros at 2 and 3 (2 and 3 enter only through 108 = 2²·3³ and ℚ(√−3)),
nor zeros of ζ_{ℚ(ω)}. The obstruction to a uniform window positivity is an explicit arithmetic object, the ideal counts of ℤ[ω]
along m ≡ −p mod 108, not a spectral one, and it grows with p. Any statement that assumes a zero's real part is nonnegative,
such as the inherited `OAI.Bridge.TowerProbe.visible_zero_le` (`intake/raw/openai_bridge/lean/OAI/Bridge/TowerProbe.lean`, not
built here), fails at every large p by the limit law (a sketch, not a theorem), not only at 5003.

**Lean candidates** (none written). I5 as `∀ n, N ≤ n → 108 * n < 2 * p → D_Lean n = -(2 * rK (108 * n - p))`, `rK m = Σ_{d ∣ m} χ₋₃(d)`:
as a `StripLevel` field it is an input like `dual_window`; as a theorem it needs the Brandt module in Lean, which is absent.
The r_K values are decidable (r_K(73) = 2, r_K(67) = 2, r_K(91) = 4). The consequence that Λ_S has zeros with
Re s ≤ 2 − c(m₀)·N₀ needs Hurwitz or Rouché, not in Mathlib in this form.

**Caveats.** The zero search is an argument-principle sampling heuristic, with no completeness certificate. Re w < 5 and heights
above 1200·N₀/47 were not searched, except a 5003 strip (42 zeros, down to s = −25.1, weights O(1)); at 50021 the dominant
weight is over the zeros located. The limit is a sketch that assumes I5 for every p; the theta identification is checked only
through r_K; I5 for n ≥ 2N₀ is unknown (not needed for Re w ≥ 8); the window form was not recomputed at 20021 or 50021.
H84 is touched, H85 untested (§11).

## 13. What none of this says about RH

Every statement above describes how one finite level approaches its limit L(η) and how its data are organised: two Fricke
sectors, one S₃, a lattice that writes the error as K-Bessel shells. None constrains where the zeros of L(η) are. The level
error E is of the same form whether or not L(η) has off-line zeros; pinning to an off-line zero of the limit would look the
same (`front_law`). In the Λ_S normalisation, the half-plane the η window measurably clears is Re s > 1: Λ_S's zeros stay
left of it at 1013 and 5003 (`sector_split`). That is the half-plane where L(η)'s Euler product converges and its
non-vanishing is classical, not the strip where it would matter. The line-zeroing that appears (the sectors, the single
shells) is generic: random photon-free vectors share it, and Pólya gives it for one shell. It fails as soon as the target is
subtracted or two shells are added (`sector_split`, `w_in_strip`). No positivity shape has appeared:
- the level's own window form is not positive (`dual_remainder`; the cause is explicit, §12);
- the Fricke-parity recipe is false (`fricke_parity`);
- the Davenport–Heilbronn reading shows no structure (`gross_waldspurger`);
- the generator is not Hecke (`hecke_generator`);
- κ conservation is the explicit formula restated (`kappa_resonance`).

The target here is L(η), not ζ, and the component it lives in does not reach the open leaf. The obstruction to a uniform
positivity of the window is now explicit and grows with p (§12), so a path would have to go around it, not through the window.
