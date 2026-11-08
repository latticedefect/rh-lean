# knots_primes — Connes–Consani, "Knots, primes and class field theory", against the live path (2026-11-08)

Tom: "save the paper read it extract the math into lean and compare it with the proof we are workin gon".
Paper: `literature/papers/connes2026knotsprimes.pdf` (Contemp. Math. 842 (2026) 105–132, doi 10.1090/conm/842/16852), read
in full, pp. 105–132. Lean: `KnotsPrimes.lean` (25 theorems, no `sorry`, standard axioms; `KnotsPrimes.out` is the
`lake env lean` output). Compile: `lake env lean intake/raw/plans_2026-11-08/knots_primes/KnotsPrimes.lean`.

## The target
`dag/ROUTES.md` §1: the one open statement on the live path is `RH.Stitch.TransferStep.widen_core`: for `n ≥ 2`,
`PFLevel n` and a photon-free window `g` at level `n + 1` give `0 ≤ weilForm n g` (`widen_core_iff`: the same as
`PFLevel (n + 1)`).

## What the paper shares with our proof, tested in Lean
The paper has one formula that enters Weil's explicit formula, in its introduction (p. 106): the place `v` contributes the
trace of the kernel `δ(y − λx)`, `∫ δ(x − λx) dx = 1/|1 − λ|`, on the transverse space of the periodic orbit `C_v`.
`KnotsPrimes.lean` §A computes that trace at each place and matches it to our sealed Weil form, term for term:
- Real place: `trace_real` (`∫ φ(x − λx) dx = |1 − λ|⁻¹ ∫ φ`). In the half-density normalisation and summed over the sign
  group `{±1}`, `realTrace(λ) = |λ|^{1/2}(1/|1 − λ| + 1/|1 + λ|)`. At `λ = e^{−u}` it equals the sealed Lévy density:
  `levy_density_hasSum`, `Σ_n 2e^{−(2n+½)u} = realTrace(e^{−u})`. `levyTerm g n` is the `n`-th summand against
  `‖g‖² − A_g(u)` (`levyTerm_eq`, by `rfl`).
- `p`-adic place: off the unit sphere `|1 − u|_p = max(1, |u|_p)` (`padic_norm_one_sub`), so on the shell `|u|_p = p^{−m}`
  the half-trace is `p^{−|m|/2}` (`padic_halfTrace`). The orbit `C_p` has length `log p`. Its `m`-th winding carries
  `log p · p^{−|m|/2} = Λ(p^{|m|})/√(p^{|m|})` (`orbit_weight`), the `primeComb` coefficient. The windings `±m` carry the
  same weight (`orbit_two_windings`): that is the `2` in `−2·primeComb`.
- Together: `primeComb_eq_orbits` (`primeComb x g = Σ_{n≤x} w(n) A_g(log n)`, `w` the orbit weight) and
  `weilForm_eq_places`, the sealed `weilForm_eq_ground_state` written place by place:
  `W_x(g) = 2M₀² + E_∞(g) + Σ_{n≤x} 2w(n)(‖g‖² − A_g(log n)) + (k(0) − 2Σ_{n≤x} w(n))‖g‖²`.
Not done here: the interchange `levyEnergy g = ∫_{u>0} realTrace(e^{−u})(‖g‖² − A_g(u)) du` (Σ∫ = ∫Σ). The pointwise
identity is proved; the integrated one needs the summability that the vendored `arch_eq_levy` proof derives internally.

## What that says about `widen_core`
Every jump term is nonnegative: the local trace densities are positive (`orbitWeight_nonneg`; the sealed `levyTerm_nonneg`
and `combEnergy_nonneg`). The only negative term is the mass `(k(0) − 2Σ w(n))‖g‖²`. On photon-free windows (`M₀ = 0`),
`PFLevel x` is therefore the inequality `E_∞(g) + C_x(g) ≥ (2Σ_{n≤x} w(n) − k(0))‖g‖²` (the docstring of the sealed
ground-state identity says the same). The paper gives both sides a geometric meaning: jump energies along the periodic orbits
and along the archimedean point. It bounds neither side. It contains no inequality, estimate or positivity statement, and
nothing in it bears on the widening `n → n + 1`. In the semilocal language of its §4, the level-`x` windows see only the
windings `p^m < x` (the window's `A_g` vanishes beyond `log x`). Raising the level widens the test functions and adds no
orbit (the sealed `weilForm_succ_eq`), and §4 treats a fixed `S` only.

**Verdict: nothing in the paper closes or discharges `widen_core`, or any hypothesis of any route in `dag/ROUTES.md`.**
What it gives is a dictionary, now checked in Lean: our sealed ground-state form is the explicit formula as a sum of local
traces over the places of `ℚ`.

## The rest of the paper, extracted (no bearing on any route)
- §2, the class field functor. Lemma 2.2 for an abstract action (`fiber_transitive`, `stabilizer_eq`, and `free_iff` = (2.8):
  unramified iff `χ(Stab) = 1`). Prop 2.4's arithmetic: `eq_zpow_of_unit_off`, `monodromy_unit`, and
  `monodromy_injective` (`n ↦ pⁿ` is injective into `ℚ_q`, so the linking of `C_p` and `C_q` is nontrivial). Remark 2.13:
  `eq_one_or_neg_one`. Thm 2.9 and 2.12(iv): the mapping torus of multiplication by `g` is `MappingTorus`, and its
  components are the fibres over `G ⧸ ⟨g⟩` (`connectedComponent_eq`). **Checked against Mathlib's splitting in `ℚ(ζ_m)`**:
  `primesOver_eq_components` (`#{primes over p} = #((ℤ/m)ˣ ⧸ ⟨Frob_p⟩)`, from `inertiaDegIn_eq_of_not_dvd`). Cor 2.10:
  `infinite_primes_nontrivial`, from Mathlib's Dirichlet theorem.
- §4. (4.1), the `S`-units are `±∏_{p∈S} p^{n_p}` (`sUnit_eq_prod`). Lemma 4.1 (`factor_iff`). Lemma 4.6 (`crossMat_mul`,
  `diag_aU`). §4.4's hexagon step: `rank K₀(A) = 3` and `K₁(A) ≃ ℤ²` (`hexagon`), from the `K`-groups of the strata given
  as inputs (Lemma 4.5 is not formalisable at the pin: no operator `K`-theory in Mathlib).
- Not extracted: Prop 3.1 (needs Kronecker–Weber, not in Mathlib), Prop 4.2 and Thm 4.3 (the sheaf on `Spec ℤ`), Prop 5.1,
  and the adelic instance of Lemma 2.2 (the stabiliser `∏_{v∈Z(x)} ℤ_v^*` inside `𝔸_ℚ`).

## One reading, not a result
The covers `X_ℚ^χ` are where `L(s, χ)` sits: the monodromy `χ(p)` along `C_p` is the twist `Λ(n)χ(n)/√n` of the prime comb.
A Dirichlet-twisted Weil form would be the χ-isotypic part of the same sum over places. No route in `dag/ROUTES.md` uses a
character twist, and `RH.Collab.Mellin.riemannHypothesis_of_twisted_bound` twists by `t`, not by a character.
