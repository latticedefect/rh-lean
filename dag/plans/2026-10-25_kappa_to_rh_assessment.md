> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# What it would take to connect κ to RH — assessment (2026-10-25)

Written after reading, end to end: `intake/raw/openai_bridge/lean/OAI/Bridge/KappaRH.lean`, `.../VisibleZeros.lean`,
`intake/raw/brandt_bridge/BrandtBridge/LocalWeil.lean`, `LIVE_PROOF.md` §7.10 tracks K and L, §8 (2026-10-19 to 10-24),
`intake/raw/research/sage_2026-10-24/level_explicit/RESULTS.md`, and the photon-level results
(`.../prolate_gate127/PHOTON_RESULTS.md`). Tom's ruling that day: "there is more work to do to connect kappa to RH."
This note says, from the Lean and the register, what that work is and what it is not. Nothing here is a new result.

## 1. What `KappaOne` is, read from the Lean

`KappaRH.lean:259-271`. At level `k`, with `T₀ = H k`: a window `[a,b]`, `Ξ_k ≠ 0` on the boundary of `[a,b] × [−T₀,T₀]`,
a finite family `Φ` of entire transforms, every zero with `|Im| < T₀` simple and inside `[a,b]`, a ghost functional `G`
with `(ev ρ)_{ρ visible} ∪ {G}` linearly independent, and the ghosted form `QΞf − conj(G u) G v` with no negative plane.
`QΞf` is the contour integral of `hPair · logDeriv Ξ_k` round the rectangle, and `QΞf_eq_zero_sum_partner` (the argument
principle, `LevelExplicit`) makes it exactly `Σ_{ρ visible} conj(ev(1 − ρ̄) u) · ev(ρ) v`. The tail of `LevelZeroSum` is
set to `0` (`levelZeroSumΞf`, line 204): the window is finite-height and the contour captures the visible zeros exactly.

So `KappaOne` is a statement about the Gram matrix of the visible zeros and nothing else. Both directions hold:

* `⇒` is `visible_on_line_of_noNegPlane` (VisibleZeros.lean:252): an off-line pair `ρ, 1 − ρ̄` gives the plane
  `x e₀ + y (e_a − e_b)` on which the form is `−|x|² − 2|y|²`.
* `⇐` (not in the sources, elementary): if every visible zero is on the line and simple, `1 − ρ̄ = ρ` and the form is
  `Σ_ρ |ev ρ z|² − |G z|²`; on any 2-plane the functional `G` has a kernel line, where the form is `≥ 0`; so there is no
  negative plane. The window and span conditions are mild (take `[a,b]` wide, `T₀` off a zero height, `Φ` interpolating
  at the finitely many `(ρ − ½)/i` plus one point for `G`).

**`KappaOne P k` is, level by level, "the zeros of `Ξ_k` below `H k` are on the line and simple", in Gram language.**
`riemannHypothesis_of_kappaOne` is `riemannHypothesis_of_symmetricLevels` with the `visible_on_line` field renamed and
simplicity added. The docstring says so ("for all levels it is the Riemann hypothesis itself"), §8 (2026-10-20 DECISION)
says so, and the equivalence above makes it exact. There is no mechanism inside the κ formulation to find; the formulation
is the ledger, not the proof.

## 2. Where the levels' zeros actually come from (the photon tower, the one that reaches ζ)

`PHOTON_RESULTS.md`: at `p = 50021` every zero of `Ξ_p` below height 20 is identified as a zero of `ζ` (14.09), of `L(χ₋₃)`
(8.03, 11.23, 15.67, 18.23) or a Ward zero of the local factor `E` at 2 or 3. At `p = 5003` and `20021` a global zero and a
nearby `E`-zero (11.25/11.33; 15.70/15.86) have **collided and sit off the line**, above the level's "front" (5.2 at 5003,
10.5 at 20021). So, below the front, the level's zeros are the limit's zeros to high precision; at the front the level's
error exceeds the gap of a close pair of line zeros and the pair leaves the line; the front rises with `p` (the three
heights scale like `√N`, `N = p/108`: 0.77·√46 = 5.2, 0.77·√185 = 10.5; three points only). Consequences:

* `KappaOne` can only hold with `H k` below the front. There it says: the limit's zeros below `H k` are on the line and
  simple, *and* the level's error is below the local zero gap. Both are about the limit; neither comes from the level.
* Above the front `KappaOne` is **false** at the levels computed (collided pairs). A `PreTower` with `H k → ∞` and
  `KappaOne` at every `k` is therefore exactly: RH (with simple zeros) for `ζ · L(χ₋₃)`, plus a convergence rate beating
  the zero gaps. This is the Davenport–Heilbronn shape: a finite approximant of an L-function has off-line zeros wherever
  it fails to resolve a close pair; the approximant's own structure does not keep them on the line.

## 3. The only non-circular shape, and what the register already says about it

A finite-level proof of "visible zeros on the line" that does not look at the zeros must come from the other side of the
level's explicit formula. `LevelExplicit` (Lean) and `level_explicit/` (Sage, 1e−13) give, exactly:
`zero side = arch_p + dual − comb_S − comb_D`, and on windows of support `< log N` this equals L(η)'s Weil form term for
term (conductor from the dual's `log N₀`, the Γ-shift and the mirror comb from the dual remainder). So the per-level form
on windows **is** L(η)'s Weil form on those windows. **[Corrected 2026-10-26, audit: false on window test functions.
The identity holds term by term for Gaussian-type test functions, which kill the finite level's far-left zeros; on
window-supported test functions, which grow like e^{|β−½|L/2} off the line, the level's form is decided by those far-left
zeros and is not L(η)'s form at all (receipt 2026-10-25_dual_remainder; `2026-10-26_dual_remainder_audit.md` §B, §D).]** Its positivity (κ = 0 for η, no pole; κ = 1 for ζ with the pole as the
one ghost) for all windows is Weil's criterion, i.e. GRH for the limit.

The hoped-for finite mechanism was: the coefficient side is a Gram in the Brandt module (Eichler or pencil metric, positive
except the photon square, Deligne at the primes; `LocalWeil.lean` proves exactly this at each prime `ℓ ∤ p` on Hecke
orbits). The register has tested the transfer three ways and recorded it negative on 2026-10-24:

| test | what was compared | result |
|---|---|---|
| `pontryagin_index` F (K1) | window form `arch − comb` of ζ, η, ζ_H on two spans vs pencil Gram of the Hecke orbit of `P_η` | same index (1, 0, 1), same ghost, distance 0.95–1.00: **no correspondence** |
| `weight_aspect` (K3, family form) | `Σ_f w_f W_{L(f)}` vs `arch108` at every weight `k ≤ 60` | the pencil is the Eichler–Selberg kernel exactly; weight 1 absent; **the archimedean place of L(η) is outside the Brandt family at every weight** (W1) |
| `gram_dual` (K2′, dual-side form) | Gram with the Fricke-dual orbit at the right frequencies `log(m/N₀)` vs `Q_η`, `Arch_108` | 0.88–1.00; dual part indefinite and 100–900× the direct part; **closed** |

`level_explicit` then showed the dual side *does* carry the archimedean term, but "as a log-derivative identity, not in
Gram form". That is the precise state: **the level's zero-side form equals a positive-looking Hecke-side expression only
through the explicit formula, and no vector realisation in the Brandt metric reproduces the archimedean term.** This is
W1 in numbers, three times. The experiment I proposed on 2026-10-25 before reading §8 ("compute the zero-side ghosted
form and the Hecke-side form at the three levels and their difference") is this table; it is not to be rerun.

## 4. What "more work" means, concretely

1. **The archimedean term in Gram form on the level (W1).** A level vector, or a metric, in which `arch_p − log N₀·A0`
   is a Gram. Every candidate in the Brandt module with the Eichler or pencil metric is measured negative. The one
   recipe in the sources marked untested is `LocalWeil.FrickeParityGram` (the odd-sector window form as the pencil Gram
   of a Fricke-odd row's Hecke orbit; "the gap sweep expects it false for the W1 reason"). If anything is run next on
   this question, it is that recipe, as a Sage test with its proposal block filled first, and its verdict into §8.
2. **Not** a better formulation of κ, a new "RH from X" spine, or a per-level certificate at more levels: by §1 these are
   the conclusion restated, and by §2 the per-level certificate certifies GRH for `ζ · L(χ₋₃)` up to height ≈ 0.07·√p,
   which is already known far beyond any computable `p`.
3. **Instrument controls never run** (register 10-20 16:34, 10-22 22:30): the Davenport–Heilbronn controls, a function
   with a known off-line zero through the same per-level κ and light-up instrument. Cheap; they validate that the
   instrument reports κ > 1 where it must. They do not connect κ to RH; they protect the 16/16 at 50021 from being an
   artefact. Worth running once, on an `exp/` branch, with the receipt in `compute/`.
4. **A Lean record of §1** (the `⇐` direction, ~40 lines on the `KappaRH` definitions) would close the κ formulation
   formally rather than by reading. It belongs in `Refutations/` only once unit 4's definitions are ported; until then it
   is this note.

2026-10-25, later: item 1's dual-remainder form tested and refuted at p = 5003 (receipt `compute/receipts/2026-10-25_dual_remainder/`, `LIVE_PROOF.md` §8, 2026-10-25): the archimedean transfer must be stated on the strip or inside the front, where it is the pinning. The level's full window form Q_level = Q_η + R_level is indefinite on both spans (κ = 3 cosine, 2 thesis; λ_min −1.5e13 and −1.5e12) because the finite level's far-left zeros (Re s down to −18.2) carry window weight up to 8.3e13; the strip-zero part alone is indefinite but shrinks with p. N = 185 and 463 were not computed.

## 5. Bottom line for the DAG

The open leaf `RH.zeta_ne_zero_of_half_lt_re` stays. The κ route cannot reduce it to anything weaker than itself with the
objects that exist; the work to connect κ to RH is the archimedean transfer (W1), on which every measured route is closed
and one recipe is untested. Unit 4's plan (`2026-10-25_unit4_zeta_spine.md`) remains the inventory of the port, not a
next step.
