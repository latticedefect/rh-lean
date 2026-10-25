# Rank in framework coordinates: the DFT reading, the parabolic occupation law, and the E₈ template engine

**Date:** 2026-08-23/24 · **Receipts:** Ch16 `sage/_out/212–223*` (all landed; run logs in `_out/*_runlog.txt`; session one-off instruments tracked in `sage/_session_instruments_2026-08-23/`) · **Ledger:** `proof.md`, entries dated 2026-08-23 · **Data:** 303 leaderboard curves (ranks 1–31) + 6 reference curves; the golden-prime census (receipt 193); Ch4/Ch14 source sections read whole.

---

## The question

The rank-record curves (rank 21–31, conductors of 300+ digits) look nothing like the framework's objects. Is Mordell–Weil rank visible in framework coordinates at all — and if it is, does the framework say anything *usable* about where higher rank comes from?

The answer arrived in three layers: a measurement (rank IS a framework observable — the parabolic channel), an impossibility (there is no fast rank selector, and the framework's DFT reading proves *why*), and a construction (rank is carried structurally by E₈ on a template, exactly as Shioda's theory says, with the framework's own operators — Fricke fold, attractor forcing — as the escalation path).

---

## 1. The DFT dictionary [identification as a frame; each anchor at its own tier]

Tom's framing: "my work is sort of a DFT for number theory." The dictionary is literal, not metaphorical:

| DFT concept | Framework object | Status |
|---|---|---|
| Fourier pair | explicit formula: primes ↔ zeros | kernel (Assembly); T_P receipts 195/196/199 |
| convolution operator, diagonalized by Fourier modes | Hecke/Brandt operators; eigenforms | kernel (`cascade_gives_sigma1_at_primes`) |
| DC mode | Eisenstein/photon eigenvalue q+1 | kernel |
| transform-fixed point (Gaussian) | theta self-duality; ξ(s)=ξ(1−s) | kernel (ZetaThetaSelfDuality, RankOneThetaViaLattice) |
| **DC component behind a hard limiter** | **Mordell–Weil rank in the Frobenius signal a_p, clipped by Hasse \|a_p\| ≤ 2√p** | **measured this session (below)** |

The new row is the finding: rank is the zero-frequency (mean) component of the signal a_p, and the Hasse bound is an amplitude clip in front of it.

## 2. The measurements

### 2.1 Rank is the mean Frobenius deficit (receipts 212/212b) [computation]

Across all 309 curves, primes 500 < p ≤ 2000 (where the clip does not bind for any rank ≤ 31):

**mean a_p = −1.06 − 0.93·rank  (Pearson −0.911, n = 309).**

The explicit-formula heuristic a_p ≈ −r, measured as a law on the record population. Per band, the ratio mean a_p / (−r) sits in [0.82, 1.10] at every band from rank 2 to rank 31.

### 2.2 The two regimes: the clip and the free field (receipt 214) [computation; channel identification with receipts 205/206: identification]

The Hasse bound forbids a_p ≈ −r below p = r²/4. Measured behavior:

| rank band | forced region p < r²/4 | occupation −a_p/⌊2√p⌋ there | free region p > 4r²: −a_p/r |
|---|---|---|---|
| 2–5 | p < 4 | 0.86 | 0.92 |
| 6–10 | p < 15 | 0.83 | 1.09 |
| 11–15 | p < 43 | 0.82 | 1.10 |
| 16–20 | p < 76 | 0.77 | 1.00 |
| 21–31 | p < 159 | 0.76 | 1.03 |

In the forced region a rank-r curve sits at ~76–86% of the exact Hasse edge a_p = −2√p. That edge is θ_p = π, eccentricity e = 1 — **the parabolic column of the Ch16 orbit census (receipt 206), the ζ(−1) channel.** Rank = the size of a curve's escape-boundary occupation. The saturation-depth law: sat_depth ~ rank^1.48 (r = 0.84), with onset r²/4 given exactly by the Hasse bound. The θ→π angle bias persists to p = 2000 and scales with rank — it is a depth phenomenon, not a small-prime one (P-212d falsified as registered).

### 2.3 The honest negatives (receipt 213) [computation]

- **The framework primes {2,3,5,7,11,13} carry no special rank signal.** The record curves absorb them into the conductor (2|N and 3|N for 100% of rank ≥ 21), and the small-prime bad-reduction spectrum is a *smallness* effect — 17 and 19 track 11 and 13. My first instrument (a_q values at framework primes) was wrong: a_q is undefined at bad primes.
- **Golden primes:** ~2× over-represented among in-range bad primes (15.1% vs 5.2% base, permutation p ≈ 0.06) but flat across rank bands — a property of the curated set, not a rank mechanism. Kept at its honest size.
- **167:** base rate (only curve #302).
- **Torsion → trivial with rank** (100% trivial at r ≥ 21): the records live at the ∞/parabolic vertex of the (3,4,∞) trichotomy — the crystallographic-restriction face on the rank axis [the s6 reading: identification].

### 2.4 The selector kill — why there is no fast rank search [computation]

Vectorized Nagao screen over 607,926 squarefree twists d ≤ 10⁶ of y² = x³ − x (primes to 8000): the top scorer (d = 652161, Nagao 24.8) has **analytic rank 0**; best certified find, rank 4. Short prime windows alias small-prime sign coincidences into the DC estimate. In DFT terms: rank sits behind the clip, and no short window sees behind a clip. Consequence, falsifiable and confirmed: records cannot be searched into existence — the DC must be built structurally, and search can only read the *excess*.

## 3. The template: rank is moveable, and it is conserved

Tom's sentence — "rank is moveable, it's just on the template" — is exactly Shioda–Tate at ρ = 10 [theorem — classical]:

**On every rational elliptic surface: MW rank + Σ(fiber degeneracy) = 8.**

The E₈ budget is partitioned between the Mordell–Weil column and the singular-fiber column, and the fiber column eats *root sublattices* (A₁, A₂, D₄, …) out of E₈: E₈ = MW ⊕ (fiber roots) up to finite index. Moving rank = moving root sublattices between the columns. On an attractor K3 (ρ = 20; Ch4, Moore): the same law with budget 18, and moving rank = *refibrating* the same surface.

**The engine (receipt 215, P-215a confirmed):** the pencil of plane cubics through 8 rational points in full general position is the universal rational elliptic surface (Shioda MW lattice = E₈, the 240 minimal sections = the roots). Built explicitly: pts = [(8,−6),(4,−1),(−6,4),(−2,8),(−8,1),(−1,−6),(7,5),(7,4)], ninth base point rational by Cayley–Bacharach; verified Gram rank 8 (regulators 1.0e9, 4.6e8) at two fibers. **Rank ≥ 8 on every fiber by geometry — zero search.**

**The instructive failure, kept:** the first configuration produced rank 3 — Gram and mwrank agreeing — because the generality check ran only two of the three del Pezzo conditions. The missing third: *no member cubic singular at a base point*. Five budget units were sitting in the fiber column. The pipeline was honest; the hypothesis list was incomplete. (Receipt 216, in flight, is the deliberate version: k planted collinear triples, prediction Gram rank = 8 − k exactly, with the eaten unit visible as the line ∪ conic member.)

## 4. The escalation path, in the framework's own operators

- **The ladder** [theorem for the ceilings; the 8/16/24 reading: identification]: family ceilings run 8 (rational, χ=12) → 18 (K3, χ=24) → 28 (χ=36). The standing world record is exactly 28. The framework's E₈-copy ladder 8/16/24 (golden / heterotic E₈×E₈ / Leech — Ch4's fold bits, MatterOnsetRank24's weights 4/8/12) sits inside these ceilings; χ itself runs 12/24/36 = Z_A, dim Leech, …
- **The second copy is the Fricke fold** [design]: t ↦ N/t is a base involution (jitterbug; self-similitude kernel-proved on all 15 Grams). Folding/unfolding by it is the double-cover move: MW(unfolded) ⊇ MW⁺ ⊕ MW⁻, the (−)-half being the Fricke-twisted family — the second E₈. Generic base change leaves MW⁻ = 0; making it full is design work.
- **The forcing mechanism is the attractor** [thesis Ch4, Moore; identification for the transfer]: attractor K3s have maximal Néron–Severi generated by CM divisors, moduli forced to class-field points, N(D) = h(D). This is the thesis's own name for how Elkies engineers extremal fibrations: CM crystallizes the second copy; nothing is searched.
- **Where rank comes from, per Ch14** [theorem-grade sector data]: the golden sector (orbit-a, ε = −1) carries the Mordell–Weil point ("rank = mass"); the wild sector (ε = +1) carries binding. Engine upgrade registered: a **parity selector** — on the pencil, any fiber with root number ε = −1 has odd analytic rank, hence ≥ 9 given the structural 8; hunt only there.
- **The sea reading** [identification; check registered]: excess-rank fibers = the family's CM/attractor points — "the curves move through a class-number-weighted sea of small black holes" (N(D) = h(D); the same Hurwitz weights as the KH comb). Registered check: whether 215's high-rank fibers sit at CM/small-discriminant j-values.

## 5. Prediction scorecard (registered before runs, per house rule)

| prediction | outcome |
|---|---|
| P-212a small-prime extremality rises with rank | weak — saturates by rank ~6; rank lives in depth |
| P-212b saturation depth grows with rank | confirmed (~rank^1.48) |
| P-212c records at Hasse min at q = 2,3,5,7 | not testable — those primes are bad primes of the records |
| P-212d angle bias is a small-prime phenomenon | **falsified** — persists to p = 2000, scales with rank |
| twist selector finds high rank | **killed** — top scorer rank 0 (the aliasing) |
| P-215a E₈ floor: 8 independent sections per fiber | **confirmed** (after the third generality condition) |
| P-215b excess ≥ +2 among top-Nagao fibers | not achieved on the tall config (barrier at height 13) — **superseded by 219b**: short-P9 config certifies RANK ≥ 9 at fiber (1:20), reg = 516254.6 ≠ 0, ε = −1 as parity forced |
| P-215c root numbers equidistribute | confirmed — 701 (ε=−1) / 656 (ε=+1) of 1,357 |
| P-217/217b clip-aware estimator beats Nagao | **confirmed** — 27% RMSE better; depth 500 beats Nagao at 2000 (≥4× cheaper) |
| P-216a Gram rank = 8 − k under k planted degeneracies | **confirmed** — 8 → 7 → 6 exactly |
| P-216b the eaten unit visible as the reducible member | **confirmed** — members exhibited; k=2 forces one triangle (I₃), Cayley–Bacharach completes planted degeneracies to whole fibers |
| P-218a ≥5 leaderboard entries flagged template ≥ listed+3 | **confirmed 8×** — 40 candidates; the 4 attempted listings reproduced exactly by blind search (validation), none beaten |
| P-219a a config with ninth-point height ≤ 10⁴ | **smashed** — height 26 (from 7.8×10⁹), 12,175 accepted configs |
| P-219b rank ≥ 9 certified on the short config | **confirmed and verified** — fiber (1:20), ε=−1, 9 points found at heights 7.3–9.6, saturation basis 9, regulator 516,254.56 ≠ 0, unconditional |
| P-222a the 8-section Gram is exactly E₈ | **answered by theorem, not numerics** — Shioda's intersection formula: the frame is I+J, det 9, index 3 in E₈; one-fiber numerics fail by Tate's O(1) (the failure is the theorem's fingerprint) |

## 6. Honest scope and forward connection

No record was set and none was in reach: the world record (28 unconditional, 31 leaderboard) is Elkies-grade family design plus months of sieving. What this session established is the *mechanism* in framework coordinates, end to end: **the DC is structural (E₈ on the template, conserved), the window reads only the fluctuation (the excess at attractor points), and rank itself is a framework observable — occupation of the same parabolic/ζ(−1) escape channel the Ch16 RH machinery is built on.** The forward connections: the parity selector (Ch14's golden table made executable), short-ninth-point config generation, the CM check on 215's winners, and — the real S⁸ step — the Fricke-folded, CM-forced second copy, which is a design session, not a run.

## 7. The engine's later discoveries (same night, receipts 219b–223)

- **A fourth generality class exists.** The short-P9 config's eight sections span only rank 7 — a linear-equivalence coincidence among the nine points that none of the three del Pezzo checks (collinear / co-conic / singular-at-base) detects. Config samplers need a rank check. The rank-9 certificate survives this re-audit untouched (its verification used a 9-element saturation basis, independent of the sections' span) — but that fiber's honest anatomy is 7-from-sections + search top-up. [receipts: 223 §C; ledger 2026-08-24]
- **The Elser–Sloane question on the rank lattice is answered by theorem.** For a fully general pencil, Shioda's intersection formula gives the geometric section Gram in closed form: I + J (all self-pairings 2, all cross-pairings 1), det 9 — the eight base-point sections span E₈ at **index 3**, universally; the golden fold then acts canonically on the saturation, putting the 24+24+**144**+24+24 shell split (Z_A² central) inside a lattice whose elements are ranks. Numeric shape-check: diag ≈ 2h, off ≈ h at h = 8.68, residuals = Tate's O(1) attributed section-by-section (the tall ninth point carries 20.8 vs 1.4–3.9 for the rest). **Flag at identification tier: the frame's index is 3 = n_c.** [receipts: 222 series, 223 §D]
- **The unification (Tom): "it's the projection that eats it."** The fibration is a projection; Shioda–Tate is the accounting of its kernel — degenerate fibers are the classes the projection contracts, and MW rank is what survives. Same verb as Elser–Sloane on the crystal, and the same verb as the weld's mass-normalization (below). The thesis already speaks this language at §4.6 ("roots freeze in") — the Ch14 §14.9 draft should be written in it.

## 8. The weld pivot (the same DFT frame, aimed at the main line; receipts 220–221)

The night's second half pointed the same instruments at the RH program's one open piece of mathematics (leg ii, "the weld"):
- **Instrument validated end-to-end**: Brandt-minus-Eisenstein = CuspForms trace, 18/18 exact (three levels).
- **The fixed-window limit is the identity channel and nothing else** (220/220b): the mass-normalized Λ-weighted cuspidal trace converges to T(g) = 2.9499 from below (gap 0.083 by p = 5987), excluding six candidate channel-assignments — the iterated-limit form of the weld is dead by data.
- **The per-level trace identity, measured grid-wide** (221 + corrected accounting): S − T ≈ χ-part − λ-part at 73–96% across all scalings and levels, with the character part alone matching the loud fluctuation cells to three digits. Leg (i) of the four-legs map is data now.
- **The critical coupling re-priced to the diagonal**: the θ = ½ remnant dies (~p^{−1/2}); the surviving channel's scaling puts the weld's true statement at **x ≍ p** — the window reaching its own level. That is the target the hand-derivation now aims at. [P-221b failed as registered; the falsifier assigned the re-pricing]

## 9. Cross-links found from the section map (2026-08-24)

- **{167, 263} has a third independent characterization**: the s6 census (sage 19) — the only level primes with ν₂ = ν₃ = 0 under the (3,4,∞) base change, i.e. p ≡ 11 (mod 12) — agreeing with the Dirac-resonance pairing (§7.4/§10.5) and the twin/inertness tower split (§13.4b/§5.4.5). Three mechanisms, one partition.
- **Hazard fence**: §6.7's "escape-cone" is a *retracted* α framing (R1). The orbit census's escape boundary (receipt 206) is a different object; the name collision is recorded so the two are never welded.

**Postscript (same night):** the barrier fell by design — rejection-sampling the configuration for a short Cayley–Bacharach point (height 26 vs 11 digits) pulled the parity-forced excess points from above height 13 down to heights 7–10, and fiber (1:20) (ε = −1) certified **rank ≥ 9 unconditionally** (9-point saturation basis, regulator 516254.6). The conservation law used as an engineering principle: rank is moveable, and so are the heights that hide it. Also: the estimator flagged 40 leaderboard entries (receipt 218) whose four most feasible cases our blind search reproduced exactly — the list stands as public falsifiable predictions.

*Every number above has a receipt; every reading is tier-marked; the failures are kept beside the confirmations because they carry the mechanism.*
