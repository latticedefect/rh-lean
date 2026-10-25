# Chapter 4 — Companion: cross-check findings

> Working notes, not thesis content. Produced 2026-06-30 after a full read of
> `04_substrate/chapter.md` (4595 lines, no sampling), cross-checked against the
> Ch 11 (`11_qm_brandt_arithmetic`) and Ch 12 (`12_cosmology_gravity`) chapters,
> which inherit most of their substrate claims from Ch 4. **(Edits A–H were drafted into
> `chapter.md` on 2026-06-30, then REVERTED at Tom's request — `chapter.md` is unchanged; all
> findings stay OPEN and are tracked here. See Status below.)** Each item below cites a location and a suggested
> resolution; the call on whether/how to act is Tom's.
>
> Tiering of *the finding itself*: **[conflict]** = two places in the thesis say
> incompatible things; **[tighten]** = internally fine but stale / imprecise /
> a stated count is wrong; **[missing]** = a connection or caveat that should
> exist and doesn't. None of these touch the underlying mathematics — the
> arithmetic I spot-checked all reconciles (see "Cross-checks that PASS").

---

## Status (2026-06-30): edits DRAFTED then REVERTED — chapter.md unchanged, all findings OPEN

**Drafted then reverted (per Tom, 2026-06-30).** Edits A–H were applied to `chapter.md` and then
reverted at Tom's request — **nothing in `chapter.md` is changed; every finding is OPEN.** The
"status" column below records the *attempted* edit, now undone — not a landed change. **Finding A is
genuinely unsettled** (refinement after the table); B–H are low-risk but stay queued for one
deliberate, settled pass — not a piecemeal stream:

| finding | Ch 4 edit | status |
|---|---|---|
| A — Krein index = time | reverted draft was WRONG (the Clifford invariant is q=2-specific too, Exp 3) | **RESOLVED by Exp 3 — see note below; correct edit gated on Tom** |
| B — Shell-2 = gravity | §4.5.6 pt 5: "gravity-scale lattice image" + §4.5.2c force map restated | done |
| C — "1/4" route count | §4.1.8b non-ordinal list; §4.6.6 "core/shed" qualifier vs §12.4.1 time-mirror split | done |
| D — four → five | §4.5.6 header corrected | done |
| E — §4.5.2c ↔ §11.6.4–5 | §4.5.2c forward-ref added (Ch 4 → Ch 11) | **done (Ch 4 side)** |
| F — constructed-sum caveat | §4.5.2c Weyl–Ricci table | done |
| G — BPT 4D vs 8D cell | §4.1.5 dimensionality sentence | done |
| H — Z_A=12 / α_G link | §4.4.2 over-determination note; §4.6.6→§12.1.2 link already present | done |

The headline fix (A) was **data-confirmed** mid-pass: receipt
`48_hecke_profile_all_framework_primes.txt` shows the vacuum's own Krein index across
q=[2,3,5,7,11,13] is [+1, **+3**, +1, +1, +1, +1] — the +3 at the Ricci-flat q=3 disproves
"index = clock" inside §4.6.9's own (un-surfaced) data.

**A — RESOLVED (2026-06-30, by Exp 3 + the q-sweep-to-P mechanism).** The reverted draft
("index = q=2 shadow; the real signature is the q-independent Clifford invariant §10.3.2") was
*wrong* — and so is Ch 11's relocation as literally stated.

*Test (Sage `04_substrate/sage/55_clifford_signature_vs_q.sage`).* Compute the §10.3.3 chiral-block
structure of B_q across q. At q=2 it reproduces the thesis exactly: det(Block1)=−q=−2,
det(Block2)=−n_c=−3 → metric (1,3); c·c−d·d = Z_B = 6 (Minkowski contraction of
c_μ=(n_c,−1,i,1)/σ₁, d_μ=(1,9,−i,n_c)/σ₁); Block1 Pauli (½,3/2,½,½); and the 4×4 chiral *eigenvalue*
signature is **(2,2)** = the AHH (2,2), Wick-rotated to (1,3) by the block determinants. **But for
q≥3 the block determinants and the chirality Pauli coefficients degenerate** (det→0/positive,
off-diagonal→0). So **the Clifford invariant c·c−d·d is itself q=2-specific — it varies with q exactly
as the eigenvalue index does.** Ch 11's "the signature is the q-independent Clifford invariant, not the
varying index" does NOT escape the q-dependence; it relocates to a second q=2 object.

*The resolution (supersedes the reverted draft AND Ch 11's relocation):* there is no q-independent
signature, and there shouldn't be — **spacetime IS the q=2 structure.** q=2 is the spine (the flip).
The operators T_q for q>2 are the **forces living on** that spacetime, not alternative spacetimes; so
the eigenvalue index of T_{q>2} is a *force-spectrum*, not a rival signature. Finding A's premise —
comparing the index *across q* and concluding "it's not a clock" — is a **category confusion** (a
spacetime quantity at q=2 held next to force quantities at q>2). The (1,3) signature is read at q=2,
equivalently by the Krein index +1 OR the chiral-block determinants (−q, −n_c).

*The mechanism (Tom, 2026-06-30): the q-sweep runs 2 → P and collapses at q=P.* The framework is the
Hecke sweep q from 2 to P=167; at q=P the operator collapses to the Atkin–Lehner involution
T_167 = W_167 (eigenvalues ±1, the "singularity"; receipt 48: (2,0,0) at q=167). So the q-trajectory
is the **Schwarzschild radial infall** — far field (q small) → horizon (idx flip, q=17 at the vacuum,
Exp 2) → interior → singularity (q=P). The four forces {2,3,5,7} are the **shallow/far-field end** of
this infall: Exp 1 (`05_brandt_hamiltonian/sage/13_…`) shows they are *not* a uniquely clean block —
every q is framework-clean — they are just π(b)=π(7)=4, the **"first few" primes** (the non-generic
head that RH-type analyses truncate; the pattern lives in the tail that collapses at P). **The
signature/collapse and the force ladder are one object: the radial sweep to the q=P singularity.**

*The correct edit, whenever we make it (NOT the reverted draft; still gated on Tom's go — do not touch
chapter.md):* in §4.6.9 / §4.5.6 / Ch 12 §12.1.5, state "spacetime is the q=2 structure; its (1,3)
signature is read at q=2 — by the Krein index +1 or equivalently the chiral-block determinants
(−q, −n_c); the T_q for q>2 are forces on that spacetime, and their eigenvalue indices are
force-spectra, not alternative signatures." Keeps Ch 4/12's "index(T₂)=+1 = one time" (true at q=2),
keeps Ch 11's "the bare index isn't a clock across q," fixes the imprecision in both.

**Cross-level tunneling (Exp 2, `04_substrate/sage/54_horizon_cross_level_map.sage` — Tom's "primes
tunnel through each other at levels").** The muon (263) is triply anomalous: idx(T₂)=−1 (unique
inverted level), horizon q_H=2 (zero Lorentzian exterior — already inside its horizon), |Q_b(−1)|=163
(largest Heegner, Ch 7 §7.2.10's −163) — three faces of "maximally-collapsed level," the spectral
origin of the muon g-2 HVP difficulty. The signature-flip horizons wire the tower: vacuum q_H=17=H(197)
(electron's dim), tau q_H=13=N₊ (vacuum's bosonic count), seed q_H=11=β₀=h(−167) (vacuum's class
number) — the cross-level tunneling of §5.4.4b. Density-limited (small framework integers) until
baselined.

**Bilateral notes (for whenever A is settled — all reverted, nothing landed):**
- **Ch 12 §12.1.5** still asserts "n₊−n₋ = 1 = the number of time dimensions" un-caveated (lines
  672/676/730) — the bilateral half of A; the same q=2 caveat should be propagated there.
- **Ch 11 §11.6.4–§11.6.5** lacks the reciprocal cross-ref back to §4.5.2c (the substrate origin
  of φ²−q); the Ch 4→Ch 11 direction is now drawn (E), the Ch 11→Ch 4 direction is not.

---

## A. [conflict — most substantive] "Krein index = number of time dimensions" is asserted clean in Ch4/Ch12 but explicitly downgraded in Ch11

This is the one place where the thesis takes two incompatible *positions*, not just two views.

**Ch 4 asserts the eigenvalue index IS the spacetime signature:**

- §4.5.6 point 4: "*(8,7) … index n₊ − n₋ = 1 … The framework's longstanding reading
  'Krein (8⁺,7⁻) IS the metric signature.'*"
- §4.6.9 (line ~4176): "*The T₂ Krein index +1 at the time-bearing primes IS the single
  Lorentzian time direction — n₊ = n₋ + 1, one excess timelike mode, the one time of
  (3+1) spacetime.*" and, framing the whole section, "*The p-axis carries the metric
  signature and the horizon.*"

**Ch 12 §12.1.5 agrees with Ch 4:** "*n₊ − n₋ = 8 − 7 = 1 = the number of time dimensions
… The Lorentzian signature (7,1) of the 8D cell emerges from the eigenvalue count.*"

**Ch 11 §11.6.8b/c explicitly contradicts exactly this reading:**

- §11.6.8b: "*The Krein index n₊ − n₋ of B_q is [1, 3, 1, 1, 1, 1] at q = [2, 3, 5, 7, 11, 13]
  … +1 except +3 at the Ricci-flat strong shell q = 3. This is a spectral signature of the
  Brandt operator B_q, **not** the spacetime time-count — the Lorentzian (1,3) signature
  lives in the Clifford invariant c·c − d·d = Z_B (§10.3.2), in the invariants, not an
  eigenvalue index — and the q = 3 exception confirms the index is not a clock.*" and, in
  brackets, "*[The earlier "Krein index = one time dimension" reading at §11.2/§11.6 is the
  q = 2 special case; it does not generalize — see this q = 3 exception.]*"
- §11.6.8c repeats: "*the signature proper lives in the Clifford invariant c·c − d·d = Z_B
  (§10.3.2), **not** the eigenvalue index — which itself varies with q (the trajectory is
  [+1, +3, +1, +1, …], not uniform).*"

**Why it's a genuine conflict, not just two slices.** The two sections do look at orthogonal
slices — §4.6.9 varies the *level p* at fixed q = 2 (where the index is genuinely +1 = one
time), while §11.6.8b varies the *force q* at fixed p = 167 (where the index runs to +3 at
q = 3). At q = 2 the "one time" reading is fine. But the *position* the two chapters take on
**where the Lorentzian signature lives** is opposite: §4.6.9 says it lives in the Krein
eigenvalue index (the p-axis), while §11.6.8b says it lives in the Clifford invariant Z_B and
that the eigenvalue index is "not a clock." Ch 11 has clearly refined this (the q = 3 exception
is dated 2026-06-29) and the refinement has **not propagated back** to §4.5.6, §4.6.9, or
Ch 12 §12.1.5, which still state the un-qualified identification.

**Suggested resolution (no change made):** carry the Ch 11 §11.6.8b caveat into §4.5.6,
§4.6.9, and Ch 12 §12.1.5 — i.e. keep "index +1 at q = 2 = one time direction" but add that
the index varies with q (→ +3 at q = 3), so it is the q = 2 face of the signature, with the
*generalizing* invariant being the Clifford c·c − d·d = Z_B (§10.3.2). §4.6.9's blanket "the
p-axis carries the metric signature" is the specific sentence most in need of the qualifier,
since it asserts the signature lives in the index. This is a tier-honesty issue (an
identification stated as cleaner than Ch 11 now admits), exactly the kind the project's
"state status from thesis_final, not reflex" discipline is meant to catch.

---

## B. [conflict — reconcilable] Shell 2's force assignment: §4.5.2c says "weak / cross-shell = gravity"; §4.5.6 calls Shell 2 itself "the gravity sector"

- §4.5.2c (the force↔shell map): "*EM and the strong force couple within the crystal
  (Shell 1 …); the weak force operates within the quasicrystal (Shell 2 …); gravity crosses
  between them.*" and the headline "**Gravity IS the cross-shell coupling**" (the n_c = 3
  cross-shell neighbors per root). So: intra-Shell-1 = EM+strong, **intra-Shell-2 = weak**,
  **cross-shell = gravity**.

- §4.5.6 point 5 ("Why exactly two shells"): "*Shell 1 (rational, Euclidean) reads as the
  E₈ / d = 8 / EM-crystal sector and Shell 2 (golden, Lorentzian) as the Leech / d = 24 /
  **gravity sector** (consistent with 'gravity is the cross-shell coupling', §4.5.2c).*"

The parenthetical claims consistency, but calling **Shell 2 = "the gravity sector"**
contradicts §4.5.2c's "Shell 2 is where the **weak** force operates; gravity is the
coupling *between* the shells." Two different axes are being conflated:

1. the **dimensional/lattice image** axis (Shell 1 ↔ E₈/d=8, Shell 2 ↔ Leech/d=24) — a
   reading of which *packing scale* each shell projects from; and
2. the **q ∈ {2,3,5,7} force-assignment** axis (intra-1 = EM/strong, intra-2 = weak,
   cross = gravity).

On axis 1, Shell 2 images the d = 24 Leech (the gravity *scale*); on axis 2, Shell 2's
*internal* force is weak and gravity is the cross-shell coupling. Calling Shell 2 "the
gravity sector" tout court mixes the two.

**Suggested resolution:** in §4.5.6 point 5, say Shell 2 *images the d = 24 Leech / gravity
scale* while keeping §4.5.2c's force map (intra-Shell-2 = weak, gravity = cross-shell), or
otherwise state explicitly that "gravity sector" there means "the gravity *scale's* lattice
image," not "the force that lives inside Shell 2." As written, a referee reading §4.5.2c and
§4.5.6 back-to-back sees Shell 2 assigned to two different forces.

---

## C. [tighten] The "N independent routes to Bekenstein 1/4" bookkeeping is stale, and two *different* trace-splits both get called "the trace split"

§4.1.8b states: "*This is the **fourth** independent route to 1/4, after the Ricci flow
trace split (§4.6.6), the Fano partition (Chapter 12 §12.4.1), and the AHH finite-spin
mechanism (§4.1.2).*"

But the actual catalog of routes to 1/σ₁ = 1/4 across the thesis is now larger:

| # | route | location |
|---|---|---|
| 1 | Ricci-flow **surgery** trace split: Tr(core)/Tr(full) = 1/4 | §4.6.6 |
| 2 | Fano partition (4 matter Fano lines) | Ch12 §12.4.1 |
| 3 | AHH finite-spin: Z_A/n_c = σ₁ (three-color UV scale) | §4.1.2, Ch12 §12.4.1 |
| 4 | 16-microstate bit count: log₂16 = 4 | §4.1.8b |
| 5 | **time-mirror** trace split: 1/(2·\|Tr T₂\|_{W=−1}\|) = 1/(2·2) | Ch12 §12.4.1 |
| 6 | cascade fold count: 1 bit per fold, 4 folds | §4.5.2b, Ch12 §12.4.1c |

So "fourth" undercounts (there are ≥ 6 readings now), and §4.1.8b's "after [1,2,3]" list omits
the time-mirror split and the cascade-fold count that the same thesis documents elsewhere.

A second, sharper sub-issue: routes **1** and **5** are *both* described as "the trace split
that gives 1/4," but they are **different splits** —
- §4.6.6 splits the trace by the Ricci-flow **core/shed** decomposition: Tr(core) = 1,
  Tr(full) = 4;
- Ch12 §12.4.1 splits the trace by the **Atkin–Lehner W = ±1** eigenspaces: Tr(T₂|_{W=+1}) = +6,
  Tr(T₂|_{W=−1}) = −2.

Both land on 1/4 but via unrelated decompositions; a reader can easily conflate "the trace
split" across §4.6.6 and §12.4.1.

**Suggested resolution:** drop the brittle ordinal ("fourth") in favor of "one of several
over-determined readings (§4.6.6, §4.1.2, §4.1.8b, §4.5.2b, Ch12 §12.4.1/§12.4.1c)," and, in
§4.6.6 and §12.4.1, name the two trace-splits distinctly ("core/shed trace split" vs
"time-mirror trace split") so they aren't read as the same computation.

---

## D. [tighten — cosmetic but concrete] §4.5.6 header says "Four specific convergences" but lists five

§4.5.6: "**Four specific convergences with the Boyle-Turok program:**" is followed by numbered
points **1–5** (point 5, "The perfect-square operator is H²," carries 2026 Sage receipts
`46`/`47` and was evidently added after the header). "Four" → "Five."

---

## E. [missing] §4.5.2c is the geometric origin of Ch 11 §11.6.4–§11.6.5 (angular deficit / Weyl–Ricci), but the two never cross-reference each other

§4.5.2c derives, from the Elser–Sloane shells, *exactly* the machinery Ch 11 uses for emergent GR:

- the **tan²-gap** tan²(θ_Wick) − tan²(θ_magic) = φ² − q = 1/φ at q = 2 (eq `wick-magic-gap`);
- the **norm polynomial** Norm(q − φ²) = q² − 3q + 1 = (orbit-a polynomial at T = q − 2)
  (eq `norm-polynomial`);
- the full **Weyl–Ricci decomposition** R(q) = (q² − 3q + 1) + Norm(a_q) with the table
  {−2, 0, 12, 34} at q = {2,3,5,7} (eq `weyl-ricci-curvature`).

Ch 11 §11.6.4 (angular deficit φ² − q "IS curvature") and §11.6.5 (Weyl–Ricci R(q) "IS the
discrete Riemann tensor") use these verbatim — and cite "Sage `04_general_relativity…` §1/§2,
the YM paper §4.3, the RH paper §4.3" but **not** §4.5.2c, which is where the same content is
first derived from the substrate. Conversely §4.5.2c never forward-points to §11.6.4–5 where
the deficit/norm becomes "curvature / Einstein."

This is a pure missing link (the numbers match — see Cross-checks below), and exactly the
"foreshadow and pay off cross-chapter motifs" the project asks for. **Suggested:** add a
bidirectional cross-reference (§4.5.2c → §11.6.4–5 for "this deficit is read as curvature";
§11.6.4–5 → §4.5.2c for "the substrate origin of φ² − q").

---

## F. [tighten] The "constructed sum, not a measured curvature" honesty caveat is in Ch 11 §11.6.5 but missing from the same table in Ch 4 §4.5.2c

Ch 11 §11.6.5 honestly qualifies the Weyl–Ricci table: "*R(q) is a **constructed sum** — a
posited polynomial plus a computed norm — not an independently measured curvature; what is
exact is the arithmetic … not its interpretation as G_μν.*"

Ch 4 §4.5.2c presents the identical R(q) = Weyl + Ricci table as "the curvature" / the
"Weyl–Ricci curvature decomposition" with [computation]/[identification] tiers but **without**
the "the Weyl polynomial is *posited*, the sum is *constructed*" caveat. For tier consistency
the same honesty line belongs on the Ch 4 occurrence (it's the first/primary one).

---

## G. [resolved as an explicit open boundary] The single-primon orbit scaffold {1,2,4,9}M is 4-D extremal Kerr (BPT 1972), while the cell is 8-D Myers–Perry

§4.1.5 reads the whole integer scaffold off "*an extremal Kerr geometry (a = M) … the four
distinct circular-orbit radii r/M ∈ {1, 2, 4, 9} [@bpt1972]*" and the periods {2, 9, 28} and
{8, 27, 28} from Bardeen 1970 — all **4-D** Kerr results. But §4.1.2–§4.1.3 forces the cell to
be the **8-D** equal-spin Myers–Perry black hole. The chapter never states whether {1,2,4,9}
(and the BPT photon-sphere / ISCO structure that §4.1.8b, §4.5.2b, and Ch 12 §12.1.4's
Pythagorean-legs argument all lean on) **survives the lift to d = 8**, or whether §4.1.5 is
implicitly reading the cell's 3+1 *projected* (4-D) orbit structure.  Chapter 4 now states this
boundary explicitly at the cascade table: the square sequence is an arithmetic candidate, not a
derived higher-dimensional geodesic theorem.

This matters because §4.1.5 is explicitly billed as the strongest "constants are read off the
physics, in pure GR, before any arithmetic" argument — and the GR it uses is 4-D, while the
forced cell is 8-D. **Suggested:** one sentence in §4.1.5 stating either (a) that {1,2,4,9} is
the 4-D-projected orbit structure of the cell's 3+1 frozen floor, or (b) that the 8-D
equal-spin Myers–Perry circular-orbit radii reproduce {1,2,4,9} (and pointing at the Sage that
checks it). The thesis uses option (a): the BPT scaffold belongs to the cell's $3+1$ projected
sector. The exact lattice and moment projection is computed, while its realization as physical
orbital dynamics remains an identification. Receipt OB-03 instead tests the unprojected $D=8$
metric, so its negative real-timelike result is a scope control rather than a test of the projected
BPT claim. The formerly unflagged 8-D → 4-D shift is now stated explicitly.

---

## H. [tighten — minor] Two small clarity items

- **"vertices = 4k" overloads "vertices."** §4.4.2's spin/vertex tower gives "vertices" =
  4k = {4, 8, 12} = {σ₁, rank E₈, Z_A} at d = {8,16,24}, where "vertices" actually means
  *spin-axes + leftover time axis* (= spins + 1), **not** polytope vertices. Meanwhile the
  FCC **cuboctahedron** (the 3-D slice of the d = 8 cell, §4.3.1) has 12 vertices = Z_A. So
  Z_A = 12 appears both as the d = 24 cell's "vertex" count (= spins + 1) and as the d = 8
  cell's spatial-slice vertex count, via two different geometric routes — a genuine
  over-determination that is never named as one. A half-sentence ("note Z_A = 12 arrives both
  as the d = 24 tower count and as the d = 8 spatial-slice cuboctahedron count") would turn a
  latent collision into an explicit payoff.

- **α_G surgery-factorization is a missing forward-link.** §4.6.6 shows the gravitational
  prefactor factorizes through the surgery determinant: S²/n_c³ = 25/27 = (25/21)·(21/27)
  with det(core) = 21 = n_c·b mediating. Ch 12 §12.1.2 (which states α_G = φ^−214·25/27)
  never mentions this. Worth a one-line forward pointer §4.6.6 → §12.1.2 (and back), since it
  gives the otherwise-asserted 25/27 prefactor a structural reading.

---

## Cross-checks that PASS (recorded as an asset — most of Ch 4's load-bearing claims reconcile exactly with Ch 11–12)

These were verified line-by-line during the read and are **consistent** — worth keeping on
record so the negatives above aren't read as "the chapter is shaky":

- **Surgery 15 = 12 + 3 = Z_A + n_c**, core {1..10,13,14}, shed {0,11,12}: identical in
  §4.6.6 and Ch 11 §11.6.7. ✓
- **Bekenstein 1/4 from core/shed trace split** (Tr core = 1, Tr full = 4): §4.6.6 = Ch 11
  §11.6.7 item 3. ✓
- **Weyl–Ricci table** R(q) = (q²−3q+1) + Norm(a_q) = {−2, 0, 12, 34} at q = {2,3,5,7}, YM
  Ricci-flat at q = 3, total Ricci = σ₁: §4.5.2c = Ch 11 §11.6.5 exactly. ✓
- **Angular deficit** φ² − q = +1/φ (EM), −1/φ² (YM): §4.5.2c (`wick-magic-gap`) = Ch 11
  §11.6.4. Magic angle cos² = 1/(q+1) (= 1/n_c at q=2), Wick cos² = (3−φ)/S: agree. ✓
- **Cross-level Krein signature table** (167:(8,7)+1, 197:(9,8)+1, 263:(11,12)−1,
  349:(15,14)+1): §4.6.9 = Ch 12 §12.1.5. ✓ (the *reading* of it is item A above.)
- **"167 holds the net-Lorentzian signature longest," exterior length 6, flips at q = 17**:
  §4.6.9 = Ch 11 §11.6.8b/c. ✓
- **Cascade fold count** 1 + 2 + 4 + 8 = 15 = H(167) = 2^σ₁ − 1: §4.5.2b = Ch 12 §12.4.1c. ✓
- **Krein space / Turok perfect-square**: signature (8,7), κ = sign(B₂(167)), κ² = I,
  n₊·n₋ = 56 = dim(E₇ fund): §4.5.6 point 4 ≡ Ch 11 §11.2.5 (J = sign(S) on the weight-
  symmetrized S, same inertia since S ∼ B₂) ≡ Ch 12 §12.1.5. ✓ (consistent up to B₂ vs its
  symmetrization S = D^{−1/2}B₂D^{1/2}, which share eigenvalues/signature.)
- **Orbit-a perfect-square energy** Σ(3−λ)² = n_c³ = 27 = |det B₂(167)|: §4.5.6 point 5 = Ch 12
  §12.5.1's n_s = 27/28 numerator. ✓ (and both honestly note this det-coincidence is q = 2-only.)
- **AHH finite-spin** (1 + x/Z_B)^{Z_B} = e^x·e^{−x²/Z_A}, Z_B = 2S = 6, Z_A = 4S = 12: §4.1.2 =
  Ch 12 §12.1.3. ✓
- **BPT (3,4,5) / orbit radii {1,2,4,9}**: §4.1.5 = Ch 12 §12.1.4 `btv_legs_are_pythagorean`. ✓
  (the *dimensionality* of the source is item G above.)
- **[111] four readings, Damour ζ<0, equivalence principle Σ(α·β)⁴ = 144**: §4.6.2 / §4.6.1 /
  §4.1.8 = Ch 12 §12.1.1 / §12.2.2. ✓

## Note on chapter hygiene (positive)

Chapter 4's tier discipline is, on the whole, a model: the inline 2026-06-21 retraction at
§4.6.7 ("the electron IS the vacuum geometry" → overclaimed, with the computation that kills
it), the "Russian dolls does not hold as a graph embedding" caveat (§4.6.6/§4.6.7), the
retracted golden-angle-as-137.5° numerology with its honest rehabilitation note (§4.3.2), and
the registered-negative on the 8-D-only-vs-higher shell symmetry (§4.5.2b) are all exactly the
"read the data, not the pass/fail bit" practice. The findings above are the residue after that
discipline — mostly un-propagated refinements and stale counts, not unsupported claims.

---

### One-line triage for Tom

- **A** (Krein-index = time): the only item that's a real *position* conflict between chapters;
  worth resolving deliberately (it's a tier-honesty call about an identification).
- **B, C, D, F**: small, local, low-risk tightenings.
- **E, G, H**: missing cross-references / one unstated dimensional bridge (G is the most
  substantive of these — it sits under a headline "constants from pure GR" claim).
