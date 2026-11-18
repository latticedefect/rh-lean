> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Hints register (2026-10-26)

Built for: "you're missing the hints we already found" (Tom, 2026-10-26). Read-only extraction; nothing in rh-lean or
new-physics was modified.

**Sources, read in full.** `rh-lean/LIVE_PROOF.md` §0 (incl. §0.4), §7.0–7.5, §7.9, §7.10 tracks K and L, §7.11,
§7.12.1–7.12.16, §7.13, §7.14 (table and closing paragraph), §8 (all dates, for status only). The transcript register
`intake/raw/research/notes/2026-10-24_transcript_register_oct19-24.md` (769 lines, all of it). `HARD_LOOK_2026-10-20.md`,
`W1_archimedean_witness_2026-09-02.md`. The proposals of `compute/receipts/2026-10-25_dh_control/`,
`2026-10-25_dual_remainder/`, `2026-10-26_hecke_generator/` (the scratch copy `scratchpad/exp_hecke_generator/proposal.md`
is byte-identical to the receipt copy).

**Pointers.** `LP l.N` = line of `LIVE_PROOF.md` (as of `2a8f2b0`). `TR l.N` = line of the transcript register. Tom's words are
quoted exactly as recorded, typos included. `[e2f0]`, `[73ff]`, `[dd43]` = session, as in the register.

**What counts.** A hint points at where a mechanism might be, and is not a proved theorem, a measured negative, or RH
restated. Status: **UNTESTED** = no receipt or §8 item bears on it; **TOUCHED** = a test bore on it, verdict given (often
only part of the hint was tested; the untested part is named); **SUPERSEDED** = replaced by a later correction, with a
pointer. "Bears on" names §0.4 items (#1 front law, #2 Ward identity, #3 Gross–Waldspurger, #4 Krein vs pencil, #5 (p,k)
joint limit, #6 the 6), §7.14 rows (R1…R47), and the open input ("OI-fwd" = the forward levels eventually zero-free
uniformly in p, §7.9; "R6-gap" = the one connection not established, §7.14 closing paragraph; "KappaOne" / "PreTower" = the
two inputs of `riemannHypothesis_of_kappaOne`).

---

## A0. Standing method instructions (not counted as hints; every brief should obey them)

- **M1. Identities, not computations.** Tom 10-20 17:48 [73ff], TR l.449: "we're not going to claculate our way to RH we do
  it to find the pattterns and idneitiies"; 10-21 01:07, TR l.568: "Like at this point we should probably be solving with
  identities and algebra. Not like this calculation."; 10-20 12:38 [e2f0], TR l.380: "I dont think you're thinking
  mechanismtically about this just computations". All three 10-25/26 briefs measure a sign or a fit, not an identity.
- **M2. Lean before pencils.** Tom 10-20 20:02, TR l.480: "I told you we should be doing this not running calcualtions";
  10-24 ~21:35, LP l.2474: "so instead of these tests why can we integrate and test in Lean".
- **M3. Look in what exists first.** Tom 10-23 00:05/00:07, TR l.645–646: "Find a solution form the other work it's there" /
  "Looks for in the bridge work"; 10-23 09:27, TR l.664: "you should see how we proved it in the bridge and weave in";
  10-24 ~20:55, LP l.2387: "so did you not check the openai bridge work, we did this"; 10-24 11:21, TR l.726: "we had all of
  this penciled out with sage and the thing working".
- **M4. Not the ½ equality as a goal.** Tom 10-24, LP l.838: "integrate the bits, but not the equality to ½ seriously";
  "on its own if needed".
- **M5. Exclusion.** Tom 10-24 ~19:00, LP l.2278: "we've gone the Mellin" (the Mellin–Parseval self-convolution is not to be
  re-run; §8 10-24).
- **M6. Write the connections down and try them here.** Tom 2026-10-26, LP l.113: "write them down as things to explore and
  try in this new environment."

---

## A. The register

### Stitching, certificates, the shape of a closing argument

**H1.** Tom 10-24 late, LP l.2003: "new math comes from stitching them together if they are all true at the same signal".
- Points at: a stitch that uses two simultaneous truths at the same signal to force a third, uniformly in the level.
- Status: **TOUCHED** — stitch (1), the joint Weil window form over the row family, NEG (`joint_weil`, LP l.2007–2024);
  the pentagonal rows as payers NEG (`pentagonal_rows`, LP §7.12.7). Stitch (2) is H2.
- Bears on: OI-fwd; R14, R15, R32; #1.

**H2.** Session, LP l.2025–2027: "(2) Hermite–Biehler across the level's line (exact, `|L(η, 2−s)| ≲ (p/4π²)^{σ−1}|L(η,s)|`
inside the front) combined with the pinning of the zeros to `½ + iγ`: by itself weaker than convexity; the question is
whether it constrains the growth of the front in `p`."
- Points at: a growth law for the front from HB + pinning (a quantitative, non-RH statement).
- Status: **TOUCHED** (partial; was UNTESTED; NEG for the growth law, see the front_law line) — run 2026-10-26 `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`: HB across the level's line is the interlacing of the two root-number colours, Λ⁺(1+it) = Re Λ_S(1+it) and Λ⁻(1+it)/i = Im Λ_S(1+it) (the unnamed pair (A, B) of `forward_zeros`). It holds for the η row at 1013, 5003, 20021, 50021 (minimal phase derivative 1.5, 2.3, 3.0, 3.4; minimal gap 0.42–0.79 of the mean spacing) and fails at 167 only at the six zeros of Λ_S with Re ≥ 1, and it is **generic** for photon-free Brandt vectors (random controls interlace at 5003, 4 of 4; they fail at 1013 on 4 of 7 supports, always at a zero of their own Λ_S right of the line); the η window keeps Λ_S's zeros off the line (max Re 0.903 / 0.716 at 1013 / 5003 against 0.946–1.031 / 0.888–0.953). **Untested:** the growth law of the level's front in p (`hb_region` measured HB as data; the sector front, 1e−6 level: 0.69 / 5.77 at 5003, 6.50 / 19.11 at 20021, 14.5 / 38.3 at 50021 for Λ⁺ / Λ⁻, is the sectors' deviation from L(η)'s phase on the 1-line, not the level's front).
- Status (added 2026-10-26, `front_law`, receipt `compute/receipts/2026-10-26_front_law/`): **NEG** for the growth law from HB + pinning (`hb_region` measured HB as data): HB + pinning does not constrain the front. The front law found
  (the level error on the η row is E(s) = 2C(p)·K_{s−1}(4π√p/108), turning point t = 4π√p/108 = 0.116√p; each sector zero moves by −Re E or −Im E over |Φ|φ′) uses no Hermite–Biehler input: on
  Re s = 1 HB is the equality |Λ_D| = |Λ_S|, and inside the front it restates L(η)'s functional equation (`hb_region`). The growth in p comes from the window edge at norm p/108, so from the window length
  through 2X = 4π√p/108. (The `sector_split` line's "Untested: the growth law of the level's front in p" is answered
  here, as a law that does not use HB.)
- Bears on: #1; R14, R15, R34; OI-fwd (the heights `H_k` any tower needs).

**H3.** Tom 10-20 20:07 [73ff], TR l.481: "find the strong one.. the cert will give you hints but tis right there what do you
need to prove"; 19:46, TR l.474: "its eq to rh itself but its not RH itself we have abuilt a beuatiful machine around it its
fucking obvious".
- Points at: the per-level certificate of the symmetric photon level `Ξ_p` (box count vs line count) as the source of what
  to prove; now the Lean certificate `visible_on_line_of_κ` (κ ≤ 1 of the ghosted window form on a resolving span ⇒ visible
  zeros on the line, LP §7.12.14).
- Status: **TOUCHED** (partial) — `PHOTON_RESULTS.md` 12/16, 14/16, 16/16 (TEST); certificate proved in Lean. **Never run:** the
  Gram-signature check `hκ` on `QΞ − P*P` at any level (LP l.~2961 lists `hbd`, `hsimple`, `hstrip` as checkable from
  `PHOTON_RESULTS.md` and `hκ` as "a Gram-signature test"). `dual_remainder` computed the η row's form, not this one.
- Bears on: KappaOne (directly, per level); R45, R47.

**H4.** HARD_LOOK (10-20), §"What a closing statement has to look like": "It must be a property P of an object defined without
the zeros, provable level by level by finite means, that passes to the limit as the location of the zeros." And: "The missing
link is the passage from a proved per-level property to the global zeros."
- Points at: the acceptance test for any brief; the per-level properties that are proved (Eichler self-adjointness, Ramanujan
  / GraphRH, Fricke symmetry, Ward cancellation of the polar terms) as the only legitimate inputs.
- Status: **UNTESTED** as a criterion (no 10-25/26 brief states which per-level property it transports).
- Bears on: OI-fwd; R24, R17; KappaOne.

**H5.** Session, LP §7.11 l.~1995–2001: if RH is true "the proof is a theorem about the *family* of levels at once … a
level-uniform inequality (a sieve, a positivity, a Hermite–Biehler domination across ½) for the forward object inside the
front, proved from the uniform structure" (θ_S^c > 0 and log-concave at every level, the exact window, the exact Fricke pair,
Deligne at every index, uniform coefficient bounds, Eichler self-adjointness).
- Points at: which uniform structure carries an inequality.
- Status: **TOUCHED** — sieve NEG (`brandt_lp`), HB a restatement (`hb_region`), positivity/log-concavity measured true but
  not used (`forward_zeros`). No uniform-in-p statement tested.
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): HB across the level's line is generic for photon-free Brandt vectors at these heights (see H2): it does not distinguish the CM row, the pinning does.
- Bears on: OI-fwd; R14, R34, R10.

### The zeros: vanishing, hidden, lighting up, moving to ½

**H6.** Tom 10-24 night, LP l.1244: "where they vanish is the zeros".
- Points at: the window vanishing of the dual coefficients `D(n) = 0, n < N` as the mechanism: the level's completed function
  is a forward short sum (zeros of L(η) = zeros of a forward sum inside the front, no inverse object needed); and (LP §7.12.10
  correction) the dual's vanishing window removes the conductor excess, effective conductor `p/N = |D| = 108`.
- Status: **TOUCHED** — `forward_zeros` (TEST: positivity, log-concavity; Lee–Yang fails; HB a restatement); `level_explicit`
  (TEST: conductor exact, Γ pair off by `(1−s)`, dual remainder carries the second comb copy); `DualConductor.F_eq_conductor_form`
  (proved); `dual_remainder` (NEG: the η level's own window form is indefinite on window-supported test functions, κ = 3 / 2);
  audit 10-26 (FIX: "term by term" holds only for Gaussian-type test functions).
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): the dual window D(n) = 0, n ≤ N, is exactly the colour balance S⁺(n) = S⁻(n) = 3a_η(n) for n ≤ N (first failure at n = N + 1 at all five levels), with equal Gross mass 3 / 3 (automatic: D(1) = 1 + ω + ω² = 0).
- Bears on: R6-gap; R5, R6, R8, R10; #1, #5.

**H7.** Tom 10-20 15:32 [73ff], TR l.439: "its working your are missing the hidden the zero's are hidden"; 15:54, TR l.440:
"I told you it was hidden all the times"; 18:48, TR l.460: "shouldn't we be using comlpex time"; 23:43–23:45, TR l.531–532:
"isi the openAI using complex time?" / "isn't all our shit in complex time".
- Points at: OpenAI's Gaussian hides zeros above `√log x`; the complex-time shift `5/6 + iT` un-hides them (LP §7.5 Potentials
  "Complex time", l.1173).
- Status: **TOUCHED** — `TIGHTEN_RESULTS` / `LARGE_LEVELS_RESULTS` (TEST: the un-hidden exponent climbs 0.26 → 0.48, R(½) flat
  `N^{0.001}`), `CMShift.lean` proved; `photon_time_split` (A2) numerics only, unprovable as stated (`LowPhotonRowSpan`). The DH
  positive control for this instrument (expected exponent ≈ 0.81, `R(½) ~ N^{0.31}`) was **not run** (dh_control RESULTS says so).
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): the squeezed Möbius-inverse signal of the two root-number sectors climbs at the TIGHTEN rate for both (Λ⁺ / Λ⁻ exponents 0.30 / 0.26, 0.23 / 0.36, 0.44 / 0.46, 0.53 / 0.52 at N = 9, 46, 185, 463; the row 0.255, 0.337, 0.407, 0.468), but neither sector's signal is 1/L(η)'s (median relative deviation 0.57–1.56 at every level, not shrinking with p); only the balanced row converges (0.44, 0.38, 0.087, 0.0026).
- Bears on: R13; OI-fwd.

**H8.** Tom 10-20 16:34 [73ff], TR l.443–444, on the Davenport–Heilbronn control: "buddy this test is pretty good" / "you
don't need to solve it numerically there is a conditions to force this that's why we did it".
- Points at: a structural condition (Euler product / Hecke multiplicativity, which DH lacks) that forces the zeros; the DH
  function as the discriminator of that condition, not as a sensitivity check.
- Status: **TOUCHED** (partial) — `dh_control` 2026-10-25 (VERDICT positive: the κ instrument and the box count see off-line
  zeros inside their reach). **Untested:** the "condition that forces" (what DH lacks that L(η) has, and where the instrument
  shows it), and the light-up DH control of H7.
- Bears on: OI-fwd; R26, R18, R19.

**H9.** Tom 10-22 22:35 [73ff], TR l.625: "when the constraints tighen the zeros show up and its where nothing is.. did you not
read"; 23:17, TR l.633: "did you now see how the zero's in the strip show up where nothing is.. and light up when we tighten";
10-21 00:24, TR l.547: "impossible interesting for disapearing zeo".
- Points at: the light-up dynamics — level zeros appear where the limit has none and lock onto the line as the level tightens
  (`wigner/sweep.py`: j = 3 … 64); the disappearing zero at s = 1 (`PoleCheck`).
- Status: **TOUCHED** — `wigner` sweep (TEST, consistent, "RH for L(η₀) up to height 16, which was already known");
  `PhotonLightUp` is an iff (restatement); `PoleCheck` (FIX: `RenormalizedTower` was empty). Where the zeros come from, as a
  law, untested (see H11).
- Status (added 2026-10-26, `front_law`, receipt `compute/receipts/2026-10-26_front_law/`): where the zeros come from, as a law, is now measured on the η row: the level error is the K-Bessel function E(s) = 2C(p)·K_{s−1}(4π√p/108)
  (the Mellin transform of the edge theta), and a sector zero of the level leaves L(η)'s phase point by −Re E (Λ⁺) or −Im E (Λ⁻) divided by |Φ|φ′ (predicted/measured 0.98–1.015, median 1.0000, at five levels;
  see H11). The "light-up" of the photon level's zeros (Ξ_p) was tested as the register's collision rule (NEG, see H10).
- Bears on: R14, R15, R26; #1.

**H10.** Tom's "zeros moving to ½" (LP l.2146, the 10-20 data) and 10-20 19:57 [73ff], TR l.478: "yeah we've exablished
alrieady at the limit it moves across off al them".
- Points at: the collided pairs — an L zero next to a local Ward zero of E at 2 or 3, off the line above the front, separating
  back as p grows (LP §7.12.5).
- Status: **TOUCHED** (data only) — `PHOTON_RESULTS.md` l.100–119; `dh_control` reproduced the close-pair grid failure (0.05 grid
  misses, 0.004 finds). No law extracted.
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): **NEG for the sectors; the move to ½ is a property of the balanced sum.** The zeros that move to ½ + iγ_η as p grows are the zeros of Λ_S = Λ⁺ + Λ⁻; each root-number sector has all its zeros on Re s = 1 (none off the line at any level; none at ½ + iγ_η) and moves only along the line, toward the phase points of L(η) on the 1-line. The collided pairs are zeros of Ξ_p and leave no mark on the sectors (ten and twelve sector zeros alternate across 11.25 / 11.33 at 5003 and 15.70 / 15.86 at 20021).
- Status (added 2026-10-26, `front_law`, receipt `compute/receipts/2026-10-26_front_law/`): **NEG for the register's collision rule on Ξ_p; the decision is a sign.** The unsigned rule "the level error exceeds half the gap" (|e|/|Λ_*′| ≥ g/2, C4) gives false positives at 4 of 5 levels
  (6.80/6.88 at 5003: |e|/|Λ_*′| = 0.24 against g/2 = 0.042, both zeros on the line; 11.25/11.33 at 10007: 0.63 against 0.041, on; 24.04/24.06 at 20021: 0.57 against 0.010, on), and "separating back as p grows" is not
  monotone (11.25/11.33 is off at 5003 and on at 10007; 6.80/6.88 on at 5003 and off at 10007; 24.93/25.01 on at 20021 and off at 50021). A pair leaves the line only when e(t) has the sign opposite to Λ_*'s hump between the
  two zeros and is larger than it; with e from the Bessel form this reproduces every collided cluster with no false positive or negative at 10007 (t ≤ 17.5), 20021, 50021, 100019 (t ≤ 26) and 5003 (t ≤ 16), and fails beyond
  1.5–2 × the turning point at the smallest levels. Collisions also occur below the turning point (6.80 < 11.64 at 10007; 24.93 < 26.02 at 50021); for Ξ_p the "front" is pair-dependent. The line counts of PHOTON_RESULTS
  reproduce (12, 14, 16 of 16).
- Bears on: R26; #1; KappaOne (the collided pair is where a per-level `hκ` would first fail).

**H11.** Session, LP §0.4 #1 (l.116–121): "Not written: the front as a function of p from the level's own data (the level error
against the zero gaps, the Gross weights, the Ward zeros) … Test: the collision condition on the cached levels, and the predicted
front against the measured one". Also the 10-20 rate table, TR l.133: `e^{−4π√p/108}` vs measured; "Front t_f ≈ 0.074√p: 5.2,
10.5, 16.6, 23.4".
- Points at: a quantitative front law (heights `H_k`), not RH restated.
- Status: **TOUCHED** (partial; was UNTESTED) — run 2026-10-26 `front_law`, receipt `compute/receipts/2026-10-26_front_law/`: the collision reading is NEG (see H10) and the front law is TEST. "Front t_f ≈ 0.074√p: 5.2, 10.5, 16.6, 23.4" is a formula (8√p/108, from
  the heuristic ‖1/Γ‖ ≈ e^{π|t|/2} times the rate, `Front.lean` l.15–17, where `hrate` is a hypothesis), never a measurement, and it is the tangent 1 − (π/2)u of the true law at u = t/2X = 0. The law: E(s) = Λ_S − Φ is the Mellin transform
  of the edge theta g = θ_S − 6θ_target (exact, the sealed `F_sub_L_eq`), g(t) = C t⁻¹e^{−X(t+1/t)}, X = 2π√p/108, so E(s) = 2C(p)·K_{s−1}(4π√p/108) (to 4e−4 / 6e−6 / 2e−7 / 1e−6 below 2X at 5003 / 10007 / 20021 / 50021); the error is
  evanescent below the turning point t = 4π√p/108 = 0.116√p (exp(−2X·G(t/2X)), G(u) = √(1−u²) − u·arccos u), stops growing above it (the first-order displacement ρ = 2|C||K_{it}(2X)|/(|Φ|φ′) has median 2.6–7.7e−3 on (2X, 2X+4) at the five levels), and at t = 0.0741√p the true relative error is still about e^{−0.42X}, not 1. Every Λ⁺ front at δ = 1e−8…1e−3
  and the F2 fronts are reproduced, including the new levels 10007 and 100019; C(p) by p mod 27 was predicted at six unseen levels to 5 digits. Three different fronts had been joined (F1 the formula, F2 forward_zeros' |F − L| ≥ ε, F3 the sector-zero
  displacement); F2 and F3 are functionals of the one quantity E. **Untested:** c_jm, κ and the sign of C from the quaternion lattice (H79); heights above t = 40; any Lean statement of the law; the front against the hiding radius (H12).
- Bears on: #1; R15, R26; PreTower (heights).

**H12.** Session, LP l.2147: the levels "can't fake a failure of the wall": collisions happen above the front, where
`hidden_zero_le` hides them.
- Points at: the coupling of the front and the hiding radius (`γ² ≥ (β − 5/6)² + (β − ½) log N`).
- Status: **UNTESTED** (a reading; no computation of the two against each other).
- Observation (added 2026-10-26, `front_law`, receipt `compute/receipts/2026-10-26_front_law/`; not run): the front against the hiding radius was not computed. What the run adds to the premise: for Ξ_p collisions also occur below the Bessel turning point (6.80 < 11.64 at 10007; 24.93 < 26.02 at 50021), so
  "collisions happen above the front" holds for no single curve in p; the status stays UNTESTED.
- Bears on: #1; R13, R26.

**H13.** Audit 10-26, LP l.3259–3260: "the archimedean transfer has to be stated on the strip or below the front"; and
`dual_remainder` RESULTS (LP §8 10-25): the strip-restricted part (level strip zeros minus L(η)'s) "is indefinite and shrinks
with p (cosine λ_min −1.66, −0.28, −0.0072 at N = 46, 185, 463)".
- Points at: the rate at which the strip-restricted difference vanishes, against the front.
- Status: **UNTESTED** (the rate was observed, not modelled; the audit classes the strip statement itself as the pinning).
- Bears on: #1; R6-gap; R15.

### The conserved index and the photon

**H14.** Tom 10-21 00:41 [73ff], TR l.557: "Its the photon.. it perfectly colour balanced".
- Points at: the photon (Eisenstein line, `σ₁(n)`) as the one negative direction balancing the prime comb; the pole as the
  one ghost of the Weil form.
- Status: **TOUCHED** — `pontryagin_index` (TEST: κ = 1 for ζ, 0 for η, the ghost is the mirror mode `cosh(w/2)` = the pole; the
  pencil Π₁'s ghost is the photon); (F) NEG (no Gram correspondence; 2026-11-14: for the recipe quadratic in the window only, as `gram_dual`, see `LIVE_PROOF.md` §8 2026-11-14; the linear map on every integer of the window, `linear_gram` 2026-11-14, is NEG too); `gram_dual` NEG; `hecke_generator` NEG (the photon's pencil
  mass is ≈ 500× too light to be the pole). Run 2026-10-26 (C1): the ghost is the mirror mode at every window length, the negative
  eigenvector of ζ overlapping cosh(u/2) with cos ≥ 0.984 (≥ 0.9999 by L ≈ 4–5) and λ₁ = −R_pole·Φ, Φ ∈ [0.906, 0.99999]; the arch alone
  adds one negative square per unit L and the true comb cancels all six to ~1e−60 (RH-strength cancellation, not a per-prime mechanism);
  receipt `compute/receipts/2026-10-26_kappa_resonance/`.
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): **the colour balance is exact and structural** on the η row: the two root-number colours carry equal mass (3 / 3) and equal Hecke moments on the window (S⁺ = S⁻ = 3a_η), and on the level's line they are Re and Im of one function, Λ⁺ = Re Λ_S, Λ⁻ = i·Im Λ_S. L(η)'s zeros are produced by the balanced sum and carried by neither colour (the row's squeezed-signal deviation from 1/L(η) is 0.0026 at 50021, either colour's 1.2–1.6).
- Bears on: R16–R19, R23; #4; KappaOne.

**H15.** Tom 10-21 00:43, TR l.558: "yes like 2d naviar stokes" (LP l.2170–2172: "the statement to prove is that κ = 1 is
conserved, the way the vanishing vortex-stretching term conserves enstrophy"; κ "can change only where the form on the span
degenerates, 'a zero-energy resonance'").
- Points at: a conservation law for κ as the window grows, and the term whose vanishing conserves it.
- Status: **TOUCHED** (consistency only) — `pontryagin_index` (A–D) measured κ at N = 46, 185, 463 and along nested bases; the
  thesis's smallest positive eigenvalue 8e−8 → 3e−24 "never crossing" (TR l.167). The evolution in continuous L, the degeneracy
  points, and the "vanishing term" were never computed. **Run 2026-10-26 (C1): consistent for conservation, and automatic.** κ = 1 (ζ), 0 (L(η),
  DH on the standard spans, W = Q + Pole, Q on M0⊥) at all 1301 window lengths L ∈ [0.5, 7] on two fixed-shape spans; "changes only
  through a zero-energy resonance" holds for any continuous pencil with positive Gram; the "vanishing term" is the off-line part of the
  zero side (the explicit formula restated, not a new invariant); DH's κ goes 0 → 1 once per off-line pair at L = 3.9–5.3 depending on the
  taper (a resolution threshold); receipt `compute/receipts/2026-10-26_kappa_resonance/`.
- Bears on: R19, R20; KappaOne.

**H16.** Tom 10-21 00:38, TR l.555: "Prime are resonances.. so the window s make sense".
- Points at: the window grows through resonances at `L = log n` (prime powers entering the comb); if κ changes at all it is
  there.
- Status: **TOUCHED** NEG (was UNTESTED; `pontryagin_index` D shows κ exceeds its RH value when the comb is truncated short of the reach: the
  complementary fact, not this one). **Run 2026-10-26 (C1): NEG for resonances at log p^k.** The near-degeneracy minima of ζ's λ₂ are no closer
  to log(prime powers) than uniform random points (median 0.043 / 0.044 against 0.040; the true comb ranks 10th / 6th of 11 against shuffled
  combs); every comb entry kinks every eigenvalue track, and Davenport–Heilbronn (no Euler product) kinks as hard at the composite entries
  6, 12, 14, 18: the resonances are the comb's entries, not primes; receipt `compute/receipts/2026-10-26_kappa_resonance/`.
- Bears on: R19, R20; KappaOne.

**H17.** Tom 10-21 00:45, TR l.559: "You can't fold a prime number... but if you squeeze it 's always on the 1/2"; 00:46, TR
l.560: "yep down to its fiber". Session, TR l.167: "Squeezed primes (local factors on ½) don't own the global zeros; fibers
proved (GraphRH), gluing (adelic lift) not done."
- Points at: local RH at every prime (roots of `1 − a p^{−s} + p^{1−2s}` on `|p^{½−s}| = 1`) and the missing gluing.
- Status: **TOUCHED** — the local facts are proved (R24; `GraphRH`, `heckePoly_ne_zero`); `BowenLanford.not_tower_of_periodic`
  NEG for products of one-prime determinants; gluing untested (HARD_LOOK's missing link).
- Bears on: R24, R25; OI-fwd.

**H18.** Session, LP l.2185–2187: "The honest risk: the near-band negativity of the archimedean kernel (… `k(τ) < 0` on
`(0, τ₀)`, `τ₀ = 6.2898`) must come out as the ghost's contribution in the Gram picture, and nothing yet says it does."
- Points at: identifying the arch kernel's near band with the ghost.
- Status: **TOUCHED** — `joint_weil` NEG (the pole is nearly orthogonal to the η near-band deficit); `pentagonal_rows` NEG.
- Bears on: R18, R32.

**H19.** Tom 10-21 00:51, TR l.563: "what problem are you looking for .. would induction solve it with Lee-Yang proof".
- Points at: Lee–Yang induction over primes.
- Status: **TOUCHED** NEG — `LeeYangPrimes` (finite stages = partial Euler products, Deep RH; the collided pairs are levels
  failing Lee–Yang, TR l.168); `forward_zeros` (Lee–Yang fails for every row: coefficients on n ≡ 1 mod 6).
- Bears on: R24.

**H20.** Tom 10-24 ~19:00, LP l.2277: "so what do we do about the archimedean side.. and are you sure the photon is negative..
so what does that mean".
- Points at: the photon's sign as the pole's sign (Pontryagin: one slot, taken by the pole); a map carrying the archimedean
  term between the two Π₁ spaces.
- Status: **TOUCHED** — sign proved (`WilsonPencil`, R17); the map: `pontryagin_index` F NEG, `gram_dual` NEG, `hecke_generator` NEG.
- Bears on: R17, R18, R23; #4.

### Pole, Ward, Grassmann

**H21.** Tom 10-24 late, LP l.1311: "we had the pole stuff done already"; 10-20 18:14 [73ff], TR l.458: "what is the proof is
telling us is staring at in the face now.. chapter 9 we have the pole calcelaiton".
- Points at: the pole handled by `PaymentPhoton.paid_nonneg` / `PhotonRenorm` (the photon pole becomes a zero); the ch9 pole
  cancellation.
- Status: **TOUCHED** — identities proved (`PhotonRenorm`, `E_eq_photon_div_ward`); `PoleCheck` (FIX: `RenormalizedTower` empty,
  repaired with `Rreg`); for pole-free targets "No theorem covers M₀ = 0 windows" (archimedean cluster, NEG). The ch9
  cancellation's link to the Ward identity untested (H22).
- Bears on: R4, R16, R27; #2.

**H22.** Session, LP §7.5 l.~1145: "**Hint:** Ward centering on the Brandt tower and the Grassmann counterterm are the same
subtraction; the identity is not written down. It would be the first identity joining bits 1 and 5." Promoted at LP l.1242–1243
to "the concrete next design question, not a hint"; §0.4 #2: "the same subtraction in three coats, identity not yet written".
- Points at: an exact identity of Dirichlet series on the photon line between `PhotonWardCentering`, `WardGrassmann`'s
  `exp(li(P^{1−s}))` and `PhotonRenorm`.
- Status: **TOUCHED** NEG (was UNTESTED; the line below, added by the ward_identity packaging; this Counts fix moves it).
- Bears on: #2; R4, R16, R27; the only link between the forward objects and the one inverse object.
- Status (added 2026-10-26): run 2026-10-26, NEG, receipt `compute/receipts/2026-10-26_ward_identity/` (the three operations differ, local factors 0 / 1 − X / 1; the exact identity found is 1 − p^{1−s} = −(s−1)∂ₛK_{log p}(s); §8 entries of that date).

**H23.** Session 10-22 12:27 [73ff], TR l.182: "(1 − p^{1−s}) belongs to ζ(s−1), not ζ itself; the Ward step is the mass shift
μ = −3 from det M = −¼ to det M = 2 (explains `E_ne_zero` at 2)" (Wilson kernel = the Hecke pencil at 2, `1 − λz + 2z²`,
`λ = 3 + μ`; the photon gives `det M₃ = −¼`).
- Points at: the concrete per-prime form of H22: the Ward subtraction as a mass shift in the pencil.
- Status: **UNTESTED** (transcript only; TR l.758 lists it as never written to a file).
- Bears on: #2; R17, R27.

**H24.** Tom 10-20 13:22 [73ff], TR l.396: "you didn't remove the einstinena".
- Points at: removing the Eisenstein (photon) line from OpenAI's Gram.
- Status: **TOUCHED** — `GramPhotonSplit.low_exponent_of_split` (COND: b/12 removed if photon fraction `Z^{−κ}`, κ ≥ b/6);
  41500/48000 conditional on `photon_time_split`; `LowPhotonRowSpan.photon_split_trivial` (NEG as stated).
- Bears on: R16.

**H25.** Tom 10-20 10:13 [e2f0], TR l.336: "we have so much work from the photon line and how it produces"; 12:43, TR l.383:
"did you check the work around my photon line? buddy? or just say huh durr it mathces.."; 02:11, TR l.308: "we have that and
the photon line and stuff you don't serach well".
- Points at: the photon line producing ζ (`ζ(s)ζ(s−1)` on the Eisenstein line; the photon tower to `L(η₀) = ζ·L(χ₋₃)`).
- Status: **TOUCHED** — the photon tower is built (§7.12.16); every tower input is RH-strength (HARD_LOOK).
- Bears on: R16, R30; PreTower.

**H26.** W1 (2026-09-02, §1): "can the crystal's OWN Eisenstein/continuous-spectrum data (which the cuspidal witness of
231/252/254/266 explicitly discards — the 'photon' eigenvector, subtracted as `e²`) supply the missing pole/arch piece
instead?"; Design C: "is `e` a crystal discretization of the pole moment `M₀(g)`?" (predicted refuted, P-W1e).
- Points at: the photon/Eisenstein data as the carrier of the pole and archimedean term.
- Status: **TOUCHED** — W1 Design A run (receipt 277: the scattering channel's correction is its own conductor divergence;
  `ScatteringChannel.delta_residual_le` proved); `hecke_generator` (C) NEG (photon ≈ 500× too light to be the pole).
- Bears on: R7, R16–R18.

**H27.** Tom 10-22 13:19 [73ff], TR l.596: "the grassmann peice solves it"; 13:20, TR l.597: "you're not looking to where it
should fit"; 10:35, TR l.591: "can you serach the thesis to find the grassmanian structure and solution here and see if it
applies".
- Points at: the Grassmann (fermionic) determinant `det(I − uB)·Σ h_k u^k = 1` as the inverse object, and a place it fits.
- Status: **TOUCHED** — `WardGrassmann` (COND: `WardConvergence` RH-equivalent); Grassmann cluster (NEG: every transfer to the
  strip is an axiom or a named Prop); `Corner` (Plücker relations exclude nothing). The fit point named in the record is the
  Ward identity (H22), untested.
- Status (added 2026-11-14): a second fit point, in Lean (intake `plans_2026-11-14/sections/SectionsGrassmann.lean`): the
  determinant over the primes is the inverse of the Poisson-sum map whose image is the sections (`RH.Sections.grass_periodized_eq`,
  `grass_periodizedReg`, `hasMellin_grass_sub_xi`, `euler_error_le`); the sections door's distance is the distance of `ζ·∏(1 − p^{−s})`
  from 1. RH-strength; H22 was run on 2026-10-26 (NEG, see H22), so the line above is superseded on that point.
  Run `2026-11-14_ward_sections` (POS, reach SHORT): in the door's norm the Ward-corrected product converges like `P^{1−2σ}/log² P`; the
  door's certificate reaches height 6.74 at `P = 10⁶`, about one unit per decade of `P`.
- Status (added 2026-11-14, later): at every level the sealed certificate kernel `Ex` is the determinant's logarithmic derivative on the
  critical line (`RH.Sections.Ex_eq_archKernel_sub_logDeriv`, intake `SectionsLevel.lean`; Tom: "you need someone to get you to all
  levels.. here it is"); a level's certificate is a completion of that kernel by frequencies beyond `log x`. No rule for the completion.
- Bears on: #2; R25, R27.

**H28.** Tom 10-20 12:44 [e2f0], TR l.384: "and the grassmanian show the action on the saddle".
- Points at: the ch10 Berezin integral `e^{Γ₀(z)} = z^{122} e^{−z} det(zI − B)` and its saddle (`z* = 137.035999084`, Gaussian
  saddle vs exact integral 6e−4, TR l.74).
- Status: **UNTESTED** (read once in transcript; no computation on the levels).
- Bears on: R25.

**H29.** Tom 10-22 12:30 [73ff], TR l.594 (after `WilsonPencil`, "does that solve things"): "Yes — I'll point you to where it
carries across primes."
- Points at: a way the one-prime pencil carries across primes, which Tom said he would show.
- Status: **UNTESTED** — never recorded in any file or transcript line after it; the record says the pencil is local
  (`BowenLanford`, L6 sweep). Ask Tom.
- Bears on: R17, R24, R25; KappaOne (the Sylvester embedding needs vectors common to all primes, LP l.3015–3016).

**H30.** Session 10-22 14:37–14:44, TR l.187 / l.760: "Convergence (photon levels) and zero-freeness (inverse Ward products)
hold in two different families. The mollified family Φ_k·W_k was started and then stopped". With Tom 14:37, TR l.604: "they come
together and proof it collectively with convergence jackass".
- Points at: the product of the forward levels and the inverse Ward products as one family carrying both properties.
- Status: **UNTESTED** (stopped at Tom's interrupt before any number).
- Bears on: #2; R4, R13, R27.

### The dual side and the archimedean place

**H31.** Tom 10-24 ~20:45, LP l.2369: "you sure … it not a mistake … the 1/L L work in OpenAI showed the identity"; ~21:00, LP
l.2404: the identity is explicit "with the L and the 1/L(n)".
- Points at: `PhotonLevelSignal.norm_F_sub_R_le` (the dual side is the target L at the reflected argument times the conductor
  power `∝ q^{1−s}`), `Window.inverse_window` (1/L(η)'s coefficients exactly on the window), `PhotonRenorm` (subtracts the dual).
- Status: **TOUCHED** — superseded the `weight_aspect` verdict (FIX, LP l.2369ff); `level_explicit` (TEST); `DualConductor`
  (proved); `dual_remainder` NEG — but on the η row, where `1 + R(2−s)` "is not a known L-function" (LP l.2459). The photon
  (symmetric) level, where the dual *is* a known L-function, has never had its window form computed.
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): `inverse_window` passes to the root-number sectors (μ⁺ = μ⁻ = μ_L for n ≤ N, first difference at n = N + 1), but beyond the window the sectors' own zeros on Re s = 1 enter and neither sector's squeezed signal is 1/L(η)'s (see H7).
- Bears on: R3, R4, R6, R11–R13; R6-gap.

**H32.** Tom 10-24 ~21:05, LP l.2414: "we've done this work before in Sage" (thesis 70, 12, 247, 198, 211, 277, 371; Bridge
`photon_renorm(.signal)`, `afe_test/afe_zeros`, `photon_xi_count/local`).
- Points at: existing instruments to reuse first.
- Status: **TOUCHED** (partial) — `level_explicit` was redirected to them. Not reused since: `247_finite_explicit_formula`
  (spectral side = integer closed-geodesic counts, `N₇ = 144`; "the POINTWISE upgrade = RH") and `371_weilform_zero_side_vs_prime_side`.
- Bears on: R2, R7, R43, R44.

**H33.** Tom 10-20 14:39 [73ff], TR l.428: "the twisted vector is the throat"; with bit 4's addition (LP l.906–912): "the dual is
also the carrier of the archimedean place".
- Points at: the twisted CM vector `P_η` (and its Fricke dual) as carrying the throat — the archimedean factor
  (`⟨ξ|U_x|ξ⟩ = 1/√cosh x`; Jacobi `b_n = √(n(n − ½))`).
- Status: **TOUCHED** (partial) — `level_explicit` (the dual carries the conductor exactly; the Γ pair differs by `(1 − s)`);
  `gram_dual` (NEG: the Fricke-dual orbit does not reproduce `Arch_108`, distance 0.98–1.00). The literal comparison (the twisted
  vector's Fricke data against the throat measure or its Jacobi matrix) was never made.
- Status (added 2026-10-26, `fricke_parity`, receipt `compute/receipts/2026-10-26_fricke_parity/`): the twisted vector's Fricke data, as the dual component of the full-range lit Gram (Brandt columns to K = N₀N, which `gram_dual` could not reach), in each Fricke sector, help the random row as much as the η row (distance lowered by up to 0.32 at 5003 and 0.14 at 20021 for both), so no sign that they carry the window form's archimedean term; the dual's conductor content is the W-weighted trace D = s⁺ − s⁻, not a sector. Still partial: the literal comparison with the throat measure or its Jacobi matrix was not made.
- Bears on: R1, R6, R28, R29; R6-gap.

**H34.** Tom 10-20 09:33 [e2f0], TR l.325: "what about the kerr involution archemidiaen place or anything else we have in
rhclose what do we need the magic/wicki function"; 10-21 01:09, TR l.570: "Like the Archimedean, the Kerry thought is that not
wired to the signal?"; 10-24 10:29, TR l.718: "yeah a lot of this should come together the archemidian"; 10-24 late, LP l.1006:
"and the archimedean to supply that".
- Points at: the archimedean place (an involution Tom calls Kerr, the throat, the Wick function) wired into the signal / level.
- Status: **TOUCHED** — `ArchimedeanJoin` (proved: Weil weight = Riemann–Siegel phase velocity); `weight_aspect` (NEG for the
  family sum); W1 obstruction; dual-as-carrier correction (H31). The "Kerr involution" is not identified anywhere in this repo.
- Status (added 2026-10-26, `gross_waldspurger`, receipt `compute/receipts/2026-10-26_gross_waldspurger/`; Tom's "anything in the involution or sheet swap"): of the involutions acting on the η level's data, W (Fricke / Atkin–Lehner, Frobenius on the CM points), s ↔ 2 − s and η ↔ η̄ are one involution (W x_η = ζ₃·x̄_η; Λ(2 − s; x, y) = Λ(s; x, Wy) because each L(f, s) has sign equal to its W eigenvalue; W leaves every weight unchanged; the sector functional equations were not re-measured, sector_split measured them), and the only other one that moves a weight is the golden twist Frob₂|ℚ(√5) (H58, H59). No "Kerr involution" appears among them; the entry stays as written.
- Bears on: R28, R29; R6-gap.

**H35.** W1 (§2, "Bonus structural finding"): "The ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel;
the Fricke-ODD (Atkin–Lehner −1) channel is asymptotically NEGLIGIBLE." With LP §7.12.15 l.3010–3014: "the fermionic sector is
ghost-free: `W u = −u ⇒ ip(𝟙, u) = 0 ⇒ pen(u, u) ≥ 0` … gives `OddSectorPositive`-on-windows from the named `FrickeParityGram`
recipe (untested)"; and Tom 10-25 ~01:10, LP l.2990–2991: "or is the Möbius work I did giving you this more mechanistically"
(the Möbius fermion is `U_p = W`).
- Points at: a Fricke-parity split in which the even sector carries the ghost and the whole conductor term, and the odd sector
  carries neither.
- Status: **TOUCHED** NEG (was UNTESTED; run 2026-10-26, see the fricke_parity line below) — `ScatteringChannel` proves W1's channel bounds for the Eisenstein scattering channels only;
  `pen_frickeOdd_nonneg` proved; `FrickeParityGram` defined in Lean, "Whether the recipe holds at 5003/20021 is a numerical
  question … it has not been run" (LP l.1833–1834); `hecke_generator` D measured only `[A, W]`.
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): the W-split itself was run on the η row, with the correct W at all five levels (20021, 50021 validated through the sectors' functional-equation signs): the photon weight ⟨𝟙, x_η⟩ is 0, the two sectors carry equal Gross mass (3 / 3) and the same conductor-p zero count (44 / 43, 55 / 55, 65 / 65, 74 / 74, 80 / 80 on Re s = 1; a measurement of the zeros, not of the explicit-formula conductor term). The convention: W = B(p) has eigenvalue +ε_f on a newform (a_p = −w_p), so the Fricke-odd sector W = −1 is the ε = −1 sector, whose Atkin–Lehner eigenvalue w_p is +1; "Atkin–Lehner −1" in W1's sentence is the W = −1 sector in this sense. **Untested:** the `FrickeParityGram` recipe, the odd-sector window form, and whether the conductor term of the level's explicit formula lives in the W-even part (C3 (a), (b)).
- Status (added 2026-10-26, `fricke_parity`, receipt `compute/receipts/2026-10-26_fricke_parity/`, branch `exp/fricke-parity`; C3): **NEG on all three claims.** (i) The conductor term is in both Fricke sectors equally and the −log N₀ is in the difference: S = s⁺ + s⁻ and D = s⁺ − s⁻ exactly (1e−13, p = 1013, 5003, 20021), s⁺ = s⁻ below N₀, each sector function Λ^± = Λ_S ± Λ_D self-dual with conductor p and the conductor-p zero count (28 / 28 against 28.4 for p and 16.2 for 108 at 5003, T = 20); D = ⟨e, S(n)We⟩ is the W-weighted trace and carries exactly −log(p/108): W1's "difference channel negligible" does not carry to the η row. (ii) The ghost: forced and already in Lean for the module (pencil on W = −1: (2,0,0), (36,0,0), (194,0,0); on W = +1 one negative direction) and for Q_ζ, Q_Z₀ (odd sine span: none; even: one, aligned with cosh(w/2)); but P_η is photon-free, so both Fricke sectors of the η orbit are positive semidefinite and Q_η is positive definite on both spans. (iii) `FrickeParityGram` is false at 1013, 5003, 20021 for every Fricke-odd row, c > 0 and coefficient map: Q_η on the odd window span has rank 15 against M ≤ 8; free-coefficient floor 0.62 / 0.74 (5003, ℓ = 2 / 3) and 0.38 / 0.61 (20021); fixed maps 0.55–0.84, at the random-row and swapped-parity level, never best for the hint's pairing. Nothing of H35 itself remains untested; the object to carry forward is D as a statement about the twisted trace (`F_eq_conductor_form`). LIVE_PROOF §8 2026-10-26.
- Bears on: #4; R1, R7, R17; KappaOne; `OddSectorPositive`.

**H36.** W1 §1: "what a crystal-tower proof of `GroundStateBound` needs is a sequence `Q_N ≥ 0` converging to
`energy(x,g) − κ(x)‖g‖²` as a WHOLE"; "the archimedean+pole piece of W is already closed, term-by-term, in Lean, without any
Brandt tower"; §2 verdict: "The archimedean place cannot be reached by varying the crystal's LEVEL p; it requires varying
something else in the family (the record's own 'weight aspect' naming)".
- Points at: a witness family varying a second parameter (weight), converging as a whole.
- Status: **TOUCHED** — `weight_aspect` NEG at fixed p (family sum; arch108 is the k = 1 kernel, outside the pencil); partly
  superseded by the dual-carrier correction (H31). The joint limit is H37.
- Bears on: #5; R21, R22.

**H37.** Session, LP §0.4 #5 (l.139–143): "the thesis's receipts 220/221 put the first appearance of the pole and the
archimedean term in the joint limit over level and weight … the joint limit was never set against the dual-side conductor
result (`F_eq_conductor_form`). Test: reading 220/221 first".
- Points at: the (p, k) joint limit as where the archimedean term enters.
- Status: **UNTESTED** (220/221 not read in this record).
- Bears on: #5; R6, R21.

**H38.** W1 Design B: "for `x < 4` … every witness in this family is IDENTICALLY ZERO, for every p, unconditionally" while
`W_x(g) = P(g, L) = 2M₀(g)² + arch(g) ≠ 0`.
- Points at: a witness must carry the pole + arch at small windows; the level's comb is empty there.
- Status: **TOUCHED** (W1, theorem-grade obstruction for the cuspidal witness family).
- Bears on: R28; KappaOne at small N.

**H39.** Session, LP §7.12.10 (i), l.2304–2312: the level's archimedean place is "right in shape (Γ) and wrong in size
(conductor)"; "the extra zeros must sit above the front on the level's own line `Re s = 1`".
- Points at: where the conductor-excess zeros live.
- Status: **SUPERSEDED** — `dual_remainder` FIX (LP §8 10-25): for the η row the extra zeros are 34 far-left zeros with Re s in
  [−18.2, −3.3] below Im 3500, not on Re s = 1 (the trivial row's are on Re s = 1).
- Bears on: R5, R6.

**H40.** Session, LP §7.12.10 (ii), l.2312–2320: the pencil polynomial is the generating function of the Eichler–Selberg
elliptic weights; "its photon direction is the identity (volume) term, and the elliptic terms are Tom's CM points (Hurwitz class
numbers; cf. receipt 203 and `ClassNumberComb`)".
- Points at: CM points as the elliptic terms of the trace formula, read through the pencil.
- Status: **TOUCHED** (partial) — the generating-function identity verified (`weight_aspect` (1), k ≤ 60, 240/240); the CM-point
  reading of the elliptic terms untested.
- Bears on: R21; #5.

**H41.** Session, LP §7.2 bit 12, l.1004–1006: what the determinant needs, "in the thesis's words (Ch13 l.89): (i) the product
over all finite places, (ii) the ramified place, (iii) `Γ_ℂ(s)`, (iv) the continuation and functional equation 'which is where
the global zeros live'".
- Points at: the four missing pieces of the per-prime determinant route.
- Status: **UNTESTED** (no brief addresses (ii)–(iv); the receipt-193 Hasse–Weil product is unsaved and diverged).
- Bears on: R25; R28.

### Positivity structures

**H42.** Session, LP §7.5 Potentials l.1156–1163 and §0.4 #3: Gross–Waldspurger — `w_f = |⟪P_η, f⟫|²/‖f‖²` are central values,
nonnegative, one root number; "measured exactly on 2026-10-18 … Gross's vector `e_D` has zero component on every root-number −1
orbit"; "This makes `𝒮_p(s) = Σ_f w_f L(f, s)` a positive combination with a common Γ-factor and sign"; §0.4 #3: "the
Davenport–Heilbronn shape that the collided pairs show".
- Points at: positivity arguments on the level's own `𝒮_p`; the DH mechanism of a positive combination.
- Status: **TOUCHED** (partial) — `weight_aspect` (2) saw `P_η` spread over all weight-2 eigenforms, `Σ w_f = 6`. The 10-18
  measurement has no receipt (`cm_touch.sage` exists nowhere); the central-value identity, the root-number −1 vanishing and any
  positivity argument on `𝒮_p` are untested.
- Status (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`): the 10-18 measurement now has a receipt at 167 and 1013 (exact) and 5003 (float64): Gross's vector e_D has weight exactly 0 on every W = −1 (ε = −1) form (3.4e−24 at 5003), w_f ≥ 0, Σ w_f = 6. But the η row's own mass is 3 / 3 over the two root numbers, so "a common sign" holds for e_D and not for the η row (FIX, LIVE_PROOF §8 2026-10-26), and the Davenport–Heilbronn reading is **NEG up to t = 40** for the one-root-number sectors (44 sectors, every zero on its own line). Still untested at this run: w_f = c_p·L(f ⊗ θ_η, 1)/⟨f, f⟩ and the 10-18 range at p = 197 (both since answered: see the `gross_waldspurger` line below), any positivity argument on 𝒮_p.
- Status (added 2026-10-26, `gross_waldspurger`, receipt `compute/receipts/2026-10-26_gross_waldspurger/`; C5): **the Gross–Waldspurger identity is now tested and the ε = −1 vanishing is refuted for the η row.** w_f(P_η) = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) for every eigenform at 167 (14 embeddings, spread 1.6e−7) and 197 (16, 1.3e−5; 3.9e−8 without the one form with w = 7e−5), L(f ⊗ ρ_η, s) of degree 4, conductor 108²p², with root number +1 for every f (every L-function passes `lfuncheckfeq` at −17 or below), so no weight vanishes: 167 golden pair 2.1708, 0.8292; 197 197a 3/5, the quintic 0.109, 0.202, 0.150, 1.545, 0.395; 5003 the degree-194 W = −1 orbit has mass 3. The vanishing of the 10-18 measurement belongs to the trivial class-group character (D = −3, Gross: w_f(x₁) = (3π√108/p)·L(f,1)L(f ⊗ χ₋₃,1)/L(Sym²f,2), 0 exactly on every ε = −1 form; reproduced with a receipt at 167 and 197, constants in the predicted ratio 2/3). The DH reading at the 5003 strip zeros is NEG: the top three terms of Σ_f w_f L(f, ρ) carry 0.067–0.084 of Σ|t_f| (threshold 0.5), 43–44 terms to reach half, the same as 20 random strip points. Positivity: w_f ≥ 0 was already a theorem; moving the weights to L-values gives no new sign. Still untested: the ratio at 5003 (417 forms, out of reach as registered), any positivity argument on `𝒮_p`; the moment reading of the identity is H78.
- Bears on: #3; R10; OI-fwd.

**H43.** Session, LP §7.5 Correction l.1255–1258: "a statement positivity can address: Pólya's criterion / the Laguerre–Pólya
class for the Mellin transform of `θ_S^c`, the Lee–Yang sectors … applied to the level's own partition function, the Krein
structure of the Fricke pair `(S, D)`."
- Status: **TOUCHED** — `forward_zeros` (θ_S^c > 0, log-concave; Lee–Yang fails); `hb_region` (HB is data, a restatement).
- Bears on: R33, R34; OI-fwd.

**H44.** Session, LP Potentials l.1164–1169: the spectral large sieve over the Brandt eigenbasis "may be the missing (iii)".
- Status: **TOUCHED** NEG — `brandt_rows` (normalised constant ~ `K^{0.54}`), `brandt_lp` (θ = 1 under DI; dimension wall).
- Bears on: R35.

**H45.** Session, LP Potentials l.1170–1172: convexity/subconvexity in the level, "the one estimate that already beats the
trivial bound on a forward level object by a power".
- Status: **UNTESTED**.
- Bears on: OI-fwd; R14.

**H46.** Session, LP Potentials l.1173–1177: complex time — "a probe whose low bound is taken after the time integral sees only
the exceptional kernel's top few directions".
- Status: **TOUCHED** — `kernel_time_decay.py` (≤ 1.6 % outside top 5); (A1) proved, (A2) numerics only; `photon_time_split`
  unprovable as stated (`LowPhotonRowSpan`).
- Bears on: R13.

**H47.** Session, LP Potentials l.1178–1182: the collective over dilations — "a positivity statement on the connected levels over
`j` would be the thesis's 'levels collectively' RH". Tom 10-22 22:30, TR l.624: "born and perfect squares its there.. and it will
force".
- Status: **TOUCHED** NEG — `C_j` changes sign in j; a Born square forces ≥ 0, never > 0 (TR l.195); the DH-type
  `PhotonCollective` test (`θ_{x²+5y²} + c·θ_{2x²+2xy+3y²}`, 10-22 22:30) was not run (dh_control used the same two thetas on the
  window instrument, not on the collective).
- Bears on: R13; OI-fwd.

**H48.** Tom 10-24 ~19:30, LP l.2496: "and the grassmannian and amplituhedron is not giving you the hint"; session hint LP
l.2529–2531: "the Grassmannian positivity that decides real-rootedness is the full minor hierarchy of the Pólya kernel in the log
variable, and the finite level's departure from it can be located at a definite order and scale."
- Status: **TOUCHED** — `total_positivity` (FIX: PF∞ framing wrong; the Toeplitz/Jensen hierarchy is consistent for Ξ, Λ_η, both
  rows; "taken and not decisive"). Note: the η rows' PF₄ failure sits at the window scale `½ log N`, not the front.
- Bears on: R33, R39.

**H49.** Session, LP §7.12.11 (ii), l.2505–2510: "the three structural sources of real-rootedness (Tom, 2026-09-04: 'you could
use E8')": coupling positivity, the heat semigroup, symmetry (charpoly of a real symmetric / quasi-Hermitian matrix,
`B₂(167)` real spectrum proved); caveat "what symmetry does not supply is the convergence … H-283".
- Status: **UNTESTED** in this record.
- Bears on: R39.

**H50.** Session 10-21 00:33 [73ff], TR l.165: "Interlacing test between consecutive levels (Hermite–Kakeya–Obreschkoff,
Marcus–Spielman–Srivastava) proposed."
- Points at: interlacing of the zero sets of levels p < p′ as the transported per-level property.
- Status: **UNTESTED** (proposed, not run).
- Bears on: R14, R15; OI-fwd.

### Krein, Turok, the generator

**H51.** Tom 10-25 ~01:10, LP l.2990–2992: "that's the exact same as Turok's work, Krein and the ghost space, Born rule or Ward
identity; or is the Möbius work I did giving you this more mechanistically"; "or I thought some of this work was already done".
With the thesis's `5_cover_email.md`: "Ward identity, the Born rule, the Krein space, and the gravitational entropy — five
readings of one identity" (LP l.2996).
- Points at: one identity read five ways; the thesis Π₇ (Hecke-eigenvalue sign) vs the pencil Π₁ (photon only).
- Status: **TOUCHED** — §0.4 #4 answered by `hecke_generator` (NEG: W neither commutes nor anticommutes with the fitted
  generator); `LocalWeil` parity theorem proved. The "one identity" itself was never written as a test.
- Status (added 2026-11-17, `ghost_parity`, intake `plans_2026-11-17/ghost_parity/GhostHost.lean`, `RH.GhostParity`, no `sorry`, standard axioms; Tom: "can we apply weak ghost symmetry to the weil form", "try building the host where the reflection is manifest"): NEG for transferring Bateman–Turok's hidden ghost parity (arXiv:2607.00096) to the Weil form. On the sealed explicit formula the ghost parity is reflection in the critical line: the zero-side host (`ZeroHost`: Krein form `Σ m u conj(u∘σ)`, κ = the permutation `ρ ↦ 1 − ρ̄`, generator κ-self-adjoint, non-real eigenvectors null) has a window's ghost part `i·sinhPart` at the off-line zeros, of Krein square `−Σ m sinhPart²`, not null. The prime-side host (Schwartz space, κ = `𝓕`, `theta_fourier`: Poisson carries `𝓕` to `w ↦ −w`) puts the windows in its κ-even part and supplies only null vectors with every zero-side coordinate 0 (the Sections route's Mellin vanishing), which cannot absorb a ghost. Weak ghost symmetry of a window is `W(g) ≥ 0` itself (`scratch/WeakGhost.lean`, `weakGhost_iff`).
- Bears on: #4, #2; R17.

**H52.** Tom 2026-09-05, LP l.1769: "I had hand delivered an operator that works" (`RHClose/BrandtUnitary.lean`,
`U(t) = e^{−iS₂t}`, `H = 3I − B₂`); 10-24 ~22:45, LP l.1763: "look for a v".
- Status: **TOUCHED** NEG — `KreinLanger` (proved), `find_v` stopped before any fit, `hecke_generator` (the window kernel's
  generator is not in the Hecke algebra in any form tried).
- Bears on: R23; KappaOne.

**H53.** Tom 10-24 ~22:30, LP l.1738: "shove it into our gaps and see".
- Status: **TOUCHED** — `PencilGaps` (the diagonal Gram hypothesis is equivalent to its conclusion; Sylvester: "X is a pencil
  Gram" ⟺ κ(X) ≤ 1); the one untested recipe `FrickeParityGram` is H35.
- Status (added 2026-10-26, `fricke_parity`, receipt `compute/receipts/2026-10-26_fricke_parity/`): the one untested recipe was evaluated: `FrickeParityGram` is false at p = 1013, 5003, 20021 for every Fricke-odd row, every c > 0 and every coefficient map (rank of Q_η on the odd window span 15 against M ≤ 8); `oddSectorPositive_windows_of_frickeParityGram` is true and vacuous there. `PencilGaps` stands.
- Bears on: R17, R23.

### Golden, E₈, quasicrystal, the 6

**H54.** Session, LP §7.5 Hints l.1184–1186, §0.4 #6: "OpenAI's sextic gain `1/6` is the pole of `L(η₀, 6z)`; the motive is
`L(3.7.b.a, 6s)` with critical line `7/12`; `6` is the unit group of ℤ[ω] and the mass `Σ_f w_f = 6` … Whether one object
explains all three is untested."
- Status: **UNTESTED**.
- Bears on: #6; R16, R10.

**H55.** Tom 10-20 13:24 [73ff], TR l.397: "we think the 12 and 240 all of that comes from e8"; 13:22, TR l.395: "you're not
seeing the phi and eurliers idenity and the base 240 of e8 everywehre"; 10-21 00:34, TR l.553: "well its based on e8". Session,
LP bit 11 l.977–985: "the icosian ring is the E₈ photon … A hint, not a probe … Sage first step if pursued: Brandt matrices of
the level-(167) Eichler order in `(−1,−1)_{ℚ(√5)}` … whether its cusp eigenvalues at (2) are the predicted `−a − 3`".
- Status: **TOUCHED** (partial) — `Constant232` (OpenAI's 12 and 240 are bookkeeping, NEG); `pentagonal_rows` (b) (the icosian
  photon line worsens the η deficit, NEG). The level-(167) Brandt module over ℚ(√5) — "the object nobody has built" — untested.
- Bears on: R16; #6.

**H56.** Tom 10-20 12:57 [73ff], TR l.387: "the diagnonal and golden primes phi 1/phi"; 13:17, TR l.392: "it will have phases of
pi where we can actually get e as well and phi"; session LP l.1191–1193: golden levels carry `det = e^{iπ}` at q = 2 and q = P,
"If the quasicrystal sequence has a place in the probe it is in the choice of levels"; Tom 10-24, LP l.2355: "golden primes will
land on exactly the window, the others won't".
- Status: **TOUCHED** NEG — `GoldenPhase` (det signs look random; phase totals do not match Fricke-odd levels); `weight_aspect`
  (golden primes no better than controls, one smooth curve in log p).
- Bears on: R37.

**H57.** Tom 10-24 late, LP l.1009: "you're missing the quasicrystal pentagonal"; Tom's cascade, LP l.1056–1057: triangles(3) →
hexagons(6) → golden spiral(5, φ), "the golden pair … carries the matter and the root number −1"; session working hypothesis LP
l.1036–1041: the quasicrystal is the cut-and-project structure of the level (Brandt Hom lattice as superspace, CM order as
slice, Deuring window as acceptance window, Fricke dual as perpendicular side; Dyson's zeros-as-quasicrystal).
- Status: **TOUCHED** — pentagonal step in OpenAI's probe NEG (10-20, `FifthFrequency`, `FieldWall`); pentagonal rows in the
  joint Weil form NEG (10-24); the cut-and-project hypothesis is "not in the thesis" and was never tested.
- Status (added 2026-10-26, `gross_waldspurger`, receipt `compute/receipts/2026-10-26_gross_waldspurger/`): "the golden pair … carries the matter and the root number −1": at 167 the golden pair is the whole W = −1 cusp space and carries mass 3 of the η row's 6 (the other 3 on the degree-12 orbit); its a₂ are the ζ₅ periods {1/φ, −φ}, swapped by Frob₂ (ζ ↦ ζ², √5 ↦ −√5), which maps the weights (3/2)(1 ± 1/√5) to each other exactly (w_{σf} = σ(w_f), I6); the pair is not W = −1's only possible carrier at other levels (197, 5003: no ℚ(√5) orbit). Nothing of the cut-and-project hypothesis was tested.
- Bears on: R40, R36; R10, R1.

**H58.** Tom's "the golden pair … carries the matter and the root number −1" (LP l.1057) set against the 10-18 Gross measurement
(LP l.1158–1160): "Gross's vector `e_D` has zero component on every root-number −1 orbit (the golden pair at 167, the electron line
and the quintic at 197)".
- Points at: the CM vector is blind exactly to Tom's "matter" sector; the photon/CM side and the root-number −1 side are
  complementary.
- Status: **TOUCHED** (was UNTESTED; run 2026-10-26 `gross_waldspurger`, the last Status line below; a juxtaposition the record never made; the 10-18 measurement had no receipt).
- Observation (added 2026-10-26, `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`; untested): at 167 the η vector puts exactly half its mass on the golden pair (the ε = −1 sector, W = −1), with weights (3/2)(1 ± 1/√5) = 2.1708, 0.8292, where Gross's e_D puts 0 (exact). Nothing was done with it; the status stays UNTESTED.
- Status (added 2026-10-26, `gross_waldspurger`, receipt `compute/receipts/2026-10-26_gross_waldspurger/`; C5 and Tom's "the phi golden twist the other non golder should be there"): the two sentences are about two different objects. Gross's vector e_D on the trivial class-group character (the j = 0 cell, D = −3, w_f ∝ L(f,1)L(f ⊗ χ₋₃,1)) is blind to ε = −1 (exact at 167 and 197); the η row (the cubic ring class character of ℤ[6ω], w_f ∝ L(f ⊗ ρ_η, 1)) is not: it puts exactly half its mass, 3 of 6, on the W = −1 forms, because tr ρ(Frob_p) = 0 (I1). At 167 that half is the golden pair, (3/2)(1 ± 1/√5) = 2.1708, 0.8292, only because the W = −1 cusp space there is the golden orbit (a dimension accident); at 197 it is 197a (3/5) and the quintic (12/5), at 5003 one orbit of degree 194. The golden twist is Frob₂ restricted to ℚ(√5): Galois conjugation on the golden orbit (a₂ = 1/φ ↔ −φ are the ζ₅ Gauss periods), w ↦ 3 − w (w = (3/5)(2 − a₂)), ratio φ², exact; it commutes with W and is not the time mirror (W = −1 on both golden forms). There is no non-golden partner: the W = +1 half is the degree-12 orbit at 167 (no quadratic subfield), the degree-10 orbit at 197, the degree-220 orbit and a mass-0 cubic at 5003; no orbit at 197 or 5003 has a ℚ(√5) factor in charpoly(T₂) (the subfields of the degree-194 / 220 fields at 5003 were not computed). The other half of the mass is placed by tr ρ(Frob_p) = 0, not by a golden or φ symmetry.
- Bears on: #3; R10, R37.

**H59.** Tom 10-20 01:12 [e2f0], TR l.299: "you're missing some thing from the wick rotation.. you've barely looked ait"; 01:27,
TR l.300: "didn't we have the seize rotation or moving". Session 10-20 23:43–23:45, TR l.153: "Wick rotation turns `LemmaA` into
lower-boundedness of the generator (Weil / Stability Lemma)".
- Status: **TOUCHED** — Wick = Frob₂ on ℚ(ζ₅) (TEST); the sheet prediction NEG (§4e; Coxeter/Elser–Sloane z = −1.15); "the Wick
  rotation is the engine of OpenAI's row count". Wick → lower-boundedness of the generator untested.
- Status (added 2026-10-26, `gross_waldspurger`, receipt `compute/receipts/2026-10-26_gross_waldspurger/`): Wick = Frob₂ on ℚ(ζ₅), restricted to ℚ(√5), acts on the 167 golden orbit as Galois conjugation (a₂ = 1/φ ↔ −φ, the ζ₅ periods) and on the η weights as w ↦ 3 − w (ratio φ²), exactly; it commutes with W, preserves each W sector and fixes the vector P_η. W is −1 on both golden forms, so the golden twist is not the Atkin–Lehner / time-mirror W: the thesis's "the time mirror IS the place swap" (`thesis_final/12_cosmology_gravity/sage/29_time_mirror_counts_and_the_energy_budget.sage` header l.6–9, H5 l.20–23) conflates a scalar (W = −1 on the pair) with a permutation (σ exchanging the pair) that act on the same 2-dimensional space at 167 only. The sheet prediction (§4e) and Wick → lower-boundedness are unchanged.
- Bears on: R36; KappaOne (lower-boundedness ↔ one negative square).

**H60.** Tom 10-20 10:04 [e2f0], TR l.333: "and can we stick rom the open ai.. its sqrt2, sqrt3 and sqr 5".
- Status: **TOUCHED** NEG — `FieldWall` (11/12 for ℚ(ζ₅), 143/144 combined; stale penalty, ordering survives).
- Bears on: R36.

### OpenAI-frame hints (most closed)

**H61.** Tom 10-24, LP l.835–837: "the bridge and thesis bit should be connected, all the bits together should be enough to prove
RH, but the structure, how they fit, I was hoping to emulate using the OpenAI".
- Status: **SUPERSEDED** — by Tom's correction LP l.1244–1251 ("The slot of §7.1 was OpenAI's way of making an inverse appear; the
  level does not need it"); the lift itself NEG (`brandt_lp`).
- Bears on: R35.

**H62.** Tom 10-24 ~20:20, LP l.2568–2570: "that still tells us where to look.. should we find the exact or pivot back to OpenAI's
framework and shrink the bound; we found useful work in the L and 1/L there; why not lift and shift that bridge". Session's
answer, LP l.2580: "the exact direction: weight 1, the kernel in `u = log t`, the minor hierarchy" (the CM theta `θ_η` of
conductor 108 itself).
- Status: **TOUCHED** — pivot NEG (`brandt_lp`); the weight-1 direction consistent, not decisive (`total_positivity`).
- Bears on: R33, R35.

**H63.** Tom 10-20 12:56 [73ff], TR l.386: "its the brandt which is a comilation of their gram".
- Status: **TOUCHED** NEG — the exceptional Gram block is not a photon Gram (10-23, indefinite kernel); a Brandt-compiled Gram's top
  eigenvalue is capped by the large sieve (TR l.84).
- Bears on: R16.

**H64.** Tom 10-20 01:02 [e2f0], TR l.298: "we have the row count in the brandt.. did n't you fill it you're doing a half ass job".
- Status: **TOUCHED** NEG — `brandt_lp` (the window forces `p ≥ x|D|`: dimension wall `(1 + s)/2`).
- Bears on: R35.

**H65.** Tom 10-20 14:29 [73ff], TR l.422: "no you're not seeing the shedding and the connection for hecke"; 14:38, TR l.426–427:
"the connection is there for th L function" / "weight 5 weight 7?" (with the 14:30 instruction: the Schur complement at the shed
cell gives the `1/L(η, s)` coefficients?).
- Status: **TOUCHED** NEG — `OMEGA_CELL_RESULTS` (L, not 1/L; weight-2 Euler factors; weight 1 unreachable from a definite algebra);
  the scalar inverse does give 1/L(η) on the window (`inverse_window`, proved).
- Bears on: R11, R12.

**H66.** Tom 10-20 00:19 [e2f0], TR l.287: "Test whether a twist of the Brandt/Eichler-Selberg family average can put 1/L(s, eta)
at s (not 4s) while keeping the square-only main term".
- Status: **TOUCHED** NEG — gap note §4c; `brandt_lp` (6): the operator inverse's factor is `ζ(2s−1)/ζ(4s−2)·E`.
- Bears on: R11.

**H67.** Session, LP §7.5 Hints l.1187–1190: "A probe built on `R` rather than `F` has its 'high bound' error already identified as
the dual term, with explicit `X^{2−2σ}` growth: a place where `β` could enter a high bound honestly."
- Status: **SUPERSEDED** — the inverse-probe route was shelved (DECISION 10-24; LP l.~1508 "kept for the record").
- Bears on: R4.

**H68.** Session, LP l.1239–1241: "The Brandt analogue would be a Möbius-weighted combination over a *second* family of rows (a dual
variable), not the character twists alone."
- Status: **SUPERSEDED** — by Tom's correction LP l.1244 ("O5 is reframed: not a Möbius-weighted dual variable, but the positivity
  structure of θ_S^c").
- Bears on: R11, R12.

**H69.** Tom 10-20 09:59 [e2f0], TR l.332: "casimir and levy? …"; session LP l.1194–1197: "OpenAI's `β ≤ θ` is a Casimir statement
about the whole Hecke family. Any probe gives a Casimir level; the thesis's Casimir machinery … was built for ½ only."
- Status: **TOUCHED** — `HalfFill.casimir_level_of_contract` (proved); Lévy not wired (a lower bound; `ArchDominatesComb`
  RH-equivalent); W1 §1: the open content is the single cross-term `κ(x)‖g‖² ≤ energy(x, g)` (`groundState_iff_rh`).
- Bears on: R38.

**H70.** Tom 10-20 21:41 [73ff], TR l.502: "okay same thing same mechanism same as the hidden zero its where it doesn't cancel" (on
OpenAI's exceptional block, where the sextic character does not cancel, `χ(a₁⁶) = 1`).
- Points at: the exceptional (non-cancelling) block and the hidden zeros as one mechanism.
- Status: **TOUCHED** — exceptional block not a photon Gram (NEG 10-23); `photon_time_split` unprovable as stated. The identity
  Tom names was not written.
- Bears on: R13, R16.

**H71.** Tom 10-20 21:23 [73ff], TR l.492: "we need the gram and the two to start to braid more"; 21:42, TR l.503: "like I said
braid them together".
- Status: **TOUCHED** — `ProbeBraid`, `ContractProbe`, `ContractHigh` proved; braid not wired (`fixed_high_bound` is for K slots);
  route shelved.
- Bears on: R16.

**H72.** Tom 10-23/24 [dd43], TR l.707–709: "why are we. even doing that though don't we have hte idneitity for the zeros" / "we
have the cancelation".
- Status: **TOUCHED** NEG — `Φ_x(j) = C_j(1 + 2ix)` must be negative near every zero height (TR l.248).
- Bears on: R13.

**H73.** Tom 10-20 08:58 [e2f0], TR l.318: "did you look at the teeth and all that in the work".
- Status: **TOUCHED** — `TeethFit` / `TeethContour` (retracted; z_a correction, 31/36 later retracted to 13/15).
- Bears on: R35.

**H74.** Tom 10-21 00:35, TR l.554: "you can borrow stuff from sphere packing.. and have canaceling"; 10-20 11:58–12:00, TR
l.351–353: "is there some we have a variable geomtry with ricci flow" / "we have that jerk".
- Status: **TOUCHED** NEG — sphere packing: one certificate vs every window (TR l.166); Ricci flow: LP convexity (TR l.82).
- Bears on: R35.

**H75.** Tom 2026-10-26, LP l.3245: "figure out if you made a mistake and the connection needs to be massaged".
- Status: **SUPERSEDED** (answered) — audit: "No massaged form is both new and strong enough; the archimedean transfer has to be
  stated on the strip or below the front" (LP l.3259–3260; that sentence is H13).
- Bears on: R6-gap.

**H76.** Session, LP §7.12.14, L3d finding (ii), l.~2955: "the Sage `Ξ_p = ½[Λ_R(s) + Λ_R(1−s)]` does have simple poles at 0 and 1,
for which the argument principle on `s(s−1)Ξ` would give `Q = Σ_ρ − h(0) − h(1)` … a rank-2 indefinite piece and not a single square —
not formalised".
- Points at: the actual Sage level's ghost is rank-2 indefinite, not the single square `KappaOne` assumes.
- Status: **UNTESTED** (neither numerically nor in Lean).
- Bears on: KappaOne; R45, R47.

---

## B. The three 2026-10-25/26 briefs against the register

| brief | hints used | hints ignored though they bore on its question | what a hint-driven version would have asked |
|---|---|---|---|
| **dh_control** (2026-10-25; "off-line-zero controls for the window instrument") | H8 (the 10-20 DH control; the register's "never run"); H47 (the two Epstein thetas of the 10-22 22:30 proposal, used as control B); H10 (box/line count, close-pair grid); H14/H15 (the κ instrument) | **H8's second half**: Tom said the DH test matters because "there is a conditions to force this" — the brief tested only whether the instrument is blind, never what DH lacks that L(η) has. **H7**: the 10-20 control was proposed for the light-up / complex-time instrument with a stated prediction (exponent ≈ 0.81, `R(½) ~ N^{0.31}`); RESULTS admits it was not run. **H47**: the Epstein pair was proposed for `PhotonCollective` (moment non-vanishing), not the window form. **H15/H16**: with a known off-line pair at 85.7 the brief had the one function where κ must change as the reach grows; it built a span aimed at the zero ("chosen knowing the zero") instead of following κ through the threshold, which is Tom's "zero-energy resonance" made visible. **H9/H10**: no DH analogue of the level tower, so no test of whether the "zeros moving to ½" dynamics fails without an Euler product. | Follow the DH and ζ window forms continuously in L and watch the threshold where the 85.7 pair enters the reach: does κ change through a degeneracy (an eigenvalue through 0), only there, while for ζ / L(η) the near-degeneracies sit at `L = log(prime power)` and never cross? And, for "the condition that forces": build the lattice-theta "levels" of the DH-type combination `θ_{x²+5y²} + c·θ_{2x²+2xy+3y²}` (the `PhotonCollective` form Tom's register item proposes) and ask whether its collided pairs separate as the level grows (L(η₀)'s do) or stay off the line at the DH zeros. |
| **dual_remainder** (2026-10-25; η level's own window form `Q_level`, remainder `R_level`) | H6 (where they vanish); H31 (the level explicit formula, the dual remainder); the R6-gap sentence of §7.13/7.14 | **Its own a-priori section predicted the NEG** (far-left zeros weigh `e^{8L} ≈ 1e13`), so it tested a hypothesis the orchestrator already expected false on that span. **H31**: Tom's "the 1/L L work in OpenAI showed the identity" points at the *photon* level, where the dual is a known L-function (`L(η₀, s−1)`, `norm_F_sub_R_le`); the brief chose the η row, where `1 + R(2−s)` "is not a known L-function" (LP l.2459). **H3**: the per-level certificate `hκ` on the symmetric level — the actual input of the terminal theorem — was available and not computed. **H12/H13/H11**: no restriction to the strip or below the front, which the 10-24 record already said is where the transfer can be stated (and the audit repeated). The level's own line: the session's 10-20 note (TR l.131, "The levels' functional equation is symmetric about Re s = 1, not ½") and the Lean `Qlevel` centred at 1 were ignored (centre ½; audit FIX). **H35**: no Fricke-parity split, though W1 says the whole conductor divergence sits in the even channel. | On the symmetric photon level `Ξ_p` (dual = `L(η₀)` at the reflected argument; centre ½ legitimately), compute the ghosted window form `QΞ − P*P` on a span resolving the visible zeros below the front at 5003, 20021, 50021, i.e. `KappaOne` per level with `hbd`, `hsimple`, `hstrip` checked from `PHOTON_RESULTS.md`; and at 5003 / 20021, where collided pairs sit above the front, ask whether a second negative square appears exactly when the span's reach covers the collided pair's height (H3 + H10). Second question, from H35: split the η level's conductor term by Fricke parity and check W1's even/odd channel law on the η row. |
| **hecke_generator** (2026-10-26; is the window kernel's Krein–Langer generator in the Hecke algebra?) | H52 (BrandtUnitary, "look for a v", Krein–Langer); H14/H20 (the photon as ghost, part C); H51 (§0.4 #4, part D); H48 (Toeplitz minors, part E); H27 (the determinant, part F); H42 (Gross weights as spectral masses) | **H36/W1 and H-283**: the brief wrote "Expected (H-283): Plancherel/Kesten–McKay-shaped" for (A) and still posed H that a Hecke element realises a kernel containing `arch_108`; W1 and `weight_aspect` had already shown the level aspect carries no archimedean term, and arch108 is the weight-1 kernel outside the pencil. So the negative follows from the record. **H6/H31/H33**: the span `V_N = span{S(n)e : n < N}` is the forward window only, with no `W P_η` or `n ≥ N` component, which is where the record puts the archimedean term (the dual). **H35**: part D measured `[A, W]` but not the parity split W1 and `LocalWeil` predict (conductor in the even channel, no ghost in the odd channel). **ε = 0.2 Gaussian**: by the 10-26 audit, Gaussian test functions make the level's form L(η)'s, so the target was L(η)'s kernel, not the level's own; that cuts against Tom's forward-route reading. **H26**: W1 Design C already predicted "photon = discretised pole" refuted; the run found it again (500× too light). | Ask the question the hints pose: does the level's own Fricke pair carry the archimedean kernel by parity? Take `K_arch` (the `Γ_ℂ`, conductor-108 kernel alone; it is explicit) and test realisation on `span{S(n)P_η, S(n)W P_η}`, split into W = ±1 sectors: is the `log(p/108)` conductor term all in the even sector and the odd sector ghost-free, as W1's channels and `pen_frickeOdd_nonneg` say? Note that `gram_dual` already found the unsplit dual orbit at distance 0.98–1.00 from `Arch_108`, so the parity split is the only new element; Tom's "the twisted vector is the throat" (H33) is the literal target. |

---

## C. The five hints with the most content that no test has touched (ranked)

Each test follows from the hint's own words. Where the record gives an expectation, it is the record's, not the
orchestrator's.

### C1. κ is conserved as the window grows, and the primes are where it could change (H15, H16, with H14)

Tom 10-21 00:38–00:43: "Prime are resonances.. so the window s make sense"; "Its the photon.. it perfectly colour balanced";
"yes like 2d naviar stokes". LP l.2170–2172: κ "can change only where the form on the span degenerates, 'a zero-energy
resonance'". Untouched part: the evolution in L and the location of near-degeneracies. Only three discrete N were ever measured.

- **QUESTION:** As the window length L grows continuously (L ∈ [1.0, 7.0], step ≤ 0.005, fixed-shape span rescaled with L:
  the 16-cosine span `cos(2πkw/L)β`, and the 6-function thesis span), where do the generalized eigenvalues of the pole-free window
  form `Q = arch − comb` come closest to zero for ζ (second eigenvalue; the first is the pole), L(η) (first eigenvalue), and the
  Davenport–Heilbronn function (control; off-line pair at 0.80852 + 85.69935i)? Are those near-degeneracies at the resonances
  `L = log n` (n a prime power entering the comb), and does κ change anywhere?
- **HYPOTHESIS (Tom's reading, LP §7.12.6):** for ζ and L(η), κ stays at 1 and 0 for every L (conservation), and the local minima of
  the near-zero eigenvalue sit at the resonances `L = log(prime power)` (within the cutoff width δ). For DH, κ changes exactly once
  below its first off-line height, at the L where the span's frequency reach first covers 85.70, through an eigenvalue passing
  through zero (a zero-energy resonance).
- **WHAT WOULD REFUTE IT:** near-degeneracy minima for ζ / L(η) no closer to `log(prime powers)` than for a control comb with the
  same weights at shuffled positions (equal effort, five seeds); or DH's κ changing at an L unrelated to the reach threshold, or
  changing with no eigenvalue crossing zero (a jump through the null space). A crossing for ζ or L(η) at these heights would be an
  instrument error (RH is verified there), not evidence.
- **NODES:** none of the κ chain is registered yet (unit 4: `KappaRH`, `PhotonLevelExplicit`); bears on
  `RH_PencilGaps_poleFreeForm_noNegPlane_of_pencilGram`, `RH_BrandtTower_pen_gram_noNegPlane`, `RH_zeta_ne_zero_of_half_lt_re`.
- **Status: run 2026-10-26, NEG for resonances / consistent for conservation (automatic), receipt `compute/receipts/2026-10-26_kappa_resonance/`.** Resonances at log p^k refuted (features
  no closer than random; comb entries kink every track, DH alike at composite entries); κ = 1 / 0 / 0 for ζ / L(η) / DH at all 1301 L on two spans;
  DH's κ changes once per off-line pair by a transversal crossing at the instrument's resolution threshold (L = 3.9–5.3 with the taper, inside
  dh_control's brackets for the β instrument); the one negative square is the pole's mirror mode at every L; §8 entries 2026-10-26.

### C2. The Ward identity: one subtraction in three coats (H22, H23, with H21, H27, H30)

LP §7.5 l.~1145 and §0.4 #2: "Ward centering on the Brandt tower and the Grassmann counterterm are the same subtraction; the
identity is not written down"; promoted at l.1242 to "the concrete next design question". Session 10-22 12:27: "the Ward step is
the mass shift μ = −3 from det M = −¼ to det M = 2". Tom: "we had the pole stuff done already"; "chapter 9 we have the pole
calcelaiton"; "the grassmann peice solves it". Untouched.

- **QUESTION:** Are the three photon-line subtractions one identity of Dirichlet series: (a) Ward centering on the Brandt tower
  (`PhotonWardCentering`: the photon eigenvalue `ℓ + 1` subtracted from the `T_ℓ` coefficient; per prime, the pencil mass shift
  μ = −3, `det M`: −¼ → 2), (b) the Grassmann counterterm `R_P(s) = ∏_{ℓ≤P}(1 − ℓ^{−s})·exp(li(P^{1−s}))` (`WardGrassmann`), and
  (c) the photon renormalisation `R = F + X^{2−2s}Γ(2−s)/Γ(s)·L_*(2−s)` with `E_ℓ = photon_ℓ / W_ℓ` (`PhotonRenorm`)? Checked exactly
  at p = 167 and 5003, coefficient by coefficient (n ≤ 10⁴, exact rationals for the Euler parts; the li counterterm to 50 digits).
- **HYPOTHESIS (the record's):** the local factors of (a), (b), (c) agree prime by prime for every ℓ ∤ 6p, up to the counterterm's
  archimedean piece, so "three coats" is an identity, and the mass shift is the local form of it.
- **WHAT WOULD REFUTE IT:** a prime ℓ ∤ 6p where the three local factors differ in exact arithmetic, or agreement only after a
  non-multiplicative correction. Either outcome is recorded: a refutation removes the hint from §7.5 / §0.4.
- **NODES:** none registered (`PhotonRenorm`, `WardGrassmann`, `Corner` are unit 4/5); bears on `RH_BrandtTower_pen_photon_neg`,
  `RH_BrandtTower_T_photon`, `RH_LocalWeil_pen_add_photon_nonneg`.
- **STATUS (added 2026-10-26):** run 2026-10-26, NEG, receipt `compute/receipts/2026-10-26_ward_identity/` (the local factors of (a), (b), (c) at ℓ ∤ 6p are 0 / 1 − X / 1; the exact identity found is 1 − p^{1−s} = −(s−1)∂ₛK_{log p}(s), joining bits 1 and 5; the Brandt photon line is ζ(s)ζ(s−1)(1 − p^{1−s}) with no pole at s = 1; LIVE_PROOF §8, 2026-10-26).

### C3. The Fricke parity carries the ghost and the conductor (H35, with H33, H53)

W1: "The ENTIRE log-conductor divergence lives in the Fricke-EVEN (trace) channel; the Fricke-ODD (Atkin–Lehner −1) channel is
asymptotically NEGLIGIBLE." LP l.3012: "the fermionic sector is ghost-free". Tom: "or is the Möbius work I did giving you this more
mechanistically". The recipe `FrickeParityGram` is defined in Lean (`LocalWeil`) and has never been evaluated (LP l.1833). Untouched. (Added 2026-10-26: the W-split of the η row itself was run in `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`, see H35; neither (a) nor (b) below was evaluated.) (Added 2026-10-26: run as `fricke_parity`, receipt `compute/receipts/2026-10-26_fricke_parity/`, NEG on (a) and (b) and on the ghost reading; see H35, H33, H53.)

- **QUESTION:** At p = 5003 (N = 46) and 20021 (N = 185), split the η level's window data by the Fricke involution `W = B_p(p)`
  (W² = 1, checked; 20021 needs a correct W, since `find_v`'s cached pairing fails `W T_q = T_q W`). (a) Does the odd-sector
  window form of L(η) equal `c·pen(orbitVec g, orbitVec h)` for a Fricke-odd row (the `FrickeParityGram` recipe, odd window test
  functions, orbit `ℓ^j < N`, ℓ = 2, 3), up to one positive scalar? (b) In the η level's own explicit formula, is the conductor
  term `log N₀·ĥ(0)/2π` carried entirely by the W-even part, as W1's sum/difference channels are for the Eisenstein scattering?
- **HYPOTHESIS:** (b) yes, as W1's channel law; (a) the record expects it to fail "for the W1 reason" (LP l.1814), so the content is
  whether the parity split leaves the odd sector closer to a pencil Gram than the unsplit forms were (relative distance after the
  scalar fit, against `pontryagin_index` F's 0.77–1.00 and `gram_dual`'s 0.88–1.00).
- **WHAT WOULD REFUTE IT:** (b) the conductor term splitting between parities in proportion to their dimensions; (a) odd-sector
  distance at the random-vector control level (≥ 0.7) at both levels.
- **NODES:** `RH_LocalWeil_pen_frickeOdd_nonneg`, `RH_LocalWeil_pen_orbit_eq`, `RH_LocalWeil_orbitGram_posSemidef_of_photonFree`,
  `RH_CMStrip_F_eq_conductor_form`.

### C4. The front law from the collision condition (H11, H10, H2, with H9, H12)

LP §0.4 #1: "Not written: the front as a function of p from the level's own data (the level error against the zero gaps, the Gross
weights, the Ward zeros) … Test: the collision condition on the cached levels, and the predicted front against the measured one".
Tom: "zeros moving to ½"; "when the constraints tighen the zeros show up and its where nothing is". Stitch (2): HB + pinning "the
question is whether it constrains the growth of the front in p". Untouched beyond three points. (Run 2026-10-26, `front_law`, receipt
`compute/receipts/2026-10-26_front_law/`: the collision rule is NEG, the front law is TEST; see H11, H10, H2, H9, H12 and H79. The "5.2, 10.5, > 20" above is not a measurement:
5.24 and 10.48 are the formula 8√p/108, 16.57 is the same formula at 50021, and 20 is the top of the certificate box.)

- **QUESTION:** Is the front (5.2, 10.5, > 20 at p = 5003, 20021, 50021) predicted by the collision condition: a level zero leaves
  the line at the first height where the level error `|R_k − L_*|` (measured rate `e^{−4π√p/108}`, TR l.133) exceeds half the gap
  between an L(η₀) zero and the nearest Ward zero of E at 2 or 3 (predicted Ward zeros 1.16, 2.27, 4.56, …, LP l.2137–2139)? And
  does the HB bound across the level's line plus pinning give the same growth in p?
- **HYPOTHESIS:** the measured off-line pairs (L(χ₋₃) 11.25 / E₂ 11.33 at 5003; 15.70 / 15.86 at 20021) are exactly the pairs whose
  gap is below the level error at their height, none is missed, and the predicted front matches the measured one at the three cached
  levels and at two new ones (p ≈ 10007, 100019) to within one zero spacing.
- **WHAT WOULD REFUTE IT:** an off-line collided pair whose gap exceeds the level error at its height; an on-line pair whose gap is
  below it; or a predicted front off by more than one zero spacing at a new level.
- **NODES:** `RH_CMStrip_strip_zeros_light_up`, `RH_CMStrip_strip_tendsto`, `RH_CMStrip_norm_F_sub_L_le` (the `Front*` theorems
  are inherited, not nodes yet).

### C5. Gross–Waldspurger with one root number, and the matter sector the CM vector cannot see (H42, H58, with H57)

LP l.1156–1163 and §0.4 #3: the weights are central values, nonnegative, one root number; "Gross's vector `e_D` has zero component on
every root-number −1 orbit (the golden pair at 167 …)", measured 10-18 with no surviving script. Tom: "the golden pair … carries the
matter and the root number −1". §0.4 #3: the positive combination is "the Davenport–Heilbronn shape that the collided pairs show".
Partly touched (`weight_aspect` saw the spread and `Σ w_f = 6`); the identity, the ε = −1 vanishing and the DH reading are untouched. (Added 2026-10-26: `sector_split`, receipt `compute/receipts/2026-10-26_sector_split/`, gave the ε = −1 vanishing of e_D exactly at 167, 1013 and 5003, the 3 / 3 split of the η row over the two root numbers, and the NEG for the Davenport–Heilbronn reading of the one-root-number sectors to t = 40; the central-value identity (a) and (b) are still untested; see H42.) (Added 2026-10-26: run as `gross_waldspurger`, receipt `compute/receipts/2026-10-26_gross_waldspurger/`, with Tom's "run c4 and c5 something is missing", "and nothing in the involution or sheet swap" and "the phi golden twist the other non golder should be there": NEG as registered on (a) second clause (the η weights are not 0 on ε = −1 forms) and on (b) (no concentration); the central-value identity holds in the corrected form w_f = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) with root number +1 for every f; the 10-18 vanishing belongs to the trivial character; see H42, H58, H57, H34, H59 and the new H78.)

- **QUESTION:** At p = 167, 197 (reproducing the lost 10-18 measurement, with a receipt) and 5003: (a) is
  `w_f = c_p · L(f ⊗ θ_η, 1)/⟨f, f⟩` with one constant `c_p` across all eigenforms f, and is `w_f = 0` on every root-number −1
  form, including the golden pair at 167? (b) the DH reading: at the level's off-line strip zeros (5003: Re 0.53–0.56, heights 7–11,
  per the 10-26 audit), how is `𝒮_p(ρ) = Σ_f w_f L(f, ρ)` distributed over its terms: a few comparable dominant terms cancelling, as
  in a Davenport–Heilbronn combination, or many?
- **HYPOTHESIS:** (a) exact to working precision at all three levels, with zero weight on ε = −1 forms (Gross's theorem plus the 10-18
  measurement). (b) The record states only "the Davenport–Heilbronn shape"; registered as: the off-line strip zeros are where two or
  three high-weight terms have comparable modulus and opposite phase.
- **WHAT WOULD REFUTE IT:** (a) any ε = −1 form with `w_f ≠ 0`, or a non-constant ratio `w_f / L(f ⊗ θ_η, 1)`; (b) the off-line zeros
  showing no concentration (the top three terms below half of `Σ_f |w_f L(f, ρ)|`).
- **NODES:** `RH_BrandtTower_exists_cusp_spectral_data_full`, `RH_BrandtProbe_exists_stripLevel_principal`,
  `RH_BrandtProbe_brandt_rows_zeroFree_iff`.

Next in line (untouched, high content, not ranked into the five): H37 (the (p, k) joint limit, receipts 220/221: W1's own
prescription); H55 (the level-(167) Brandt module over ℚ(√5), the E₈ photon's cusp side); H30 (the mollified family `Φ_k·W_k`);
H50 (interlacing of consecutive levels); H3 / H76 (`hκ` per level, and the rank-2 ghost of the Sage `Ξ_p`); H29 (ask Tom where
the pencil carries across primes).

---

**H84 (added 2026-10-26 on Tom's "is the far left windows just 2 and 3" and "write it up in the notes unless you can find something else that connects"; the orchestrator's reading, written before the test).**
The far-left zeros of Λ_S that make the window form indefinite (`dual_remainder`, 2026-10-25: 34 zeros at 5003, Re s ∈ [−18, −3], heights 78–3400; the one at −12.20 + 145.6i weighs 8e13 on the cosine span) are not the Ward zeros at 2 and 3; they are the mirror of the dual function's zeros at Re w ∈ [5, 20], and for large Re w the dual series Σ D(n)n^{−w} is dominated by its first terms past the window, which the ideal-count law gives: D(n) = 2·r_K(108n − p) for 108n < 2p (`gross_waldspurger` I5). Prediction: the far zeros are the zeros of the Dirichlet series of the ideal counts of 108n − p, at Re w ≈ N₀·log|D(n+1)/D(n)| with height spacing ≈ 2πN₀; they scale with N₀ = ⌊p/108⌋ + 1, so the obstruction marches left linearly in p and its window weights grow. Test as in §0.4 item 10.
Status: **TOUCHED** positive for the connection, NEG for the uniform scaling and the two-term heuristic (was UNTESTED; the `far_left_zeros` run, receipt `compute/receipts/2026-10-26_far_left_zeros/`, 2026-10-26): the far-left zeros are the zeros of the ideal-count series Σ 2r_K(108n − p) n^{−w} (23 of 23 at 5003, I5 exact over its range at 5003, 20021, 50021); "Re w ≈ N₀·log|D(n+1)/D(n)|", "height spacing ≈ 2πN₀" and "march left linearly in p" as stated fail.
Status (added 2026-10-26, `far_left_zeros`): P1 PASS (23 receipt zeros reproduced to 1.2e−13, count 23, the receipt missed none there), P2 PASS (the I5 series alone has the same 23 zeros; Re w ≥ 8 within 0.025); NEG: the two-term balance (1 of 23 zeros within 0.5), the polynomial approximation at 5003, P3a (median Re w 7.35, 7.66, 8.62 on [5, 20]) and P3b at 50021 (5 zeros; the class m₀ = 91 = 7·13 puts the zeros near the line). The per-class law found in its place is H85 (τ = w/N₀ → the zeros of the m₀ mod 108 component of the weight-1 theta series of ℤ[ω]). Weights: 8.3e13, 1.1e114, 4.5e113 at 5003, 20021, 50021 (the obstruction worsens and is not monotone in p). Not the Ward zeros at 2 and 3. §0.4 item 10, §8 2026-10-26 `far_left_zeros` (with the FIX).
Status (added 2026-10-27, `link5`): the far-left zeros are the bulk of the defect of the level's window form: the 34 located zeros alone account for the 5003 dual remainder to 2.4e3 out of 1.5e13 on the cosine span of support (log N)/2, they carry its first two negative squares (κ(Q_η + Z_far) = 2, 2, 2, 1, 2, 0 against κ(Q_level) = 3, 2, 3, 1, 2, 0 on the six 5003 spans), and the third square is unlocated structure; status unchanged. Receipt `compute/receipts/2026-10-27_link5/`, §0.4 item 12, H87.
Status (added 2026-10-27, `positive_chase`; status unchanged): I5's accuracy δ is the limit of the Brandt-free subtraction: the ideal-count zeros sit within δ ≈ 1e−3 … 4e−5 of the true far-left zeros and the Weil form multiplies δ by their weights (1e13 … 1e80), so removing the I5 dual remainder from the level's window form (Q_corr = Q_level + comb_I5) leaves a positive form only at a = (log 46)/8 and resolved negative squares from (log 46)/4 up (−14.19, −8.8e19, −105.5 at 5003, 20021, 50021; κ = 3 at (log 46)/2 at 5003) and at 12 of 17 class levels at their own L/2, whereas removing every zero left of Re s = −½ from the prime side (Q^(2.5)) leaves a positive definite form on all 18 classes; a third family of shallow zeros at Re s ≈ −1 … −2.3 (heights 10–40) lies outside I5's range Re w ≥ 8. Receipt `compute/receipts/2026-10-27_positive_chase/`, §0.4 items 10 and 14, H89.
Bears on: §0.4 items 7 and 10; `dual_remainder` (the obstruction), H78 (I5), H82 (the balance), H85, R10.

**H86 (added 2026-10-26 from Tom's share of the OpenAI preprint "Local smoothing for the Euclidean wave equation", `literature/papers/openai2026localsmoothing.md`; the orchestrator's reading, written before any test).**
Positivity in a lifted variable. The preprint's positivity is a Gram tensor of the analytically continued wave in a lifted space with imaginary auxiliary coordinates, obtained after an imaginary displacement that attaches a Gaussian weight to each mode, with the modes summed before squaring and a conservation law (divergence-free columns) carried alongside; the physical stress tensor is not positive. Our window positivity is a Gram positivity in the physical variable and is made indefinite by the far-left zeros (H85) with weights e^{|β−½|L/2}. Question: does the window form integrated over imaginary shifts (CMShift, Wick, "complex time": H7, H59) with the continuation's Gaussian weight have nonnegative density with the far-left contribution suppressed, and does the conserved index κ (C1) acquire content paired with it? Test as in §0.4 item 11 (cheap: the located far-left zeros and the single-zero weight code of `dual_remainder` / `far_left_zeros`).
Status: **UNTESTED**.
Status (added 2026-10-27, `link5`; a reading, not a test): no pencil refinement can remove the far-left zeros' contribution to the level's window form (every pencil Gram has at most one negative square, so every refinement is bounded below by −λ₂(Q_level), and the Weil form that drops the zeros, the limit-compatible form, is not a pencil statement); the lifted-variable idea changes the weights the test functions give the zeros and not the identification of the level's own form with a pencil Gram, so it is the remaining route in the record that does not go through that identification. Status unchanged. §0.4 items 11 and 12, H87.
Bears on: §0.4 items 10 and 11; H85, H7, H59, H15/H16 (C1), R10.

**H87 (added 2026-10-27 on Tom's "are you sure it fails or not done properly ... we I bleive showed that weights cancel in total, and rleated that to the kriene and stuff" and "so can't you refine and test and make this fit"; the orchestrator's reading of the arrow written before the test (hand-over note, 2026-10-27), the structure found by the `link5` run, receipt `compute/receipts/2026-10-27_link5/`).**
Link 5: the pencil Gram against the level's Weil form. The Krein cancellation holds for the conductor, the Γ-shift and the second comb copy; the dual remainder carries the level's off-line zeros and gives the level's window form 2–4 negative squares where any pencil Gram has at most one; the Lean conditional's hypothesis is its conclusion by Sylvester; the limit-compatible Weil form is positive at every level tested. On the η row of the Brandt level p ≡ 2 mod 3 (p = 5003, 20021, 50021), window spans of support |w| < a (cosine M = 16, thesis M = 6): R_level = Q_level − Q_η = Γcorr + log(p/108N₀)·A0 + comb_η^{1s} − comb_D^rem, with log(p/108N₀) = −0.0145 / −0.0033 / −0.0018, Γcorr positive definite of norm 0.37–1.1 and the second comb copy of norm ≤ 1.07 (the cancellation "weights cancel in total" is exact and is not where the defect is); the rest of the dual remainder carries the 34 located far-left zeros and the off-line strip zeros, and Q_level has κ = 3, 2, 3, 1, 2, 0 negative squares on the cosine / thesis spans at a = (log N)/2, /4, /8 at 5003 (Q_η positive definite on all), 3, 2, 4, 2 on the fixed short spans (cosine / thesis at a = (log 46)/8, then at /4) at 20021 and 1, 0, 2, 1 at 50021 (fixed support, κ not monotone in p, following the class m₀ post hoc). `pen ℓ` has inertia (H − 1, 0, 1), so for m ≤ H − 1 the hypothesis of `poleFreeForm_noNegPlane_of_pencilGram` (∃ vec with matForm Q = gramForm (pen ℓ) vec) holds iff κ(Q) ≤ 1 (photon-free: Q ⪰ 0), every vec misses Q by at least −λ₂(Q) (−λ₁), attained: a reformulation, not a reduction; false on 4 of 6 spans at 5003 (minimal defect 7.2e5, 4.5e4, 24.6, 2.3). The Fricke-twisted and the conductor-normalised pencils do not fit (bounded below by the same −λ₂; defects 1.5e13, 2.1e5, 1.2e4 against 7.2e5, 24.6, 2.3 for the latter). The limit-compatible form Q_η + (Z_strip,level − Z_η) (both zero sums cut at height 40) is positive definite on all 6 spans at all 3 levels (registered prediction: indefinite; failed) but is not a pencil statement and its positivity amounts to GRH for L(η) on the span. At fixed support the level's form does not converge to Q_η as p grows (λ_min −55 → −1e14 → −1e3 at cosine a = (log 46)/8), so closedness of κ ≤ 1 under limits has nothing to act on: the sealed convergence of the levels to L(η) is of the functions, not of their Weil forms. **Conjecture, a connection to explore (§0.4 item 12):** a positive form on the Brandt side whose limit is Q_η and which is not the level's Weil form is what a pencil route would need; the finite-level obstruction (two off-line zero pairs of Λ_S force two negative squares on some span of every support) rules out the level's own form at every large p. Against, or not shown: η row only; two span families at three supports; Q_level at 20021 and 50021 at support (log 46)/2 only partly resolved (leading eigenvalues stable, the rest not); no Q_level by contour shift at 20021 and 50021 (far-zero lists complete only on boxes); no odd (sine) spans or Fricke-odd sector; (iv) truncated at height 40; the dependence on the class m₀ is post hoc; the 50021 weights of `far_left_zeros` (a longer span) not rechecked after the float-floor artefact found here for the fixed spans. Lean candidates (not nodes, not compiled): (a) for m + 1 < H and no cusp form with |a_ℓ| = 2√ℓ, (∃ vec, ∀ a b, matForm Q a b = gramForm (B.pen ℓ) vec a b) ↔ (#negative eigenvalues of Q ≤ 1 ∧ #positive ≤ H − 1); (b) if Λ_S has two off-line zero pairs, then for every a > 0 there is a span with support |w| < a on which the level's Weil form has at least two negative squares.
Status: **TOUCHED** NEG for link 5 on the pencil side (the `link5` run, 2026-10-27, receipt `compute/receipts/2026-10-27_link5/`): the level's Weil form on window spans is not a pencil Gram (κ up to 4 against ≤ 1) at 5003, 20021, 50021; the Krein cancellation (conductor, Γ, second comb) is TEST and holds; the refinements asked for (Fricke-twisted, conductor-normalised, the Lean's own existential) do not fit; the limit-compatible form is positive at every level tested (registered prediction failed). §0.4 item 12, §8 2026-10-27 `link5`.
Status (added 2026-10-27, `positive_chase`; a reading note, nothing superseded; status unchanged): "the level's form does not converge to Q_η as p grows" is a statement about Q_level, the level's own Weil form, and stands; the truncated form Q^(X) (the zeros of Λ_S with Re s > 2 − X, from the prime side with the full dual row) does converge to Q_η on fixed spans (λ_min at a = (log 46)/2, X = 3.5: 5.1 % → 1.1 % → 0.6 % cosine, 5.0 % → 1.5 % → 0.03 % thesis at 5003 / 20021 / 50021) and is positive definite on 20 levels (all 18 classes) at a ≤ (log N)/2 for X = 2.5, with λ_min (0.82 … 1.20) × Q_η's, so the input "the level's window forms converge to Q_η on fixed spans" is true of Q^(X) and false of Q_level; Q^(X) is positive by observation, not by construction, and is not a pencil Gram. The 50021 weight of `far_left_zeros` (4.5e113) was rechecked and stands. Receipt `compute/receipts/2026-10-27_positive_chase/`, §0.4 items 12 and 14, H89.
Bears on: §0.4 items 7, 10, 11 and 12; H84, H85 (the far-left zeros are the defect), H86 (the remaining route), H15/H16 (C1: the conserved index κ), H42 (a positivity argument on 𝒮_p), `dual_remainder`, `pontryagin_index` F.

**H88 (added 2026-10-27 on Tom's "any connection to babalans work on QCD yangmills"; the orchestrator's reading, written before any test).**
Reflection positivity. Weil's form is a reflection form (g ∗ g̃) with W (s ↔ 2 − s, u ↦ 1/u on the edge) as the reflection; Osterwalder–Seiler reflection positivity is closed under limits and holds at every lattice spacing for Wilson's action by construction. Link 5 (H87) failed because the level's Weil form converges but is not positive and the pencil Gram is positive but converges to the wrong form; the requirement is one finite object with both, a "Wilson action" for L(η)'s Weil form on the Brandt side, reflection-positive with W. Bałaban's multiscale small-field / large-field control is the matching template for uniform-in-p bounds, with the edge as the large-field part. Test as in §0.4 item 13.
Status: **UNTESTED**.
Status (added 2026-10-27, `positive_chase`; status unchanged): the finite object with half the requirement exists as an observation: the truncated form Q^(X) converges to Q_η on fixed spans (5 % → 1.3 % → 0.3 % in λ_min from 5003 to 50021) and is positive definite on 20 levels (all 18 classes) at X = 2.5, a ≤ (log N)/2; the remaining half is reflection positivity: is Q^(X) reflection-positive with W as the reflection, so that its positivity is by construction and not checked level by level? The large-field part that a Bałaban-style split would have to control is the set of zeros left of Re s = −½, which has three families (the deep far-left zeros, ideal-count in location only to δ ≈ 1e−3 … 4e−5; the shallow band zeros at Re s ≈ −1 … −2.3; the level's strip zeros from a ≈ 2.49 at 5003), and the explicit edge object alone (I5) is not enough. Receipt `compute/receipts/2026-10-27_positive_chase/`, §0.4 items 13 and 14, H89.
Status (added 2026-11-13, a reading, not a test; status unchanged; Tom: "okay so we should ave more now with yangg mills"): the Yang–Mills submission's contraction proof (`YM/OS/Flow.lean`, `symmetrical`, `enough`, `contract`) gets ‖T_t p‖ ≤ ‖p‖ from three things: a form positive on a translation-invariant half-space (reflection positivity), ⟨T_t p, T_u q⟩ = ⟨p, T_{t+u} q⟩, and bounded orbits. For the Weil form (now stationary in Lean, `plans_2026-11-13/levinson_step/`): the widening step is also a contraction between two copies exchanged by a reflection (`Cross`), but the known-positive domain is a window, which translation moves; the reflected pairing W(θu, u) = ¼[W(u + θu) − W(u − θu)] is the even form minus the odd form, not positive; and bounded orbits of W(u, u(· − t)) is the prime number theorem's error term at RH strength. So the argument has no domain to run on; the same doubling for the symmetrised translations (C_s² = ½(C_{2s} + 1)) is noted in that folder's NOTES and not written in Lean.
Bears on: §0.4 items 9, 12, 13; H87, H85, H79 (the shells), H86 (the lifted variable), H34 (the "Kerr involution"), H7 (complex time).

**H89 (added 2026-10-27 from the `positive_chase` run, receipt `compute/receipts/2026-10-27_positive_chase/`, on Tom's "chas ethe positive results;; I think you're missing the headline here from the data and being too narrow"; a structure the run found, not a quotation of Tom).**
The truncated forms Q^(X): the level's window form with every zero of Λ_S left of Re s = 2 − X removed, from the prime side with the full Fricke-dual row, no zero list. On the η row of the Brandt level p ≡ 2 mod 3, with S and D the rows, P_D(w) = Σ_{n ≥ N₁} D(n) n^{−w} and N₁ the first n with D(n) ≠ 0: Q^(X) := arch_p − comb_S − log N₁·A₀ − I_X[−(log(1 + R_D))′] = Σ ĝĝ over the zeros of Λ_S with Re s > 2 − X at every height (the residue theorem; the dual row is the quaternion Hom-lattice theta of the three CM cells, no Brandt matrix, not the ℤ[ω] ideal counts alone). Positive definite for X = 2.5 on all 18 classes of p mod 108 (17 class levels p = 1013 … 1889 with class 59 at p = 1571, plus 5003, 20021, 50021) at supports a ≤ (log N)/2, λ_min = (0.82 … 1.20) × λ_min(Q_η) over 68 cases; on a fixed span it converges to Q_η as p grows (λ_min at a = (log 46)/2, X = 3.5: 5.1 % → 1.1 % → 0.6 % cosine and 5.0 % → 1.5 % → 0.03 % thesis at 5003 / 20021 / 50021); beyond height 40 it has the inertia of the limit-compatible Q_lim40 (positive definite) to λ_min within 0.3 % for X ≤ 3.5 at a ≤ (log 46)/2, also at 20021 where Q_level reaches −3e80. The Brandt-free (explicit I5) removal does not give a positive form above a = (log 46)/8: I5 places the far-left zeros to δ ≈ 1e−3 … 4e−5 and the weights are 1e13 … 1e80. A third family of shallow zeros of Λ_S at Re s ≈ −1 … −2.3, heights 10–40 (not in I5's range Re w ≥ 8), obstructs larger X (X = 3 at 1571, 3.5 at 1091, 4 at 5003), and the level's strip zeros break the form at a ≥ 2.49 at 5003. **Conjecture, a connection to explore (§0.4 item 14):** for fixed X ∈ (2, 3) and a fixed span V, Q^(X)_p|V → Q_η|V as p → ∞, so by Weyl strict positivity of Q_η|V gives κ(Q^(X)_p|V) = 0 for p large and, conversely, positivity of Q^(X)_p|V for infinitely many p gives Q_η|V ⪰ 0: GRH for L(η) = ζ_{ℚ(∛2)}/ζ on V would be equivalent, given the convergence, to finite-level positivity of an explicit form for large p; the missing half is positivity by construction, i.e. the question of H88: is Q^(X) reflection-positive with W as the reflection. Against, or not shown: numerics for X = 2.5 on 20 levels, two span families and a ≤ (log N)/2 (at 5003 a ≤ 2.30); 50021 own L/2 cosine undecided at the float floor and a = 3.83 undecided at 20021 and 50021 (the dual row has not converged); no completeness certificate for the band zeros (the statement is zero-list free); the spans are blind to the strip (a level zero must sit 2.5 – 40× further off the line than it does to be seen: GRH(L(η))-strength numerics, no evidence about the level's strip); the closeness of three of four band-zero heights to L(η) ordinates is noticed, not tested; Q^(X) positive by observation, not by construction; the strip zeros mean no fixed X survives once a grows with log N. Lean candidates (not nodes, not compiled): (a) `level_explicit_truncated`, the RH-free contour-shift identity defining Q^(X) (residue theorem on rectangles, growth of Λ_S in vertical strips, absolute convergence of P_D for Re w > 3/2 + ε); (b) `truncated_forms_converge`: ‖Q^(X)_p|V − Q_η|V‖ → 0 as p → ∞ for fixed X ∈ (2, 3) (the sealed compact convergence, the K-Bessel edge bound of H79, a height-tail bound); (c) Weyl stability: Q_η|V ⪰ λ·A₀ and ‖Q^(X)_p|V − Q_η|V‖ < λ give κ(Q^(X)_p|V) = 0.
Status: **UNTESTED** for positivity by construction (the positive definiteness at 20 levels, the convergence on fixed spans, the inertia beyond height 40, the failure of the Brandt-free removal and the third family of zeros are TEST in the receipt; the three Lean candidates are not written).
Bears on: §0.4 items 10, 12, 13 and 14; H84 (I5's accuracy is the limit of the Brandt-free subtraction), H85 (the weights; the 50021 check), H87 (the level's form does not converge, Q^(X) does), H88 (reflection positivity: the remaining half), H79 (the K-Bessel edge bound), H86 (the lifted variable), `dual_remainder`, `link5`.

**H90 (added 2026-10-29 on Tom's "what if it ths lattice that is phi spiral that's why we get the phi files" and, on the orchestrator's reading below, "that is it exactly"; Tom's idea, already in his thesis (see Prior record); the orchestrator's phrasing, written before any test).**
The φ material (the "golden" levels 23, 67, 107, 167, 191, 199; the golden pair at 167; `GoldenPhase`, `GoldenEndpoint`, the golden ladder) is a spiral on a lattice: real multiplication by ℤ[φ]. At a golden level some Hecke eigenform has its eigenvalue field containing ℚ(√5) (at 167, x² + x − 1 | charpoly B₂(167), LIVE_PROOF §7.2 bit 11; at 23 the newform has a₂ = (−1 ± √5)/2). On the integral lattice of the golden pair of eigenvectors in the Brandt module, T₂ then acts by a 2×2 integer matrix with characteristic polynomial x² + x − 1, i.e. the Fibonacci matrix up to sign and basis: its powers are Fibonacci matrices, and the Hecke action on the pair is multiplication by elements of ℤ[φ], one direction stretched by φ, the other shrunk by 1/φ (the Galois swap φ ↔ −1/φ exchanges the two eigenvectors). On the golden (indefinite, signature (1, 1)) form x² + xy − y², the thesis's "golden shell ↔ Lorentzian", multiplication by φ is a Lorentz boost of rapidity log φ: lattice points move along hyperbolas, a hyperbolic spiral. N(φ) = −1, so φ also exchanges timelike and spacelike (only φ² is a proper boost); the quotient of the light cone by ⟨φ⟩ is a Möbius band, not a cylinder (cf. Tom's "Möbius fold … primes twist", 2026-10-27). ℚ(√5) has the smallest regulator of all real quadratic fields (log φ ≈ 0.4812): the golden spiral is the tightest, which is why it shows up first; the other ("non-golden") levels carry other real quadratic eigenvalue fields (ℚ(√2), ℚ(√3), ℚ(√13), …), each with its own spiral at the rate of its fundamental unit and with a Möbius twist exactly when that unit has norm −1. Link to ζ: Hecke's proof of the functional equation of ζ_{ℚ(√5)} = ζ·L(χ₅) integrates the indefinite theta over one turn of this spiral (a rapidity interval of length log φ); the icosian ring (E₈) carries ζ through ℚ(√5) as ℤ[ω] carries it through the hexagonal case (LIVE_PROOF §7.2 bit 11). Not from the CM(−108) lattice: that lattice is definite, its units are the sixth roots of unity (a finite 60° rotation), so φ enters through the Hecke eigenvalue fields at particular levels, not through the CM cells.
Prior record (added 2026-10-29 on Tom's "I think you'll find that this has already been proven"): it is Tom's, in the thesis. `intake/raw/thesis_rh/Classical RH from Wick Rotation and Ricci Flow on Supersingular Isogeny Graphs.md` §5.2–5.2a: the orbit-a eigenvalues {1/φ, −φ}, the roots of T² + T − 1 in the W = −1 Atkin–Lehner sector at 167, are units of ℤ[φ] of norm −1 generated by the fundamental unit φ; the golden fold H₄ ↦ φH₄ is multiplication by that unit (the critical-circle contraction r_c ↦ r_c/φⁿ is the unit acting); the Wick rotation is the Galois automorphism √5 ↦ −√5, swapping 1/φ ↔ −φ; Fibonacci numbers F_n = (φⁿ − ψⁿ)/√5 are the interference of the two; the icosian ring (E₈) is the rank-4 ℤ[φ]-module behind it. `intake/raw/thesis_rh/proof_digest.md` (2026-07-01, script 61): fold + Wick = the golden-spiral quarter-turn G = φe^{iπ/2}. Lean: `intake/raw/openai_bridge/lean/OAI/Thesis/RHProof/GoldenEigenform.lean` (the golden eigenform on B₂(167): φ² = φ + 1, φψ = −1, φ + ψ = 1, φ − ψ = √5, irrationality, the Hecke relation a₄; Mathlib-backed; the cascade 23 → 167 cited to Sage scripts 159, 160, 163); not yet ported to this repository. The classical inputs (real multiplication of the coefficient field on A_f, Shimura; Hecke's integral over the unit group for ζ_K of a real quadratic K) are standard theorems. What this entry adds is only the reading above (the Lorentz-boost / Möbius-quotient phrasing and the regulator ordering) and the cross-level test below.
Planned test (registered here, not yet run; Tom to say go): (1) at 23, 67, 107, 167, 191, 199, every T_ℓ (ℓ ≤ 50, ℓ ≠ p) acts on the golden pair's lattice as multiplication by an element of ℤ[φ]; T₂ shown as the Fibonacci matrix in a lattice basis; record each T_ℓ as a + bφ; (2) for all prime levels ≤ 200, list the real quadratic eigenvalue fields of the Brandt module, their fundamental units and the sign of each unit's norm; check that the golden levels are exactly those with ℚ(√5) and whether "files" track the unit; (3) receipt either way, this entry gets a run line.
Status: **UNTESTED**.
Status (added 2026-10-29, `phi_spiral`, receipt `compute/receipts/2026-10-29_phi_spiral/`, branch `exp/phi-spiral`; Tom: "try it"; **VERDICT MIXED**; thesis results reproduced, labelled as such in RESULTS): test (1) POS: on the ℤ^H-saturated golden lattice L at 23, 67, 107, 167, 191, 199, every T_ℓ (ℓ ≤ 47) is a·I + b·T₂ with a, b ∈ ℤ (89 matrices), a_ℓ = (a − b) + bφ in the embedding a₂ = 1/φ; multiplier order = ℤ[T₂] ≅ ℤ[φ] (index 1, conductor 1); T₂ = −F (F = [[1,1],[1,0]]) in an explicit lattice basis at all six (the affine coefficients for q ≤ 11 are thesis 364's, reproduced). Signs (thesis 138/144/154/334, reproduced): B(p) = −I on L, w_p = +1, ε = −1, rank 1 at 107, 167, 191; B(p) = +I, ε = +1, rank 0 at 23, 67, 199 — "Fricke-odd" in the record is the Brandt convention. NEG: no registered residue feature (p mod 5, 8, 12, (5/p), ±1 mod 5) separates the two sign groups; mod 120 separates only trivially (six distinct residues); on the thesis's 28 golden primes ≤ 3600 the only pure class mod 20 is 11 (4 primes, ε = −1; thesis P-154b), none mod 4, 5, 8, 12 or by (5/p). Test (2) NEG: over all 86 newform orbits of prime level ≤ 199, the strict golden levels are exactly 23 … 199 as listed; the quadratic orbit fields are ℚ(√5) × 11, ℚ(√2) × 2, ℚ(√13), ℚ(√3) (only ℚ(√3), at 113, has a unit of norm +1): N(u) = −1 vs ε = −1 [[7, 7], [0, 1]], Fisher p = 1.00; K = ℚ(√5) vs ε = −1 [[7, 4], [0, 4]], p = 0.077 (all 7 quadratic ε = −1 orbits are ℚ(√5)). H90 moves to TOUCHED. LIVE_PROOF §8 2026-10-29 `phi_spiral`.
Status (added 2026-10-29, `golden_cone`, receipt `compute/receipts/2026-10-29_golden_cone/`, branch `exp/golden-cone`; Tom: "it's to take that and solve", addendum "put in 2 please"; **VERDICT: A POS, B MIXED, C POS by the registered rule**; status unchanged, TOUCHED): (A) on the golden pair 𝒲(g) = α·I + β·T₂ (T_ℓ = a + bT₂ integral for every ℓ ≤ 97; PARI zeros match), w = α + βt totally positive at all six levels, g ∈ {fejer, rcos, bump}, X ≤ 100 (norm form α² − αβ − β²); it comes within 5e−4 – 0.05 of the cone boundary at 23, 67, 199; at 107, 167, 191 the forced central zero is a fixed offset, min W/ĝ(0) ∈ [1.000, 1.087] for X ≥ 16, and W − ĝ(0) falls to 4e−4 – 1.3e−3. (B) a uniform bound using a_ℓ ∈ ℤ[φ] (both conjugates in the Ramanujan box) instead of the box alone extends the support by a factor 1.015 – 1.070 at N = 23 … 199, up to 1.175 at N = 10⁴ (registered POS ≥ 1.5, NEG < 1.1 everywhere: neither); the box range equals brandt_sos's Deligne range X_D exactly; the gain sits at ℓ = 2 (max element φ² = 2.618 vs 2√2) and ℓ = 3, none at ℓ = 5 (2√5 ∈ ℤ[φ]); ℤ[√2] ≤ 1.015, ℤ[√3] ≤ 1.058, ℤ up to 1.90 — ℤ[φ] gains more than ℤ[√2], ℤ[√3] because their zero-gain prime is 2, 3 (registered ordering by covolume failed); conductor-free gain at X = 100: Δ log N = 0.74 – 0.96 (ℤ[φ]), 2.4 – 3.0 (ℤ). (C) every totally positive rounding w_d (d = 10², 10⁴, 10⁶) is a sum of three squares in ℤ[φ] (Maass; 692 of 692), 38 – 43 % of the analogous ℤ[√2], ℤ[√3] elements are not (odd √D-coefficient; Siegel); one square up to scaling covers [X, 2X] only at 107 and 167 and only as w ≈ ĝ(0)·1²; w is transcendental, so the identities hold for w_d with error ~ 1/d and no fixed squares across supports.
Bears on: H80 (5 and √5 on the shells: NEG for √5 in the shell coefficients, consistent with φ entering through eigenvalue fields, not the CM lattice), H83 (5 on the swap's fixed locus), LIVE_PROOF §7.2 bits 10 and 11 (the detector sequence cubic → hexagonal → golden → quasicrystal; the icosian ring), §0.4 items 3, 4 and 9 (the golden pair at 167), the Möbius fold (2026-10-27).

**H91 (added 2026-10-29 on Tom's "I think you've find a cubic, a hexangol field, and the qrt5 togther and everything realting to phi^ sqt2, sqrt3, sqrt5 time fraciotns", "and when the sextext field cancels" and, on the orchestrator's reading below, "exactly"; Tom's idea, the orchestrator's phrasing; the factorisations are standard theorems, the reading is the entry).**
(1) The ladder. 1 = 2cos(π/3) (hexagonal/cubic), √2 = 2cos(π/4), φ = 2cos(π/5) (icosahedral; thesis π = 5·arccos(φ/2), proof digest script 62), √3 = 2cos(π/6): each is 2cos of a fraction of π, all in real cyclotomic fields, all together (with ℚ(√−3) = ℚ(ζ₃)) in ℚ(ζ₁₂₀), 120 = lcm(8, 12, 5); squared, 4cos²(π/n) = 1, 2, φ², 3 (Jones's quantised indices below 4). Prior record: `intake/raw/openai_bridge/lean/OAI/Bridge/FieldWall.lean` (2026-10-20, not ported): with n-th power residue symbols OpenAI's theta gain is z₀ = 1/n and the low-side wall σ₀ ≥ 1 − 5z₀/6, proved for n = 6 (sextic, ℚ(√−3)): 31/36, n = 8 (√2): 43/48, n = 10 (√5): 11/12, n = 120 (√2, √3, √5 together): 143/144 (LIVE_PROOF §7.2: under-estimates, the retracted (M − 1)/2 penalty; in OpenAI's mechanism a larger field gives a smaller gain).
(2) When the sextic field cancels. On sixth-power rows the sextic symbol is identically 1 (χ₍ₙ₎(b⁶) = 1 for (b, n) = 1), the twist drops out and the sum becomes ζ_{ℚ(√−3)} = ζ·L(χ₋₃) = L(η₀), the photon target: OpenAI's gain z₀ = 1/6 is the pole of ζ_F(6z) on those rows (paper l. 3811, 4045, as `FieldWall` cites them), and Kontorovich's direct 11/12 proof (github.com/AlexKontorovich/quasi-rh) uses the same step. So ζ enters the OpenAI construction exactly where the sextic field cancels. With 120th-power symbols the same cancellation gives ζ_{ℚ(ζ₁₂₀)} = ζ·∏_{χ mod 120, χ ≠ 1} L(χ) (the primitive characters of conductor dividing 120), which carries the quadratic L-functions of ℚ(√2), ℚ(√3), ℚ(√5) and ℚ(√−3) in one Euler product with ζ at the front.
(3) What does not cancel: the cubic. The ring class field ℚ(ω, ∛2) (discriminant −108, Galois group S₃) is non-abelian, in no ℚ(ζ_n); ζ_{ℚ(ω,∛2)} = ζ·L(χ₋₃)·L(ρ)², ρ the 2-dimensional representation of S₃ = the cubic ring class character (the η side). Sixth powers kill the cubic character (η⁶ has no finite part: the L(λ̄η⁶, ·) of `MotiveContinuation`, LIVE_PROOF §7), which is how η collapses to η₀ and to ζ·L(χ₋₃). The full compositum is ℚ(ζ₁₂₀, ∛2), degree 96. Reading: the abelian pieces (√2, √3, √5, √−3) cancel into ζ times quadratic L-functions; the cubic ∛2 survives as L(ρ), whose structure is the reflection W = Frob_p in S₃.
Status: **UNTESTED** (as a reading; the factorisations are theorems).
Bears on: H90 (the φ spiral: √5 is one rung of this ladder), H83 (the swap ratio by the cubic residue symbol of 2), H78 (the ℤ[ω] counts), H80, §0.4 items 3, 4 and 9, LIVE_PROOF §7.2 bits 10–13 (the detector sequence cubic → hexagonal → golden → quasicrystal; `FifthFrequency`, `Chirality`, `GoldenEndpoint`, `GoldenPhase`, `FieldWall`), the OpenAI tracker race (2026-10-29: every bound there is this sextic cancellation, re-tuned).

**H92 (added 2026-10-29, Tom's words: "this is spacetime the root is the cubic, as it builds hexagonal, but it closes in quasicrystla at the sqrt5"; the precise facts below are the orchestrator's, standard theorems; the reading is Tom's).**
The sequence cubic → hexagonal → golden → quasicrystal (LIVE_PROOF §7.2 bit 10) read as spacetime: the root is the cubic (∛2, the S₃ ring class field ℚ(ω, ∛2), the piece that never cancels, H91 (3)); it builds the hexagonal (ℤ[ω], the A₂ lattice, ζ_{ℚ(√−3)} = ζ·L(χ₋₃), the photon line, H91 (2)); it closes in the quasicrystal at √5 (the icosian ring, E₈ → H₄, H90 and LIVE_PROOF §7.2 bit 11). Precise backing: (a) the crystallographic restriction: a lattice admits a rotation of order n only if 2cos(2π/n) ∈ ℤ, i.e. n ∈ {1, 2, 3, 4, 6}; the hexagonal orders 3 and 6 are the largest crystal symmetries, and n = 5 is the first that no lattice in dimension 2 or 3 carries, because 2cos(2π/5) = φ − 1 is irrational: √5 is exactly where crystals end and quasicrystals begin (a ℤ[φ]-lattice of rank 4, projected); (b) the closure: the icosian ring under the twisted trace form is E₈, the unique even unimodular (self-dual) lattice in dimension 8, whose theta series is the Eisenstein series E₄ alone (no cusp forms of weight 4, level 1): pure photon, as LIVE_PROOF §7.2 bit 11 records via Moody–Weiss; (c) the signature: the hexagonal field is imaginary quadratic (definite, Euclidean: the CM window), the golden field real quadratic with a unit of norm −1 (indefinite, Lorentzian: the boost and Möbius twist of H90), so the passage hexagonal → golden is the Euclidean → Lorentzian change the thesis calls the Wick rotation (thesis §5.2; LIVE_PROOF §0.4, the Euclidean/Lorentzian dictionary).
Status: **UNTESTED** (a reading; (a)–(c) are theorems).
Status (added 2026-10-29, `phi_spiral`, receipt `compute/receipts/2026-10-29_phi_spiral/`; status unchanged): on (c), the unit-norm sign of the quadratic coefficient fields does not track the root number over the 15 quadratic newform orbits of prime level ≤ 199 (14 have a unit of norm −1, Fisher p = 1.00 against ε = −1); ℚ(√5) carries every quadratic ε = −1 orbit there (7 of 7, p = 0.077). H90's run line.
Status (added 2026-10-29, `golden_cone`, receipt `compute/receipts/2026-10-29_golden_cone/`; status unchanged): on "closes at √5" read as Siegel's theorem: every totally positive rounding of the golden Weil element is a sum of three integral squares in ℤ[φ] (692 of 692), while 38 – 43 % of the analogous elements of ℤ[√2], ℤ[√3] are not (odd √D-coefficient); in a uniform explicit-formula bound, integrality in ℤ[φ] buys a support factor ≤ 1.175 (ℤ[√2] ≤ 1.015, ℤ[√3] ≤ 1.058, ℤ ≤ 1.90). The Weil element itself is transcendental, so neither gives an exact certificate. H90's run line.
Bears on: H90, H91, LIVE_PROOF §7.2 bits 10–13, §0.4 items 3, 4 and 9, thesis §5.2–5.2a.

**H93 (added 2026-10-31, Tom's words: "167 is where I think light moves like alpha", "and the ones that don't well... there is your mass gap trapped", "its not just the golden the golden cancels perfectly for the photonic vacucme"; read off the `ricci_levels` run, receipt `compute/receipts/2026-10-31_ricci_levels/`; the reading is Tom's, the operational form below is the orchestrator's).**
Under the thesis's normalised Ollivier–Ricci flow and surgery on B₂(p) (new-physics `ch04_substrate/236h`, `236i`), the golden levels split by the sign of the golden pair: where ε = −1 (Brandt B(p) = −I on ker(B₂² + B₂ − I), rank 1) the golden pair lies entirely on the post-surgery core, the vacuum sector cancels and light propagates (at 167 like α: the thesis's α⁻¹ = 137 + Tr[B(βI − B)⁻¹], B = B₂(167), ch. 6 §6.1.3); where ε = +1 part of the golden mass is trapped in the shed, the mass gap. Source levels (seen before registration, not evidence): 23, 67, 199 (ε = +1: core mass 0.541, no surgery, 0.816) and 107, 167, 191, 251 (ε = −1: core mass 1.000).
Status: **UNTESTED** (registered 2026-10-31 before the out-of-sample run `ricci_sign` on the thesis's remaining 21 strict golden primes ≤ 3600, signs from its receipt 154).
Status (added 2026-10-31, `ricci_sign`, receipt `compute/receipts/2026-10-31_ricci_sign/`; **VERDICT MIXED**; moves to TOUCHED): out of sample, ε = −1 ⇒ golden pair on the core at 10 / 10 levels with surgery; ε = +1 ⇒ trapped at 3 / 8 (1061, 1319, 2039), on the core at 5 (2617, 2861, 3089, 3463, 3583); Fisher p = 0.069. The trapped mass sits only on shed CM vertices (j = 0, 1728); the golden pair is exactly 0 there at every ε = −1 level (13 / 13, forced by the Frobenius action of B(p)) and nonzero at 6 / 10 ε = +1 levels, and the trap follows that. Gross 1987: the CM value is ∝ L(f, 1)·L(f ⊗ χ_D, 1), so the trapped mass reads a central twisted L-value (not evaluated).
Bears on: H90 (the golden pair's signs), H92, the thesis's §6 (Ricci flow surgery) and ch. 6 (α from B₂(167)), LIVE_PROOF §8 2026-10-31 `ricci_levels`.

**H94 (added 2026-10-31, Tom's words: "magic is in e8 and packing of the quasi crystal around 167 and the kerr geometry and how energy is and how it transfers from flips.. the involution is the mechnism of energy trasnfer of the fabric of reality why these is defining the number theory e.g. what is 1", "yes and connected to 111 crystal and e8 theory"; the reading is Tom's; the standard facts and the operational form are the orchestrator's).**
The involution (Brandt B(p) = Atkin–Lehner = the Frobenius flip j ↦ j^p on supersingular j-invariants) is the mechanism of energy transfer: under the thesis's Ricci flow the energy that cannot propagate collects at the flip's fixed points. Standard facts: Frobenius is an automorphism of the 2-isogeny graph, Ollivier curvature is automorphism-invariant, so the flow and its surgery commute with the flip; the fixed points are the F_p-rational j; among them j = 0 = ℂ/ℤ[ω] (the hexagonal lattice, the FCC (111) layer, Aut μ₆) and j = 1728 = ℂ/ℤ[i] (the square lattice, the FCC (100) face, Aut μ₄); the thesis has time = the [111] spin (proof digest l. 302) and E₈ ⊃ A₂ (the (111) layer) with the E₈ = H₄ ⊕ φH₄ fold. The `ricci_sign` result is one instance (ε = −1 ⇒ the golden pair vanishes at the fixed points ⇒ nothing trapped).
Status (added 2026-10-31, `ricci_flip`, receipt `compute/receipts/2026-10-31_ricci_flip/`; **VERDICT POSITIVE** on Q1; moves to TOUCHED): every vertex the flow sheds is a fixed point of the flip, 46 / 46 over 24 levels with surgery (base rate 15.6 %): 16 at j = 0 (111), 13 at j = 1728 (100), 17 other F_p-rational j; trapped golden mass 0.599 at j = 0, 0.231 at j = 1728, 0.0075 elsewhere on the fixed locus, none at ε = −1 (forced). The flow commutes with the flip (control). Why the cut vertices are all fixed is not proved here.
Tom's further words (2026-10-31, during the run): "I think 167 is the humm of the quasi crystal lattice potentially smaller primes seem to be perturbations below the quasi crystal"; "I used to think the blackholes were smaller dimensions and only when they self assembled because hexagons can't tiles 3d that the it generated 4D space time"; "the remaind of 137 is the resonance of the quasicrystal resonancing involuting and the wave".
Bears on: H93, H90, H92, H78 (W = Frob_p on the CM points), thesis §4 (golden fold), §6 (Ricci flow), proof digest l. 302.

**H95 (added 2026-11-04, Tom's words on E. Witten, "A Note On Lattice Definition of Gauge Theories With Chiral Fermions", arXiv:2611.05051 (3 Nov 2026): "it bear everything on RH, positivity andthe operator in 4d and shows how it compresses", "did you read the lean we have a few holes and this provides the hints"; the map below is the orchestrator's reading, written before any test).**
Witten's construction read against the record. (1) The 4d operator and its compression: a 4d operator anticommuting with a grading (D_W, γ₅) is lifted one dimension (τ) with the grading as that direction's gamma matrix; reflection positivity is ψ(x,τ) ↦ γ_τψ(x,−τ) on the cylinder W × I; a negative bulk mass confines the J = +1 half to the boundary. Record: the rank-4 (2,2) edge form with W anticommuting with the CM/J grading, "the OS reflection would be the grading, not W", the 4D → 2D CM compression (`door_cascade`). (2) The partition function is |det D⁺| (positive, from D†D) × exp(−iπη) (a phase from the bulk); record: Sonin double (positive) + bracket (`cand_connes`). (3) Zero modes are a separate finite-rank factor (ε^N det′); record: the pole 2M₀M₀ᵀ, κ(Q) = 1, κ(Q on M₀⊥) = 0. (4) Spectral flow is computed by a local index density (APS); record: κ changes only through a zero crossing, "its content is where" (`kappa_resonance`), the `widen_core` hole. (5) Anomaly cancellation needs the complete multiplet; record: positivity all-or-nothing in the primes (`kerr_235`).
Status: **UNTESTED**.
Status (added 2026-11-04, no run): the "signed Sonin" form of (2) is empty: the Sonin projection is the +1 eigenspace of B = 1 − P − P̂ and the signed operator is B itself, whose trace form is the `cand_connes` spectral-shift identity (W − 2M₀M₀ᵀ − 2 log Λ·Gram exactly). Not run; the pole term is the part no function of (P, P̂) produces.
Bears on: H96, H88 (reflection positivity), H15/H16 (κ), H87 (link 5), `RH.Stitch.TransferStep.widen_core`, N1/N2 (`RH.Thesis.CC.Skel`), the horn route's gaps (`intake/raw/plans_2026-11-03/horn/Horn.lean`).

**H96 (added 2026-11-04, Tom's words: "gabriels horn buddy.." (after the orchestrator's note that `cand_connes` converged only at x = 2.99); the operational form is the orchestrator's, written before the run).**
Gabriel's horn = the cusp (finite area, infinite length). Gap 1 of the horn route (`PositivityDescends`) is the horn: each (2,3,n) trace is positive, the limit is `lim (Tr_n − g₀(h) log n)`, and `pileup_vacuous` says the diverging subtraction leaves no constraint; the `cand_connes` overlap tail (log-periodic to u ~ Λe^{−25}, depth growing with x) is the same horn met with a finite basis. Witten never subtracts at the trace level: per-mode divergences are local counterterms, positivity sits on the modulus, the bulk gives a unit-modulus phase whose triviality is an integer statement (APS index; on a cylindrical end a Levinson-type count), and a zero mode counts at ½ (footnote 15: miscount it and (2|m|)^N survives). Operational form: the threshold constant c₀ = ¼(1 − φ(½)) = ½ (φ(½) = −1) of PSL₂(ℤ)'s trace formula is a property of the cusp's zero mode (the constant term), and should appear in the dissolving ladder of `horn_dissolve` as F₀(r_k) = k at every box state, down to the first rung, at every n.
Status: **UNTESTED** (registered for `horn_levinson`, receipt `compute/receipts/2026-11-04_horn_levinson/`).
Status (added 2026-11-04, `horn_levinson`, receipt `compute/receipts/2026-11-04_horn_levinson/`; **VERDICT POS**; moves to TOUCHED): the operational form holds: F₀(r_k) = k for every box state, median c_k 0.4892 → 0.4985 (n = 96 → 256), first rung c₁ = 0.5000 at n = 192, 256 and within 0.04 of ½ for every n ≥ 8, deficit at larger r O(1/n²); the ζ part of the phase is needed state by state; no box states in the odd sector. Post hoc: horn_dissolve's Maass list misses the even form r = 24.11235; restored, the PSL₂(ℤ) side also gives c₀ = ½. Says nothing about positivity (Gap 1 untouched).
Bears on: H95, the horn route (`HornLimit`, `PositivityDescends`, `pileup_vacuous`), `horn_dissolve` (c₀ left undecided there), `door_widen`'s "Krein/Levinson recursion" (NOTES R2), `screw` (Krein's screw functions).

**H97 (added 2026-11-04, Tom's words: "I feel like the entropy will be the caanary in here that shows it", "Register it", "make it say something about positivity", "don't think just close RH with whittens insight here take a wild swing"; the operational form is the orchestrator's, written before the run).**
Entropy as the canary of positivity. Weil's form is a stationary (Toeplitz) form in the log variable: W(g, h) = ∫∫ g(u)h(v) D(u − v) with D = the archimedean kernel + 2cosh(t/2) (the pole) − Σ Λ(n)n^{−1/2}(δ_{log n} + δ_{−log n}). On the span of lag-δ translates of one bump it is a Toeplitz matrix, and the Levinson recursion gives positivity exactly: the span up to support L is positive definite ⟺ every reflection coefficient |γ_k| < 1 ⟺ every prediction error E_k > 0; log det = Σ log E_k is the Gaussian entropy, log E_k its rate. Witten's reading: an eigenvalue reaches 0 only through |γ_k| = 1 (a zero mode; η jumps), so the negative-square count is an index. Under RH the Toeplitz symbol is the zero measure Σ_γ δ_γ (a line spectrum): E_k > 0 for every k and E_k ↓ 0 (Szegő's entropy is −∞: the process is deterministic); an off-line zero adds a kernel 2cos(γt)cosh(βt), which eventually forces some E_k ≤ 0. The canary: the entropy rate log E_k warns before the crossing.
Status: **UNTESTED** (registered for `weil_levinson`, receipt `compute/receipts/2026-11-04_weil_levinson/`).
Status (added 2026-11-13, `weil_levinson`, receipt `compute/receipts/2026-11-04_weil_levinson/`, run 2026-11-04/05 and written up 2026-11-13 from the stored files; **VERDICT NEG for the canary K as registered, P positive**; moves to TOUCHED): ζ's Toeplitz form keeps every E_k > 0 up to x = 54.6 at δ = 0.05 and 0.1 (sign confirmed by `eigvalsh` to 54.6 at δ = 0.1, to 17.3 at δ = 0.05); the comb × 1.01 loses positivity at x = 2.59 / 2.72, × 0.99 at 2.86 / 3.00, primes {2, 3} only at 5.47 (the registered windows); before each crossing the control's entropy rate is never e² below ζ's (largest fall 0.31, one lag before), so no lead. Post hoc: each control equals ζ until its changed prime's term enters the lags, and positivity is lost zero to seven lags later (prime 5 removed: at the first or second lag that sees log 5), so the primes-{2, 3} control left no room for a lead; in the recursion |γ_k| < 1 ⟺ the new lag T(k) lies within E_{k−1} of the value predicted from the lags below, and removing prime 5 moves T(30) by 76 half-widths. Not tested: a canary with another threshold, or controls that differ from ζ over many lags; the late slope of ζ's entropy rate (the two δ disagree).
Status (added 2026-11-13, Lean and a reading of the stored data; status unchanged): the parity of the failure, from the stored columns: the comb × 1.01 is lost in the even sector, the comb × 0.99 and the missing prime 5 in the odd sector, the other sector still positive (γ_k < 1 is the even sector, γ_k > −1 the odd one). In Lean, intake `plans_2026-11-13/levinson_step/` (`RH.LevinsonStep`, standard axioms): the Weil form on functions that need not be even, translation invariant, the sum of its two sectors; Levinson's step `statPos_iff_cross` (given positivity at length L on two translated copies, positivity at L' < 2L is the Cauchy–Schwarz inequality between them); the door `riemannHypothesis_of_oddPos_three_of_cross`. Same strength as the leaf.
Status (added 2026-11-13, `prime_innovation`, receipt `compute/receipts/2026-11-13_prime_innovation/`; **VERDICT MIXED**; status unchanged): in exact arithmetic the float64 reflection coefficients of `weil_levinson` were right; the lags below an integer n fix an interval for the weight at log n that contains the true one at all 27 positions tested (n ≤ 24), closed by the even sector above and the odd sector below every time, the true weight in its middle (p between −0.24 and +0.29), under 1% wide from n = 7 on; the interval of one prime narrows as the window extends past it (n = 5: 8.5e−3, 4.8e−4, 6.8e−8 at three reaches), so a prime's weight is pinned by the lags after it (bears on H30, "they come together and proof it collectively"). Per step |γ| ≤ 0.225; C4 failed as registered (a one-lag reference value), the bisection confirmed post hoc.
Bears on: H96, H95, H77 (the thesis's entropy-growth constant), `widen_core` (one integer widening = more Toeplitz lags), `door_widen` NOTES R2, `screw`, `kappa_resonance` (κ an integer).

**H98 (added 2026-11-07, Tom's words: "we use rank 2 a lot, did you read the paper", "did you yera the collpase of the elliptical curve", "there is a lot of similarity pole flips and stuff", "The± plane split", "we have spliiting asa well", "Yes, register it"; the reading below is the orchestrator's, from the source, before any test).**
The ± plane switch of *Z is Diophantine in Q* (elliotglazer/diophantine-z-q @ 5856286a57fb, `manuscripts/quartic_v8.tex` blob 4eda7af1, §"The two limits and determinant transfer", lemmas "One new prime detects two classes" and "Derivative local conditions and determinant-preserving switch", TeX l. 4773–5135; an AI-produced manuscript, not peer reviewed, none of it in Lean). There: a conjugation τ (J² = 1, det J = −1) splits a rank-4 representation as W₊ ⊕ W₋, each rank 2, non-isomorphic (τ acts by J and −J). At each new inert prime the local cohomology is a finite plane F and a singular plane S, both isotropic, with cross pairing ε·e₂(x, Jy); with J's eigenvectors e±, H₊ = F(e₊) ⊕ S(e₋) and H₋ = F(e₋) ⊕ S(e₊) are orthogonal nondegenerate symmetric hyperbolic planes whose only isotropic lines are the two axes. The engine is a global duality (Nekovář 6.3.3–6.3.4): the localization image U is its own annihilator, U = U⊥, and stable under the signs, so U± is one axis of H±; the paper says isotropy alone would not suffice. Hence adding a prime changes the space by an exact count (the relaxed image is the finite plane; switching to the singular plane lowers the dimension by 2) and preserves the determinant valuations. A prime detecting classes of both signs is found by polarization: if the product of the two finite coordinates vanished at every element, Q(x + y) − Q(x) − Q(y) would kill their span. Ours, sealed: the Fricke split of the Hodge hypothesis (`NaturalHodge.NatData.hodgeHyp_iff_split`, `natural_iff_even_odd`; level 167: `finite167_even_hodge`, `finite167_odd_neg`), no cross-parity coupling (`WeilParity.weil_parity_split`), the hyperbolic swap (`DoorCascade.qHyp_Wswap`, `qHyp_isotropic_of_W_invariant`, `Wswap_Sgrade_anticomm`), rank-2 detection as no negative plane (`Hodge.hodgeHyp_iff_index_le_one`, `BrandtTower.pen_gram_noNegPlane`, `Bridge.VisibleZeros.offline_pair_negPlane`), E[ℓ] of rank 2 (`Wiring.finrank_torsion_eq_two`). Differences: their sign planes have signature (1, 1) and the argument is about Lagrangians; ours is Lorentzian (one photon direction, the rest ≤ 0); every window is Fricke-fixed (`NaturalHodge.frickeW_eq_of_isWindow`), so the odd half is empty for ζ's windows and carries content only through `OddSectorPositive ∧ OddPolarisation` (`oddLinear_iff`); no sealed statement derives U = U⊥ from a duality (`qHyp_isotropic_of_W_invariant` gets isotropy from positivity plus swap-invariance). What it points at: `widen_core` has the paper's shape: `weilForm_succ_eq` keeps the form fixed from level n to n + 1 on level-(n + 1) windows, and only the window space grows, as their relaxed space grows by the local plane at a new prime. The missing piece would be a global duality on windows making the new directions a Lagrangian of a hyperbolic plane, so that the negative-square count (κ, C1) is held by an exact count rather than by positivity from outside.
Status: **UNTESTED** (registered for `zq_switch`, receipt `compute/receipts/2026-11-07_zq_switch/`: with the window span fixed, is the change of Connes's semilocal Sonin double on adding one prime local and of rank ≤ 2).
Status (added 2026-11-07, reading note, not a test; Tom: "write the proposal then a another round of digging please", "you have lean mcp rememebr as well"): (i) the involution that splits our space is the additive Fourier transform 𝓕 on the even functions where windows act through ϑ(g), not Fricke: on even Schwartz functions 𝓕(𝓕 f) = f, and `IsSonin l ξ → IsSonin l (𝓕 ξ)`, both kernel-checked at the pin with `lean_run_code` (Mathlib `Continuous.fourierInv_fourier_eq`, `Real.fourierInv_eq_fourier_comp_neg`, `SchwartzMap.fourier_coe`; not filed), so Sonin's space is S₊ ⊕ S₋ and the Sonin trace splits into two sector traces; (ii) by hand, not checked: 𝓕ϑ(e^w)𝓕⁻¹ = ϑ(e^{−w}), so ϑ(g) commutes with 𝓕 exactly when g is even in w, i.e. Fricke-fixed (`frickeW_eq_of_isWindow`): our windows act diagonally on the ± split as the paper's index-two subgroup does on W₊ ⊕ W₋; (iii) the paper's one-sign case (l. 5149–5162: if only V₊ occurs, the first switch gives sign dimensions (s − 1, 1) at the same total, and the next switch lowers the total by two) and its terminal rank one (finitely many switches leave dimension one) read against `kappa_resonance` (κ = 1 at every L, the one negative square the pole's mirror mode): our photon direction would be their terminal class.
Bears on: C1 (H15, H16: κ conserved, the primes where it could change), H35 and C3 (the Fricke parity), H80 (the signature-(1, 1) swap reading, NEG for the shells), H97 (one widening = more Toeplitz lags), `widen_core`, `widen_core_iff`, `weilForm_succ_eq`, `DoorCascade`, `NaturalHodge`.

**H99 (added 2026-11-07, Tom's words: "its almost like the zerta function is the quardratic with bumps fro the qausi crsytal", "anything pentagonal in it", "we have 23,4 in our thesis you should look at both", "yeah or phi scaling/splitting", "what about the sqr 3", "Yes, write both"; the operational form is the orchestrator's, written before any test).**
ζ as a quadratic with quasicrystal bumps. On a window the Weil form is a smooth quadratic part (the archimedean kernel, `archPart`) minus point masses at log pᵏ (the prime comb); RH is that the bumps never outweigh the quadratic on photon-free windows. The bumps (log pᵏ) and the zeros (γ) are Fourier-dual, and under RH both are discrete with the zeros on the real line: a one-dimensional Fourier quasicrystal (crystalline measure). Literature named from memory, statements not checked: Dyson's suggestion (2009, "Birds and Frogs") to classify one-dimensional quasicrystals and find ζ among them; Kurasov–Sarnak (2020), crystalline measures from stable (Lee–Yang type) polynomials; Olevskii–Ulanovskii, the positive ones with unit masses. In our Lean the same shape appears rung by rung of the 2cos(π/n) ladder (H91): the (2,3,4) kernels carry √2 (`ellipticKernel_four`, `nhKernel_two_four_sub_two_three_closed`, whose difference is a smooth r·tanh(πr)/24 plus bumps cosh(πr/2)/(4√2) − cosh(πr/3)/(3√3) over cosh(πr)), the (2,3,5) kernel carries φ⁻¹ (`ellipticKernel_five`), √3 is the (2,3,6) rung. φ-scaling: by `fourier_comp_div` (intake `sonin_fourier/ThetaFourier.lean`) the Fourier transform turns scaling by φ into scaling by φ⁻¹ = φ − 1, so the sum and difference of the two scalings are a Fourier ± pair (by hand, not in Lean). The record against φ as a weight: `kernel_ineq_not_eventually`, `golden_cx`, `pentagonal_rows`, `FifthFrequency` / `FieldWall` (all NEG); `phi_spiral` MIXED.
Status: **UNTESTED** (the rung-by-rung form is registered as `zq_switch` Amendment 1, arms A (ℚ(√2)), B (ℚ(√5)), C (φ scaling / splitting), D (ℚ(√3), ℚ(√−3)), receipt `compute/receipts/2026-11-07_zq_switch/`).
Bears on: H77 (the thesis's comma / prime quasicrystal), H91 (the 2cos(π/n) ladder), H92, H90 (the φ spiral), H57 and H58 (the quasicrystal pentagonal, the golden pair), H98 (the ± switch), the Lee–Yang doors (`RH.ConnectLeeYang`, `RH.LeeYangHurwitz`), `RH.Golden.goldenRH`.

**H100 (added 2026-11-07, Tom's words: "okay now review this https://github.com/openai/math/blob/main/preprints/Electromagnetic-tails-and-the-Kerr-Newman-Penrose-inequality-October-5-2026/paper.pdf the lean and our lean and I think there is a connect in th eopen door", "yeah I think space time is tiny kerr extreaml balck holes that exist in dimensions e.g. myers perry they pack in a lattice like dimensions on dimension..", "Yes, register it", "and chase it test it.. we have a lock of stuff in kerr and arch", "we have the lean mcp"; the operational form is the orchestrator's, written before any test of the hint; the dictionary it rests on was checked the same day, before the hint, with `lean_run_code`, and is saved as intake `openai_knp/Dictionary.lean`).**
Spacetime as extremal black-hole cells packed in a lattice, dimension on dimension, read through the radial dictionary of OpenAI's "Electromagnetic tails and the Kerr–Newman Penrose inequality" (2026-10-05; intake `openai_knp/`, no Lean of its own). In the window variable w = log r with u = r^{−1/2}φ(w): the 3D radial Laplacian is −d²/dw² + ¼ (the operator `poleMoment`'s docstring names); Kelvin inversion through the horizon sphere is φ(w) ↦ φ(−w), the evenness of `IsWindow` and `NaturalHodge.frickeW`; the Robin condition that makes the horizon marginally trapped is φ′(0) = 0; Schwarzschild 1 + 1/r is 2cosh(w/2), its legs e^{±w/2} are u = 1 and u = 1/r, and `poleMoment` pairs with the 1/r (mass) leg. Reissner–Nordström at every charge is R(w)²(dw² + dΩ²) with areal radius R = m + 2a·cosh w, a = √(m² − Q²)/2, even in w; extremality a → 0 makes the throat an infinite cylinder, trading the reflection w ↦ −w for translation in w (dilation). In ℝⁿ the s-wave operator is −d²/dw² + ((n − 2)/2)², so ζ's ¼ is n = 3. What the hint points at: (i) the "Kerr involution" of H34 as Kelvin inversion through the horizon, which on windows is `frickeW`; (ii) the archimedean kernel as the extremal throat's own spectrum; (iii) the packing as Majumdar–Papapetrou / Myers (1987) arrays of extremal charged black holes (vacuum Kerr does not pack: no stationary two-Kerr equilibrium, Neugebauer–Hennig; named from memory, not checked), whose lattice potential is the lattice's Epstein zeta at s = (n − 2)/2, against the sealed ladder (`DLadder.ZE8_eq_zeta`, `CascadeBridge`, `DimensionCollapse.rh_iff_e8Lines`, `rh_iff_d4Lines`); (iv) a level-x window as a field on a near-extremal throat of length log x, `widen_core` as a step toward extremality.
Status: **UNTESTED** (corrected 2026-11-07: this line first named a proposal `dag/plans/2026-11-07_extremal_throat.md` that was never written; no proposal and no receipt exist for H100).
Bears on: H34 (the "Kerr involution", the archimedean place), H94 (Kerr geometry, packing, E₈), H92 (spacetime as a crystal), H98 (`frickeW_eq_of_isWindow`, the Fricke split), H99 (`archPart` the smooth quadratic), `widen_core`, `RH.Thesis.Kerr` (`gammaFactor_polar`, `rsTheta_hasDerivAt`), `RH.Thesis.Throat`, `RH.DigammaSeries`, `RH.DLadder`, `RH.CascadeBridge`, `RH.DimensionCollapse`, the thesis note `RHClose/KERR-VACUUM-BRIDGE-2026-09-06.md` (MP-half; "no inspected source constructs that physical model or connects its perturbations to zeta").

**H101 (added 2026-11-07, Tom's words: "a folded photon is a gluon fliping blackhole", "no its actually space time are tiny kerr black holes", "Yes, register them"; the operational form is the orchestrator's, written before any test; an earlier reading of the first line, with the cusp as the black hole, was set aside by Tom's second line).**
The photon at rung D, folded down the rungs, in H100's lattice of tiny Kerr cells. Kernel-checked the same day (intake `fold_rungs/EisensteinPoint.lean`, standard axioms): the rung function `M_D` is the Hecke `L`-function of the Eisenstein series `E(·, s)` at the real point `s = D/4` (`rungM_eq_eisL`); the photon is `s = 1` at rung 4, Casimir 0 (`eisCasimir_four`); RH is that every Eisenstein point `s = D/4`, `D ∈ (2, 4]`, has no zero on its central line (`rh_iff_eisenstein_points`). The functional equation `E(·, s) = φ(s) E(·, 1 − s)` pairs each Eisenstein point with its flip `1 − D/4`; the fold carries the pair together, and they meet at `s = ½` (rung 2), where classically `φ(½) = −1` and `E(·, ½) = 0` for `PSL₂(ℤ)` (not in Lean; `norm_phi_critical` gives only `|φ| = 1` on the line). Reading: a folded photon is a cell whose two flipped copies meet at the fold; per Tom the cells are the tiny Kerr black holes of H100 (each an archimedean throat, `RH.Thesis.Kerr.gammaFactor_polar`), not the cusp. "Gluon" is given no operational form here.
Status: **UNTESTED**.
Bears on: H100 (spacetime as tiny extremal Kerr cells), H14 (the photon), H94 (the flip as the mechanism), H34 (the Kerr involution), `RH.FoldOrbits` (`rungRefl`, `RungDefinite`, `rungDefinite_iff`), `RH.Paths.Scattering` (`phi_mul_one_sub`, `norm_phi_critical`), intake `fold_rungs/EisensteinPoint.lean` and `fold_rungs/EisensteinRung.lean`.

**H102–H106 (added 2026-11-17 from a read of `new-physics/fresh_start/` (87 notes, 2026-05-21 … 06-09) against `thesis_final/14_number_theory/` (`README.md`, `proof_classical_rh.md`) and this record; Tom's words: "see if there is any number theory and stuff I had worked out for RH that could be useful that got flattened or disproved in thesis final", "or open doors just see a lot of this was numerology but it lead us here and may give us a hint", "so putting stuff in hints is a good idea". Each entry is a fresh_start thread whose number-theoretic core the thesis kept or sharpened and which this record had not taken in (zero hits in `dag/STATE.md`, `LIVE_PROOF.md`, this register, `compute/INDEX.md`). The readings are the orchestrator's, written before any test here.)**

**H102. Mazur's Eisenstein congruence on the Brandt levels: the photon is glued to the cusp lattice with index numerator((p − 1)/12).** fresh_start/48 read the prime 691 (B₁₂, Ramanujan's τ ≡ σ₁₁ mod 691) as numerology; the thesis turned the thread into Mazur's theorem on its own Brandt lattices (`thesis_final/14_number_theory/proof_classical_rh.md` §23, receipts 096, 096b): at prime level p the index of ℤ·photon ⊕ (cusp lattice) in the integral Brandt module is n_p = numerator((p − 1)/12) (Mazur 1977; Emerton 2002 for the theta/Brandt side). Measured there by Smith form at p = 167, 197, 263, 349, 431: n_p = 83, 49, 131, 29, 215. At 167, 83 is prime, and the congruence a_ℓ ≡ ℓ + 1 mod 83 is carried by orbit-b (the degree-12 Hecke field, its unique prime of residue degree 1 above 83) and by no golden (orbit-a) form. n_p ~ p/12 grows without bound up the tower. Here the photon and the cusp part are only ever separated metrically: the Hecke-Laplacian clip is `B`-orthogonal to the photon (sealed `RH.RicciHorth.B_heckeClip_H`), a Gram of level vectors gives values of `L` and not zeros (§7 of `dag/STATE.md`). The 83 already in the record (the projector entry 3/83 of the thesis's receipt 366 in `dag/STATE.md` §7) comes from the same place: n_p is the numerator of the Eichler mass (p − 1)/12 = 83/6. What the hint points at: an integral coupling between the photon (where `ζ` sits, sealed `RH.CascadeBridge.photon_carries_zeta`) and the cusp sector that no metric statement sees, growing with the level. The thesis's frame is Mazur–Wiles (Eisenstein congruences up a tower are how the cyclotomic Main Conjecture, the one proved zero-location theorem about `ζ`, p-adic, was closed). It names the missing step "an archimedean Eisenstein ideal". Against: congruences are p-adic technology; no archimedean lift is known (the thesis says so); the index is Mazur's theorem, so a check on our levels adds no content by itself. Lean candidate (not a node): n_p as a `decide` certificate on the sealed `RH.FillM8` matrices at the 58 certified levels `11 ≤ q ≤ 293`.
Status: **TOUCHED** (2026-11-17, `intake/raw/plans_2026-11-17/eisenstein_congruence/`, quick tests (`scratch/eis_index.sage`, `carrier_fricke.sage`, `carrier_angles.sage`, `door_scan.py`) and Lean `RH.FillM8.BrandtCert.Eisenstein`, 80 theorems, no `sorry`, standard axioms). On the sealed `RH.FillM8` matrices at all 58 certified levels `11 ≤ q ≤ 293` the index of ℤ·photon + (cusp lattice) is numerator((q − 1)/12) with cyclic quotient: proved in Lean, in general as the photon's degree (`index_photonLattice`, `quotient_photonLattice`) and per level by `decide +kernel` (`mazur11` … `mazur293`); at 167, 197, 263 it is the thesis's 83, 49, 131. The cusp lattice holds `w = N·e₀ − v` with `T₂w − 3w ∈ N·(cusp)` and `w` nonzero mod every prime of N (`eisenstein_congruence`): the lower half of Mazur's theorem for ℤ[T₂] on this lattice; Mazur's equality (no deeper congruence) is not proved. The index itself is the Eichler mass formula plus which elliptic classes occur. Carriers (Sage, ℓ = 2, 3, 5, 7): at 167 only the degree-12 orbit, at the unique residue-degree-1 prime over 83, as the thesis found; 197 → 7² on the dimension-10 orbit at one prime; 263 → 131 on the dimension-17 orbit; one carrier orbit per prime at every level (113 at r = 2 the exception); at every level with an odd r the carrier lies in the `fr = +1` part. The carriers' Satake angles at 2 follow the Plancherel law (KS √n·D = 1.21 on 471 angles), so choosing forms by the congruence gives the Brandt-sites route nothing. No door: of the 793 doors, equivalences and open statements none has a hypothesis over ℤ (an index, `ZMod`, a congruence); every Brandt-facing hypothesis (`RH.BrandtSites` `hconv`, `RH.TowerLimitRealisation` `orth`/`weil_eq`, `RH.Thesis.BornHeight` `split`, `RH.RicciHorth` `hbanach`, the Gram doors) is over ℝ or ℂ, where the index is forgotten. The door written for it (Tom: "Yes, write it"): `rh_of_congruence_banach`, the sealed Brandt–Banach door `RH.Plans.DoorWiden.rh_of_brandt_banach` with its vectors in the span of the congruence vectors over the modulus (the classes' cusp components); `horth` discharged (`congrU_orth`), `hbanach` open and carrying all the content; the index and the congruence mod N are not used by it. The file is sealed whole as `Vendor/Whole/Nov17/EisensteinIndex.lean` (Tom ran `scripts/seal_whole.py seal EisensteinIndex`).
Bears on: the Brandt sites and couplings route (`RH.BrandtSites`), the tower limit (`RH.TowerLimitRealisation`), the photon (H14, H93), the Born–height route (`RH.Thesis.BornHeight`), §7's "Gram gives values of `L`".

**H103. The Leech and Barnes–Wall locks: at every zero of `ζ` in the strip, the lattice's Epstein zeta equals its cusp `L`-function times a Bernoulli constant.** From Θ_Λ = E₁₂ − (65520/691)Δ (Leech, the same 691), with Z_Λ the Leech Epstein zeta in the normalisation of receipt 202: ζ(s)ζ(s − 11) = L(s, Δ) + (691/65520)·Z_Λ(s); on 0 < Re s < 1, ζ(s − 11) ≠ 0 and L(s, Δ) ≠ 0 (the thesis's Lemma A: reflect s ↦ 12 − s into Re > 11, where the Euler product of Δ converges absolutely already by Hecke's bound τ(n) = O(n⁶); Deligne is not needed). So in the strip ζ(s) = 0 ⟺ Z_Λ(s)/L(s, Δ) = −65520/691, and RH ⟺ that level set lies on Re s = ½. The 32-dimensional rung is the same with 3617 (B₁₆): Θ_{BW₃₂} = E₁₆ − (16320/3617)·E₄Δ, carrying ζ(s)ζ(s − 15). Verified in the thesis at the zeros to 10⁻²⁹ (receipts 202, 203, `thesis_final/13_engagements_open_conclusions/202_leech_691_lock.sage`, `203_bw32_3617_lock.sage`). Here the photon's constants stop at the constant term (intake `plans_2026-11-12/breathing_ladder/NOTES.md` §5.1: 12, 240, 480, 65520/691 are 2/ζ(1 − k)); the sealed `RH.Plans.DLadder.ZE8_eq_zeta` is the E₈ rung, where weight 4 has no cusp form and so no lock. What the hint points at: a door whose pieces differ from every door here (a positive lattice sum, a Deligne-tempered cusp `L`-function, the photon ζζ), with the level-set condition as its open input. Against: it is the theta identity rearranged; it holds at every zero by construction; nothing in it pushes the level set onto the line; Δ's `L`-function and the Leech Epstein zeta are not in Mathlib (the Leech shells are, `Theorems/Thm_Thermo47_leech_shells.lean`).
Status: **TOUCHED** (2026-11-17, `leech_lock`: intake `plans_2026-11-17/leech_lock/LeechLock.lean`, `RH.LeechLock`, 64 theorems, no `sorry`, standard axioms; quick test in its `scratch/`, no receipt). The door is built for both locks, onto the sealed `RH.riemann_hypothesis_of_zeta_ne_zero`: `riemannHypothesis_iff_leechLockSum`, `riemannHypothesis_iff_bwLockSum` (RH ⟺ the zero set of Z + c·L(f) in the strip lies on Re s = ½; no hypothesis) and `riemannHypothesis_iff_leechLock`, `riemannHypothesis_iff_bwLock` (the level set Z/L(f) = −65520/691, −16320/3617; given L(f, w) ≠ 0 on Re w > k − 1, the Euler product's region by Mordell's multiplicativity, the one input not in Mathlib and not RH-strength). Proved from Mathlib: the coefficient identity r(n) = c(σ_{k−1}(n) − a_f(n)) for every n, the Dirichlet identity and its continuation to ℂ ∖ {0, 1, k}, ζ(s − (k − 1)) ≠ 0 in the strip, Λ(f, k − s) = Λ(f, s), Lemma A given the Euler region, and that Θ is the only level-one form 1 + 0·q + … of its weight (so the sealed `RH.LadderRing.leechForm` is Θ_Λ, `leechForm_eq_thetaLeech`, and the frozen `Thermo47.leech_shells` are its q¹ … q⁴ coefficients, `leech_coeff_thermo47`). The open input is the level-set condition, RH itself; nothing in the door moves the level set. The locks hold at ρ₁ … ρ₁₀ to 2.5·10⁻²¹ (Leech) and 1.7·10⁻²³ (BW₃₂) at 40 digits; at Re s = 0.7 the ratio misses −c by 17–32%.
Bears on: the photon constants (breathing ladder §5.1), `RH.CascadeBridge`, `RH.Plans.DLadder`, `CKMRVd32` and `BW32Rootless` of the ported thesis Lean (`LIVE_PROOF.md`, 2026-10-24 entry), H100 (lattice Epstein zetas).

**H104. The photon-free minima λ(x) are a frame bound of the zeros on the window.** fresh_start/77 (the 032 audit, 2026-06-09, kept in `thesis_final/14_number_theory/README.md` "THE METHODOLOGICAL FINDING"): at heights where the zeros are known, the windowed Weil form on pole-free test functions is the sum of squares Σ_γ |ĝ(γ)|²; the evaluation matrix ĝᵢ(γ_k) of a low-frequency family is graded like a Vandermonde (singular-value ratios 7·10⁻⁹ … 9·10⁻¹³ there), so a family's minimum measures the family's geometry against the zeros and is not evidence of positivity. The thesis's own "margin law" λ^{−0.90} died of this (and of a quadrature error). For this record: `dag/STATE.md` §3's ladder λ(3) = 9.5·10⁻⁴ … λ(10) = 1.4·10⁻³⁶ (`2026-11-15_photon_lock`, `2026-11-01_widen_budget`) is, by the explicit formula, the lower bound of Σ_γ |ĝ(γ)|²/‖g‖² over even g on [−a, a], a = (log x)/2, with ĝ(±i/2) = 0: the lower frame bound of the exponentials e^{iγw} on the window, cut by the pole constraint. For the Legendre basis of `widen_budget`, ĝ for P_{2k}(w/a) is 2a(−1)^k j_{2k}(at) and the pole vector is 2a·i_{2k}(a/2), so this is computable from the zeros alone. What the hint points at: why each level needs its own certificate (§3) and how small its margin must be, read from the zeros' positions; which zeros carry each λ(x) (the minimiser's |ĝ(γ_k)|² per zero); and whether the `photon_lock` ratio 16/25 is a property of that sampling problem. The agreement of the two sides is not the test; it is an identity (the record's `level_explicit` check, zero side = prime side to 3·10⁻¹³, `LIVE_PROOF.md`). The test is the decomposition. Against: it presupposes the zeros on the line up to the height used, so it explains margins and proves nothing; the minimiser's tail beyond the zeros used needs its own bound.
Status: **TOUCHED** NEG for the proof (2026-11-17, `intake/raw/plans_2026-11-17/zero_side_minima/`, quick tests, no receipt: the registered run `2026-11-17_zero_side_minima` was stopped on Tom's word, "not just test this in lean this s not what you were suppsoed to do"; no Lean). The reading holds and is already sealed: the form on a window is the on-line zero sum plus the off-line sum (`RH.EFBridge.weilForm_eq_onLine_add_offLine`; RH ⟺ the off-line sum vanishes on every pole-free window, `RH.EFBridge.riemannHypothesis_iff_offLine_zero`, on the objects of `RH.Thesis.Transfer.PFLevel`), so computing λ(x) from the zeros assumes the open input and reduces nothing. Measured (zeros 1–3000 and the smooth density above, plus the resonant term n = x at prime powers; to 8·10⁻⁶ of widen_budget at x = 3 … 10, J = 60, 80): zero 1 carries (3 … 15)·λ of λ, annihilated, not dominant; the weight sits near height 4πx, on tens to hundreds of zeros (90% on 31 … 423 at x = 3 … 12); the full form's two lowest states tend to Riemann's Φ and Φ″ orthogonalised (overlaps 0.99956, 0.9975 at x = 10), so photon_lock's q tends to q∞ = 1/(1 + r²) = 0.6412, r = (¼ + ⟨t²⟩)/√(⟨t⁴⟩ − ⟨t²⟩²) over Ξ(t)²dt, not 16/25 (q > 16/25 at x = 11, 12); λ(x) ≈ 220·Φ(½ log x)⁴ ≈ x⁹e^{−4πx} (fitted on x = 4 … 10, predicts 11, 12 within 13%; a fixed-band Slepian law misses by 10⁴ … 10⁶); λ at J = 160 is 1.6 … 6.7% below photon_lock's J = 80 at x = 6 … 10, so `dag/STATE.md` §3's values are not resolved in the basis past x ≈ 5. None of this is on `dag/STATE.md` or `LIVE_PROOF.md` until a receipt repeats it (generator and proposal committed). Its only hook is the null-kernel route of `plans_2026-11-17/real_axis_door/` (ground state ≈ cut Φ), which needs Lean (∫Φ(u)e^{zu}du = ξ(½ + z)), not these numbers.
Bears on: `dag/STATE.md` §3 and §7 (the lock, the exchange rate `2026-11-15_photon_inheritance`), §9 (the `ℚ(i)` level-6 certificate search), `RH.Stitch.TransferStep.widen_core_iff`, the prolate negatives (`2026-11-12_prolate_harmonics`, `2026-11-12_sturm_commutator`).

**H105. The prime side must be multiplicative: per-prime squares overdraw by about 1.8·e^L, and the deficit at one prime is a 2 × 2 pole block.** fresh_start/77 receipt 033 (kept in `thesis_final/14_number_theory/README.md`, "Receipt 033 — the supercharge residual map", and §13 of `proof_classical_rh.md`): A_λ = B − T_P − A_∞, B the rank-2 pole pair e^{∓y/2}, T_P the Λ(n)n^{−1/2}-weighted shifts. With per-prime squares subtracted (A = R + Σ d_n†d_n, identities to 10⁻¹¹), at one prime (λ² = 2.5) the residual is positive semi-definite off the pole plane, the whole deficit sitting in the 2 × 2 pole sector. From two primes on, the additive assembly Q = ⊕_p d_p ⊕ a_∞ overdraws by ≈ 1.8·e^L (the Mertens diagonal against the boundary's single budget), so the prime part has to enter as an Euler product, paying the diagonal once. The thesis then matched the two numbers to Connes 1999 (the rank-2 pole correction, C ⊕ C(1)). Here the multiplicative side is already in Lean: the Grassmann determinant `eulerDet` and the Euler-completed level kernel (intake `plans_2026-11-14/sections/SectionsLevel.lean`, `pfLevel_of_grass_completion`, `riemannHypothesis_of_grass_completions`; H27; the Ward-corrected product converges, `2026-11-14_ward_sections`). The one-prime consequence (photon-free positivity at x = 2.5) is covered by the sealed level-7/2 theorem; the residual statement itself (R ≥ 0 off the pole plane after the squares) is not in the record. What the hint points at: two calibration numbers for the sections door's missing rule for the far frequencies (its NOTES: "the determinant's own completion is not nonnegative, by hand at level 3"). Any completion has to refund the ≈ 1.8·e^L off-pole overdraft and close the pole 2 × 2 at every level. Against: the 1.8·e^L is from a float engine of the same night whose margin law was later retracted for quadrature error (H104); the overdraft itself was not re-run on the corrected pipeline.
Status: **TOUCHED** NEG for the inference (2026-11-17, receipt `2026-11-17_additive_overdraft`, INCONCLUSIVE by its rule on a control tolerance of mine, NEG without it; `intake/raw/plans_2026-11-17/additive_overdraft/`; Lean `RH.Sections.weilForm_ge_of_grass_completion`, no `sorry`, standard axioms). On this record's exact form (Legendre, both parities, `J = 60`, 60 digits), with the 2 × 2 block read as (even sector on `cosh`, odd sector on `sinh`, where `weilS`'s pole term is `−2s²`): the one-prime claim holds at `x = 5/2` (off-pole residual `+0.042` even, `+0.391` odd; block `(+0.082, −0.456)`) and fails from `x = 2.599` with the same prime; the overdraft exists but is the per-power squares' occupancy at the window edge, `0.81–1.01 × ψ½(x)` with `ψ½(x) = Σ_{n<x}Λ(n)n^{−1/2}`, not a `1.8·e^L` law (`−R⊥/√x` rises `0.47 → 1.55` over `x = 4 … 100`); entering each prime as its whole Euler factor refunds nothing (on the window the same form; on the line a whole factor bottoms at `−2 log p/(√p − 1)`, sealed `Ex_zero`; with its far tail free one prime still needs `log p/√p`, `Σ_p δ_p ≥ ψ½(x)`); one diagonal shared by all primes refunds `17–34%`, mostly the coherent mode that is the photon direction (overlap² `0.86 → 0.995`), and no such residual closes. The sections door's photon weight is pinned: a completion of `Ex` at level `x` forces `κ ∈ [κ_min, κ_max]`, `2 − κ_min = 8.5·10⁻⁸, 1.1·10⁻¹², 1.3·10⁻¹⁷` and `κ_max − 2 = 1.3·10⁻³, 3.6·10⁻⁸, 6.7·10⁻¹³` at `x = 3, 4, 5`; the far frequencies are the positive extension of the level's own form (Krein, cited) and carry nothing the level does not.
Bears on: H27 (Grassmann), the Sections route, the level certificates (`riemannHypothesis_of_magicP`), §7's "the step is not a pointwise kernel comparison".

**H106. Gross–Keating intersection numbers as the unconditional positivity for a height.** fresh_start/77 Route I (the function-field Hodge-index proof transplanted to the photon's home variety: an O(2,32) Cartan line carrying ζ(s)ζ(s − 15) on the rootless BW₃₂), kept in the thesis as "Step 4 (tempered at v = 167 via Gross–Keating), resolved 2026-06-10" (`thesis_final/14_number_theory/README.md`) and as the positivity leg of its "Arakelov Eisenstein ideal" (`proof_classical_rh.md` §24.2). Gross–Keating 1993 compute the local intersection numbers of Hecke correspondences on products of modular curves and find them ≥ 0. Here the Born–height route asks exactly for "a positive height (Gross–Zagier) on every window" (`RH.Thesis.BornHeight.nonempty_construction_iff`), and the Hodge index condition is a sealed equivalent of RH. What the hint points at: a source of unconditional local positivity for the height half of a `Construction`. Against: local nonnegativity is not global positivity, and the global height pairing's sign is the RH-strength part. BW₃₂'s Epstein zeta is again a lock (H103). Gross–Keating 1993 is not in `literature/`.
Status: **TOUCHED** NEG (2026-11-17, `intake/raw/plans_2026-11-17/gross_keating/`, Lean `RH.GrossKeatingHeight`, no `sorry`, standard axioms; no computation). Gross–Keating cannot supply the height half. A Gross–Keating-type statement (`GKType`: local multiplicities ≥ 0, their `log p`-weighted sum an Eisenstein coefficient) gives the Born–height door only the sign of its coefficients (`GKType.eisCoeff_nonneg`), and in a `Construction` that sign is free: `height_psd` is met by the form `y·z` on `ℝ`. Everything is in `split`. For any Born half `b`, a height half exists iff `‖b x g‖² ≤ weilForm x g` on every pole-free window (`heightHalf_iff`); with `b = 0` that is the sealed `WeilHodgeIndex` (`heightHalf_zero_iff`), so RH. Door `riemannHypothesis_of_gkHeight` (through the sealed `riemannHypothesis_of_construction`): its open input, a map from windows to cycles writing `ζ`'s Weil form as a Born square plus weighted GK coefficients, is RH (`nonempty_gkHeight_iff`; with no Born half and one positive coefficient, `gkSplit_noBorn_iff`). Local against global, in Lean: nonnegative entries in an indefinite form (`hyp_hodge`, the Hodge signature (1, 1)); in the function-field model every fixed-point count is ≥ 0 for every eigenvalue in `[1, q]`, and only the Castelnuovo–Severi bound forces `√q` (`pointCount_nonneg`, `eq_sqrt_of_castelnuovo_one`). The thesis's Step 4 is a vanishing at the ramified place (rootless ⇒ norm-2 Whittaker derivative 0), not a height positivity, and its Lean (`Framework/NumberTheory/GrossKeating.lean`) is axioms with conclusion `True`. The paper itself was not read: `thesis_final/Refs/_inbox/` holds only the GDZ cover page, and no copy exists in `new-physics` or `literature/`.
Bears on: the Born–height route, the Hodge-index equivalence (`RH.Connections.Wire.widen_core_iff_*`), H42 and H58 (Gross–Waldspurger), H103.

## Counts

105 hints (H1–H76, H78–H106; H77 is the orchestrator's note after this block and is not counted), plus 6 standing method instructions (M1–M6, not counted).
Recounted by script 2026-10-26 after the merge of that day's runs (C1 `kappa_resonance`, C2 `ward_identity`, `sector_split`, C3 `fricke_parity`, C5 `gross_waldspurger`,
C4 `front_law`, then `shell_lattice`: H80 moved, H81 added, then `w_in_strip`: H82 added, then `diagonal_shells`: H83 added, then `far_left_zeros`: H84 moved to TOUCHED, H85 added, and then `link5` on 2026-10-27: H87 added as TOUCHED; H86, added by the literature entry, is counted; H88, added by the orchestrator on Bałaban and reflection positivity, is counted; and then `positive_chase` on 2026-10-27: H89 added as UNTESTED, H84, H85, H87 and H88 gained a line) against the first "- Status: **X**" word of every entry; a later "Status (added …)" line gives the run.
- **UNTESTED: 30** — H4, H12, H13, H23, H28, H29, H30, H37, H41, H45, H49, H50, H54, H76, H78, H79, H81, H82, H83, H85, H86, H88, H89, H91, H92, H95, H98, H99, H100, H101 (H102–H106 added 2026-11-17 from the read of `fresh_start/` against `thesis_final/14_number_theory/`; H103 moved to TOUCHED 2026-11-17 by `leech_lock`; H104 moved to TOUCHED 2026-11-17 by `zero_side_minima`; H105 moved to TOUCHED 2026-11-17 by `additive_overdraft`; H102 moved to TOUCHED 2026-11-17 by `eisenstein_congruence`; H106 moved to TOUCHED 2026-11-17 by `gross_keating`; H97 moved to TOUCHED 2026-11-13 by `weil_levinson`; H101 added 2026-11-07, Tom's folded photon in the lattice of tiny Kerr cells; H100 added 2026-11-07, Tom's extremal black-hole lattice reading of the KNP dictionary; H99 added 2026-11-07, Tom's quadratic-with-quasicrystal-bumps reading; H98 added 2026-11-07, Tom's ± plane split of the Z-in-Q manuscript; H97 added 2026-11-04, Tom's entropy canary; H95 and H96 added 2026-11-04, Tom's readings of Witten's arXiv:2611.05051 and of the horn; H96 moved to TOUCHED the same day by `horn_levinson`; H94 added 2026-10-31, Tom's involution / (111) crystal / E₈ reading, moved to TOUCHED the same day by `ricci_flip`; H93 added 2026-10-31, Tom's mass-gap reading of `ricci_levels`, moved to TOUCHED the same day by `ricci_sign`; H90 moved to TOUCHED 2026-10-29 by `phi_spiral`; H92 added 2026-10-29, Tom's spacetime reading of cubic → hexagonal → quasicrystal; H91 added 2026-10-29 by the orchestrator on Tom's cyclotomic ladder and the sextic cancellation; H90 added 2026-10-29 by the orchestrator on Tom's φ-spiral idea, before any test; H89 added 2026-10-27 by `positive_chase`: the truncated forms Q^(X), UNTESTED for positivity by construction; H88 added 2026-10-27 by the orchestrator on Bałaban and reflection positivity; H81 added by `shell_lattice`, H82 by `w_in_strip`, H83 by `diagonal_shells`, H85 by `far_left_zeros`; H84, added by the orchestrator after the merge on the far-left zeros, moved to TOUCHED by `far_left_zeros`; H80, which was added after the merge, moved to TOUCHED by `shell_lattice`). (Moved out since the first count: H16 by C1 `kappa_resonance`,
  H22 by C2 `ward_identity`, H2 by `sector_split` and `front_law`, H35 by `sector_split` and `fricke_parity`, H58 by `gross_waldspurger`, H11 by `front_law`; H78 and H79
  entered. H23 is addressed by the `ward_identity` §8 entry, item (3), but its entry carries no run line; left as written.)
- **TOUCHED: 70** — (H103 newly touched 2026-11-17: the door built for both locks, its open input RH itself, `leech_lock`; H104 newly touched 2026-11-17: NEG for the proof, the frame-bound reading already sealed as `RH.EFBridge.weilForm_eq_onLine_add_offLine`, the numbers (16/25 not the lock's limit, λ ≈ 220·Φ(½ log x)⁴) quick tests only, `zero_side_minima`; H105 newly touched 2026-11-17: NEG for the inference, no refund when each prime enters as its whole Euler factor, the overdraft the window-edge occupancy `ψ½(x)`, the door's photon weight pinned to 2, `additive_overdraft`; H102 newly touched 2026-11-17: the index and the congruence on the 58 sealed levels proved, door `rh_of_congruence_banach` with `hbanach` open, `eisenstein_congruence`; H106 newly touched 2026-11-17: NEG, Gross–Keating gives the Born–height door only a sign it does not need, `gross_keating`; H97 newly touched 2026-11-13: NEG for the canary as registered, positive for ζ's positivity on the span to x = 54.6, `weil_levinson`; H96 newly touched 2026-11-04: POS, `horn_levinson`; H94 newly touched 2026-10-31: POSITIVE, `ricci_flip`; H93 newly touched 2026-10-31: MIXED, `ricci_sign`; H90 newly touched 2026-10-29: POS for real multiplication on the golden lattice, NEG for a residue separation of the signs and for the unit-norm association, `phi_spiral`; H92 gained a line, stays UNTESTED) of these, 9 are "partial", with an untested core named in the entry: H2 (the growth law of the level's front in p, answered NEG for HB + pinning by
  `front_law`; "partial" kept from the `sector_split` line), H3 (`hκ` per level), H8 (the condition that forces; the light-up DH control), H11 (the general derivation of the shell
  coefficients — c₁₁, c₁₄, c₄₁ are derived by `shell_lattice`, see H81 —, heights above 40, the front against the hiding radius), H32 (Sage 247, 371), H33 (twisted vector vs throat, literally), H40 (CM points as elliptic terms),
  H42 (a positivity argument on 𝒮_p; the ratio at 5003), H55 (the level-(167) module over ℚ(√5)). H15 is touched for consistency only (κ at three N, and conservation
  automatic in C1). Newly touched 2026-10-26: H16 (NEG), H22 (NEG), H2 (partial), H35 (NEG), H58, H11 (partial), H80 (NEG, `shell_lattice`), H84 (positive for the connection, NEG for the uniform scaling, `far_left_zeros`); newly touched 2026-10-27: H87 (NEG for link 5 on the pencil side, `link5`, added in the same run). Entries that gained a line on 2026-10-26 without
  changing status: H5, H6, H7, H14, H31 (`sector_split`); H10 (`sector_split`, `front_law`); H42 (`sector_split`, `gross_waldspurger`); H33, H53 (`fricke_parity`);
  H34, H57, H59 (`gross_waldspurger`); H9 and H12 (`front_law`; H12 stays UNTESTED); H78 and H79 (`shell_lattice`; both stay UNTESTED); H79 and H81 again (`w_in_strip`; both stay UNTESTED) and H80 (`w_in_strip`; stays TOUCHED); H79, H81 and H82 again (`diagonal_shells`; all stay UNTESTED). H78 and H82 again (`far_left_zeros`; both stay UNTESTED). H84 (stays TOUCHED), H85 and H86 (both stay UNTESTED) gained a line on 2026-10-27 (`link5`). H84 (stays TOUCHED), H85 and H88 (both stay UNTESTED) and H87 (stays TOUCHED) gained a line on 2026-10-27 (`positive_chase`).
- **SUPERSEDED: 5** — H39, H61, H67, H68, H75.
- Tom's words: 66 distinct message lines of the transcript register's verbatim section (TR l. ≥ 267) are quoted in the entries
  and in M1–M6, together with his 10-24 to 10-26 words as recorded in LIVE_PROOF. Messages that are only commit orders, status
  questions or complaints with no pointer are left out; the register's other ~380 messages were read and are of that kind.

**H77 (added 2026-10-26 by the orchestrator on Tom's prompt "are you looking out for … entropy").** The thesis's own entropy
statement: the arithmetic "comma / prime quasicrystal" of `14_number_theory` (S-unit log lags in `(0, U]`), with
"RH ⟺ C(S) = exp(o(k))" open (LIVE_PROOF.md §7.2 bit 13 (B), `2026-10-24_quasicrystal_strand.md`; `|S| = 2` polylog bound
proven; BRS route ruled out; Franel–Landau door "pending exact bookkeeping"). What it points at: an entropy-growth
constant whose subexponential growth is RH; the Navier–Stokes conserved-quantity reading (H15) is its κ-side twin.
Status: **UNTESTED** in the Bridge; the thesis's own test of pentagonal frustration against the comb was negative (H-261).
Bears on: §0.4 (none yet), the κ-resonance test's conserved quantity (running 2026-10-26).
**Open question for Tom (2026-10-26): "φ scalars" — if this names an object beyond the golden pair / golden levels /
icosian photon line (H56–H58), it is not in this register; name where it lives in the thesis.**

**H78 (added 2026-10-26 from the `gross_waldspurger` run, receipt `compute/receipts/2026-10-26_gross_waldspurger/`, on Tom's "run c4 and c5 something is missing"; a structure the run found, not a quotation of Tom).**
The S₃ ring class field structure of the three CM points; D(N₀) = 2·r_K(108N₀ − p); the harmonic first moment. The η row lives on the three CM points of
ℤ[6ω] (disc −108, h = 3, two units each, ‖P_η‖² = 6); their ring class field ℚ(ω, ∛2) has Galois group S₃, η is the primitive cubic character, ρ = Ind η the
standard 2-dimensional representation, L(η) = L(ρ) = ζ_{ℚ(∛2)}/ζ; the points carry 1 ⊕ ρ, and W = B(p) acts on them as Frob_p, a reflection that fixes one point and swaps
two (all 174 primes p ≡ 2 mod 3 surveyed, 150 < p < 2600). Exact consequences: D(1) = 0 and the half/half split of the η mass over the two root numbers is
tr ρ(Frob_p) = a_η(p) = 0 (I1); the first window break is D(N₀) = 2·r_K(108N₀ − p) and S(N₀) = 6a_η(N₀) + 2a_η(108N₀ − p), r_K the ideal count of ℤ[ω] (I5; every n with
108n < 2p, 1073 / 1073 at 174 primes, and the cached rows at 5003, 20021, 50021), so the pattern s₊(N₀) = +1, s₋(N₀) = −3 that `fricke_parity` records (on `exp/fricke-parity`)
is the value at 88 of the 174 primes, not a law; the weights are w_f = (2π√108/p)·L(f ⊗ ρ_η, 1)/L(Sym²f, 2) with root number +1 for every f (I3). **Conjecture, a connection to
explore (§0.4 item 3):** the level function is a harmonic first moment 𝒮_p(s) = (2π√108/p)·Σ_f [L(f ⊗ ρ_η, 1)/L(Sym²f, 2)]·L(f, s), the window S(n) = 6a_η(n), n < p/108, is the statement that
the twisted first moment equals its main term exactly below the Gross–Zagier norm p/108, and its first error term is the ideal count of I5; the window, the Fricke dual and the positivity
(`RowFamily.window`, `DualRow`, `exists_cusp_spectral_data_full`), held in the Lean as three separate inputs, would be one object (S₃ on the CM points plus Waldspurger with sign +1). Likely the
Michel–Ramakrishnan / Feigon–Whitehouse exact averages (papers not checked). Against: nothing connects the moment to where the zeros are, the DH test (b) shows no few-term structure, and the
positivity w_f ≥ 0 was already a theorem. The Lean carries none of it: `exists_cusp_spectral_data_full` has no W eigenvalue and no L-value, `DualRow`'s D is not tied to the weights,
`RowFamily.photon_free` is labelled "Gross" but is character orthogonality, and no statement says D(n) = Σ_f w_f ε_f λ_f(n) with ε_f the B(p) eigenvalue.
Status: **UNTESTED** for its moment reading (the S₃ structure, I1, I3, I5 and I6 are TEST in the receipt; the k ≥ 2 terms of the error are not pinned down).
Status (added 2026-10-26, `shell_lattice`): the H78 sum Σ_k r_K(k)·r_K(108n − pk) fails at k ≥ 2 because the ℤ[ω] counts r_K(k) are nonzero at k = 3, where the true J-shell counts (values of the primitive disc −108 forms of the conductor-6 order ℤ[6ω]) vanish; I5 is the j = 1 shell read before the Poisson step. This entry's own wording ("the k ≥ 2 terms of the error are not pinned down") stands; the "Möbius correction for non-optimal embeddings" attribution of §0.4 item 7 and of the `gross_waldspurger` report is superseded (§8 2026-10-26 `shell_lattice`, FIX 8). The k ≥ 2 terms themselves were not computed.
Status (added 2026-10-26, `far_left_zeros`, receipt `compute/receipts/2026-10-26_far_left_zeros/`): I5, D(n) = 2·r_K(108n − p), holds for every n ≥ N₀ with 108n < 2p at the cached levels 5003, 20021, 50021 (46, 185, 463 values, 0 mismatches; r_K against Sage 0 mismatches), not only at the first window break; for Re w ≥ 8 the I5 terms are the whole dual series (the far-left zeros of Λ_S are the zeros of Σ 2r_K(108n − p) n^{−w}, H84, H85). The k ≥ 2 terms (n ≥ 2N₀) are still not pinned down (not needed for Re w ≥ 8). Status unchanged (UNTESTED). §8 2026-10-26 `far_left_zeros`.
Bears on: §0.4 item 3; R10; H42, H58, H35 (the s± pattern at N₀), H5.
**H79 (added 2026-10-26 from the `front_law` run, receipt `compute/receipts/2026-10-26_front_law/`, on Tom's "run c4 and c5 something is missing"; a structure the run found, not a quotation of Tom).**
The edge theta as a sum of two-sided shells; the K-Bessel front law E = 2C·K_{s−1}(4π√p/108); C(p) by p mod 27; the sign rule for collisions. On the η row of the Brandt level p ≡ 2 mod 3, the level error
E(s) = Λ_S(s) − 6Γ(s)(√p/2π)^s L(η, s) is the Mellin transform of the edge theta g = θ_S − 6θ_target (exact: the sealed `F_sub_L_eq` rearranged), and g(t) = C t⁻¹ e^{−X(t+1/t)} with X = 2π√p/108, C and the exponent read at t = 1
(k = 1.0000 at N ≥ 92; log-residual on [1/3, 3] 0.05 / 0.003 / 0.001 / < 1e−3 / < 1e−3 at 5003 / 10007 / 20021 / 50021 / 100019), so E(s) = 2C(p)·K_{s−1}(4π√p/108): evanescent below the turning point t = 4π√p/108 = 0.116√p, no longer growing
above it (displacement ρ, median 2.6–7.7e−3 on (2X, 2X+4)); the record's 0.0741√p is its tangent. |C|/√(p/108) depends only on p mod 27 (1.58432 at ≡ 8, 1.14721 at ≡ 14, 2.38863 at ≡ 17, 3.5745 at ≡ 11; six unseen levels predicted to 5 digits; the sign not explained) and is the same for the
trivial (photon) row and the η row. The W-odd channel carries the second shell pair (1, 4)/(4, 1) (Im E(1+it) = 2(c₁₄ − c₄₁) sin(t log 2) K_{it}(8π√p/108), nodes at πk/log 2 independent of p; post-hoc), an e^{−2X} remainder to the Fricke-even leading error (W1's channel
law, H35, in the front). **Conjecture, a connection to explore (§0.4 item 8):** θ_S − 6θ_target = t⁻¹ Σ_{j,m} c_jm(p) e^{−(2π√p/108)(jt + m/t)} over shell norms 1, 4, …, equivalently Λ_level − Φ_target = Σ 2c_jm (m/j)^{(s−1)/2} K_{s−1}(4π√(jmp)/108), with
c₁₁ = ±κ(p mod 27)·√(p/108) for every character row. Consequences: the heights H(p) a tower needs are ≈ 0.116√p·u*, not 0.074√p; the error saturates above the turning point; whether a close pair of Ξ_p collides is a sign condition, not monotone in p. Against, or not shown:
c_jm, κ and the sign of C are measured, not derived from the quaternion lattice (the coset decomposition of O ⊃ ℤ[6ω] ⊕ ℤ[6ω]j); 5–24% residuals at N = 46; the shell set rests on one node frequency; nothing about zeros above t = 40 or about RH (the law describes how a level
approaches its limit; pinning to an off-line zero of the limit would look the same); noted, not tested: log 4 is also the frequency of the Ward factor E₂. Lean candidates (not nodes): ∫₀^∞ t^{s−2} e^{−X(t+1/t)} dt = 2K_{s−1}(2X) (Mathlib at 0df444a not checked for Bessel K), and "edge theta within ε(t) of C t⁻¹e^{−X(t+1/t)}
⇒ |E(s) − 2C K_{s−1}(2X)| ≤ ∫ε(t)t^{σ−1}dt", which would sharpen `norm_F_sub_L_le` from rate e^{−(π/2)√p/108} to e^{−4π√p/108}.
Status: **UNTESTED** for the shell conjecture beyond the leading shell (the leading shell, the Bessel law, the C(p) values and the sign rule are TEST in the receipt).
Status (added 2026-10-26, thesis read after the merge; `compute/receipts/2026-10-26_front_law/THESIS_READ.md`): the second shell's mechanism is NOT new and should not be called so: ι = (s ↔ 2 − s) acts on the edge theta as u ↦ 1/u, swaps (1,4) ↔ (4,1), fixes (1,1), so Im E is the Mellin transform of the ι-odd part (Tom's "the two shells swap in the involution", an identity, checked to 12 digits); the mechanism is in the thesis at 167 on Hom lattices (`thesis_final/16_riemann_hypothesis/sage/70_poisson_dual_is_fricke.sage`: Poisson u ↦ 1/u = Fricke W, 11 fixed classes + 2 swapped pairs; Ch.4 l.1617: the W = −1 sector on the swapped cells), and in words for the Elser–Sloane shells under the Galois map (Wick paper §5.2a l.432–437; a different involution on different shells). New here: the CM(−108) edge shells, the Bessel law, the (1,4)/(4,1) coefficients and nodes πk/log 2, C(p) by p mod 27, the sign rule. Open: why no (1,3) shell; derive c₁₄ − c₄₁ from the CM(−108) order by script 70's method.
Status (added 2026-10-26, `shell_lattice`, receipt `compute/receipts/2026-10-26_shell_lattice/`): the "measured, not derived" clause above is answered for the leading terms: c₁₁, c₁₄, c₄₁, κ(p mod 27) and the sign of C are derived from the CM(−108) quaternion lattice (c₁₁ = 4√(p/108)·cos(πb/27), c₁₄ = 8√(p/108)·cos(2πb/27), c₄₁ = −c₁₄/2, b² ≡ −p mod 27, b ≡ (p−1)/2 mod 2; exact at 13 levels, 503/503 holdout), the shell set is the set of values of the primitive disc −108 forms {1, 4, 7, 9, 13, 16, 19, 25, 27, 28, …} (not resting on one node frequency), and there is no (1, 3) shell (3 is not such a value: the conductor 6 of ℤ[6ω]); the edge is the theta of a signature-(2,2) lattice, not of a split rank-2 form. The general c_jm is H81; the status above stands.
Status (added 2026-10-26, `w_in_strip`, receipt `compute/receipts/2026-10-26_w_in_strip/`; Tom's "w in the strip should be obvious is the connextion holds"): **Pólya's protection is per shell, and the pair's 2^{±(s−1)} breaks it for the sums.** The ι-even and ι-odd parts E± = (E(s) ± E(2−s))/2 of the edge are the Mellin transforms of g± = (g ± ιg)/2, with closed forms from the `fricke` field (g± = θ_{S±−3a}(u) ∓ 3√(p/108)·u⁻¹θ_a(up/108) for u ≥ 1) and E±(s) = ∫₁^∞ g±(u)(u^{s−1} ± u^{1−s})du (checked to 1e−15 and, on Re s = 1, E₊ = Re E and E₋ = i·Im E to 3e−13). A single shell's transform is line-zeroed (2C·K_{s−1}(2X) by Pólya 1926 / de Bruijn 1950, checked: no zeros with Re ν ≠ 0 in |ν| ≤ 40 for K_ν(2X), K_ν(4X) at 5003 and 20021; the odd pair 2Δ·sinh((s−1) log 2)·K_{s−1}(4X) by Pólya plus the zeros of sinh), and below the turning points E± equal those single terms to 1e−3 … 1e−6 (5003: 2.5e−3 and 6e−2 … 1e−1, beyond the registered lines; 20021: 7.5e−6 and 5e−3). The sums are not: E₋ at 5003 has an off-line pair inside the strip at 0.0425 + 32.8794i (mirror 1.9575 + 32.8794i), a second at 0.6233 + 50.7044i, and at 20021 off-line E₋ pairs inside the strip from t = 55.5; E₊ has pairs just outside it (−0.0136 + 31.2113i at 20021, −0.4286 + 18.4036i at 5003). Post hoc (two points): the two-term model 2C·K_{s−1}(2X) + 2(c₁₄ + c₄₁)·cosh((s−1) log 2)·K_{s−1}(4X) puts the 20021 off-line E₊ zero at −0.01360 + 31.2097i against −0.01358 + 31.2113i measured (the two terms equal in size), and is off by 0.13 in Re s at 5003. The run's Σ = c₁₄ + c₄₁ and Δ = c₁₄ − c₄₁ agree with the `shell_lattice` closed forms to 6e−6 and 3e−6 at 20021 (1.7e−3, 2.6e−3 at 5003, the one-point reading). Status stays UNTESTED beyond the leading shell. §8 2026-10-26 `w_in_strip`.
Status (added 2026-10-26, `diagonal_shells`, receipt `compute/receipts/2026-10-26_diagonal_shells/`; Tom's "is 5 at where they swap?" and "run it"): the ι-fixed shells of the edge are the whole diagonal j = m, not (1,1) alone: c_jj = λ(j)·σ_j(c₁₁) = λ(j)·4√(p/108)·cos(πjb/27) ≠ 0 for the 14 values j = 1, 7, 13, 19, 25, 31, 37, 43, 61, 67, 73, 79, 91, 97 ≤ 100 and = 0 for the 13 others, exactly at 19 levels (all 18 classes of p mod 108), with λ multiplicative (−2 or +4 at the primes ℓ ≡ 1 mod 3 by the cubic character of 2); the orchestrator's pre-run "c_jj = 0 for every j > 1" is NEG (smallest counterexample c₇₇ = −2σ₇(c₁₁)). "Fixes (1,1)" above stays true and was never exhaustive; every diagonal shell is ι-fixed, so the diagonal feeds only Re E and Im E ≡ 0 for it. Status unchanged (UNTESTED beyond the leading shell). §8 2026-10-26 `diagonal_shells`.
Bears on: §0.4 items 1 and 8; H11, H10, H2, H35 (the channel law); R15, R26; OI-fwd (the heights `H_k` any tower needs).

**H80 (added 2026-10-26 on Tom's "they are different or the same thing seen different?" and "or the pencil but write the above down in the logs and lets chase/test it"; a reading by the orchestrator, written before the test, not a quotation of Tom).**
The two shells are one conjugation. The run's (j, m) ↔ (m, j) swap is the conjugation of the split algebra ℚ ⊕ ℚ (swap of the null coordinates of a signature-(1,1) form, product jm invariant); the thesis's √5 ↦ −√5 is the conjugation of ℚ(√5) (conjugate norms 6 ± 2√5, product 16). ℚ(√5) ⊗ ℝ = ℝ ⊕ ℝ, so at the real place they are the same involution; over ℚ one is split and one is not, and they coincide only at 167 (the golden pair = the W = −1 sector by dimension). The CM window is the Euclidean (definite, ℚ(ω)) part and the edge shells the Lorentzian (split, K-Bessel) part: the thesis's §4.5.2c dictionary made concrete, with W as the Wick map rather than the Galois map. Test as in §0.4 item 9: derive the shells from the CM(−108) quaternion order by script 70's method; the split sublattice; c₁₁, c₁₄ − c₄₁, the sign of C; the (1, 3) question; κ(p mod 27) as a cubic residue symbol.
Status: **TOUCHED** NEG for the identification (was UNTESTED; the `shell_lattice` run, receipt `compute/receipts/2026-10-26_shell_lattice/`, 2026-10-26): the real-place statement is algebra and is generic, the shells are not a ℚ(√5)-type conjugation.
Status (added 2026-10-26, `shell_lattice`): NEG: there is no split rank-2 sublattice with norm form jm; the edge θ_S − 6θ_η is the half-Poisson summation, in the CM plane only, of the 9 Hom lattices I_a·conj(I_b) between the three CM(−108) cells, i.e. the theta of a rank-4 signature-(2,2) lattice (J plane ⊕ dual CM plane, form (108/p)n − Q*) glued over ℚ(ζ₅₄); j = the J-plane norm in units p/108, m = the dual CM-plane norm; ℚ(√5) never occurs (5 is inert in ℚ(ω), jm ≠ 5·□, coefficients in ℚ(ζ₂₇)⁺); the planes of single terms are split over ℚ only when jm is a square, so the run has both split and non-split planes and "split versus non-split" does not separate the two pictures; ℚ(√d) ⊗ ℝ = ℝ ⊕ ℝ holds for every one of them, so the real-place coincidence is generic; the map exchanging the planes is Fricke/Poisson (W), not Galois; the golden ℚ(√5) of 167 lives in the spectral weights, which cancel in S(n). TEST: the lattice derivation of the shells (exact at 13 levels, nothing fitted), c₁₁ = 4√(p/108)·cos(πb/27), c₁₄ = 8√(p/108)·cos(2πb/27), c₄₁ = −c₁₄/2 (b² ≡ −p mod 27, b ≡ (p−1)/2 mod 2; 503/503 holdout), κ(p mod 27) = 4|cos(πb/27)| is not the cubic residue symbol, the sign of C is set by p mod 4, and no (1, 3) shell exists (the conductor 6 of ℤ[6ω]). What H80 gets right: the window is the definite CM theta, the edge an indefinite (2,2) Siegel theta with K-Bessel Mellin transform, and W (not Galois) exchanges the planes. §0.4 item 9; §8 2026-10-26 `shell_lattice`.
Status (added 2026-10-26, `w_in_strip`, receipt `compute/receipts/2026-10-26_w_in_strip/`; Tom's "w in the strip should be obvious is the connextion holds"): NEG for the reading "the W-parity parts of the edge are line-zeroed in the strip": with ι (s ↔ 2 − s, the Fricke W on the edge) E₊ and E₋ have off-line zeros (E₋ at 0.0425 + 32.8794i inside the box at 5003; E₋ inside the strip from t = 55.5 and E₊ at −0.0136 + 31.2113i at 20021), although the η row's own sectors Λ± (65/65 at 5003) and those of random photon-free rows (65/65 per sector, three vectors) are line-zeroed: subtracting the target breaks it. ι = W on the edge is used, not tested beyond the rows' Fricke relation (θ_S(1/u) = u²θ_D(u) holds on the rows at 5003 and 20021 to 5e−46); the `gross_waldspurger` identity is not rerun. The status above (TOUCHED NEG for the identification) stands. §8 2026-10-26 `w_in_strip`.
Bears on: §0.4 items 8 and 9; H79, H78 (the S₃ structure), H58/H59 (the golden pair, the Wick), H35 (channel law), H34 (the "Kerr involution"), H7 (complex time).

**H81 (added 2026-10-26 from the `shell_lattice` run, receipt `compute/receipts/2026-10-26_shell_lattice/`, on Tom's "they are different or the same thing seen different?" and "or the pencil but write the above down in the logs and lets chase/test it"; a structure the run found, not a quotation of Tom).**
The edge as the half-Poisson of the CM-cell Hom lattices: a (2,2) Siegel theta with Weil-representation coefficients in ℚ(ζ₂₇)⁺, c₁₁ = 4√(p/108)·cos(πb/27), Galois-covariant in p mod 108; the general w_jm formula. On the η row of the Brandt level p ≡ 2 mod 3, with the three CM(−108) cells a, b and Hom lattices L_ab = I_a·conj(I_b), σ(x) = μ_a x μ_b⁻¹ (μ² = −27) splits L_ab into a CM plane (a primitive disc −108 form) and a J plane (in units p/108 again a primitive disc −108 form); Poisson summation on the CM plane only gives exactly θ_S − 6θ_η = u⁻¹ Σ c_jm e^{−X(ju + m/u)}, X = 2π√p/108, c_jm = √(p/108)·Σ_{a,b} ζ₃^{b−a} Σ_{β} Σ_{ξ} e(ξ·c_ab(β)) (j = 108·n(β)/p the J-plane norm in units p/108, m = Q*(ξ) the dual CM-plane norm), and E(s) = Σ 2c_jm (m/j)^{(s−1)/2} K_{s−1}(2X√(jm)); the edge is the theta of the rank-4 signature-(2,2) lattice (J plane ⊕ dual CM plane), u ↦ 1/u exchanges the two planes (Fricke/Poisson, not Galois), j and m are values of the primitive disc −108 forms (no (1, 3) shell: the conductor 6). Derived and exact at 13 levels and 503/503 holdout primes: c₁₁ = 4√(p/108)·cos(πb/27) with b² ≡ −p (mod 27), b ≡ (p−1)/2 (mod 2) (one Weil-representation coefficient of the discriminant group ℤ/2 × ℤ/54 of ℤ[6ω], carried by the diagonal pair of the W-fixed cell, weight 1 for every character row), c₁₄ = 8√(p/108)·cos(2πb/27), c₄₁ = −c₁₄/2; the whole table at level p is σ_a(table at 5003) times ±1 on the entries with j, m both odd, for one σ_a ∈ Gal(ℚ(ζ₅₄)/ℚ) (a by p mod 27, the sign by p mod 4), i.e. a function of p mod 108. **Conjecture, a connection to explore (§0.4 items 8 and 9):** for every prime p ≡ 2 mod 3, E_p(s) = Σ_{j,m} 2√(p/108)·w_jm(p mod 108)·(m/j)^{(s−1)/2}·K_{s−1}(4π√(jmp)/108), with w_jm ∈ ℤ[ζ₅₄] ∩ ℝ a finite Weil-representation (theta-lift) formula on the discriminant forms of the two disc −108 planes: the Siegel–Weil / Kudla–Millson lift of the (2,2) lattice restricted to the SO(1,1) torus, the S₃ structure of the cells and W = Frob_p entering only through which pair carries which classes. Against, or not shown: only c₁₁, c₁₄, c₄₁ are in closed form; "the carrier is the W-fixed cell" is read off at 13 levels, not derived from Frob_p; some entries vanish for reasons not understood (c₄₄, c₉₉, … at 5003; no entry with j and m both even at any of the 13 levels; m = 16 and j = 27 never occur); the D row and the trivial row were not computed; nothing here bears on zeros of L(η) or RH. Lean candidates (not nodes): the half-Poisson identity (a rank-2 version of Mathlib's `Complex.tsum_exp_neg_quadratic`); Mathlib at 0df444a has no Bessel K (the Prove2me FLT `besselKernel` cluster is being ported as unit 6 on `replan/unit6-bessel`); neither `StripLevel.fricke` nor the sealed `F_sub_L_eq` sees the lattice split.
Status: **UNTESTED** for the general formula (the lattice derivation, c₁₁, c₁₄, c₄₁, the Galois covariance in p mod 108 and the (1, 3) absence are TEST in the receipt).
Status (added 2026-10-26, `w_in_strip`, receipt `compute/receipts/2026-10-26_w_in_strip/`): the parity parts of a general pair (j, m): the ι-odd part of u⁻¹(a e^{−X(ju+m/u)} + b e^{−X(mu+j/u)}) has Mellin transform 2(a − b)·sinh(((s−1)/2) log(m/j))·K_{s−1}(2X√(jm)), the even part 2(a + b)·cosh(((s−1)/2) log(m/j))·K_{s−1}(2X√(jm)); the odd part vanishes only on Re s = 1 and at s = 1 + 2πik/log(m/j) (Pólya plus sinh). Each pair is line-zeroed; a sum of pairs is not (§8 `w_in_strip`: E₋ at 5003 has an off-line pair at 0.0425 + 32.8794i), so the finite sum of H81 gives no line-zeroing of E± by itself. The run's c₁₄ + c₄₁ and c₁₄ − c₄₁ (read from g±(2)) are the closed forms 4√(p/108)cos(2πb/27) and 12√(p/108)cos(2πb/27) to 6e−6 and 3e−6 at 20021. Status unchanged (UNTESTED for the general formula). §8 2026-10-26 `w_in_strip`.
Status (added 2026-10-26, `diagonal_shells`, receipt `compute/receipts/2026-10-26_diagonal_shells/`; Tom's "is 5 at where they swap?" and "run it"): the clause "some entries vanish for reasons not understood (c₄₄, c₉₉, … at 5003; no entry with j and m both even at any of the 13 levels; m = 16 and j = 27 never occur)" is answered: on the square of the 27 values ≤ 100 of the disc −108 forms, c_jm = 0 ⇔ (2|j and 2|m) or (9|j and 9|m) or j = 27 or m ∈ {16, 49, 64, 81}, frozen after 167, 1013, 5003 and exact on all 729 cells at the 16 held-out levels (194 zeros each); each zero is Q₀ = Q₁ = Q₂ for the sums Q_k of the pair sums over b − a ≡ k mod 3 (Q₁ = Q₂ always, c_jm = √(p/108)(Q₀ − Q₁)), i.e. the η-row weights ζ₃^{b−a} cancel a class-blind shell; the column law m ≤ 1000 at 5003: for m prime to 6 the column vanishes exactly when a_η(m) = 0. Read off and not derived: the 2- and 3-adic part (v₂ ≥ 4, v₃ ≥ 4, the row j = 27, "both even", "both divisible by 9") and λ(j) of the diagonal. The general w_jm is still not written down. Status unchanged (UNTESTED for the general formula). §8 2026-10-26 `diagonal_shells`.
Bears on: §0.4 items 8 and 9; H79, H80, H78; H11 (the derivation of the shell coefficients: derived for the three leading ones), H35 (the channel law).

**H82 (added 2026-10-26 from the `w_in_strip` run, receipt `compute/receipts/2026-10-26_w_in_strip/`, on Tom's "w in the strip should be obvious is the connextion holds"; a structure the run found, not a quotation of Tom).**
Below the turning point the level's off-line zeros are the balance Φ_target + E₊ = 0: the target cancels the even edge; the odd edge is 1e−3 of it; above 2X all three pieces compete. On the η row of the Brandt level p ≡ 2 mod 3, Λ_S = Φ + E with Φ = 6Γ(s)(√p/2π)^s L(η, s) the target and E = E₊ + E₋ the level error split by ι (s ↔ 2 − s). At every one of the 39 off-line zeros of Λ_S at 5003 and 40 at 20021, Φ + E₊ + E₋ = 0 to ≤ 2.4e−12 (2e−9) of the largest piece, with Φ computed independently of E. For the seven zeros at 5003 with t ≤ 10.73 (below 2X = 8.23 + O(1); the four named, 0.534 + 7.201i, 0.557 + 8.648i, 0.560 + 9.825i, 0.470 + 10.725i, among them) |Φ| = |E₊| to within 6% with arg E₊ − arg Φ = π to 0.05 and |E₋|/|E₊| = 6e−4 … 7e−2; at 20021 the same for the 21 zeros with t ≤ 24.1 (2X = 16.46); above 2X all three are comparable (|E₋|/|E₊| = 0.25 … 4.4 at 5003). None of the three vanishes at a zero (smallest piece-to-largest 6.2e−4 at 5003). So a level zero off the line near ½ + iγ_η is a place where the W-even edge error cancels the target, with the W-odd edge a correction, and the pinning of the sector zeros to the phase of Φ (`sector_split`) may be the same balance read on Re s = 1 (a reading, not tested). Against, or not shown: it describes the zeros and does not say why Φ and E₊ are opposite in phase (E₊ ≈ 2C·K_{s−1}(2X) with C < 0 at both levels; Φ is the target; the phase relation is not derived); the cancellation is a consequence of Λ_S ≈ 0 with E₋ small, so it may be a tautology below 2X (the zero is where Φ and E₊ cancel because Λ_S vanishes and E₋ is negligible), the content being the smallness of E₋ and that no piece vanishes; two levels, one row; heights ≤ 40; the regime of validity grows like √p; nothing about zeros above t = 40 or about RH.
Status: **UNTESTED** for its reading as a mechanism of the off-line zeros (the cancellation itself and the sizes are TEST in the receipt).
Status (added 2026-10-26, `diagonal_shells`, receipt `compute/receipts/2026-10-26_diagonal_shells/`): reading note, not a test: the third shell the `w_in_strip` run left unfitted for the off-line E₋ zeros (about 2.0 × 4X at 5003, 1.7 × 4X at 20021) is at jm = 16 (2.0 × 4X) the single lattice entry (16,1) (c/√(p/108) = −0.6977 at 5003, +4.753 at 20021) with (1,16) = (4,4) = 0 by the zero rule, i.e. purely ι-odd; no jm gives 1.7 × 4X (jm = 13 is 1.80); not tested against the E₋ zeros (no E₋ computed). Status unchanged (UNTESTED). §8 2026-10-26 `diagonal_shells`.
Status (added 2026-10-26, `far_left_zeros`, receipt `compute/receipts/2026-10-26_far_left_zeros/`): reading note, not a test: the balance Φ + E₊ = 0 describes the off-line zeros in the strip below the turning point; the far-left zeros of Λ_S (Re s ≤ −3, Re w ≥ 5 of the dual series) are a different range of zeros, the zeros of the ideal-count series Σ 2r_K(108n − p) n^{−w} (H84, H85), and have no part in that balance. Status unchanged (UNTESTED). §8 2026-10-26 `far_left_zeros`.
Bears on: §0.4 items 1 and 8; H79, H81, H80 (W in the strip); H10, H2 (the front and the pinning); H35 (the even channel carries the error: a reading, not a test).

**H83 (added 2026-10-26 from the `diagonal_shells` run, receipt `compute/receipts/2026-10-26_diagonal_shells/`, on Tom's "is 5 at where they swap?" and "run it"; a structure the run found, not a quotation of Tom).**
The swap ratio c_{m,j}/c_{j,m} is −2 or +1 by the cubic residue symbol of 2 mod ℓ; 5 lives on the swap's fixed locus (c_{25j,m} = c_{j,25m}); c_jj = λ(j)σ_j(c₁₁) with λ multiplicative. On the η row of the Brandt level p ≡ 2 mod 3, with the coefficients c_jm of the edge θ_S − 6θ_η = u⁻¹ Σ c_jm e^{−X(ju + m/u)} (H81) and ι: (j,m) ↔ (m,j): (a) 5 is inert in ℚ(ω) and prime to 108, so 5 | Q(v) ⇒ 5 | v for a primitive disc −108 form: 5 is never a shell index and a value divisible by 5 is 25·(a value); moving 25 from the J side to the dual-CM side changes nothing, c_{25j,m} = c_{j,25m} (S), and c_{25j,25m} = σ₂₅(c_jm) (G), both derived before the run and exact at 19 levels (all 18 classes of p mod 108); so c_{1,25} = c_{25,1} = σ₅(c₁₁) = 4√(p/108)cos(5πb/27) ≠ 0 is ι-symmetric (feeds only Re E) and the ι-fixed (25,25) = σ₂₅(c₁₁) ≠ 0; no √5 occurs (the coefficients stay in ℚ(ζ₂₇)⁺, 25 acts through σ₅). (b) The ι-fixed shells are the diagonal: c_jj = λ(j)·4√(p/108)cos(πjb/27), λ multiplicative, λ(ℓ) = 2a_η(ℓ) = −2 (2 not a cube mod ℓ) or +4 (a cube: 31, 43), λ(25) = 1, λ(49) = 0. (c) The swap ratio ρ(j,m) = c_{m,j}/c_{j,m} is rational and level-independent for 161 of the 213 swapped pairs j < m with both entries nonzero: ρ(1,ℓ) = −2 or +1 by the cubic character of 2, ρ(1,4) = −1/2, ρ(1,25) = 1, multiplicative on these m; the ι-odd part c_{1m} − c_{m1} = (1 − ρ)c_{1m} feeds Im E at frequency ½ log m and vanishes exactly for m = 25, 31, 43 (≤ 100). **Conjecture, a connection to explore (§0.4 items 8 and 9):** the same holds for every inert prime ℓ ∤ 108p (c_{ℓ²j,m} = c_{j,ℓ²m}, c_{ℓ²j,ℓ²m} = σ_{ℓ²}(c_jm)) and ρ(1,ℓ) is the cubic character of 2 mod ℓ for every split ℓ; λ and the 2-/3-adic zero rules are a finite local Weil-representation computation at 2, 3 and the split primes. Against, or not shown: λ is matched to 14 values and the 2-/3-adic zero rules are read off, not derived; S and G are tested only at ℓ = 5 (ℓ² ≤ 100); the ratio was found post hoc and the other 52 swapped pairs (examples with 9 | m) are irrational and level-dependent; one row (η); no D row; "the carrier is the W-fixed cell" (H81) is still read off; nothing here bears on zeros of L(η) or RH. Lean candidate (not a node): the `decide` certificate `(∀ x y : ZMod 5, x^2 + 27*y^2 = 0 → x = 0 ∧ y = 0) ∧ (∀ x y : ZMod 5, 4*x^2 + 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0) ∧ (∀ x y : ZMod 5, 4*x^2 − 2*x*y + 7*y^2 = 0 → x = 0 ∧ y = 0)` (a `Certificates/` candidate, not compiled); S itself would need the half-Poisson set-up (H81).
Status: **UNTESTED** for the derivation of λ, of the 2-/3-adic zero rules and of the swap-ratio law as a theorem (the identities S and G, the diagonal closed form, the zero rule on 729 cells and the ratio at 19 levels are TEST in the receipt).
Bears on: §0.4 items 8 and 9; H79, H81, H80 (5 and √5: no √5), H78 (the ℤ[ω] counts), H35 (the odd channel).

**H85 (added 2026-10-26 from the `far_left_zeros` run, receipt `compute/receipts/2026-10-26_far_left_zeros/`, on Tom's "is the far left windows just 2 and 3" and "write it up in the notes unless you can find something else that connects"; a structure the run found, not a quotation of Tom).**
The far-left zeros of Λ_S are the zeros of the ideal-count series Σ 2r_K(108n − p) n^{−w}; in the scaling τ = w/N₀ they converge to the zeros of the m₀ mod 108 component of the weight-1 theta series of ℤ[ω]; the obstruction to a uniform window positivity is this arithmetic object and grows with p. On the η row of the Brandt level p ≡ 2 mod 3, with N₀ = ⌊p/108⌋ + 1, m₀ = 108N₀ − p (≡ 1 mod 6, one of 18 classes) and P_D(w) = Σ_{n≥N₀} D(n) n^{−w}: for every n with 108n < 2p, D(n) = 2·r_K(108n − p) (I5, exact at 5003, 20021, 50021: 46, 185, 463 values); the zeros of Λ_S at s = 2 − w with Re w ≥ 8 are those of P_D^{I5}(w) = Σ_{108n<2p} 2r_K(108n − p) n^{−w} (23 of 23 at 5003, within 0.025 for Re w ≥ 8; 23 of 23 at 20021 and 46 of 46 at 50021 for Re w ≥ 20, within 4e−5), which needs no Brandt data. With D(N₀ + k)/D(N₀) = r_K(m₀ + 108k)/r_K(m₀) independent of p and (1 + k/N₀)^{−N₀τ} → e^{−kτ}, F(N₀τ) → Q_∞^{(m₀)}(e^{−τ}) = Σ_k r_K(m₀ + 108k) e^{−kτ}/r_K(m₀) on compacts of Re τ > 0, and the rescaled zeros converge to its zeros with error ∝ 1/N₀ (max |τ − τ_∞| 0.32 → 0.0018 at m₀ = 73, 0.70 → 0.0013 at m₀ = 67 as N₀ goes 47 → 20000; 8 – 20 limit zeros per period in each class; largest Re τ from 0.084 (m₀ = 91) to 1.27 (m₀ = 25)). In s the zeros recede linearly in p along a class (zero-free bound x_max/N₀ = 0.6235, 0.6251, 0.3484 at the three levels). The dominant single-zero window weight on the cosine span is 8.3e13, 1.1e114, 4.5e113: the obstruction worsens by ~100 orders of magnitude from 5003 to 20021 and is not monotone in p because the class sets the constants. Not the Ward zeros at 2 and 3 (2 and 3 enter through 108 = 2²·3³ and ℚ(√−3)); not zeros of ζ_{ℚ(ω)} or a Hecke L-series scaled. **Conjecture, a connection to explore (§0.4 item 10):** the same holds for every prime p ≡ 2 mod 3, with Q_∞^{(m₀)} the m₀ mod 108 component of the theta series of ℤ[ω] (weight 1, level 3) at z = iτ/216π; a statement about the zeros of Λ_S that assumes 0 ≤ β (`TowerProbe.visible_zero_le`) fails at every large p. Against, or not shown: the theta identification is the standard dictionary checked here only through r_K, and the convergence is numerical with a proof sketch (Hurwitz) that assumes I5 for every p, verified at three levels here and at the first window break at 174 primes in `gross_waldspurger`; no completeness certificate (the argument-principle sampling rule is a heuristic); no search of Re w < 5 or above 1200·N₀/47 in height (except the 5003 strip), so the dominant weight is over the zeros located; no window form or inertia recomputed (single-zero weights only); the k ≥ 2 extension of I5 (n ≥ 2N₀) is unknown (not needed for Re w ≥ 8). Lean candidates (not nodes, not compiled): I5 as a statement `∀ n, N ≤ n → 108 * n < 2 * p → D_Lean n = -(2 * rK (108 * n - p))` (an input like `dual_window` as a field; a theorem needs the Brandt module in Lean), and its consequence that Λ_S has zeros with Re s ≤ 2 − c(m₀)·N₀ (Hurwitz / Rouché).
Status: **UNTESTED** for the theta identification and for I5 beyond the three levels (the connection, I5 at three levels, the 5003 zeros, the convergence for m₀ = 73, 67 and the 18 limit objects are TEST in the receipt).
Status (added 2026-10-27, `link5`; status unchanged): the far-left zeros are the bulk of the defect of the level's window form (they account for the 5003 dual remainder to 2.4e3 out of 1.5e13 at cosine support (log N)/2), and at fixed support (a = (log 46)/8, /4, /2) the form's most negative eigenvalue goes 1e2 → 1e14 → 1e3 (cosine L/8) and 2e5 → 2e35 → 4e11 (cosine L/4) from 5003 to 20021 to 50021, following the class m₀ (post hoc, not tested on another level): the level's window form does not converge to Q_η on fixed spans, and the sealed convergence of the levels is of the functions. The 50021 dominant weight of this entry (4.5e113, support (log 463)/2) was not rechecked after `link5` found float64 artefacts in its own 50021 weights above height 1500 on the shorter fixed span (open check). §0.4 item 12, H87.
Status (added 2026-10-27, `positive_chase`; status unchanged): the open check is closed: the 50021 dominant weight of this entry (4.5e113, w = 61.19632 + 4781.568i, support (log 463)/2, cosine span) stands, log10 = 113.654503 at mpmath dps 60 and 120 and trapezoid grids 2^16 and 2^17 (the complex- and real-coefficient maxima agree), equal to the `far_left_zeros` receipt's 113.6545027. The class swings are also what limits the Brandt-free removal: the weights multiply the ideal-count zeros' displacement δ ≈ 1e−3 … 4e−5 (H84). Receipt `compute/receipts/2026-10-27_positive_chase/`, §0.4 item 14, H89.
Bears on: §0.4 items 7 and 10; H84 (the registered connection), H78 (I5, the ℤ[ω] counts), H82, `dual_remainder` (the obstruction), H80 (the CM window is the definite ℚ(ω) theta).
