# The thesis's two shells and complex time, set against the front-law run (2026-10-26)

Read-only. Nothing was written in rh-lean or new-physics. Paths: NP = /Users/tomblackburn/Developer/new-physics,
RH = /Users/tomblackburn/Developer/rh-lean, TF = NP/thesis_final, WICK = TF/16_riemann_hypothesis/"Classical RH from Wick
Rotation and Ricci Flow on Supersingular Isogeny Graphs.md". Variables: u is the theta (Mellin) variable, t is the height
on s = 1 + it. The run uses t for both; I keep them apart here.

## Verdict, short

* **The thesis's "two shells" are a different object.** They are the two 120-root shells of the Elser–Sloane golden fold of
  E₈: |π∥|² = 4 and 4φ², or quaternion norms N = 1 and τ² in FKN's coordinates. The thesis's "Wick rotation" is the Galois map
  √5 → −√5, and the thesis says this map "swaps the two shells". Read precisely, it fixes the rational shell and sends the
  golden one off the root set. They are not shells of the CM(−108) edge theta, they are not indexed by j·m ∈ {1, 4}, and the
  involution involved is not Fricke W. Today's gross_waldspurger receipt says outright that the Galois swap "is NOT the time
  mirror".
* **What the thesis does have, exactly, is Tom's addendum's mechanism at p = 167, on lattices rather than on the edge
  theta.** Script 70 shows that Poisson duality u ↦ 1/u on the Hom-lattice thetas is the Fricke involution W_167. W permutes
  the classes: 11 fixed and 2 swapped pairs, {4,6} and {7,8}. The W = −1 (golden) sector is supported on exactly those four
  swapped cells (Ch.4 (xi)). So "fixed elements carry only the even part; the odd part is the antisymmetric difference over
  swapped pairs" is in the thesis at 167. It is not in the thesis for the CM(−108) edge theta.
* **Tom's "the two shells swap in the involution" holds as an exact identity for the run's shells.** On the theta side,
  s ↔ 2 − s is ι: g(u) ↦ u⁻²g(1/u), and ι sends shell (j, m) to shell (m, j). For real coefficients, on Re s = 1 the parity
  under s ↔ 2 − s is Re/Im. So Im E is exactly the Mellin transform of the ι-odd part of g. The fixed shell (1,1) contributes
  nothing to Im E (exactly, at every order, not only at leading order). The swapped pair contributes 2(c₁₄ − c₄₁)·sin(t log 2)·K_{it}(4X).
  I checked the algebra and confirmed it numerically (mpmath via sage -python, 12 digits).
  * The run itself already used ι as the W-odd projector: `fl_odd.py` defines g_odd(u) = (g(u) − u⁻²g(1/u))/2.
  * Identifying ι with W (rather than only with s ↔ 2 − s) rests on gross_waldspurger's "(ii)∘(i) is the identity".
  * The sentence is in the thesis only in the Galois/E₈ sense and in the 167-lattice sense above, not for this edge.
* **"Complex time" never means u ↦ 1/u in the thesis or the bridge.** It means three things:
  * in the thesis, Wick t → −iτ (heat kernel), the Galois map, η ↦ iη, or a complex phase z in a family of involutions;
  * in the bridge, the vertical shift s → s + iT (CMShift).
  None of these produces a second shell. The thesis does not predict sin(t log 2), the nodes at πk/log 2, or the E₂ link.
  The nearest thesis object is KISSING_COMPLEX_TIME §4. There the two-flip phase δ_q(ρ) = γ log q − iσ log q has gains
  q^{±σ}. At q = 2 these are formally the two shells' Mellin multipliers 2^{±(s−1)}. The thesis note itself says no
  theta/Brandt realisation of these phases was shown.

## 1. The thesis's two shells (question 1)

**The defining statement**, WICK l.432–437 (§5.2a):
> "The **Wick rotation** σ: √5 → −√5 (§5.2) is the nontrivial Galois automorphism of the icosian ground field ℚ(√5). One
> automorphism does two jobs: it swaps the orbit-a pair 1/φ ↔ −φ, and it swaps the two shells of the Elser-Sloane fold,
> {σ₁, σ₁φ²} = {4, 6 + 2√5} ↔ {4, 6 − 2√5}, whose Galois-invariant field norm is (6 + 2√5)(6 − 2√5) = 16 = σ₁² (the
> substrate golden fold, Chapter 4)."

WICK l.450–452 repeats it: "the automorphism σ swaps both the orbit-a pair and the two golden-fold shells".

**What the shells are**, TF/04_substrate/chapter.md l.7855–7866 (§4.5.2c "The golden fold as Wick rotation — two shells, two
sectors"):
* "**Shell 1** | $4 = \sigma_1$ | … | 120 | crystallographic";
* "**Shell 2** | $4\varphi^2 \approx 10.47$ | $4 + 4\varphi$ (golden) | 120 | quasicrystalline".

**Indexing.** The shells are indexed by the norm of an E₈ root under the golden projection, or by icosian norm. Ch.4
l.1523–1528:
> "120 roots with N(a) = 1 and 120 roots with N(a) = τ² = τ + 1, ratio φ² — the two shells of the Elser-Sloane fold of
> §4.5.2c, in Feingold-Kleinschmidt-Nicolai's coordinates. Their involution * maps the N = 1 shell to itself (120/120) and the
> N = τ² shell entirely out of the root set (0/120, to N = σ²)".

So the indexing is by norms 1 and τ² (not 1 and 4). It is not j·m, not the CM-embedding orientations, and not time
orientations, except through the identification Ch.4 l.7898–7903 marks as a proposal:
> "Calling them a Wick rotation adds a physical proposal: the continuation acts on a time coordinate and an action, whereas the
> fold here acts on root vectors. The proposed dictionary assigns the rational-norm shell to a Euclidean sector and the
> golden-norm shell to a Lorentzian sector."

**Scepticism on "swaps".** By Ch.4 l.1526–1528 (above), the Galois involution fixes Shell 1 and sends Shell 2 out of the root
set. The bridge's icosian strand corrects this further: NP/research/bridge_2026-10/notes/2026-10-24_icosian_strand.md l.67–69,
"`*` preserves the additive E₈ lattice, 120 images of norm 2 and 120 of norm 4 … 'outside the lattice' should read 'outside the
240-root set'". So WICK's "swaps the two shells" is a swap of the norm pair {4, 6+2√5} ↔ {4, 6−2√5}, not an exchange of
Shell 1 with Shell 2. The map that does carry Shell 1 onto Shell 2 is multiplication by the unit, not an involution. Ch.4
l.7876–7878: M_φ "maps Shell 1 **bijectively onto** Shell 2".

**The 167 lattice-level swap (closest to the run).** TF/16_riemann_hypothesis/sage/70_poisson_dual_is_fricke.sage, docstring:
> "Poisson duality on the 225 Hom-lattices L_ij = I_i * conj(I_j) at p = 167 vs the Fricke/Atkin-Lehner involution
> W_167 = B_167(167)." … "D Poisson summation receipt: sum_L exp(-pi t Q) = covol^{-1} t^{-2} sum_dual exp(-pi Q^dual / t)"

Its output `_out/70_poisson_dual_is_fricke.json` gives:
* `"pi: 11 fixed classes + 2 swapped pairs": true`;
* `"swapped_pairs": [[4, 6], [7, 8]]`;
* `"exact isometry: dual(L_ij) ~ winning partner globally, all 225": true`, with winners `"pi(i),j"` and `"i,pi(j)"` (225/225).

`"pi(i),pi(j)"` matches only 209/225. The bridge record paraphrases this as "the Fricke partner `L_{π(i)π(j)}`"
(TF/16_riemann_hypothesis/BRIDGE_RECORD_2026-10-21_to_25.md l.1009). That is not what the JSON says; the partner is one-sided.

Ch.4 l.1617 puts the golden (W = −1) eigenvectors "**supported on exactly four cells $\{4, 6, 7, 8\}$**", which are exactly the
swapped cells.

## 2. Complex time, Wick, the shift (question 2)

**Thesis meanings:**
* **Wick t → −iτ on the Brandt operator.** WICK l.384–386: "The **Wick rotation** t → −iτ on the Brandt operator converts
  oscillatory time evolution e^{−iBt} into the decaying heat kernel e^{−Bτ}."
* **The Galois map as Wick.** WICK l.404: "The Wick rotation on the orbit-a sector IS the Galois conjugation of the golden
  field ℚ(√5)".
* **η ↦ iη, a second "Wick" face.** Ch.4 l.1609–1611: "The framework has two operations it has called the Wick rotation: the
  Galois conjugation $\sqrt5 \to -\sqrt5$ on the golden pair (§4.5.2c), and now, from (x), the automorphism $\eta \mapsto i\eta$
  of the time cell." Ch.4 l.1621–1622: "**two faces, disjoint supports, not one involution.**"
* **A complex phase in a family of involutions.** TF/16_riemann_hypothesis/KISSING_COMPLEX_TIME_INVOLUTION_SWING_2026-09-12.md
  l.66–72: "F(z) = I − P + cos(z) X + sin(z) Y. … F(z)|_pair = [[0, exp(−iz)], [exp(iz), 0]]". The same note, l.127–137:
  > "Let rho = 1/2 + sigma + i gamma. If the actual arithmetic scale step at q were realized by a two-flip phase difference
  > delta_q(rho) = −i(rho−1/2) log(q) = gamma log(q) − i sigma log(q), its two gains would be q^sigma and q^(−sigma). …
  > This is an explicit proposed matching to test, not a derived resonance law."
* **The spiralling involution.** Ch.4 l.3314–3322: "**Complex time turns the sheet flip into a spiraling involution, but not
  yet a Navier--Stokes solution.** … $J_\phi=e^{i\phi Q}\mathcal W e^{-i\phi Q}$". Ch.4 l.3337: "Equal rates preserve the finite
  chiral lock; unequal rates have exact defect $4(\omega_1-\omega_2)^2$".
* **Wick continuation of moments.** Ch.4 l.6523 and l.6546: "Complex time has a precise algebraic effect. With
  $W=\operatorname{diag}(1,1,1,i)$ … This is an exact Wick continuation of the tensor algebra, not a real positive graph
  generator or a dynamical selection of time."
* **The time mirror is Fricke W, and W is not a time reversal.** TF/12_cosmology_gravity/chapter.md l.367–369: "Since $W$ is
  linear and commutes with $B$, $We^{-itB}W=e^{-itB}$: $W$ alone does not reverse Schrödinger time."

**Bridge meaning (the "shift"):**
* NP/openai-math/lean/OAI/Bridge/CMShift.lean l.16–17: "`shiftedSignal_translate`: **complex time.** The shifted signal is
  `x^{iT}` times the signal of `1/L(η, s + iT)`. The shift by `iT` is a translation of the vertical contour."
* NP/brandt_bridge/LIVE_PROOF.md l.249–250: "`timeIntegrated_kernel` is the same identity on every line `Re s = σ` (complex
  time), with the same right side". l.397–398: "Complex time is a congruence and changes nothing".

**Does any of these produce the second shell?** No.
* The second shell is not a Wick image u ↦ iu: the shells are real two-sided exponentials, and u ↦ iu would make them
  oscillatory.
* It is not the s ↔ 2 − s sheet of the first shell either: (1,1) is ι-fixed, so its image is itself.
* (1,4)/(4,1) is a different term, at Bessel argument 4X rather than 2X. The pair are dilates of one ι-fixed shell at doubled
  X: u⁻¹e^{−X(u+4/u)} = ½h(u/2) and u⁻¹e^{−X(4u+1/u)} = 2h(2u), with h(u) = u⁻¹e^{−2X(u+1/u)}. ι exchanges the two dilations.
* The Mellin multipliers of those dilations are 2^{±(s−1)}, pure phases 2^{±it} on Re s = 1. So the pair is a "complex-time
  phase" only in the sense of KISSING §4 at q = 2: equal gains exactly on the level's centre line σ = 1 (KISSING's σ = 0 about ½).
* No thesis or bridge file makes this identification. KISSING l.137–140: "The calculation does NOT show that every zero of xi
  supplies such a state, that the theta/Brandt realization induces these phase differences, or that the full vacuum evolution
  is bounded."

**sin(t log 2), the nodes πk/log 2, the frequency log 4 of E₂.** None of these is in the thesis.
* Searched: "sin(t log 2)", "t log 2", "πk/log", "π/log 2", "log 4" in TF, NP/research, brandt_bridge, openai-math.
* The bridge knows E₂ = P = 1 + 2·4^{−s} and its zeros. NP/research/bridge_2026-10/sage_2026-10-24/joint_weil/RESULTS.md l.44
  has "(P = 1 + 2·4^{−s}, …"; l.70 has "P: γ = (2k+1)π/log 4 (9 below 40)". NP/brandt_bridge/LIVE_PROOF.md (§8 TEST,
  PHOTON_RESULTS) lists the photon level's E₂ Ward zeros at 50021 as "(2.22, 6.75, 11.28, 15.81)".
* The exact relation, which I checked numerically: |E₂(½ + it)| = |1 + 4^{−it}| = 2|cos(t log 2)|, so
  sin²(t log 2) = 1 − |E₂(½+it)|²/4.
  * The run's odd nodes πk/log 2 are where 4^{−it} = 1, where |E₂(½+it)| is largest (2).
  * E₂'s zeros (2k+1)π/log 4 are where |sin(t log 2)| = 1, so the W-odd edge amplitude is largest there.
  * Same period π/log 2, offset by half a period.
* This is forced by 2² = 4. Nothing here shows a common origin. A plausible one is the inert prime 2 of ℤ[ω]: norm 4 is the
  first norm above 1 that 2 contributes, and E₂ is the 2-Euler factor. That is untested.

## 3. Fricke parities and the two shells (question 3)

**The thesis puts the W-odd sector on the golden pair and the W-even sector on everything else, at level 167.**
* WICK l.166–175: "15 = 13 (W = +1) + 2 (W = −1). The W = −1 sector is exactly the orbit-a golden pair {1/φ, −φ}".
* TF/12_cosmology_gravity/chapter.md l.386: "**The orbit-a golden pair $\{1/\varphi, -\varphi\}$ is EXACTLY the $W = -1$
  sector.**"

**It does not assign the Elser–Sloane shells to the two Fricke parities.** The shells are read Euclidean/Lorentzian by
"[identification]", and the Galois map that "swaps" them is not W. RH/compute/receipts/2026-10-26_gross_waldspurger/RESULTS.md
l.111–114: "It is NOT the time mirror: W is −1 on both golden forms, while σ exchanges them. The thesis's 'the time mirror IS the
place swap' (29_time_mirror H5) conflates a scalar with a permutation that happen to act on the same 2-dim space at 167." The
source is TF/12_cosmology_gravity/sage/29_time_mirror_counts_and_the_energy_budget.sage l.17–18: "H5 … so the time mirror IS the
place swap".

**"Even channel leading, odd channel a remainder" is in the thesis's W1 note, for a different object and a different rate.**
TF/16_riemann_hypothesis/notes/W1_archimedean_witness_2026-09-02.md l.113–118:
> "δ_p^+(r) − δ_p^-(r) = 2√p(p−1)logp·cos(r logp)/(πD(r)) → 0 like O(log(p)/√p) … The ENTIRE log-conductor divergence lives in
> the Fricke-EVEN (trace) channel; the Fricke-ODD (Atkin–Lehner −1) channel is asymptotically NEGLIGIBLE."

That concerns level-p scattering phases. The odd channel is suppressed by a power, O(log p/√p), at frequency log p. In the run
the suppression is exponential, e^{−2X} = e^{−4π√p/108}, at frequency log 2. Same shape (even leading, odd small), different law.
The run's "W1's channel law (H35) appearing in the front" is an analogy, not a match.

## 4. "Not fully done" about complex time and the shift (question 4)

* **Tom, verbatim** (session transcript 2508b358…jsonl, 2026-10-26T10:43): "okay I think you're testing some. stuff not fully
  done with complex time and the shfit.. but agree the new idea hecek relationship what happened ot. grassmiaiand and the
  polydian".
* **Tom, 2026-10-26T15:47**: "there is two shells that is known read the theiss. on Λ⁻ front needed a second shell. complex
  time".
* **The session's reply to the first message** (same transcript, the next assistant turn):
  > "**Complex time and the shift.** You are right that I set them aside … in Lean the time integral is a congruence (same
  > kernel on every line), the levels' shifted signals converge to OpenAI's, and two pieces still carry a `sorry` (the
  > complex-time photon theorem and the tower probe at ½), with the spectral bound of the time-integrated kernel numerics only.
  > I left them out of the units because they are OpenAI-tree only and their inputs are RH-strength".
  * Checked: NP/openai-math/lean/OAI/Bridge/PhotonSignal.lean l.227–232, `photonSignalTower_exists`, "**The target (open).** …
    This is RH-strength" ends in `sorry`.
* **Register**, RH/dag/plans/2026-10-26_hints_register.md:
  * H7 (l.104–113): Tom "shouldn't we be using comlpex time" / "isn't all our shit in complex time". Status: "The DH positive
    control for this instrument (expected exponent ≈ 0.81, `R(½) ~ N^{0.31}`) was **not run**".
  * H59 (l.516–520): Tom "you're missing some thing from the wick rotation.. you've barely looked ait". Status: "Wick →
    lower-boundedness of the generator untested".
* **The thesis's own open items on complex time:**
  * KISSING l.84–87: "The geometry has supplied the family; it has not supplied z as a function of physical time, the branch
    selection, or the rate. It has also not supplied a 6-pi rather than 2-pi winding prescription."
  * Ch.4 l.6546–6552: "[identification/open] for the physical stencil, time choice and windowed dynamics".
  * TF/12_cosmology_gravity/chapter.md l.1608: "complex time $z=t+i\beta$, golden depth $n$, and graph-flow time $\tau$ are
    distinct variables."
* None of these says the second shell, u ↦ 1/u, or the Λ⁻ front is the unfinished part. That is my inference only: the
  unfinished complex-time items are about the phase z (rate, branch, and its realisation on the theta/Brandt side). The run's
  2^{±it} phases of the (1,4)/(4,1) pair are one concrete theta-side realisation of a two-flip phase, at q = 2.

## 5. Tom's addendum: "the two shells swap in the involution"

**(a) Is it in the thesis?**
* In words, yes, but for the Elser–Sloane shells and the Galois "Wick" (WICK l.434–436, quoted in §1). Read precisely, that is
  not a swap of the two shells (Ch.4 l.1526–1528).
* In mechanism, yes, at p = 167 on Hom lattices: Poisson u ↦ 1/u = Fricke W, with 11 fixed classes and 2 swapped pairs, and the
  W-odd sector supported on the swapped cells (script 70; Ch.4 l.1617).
* For the CM(−108) edge theta and its shells (j, m), no. The thesis has no edge theta, no Bessel K, and no (1,4) shell.

**(b) The algebra (confirmed).**
1. Mellin: ∫₀^∞ u⁻¹e^{−X(ju+m/u)}u^{s−1}du. Substitute u = √(m/j)·v; the result is (m/j)^{(s−1)/2}·2K_{s−1}(2X√(jm)).
2. For (j, m) = (1, 4) and (4, 1) at s = 1 + it: (m/j)^{(s−1)/2} = 4^{±it/2} = e^{±it log 2}, and 2X·√4 = 4X = 8π√p/108.
   * Sum: 2K_{it}(4X)·[(c₁₄ + c₄₁)cos(t log 2) + i(c₁₄ − c₄₁)sin(t log 2)].
   * K_{it}(x) is real for real x > 0, so Im = 2(c₁₄ − c₄₁)·sin(t log 2)·K_{it}(8π√p/108). This is the run's formula.
   * The antisymmetric factor is 4^{it/2} − 4^{−it/2} = 2i·sin(t log 2).
3. Check: sage -python + mpmath, X = 4.115, (c₁₄, c₄₁) = (1.7, −0.4). The quadrature and the closed form agree to 12 digits at
   t = 3.3, π/log 2 and 11.7. At t = π/log 2 the imaginary part is about 1e−38, i.e. zero.
4. The involution. G(2−s) = Mellin of (ιg)(u) = u⁻²g(1/u), and ι(u⁻¹e^{−X(ju+m/u)}) = u⁻¹e^{−X(mu+j/u)}. So ι swaps
   (j,m) ↔ (m,j) and fixes (1,1).
   * For real g, G(2 − s) = G(s̄) = conj G(s) on Re s = 1, so Re G is the Mellin transform of (g + ιg)/2 and i·Im G that of
     (g − ιg)/2.
   * Hence Im E ≡ 0 for any ι-fixed g, exactly. The one-shell failure is a parity fact, not an approximation.
   * The run's numbers fit: at 5003, Δ = c₁₄ − c₄₁ = −55.9 with 4X = 16.46 gives (Δ/4)e^{−4X}(1 − e^{−4.5X}) ≈ −9.9e−7, the
     measured g_odd(2) (tables.md T6).
5. **Whether ι is W.** RH/compute/receipts/2026-10-26_gross_waldspurger/RESULTS.md l.108–109: "The FE is Λ(2−s; x, y) =
   Λ(s; x, Wy), because each L(f,s) has sign ε_f = its W eigenvalue. So (ii)∘(i) is the identity". With that, W acts on the
   level data as s ↔ 2 − s, i.e. as ι on the edge theta.
   * The bridge's Lean also has the Fricke field as u ↦ 1/u: BRIDGE_RECORD l.1070–1071, "`theta_dual_fricke` (`θ_D(1/y) = −y² θ_S(y)` from `L.fricke`)".
   * Caveat: that is an S ↔ D map. The statement "W = ι on g = θ_S − 6θ_a" uses gross_waldspurger's identity, which I did not
     rerun.

**(c) Which "complex time" the thesis means.**
* The thesis means Wick t → −iτ (heat kernel), the Galois map, η ↦ iη, or a complex phase z of an involution family.
* The bridge means s → s + iT.
* Neither calls u ↦ 1/u "complex time"; the thesis calls Fricke W the "time mirror".
* So the run's second shell is the Fricke/time-mirror swap ι acting on a pair of shells, not a Wick rotation u ↦ iu. The
  complex-time content appears only as the phases 2^{±it} that ι exchanges, which formally matches KISSING's two-flip phase at
  q = 2.

**Verdict on the addendum.** As an identity, it holds: the involution swaps (1,4) ↔ (4,1) and fixes (1,1); the W-odd edge is
c₁₄ − c₄₁ with Mellin signature 2i·sin(t log 2); the single shell has no odd part. In the thesis, it holds only as (i) a
verbal statement about the Elser–Sloane shells under the Galois map, which is a different involution on different shells and
is imprecise as written, and (ii) the exact Poisson = Fricke swap of Hom lattices at 167.

## 6. What the front-law run rediscovered, what it adds, and what the thesis has (question 5)

**Rediscovered (already in the thesis or bridge):**
* Fricke duality is u ↦ 1/u on thetas: script 70 at 167, and the bridge's `theta_dual_fricke`.
* An involution acting as a permutation has its odd sector on the swapped pairs: script 70 plus Ch.4 l.1617, at 167.
* "Fricke-even channel leading, odd channel negligible" as a slogan: W1 l.117–118, a different object at rate 1/√p.
* The E₂ zero lattice (2k+1)π/log 4: joint_weil, bridge.

**Adds (not in the thesis or bridge):**
* The edge theta's product form u⁻¹e^{−X(u+1/u)} with X = 2π√p/108, and the closed form E = 2C(p)K_{s−1}(4π√p/108).
* The Bessel turning point at t = 0.1164√p, and the record's 0.0741√p as its tangent linearisation.
* |C|/√(p/108) depending only on p mod 27, predicted at six unseen levels.
* The sign rule for Ξ_p collisions.
* The (1,4)/(4,1) pair, with Im E = 2(c₁₄ − c₄₁)sin(t log 2)K_{it}(8π√p/108) and p-independent nodes at πk/log 2.
* The exact statement that one ι-fixed shell has Im E ≡ 0.
* The algebraic tie sin²(t log 2) = 1 − |E₂(½+it)|²/4 (§2; a coincidence forced by 2² = 4, not tested as a mechanism).

**Thesis has, run lacks:**
* The lattice-level identification of the involution (exact isometry of dual Hom lattices with Fricke partners; 11 + 2·2
  structure at 167).
* The support of the odd sector on the swapped cells.
* The KISSING complex-phase involution family, with gains q^{±σ} as a proposed "resonance" criterion.
* The run derives none of c_jm from the quaternion lattice. Script 70's method (dual Hom lattices = Fricke partners by exact
  isometry) is the obvious tool for deriving c₁₄ − c₄₁ from the CM(−108) order. That has not been done anywhere.

**For H79.** Do not call the second shell's mechanism new. Cite three things:
1. WICK §5.2a l.432–437 for Tom's "two shells … swap in the involution" in the thesis's own sense: the Elser–Sloane shells
   under the Galois map. Note that it is a different involution (gross_waldspurger: σ ≠ W) on different shells.
2. TF/16_riemann_hypothesis/sage/70_poisson_dual_is_fricke.sage with Ch.4 l.1617 for the exact mechanism (Poisson u ↦ 1/u =
   Fricke W; fixed vs swapped; odd sector on swapped pairs) at 167.
3. KISSING §4 l.127–137 for complex-time phases q^{±(s−½)} as a proposed, unrealised matching.

What H79 can still call new: the CM(−108) edge-theta shells, the Bessel law, the (1,4)/(4,1) coefficients and nodes, C(p) by
p mod 27, and the sign rule.

## 7. Sceptical notes

* The run's shell set 𝒩 = {1, 4, …} comes from one node frequency.
  * If shells were indexed by norms of ℤ[ω]-ideals (my guess, untested), norm 3 (ramified) would give a (1,3)/(3,1) pair at
    Bessel argument 2√3·X < 4X. It would decay more slowly than (1,4) and put odd nodes at 2πk/log 3.
  * The measured nodes are at πk/log 2 only. The run does not say why (1,3) is absent, and that needs saying before the shell
    set is written as a law.
* The bridge record's "Fricke partner L_{π(i)π(j)}" (BRIDGE_RECORD l.1009) does not match script 70's JSON. The JSON gives
  π(i),j or i,π(j) at 225/225, and π(i),π(j) at 209/225.
* WICK's "swaps the two shells" is contradicted in letter by Ch.4 l.1526–1528 and by the bridge's icosian strand l.67–69.
* The "complex time" of Tom's 15:47 message may mean the 2^{±it} phases of the pair; nothing in the files says which meaning he
  intends.
* Tom's 10:43 words ("stuff not fully done with complex time and the shfit") are ambiguous: the "stuff" being tested, or the
  thesis/bridge work. The session's reply took it as the bridge's CMShift work.

Files read: RESULTS.md and tables.md of exp_front_law; WICK; TF/04_substrate/chapter.md (l.1300–1640, 3310–3380, 6518–6552,
7855–7925); TF/12_cosmology_gravity/chapter.md (l.365–548, 1608, 2246–2262); KISSING_COMPLEX_TIME_INVOLUTION_SWING_2026-09-12.md
(all); "Riemann Hypothesis as Vacuum Stability …" (l.20–30, 120–135, 192–215); sage/70 (docstring and JSON); W1 note
(l.105–130); BRIDGE_RECORD (grep plus l.1005–1016); CMShift.lean, PhotonSignal.lean (headers, sorry); brandt_bridge/LIVE_PROOF.md
(l.240–256, 390–400, 1012–1030, 2945–2960); icosian and quasicrystal strand notes; RH hints register (H7, H33, H34, H46, H59,
C4, counts); RH LIVE_PROOF §0.4 item 8 and the 2026-10-26 §8 entries (the working tree is mid-merge on
`merge/receipts-2026-10-26` with conflict markers at §0.4); the gross_waldspurger RESULTS (l.105–118); the session transcript
(Tom's messages).
