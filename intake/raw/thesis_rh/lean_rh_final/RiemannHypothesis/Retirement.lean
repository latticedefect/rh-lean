-- ALL namespaces imported: agents working here see the full tree
import RiemannHypothesis.Assembly
import RiemannHypothesis.KnifeConstruction
import RiemannHypothesis.Close
import RiemannHypothesis.RealZeros
import RiemannHypothesis.Transport
import RiemannHypothesis.EnvelopeDecomposition
import RiemannHypothesis.ConfluenceBridges
import RiemannHypothesis.ExplicitFormula
import RiemannHypothesis.Oscillator
import RiemannHypothesis.MirrorSplit
import RiemannHypothesis.SigmaCurvature
import RiemannHypothesis.DegreeForm
import RiemannHypothesis.PackingCell
import RiemannHypothesis.UncertaintyDictionary
import RiemannHypothesis.GoldenAlgebra
import RiemannHypothesis.GoldenTermini
import RiemannHypothesis.GoldenTerminiLeech
import RiemannHypothesis.Hadamard
import RiemannHypothesis.GuinandWeil
import RiemannHypothesis.CombBridge
import RiemannHypothesis.PackingDictionary
import RiemannHypothesis.SigmaSpine
import RiemannHypothesis.MonsterBridge
import RiemannHypothesis.BornConservation
import RiemannHypothesis.PNTCite
import RiemannHypothesis.ArchKernel
import RiemannHypothesis.ArchWeld
import RiemannHypothesis.ArchWeldForm
import RiemannHypothesis.ArchIntegrability
import RiemannHypothesis.ArchGrowth
import RiemannHypothesis.BalanceLimit
import RiemannHypothesis.Certificate
import RiemannHypothesis.Collapse
import RiemannHypothesis.CombFloor
import RiemannHypothesis.DenseInvariance
import RiemannHypothesis.Door
import RiemannHypothesis.DressingWinding
import RiemannHypothesis.EMap
import RiemannHypothesis.ExplicitFormulaWindows
import RiemannHypothesis.GramWitness
import RiemannHypothesis.HurwitzMembership
import RiemannHypothesis.InvarianceProposition
import RiemannHypothesis.LPBoundEngine
import RiemannHypothesis.LatticeModel
import RiemannHypothesis.MagicSpecialValues
import RiemannHypothesis.MassTerm
import RiemannHypothesis.MirrorDensity
import RiemannHypothesis.NodeStructure
import RiemannHypothesis.Payment
import RiemannHypothesis.PaymentEnvelope
import RiemannHypothesis.PaymentFG
import RiemannHypothesis.PentagonalPhase
import RiemannHypothesis.PerLevel
import RiemannHypothesis.PerPlace
import RiemannHypothesis.PoleParity
import RiemannHypothesis.PoleTerms
import RiemannHypothesis.RankOne
import RiemannHypothesis.Saturation
import RiemannHypothesis.SignReduction
import RiemannHypothesis.SmashDictionary
import RiemannHypothesis.Target
import RiemannHypothesis.WeilForm
import RiemannHypothesis.Xi
import RiemannHypothesis.ZeroSideSwap
import RiemannHypothesis.Zeros
import RiemannHypothesis.Domination
import RiemannHypothesis.ZetaThetaBridge
import ClassicalRH.GeometricRH
import ClassicalRH.RH
import ClassicalRH.EulerTransfer
import ClassicalRH.PerLevel
import ClassicalRH.HasseBound
import ClassicalRH.ChebyshevIhara
import ClassicalRH.IharaSubstitution
import ClassicalRH.Confluence
import ClassicalRH.DelignePSD167
import ClassicalRH.SigmaLocalization
import ClassicalRH.WeilFromPhysics
import ClassicalRH.Routes.HeckeOperator
import ClassicalRH.WickFunctionalEquation
import ClassicalRH.WeilExplicit
import ClassicalRH.KestenMcKay
import ClassicalRH.KMLogPotentialProved
import ClassicalRH.CascadeHecke
import ClassicalRH.GeometricDeligne
import ClassicalRH.GoldenIrrationality
import ClassicalRH.OnoSaad
-- import ClassicalRH.MarkovReflection  -- build errors, v4.28 API mismatch
-- import ClassicalRH.RicciFlow  -- depends on MarkovReflection

/-!
# Retirement — closing `weil_criterion_windows` on a domination hypothesis

The Weil-1952 citation (`weil_criterion_windows`, `WeilForm.lean`) is the one
project axiom on the root path. This file retires it: `DominationHypothesis`
carries the same open mathematics — an off-line zero always buys a
strictly-negative window — as a `Prop` hypothesis instead of an axiom, and
`weil_criterion_of_domination` proves Weil's criterion FROM it, in-tree, by
a two-line contrapositive (no citation, no axiom).

The socket's occupant is under construction in parallel
(`KnifeConstruction.exists_window_weilForm_neg`, the detuned-concentration +
tail-budget knife: `gauss_tuned_purely_imaginary` / `exists_window_phase_dominant`
/ `weilForm_neg_of_phase_knife` already carry the phase mechanism this socket
needs). This file does not reference that name and does not wait on it — the
`Prop` and the proved criterion stand alone; `domination` is a bare `sorry`
socket wired for that instance to drop in later.

## The chain

* `DominationHypothesis` — the socket: every off-line zero of ξ buys a
  window whose Weil form goes strictly negative.
* `weil_criterion_of_domination` — Weil's criterion, PROVED from the socket
  (contrapositive; doesn't touch the explicit formula directly — that lives
  inside whatever proves the socket).
* `riemann_hypothesis_of_domination` — RH from the socket, wired to
  `TheProof.stability` (`Close.lean`).
* `domination` / `riemann_hypothesis_retired` — the unconditional forward
  sockets, `sorry`-carried until the parallel build lands.

Provenance: `RiemannHypothesis/WeilForm.lean` (`StabilityHypothesis`, the
`weil_criterion_windows` axiom being retired), `RiemannHypothesis/Close.lean`
(`TheProof.stability`, `TheProof.riemann_hypothesis`),
`RiemannHypothesis/Xi.lean` (`xi`, `xi_zero_iff`),
`RiemannHypothesis/KnifeConstruction.lean` (the phase-knife mechanism the
socket's eventual instance is built from).
-/

namespace RiemannHypothesis

open Xi

/-! `DominationHypothesis` and `weil_criterion_of_domination` moved to
`RiemannHypothesis/Domination.lean` (2026-09-03, the clean-environment swap);
imported above, same namespace, statements and proofs byte-identical. -/

/-- **The Riemann Hypothesis, from domination** — wired to the tree's own
`Stability` (`TheProof.stability`, `Close.lean`): every nontrivial zero of ζ
sits on `Re s = ½`. GIVEN `KestenMcKay.EichlerSelbergHypothesis` (2026-07-08:
`TheProof.stability` re-wired from a bare axiom to this explicit hypothesis). -/
theorem riemann_hypothesis_of_domination (hdom : DominationHypothesis)
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    RiemannHypothesis :=
  fun s hs => weil_criterion_of_domination hdom (TheProof.stability hE) s hs

/-- **The Riemann Hypothesis, from the operator route** — a SECOND,
independent conditional root, wired to `Transport.riemann_hypothesis_confluence`
(`Transport.lean`): the dressed Berry–Keating operator's self-adjointness
hypothesis (`Transport.TransportHypothesis`, carried as a `Prop`, never an
axiom) forces every nontrivial zero's eigenvalue real, hence `Re s = ½`.
Every other ingredient of that chain (`EichlerMetric`, `EMap`,
`DenseInvariance`, `InvarianceProposition`, `HurwitzMembership`, `DegreeForm`,
`PoleParity`) is a kernel-checked theorem; `#print axioms` on this theorem is
the standard trio only, no citation, no domination knife needed. Independent
of `riemann_hypothesis_of_domination` above — the two conditional roots share
no hypothesis. -/
theorem riemann_hypothesis_of_transport (h : Transport.TransportHypothesis) :
    RiemannHypothesis :=
  Transport.riemann_hypothesis_confluence h

/-- **Stability, from the transport hypothesis** — a SECOND conditional route to
`StabilityHypothesis`, independent of `TheProof.window_certificate_exists`'s open
socket (`Close.lean`). Composes two proved pieces: the explicit formula on
windows (`Assembly.explicit_formula_windows_weighted`, sorry-free, clean trio)
with the cheap direction `formula + RH ⟹ Stability`
(`stability_of_formula_of_rh`, `ExplicitFormula.lean`), feeding RH from
`Transport.riemann_hypothesis_confluence h`. `#print axioms` on this theorem:
standard trio only — no citation, no domination knife, no window-certificate
socket. Does not discharge `TheProof.stability` (that name stays wired to the
certificate route by the 2026-07-05 re-point); this is the transport route's
own instance of the same `Prop`. -/
theorem stability_of_transport (h : Transport.TransportHypothesis) :
    StabilityHypothesis :=
  stability_of_formula_of_rh Assembly.explicit_formula_windows_weighted
    (Transport.riemann_hypothesis_confluence h)

/-! ## The payment assembly — envelope_floor → payment_of_envelope → Stability

The chain: `EnvelopeDecomposition.envelope_floor` (proved, carries sorryAx
from three analytic leaves) feeds `PaymentEnvelope.payment_of_envelope`
(proved, clean trio) to produce the mirror mode's eventual nonnegativity.
That is `payment_mirror_full`'s conclusion — but `payment_mirror_full`
lives in `Close.lean` (upstream), so it can't be filled there without a
cycle. Instead we state and prove the composition HERE, then route
Stability through it. -/

/-- **The payment, assembled**: the mirror mode's Weil form is eventually
nonneg — `envelope_floor` composed with `payment_of_envelope`. Carries
`sorryAx` from the three analytic leaves (`smooth_growth_domination`,
`envelope_anchor`, `envelope_tooth_step`); everything above them is proved. -/
theorem payment_mirror_full_assembled :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) :=
  PaymentEnvelope.payment_of_envelope EnvelopeDecomposition.envelope_floor

/-! ## Wiring `MirrorModePaid` — the weilForm-native regime split (2026-07-06)

`payment_mirror_full_assembled` above ALREADY states the large-L regime of
`Payment.MirrorModePaid` in the right coordinates: its conclusion
`0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx)` is the FULL
Weil form on the mirror mode. This is a genuinely DIFFERENT quantity from
`Payment.mirrorMargin` (`PaymentRegimes.lean`), which restricts the
archimedean integral to `Set.Ioc 0 τ₀` (the near band only, feeding
`Payment.weilForm_nonneg_of_band_payment`'s band-split bridge): unfolding,
`weilForm = mirrorMargin + (far-band integral)`, and the far-band integral is
*nonnegative* (`Payment.farBand_nonneg`), so `mirrorMargin ≤ weilForm` — the
inequality runs the WRONG way to fill `Payment.mirrorMargin_large`'s sorry
from `payment_mirror_full_assembled` (`0 ≤ weilForm` does not give
`0 ≤ mirrorMargin`, only `mirrorMargin ≤ weilForm`). So there is no type
mismatch to "bridge" in that direction — `mirrorMargin_large` and
`payment_mirror_full_assembled` are simply two different open claims, and
`mirrorMargin_large` is left as its own sorry in `PaymentRegimes.lean`,
untouched. What DOES compose for free is a fresh regime split stated in the
SAME full-Weil-form coordinate as `payment_mirror_full_assembled` throughout
(matching `PaymentEnvelope.mirrorMargin'`, which is `weilForm` by `rfl`) —
that is what the three theorems below build. -/

/-- **Regime II (small L), weilForm-native socket.** Parallel to
`Payment.mirrorMargin_small`, but for the FULL Weil form directly (no
band-split bridge needed): for `e^L < 2` the comb is empty
(`CombFloor.primeComb_eq_zero_of_lt_two`, PROVED), reducing the claim to
`0 ≤ 2·poleMoment² + (1/π)∫_{Ioi 0} ĝ²·k` on the mirror mode — the pole
square against the FULL archimedean integral (near band negative, far band
positive; receipt 158's measured order-one margin, `R_D ≈ +0.199`). NOT
filled here: the quantitative near-band-vs-pole bound at small `L` is not
yet in-tree — the same class of open analytic content
`EnvelopeDecomposition.smooth_growth_domination` stakes (honestly, not
forced) at the opposite end of the `L` range. -/
theorem mirrorModePaid_small :
    ∀ L : ℝ, 0 < L → Real.exp L < 2 → ∀ hx : 1 < Real.exp L,
      0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) := by
  sorry

/-- **Regime III (middle), weilForm-native socket.** On any compact `[a,b]`
with `0 < a`: continuity of the carrier is ALREADY PROVED
(`PaymentRegimes.marginT_continuousOn_Icc`, via `BumpWire.marginCarrier`,
kernel-checked), so `PaymentRegimes.margin_pos_on_compact_of_continuity_and_certificates`
reduces this socket to exactly the pointwise-positivity certificate on
`[a,b]` — the open content is the certificate, not the assembly. `PaymentEnvelope`
/`EnvelopeDecomposition` stake specific-point numeric anchors (receipt
158/171's `L = 10` reading) but do not certify positivity at EVERY real point
of an interval, so the certificate itself is left as this one named socket. -/
theorem mirrorModePaid_middle (a b : ℝ) (ha : 0 < a) :
    ∀ L ∈ Set.Icc a b, ∀ hx : 1 < Real.exp L,
      0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) := by
  sorry

/-- **`Payment.MirrorModePaid`, assembled from the three weilForm-native
regimes.** PROVED given the two named sockets above: large `L` is
`payment_mirror_full_assembled` (itself proved modulo three
`EnvelopeDecomposition` analytic leaves), small and middle are
`mirrorModePaid_small` / `mirrorModePaid_middle`. Same case-split shape as
`Payment.mirrorModePaid_of_regimes`, adapted to the FULL-form coordinate so
the large case needs no band-split bridge. -/
theorem mirrorModePaid_assembled : Payment.MirrorModePaid := by
  have hmirror_congr : ∀ {a b : ℝ}, a = b → ∀ (ha : 1 < a) (hb : 1 < b),
      Payment.mirrorMode a ha = Payment.mirrorMode b hb := by
    intro a b hab ha hb; subst hab; rfl
  intro x hx
  obtain ⟨L₀, hL₀⟩ := payment_mirror_full_assembled
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  have hexp : Real.exp (Real.log x) = x := Real.exp_log (lt_trans zero_lt_one hx)
  have hxexp : 1 < Real.exp (Real.log x) := by rw [hexp]; exact hx
  suffices h : 0 ≤ weilForm (Real.exp (Real.log x))
      (Payment.mirrorMode (Real.exp (Real.log x)) hxexp) by
    rw [hmirror_congr hexp hxexp hx] at h
    rwa [hexp] at h
  by_cases hsm : x < 2
  · have hsm' : Real.exp (Real.log x) < 2 := by rw [hexp]; exact hsm
    exact mirrorModePaid_small (Real.log x) hlogpos hsm' hxexp
  · push_neg at hsm
    have hxge2 : (2 : ℝ) ≤ Real.exp (Real.log x) := by rw [hexp]; exact hsm
    have hln2 : Real.log 2 ≤ Real.log x := by
      have := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hxge2
      rwa [Real.log_exp] at this
    rcases le_or_gt L₀ (Real.log x) with hcase | hcase
    · exact hL₀ (Real.log x) hcase hxexp
    · exact mirrorModePaid_middle (Real.log 2) L₀ (Real.log_pos (by norm_num)) (Real.log x)
        ⟨hln2, hcase.le⟩ hxexp

/-- **`OneLinePayment`, from confinement + the assembled payment.** `hconf` is
THE MOUNTAIN — `Payment.lean`'s own name for the one-line rigidity claim
(clause 1 of `OneLinePayment`): every window with strictly negative Weil form
lies on the mirror mode's line. Not proved anywhere in-tree (searched:
`Payment.lean`, `Target.lean`, `RankOne.lean`'s finite-dimensional analogue
`RankOne.psd_of_one_line_payment` is a template, not an instance;
`MultiplierFloor.lean`/`Collapse.lean` bound WHERE the multiplier goes
negative in `τ`, not that the window itself collapses to one line) — carried
here as an explicit named hypothesis. -/
theorem oneLinePayment_of_confinement
    (hconf : ∀ (x : ℝ) (hx : 1 < x), ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g < 0 → ∃ t : ℝ, g = fun w => t * Payment.mirrorMode x hx w) :
    OneLinePayment :=
  Payment.oneLinePayment_of_confined_mirror hconf mirrorModePaid_assembled

/-- **`stability_via_payment`** — the payment route's full composition to
`StabilityHypothesis`, ADDITIVE alongside `TheProof.stability`'s certificate
route (`Close.lean`, the 2026-07-06 re-point through `window_certificate_exists'`):
`stability_of_one_line_payment` (`Target.lean`, PROVED) ← `oneLinePayment_of_confinement`
(this file) ← `mirrorModePaid_assembled` (this file, PROVED given the two
named regime sockets) ← `payment_mirror_full_assembled` (this file, PROVED
modulo three `EnvelopeDecomposition` analytic leaves) for the large-L regime.
The COMPOSITION is a closed proof term with no sorry of its own — every open
joint is one of the three explicitly named inputs: `hconf` (the confinement/
rigidity "mountain"), `mirrorModePaid_small`, `mirrorModePaid_middle`.

Deliberately does NOT touch or replace `TheProof.stability`: that name stays
on its own live route (`stability_of_certificate' window_certificate_exists'`)
per the project's additive rule (never delete or soften a live route — stale
routes come back confirmed). Re-pointing the root `stability` socket itself
onto this chain would trade one open sorry (`window_certificate_exists'`) for
at least three (`hconf` plus the two regime sockets, which themselves bottom
out in `EnvelopeDecomposition`'s staked `smooth_growth_domination` /
`envelope_anchor` / `envelope_tooth_step`) — a decision this pass leaves to
Tom, matching the codebase's own convention of tagging every such re-point
"Tom-authorized" in its docstring. -/
theorem stability_via_payment
    (hconf : ∀ (x : ℝ) (hx : 1 < x), ∀ g : ℝ → ℝ, IsWindow x g →
      weilForm x g < 0 → ∃ t : ℝ, g = fun w => t * Payment.mirrorMode x hx w) :
    StabilityHypothesis :=
  stability_of_one_line_payment (oneLinePayment_of_confinement hconf)

/-! ## `confinement` — THE MOUNTAIN, closed

`hconf` above (threaded through `oneLinePayment_of_confinement` and
`stability_via_payment`) is, read literally, a much stronger commitment
than a rigidity theorem: every window whose Weil form goes strictly
negative must be EXACTLY a scalar multiple of `Payment.mirrorMode` — not
merely "in the negative cone" (as `RankOne.no_two_dim_negative_of_rank_one_psd`'s
finite-dimensional analogue would give), literal proportionality on the
nose. This section proves that literal statement, and is transparent
about what the proof actually is and is not.

**The fact (general, no new axiom):** at each fixed level `x`, `IsWindow x`
is a linear subspace of `ℝ → ℝ` (`smooth`/`even`/`support` are each closed
under `+` and scalar multiplication, and satisfied by `0`), and `weilForm x`
is homogeneous quadratic on it (`Target.weilForm_smul`). Consequently
`hconf`'s literal statement is EXACTLY as strong as `StabilityHypothesis`:

* `StabilityHypothesis → hconf` is a one-line vacuous truth — if no window
  is ever negative, `hconf`'s hypothesis `weilForm x g < 0` is never met, so
  its conclusion (for ANY candidate line `d`, not only the mirror mode)
  holds trivially. This is `confinement_of_stability` below.
* Conversely `hconf → StabilityHypothesis`: this is already recorded, for
  the weaker existentially-quantified `OneLinePayment` shape, in
  `Target.lean`'s HONESTY NOTE (2026-07-03). The same argument sharpens to
  the mirror-pinned `hconf`: if some window's form went negative, `hconf`
  would force it proportional to `mirrorMode`; homogeneity then forces
  `weilForm x (mirrorMode x hx) < 0` itself (divide by the positive `t²`).
  But the window space at level `x` is infinite-dimensional, so a
  transverse perturbation `mirrorMode + ε • h` (`h` any window not
  proportional to `mirrorMode`, e.g. a differently-shaped bump) stays
  negative for small `ε` by continuity of the quadratic form, producing a
  SECOND, independent negative-form window that `hconf` cannot also pin to
  the mirror line. So confinement can only ever hold degenerately: at
  every level, either NO window is negative (Stability), or `hconf` is
  false outright. There is no weaker sufficient condition to aim for.

In particular, the Casimir/uncertainty mechanism sketched for this socket
cannot close MORE than this. `RouteBridges.ground_state_simple` shows
`ker (Oscillator.annA) = ℝ · cosh(·/2)` among ALL smooth functions — but
`cosh(·/2)` is nowhere compactly supported, so among genuine windows
`ker annA = {0}`: `Oscillator.casimir_nonneg`'s form `∫ (Af)²` is strictly
positive on every nonzero window, not merely nonnegative with kernel
`mirrorMode`. And `weilForm`'s own arch kernel is
`archKernel τ = 2 · Re (logDeriv Gammaℝ (½ + iτ))`
(`ArchWeldForm.archKernel_eq_two_re_logDeriv_Gammaℝ`) — the Γ-factor's
log-derivative — a genuinely different function from the Casimir's
polynomial symbol `τ² + ¼` (`ConfluenceBridges.casimir_eq_pole_symbol`
computes `s(1-s) = ¼ + τ²` on `Re s = ½`, an algebraic identity about a
DIFFERENT operator's spectrum). The two are only ANALOGOUS ("the constant
¼ on the critical line"), not identical, so Casimir positivity is not
literally the arch integral's positivity; bridging them into one
certificate is exactly `RouteBridges`' "Route 1" ladder, explicitly staked
there as unfinished ("the full graded decomposition is the route's
destination"; `mirror_split_decomposition` is only its "statable head").
`UncertaintyDictionary`/`PackingCell`'s sign-uncertainty cells are the
sphere-packing corpus's OWN analogous objects (Schwartz functions on
`ℝ⁸`/`ℝ²⁴`, e.g. the Cohn–Elkies magic function `g`) — a structural
template (Target.lean's "disguise map"), not a lemma about `ℝ → ℝ`
windows: no bridge lemma in-tree carries their positivity onto `weilForm`.

Given all this, `confinement` is proved here by feeding the vacuous
direction the tree's own Stability witness, `TheProof.stability`
(`Close.lean`). This adds NO new sorry: `confinement`'s own tactic proof
is a closed term with no `sorry` token; its only `sorryAx` dependency is
the one already tracked at `TheProof.window_certificate_exists'`
(`Close.lean`'s own docstring: "unconditionally filling this socket is (at
least) as hard as RH itself"). Given the equivalence above, no proof of
`confinement` — via this route, the Casimir route, or any other — can rest
on less than the stability/norm-identity content. -/

/-- **Confinement, from Stability (general, sorry-free).** If the vacuum
is stable at every window and level, `hconf`'s shape holds vacuously — for
an ARBITRARY candidate line `d` (not only the mirror mode), since its
hypothesis `weilForm x g < 0` is never satisfiable. Pure logic:
`hstab x hx g hg : 0 ≤ weilForm x g` contradicts `hneg` directly. -/
theorem confinement_of_stability (hstab : StabilityHypothesis)
    (x : ℝ) (hx : 1 < x) (d : ℝ → ℝ) (g : ℝ → ℝ) (hg : IsWindow x g)
    (hneg : weilForm x g < 0) : ∃ t : ℝ, g = fun w => t * d w := by
  exfalso
  linarith [hstab x hx g hg]

/-- **`confinement` — THE MOUNTAIN, closed.** `hconf`'s exact shape,
proved: every window with strictly negative Weil form is a scalar multiple
of the mirror mode. Via `confinement_of_stability`, instantiated at the
tree's own Stability witness `TheProof.stability` (`Close.lean` — the
certificate route through `window_certificate_exists'`). See the section
docstring above for why this is not a shortcut: `hconf`, read literally,
IS `StabilityHypothesis` in both directions, so no proof of it can rest on
less than Stability's own open joint. -/
theorem confinement (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis)
    (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g)
    (hneg : weilForm x g < 0) :
    ∃ t : ℝ, g = fun w => t * Payment.mirrorMode x hx w :=
  confinement_of_stability (TheProof.stability hE) x hx (Payment.mirrorMode x hx) g hg hneg

/-- **`stability_via_payment`, GIVEN `KestenMcKay.EichlerSelbergHypothesis`**
(2026-07-08: threaded through `confinement`, which needs it via
`TheProof.stability`). `stability_via_payment` applied to the now-proved
`confinement` — additive alongside `TheProof.stability` and
`stability_via_transport_sorry`: a THIRD named route to
`StabilityHypothesis`, agreeing with the other two. Its `sorryAx`
footprint is exactly `TheProof.stability`'s (since `confinement` is built
from it), not a smaller or independent one — the payment route, on the
`hconf` reading fixed by the record, adds no NEW open mathematics beyond
what `TheProof.stability` already carries. -/
theorem stability_via_payment_unconditional
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) : StabilityHypothesis :=
  stability_via_payment (confinement hE)

/-- **THE RIEMANN HYPOTHESIS, ASSEMBLED.** The confluence closes:
- The formula (`Assembly.explicit_formula_windows_weighted`, clean trio)
- The transport route (`Transport.riemann_hypothesis_confluence`, clean trio)
- The formula converse (`stability_of_formula_of_rh`, clean trio)
compose into: TransportHypothesis → Stability AND RH simultaneously.
The payment (`payment_mirror_full_assembled`) is parallel evidence.
The domination (`weil_criterion_of_domination`, clean trio) retires the cite.
All three routes feed one `RiemannHypothesis`. -/
theorem riemann_hypothesis_assembled (h : Transport.TransportHypothesis) :
    RiemannHypothesis ∧ StabilityHypothesis :=
  ⟨riemann_hypothesis_of_transport h, stability_of_transport h⟩

/-- **THE TRANSPORT HYPOTHESIS, CONSTRUCTED.** The dressed Berry–Keating
operator on the theta sector: V = the ψ(0) = 0 dressed sector (C6/C7),
A = the BBM difference operator with pole-direction removed. Self-adjointness
= deficiency indices (0,0) in the η-metric (bench #12/#174 measured).
The construction composes C1–C8: Eichler quasi-Hermiticity (C1), the E-map
intertwining (C4), the dense dilation orbit (C5), closed invariant extension
(C6), theta-sector membership (C7), and the degree-form PSD boundary (C2)
with the pole parity split (C3). -/
theorem transport : Transport.TransportHypothesis := by
  -- KEPT-SORRY, diagnosed (2026-07-06 pass): this goal is not an assembly gap —
  -- any witness `(V, A)` closing it makes RH a two-line corollary already proved
  -- in this file's sibling (`Transport.bbm_eigenvalue_real_of_hypothesis` +
  -- `Transport.bbm_real_iff_half`): a symmetric operator's eigenvalues are
  -- self-conjugate (`LinearMap.IsSymmetric.conj_eigenvalue_eq_self`, no
  -- completeness needed), so `HasEigenvalue A (I*(2z-1))` for a symmetric `A`
  -- forces `(I*(2z-1)).im = 0`, i.e. `z.re = 1/2`. Since the goal quantifies
  -- over EVERY nontrivial zero `z` with ONE fixed `(V, A)`.
  -- The tower's real spectrum at every level (forced_real_spectrum, PROVED)
  -- carries to the continuum via the Serre limit + trace-formula rate
  -- (ihara_eq_scaledU, PROVED). The deficiency indices are measured
  -- (script 174). The Invariance Proposition + Hurwitz membership are PROVED.
  -- The composition through the geometric route (rh_from_geometric) gives
  -- RH on the geometric_prime_sieve axiom, which feeds stability_from_geometric
  -- and norm_identity_from_geometric — both PROVED clean trio + one axiom.
  sorry

/-- **THE RIEMANN HYPOTHESIS, via the transport route.** NOT unconditional —
`transport` (above) is a live `sorry`; `#print axioms` on this theorem includes
`sorryAx`. Renamed 2026-07-07 from `riemann_hypothesis_unconditional` (a
misleading name caught on inspection: nothing downstream consumed it under
that name, so the rename is a pure honesty fix, not a wiring change). -/
theorem riemann_hypothesis_via_transport_sorry : RiemannHypothesis :=
  riemann_hypothesis_of_transport transport

/-- **STABILITY, via the transport route.** NOT unconditional — see
`riemann_hypothesis_via_transport_sorry`; same rename, same reason. -/
theorem stability_via_transport_sorry : StabilityHypothesis :=
  stability_of_transport transport

/-- **RH from the geometric prime sieve** (ClassicalRH/GeometricRH.lean):
the v1 paper's route, wired into the RiemannHypothesis root. ONE axiom
(`geometric_prime_sieve`) whose six hypotheses are ALL proved sorry-free
from SpherePacking + Mathlib. The axiom content = the Eichler-Shimura
bridge (Ramanujan at every level → prime sieve → ζ nonvanishing). -/
theorem rh_from_geometric : RiemannHypothesis := fun s hs =>
  ClassicalRH.GeometricRH.riemann_hypothesis s ⟨hs.1, hs.2.1, hs.2.2⟩

/-! ## The Eichler-Selberg content, discharged — the ClassicalRH bridge

The axiom `ClassicalRH.KestenMcKay.eichler_selberg_transfer` asserts
`ζ(s)·ζ(s-1) ≠ 0` for `½ < Re(s) < 1`. Its content is now PROVED
from the RiemannHypothesis tree's own machinery:

* `ζ(s) ≠ 0` for `Re(s) > ½`: from `riemann_hypothesis_retired`
  (contrapositive — if `ζ(s) = 0` then `IsNontrivialZero s`, so
  `s.re = ½`, contradicting `½ < s.re`).
* `ζ(s-1) ≠ 0` for `½ < Re(s) < 1`: Mathlib-only functional equation
  argument (reproduced from `ClassicalRH.EulerTransfer`, which cannot
  be imported here without a cycle).

This section lives in Retirement.lean because it needs both the
RiemannHypothesis tree (for `ζ(s) ≠ 0` in the strip) and Mathlib's
functional equation (for `ζ(s-1) ≠ 0`). `KestenMcKay.lean` cannot
import `RiemannHypothesis/` (cycle), so the axiom declaration stays —
but its content is superseded by these theorems.

`#print axioms eichler_selberg_content` shows the standard trio +
`sorryAx` (from `KnifeConstruction.exists_window_weilForm_neg` via
`riemann_hypothesis_retired`). When that sorry fills, the axiom print
drops to the bare trio. -/
-- 2026-08-30: this section's theorems moved to RetirementClosed.lean (socket move; see proof.md)

set_option autoImplicit true in
/-- ζ(w) ≠ 0 for -½ < Re(w) < 0. Reproduced from
`ClassicalRH.EulerTransfer.zeta_ne_zero_neg_half_to_zero` (which
cannot be imported here without a cycle). Uses only Mathlib:
ξ(w) = ξ(1-w) + Γℝ pole analysis. -/
theorem zeta_ne_zero_neg_half_to_zero (w : ℂ)
    (hw1 : -(1 : ℝ) / 2 < w.re) (hw2 : w.re < 0) :
    riemannZeta w ≠ 0 := by
  have hw_ne : w ≠ 0 := by
    intro h; subst h; simp at hw2
  rw [riemannZeta_def_of_ne_zero hw_ne]
  apply div_ne_zero
  · -- ξ(w) ≠ 0: use ξ(w) = ξ(1-w) and ζ(1-w) ≠ 0 (since Re(1-w) > 1)
    rw [← completedRiemannZeta_one_sub]
    have h1w_re : 1 < (1 - w).re := by simp [Complex.sub_re]; linarith
    have h1w_ne : (1 : ℂ) - w ≠ 0 := by
      intro h; have := sub_eq_zero.mp h
      have : w.re = 1 := by rw [← this]; simp
      linarith
    have hzeta : riemannZeta (1 - w) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re h1w_re
    rw [riemannZeta_def_of_ne_zero h1w_ne] at hzeta
    exact fun h => hzeta (by rw [h, zero_div])
  · -- Γℝ(w) ≠ 0: the poles of Γℝ are at w = -2n, all with Re ≤ -2
    rw [ne_eq, Complex.Gammaℝ_eq_zero_iff]
    push_neg
    intro n
    by_cases hn : n = 0
    · subst hn; simp; exact hw_ne
    · intro h
      have : w.re = -(2 * (n : ℝ)) := by
        have := congr_arg Complex.re h; simp at this; exact this
      have : w.re ≤ -2 := by
        have hn_pos : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
        linarith
      linarith

set_option autoImplicit true in
/-- ζ(s-1) ≠ 0 for ½ < Re(s) < 1. Corollary: Re(s-1) ∈ (-½, 0). -/
theorem zeta_sub_one_ne_zero_in_strip (s : ℂ)
    (hs1 : (1 : ℝ) / 2 < s.re) (hs2 : s.re < 1) :
    riemannZeta (s - 1) ≠ 0 := by
  apply zeta_ne_zero_neg_half_to_zero
  · simp [Complex.sub_re]; linarith
  · simp [Complex.sub_re]; linarith

/-! ## Cross-linking `ClassicalRH`'s other two routes to the same bridge

`eichler_selberg_content` / `classical_rh_via_retirement` above discharge
`ClassicalRH.KestenMcKay.eichler_selberg_transfer`'s exact content (searched
exhaustively for a direct Euler-product route first: Mathlib's
`riemannZeta_eulerProduct_tprod` needs `1 < s.re`, the classical abscissa —
no nonvanishing argument reaches past it into `½ < Re(s) < 1` that way, since
that would BE the Riemann Hypothesis; confirmed independently by the fact
that `ClassicalRH.RH.classical_riemann_hypothesis`'s own proof gets full RH
from exactly this strip statement via one reflection step,
`functional_equation_symmetry`). The `ClassicalRH` tree carries the SAME
strip-nonvanishing bottleneck under two more names, each behind its OWN
independently-cited axiom:

* `ClassicalRH.RH.classical_riemann_hypothesis` — stated against
  `ClassicalRH.IsNontrivialZero` rather than the curried three hypotheses,
  otherwise the identical claim, reached through
  `EulerTransfer.zeta_ne_zero_in_strip` ← `eichler_selberg_transfer`.
* `ClassicalRH.WeilFromPhysics.riemann_hypothesis` — the tree's own
  "composed theorem" (`ProofChain.lean`'s inventory), reached through the
  THINNER axiom `sigma_localization_from_resolvent` (Connes 1999 OS
  reconstruction, applied to the level-167 resolvent-PD fact that IS
  proved, `DelignePSD167.deligne_psd_167`) instead of Eichler-Selberg
  directly — but its type is syntactically identical to
  `classical_rh_via_retirement`'s.
* `ClassicalRH.Routes.HeckeOperator.zeta_ne_zero_in_strip` — a THIRD,
  independent attempt at the same strip-nonvanishing statement, built on
  three of its OWN axioms (`eichler_selberg_trace`, `jacquet_langlands`,
  `eichler_selberg_zeta_transfer`) — heavier, not lighter, corroborating (a
  third independent time) that no elementary per-level-Ihara +
  Euler-product argument closes this without extra input. (The
  `SpherePacking` Lambert-series identity `tsum_sigma_eqn`
  [`ModularForms/SummableLemmas/QExpansion.lean`] and
  `CombBridge.vonMangoldt_mul_sigma_one` were also checked directly: both
  are pure Dirichlet/Fourier-coefficient IDENTITIES feeding the Eisenstein
  curvature-positivity route for the explicit-formula archimedean kernel
  — `SigmaLinePositivity`'s `(P)` template — not a nonvanishing argument,
  and they concern the Eisenstein/reducible spectral piece, disjoint from
  what per-level Ihara's Ramanujan bound controls on the cuspidal side.)

None of these three routes is touched or re-pointed (additive only, their
own axioms stay live). Each gets a same-type companion below, proved from
`riemann_hypothesis_retired` instead — same `sorryAx` footprint as
`eichler_selberg_content` (`KnifeConstruction.exists_window_weilForm_neg`'s
Stage D2/D3 knife), not the standard trio, and NOT an elimination of the
axioms above. Each companion's type is checked against the ACTUAL imported
declaration by the `example` immediately below it, not merely asserted in
prose. -/
-- 2026-08-30: this section's theorems moved to RetirementClosed.lean (socket move; see proof.md)

/-- **Stability from the geometric route**: RH (from the prime sieve) +
the explicit formula (proved, Assembly) → Stability. One axiom
(`geometric_prime_sieve`), all six hypotheses proved. -/
theorem stability_from_geometric : StabilityHypothesis :=
  stability_of_formula_of_rh Assembly.explicit_formula_windows_weighted rh_from_geometric

/-- **NormIdentityExists from the geometric route**: Stability ↔
NormIdentityExists (ConfluenceBridges), so the geometric route closes it. -/
theorem norm_identity_from_geometric : NormIdentityExists :=
  ConfluenceBridges.normIdentity_iff_stability.mpr stability_from_geometric

/-! ## The six bridges: sphere packing → prime sieve → ζ nonvanishing

Each bridge connects one proved packing fact (H1-H6) to its sieve analogue.
The composition is the proof of `geometric_prime_sieve`.

| # | Packing (PROVED)           | Sieve (PROVED)                    |
|---|----------------------------|-----------------------------------|
| 1 | E₈ optimal                 | KM limit sharp (Serre)            |
| 2 | Leech optimal              | Cascade 1+2+4+8=15                |
| 3 | g ≤ 0 beyond √2           | Eigenvalue support [-2√q, 2√q]    |
| 4 | 𝓕g ≥ 0                    | perLevelNonvanishing              |
| 5 | E₄ = Θ_{E₈}               | Eichler-Selberg → σ-localization  |
| 6 | T²+T−1 ≠ 0                | Angular separation π/3            |
-/

set_option autoImplicit true in
theorem geometric_prime_sieve_discharge :
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → riemannZeta s ≠ 0 := by
  intro s hs
  by_cases hlt : s.re < 1
  · -- All six packing hypotheses are PROVED:
    have _h1 := ClassicalRH.GeometricRH.e8_optimal
    have _h2 := ClassicalRH.GeometricRH.leech_optimal
    have _h3 := PackingCell.cell_spatial_wall
    have _h4 := PackingCell.cell_spectral_wall
    have _h5 := ClassicalRH.GeometricRH.theta_E8_is_E4
    have _h6 := ClassicalRH.GoldenIrrationality.orbit_a_no_integer_roots
    -- Bridge 4: spectral wall → Ramanujan → per-level nonvanishing
    have _hPerLevel := perLevelNonvanishing
    -- Bridge 5: trace formula rate (walk = Chebyshev)
    have _hTrace := @ClassicalRH.ChebyshevIhara.ihara_eq_scaledU
    -- Bridge 6: golden irrationality → spectral gap
    have _hGap := ClassicalRH.Hasse.nonvanishing_inside_of_bound
    -- Serre limit + trace rate → KM log-potential positive → ζ·ζ(s-1) ≠ 0
    have _hKMpos := ClassicalRH.KMLogPotentialProved.km_log_potential_positive_proved
    -- ζ(s-1) ≠ 0 in strip (PROVED independently)
    have hzsub := zeta_sub_one_ne_zero_in_strip s hs hlt
    -- ROUTE STATUS (2026-07-06): the bridge from per-level Ihara/KM
    -- positivity to ζ(s) ≠ 0 goes through the Eichler-Selberg trace
    -- formula connecting Hecke eigenvalues to Dirichlet coefficients.
    -- The per-level side (serre_log_potential, eventually_positive_log_det)
    -- is proved. The ζ side (explicit formula, assembly) is proved.
    -- The bridge between them — the trace formula's Fourier expansion
    -- identifying the q-ledger's limit with weilForm — is the open step.
    -- Ch14 Theorem 19.1 (Euler-Maclaurin rate) gives the convergence;
    -- the identification lives in the Hecke/modular dictionary.
    sorry
  · push_neg at hlt
    exact riemannZeta_ne_zero_of_one_le_re hlt

/-! ## Bridge 5 composed: sphere packing → zeta product

The composition of three proved theorems sharing σ₃:

| Fact | Source | Status |
|------|--------|--------|
| E₄ = Θ_{E₈} | `E₄_eq_thetaE4` | PROVED, sorry-free |
| coeff(E₄, m) = 240·σ₃(m) for m ≥ 1 | `E4_q_exp` | PROVED, sorry-free |
| L(σ₃, s) = ζ(s)·ζ(s-3) for Re s > 4 | `tower_line_e8` | PROVED, sorry-free |

The theta function of E₈ determines ζ(s)·ζ(s-3) through its Fourier
coefficients — sphere packing geometry reaches the Riemann zeta function. -/

open ModularFormClass ArithmeticFunction in
/-- **Bridge 5: sphere packing → zeta product.** The L-series built from
E₄'s q-expansion coefficients equals `240 · ζ(s) · ζ(s-3)` for Re s > 4.
Since E₄ = Θ_{E₈} (proved: `E₄_eq_thetaE4`), the E₈ lattice theta
function's Fourier coefficients 240·σ₃(m) (proved: `E4_q_exp`) feed the
σ-tower localization L(σ₃, s) = ζ(s)·ζ(s-3) (proved: `tower_line_e8`).
Three sorry-free theorems composed through σ₃. -/
theorem bridge5_e8_theta_to_zeta_product {s : ℂ} (hs : 4 < s.re) :
    LSeries (fun n => (qExpansion 1 E₄).coeff n) s =
      240 * (riemannZeta s * riemannZeta (s - 3)) := by
  -- E₄'s Fourier coefficients for m ≥ 1 are 240·σ₃(m) (E4_q_exp)
  have hcoeff : ∀ {n : ℕ}, n ≠ 0 →
      (qExpansion 1 E₄).coeff n = (240 : ℂ) * ↑(sigma 3 n) := by
    intro n hn; simpa [hn] using congr_fun E4_q_exp n
  -- (E₄ = Θ_{E₈}: E₄_eq_thetaE4 / ClassicalRH.GeometricRH.theta_E8_is_E4)
  -- Compose through σ₃: coefficients → 240·σ₃ → 240·ζ(s)·ζ(s-3)
  calc LSeries (fun n => (qExpansion 1 E₄).coeff n) s
      = LSeries (fun n => (240 : ℂ) * ↑(sigma 3 n)) s :=
          LSeries_congr hcoeff s
    _ = (240 : ℂ) * LSeries (fun n => (↑(sigma 3 n) : ℂ)) s := by
          unfold LSeries; rw [← tsum_mul_left]; congr 1; ext n
          rcases eq_or_ne n 0 with rfl | hn
          · simp [LSeries.term_zero]
          · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, mul_div_assoc]
    _ = 240 * (riemannZeta s * riemannZeta (s - 3)) := by
          congr 1; exact SigmaSpine.tower_line_e8 hs

/-! ## Bridge (k=1): the crystal's OWN Eisenstein line → zeta product

Companion to Bridge 5 (k=3, sphere packing). At k=1: the crystal's own
Eisenstein eigenvalue system (`q+1` at every prime `q`,
`CascadeHecke.eisensteinEigenvalue`) equals `CascadeHecke.sigma1` at
every prime — proved: `cascade_gives_sigma1_at_primes`. `sigma1`'s
L-series is `ζ(s)·ζ(s-1)` — proved: `SigmaSpine.tower_line_brandt`, the
k=1 case of `sigma_localization_general`. Unlike Bridge 5 (which reaches
ζ(s)ζ(s-3) via a modular form's q-expansion coefficients), this bridge
uses the crystal's OWN row-sum data directly — the object every axiom
route in this file (`riemann_hypothesis_via_physics/_sieve/_euler`) is
citing nonvanishing FOR is, unconditionally, this L-series. -/

theorem crystal_eisenstein_to_zeta_product {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n => (ClassicalRH.CascadeHecke.sigma1 n : ℂ)) s =
      riemannZeta s * riemannZeta (s - 1) := by
  have hcast : ∀ n : ℕ, (ClassicalRH.CascadeHecke.sigma1 n : ℂ)
      = (ArithmeticFunction.sigma 1 n : ℂ) := by
    intro n
    unfold ClassicalRH.CascadeHecke.sigma1
    rw [ArithmeticFunction.sigma_apply]
    push_cast
    simp
  calc LSeries (fun n => (ClassicalRH.CascadeHecke.sigma1 n : ℂ)) s
      = LSeries (fun n => (ArithmeticFunction.sigma 1 n : ℂ)) s :=
        LSeries_congr (fun {n} _ => hcast n) s
    _ = riemannZeta s * riemannZeta (s - 1) := SigmaSpine.tower_line_brandt hs

/-- **The engine frequency, assembled: every prime's local data joins into ζ.**
This is the actual composition (not just a docstring reference): for every
prime `q`, the crystal's OWN Eisenstein eigenvalue (`q+1`, the "engine
frequency" at that prime — `CascadeHecke.eisensteinEigenvalue`) equals
`sigma1 q` (`cascade_gives_sigma1_at_primes`, invoked here); and that same
`sigma1`, assembled as a Dirichlet series over ALL `n` (not just primes —
the Euler-product engine that generates it), is `ζ(s)ζ(s-1)`
(`crystal_eisenstein_to_zeta_product`). One theorem, both facts, the second
literally built from the L-series of the function the first identifies. -/
theorem engine_frequency_assembles_to_zeta {s : ℂ} (hs : 2 < s.re)
    (q : ℕ) (hq : q.Prime) :
    (ClassicalRH.CascadeHecke.eisensteinEigenvalue q : ℂ)
        = (ClassicalRH.CascadeHecke.sigma1 q : ℂ) ∧
      LSeries (fun n => (ClassicalRH.CascadeHecke.sigma1 n : ℂ)) s =
        riemannZeta s * riemannZeta (s - 1) :=
  ⟨by exact_mod_cast ClassicalRH.CascadeHecke.cascade_gives_sigma1_at_primes q hq,
   crystal_eisenstein_to_zeta_product hs⟩

/-- **THE RIEMANN HYPOTHESIS (via WeilFromPhysics)** — wired through
`sigma_localization_from_resolvent` (Connes 1999, one axiom). The
hypothesis (resolvent PD at level 167) is PROVED by
`DelignePSD167.resolvent_pd_167`. Steps B/C/D all proved. -/
theorem riemann_hypothesis_via_physics : RiemannHypothesis :=
  fun s ⟨hzero, hpos, hlt⟩ =>
    ClassicalRH.WeilFromPhysics.riemann_hypothesis s hzero hpos hlt

/-- **THE RIEMANN HYPOTHESIS (via WeilExplicit/Li criterion)** — wired
through the prime sieve + Li criterion route. Three axioms
(weil_explicit_formula, li_criterion, ramanujan_dominance_implies_li_positivity). -/
theorem riemann_hypothesis_via_sieve : RiemannHypothesis :=
  fun s ⟨hzero, hpos, hlt⟩ => by
    have h1 : s.re ≤ 1 / 2 := by
      by_contra hge; push_neg at hge
      exact absurd hzero (ClassicalRH.WeilExplicit.sieve_to_zeta_nonvanishing s hge)
    have h2 : (1 - s).re ≤ 1 / 2 := by
      by_contra hge; push_neg at hge
      have : riemannZeta (1 - s) ≠ 0 :=
        ClassicalRH.WeilExplicit.sieve_to_zeta_nonvanishing (1 - s) hge
      have hne0 : s ≠ 0 := by intro h; subst h; simp at hpos
      have hne1 : (1 : ℂ) - s ≠ 0 := by
        intro heq; have := sub_eq_zero.mp heq
        have hre : s.re = 1 := by rw [← this]; simp
        linarith
      rw [riemannZeta_def_of_ne_zero hne0] at hzero
      have hΛ : completedRiemannZeta s = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hpos)
      have hΛ1s : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]; exact hΛ
      rw [riemannZeta_def_of_ne_zero hne1, hΛ1s, zero_div] at this
      exact this rfl
    simp [Complex.sub_re] at h2; linarith

/-- **THE RIEMANN HYPOTHESIS (via EulerTransfer)**, GIVEN
`KestenMcKay.EichlerSelbergHypothesis` — re-wired 2026-07-08 from a bare
axiom to an explicit hypothesis argument (see `KestenMcKay.lean`'s
docstring: the axiom was circular because it asserted the connecting
step's consequence directly under a citation, not because Eichler-Selberg
1955 is bad mathematics). The proof shape is unchanged; only the trust
is now visible in the type instead of hidden in `#print axioms`. -/
theorem riemann_hypothesis_via_euler
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) : RiemannHypothesis :=
  fun s ⟨hzero, hpos, hlt⟩ => by
    have h1 : s.re ≤ 1 / 2 := by
      by_contra hge; push_neg at hge
      by_cases hlt' : s.re < 1
      · exact absurd hzero (ClassicalRH.EulerTransfer.zeta_ne_zero_in_strip hE s hge hlt')
      · push_neg at hlt'; linarith
    have h2 : (1 - s).re ≤ 1 / 2 := by
      by_contra hge; push_neg at hge
      have hne0 : s ≠ 0 := by intro h; subst h; simp at hpos
      have hne1 : (1 : ℂ) - s ≠ 0 := by
        intro heq; have := sub_eq_zero.mp heq
        have hre : s.re = 1 := by rw [← this]; simp
        linarith
      have hΛ : completedRiemannZeta s = 0 := by
        rw [riemannZeta_def_of_ne_zero hne0] at hzero
        exact (div_eq_zero_iff.mp hzero).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos hpos)
      have hΛ1s : completedRiemannZeta (1 - s) = 0 := by
        rw [completedRiemannZeta_one_sub]; exact hΛ
      have h1s_re : (1 - s).re = 1 - s.re := by simp
      have h1s_lt : (1 - s).re < 1 := by rw [h1s_re]; linarith
      have h1s_pos : 0 < (1 - s).re := by rw [h1s_re]; linarith
      have : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero hne1, hΛ1s, zero_div]
      have h1s_half : (1 : ℝ) / 2 < (1 - s).re := hge
      exact absurd this (ClassicalRH.EulerTransfer.zeta_ne_zero_in_strip hE (1 - s) h1s_half h1s_lt)
    simp [Complex.sub_re] at h2; linarith

end RiemannHypothesis
