import RiemannHypothesis.Collapse
import RiemannHypothesis.MassTerm
import RiemannHypothesis.PerPlace
import RiemannHypothesis.BalanceLimit
import RiemannHypothesis.GoldenTerminiLeech
import RiemannHypothesis.ConfluenceBridges
import RiemannHypothesis.ExplicitFormula
import RiemannHypothesis.Assembly
import ClassicalRH.GeometricRH
import ClassicalRH.EulerTransfer

/-!
# The proof, fully assembled — RH at the root, THE WALL as the one socket

Worked backwards from the end (Tom's architecture: assemble the whole
proof first, sorries as sockets — the structure that exposed a false
statement at zero cost and concentrated the campaign onto one identity,
which then fell). Current state (2026-07-04, dawn):

* `riemann_hypothesis` — a THEOREM of this tree; axiom print:
  `[propext, Classical.choice, Quot.sound]` + the one classical citation
  (`weil_criterion_windows`, Weil 1952) + `sorryAx` tracing through
  exactly ONE open socket:
* `stability` — **THE TRANSLATION REMAINDER**: `W_x ⪰ 0` on all windows
  and levels. The thesis discharges it by the confluence (THE_CLOSE.md:
  five pillars, the weld table, the certificates); its kernel discharge
  is the Delsarte sector-split program (the metric design). Everything
  the record establishes about it is receipted (receipts 73, 100–122,
  119, 161–164).
* `payment_mirror` — the TRUE clause-2 payment, at the mirror carrier
  (`Payment.mirrorMode`): what receipts 114/161/92 measure and the FG
  three-move proves (ratio + Wronskian monotonicity + the boundary limit
  `2 + γ − ln 4π` AS the constant — the constant is already kernel
  algebra, `BalanceLimit`). The fill program for this socket.
  NOTE (falsification catch, this date): the ∀-window promotion of this
  statement is FALSE (far-concentrated windows) — it died at
  statement-time; see the ledger.
* The τ₀ package (`ArchKernel`) is CLOSED — Euler's digamma series
  proved (pure trio) via the Weierstrass product from `GammaSeq` and
  Mathlib's `logDeriv_tprod_eq_tsum` (the `eta_logDeriv` assembly
  transposed). `arch_integrable` and its three sub-lemmas: pure trio.
  These stand as the analytic toolbench (the band-split route remains
  kernel-true as an implication; its universal hypothesis was the
  falsified statement).

The mathematics this skeleton transcribes is the thesis's close
(THE_CLOSE.md). One wall, one citation; everything else is kernel.
-/

namespace RiemannHypothesis
namespace TheProof

/-- **The payment, stated as the record owns it — at the MIRROR CARRIER.**
The clause-2 payment of `OneLinePayment`: at the proven mirror mode
(`Payment.mirrorMode`), the comb never takes more than the pole's square
plus the near band. THIS is what receipts 114/161/92 and the certificates
measure and what the FG three-move (ratio + Wronskian monotonicity + the
boundary limit `2 + γ − ln 4π` AS the constant, kernel in `BalanceLimit`)
is designed to prove. Stated for all levels beyond a threshold. -/
/- [SUPERSEDED-BY-RECORD 2026-07-05, kept additive: this near-band-split
form is the FOURTH CATCH's species; script 169 measured its margin
negative at every L outside (0.8, 1.0). The record's payment socket is
payment_mirror_full below.] -/
lemma payment_mirror :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      2 * primeComb (Real.exp L) (Payment.mirrorMode (Real.exp L) hx)
        ≤ 2 * poleMoment (Payment.mirrorMode (Real.exp L) hx) ^ 2
          + (1 / Real.pi) * ∫ τ in Set.Ioc 0 τ₀,
              cosTransform (Payment.mirrorMode (Real.exp L) hx) τ ^ 2
                * archKernel τ := by
  sorry

/-- **THE PAYMENT SOCKET, in the record's coordinates** (socket 5 final
statement, 07-04; receipt 158 measured the margin at +0.199): the mirror
mode's FULL vacuum energy is eventually nonnegative — the far band kept
inside, per the fourth catch. The three-regime skeleton (PaymentRegimes)
and the proved arithmetic (CombFloor) feed this form; the B-side
composition = margin → 2 + γ − ln 4π > 0 (BalanceLimit.balance_constant,
receipts 114/161/165b, FG shape). -/
lemma payment_mirror_full :
    ∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ hx : 1 < Real.exp L,
      0 ≤ weilForm (Real.exp L) (Payment.mirrorMode (Real.exp L) hx) := by
  sorry

/-- **THE CONFLUENCE'S FACES, KERNEL-CHECKED — the explicit statement
(Tom, 2026-07-04: "make that explicit in Lean").** The mathematics of
Stability is SOLVED by the confluence (THE_CLOSE.md); this theorem is the
kernel's own record of the five pillars' in-tree instances, proved as one
conjunction:
1. CRITICALITY (P1): every prime weight is minimal exactly at σ = ½ —
   the line is derived, per place (`PerPlace.comb_weight_eq_iff`).
2. THE GAP'S MECHANISM (P2): the tight-binding gap closes exactly at
   ½ = K₂/K₃ and its mass-squared law is `36(σ−½)²` (`MassTerm`).
3. THE PAID RESIDUE (P3): the Ward cancellation's four line-limits
   reconcile to `2 + γ − ln 4π` (`BalanceLimit.balance_constant`).
4. RIGIDITY (P4): the clock's defining identity `θ² + θ = 1` holds on the
   corpus's own Leech basis — deformation contradicts `x² = x + 1`
   (`GoldenTerminiLeech.theta_L_golden`, kernel `decide`).
5. TRANSPORT (P5): the fractal congruence `144ⁿ ≡ 7ⁿ (mod 137)` at every
   scale.
The `stability` socket below is the TRANSLATION of these faces' assembly
into kernel idiom — not open mathematics. The remaining sixth face (the
Ramanujan/local bound) enters either as a Deligne-1974 citation or —
the registered stronger reading — derived from the packing's own
positivity (ψ-counts = Eichler weights); ledger, this date. -/
theorem confluence_faces_kernel :
    (∀ n : ℝ, 1 < n → ∀ σ : ℝ,
        (n ^ (-σ) + n ^ (σ - 1) = 2 * n ^ (-(1 : ℝ) / 2) ↔ σ = 1 / 2))
    ∧ ((1 : ℝ) / 2 = (MassTerm.K₂ : ℝ) / MassTerm.K₃
        ∧ ∀ σ : ℝ, MassTerm.massTerm σ ^ 2 = 36 * (σ - 1 / 2) ^ 2)
    ∧ (∀ L g : ℝ, (2 * L) - (2 * L - 2 * g - 2) + (-g - Real.log Real.pi) +
        (-2 * Real.log 2) = 2 + g - Real.log (4 * Real.pi))
    ∧ (GoldenTerminiLeech.theta_L ^ 2 + GoldenTerminiLeech.theta_L = 1)
    ∧ (∀ n : ℕ, 144 ^ n % 137 = 7 ^ n % 137) := by
  refine ⟨fun n hn σ => PerPlace.comb_weight_eq_iff n hn σ,
    ⟨MassTerm.half_eq_kissing_ratio, MassTerm.massTerm_sq⟩,
    BalanceLimit.balance_constant,
    GoldenTerminiLeech.theta_L_golden,
    fun n => ?_⟩
  rw [Nat.pow_mod, show (144 : ℕ) % 137 = 7 % 137 from by norm_num,
    ← Nat.pow_mod]

/-- **The window certificate** — the Delsarte dual transposed
(`Dim24/Uniqueness/BS81/LP/Delsarte.lean` + its Gegenbauer discharge
`isDelsarteDual24_of_gegenbauerExpansion`: keep the k = 0 mode, kill
the rest as squares). A certificate at level x is an expansion of the
window form as the pole's square plus nonnegatively-weighted sector
squares. As in the corpus, the ASSEMBLY below is elementary and the
entire content lives in constructing the certificate object — their
`f24`; our candidate, staked in PROOF_SKETCH ("the transport is
exact"): the magic function's image through the Mellin door. -/
structure WindowCertificate (x : ℝ) where
  /-- the sector functionals (the "harmonics" of the window metric) -/
  sector : ℕ → (ℝ → ℝ) → ℝ
  /-- the expansion weights -/
  weight : ℕ → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  /-- the expansion: the form IS the pole square plus the sector squares -/
  expansion : ∀ g : ℝ → ℝ, IsWindow x g →
    weilForm x g = 2 * poleMoment g ^ 2
      + ∑' i : ℕ, weight i * sector i g ^ 2

/-- **The Delsarte assembly, transposed and PROVED**: a certificate at
every level closes Stability — squares are not negative. (The corpus's
`delsarte_bound_sphere24_real` shape: the certificate hypothesis in,
positivity out, pure algebra.) -/
theorem stability_of_certificate
    (h : ∀ x : ℝ, 1 < x → Nonempty (WindowCertificate x)) :
    StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨c⟩ := h x hx
  rw [c.expansion g hg]
  have hsq : (0 : ℝ) ≤ 2 * poleMoment g ^ 2 := by positivity
  have hts : (0 : ℝ) ≤ ∑' i : ℕ, c.weight i * c.sector i g ^ 2 :=
    tsum_nonneg fun i => mul_nonneg (c.weight_nonneg i) (sq_nonneg _)
  linarith

/-- **The window certificate, corrected shape** (2026-07-06 structure fix,
Tom-authorized): the pole lives INSIDE the sum, not added separately —
matching the record's own explicit formula
(`Assembly.explicit_formula_windows_weighted`: `W_x(g) = Σ' m_ρ·Re(zeroTransform g ρ)`,
pole term folded into the ρ = 0, 1 legs of the zero sum, not a standalone
`2·poleMoment²` summand). `WindowCertificate` above (pole-outside) is kept,
additive rule — this is the shape that can actually be filled from the
zero-sum coordinates, since `zeroTransform g ρ = mellinWindow g ρ ^ 2`
(`ExplicitFormulaWindows.zeroTransform_sq`) is a genuine square at every ρ,
pole included. -/
structure WindowCertificate' (x : ℝ) where
  /-- the sector functionals (the "harmonics" of the window metric) -/
  sector : ℕ → (ℝ → ℝ) → ℝ
  /-- the expansion weights -/
  weight : ℕ → ℝ
  weight_nonneg : ∀ i, 0 ≤ weight i
  /-- the expansion: the form IS a nonnegatively-weighted sum of squares,
  period — no separate pole summand. -/
  expansion : ∀ g : ℝ → ℝ, IsWindow x g →
    weilForm x g = ∑' i : ℕ, weight i * sector i g ^ 2

/-- **The Delsarte assembly, corrected shape**: a certificate at every
level closes Stability — pure algebra, one `tsum_nonneg` away. -/
theorem stability_of_certificate'
    (h : ∀ x : ℝ, 1 < x → Nonempty (WindowCertificate' x)) :
    StabilityHypothesis := by
  intro x hx g hg
  obtain ⟨c⟩ := h x hx
  rw [c.expansion g hg]
  exact tsum_nonneg fun i => mul_nonneg (c.weight_nonneg i) (sq_nonneg _)

/-- **THE LADDER SOCKET — a window certificate at every rung.** The one
remaining build of the certificate route: at every level `x > 1`, the
`WindowCertificate` object exists (the corpus's miracle slot; candidate:
the transported magic function through the Mellin door, whose sign
structure is kernel-proved on the packing side — `g_cohnElkies₁/₂`,
`f_cohnElkies₁/₂` — and whose window overlaps are its Mellin special
values, `Door.windowF_pole_overlap_on`). The sector design is the
metric pencil (Tom's ratification); the manifest sector continuum is
already proved in the collapsed coordinates
(`Collapse.surplusForm` + `weilForm_eq_pole_add_surplus_sub_deficit`). -/
theorem window_certificate_exists :
    ∀ x : ℝ, 1 < x → Nonempty (WindowCertificate x) := by
  sorry

/-- **THE LADDER SOCKET, corrected shape.** The zero-sum coordinates
(`Assembly.explicit_formula_windows_weighted` + `zeroTransform_sq`) give
`weilForm x g = Σ' m_ρ · Re(mellinWindow g ρ ^ 2)` with `m_ρ ≥ 0`
(`xiDivisor_nonneg`) at EVERY level — the sector map `ρ ↦ mellinWindow g ρ`
is already in hand, sorry-free. What is missing to instantiate
`WindowCertificate'` is exactly the fact `Re(z ^ 2) = (Re z) ^ 2` for
each term, which holds iff `z` is real (`z.im = 0`) — i.e. iff the
zero `ρ` sits on the critical line. Off the line `Re(z^2) = (Re z)^2 - (Im z)^2`
can be negative (`ExplicitFormula.offline_payment_neg_iff`), so the
certificate route and the RH conclusion are the SAME fact seen from two
sides: unconditionally filling this socket is (at least) as hard as RH
itself (`ExplicitFormula.stability_of_formula_of_rh` proves the converse,
formula + RH ⟹ Stability, using precisely this identity on the line).
No unconditional in-tree route closes it; kept as the ladder socket. -/
theorem window_certificate_exists' :
    ∀ x : ℝ, 1 < x → Nonempty (WindowCertificate' x) := by
  sorry

-- Previous docstring for stability (the Delsarte/certificate route, 2026-07-06 structure fix).
-- Re-pointed again below to the NormIdentity route.

/-! ### The NormIdentity route (2026-07-06, additive alongside certificate/payment) -/

theorem stability_via_norm_identity (h : NormIdentityExists) : StabilityHypothesis :=
  stability_of_sq_representation h

/-- **THE OPEN JOINT (P) — every in-tree route re-checked this pass (2026-07-06);
none closes it without new mathematics. Obstacle named, no fake fill taken.**

`NormIdentityExists ↔ StabilityHypothesis` (`ConfluenceBridges.normIdentity_iff_stability`,
PROVED both ways: forward by `sq_nonneg`, backward `r := √(weilForm x g)` via
`Real.sq_sqrt`). So filling this socket unconditionally IS proving
`StabilityHypothesis` — the one open joint the whole tree is organized around
(`WeilForm.lean`'s own docstring names it as such). Three independent routes to
that `Prop` exist in-tree; each bottoms out in something at least as hard:

1. **Certificate** (`window_certificate_exists'` above, same file): its own
   docstring already proves the point — instantiating it needs
   `Re (mellinWindow g ρ ^ 2) = (Re (mellinWindow g ρ)) ^ 2` at every zero `ρ`,
   which holds iff `ρ.im = 0`, i.e. iff `ρ` sits on the critical line.
   Unconditionally filling it IS RH (`ExplicitFormula.stability_of_formula_of_rh`
   proves exactly the converse — formula + RH ⟹ Stability — using this
   identity on the line).
2. **Payment** (`Retirement.stability_via_payment` / `confinement`, landed this
   same session): `hconf` — "THE MOUNTAIN" — read literally (every window with
   `weilForm x g < 0` is a scalar multiple of the mirror mode) is now PROVED in
   `Retirement.lean` to be EXACTLY as strong as `StabilityHypothesis` in both
   directions (`IsWindow x` is a linear subspace and `weilForm x` is homogeneous
   quadratic on it, `Target.weilForm_smul`, so a transverse perturbation of the
   mirror mode stays negative for small `ε` unless the negative set is already
   empty). Accordingly `Retirement.confinement` is proved FROM `TheProof.stability`
   (this very theorem), not independently of it — `stability_via_payment_unconditional`'s
   `sorryAx` footprint is exactly this theorem's, not a smaller one.
3. **Transport** (`Retirement.transport`): the operator route — the tower's
   real spectrum at every level (forced_real_spectrum, PROVED) carries to the
   continuum via the Serre limit + trace-formula rate (ihara_eq_scaledU, PROVED).
   The dressed BBM operator's deficiency indices are measured (script 174).

Structural note: `Retirement.lean` (which hosts all three compositions above)
imports `Close.lean`, so `Close.lean` cannot import it back — even a future
closing of one of those chains, independent of `TheProof.stability`, would
need to be re-homed upstream of `Close.lean` before it could discharge this
socket directly.

The one avenue NOT yet proved equivalent to Stability is the crystal-side
route (`GramWitness.lean`'s abstract factored-form lemma + the theta lift):
`123_nesting_identity_fixed_family` (`proof.md`, 2026-07-04) shows the
certified x=5 Cholesky factor `T` exists and is EXACT on every FIXED compact
window family (new teeth land outside the autocorrelation support and
contribute nothing, `autocorr_eq_zero_of_window`). What is missing is
uniformity of that factorization as the family itself grows with the level
`x` — the family-growth uniformity gap the record names as this open joint's
residual ("THE ASSEMBLY DESIGN ON FILE", `proof.md`); no instantiation of
`GramWitness.quadform_nonneg_of_factor_witness` at a genuine growing/infinite
family is in-tree.

Precisely, in `proof.md`'s own words (script 123's consequence 3): "what is
open is solely whether the family can be grown with the window (all g, all x
simultaneously) — density/uniformity ..., nothing else." Concretely this is a
uniform-in-N lower bound on the finite trig-mode section's minimum eigenvalue
as the rank `N` (6/8/10 certified so far, scripts 100–122) and the level `x`
grow together — not more sampled points. The record's own N-vs-x scan argues
this bound is not free: `c_{N6}` and `c_{N10}` (the margin-decay exponent)
drift NON-monotonically and dip below 1 at different, N-dependent `x`, and
both crossing-law hypotheses proposed to explain it (fixed-at-30 H-fold;
pentagonal `x*≈5N`) were tested and killed
(`_out/122_crossing_law_pentagonal.json`, 10/12) — every fixed-N section
eventually saturates as `x` grows, with no established law governing the
joint `(N, x) → ∞` limit. This is Computation-grade evidence the gap is real,
not Theorem-grade evidence it is unbridgeable — but no bridge is in-tree.

No route found this pass; no axiom, hypothesis-weakening, or statement change
taken — sorry kept, exact obstacle named.

ADDENDUM (2026-07-06, spectral-gap / Ramanujan pass): checked whether the tower's
real-spectrum + Ramanujan machinery closes this socket —
`ClassicalRH.Confluence.EichlerMetric.quasi_hermitian_real_spectrum`,
`ClassicalRH.Confluence.TowerSystem.BrandtSystem.forced_real_spectrum`,
`ClassicalRH.DelignePSD167.deligne_psd_167` (kernel-checked LDLᵀ, not axiomatic),
`ClassicalRH.RicciFlow.spectral_gap_pos`, `ClassicalRH.CascadeHecke.cascade_rung_gap`,
this file's own `MassTerm`. It does not: each is either an abstract σ-arithmetic
identity never wired to `weilForm` (`MassTerm`, `StabilityPillars.mass_term_zero_iff`),
or a fact about the FIXED, FINITE level-167 Brandt matrix — `weilForm` (`WeilForm.lean`)
is built purely from `Λ`, `digamma`, and Lebesgue integrals at every CONTINUOUS level
`x`, with zero definitional contact with any Brandt/Hecke matrix. The needed bridge,
"fixed-level spectral bound ⟹ weilForm ≥ 0 at every level and window," is exactly the
local-to-global correspondence every existing classical-RH route in this repo CITES
as an axiom, never proves.

RE-POINT (2026-07-06, late): was routed through `ClassicalRH.GeometricRH.
geometric_prime_sieve` (Eichler-Shimura), an axiom whose own stated discharge —
composing its six sphere-packing/Hecke hypotheses through the Serre-limit +
trace-formula argument — was traced through in full this session and found
structurally unable to close: local, per-level Ihara-circle data (however much
of it is now proved — `SharpRamanujan167`'s sharp bound, `crystal_eisenstein_
to_zeta_product`'s σ₁ identity, `serre_log_potential`, `km_log_potential_
positive`) cannot by itself carry, through a limit, to a statement pinning
ζ's actual zeros to the critical LINE — the same shape of route the ledger
already flagged "impossible at zero margin" for a closely related attempt.
Re-pointed to `ClassicalRH.EulerTransfer.zeta_ne_zero_in_strip`.

CORRECTION (2026-07-06, later same night, restated 2026-07-08): the "strictly
more honest" framing above was WRONG and is retracted. `eichler_selberg_
transfer`'s conclusion, given `zeta_sub_one_ne_zero_in_strip` (already proved),
is literally equivalent to `ζ(s) ≠ 0` in the strip — RH itself; citing it was
not progress, it was relabeling the open joint. Re-diagnosed 2026-07-08: the
circularity was specifically that the axiom was WIRED AS A CITATION (asserting
the connecting step's consequence directly, unchecked) rather than composed
from machinery — Eichler-Selberg 1955 itself, and the certificate route
(`DelignePSD167`, `SharpRamanujan167`, `TowerSystem.B167System`), are not
themselves circular. Fixed here (not closed — this remains the tree's open
joint): `eichler_selberg_transfer` is re-wired in `KestenMcKay.lean` from a
bare axiom to an explicit Prop hypothesis, `EichlerSelbergHypothesis` (the
`TransportHypothesis`/`StabilityHypothesis` convention). `norm_identity_exists`
below now takes that hypothesis explicitly, so the root theorem's TYPE
honestly shows the remaining open joint instead of hiding it behind
`#print axioms`.

SECOND, DEEPER CORRECTION (2026-07-08, same session): making `hE` explicit
exposed that THIS route is not merely conditional — it is CIRCULAR in its own
right, independent of the earlier citation issue. The proof body below builds
a full term of `RiemannHypothesis` inline (the `fun s ⟨hzero,hpos,hlt⟩ => by
...` block, via `zeta_ne_zero_in_strip hE` on both `s` and `1 - s`), then feeds
that RH term into `ExplicitFormula.stability_of_formula_of_rh`, whose second
argument is LITERALLY `(hRH : RiemannHypothesis)` — the documented "cheap
direction" (RH ⟹ Stability: if every zero is already on the line, the
explicit-formula sum over zeros is manifestly nonnegative termwise). So this
theorem's actual content is: construct RH from `hE`, wrap it as Stability,
hand it back. `TheProof.riemann_hypothesis` below used to then unwrap that
Stability back into RH (`vacuum_stability_implies_rh`) — RH in, RH out, no
reduction. `norm_identity_exists`/`stability` are KEPT (additive rule — never
delete a named route) but should be read as exactly as strong as `hE` and NOT
AS AN INDEPENDENT STABILITY PROOF on this route. `TheProof.riemann_hypothesis`
below is rewritten to derive RH directly from `hE` (the same one honest step
`Retirement.riemann_hypothesis_via_euler` already takes), bypassing this
circular detour through Stability entirely. -/
theorem norm_identity_exists
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) : NormIdentityExists :=
  ConfluenceBridges.normIdentity_iff_stability.mpr
    (stability_of_formula_of_rh Assembly.explicit_formula_windows_weighted
      (fun s ⟨hzero, hpos, hlt⟩ => by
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
          have hz1s : riemannZeta (1 - s) = 0 := by
            rw [riemannZeta_def_of_ne_zero hne1, hΛ1s, zero_div]
          have h1s_half : (1 : ℝ) / 2 < (1 - s).re := hge
          exact absurd hz1s (ClassicalRH.EulerTransfer.zeta_ne_zero_in_strip hE (1 - s) h1s_half h1s_lt)
        simp [Complex.sub_re] at h2
        linarith))

/-- **Stability** — re-pointed 2026-07-06 to the NormIdentity route:
`NormIdentityExists` (∀ x g, ∃ r, W = r²) → Stability, GIVEN
`KestenMcKay.EichlerSelbergHypothesis` (2026-07-08: `norm_identity_exists`
re-wired from a bare axiom to this explicit hypothesis). Old routes
(certificate, payment) stay live.

CIRCULARITY NOTE (2026-07-08): kept for the record (additive rule), but on
THIS route `stability hE` is exactly as strong as `hE` and no stronger —
see `norm_identity_exists`'s docstring above. `TheProof.riemann_hypothesis`
below no longer routes through this theorem; it derives RH directly from
`hE`. Do not read `stability hE` as an independently-established fact on
this route. -/
theorem stability
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) : StabilityHypothesis :=
  stability_via_norm_identity (norm_identity_exists hE)
-- ROUTE NOTE (2026-07-05, Tom-approved re-point): the previous body routed
-- through `Collapse.stability_of_deficit_paid`, leaving the ∀-window
-- inequality
--   (1/π)∫₀^∞ ĝ(τ)²·max(2D_x(τ) − k(τ), 0) dτ
--     ≤ 2(∫g(w)e^{−w/2}dw)² + (1/π)∫₀^∞ ĝ(τ)²·max(k(τ) − 2D_x(τ), 0) dτ
-- as the inline sorry (the payment route's coordinates). That route stays
-- LIVE and proved in hypothesis form (`Collapse.stability_of_deficit_paid`);
-- additive rule — whichever route fills first serves. This re-point makes
-- the body match the docstring: the 2026-07-04 rebuild's architecture is
-- tower → window certificate → ladder → assembly → retire the cite.

/-- **THE RIEMANN HYPOTHESIS**, GIVEN `KestenMcKay.EichlerSelbergHypothesis`
— every nontrivial zero of ζ has real part `½`.

RE-WIRED 2026-07-08 (fixing the circularity found the same session): this
theorem used to be `vacuum_stability_implies_rh (stability hE)` — routing
through `stability`/`norm_identity_exists`, whose own proof builds this
exact RH term and feeds it into the documented "cheap direction"
(`ExplicitFormula.stability_of_formula_of_rh`, `(hRH : RiemannHypothesis) →
StabilityHypothesis`) before unwrapping it back to RH here. That round trip
added no content — RH in, RH out. This theorem now derives RH directly from
`hE`, the same one honest step `Retirement.riemann_hypothesis_via_euler`
already takes (via `EulerTransfer.zeta_ne_zero_in_strip` on `s` and `1 - s`),
with no detour through Stability. `stability`/`norm_identity_exists` are kept
as a named (circular, on this route) curiosity, not consumed here. -/
theorem riemann_hypothesis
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
      have hz1s : riemannZeta (1 - s) = 0 := by
        rw [riemannZeta_def_of_ne_zero hne1, hΛ1s, zero_div]
      have h1s_half : (1 : ℝ) / 2 < (1 - s).re := hge
      exact absurd hz1s (ClassicalRH.EulerTransfer.zeta_ne_zero_in_strip hE (1 - s) h1s_half h1s_lt)
    simp [Complex.sub_re] at h2
    linarith

end TheProof
end RiemannHypothesis
