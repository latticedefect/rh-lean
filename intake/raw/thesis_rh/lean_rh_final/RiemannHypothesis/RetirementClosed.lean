/-
# RetirementClosed — the retirement chain, standing on the PROVED domination knife

`domination` and the seven theorems downstream of it used to live in
`RiemannHypothesis/Retirement.lean`, where `domination`'s body cited
`KnifeConstruction.exists_window_weilForm_neg` — a `sorry`-carrying socket
(Stages D2/D3, the tail-budget knife). `RiemannHypothesis/AnnihilatorAssembly.lean`
now proves that socket's content outright (`domination_annihilator :
DominationHypothesis`, pure trio, via `ZoneTwoTaper`'s taper assembly, H3f), but
it must IMPORT `Retirement` (that is where `DominationHypothesis` and
`riemann_hypothesis_of_domination` live), so `Retirement` cannot import it back:
the consumers have to MOVE downstream rather than re-point in place. Same shape
as `ClassicalRH/KestenMcKayPositive.lean`'s 2026-08-30 move.

They are re-declared here inside `namespace RiemannHypothesis`, with statements
character-identical to the originals, so their fully qualified names
(`RiemannHypothesis.domination`, `RiemannHypothesis.riemann_hypothesis_retired`,
`RiemannHypothesis.zeta_ne_zero_of_half_lt_re_retired`,
`RiemannHypothesis.classical_rh_via_retirement`,
`RiemannHypothesis.eichler_selberg_content`,
`RiemannHypothesis.classical_riemann_hypothesis_of_retirement`,
`RiemannHypothesis.weil_from_physics_content`,
`RiemannHypothesis.zeta_ne_zero_in_strip_content`) are unchanged — a downstream
consumer needs an import, never a rename. What changes is ONE citation:
`domination`'s body, from the sorry-carrying construction to the theorem. Every
other proof body is character-identical to the original. The `example` blocks
travel with the theorems they type-check.

Everything else stays in `Retirement.lean`, unaltered: the `Prop`
(`DominationHypothesis`), the proved criterion (`weil_criterion_of_domination`),
`riemann_hypothesis_of_domination`, the two Mathlib-only strip lemmas
(`zeta_ne_zero_neg_half_to_zero`, `zeta_sub_one_ne_zero_in_strip` — the latter
still consumed by `eichler_selberg_content` here and by
`geometric_prime_sieve_discharge` there), and both prose section headers, each
carrying one dated pointer line to this file.

CONDITIONALITY (unchanged by the move): `riemann_hypothesis_retired` and the six
theorems below it take `hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis`
as an explicit hypothesis — they route through `TheProof.stability`
(`Close.lean`), which needs it. That conditionality is in the TYPE, visible, and
survives this move verbatim; `#print axioms` reporting the standard trio is a
statement about the proof term, not a claim that these are unconditional.
-/
import RiemannHypothesis.Retirement
import RiemannHypothesis.AnnihilatorAssembly

namespace RiemannHypothesis

open Xi

/-- **THE DOMINATION SOCKET** — wired to
`KnifeConstruction.exists_window_weilForm_neg` (detuned concentration + tail
budget), which still carries its own `sorry` (Stages D2/D3, the tail-budget
knife) but no longer needs an `hγ : ρ₀.im ≠ 0` hypothesis supplied from
outside: `RealZeros.xiZero_im_ne_zero` (`ζ` has no real zeros in `(0,1)`,
closed sorry-free 2026-07-06) discharges it from `hξ` alone.

UPDATE 2026-08-30 (socket move): moved here from `Retirement.lean` and re-cited
to `AnnihilatorAssembly.domination_annihilator` — the annihilator route's own
instance of this `Prop`, closed pure trio by `ZoneTwoTaper`'s taper assembly
(H3f). The `KnifeConstruction.exists_window_weilForm_neg` sorry described above
is no longer on this theorem's path; `#print axioms domination` is the standard
trio. That old wiring stays live and unaltered in `KnifeConstruction.lean`. -/
theorem domination : DominationHypothesis :=
  AnnihilatorAssembly.domination_annihilator

/-- **THE RIEMANN HYPOTHESIS, RETIRED** — wired through `domination` instead
of the `weil_criterion_windows` citation. GIVEN
`KestenMcKay.EichlerSelbergHypothesis` (2026-07-08: `TheProof.stability`,
upstream of this via `riemann_hypothesis_of_domination`, re-wired from a bare
axiom to this explicit hypothesis — no longer "unconditional" in name, since
that name was never accurate about the `eichler_selberg_transfer` dependency
in the first place; it is now visible instead of hidden). Once `domination`
fills, this theorem's axiom print drops the Weil-1952 citation entirely,
leaving the standard trio plus whatever socket remains upstream of
`TheProof.stability`.

UPDATE 2026-08-30 (socket move): `domination` HAS filled — its body is now
`AnnihilatorAssembly.domination_annihilator` (pure trio) — and this theorem's
own print is exactly the standard trio: no Weil-1952 citation, no `sorryAx`.
The conditionality that remains is the one already in the type and named above,
`hE : KestenMcKay.EichlerSelbergHypothesis`, needed via `TheProof.stability`
(`Close.lean`) on `riemann_hypothesis_of_domination`'s path. A trio print is a
fact about the proof term; this theorem is NOT unconditional. -/
theorem riemann_hypothesis_retired
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) : RiemannHypothesis :=
  riemann_hypothesis_of_domination domination hE

set_option autoImplicit true in
/-- ζ(s) ≠ 0 for Re(s) > ½ — derived from `riemann_hypothesis_retired`, GIVEN
`KestenMcKay.EichlerSelbergHypothesis` (2026-07-08: threaded through, since
`riemann_hypothesis_retired` needs it via `TheProof.stability`). -/
theorem zeta_ne_zero_of_half_lt_re_retired
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis)
    (s : ℂ) (hs : (1 : ℝ) / 2 < s.re) :
    riemannZeta s ≠ 0 := by
  by_cases h : s.re < 1
  · intro hzero
    have hnt : IsNontrivialZero s := ⟨hzero, by linarith, h⟩
    have := riemann_hypothesis_retired hE s hnt
    linarith
  · push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h

set_option autoImplicit true in
/-- **ClassicalRH bridge**: the same conclusion as
`ClassicalRH.classical_riemann_hypothesis` (every nontrivial zero has
Re = ½), routed through the RiemannHypothesis tree, GIVEN
`KestenMcKay.EichlerSelbergHypothesis` (2026-07-08: threaded through — see
`eichler_selberg_content`'s docstring for why this route was never actually
independent of that hypothesis, contrary to this docstring's original claim). -/
theorem classical_rh_via_retirement
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  fun s hzero hpos hlt => riemann_hypothesis_retired hE s ⟨hzero, hpos, hlt⟩

set_option autoImplicit true in
/-- **The Eichler-Selberg content, GIVEN `KestenMcKay.EichlerSelbergHypothesis`**
(2026-07-08: this is no longer axiom-free — `zeta_ne_zero_of_half_lt_re_retired`
traces to `riemann_hypothesis_retired`, which needs the hypothesis via
`TheProof.stability`. This was already true before tonight's fix; it was just
hidden behind `riemann_hypothesis_retired`'s own `sorryAx`/axiom print rather
than visible in this theorem's type. Same type as the axiom
`ClassicalRH.KestenMcKay.eichler_selberg_transfer` once `hE` is supplied. -/
theorem eichler_selberg_content
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 →
    riemannZeta s * riemannZeta (s - 1) ≠ 0 := by
  intro s hs1 hs2
  exact mul_ne_zero (zeta_ne_zero_of_half_lt_re_retired hE s hs1)
    (zeta_sub_one_ne_zero_in_strip s hs1 hs2)

set_option autoImplicit true in
/-- **`ClassicalRH.RH.classical_riemann_hypothesis`'s content, discharged.**
Same statement, unfolding `ClassicalRH.IsNontrivialZero` to feed
`classical_rh_via_retirement`'s curried hypotheses. GIVEN
`KestenMcKay.EichlerSelbergHypothesis` (2026-07-08: threaded through). -/
theorem classical_riemann_hypothesis_of_retirement
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, ClassicalRH.IsNontrivialZero s → s.re = 1 / 2 := by
  intro s hs
  obtain ⟨hzero, hpos, hlt⟩ := hs
  exact classical_rh_via_retirement hE s hzero hpos hlt

/-- Compiler-checked: supplying `EichlerSelbergHypothesis` recovers the EXACT
type of `ClassicalRH.classical_riemann_hypothesis` (itself re-wired
2026-07-08 to the same hypothesis — see `RH.lean`), the theorem it stands
next to. -/
example (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, ClassicalRH.IsNontrivialZero s → s.re = 1 / 2 :=
  ClassicalRH.classical_riemann_hypothesis hE

set_option autoImplicit true in
/-- **`ClassicalRH.WeilFromPhysics.riemann_hypothesis`'s content, ALSO
discharged.** Its type is `classical_rh_via_retirement`'s verbatim (both
`∀ s, ζ s = 0 → 0 < s.re → s.re < 1 → s.re = 1/2`) — the two routes' final
theorems coincide on the nose, without `sigma_localization_from_resolvent`.
GIVEN `KestenMcKay.EichlerSelbergHypothesis` (2026-07-08: threaded through). -/
theorem weil_from_physics_content
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  classical_rh_via_retirement hE

/-- Compiler-checked type match against `WeilFromPhysics`'s own route
(unconditional — `WeilFromPhysics` has its own, separate axiom and does not
depend on `EichlerSelbergHypothesis`). -/
example : ∀ s : ℂ, riemannZeta s = 0 → 0 < s.re → s.re < 1 → s.re = 1 / 2 :=
  ClassicalRH.WeilFromPhysics.riemann_hypothesis

set_option autoImplicit true in
/-- **The strip nonvanishing, GIVEN `KestenMcKay.EichlerSelbergHypothesis`.**
`ClassicalRH.WeilFromPhysics.zeta_ne_zero_in_strip_from_physics` and
`ClassicalRH.Routes.HeckeOperator.zeta_ne_zero_in_strip` share the
UNCONDITIONAL version of this type — each reached it via its own separate
axiom, neither depends on `EichlerSelbergHypothesis`.

UPDATED 2026-07-08: this theorem (via `zeta_ne_zero_of_half_lt_re_retired` →
`riemann_hypothesis_retired` → `TheProof.stability`) and
`ClassicalRH.EulerTransfer.zeta_ne_zero_in_strip` (re-wired from a bare axiom
— see `KestenMcKay.lean`'s docstring) BOTH now need `EichlerSelbergHypothesis`
explicitly. This was already true of this theorem before tonight — the
"same-type companion to all three" claim this docstring used to make was
never accurate, it was hidden behind `riemann_hypothesis_retired`'s own
axiom/sorry print rather than visible in this theorem's type. -/
theorem zeta_ne_zero_in_strip_content
    (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) (s : ℂ)
    (hs1 : (1 : ℝ) / 2 < s.re) (_hs2 : s.re < 1) :
    riemannZeta s ≠ 0 :=
  zeta_ne_zero_of_half_lt_re_retired hE s hs1

/-- Compiler-checked: supplying `EichlerSelbergHypothesis` to the re-wired
`EulerTransfer.zeta_ne_zero_in_strip` recovers exactly this file's type. -/
example (hE : ClassicalRH.KestenMcKay.EichlerSelbergHypothesis) :
    ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 :=
  ClassicalRH.EulerTransfer.zeta_ne_zero_in_strip hE

example : ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 :=
  ClassicalRH.WeilFromPhysics.zeta_ne_zero_in_strip_from_physics

example : ∀ s : ℂ, (1 : ℝ) / 2 < s.re → s.re < 1 → riemannZeta s ≠ 0 :=
  ClassicalRH.Routes.HeckeOperator.zeta_ne_zero_in_strip

end RiemannHypothesis
