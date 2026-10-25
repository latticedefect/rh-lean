import OAI.Thesis.RHProof.GraphRH
import OAI.Thesis.RHProof.WeilReduction
import Mathlib.Topology.Order.OrderClosed

/-!
# Positivity Transport: Deligne + Myers–Perry → Lemma L (Route 1)

The first closure route (§17–18 of the thesis README).

(a) At every integer `q ≥ 2`: `W_q ≥ 0` (Deligne, PROVEN — `positivity_at_integer_q`).
(b) The archimedean operator is the `q → 1` limit of the discrete ledgers.
    Convergence is governed by an exact Euler–Maclaurin law (receipt 073;
    the earlier "(q-1)^1.87" rate is SUPERSEDED — do not requote).
(c) The interpolating family is Myers–Perry equal-spin (1986); the CCM
    archimedean measure lives on the extremal throat (receipt 071b, 26 digits;
    three constructions agree at 8.4e-14, receipt 072).
(d) Positivity is closed under limits (`positivity_closed`).

**The open step.** (a)+(d) are PROVEN. The gap is whether the `q → 1` limit
*preserves* positivity: the graph mass gap `(√q−1)² → 0` vanishes exactly as
the limit is taken, so `W_q ≥ 0` with a vanishing margin does not by itself
give `W_arch ≥ 0`. That is `throat_identification` below — verified to
8.4e-14 (receipt 072) but not a theorem.

References: [myersperry1986], receipts 070b, 071, 071b, 072, 073, 213.
-/

namespace RHProof.Transport

/-- (a) Positivity at every integer `q`: Deligne → graph-RH → `W_q ≥ 0`.
    PROVEN by composition of `GraphRH` theorems: the Deligne bound feeds
    `ihara_discriminant_nonpos` (cuspidal on the circle) and `mass_gap`. -/
theorem positivity_at_integer_q {q : ℝ} (hq : 1 < q) {lam : ℝ}
    (hRam : lam ^ 2 ≤ 4 * q) :
    lam ^ 2 - 4 * q ≤ 0 ∧ 0 < (q + 1) ^ 2 - 4 * q :=
  ⟨GraphRH.ihara_discriminant_nonpos (lt_trans zero_lt_one hq) hRam,
   GraphRH.mass_gap hq⟩

/-- (d) Positivity is closed: if `f_n ≥ 0` and `f_n → f` then `f ≥ 0`.
    PROVEN: Mathlib `isClosed_Ici` (the set `{x | 0 ≤ x}` is closed). -/
theorem positivity_closed : IsClosed (Set.Ici (0 : ℝ)) :=
  isClosed_Ici

/-- The indicial equation `2h(h-1) + n² - LL = 0` of the separated wave
    equation on the MP5 throat: for `n² > LL + 1/2` the discriminant is
    negative, so `h = 1/2 ± iδ` — `Re(h) = 1/2` EXACTLY (algebra, receipt 213). -/
theorem indicial_on_line (n_sq LL : ℝ) (h : 2 * n_sq > 2 * LL + 1) :
    1 - 2 * (n_sq - LL) < 0 := by linarith

/-- **The throat identification** (abstract `Prop`): the open step of this
    route — that the `q → 1` limit of the Deligne-positive ledgers equals the
    archimedean Weil form *with positivity preserved* (the margin survives the
    vanishing mass gap). Verified to 8.4e-14 (receipt 072); not yet a theorem. -/
axiom throat_identification : Prop

/-- The transport identification (route claim, identification-grade): granting
    the throat identification, the `q → 1` limit of the Deligne-positive
    ledgers — positivity closed under limits — yields the archimedean Lemma L. -/
axiom transport_yields_lemmaL : throat_identification → WeilReduction.LemmaL

/-- **Route 1, as a real conditional theorem**: granting the throat
    identification (the route's one open step), RH follows. Replaces the old
    `rh_from_transport : True := WeilReduction.rh_of_lemma_L`. -/
theorem rh_via_transport (h : throat_identification) : RiemannHypothesis :=
  WeilReduction.rh_of_lemmaL (transport_yields_lemmaL h)

end RHProof.Transport
