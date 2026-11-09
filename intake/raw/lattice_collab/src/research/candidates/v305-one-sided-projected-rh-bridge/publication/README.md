# V305: one fixed sign suffices for the projected RH bridge

The Lean theorem proves the following conditional implication over the actual
projected reader. The arithmetic premise remains **OPEN**; RH is not proved.

```lean
(sigma : ℝ) (hsigma : sigma = 1 ∨ sigma = -1)
(h : OneSidedProjectedTwoWidthBound sigma) : RiemannHypothesis
```

Its only substantive unproved premise is exactly:

```lean
∀ epsilon : ℝ, 0 < epsilon → ∃ C X0 : ℝ, 0 ≤ C ∧ 256 ≤ X0 ∧
  ∀ x : ℝ, X0 ≤ x → ∀ w : ℝ, (w = 2 ∨ w = 4) →
    sigma * V298.Dtilde x w V282.f ≤ C * x ^ epsilon
```

The sign is fixed before epsilon, x and w. Both sharp real-start widths are
required; the original Mangoldt-minus-one weights, every prime power, n=1 and
compact corrections remain. No absolute ProjectedTwoWidthBound is assumed.
The proof recovers the original signed reader from its nonnegative tail
construction without clipping negative contributions or smoothing the cuts.
This is a proved project interface, not a claim of a new general analytic
principle or an unconditional arithmetic inequality.

Claude authored NonnegativeMellinBoundary and the OneSidedProjectedRH
composition draft; Antigravity authored RealZetaNonvanishing. Codex authored
OneSidedProjectedMellin and staged, cleaned and integrated the final sources. The independently authored acceptance review rebuilt all
42 candidate/upstream targets and two surface-audit targets. All 42 source,
object and log identities match the author build. All 108 candidate constants
and the separate 51 surface constants have exactly one transitive axiom record,
using only propext, Classical.choice and Quot.sound at default proof limits.
The pinned Mathlib compiled cache is the disclosed upstream trust boundary.

[Release](RELEASE.json) · [Root acceptance](ROOT_ACCEPTANCE.json) ·
[Independent mathematical review](../review/REVIEW.md) ·
[Full raw candidate audit](../run/V305Audit.log) ·
[Portable reproduction](REPRODUCE.md).

The existing verifier uses `lean_verified` for the verified theorem unit;
`proof_status` and the canonical claim remain `lean_conditional`. The fixed-sign
arithmetic premise, H, original TwoWidthBound, S, moving-height I and
unconditional RH remain open. V298/V265 and the actual-height/V200 transfer
retain their accepted scopes.

The reviewer’s initial metadata preflight failed before any compiler call
because an absolute freeze key was looked up as a relative key. The original
records and one-line correction are preserved. The successful independent run
had no compiler retry or mathematical source correction. Publication records
project existing evidence; they are not another kernel build. Rebuildable
objects and private runtime logs remain local, with historical hashes retained.
