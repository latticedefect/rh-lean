# ConnesDescent specification — the source read, the descent re-shaped (2026-08-31)

*Agent-produced (read-only Sonnet; connes2026.pdf pp. 24–34 read as page images,
md notes cross-checked, 20+ tree files read), MAIN-SESSION AUDITED: the two
load-bearing tree claims verified by hand (`towerLimitIdentity_iff` at
TowerLimitClosed.lean:169; `TheSwing.stability_of_rh` at TheSwing.lean:146).
Full agent report preserved below the audit summary.*

## Audit summary — what changes and what does not

1. **"§6.6(i)/(ii)" is OUR naming.** The source §6.6 is two unnumbered
   sentences; the tree's split is interpretive (correctly so, but the record
   should say it — now it does).
2. **THE CENTRAL FINDING: Chain A does not land on positivity.** Connes'
   §6-route (Thm 6.1 + Fact 6.4 + §6.6(i)+(ii) + Hurwitz) concludes REALITY OF
   Ξ's ZEROS — RH directly via the ξ-bridge — NOT "QW_λ ⪰ 0 per window."
   Theorem 6.1's hypothesis does not require the minimal eigenvalue
   nonnegative; its conclusion is about the extremal eigenvector's Fourier
   transform. So `PinningWire.ConnesDescent` (antecedent §6.6(i)-eventual →
   TowerLimitIdentity) is NOT the paper's assembly. It is, however,
   DERIVABLE from the faithful assembly: faithful ⟹ RH ⟹
   (TheSwing.stability_of_rh, PROVED) Stability ⟹
   (TowerLimitClosed.towerLimitIdentity_of_nonneg, PROVED) TowerLimitIdentity.
   Resolution: ADDITIVE — `ConnesChainA.lean` states the faithful descent and
   PROVES the reconciliation `connesDescent_of_faithful`; PinningWire stands,
   re-read as the indirect form.
3. **The antecedent shape was right.** Eventual-§6.6(i) is exactly what
   Hurwitz's tail-insensitivity needs. The wire's input type is unchanged.
4. **Two proved-in-paper, absent-in-tree targets named**: Fact 6.4 (k̂_λ → Ξ
   uniformly on substrips, explicit rate c·λ^{−1/2−α}(1−2α)^{−1}) and the
   Hurwitz zeros-of-limits theorem — the latter CONFIRMED ABSENT from Mathlib
   (only Hurwitz ZETA; Rouché: 0 hits) — a clean, self-contained
   formalization target.
5. **False friend flagged**: `HurwitzMembership.lean` is Hurwitz *zeta*,
   unrelated to Hurwitz's zeros theorem.
6. **The pinning lane is a parallel strategy, not a transcription**: it never
   consumes Fact 6.3's objects (PS_{n,0}, χ_m, ~4λ² band count); K lam is a
   free parameter. Honest status unchanged from PinningLemma's own header.
7. **Chain B (Sonin, Thm 7.1) is architecturally disjoint** — a genuine
   norm-square lower bound W_∞(g∗g*) ≥ Tr(ϑ(g)𝔖ϑ(g)*), no-primes case only,
   restricted window class; it IS positivity-shaped (TowerLimit-compatible)
   but needs none of Thm 6.1/Hurwitz. No Sonin material exists in any corpus.
8. **E-map match confirmed**: `EMap.lean`'s E f u := √u·Σ f(nu) is literal
   formula (12); the tree's density/invariance work rhymes with the p.29
   radical remark but transcribes nothing.

## The faithful chain, as numbered implications (from the paper)

1. §6.6(i) at scale λ ⟹ (Thm 6.1, classical cite: Carathéodory–Fejér 1911 +
   internal finite-truncation Hurwitz) every zero of θ̂_λ is real.
2. Fact 6.4 (PROVED, quantitative): k̂_λ → Ξ uniformly on compact substrips.
3. §6.6(ii) (OPEN, unquantified in source): θ_λ ≈ k_λ well enough to transfer 2.
4. Hurwitz (classical, ABSENT from Mathlib): eventual real-zeros + locally
   uniform convergence + limit ≠ 0 ⟹ limit has real zeros.
5. Ξ real zeros ⟹ RH (in-tree: Xi.xi_zero_iff bridge).

---

[The agent's full four-section report follows verbatim in the session record
(ledger entry 2026-08-31g); its Section 3 sub-Prop pseudocode (A)–(F) is the
build spec for the faithful chain's future carriers (kLambda, thetaX, the
Fourier transforms) — objects not yet defined in-tree, named here, not faked.]
