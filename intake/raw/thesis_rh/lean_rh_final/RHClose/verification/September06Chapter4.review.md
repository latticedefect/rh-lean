# Chapter 4 additive review — 2026-09-06

User instruction: add the shell/Bloch/entropy discussion without correcting,
deleting, or replacing the earlier chapter accounts before the user compares them.

The dated insertion starts at Chapter 4 line 4531, immediately before section
4.5.3. The pre-edit chapter is preserved in
`September06Chapter4.before-bloch-addendum.md`. The companion JSON records its
SHA-256 and byte count. `September06Chapter4.additive-check.json` verifies that
removing only the new insertion recovers all 517,708 original bytes exactly.
Git reports 238 added lines and zero removed lines; `git diff --check` passed.
New equation labels are unique, display delimiters are balanced, and both
relative evidence links resolve.

Independent read-only review: `/root/chemical_route_audit_sol`, GPT-5.6-Sol.
The reviewer inspected the actual inserted text and exact E8 audit, finding no
substantive equation, count, or proof-status error in the projector normalization,
120/120 shell indicators, 32/24 adjacency quotient, eigenpairs, comparison table,
Bloch half-angle and population ratio, Hermitian-axis criterion, Gibbs bias,
or entropy calculation.

The final insertion explicitly supplies the reviewer's requested refinements:

- A block-label partial trace needs an identification of the two internal spaces.
- A finite-temperature nondegenerate Gibbs state is mixed; matching populations
  does not recover the coherent relative phase.
- Nonselective measurement with its outcome discarded is distinguished from a
  conditioned outcome when discussing entropy.
- Stationary probability weights are positive, and the graph density evolution
  is explicitly `dot f_i = (1/pi_i) sum_j c_ij (f_j-f_i)` with symmetric,
  nonnegative conductances.

This is a source and mathematical review of a Markdown addition, not a new
Lean certification. The exact E8 enumeration remains externally checked data;
the new shell/Bloch bridge is explicitly marked as awaiting formalization.
