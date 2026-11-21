# hodge_kernel — the Weil form as the pole-free form with the kernel of ξ removed (2026-11-21)

Tom, on our Connes–van Suijlekom route: "Can we look at the connes van method and fix it", "not paper our proofs", "you
should be connecting and solving not redoing it.. or looking for an error that should be corrected", "you can use seal or
intake peices", "why didn't you just wired it and test before giving ot an agent", "make skelton with sorries and let he
agent fill it".

Where the route stands in the record (`dag/STATE.md`, the Connes–van Suijlekom row; `plans_2026-11-18/overlap_gap/STITCH.md`):
ground states exist at every level, the kernel `Φ` of `ξ` (`xiKernel`) is a null vector of the whole-line form
(`kernelNull`), and the doors to RH and to `widen_core_ge_three` are sealed; the one open input is `[OPEN OVERLAP-Φ]`, the
ground states keep an overlap with the kernel.

## The connection, wired in `HodgeKernel.lean` (namespace `RH.HodgeKernel`)

The pole term of `weilBInf` is `2 M₀(g) M₀(h)`, of rank one, and `Φ` is a null vector. With `H0` the whole-line form
without its pole term:

| statement | what it says | status |
|---|---|---|
| `poleMoment_xiKernel` (N1) | `M₀(Φ) = ξ(0) = ½` | `sorry`; checked numerically, `scratch/kernel_moments.out`: 0.49999999999998695 |
| `poleMoment_eq_neg_H0` | for a window `h`: `M₀(h) = −H₀(Φ, h)` | proved from the sealed `kernelNull` and N1 |
| `photonFree_iff_orth` | photon-free windows are the windows `H₀`-orthogonal to `Φ` | proved |
| `weilForm_eq_weilBInf` (N2) | on a window of level `x`, `weilForm x g = B_∞(g, g)` | proved (sealed `weilBInf_eq_weilB`, `weilB_self`) |
| `weilForm_eq_H0` | `weilForm x g = H₀(g, g) + 2 H₀(Φ, g)²` | proved from the above |
| `H0_kernel_self` (N3) | `H₀(Φ, Φ) = −½` | `sorry` (the kernel is not a window: through the cuts) |
| `HodgeIndex`, `hodgeIndex_iff_stability` | Weil positivity at every level is `H₀(g, g) H₀(Φ, Φ) ≤ H₀(Φ, g)²` on windows: the pole-free form has one negative direction, the kernel | proved from N3 and the above |
| `riemannHypothesis_of_stability` (N4), `riemannHypothesis_of_hodgeIndex` | the index statement gives `RiemannHypothesis` | N4 proved (sealed `stability_iff_rh`); the door proved |
| `bottom_mul_overlap`, `bottom_mul_cut_overlap` | for a ground state `θ` with bottom `m`: `m ∫ θ h = H₀(h, θ) + 2 M₀(h) M₀(θ)`; `m ∫ θ Φ_X = B_∞(Φ_X, θ)` | proved (sealed `groundState_pairing`, `xiCut_isWindow`) |
| `rel_null` (N5), `crossAutocorr_rel` (N6), `relArch_nonneg` (N7), `weilBInf_split_rel` (N8) | the parts of the form relative to the kernel, `f = g/Φ` | `sorry` |
| `weilForm_eq_rel`, `RelPositive`, `relPositive_iff_stability`, `riemannHypothesis_of_relPositive` | `weilForm x g = 2M₀(g)² − ∫ g² e^{−u/2}/Φ + relArch g + relPrime g`; RH is: the jump energies of `g/Φ` with weights `Φ(u)Φ(v)` plus the photon are at least the weighted mass `∫ g² e^{−u/2}/Φ` | proved from N5, N8 |

Built with `sh intake/raw/plans_2026-11-21/hodge_kernel/build.sh` (4 s): no error, six `sorry` nodes; `HodgeKernel.out`
prints every theorem's axioms (`sorryAx` where a node is used).

Not established: any of the six nodes; that the index statement or the relative inequality is easier than Weil positivity
(each is equivalent to it); the comparison with the Brandt side's `ShedIsWeil`.
