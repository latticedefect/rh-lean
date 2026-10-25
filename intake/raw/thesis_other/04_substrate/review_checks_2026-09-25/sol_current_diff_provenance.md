# Chapter 4 current-diff checks (2026-09-25)

Focused independent check of root's live manuscript corrections; no manuscript edits. Line numbers cited in agent messages were transient because the parent was editing concurrently.

## Frozen-curvature receipt 241

Command: `sage thesis_final/experiments/sage/ch04_substrate/241_twy_exponential_decay.sage > thesis_final/04_substrate/review_checks_2026-09-25/receipt241_sol_rerun.log` (exit 0, 2.7 seconds on rerun). Source SHA-256: `13b2b27ca1fb4c4f625b0bdde946106c6a6cc0f816dcee9b1463242848ef2036`; output SHA-256: `5b3ea88922262f533d505c2725181d2e8d57c8fd1ef6041e8841bd2129abc5f9`.

The source computes curvature once from the original Brandt matrix (lines 103–115), starts 19 off-diagonal weights at one (lines 122–124), and freezes those curvatures for 400 updates (lines 168–178). The measured fit over t=2..20 is **0.643778**, not the manuscript's earlier 0.653; R²=0.99973445, normalized spectral gap=0.120224, ratio=5.3548. The source's final physical dictionary asserts an unwarranted near-equality of the fit and spectral gap; the manuscript correction properly distinguishes them. The exact fixed-multiplier solution applies to the 19-edge control. Here the fixed curvature should be denoted curvature computed from Brandt B, rather than curvature at the uniform initial edge state.

## Theorem P normalization

`thesis_final/11_qm_brandt_arithmetic/sage/130_persistence_and_static_prediction.sage` SHA-256: `572a24bdd5f09bf1021df93a37e210e823a71d721cb53878a34496172be53a9d`. Lines 15–20 define the simple off-diagonal edge list, lines 52–57 compute its total T, mean curvature and normalization factor, and lines 58–59 multiply all entries of the matrix, including self-loops, by that factor. The displayed one-step product law is correct for edge or loop weights relative to conserved **off-diagonal T**. It is not a share of the matrix total including diagonal entries. The source comment at lines 2–5 incorrectly promotes persistent strict negativity to geometric decay; the revised theorem correctly requires divergent accumulated log contraction or a uniform negative margin. Finite trajectories do not establish that asymptotic condition.

## Golden factor and original versus endpoint core

Receipt `thesis_final/experiments/sage/ch04_substrate/238b_core_effective_action.sage` SHA-256: `4f12540fce98ca0a1e5e4d26b32de0e105a13bbe0e28bd0941b0ab1633b60425`. Lines 20–41 take the original B₂(167) submatrix at the twelve retained coordinates; they do not use the reweighted flow endpoint. Reproducible exact check: `sage thesis_final/04_substrate/review_checks_2026-09-25/sol_core_golden_distinction.sage > thesis_final/04_substrate/review_checks_2026-09-25/sol_core_golden_distinction.log` (exit 0, 1.8 seconds). Script SHA-256 `065f2e74ec69d6daf18e8b3ae58bec95de62fa752a29287808bc0fa6b674fbaf`; output SHA-256 `d612590731adb0b2793d88ca5c0a87de8b3e18784ef6703f385e2cf0d9f8f1f5`. The original restriction has 16 off-diagonal edges, determinant 21, and characteristic polynomial divisible by T²+T−1. Removing only the dying {7,8} edge leaves 15 edges and remainder −10T+6 modulo T²+T−1. This cut-only matrix is **not** the fully reweighted endpoint, but it shows why original-submatrix golden survival must not be stated as a spectral property of the endpoint.

## Color partition and entropy

The exhaustive independent coloring check `thesis_final/07_mass_spectrum/review_checks_2026-09-25/core_color_exact.sage` enumerates 144 labeled (24 unlabeled) proper balanced colorings. Their edge-count triples vary: (5,5,6) for 120 labeled, (4,6,6) for 12, and (4,5,7) for 12. The displayed three-state chain and gap are properties of the chosen representative, not all balanced colorings. Root has now narrowed this claim. The detailed-balance forward-KL dissipation identity for the specified chain and its chi-square spectral-gap estimate are algebraically correct. The Lean sources `RHClose/GraphRelativeEntropy.lean` and `RHClose/BrandtGraphEntropy.lean` concern reverse-KL for the full fixed Brandt generator; they are not direct formalization of this forward-KL three-state chain.
