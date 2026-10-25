# Figures for the Turok letter

Four figures, created specifically for `8_letter_to_send.md`. No older thesis figures are reused. The letter embeds the PNG versions for reliable Markdown preview; SVG and vector PDF exports are retained for later typesetting. The full letter has not been converted to LaTeX or rebuilt as a PDF.

| Figure | Placement | SVG | Vector PDF |
|---|---|---|---|
| Propagation, self-closure and a retained twist | Section 1, physical picture | [SVG](figure_01_phase_closure.svg) | [PDF](output/pdf/figure_01_phase_closure.pdf) |
| One state space, three different decompositions | Section 2, independent involutions | [SVG](figure_02_state_decompositions.svg) | [PDF](output/pdf/figure_02_state_decompositions.pdf) |
| One Brandt graph, three boundary treatments | Section 4, Figure 3 | [SVG](figure_03_brandt_boundaries.svg) | [PDF](output/pdf/figure_03_brandt_boundaries.pdf) |
| Unfolding and two planar limits | Section 6, Figure 4 | [SVG](figure_03_compression_and_sheet.svg) | [PDF](output/pdf/figure_03_compression_and_sheet.pdf) |

## Scientific scope

1. **Physical hypothesis and separate braid diagram.** The upper prism symbols and paths are deliberately schematic. The loop denotes the proposed excitation self-closure, not the constituent Kerr geometry. No photon/lepton winding angles, spin representations, QCD charges or Kerr metric are inferred from the drawing. The lower panel explicitly draws the six crossings of `(sigma1 sigma2)^3`, with over/under gaps and persistent strand colours. The builder verifies the identity endpoint permutation. Nontriviality and centrality of this full twist are the existing notebook 169 result, not consequences of the permutation check alone. The open braid diagram is not identified with the loop above.
2. **Finite counts.** One column is one eigenline. The constant, golden and complementary dimensions are 1, 2 and 12. Sheet parity has counts 13/2; the metric sign has counts 8/7. The joint multiplicities, with metric signs as rows and sheet signs as columns, are `[[7, 1], [6, 1]]`. The ordering within the complementary sector is schematic, not eigenvalue order. The builder checks these counts.
3. **Brandt graph and boundary covariance.** `build_brandt_figure.py` parses the fifteen matrix rows from notebook 168's saved output and checks the matrix hash against notebook 170. It draws every nonzero off-diagonal pair and every diagonal loop, with original vertex labels. On asymmetric links, near-end labels give the outgoing matrix entries; other links have unit weight each way. Positions are a deterministic NetworkX spring layout, not physical coordinates. A clearance check prevents unrelated edges from passing through node disks; unmarked edge crossings are not graph vertices. SymPy exactly checks row sums, detailed balance, the inherited metric, the rank-three boundary penalty, golden support and projector identities, and all three local variance fractions. Projected inverse responses are also compared at epsilon 1/10 and 1. The all-positive-regulator identity is the existing notebook 170 result, not claimed as a new exhaustive test. The [figure check record](figure_03_brandt_boundaries_checks.json) records the matrix hash and exact values. Bars share a linear scale with zero baseline. These dimensionless finite-model variances are not cosmological amplitudes.

4. **Unfolding and coordinate geometry.** Panel A opens the regular centre-plus-face tetrahedron into a four-triangle net. Three apex edges are cut; each side face rotates about its fixed base edge by the signed Rodrigues angle taking its apex to the planar reflection of the opposite base vertex. The builder checks face-edge squares remain two, the initial apex copies coincide, the final net has six distinct vertices, and its triangle interiors do not overlap. The halfway view is half the hinge angle, not a dynamical time. This is a new explicit rendering of an elementary tetrahedral net motivated by the earlier receipt 39 unfolding discussion, not a claim that receipt 39 computed this particular animation.

   Panel B uses the original labelled coordinates `(1,t,0)`, `(t,0,1)`, `(0,1,t)` and the origin at `t=1,0,-1`. The builder checks volume `abs(1+t^3)/6`, rank loss and Gram eigenvalues `(0,3,3)` at minus one, and the six norm-two roots obtained by adjoining negatives. The full cell remains rank three. The dashed arrow denotes the signed continuation that the current pressure flow does not reach. These are the existing [endpoint-audit](../../../04_substrate/sage/spacetime_endpoint_rank_and_shear_audit.md) identities, not the independent height prescription.

   Panel C fixes the `t=1` face and sets the fourth vertex to `(1-s)` times its centroid. Its checked volume is `abs(s)/3`, with affine rank two at zero. This changes connecting edge lengths rather than unfolding faces. All nine views share one orthographic camera and scale; translations centre the objects for legibility. All volume labels concern the selected tetrahedron, not the surrounding bulk. Fuller's further whole-cell fold is not simulated. No panel derives a spacetime transition or physical rule for cutting bonds.

The signed-continuation and height geometry comes from canonical Chapter 4 and its endpoint and mirror receipts. The letter now explicitly distinguishes those two constructions from the rigid-face net associated with the earlier unfolding discussion. The geometric parameters are not time. No dynamical transition between constructions is assumed.

## Rebuild

Run `python3 build_figures.py` from this directory, or pass the full script path, in an environment with NumPy, Pillow, ReportLab, SymPy and NetworkX. The macOS Arial fonts and Poppler's `pdftoppm` must also be available. `python3 build_brandt_figure.py` rebuilds only the new boundary figure. The bundled runtime alone lacks SymPy and NetworkX. For the verified local build, Sage's Python supplies those packages, with the bundled ReportLab directory appended to its module search path:

```sh
/opt/homebrew/Caskroom/miniconda/base/bin/sage -python - <<'PY'
import sys, runpy
from pathlib import Path
sys.path.append('/Users/tbids/.cache/codex-runtimes/codex-primary-runtime/dependencies/python/lib/python3.12/site-packages')
script = Path('build_brandt_figure.py').resolve()
sys.path.insert(0, str(script.parent))
runpy.run_path(str(script), run_name='__main__')
from build_figures import overview
overview()
PY
```

The main script writes all four SVG/PDF pairs from the same vector drawing commands, renders each PDF to a PNG using Poppler, and assembles `figure_overview.png`. It checks text widths against the page, state multiplicities, boundary covariances and the displayed coordinate identities. PDF fonts are embedded. SVG text uses Arial with a sans-serif fallback. The sheet figure is now Figure 4 in reading order; its existing `figure_03_compression_and_sheet` filenames are retained to avoid breaking external links.

All four rendered figures were visually inspected. Figure 1 includes the explicit braid inset; Figure 3 gives the matrix-derived boundary comparison; Figure 4 distinguishes rigid-face unfolding, signed-coordinate continuation and independent height flattening. Existing figure images are unchanged in this latest pass. Geometric rendering checks use floating-point tolerances; the boundary arithmetic uses exact rationals. Neither replaces a full rerun of the thesis's Sage receipts. The letter embeds the new figure in Section 4 and renumbers the later sheet figure and its references. Existing display equations and question numbering are preserved.
