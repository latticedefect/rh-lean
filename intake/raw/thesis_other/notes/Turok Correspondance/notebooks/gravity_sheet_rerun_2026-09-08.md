# Gravity and sheet calculation rerun

Date: 2026-09-08. Canonical thesis_final sources only; no delegation.

## Result

All 12 scripts completed successfully with unchanged source hashes. The eleven scripts exposing named checks passed **514/514** checks. The gravity-depth script completed its H1-H8 audit and canonical-source assertions; H7 records a bounded negative relation search, not a positive physical derivation.

| Script | Named checks passed |
|---|---:|
| `thesis_final/04_substrate/sage/184_tetrahedron_rides_jitterbug_compression.sage` | 54/54 |
| `thesis_final/04_substrate/sage/185_tetrahedral_quark_kerr_newman_breaking_limit.sage` | 33/33 |
| `thesis_final/04_substrate/sage/186_tetrahedral_sheet_black_mirror_parity.sage` | 18/18 |
| `thesis_final/04_substrate/sage/187_turok_face_brandt_intertwiner.sage` | 44/44 |
| `thesis_final/04_substrate/sage/188_pentagonal_hexagonal_cubic_sheet_selection.sage` | 40/40 |
| `thesis_final/04_substrate/sage/spacetime_endpoint_rank_and_shear_audit.sage` | 43/43 |
| `thesis_final/04_substrate/sage/continuous_sheet_soft_mode_audit.sage` | 36/36 |
| `thesis_final/11_qm_brandt_arithmetic/sage/181_gravity_q7_projection_audit.sage` | 63/63 |
| `thesis_final/11_qm_brandt_arithmetic/sage/182_e8_bridge_and_field_equation_obstruction.sage` | 35/35 |
| `thesis_final/12_cosmology_gravity/sage/25_gravity_depth_and_the_two_place_height.sage` | H1-H8 audit completed |
| `thesis_final/notes/Turok Correspondance/notebooks/170_boundary_correlator_comparison.sage` | 127/127 |
| `thesis_final/notes/Turok Correspondance/notebooks/finite_floor_free_boundary_scalar_shear_diagnostic.sage` | 21/21 |

[Run manifest: source hashes, exit codes, counts and log locations](_out/gravity_sheet_rerun_2026-09-08.json).

## What this establishes

- The tetrahedral geometry, mirror parity, rank-six face-to-Brandt witness and axis-conditioned transverse quotient reproduce their existing finite checks.
- The endpoint/shear and continuous-versus-pressure-driven sheet calculations reproduce their results under their stated mechanical assumptions.
- The gravity projection and field-equation obstruction audits reproduce both positive identities and expected negative controls.
- The golden boundary covariance and finite-floor matter/shear diagnostic reproduce their existing checks.

This is a rerun of existing calculations, not an independent end-to-end review of every derivation or a proof that the physical interpretations follow. In particular, passing obstruction tests means the restricted constructions remain excluded, not that their proposed physical identifications succeed. The scripts include numerical controls as well as exact calculations; the aggregate count is not a count of independent theorems.

## Runner correction

The initial runner incorrectly applied Sage preparsing to notebook 170 and the finite-floor SymPy script. This caused a Sage-integer JSON serialization failure and a symbolic assertion failure, respectively. Both scripts specify Python-mode execution and passed unchanged when run with `sage -python SOURCE`. The manifest retains the initial attempts and corrected runs. No test assertions or scientific source code were changed to obtain a pass.

Other scripts were run in separate Sage Python processes with Sage preparsing and the original source path. Each process used a temporary DOT_SAGE directory. Scripts that normally write receipts refreshed their existing outputs; the two stdout-only scripts have fresh output in the log directory recorded in the manifest.

## Still open

The newly proposed face-field action and its kernel/covariance matching have not been constructed by this rerun. Nor has it derived the packing dynamics, a Lorentzian/null metric, global horizon gluing, or the spinor/gauge CT lift. Those are distinct next calculations, not failures hidden by the passing receipt count. The letter and thesis prose were not edited in this test pass.

