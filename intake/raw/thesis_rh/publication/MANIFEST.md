# Receipts manifest — RH confluence on B2(167)

Every claim in the paper/announcement carries a receipt. Script sources in `sage/`,
JSON receipts in `sage/_out/`. Verify any row: `sage sage/<script>.sage` and compare
against the committed JSON. Lean tree: `lean_rh_v428` (build: `lake build ClassicalRH`;
final theorem: `#print axioms ClassicalRH.Confluence.Transport.riemann_hypothesis_confluence`
returns [propext, Classical.choice, Quot.sound, bbm_eigenvalue_real] -- ONE project axiom).

| script | claim | receipt | exists |
|---|---|---|---|
| 46 | boundary-only at 1221→2258 primes (Thm 3.1 verified at scale) | `46_cuspidal_boundary_sieve/ (per-prime dir + console)` | yes |
| 55 | S symmetric exactly; Krein (8,7,0); reality face | `55_krein_reality_mechanism.json` | yes |
| 60 | magic-function guts: framework integers inside Viazovska | `60_magic_function_guts.json` | yes |
| 65 | Krein signature computed; E4=Theta_E8; (12,36) S-transform | `65_magic_krein_split.json` | yes |
| 67 | orbit-a = literal charpoly factor; a-fn = Sym^2(orbit-a) | `67_a_side_orbit_a_symsquare.json` | yes |
| 68 | Brandt = theta shell counts 225/225; Thm 3.1 = Hasse; degree form | `68_brandt_theta_degree_form.json` | yes |
| 69 | Hom-lattice packing bench: det p^2/16, rho>=1, Born measure | `69_hom_lattice_packing_bench.json` | yes |
| 70 | Poisson dual = Fricke (one-sided twist, 225/225 + isometry) | `70_poisson_dual_is_fricke.json` | yes |
| 72 | level tower 70 primes: trace(W_p) = class number, 3 branches | `72_level_tower/ (per-prime resumable JSONs)` | yes |
| 73 | CONFLUENCE CERTIFICATE 29/29 (one self-contained run) | `73_keystone_confluence_certificate.json` | yes |
| 74 | validated Weil-form instrument; E-map zeros = gamma_1..5 at 1e-5 | `74_weil_form_minimizer_bench.json` | yes |
| 75 | pole parity exact; ghost-gap prediction refuted (kept) | `75_weil_parity_ghost_gap.json` | yes |
| 76 | pinning measured: minimizer EVEN + SIMPLE at x=5 (dps 30) | `76_minimizer_pinning_hp.json` | yes |
| 77 | Slepian parity interlacing 7/7 levels with margins | `77_pinning_lemma_margins.json` | yes |
| 78 | hop-Gram correspondence 11/11: Eichler = BBM eta-equation | `78_hop_gram_correspondence.json` | yes |
| 79 | sigma-localization measured; E-map intertwining exact 2e-26 | `79_dilation_intertwining_close.json` | yes |
| 80 | invariance/membership first instrument (registered gate artifact) | `80_invariance_membership.json` | yes |
| 81 | Deligne PSD witness at 167: exact rational LDL^T (Lean data source) | `81_deligne_psd_witness_167.json` | yes |
| 82 | LUCAS LADDER 7/7: integer spine = golden walk counts (Jan priority) | `82_lucas_ladder_walk_counts.json` | yes |
| 83 | January's zeta_L CLOSED 6/6: = 1/eta, zero-free off boundary | `83_lattice_zeta_january.json` | yes |
| 84 | TOPOLOGICAL FACE 5/5: winding jump exactly at 1/2 (arg principle) | `84_ssh_winding_edge_states.json` | yes |
| 85 | DRESSING IDENTITY 5/5: (v) in von Neumann form, defect dirs dead | `85_dressing_identity_eta_norm.json` | yes |
| 86 | ground-truth audit of Lean data 6/6 (fresh Sage rebuild) | `86_lean_data_cross_check.json` | yes |

Ledger (tier-marked, additive): `proof.md`. Maps: `rh_core.{dot,svg,png}`,
`rh_dependency_graph.{dot,svg,png}`. Paper: `Riemann Hypothesis as Vacuum Stability --
The Confluence on B2(167).md` (+ HTML in this folder).
