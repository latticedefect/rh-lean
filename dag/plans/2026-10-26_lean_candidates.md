> History (2026-11-10): the current state is `dag/STATE.md`; this plan is kept as the record.

# Lean candidates from the 2026-10-26 runs (ranked; statements, not nodes; Tom picks; Gate A as usual)

Written 2026-10-26 on Tom's "what should test out in lean?" and "or the pencil but write the above down in the logs". Each
line: what it states; what the Definitions already carry; difficulty at the pin (Mathlib 0df444a has `mellin`
(Mathlib.Analysis.MellinTransform) and no Bessel functions; `WeakFEPair` is used by `StripTarget`); what it unlocks.

1. **Parity of the edge under ι, and ι = W.** For a real edge g with (ιg)(u) = u⁻²g(1/u), on Re s = 1: Re E = mellin((g+ιg)/2),
   i·Im E = mellin((g−ιg)/2); an ι-fixed edge has Im E ≡ 0. Then, from `StripLevel.fricke` (θ_D(1/y) = −y²θ_S(y)), ι is W on the
   level's edge θ_S − 6θ_a. Carries: `Def_RH_CMStrip_StripLevel` (fricke, dual_window), the sealed `F_sub_L_eq`. Difficulty: low
   (change of variables in `mellin`, Schwarz reflection). Unlocks: "one shell ⇒ no Λ⁻ front" as a theorem; the shell swap (H79/H80) in Lean.
2. **Spectral data with the Fricke sign; D as the signed sum.** Extend `exists_cusp_spectral_data_full` (today: w_f ≥ 0, Σw_f = ⟨P,P⟩,
   λ_f(1) = 1, Deligne, S(n) = Σ w_f λ_f(n); no W, no L-value) with ε_f ∈ {±1} and D(n) = ⟨P, B(n)WP⟩ = Σ_f w_f ε_f λ_f(n). Carries:
   `BrandtTower` (ip, T n), `DualRow` (D as a field, `fricke` as a theta identity; D not tied to the weights). Difficulty: medium
   (simultaneous eigenbasis of the commuting self-adjoint family {B(n), W} on a finite-dimensional inner product space; Mathlib has
   `LinearMap.IsSymmetric.eigenvectorBasis`; commuting families need a short argument). Unlocks: the sector split S = s₊ + s₋, D = s₊ − s₋
   (fricke_parity), I1 (D(1) = 0 from W x_η = ζ₃ x̄_η), the Gross–Waldspurger sign, Λ± = Λ_S ± Λ_D as statements about the row.
3. **The 3/3 split is character orthogonality.** With W acting on the three CM(−108) points as a reflection and η the cubic character:
   ⟨P_η, WP_η⟩ = 0, so the W = ±1 masses are each ⟨P_η,P_η⟩/2. Carries: `PhotonLevelCM.levelCoeff_fricke` (W as x ↦ −x on CM points),
   `RowFamily.photon_free` (labelled Gross; is Σ_σ χ(σ) = 0). Difficulty: low once (2) exists; a standalone finite-group statement now.
   Unlocks: I1 and the "one root number" FIX as Lean facts; the docstring correction ("Gross" → character orthogonality) recorded in the ledger
   (a committed Definition is not edited).
4. **Λ⁺ = Re Λ_S and Λ⁻ = i·Im Λ_S on Re s = 1.** From the level's functional equation (`Lam`, `Qlevel` docstring: Λ(s) = −Λ_D(2−s) in the
   Bridge convention, D_Lean = −D) and real coefficients. Difficulty: low–medium. Unlocks: the Hermite–Biehler reading (sector zeros on the
   line ⇔ Λ_S zero-free right of it) as the easy direction, stated.
5. **The sharpened error bound.** `norm_F_sub_L_le` decays at e^{−(π/2)√p/108} (exponent −N/(4·scale q)); the data decay at e^{−4π√p/108},
   eight times faster, and the sealed bound certifies no 1e−6 front at any p ≤ 1e6 (first below 1e−6 at p ≈ 7.7e6). A new statement with the
   window hypothesis used on both sides of u = 1 (the sealed proof bounds only u ≥ 1 crudely). Difficulty: medium–hard, numerics-guided; the
   exponent 2X comes from the first off-window term at n = N₀ ≈ p/108 evaluated at u = 1. Unlocks: a front that the Lean certifies at cached levels.
6. **The Mellin–Bessel identity.** ∫₀^∞ u^{s−2}e^{−X(u+1/u)}du = 2K_{s−1}(2X). With K defined by this integral it is a tautology; the content is
   the symmetry K_{ν} = K_{−ν} (ι) and the asymptotics (turning point 2X). Difficulty: low for the symmetry, hard for asymptotics without
   Bessel theory in Mathlib. Unlocks: the front law's shape; needed by (5) only in bound form.
7. **Not Lean now.** D(N₀) = 2·r_K(108N₀ − p) (needs the quaternion order's norm form; a `Certificates/` `decide` at p = 167 is possible once
   Brandt matrices are in Lean — they are not at the pin); the Gross–Waldspurger identity (L-functions of modular forms; out of reach);
   C(p) by p mod 27 (unexplained; see §0.4 item 9's test).

Order suggested: (1), (3), (2), (4) as one `replan/shell-swap` Gate A (statements only, blind read-back), then (5) after the pencil test of
§0.4 item 9 says what the edge is.

Gate A for (1), (3), (2), (4) is on branch `replan/shell-swap` (2026-10-26): six statements by sorry (`RH_Mellin_inv_eq`,
`RH_Mellin_im_eq_zero_of_inv_fixed`, `RH_CMPoints_fricke_pairing_eq_zero`, `RH_CMPoints_fricke_mass_eq_half`,
`RH_BrandtTower_exists_cusp_spectral_data_signed`, `RH_CMStrip_StripLevel_Lam_re_im_on_line`); "ι = W on the edge" not stated (see intake/LOG.md).
