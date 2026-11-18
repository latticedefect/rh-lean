# door_repairs — two doors whose statements could not be used, repaired (2026-11-17)

Tom: "can you take a look at the rh lean proof and look for unwired insights and connections and proof pathways that may
seem to be have forgotten", "anything we tried that was wronge but now we know there was a mistake and could be fixed like
it should work", "or an assumption changed", then "Yes, file them".

Three files, each `lake env lean` exit 0, every theorem's axioms printed (`*.out`), within `[propext, Classical.choice,
Quot.sound]`. Intake, not sealed. Namespaces under `RH.Flips` and `RH.ConnesVSQuad`, both in `scripts/viewer.py`'s
`AREA_OF_PREFIX` (longest-prefix match), so no new area. Tom, after the first two doors were filed: "keep going buddy".

* `GalerkinRepair.lean` — namespace `RH.Flips`, 3 theorems, one door. Imports the sealed `Vendor.Nov01.Flips` and the
  frozen `Theorems.Thm_RH_Stitch_riemannHypothesis_of_widen_core`.
* `GroundStateRepair.lean` — namespaces `RH.ConnesVSQuad.GroundLimit`, `.Wire`, `.QiGround`, 7 theorems, seven doors.
  Imports the sealed `Vendor.Whole.Nov12.GroundStateDoor` and `Vendor.Whole.Nov12.QiGroundStateDoor`.
* `ScaleNoGo.lean` — namespace `RH.ConnesVSQuad.ScaleNoGo`, 5 theorems, no door: the whole-plane doors' `hconv` forces
  their scale to zero. Imports the sealed `GroundStateDoor` and the frozen `ftOn01_eq_ftl2`, `xi_one_sub`.

## 1. The Galerkin door of the widening step

**What was wrong.** The frozen `RH.Flips.widenCore_of_dilation_galerkin` (`dag/STATE.md` §6: "vacuous as frozen") asks
`hnd : ∀ N, NondegAlong (fun i : Fin N => ψ i) (n + 1)`. At `N = 0` the pole vector is the only vector of `Fin 0 → ℝ`,
which is zero, and `NondegAlong` asks it to be nonzero: `not_nondegAlong_zero` proves no family meets it. The proof
(`Vendor/Nov01/Flips.lean`, `widenCore_of_dilation_galerkin_vendored`) uses `hnd N` only to get `PFMat` of the `N`-th
truncation for `widenCore_of_galerkin_all`, and the empty truncation has `PFMat` with nothing to prove. So the slip is in
the statement, not in the argument.

**The repair.** `widenCore_of_dilation_galerkin_pos`: the same statement with `hcont` and `hnd` asked only for `0 < N`,
proved by the vendored proof with the case `N = 0` closed by `simp`.

**The door.** `riemannHypothesis_of_dilation_galerkin`: at every `n ≥ 2`, level-2 windows `ψ n k` whose nonempty
truncations have continuous, nondegenerate dilation paths to level `n + 1`, with the dilates dense (the Galerkin
closure), give Mathlib's `RiemannHypothesis` through the sealed widening-step door `RH.Stitch.riemannHypothesis_of_widen_core`
(the door's `PFLevel n` argument is not used).

**What it still needs.** `hnd` at every level: no truncation's Gram form on the pole-free vectors degenerates anywhere on
the dilation path `t ∈ [2, n + 1]`, plus `hcont` and `hdense`. RH-strength (it gives `WidenCore n` at every `n`, which is
the live path's open statement `widen_core_ge_three` and more); a coordinate of kind 1, positivity carried continuously
from level 2 instead of level by level. The sealed `paths/FirstFailure` matrix form (`Vendor/Nov01/Flips.lean`, the
theorem after the door: a first failure along the path is a degeneracy) is the converse picture. No computation of the
path's determinants is in the record.

## 2. The ground-state doors of the Connes–van Suijlekom route

**What was wrong.** Until their repair (below) the sealed doors put a constant `c k : ℂ` in front of the transform of the ground state on `[0, 1]`,
`ftOn01 g z = ∫₀¹ g(t) e^(−izt) dt`. A ground state with even coefficients is symmetric about `t = ½`, so
`ftOn01 g (w) = e^(−iw/2) · C(w)`, `C` the transform centred at `½` (`plans_2026-11-16/thesis_holonomy/NOTES.md`, "Second
look"). At `w = σ · (−i(s − ½))` the factor is `e^(−σ(s−½)/2)`: a phase on the critical line, not a constant off it.

* **[by hand, thesis_holonomy]** Half plane (`riemannHypothesis_of_weil_ground_states_limit`, `_envelope`,
  `Vendor/Whole/Nov12/GroundStateDoor.lean`; the same shape in `Vendor/Whole/Nov12/QiGroundStateDoor.lean` for `ℚ(i)`): if
  the centred transforms converge to a limit nonzero at two points of different real part, a constant `c k` makes
  `e^(−σ_k Re(s₁ − s₂)/2)` converge to a nonzero number, so `σ_k` stays bounded. The hypothesis is not contradictory by
  itself (the uncentred product is bounded by `‖g‖₁`), but it cannot hold together with centred convergence at a growing
  scale, which is what the ground states were measured to do.
* **In Lean (`ScaleNoGo.sigma_tendsto_zero`).** Whole plane (`riemannHypothesis_of_specialQ_ground_states`,
  `riemannHypothesis_of_weil_ground_states`, `riemannHypothesis_of_weil_pairing_ground_states`,
  `Vendor/Whole/Nov10/WireConnes.lean`: `c k · ftOn01 (g k) (σ_k z) → xiLine` locally uniformly on `ℂ`, `c k` a constant,
  as the doors then asked). With those hypotheses (`hg`, `hcoef`, `hev`, `hσ`, `hconv`), `σ_k → 0`. The proof needs no Fourier uniqueness: termwise
  `hk z (−k) = e^(−iz) · hk (−z) k` (`hk_neg`), so for even coefficients `ftl2 ξ z = e^(−iz) · ftl2 ξ (−z)` by
  reindexing (`ftl2_even`); at `z = ±(3/2) i` the sealed `ftOn01_eq_ftl2` applies (`imag_ne_two_pi_int`), both values of
  `xiLine` are `ξ(2) ≠ 0` (`xiLine_at`, the frozen `xi_one_sub`, the sealed `xi_two_ne_zero`), and so
  `e^(−(3/2)σ_k) = F_k(−(3/2)i)/F_k((3/2)i) → 1`. With a constant prefactor these doors can be entered only at a scale
  tending to zero.
* **[by hand, 2026-11-17]** Toeplitz (`rh_of_toeplitz_ground_states`, same module: `c k · P_k(e^(iσ_k t)) → xiLine`,
  `P_k(z) = Σ_{j ≤ n_k} ξ_j z^j`). A Hermitian Toeplitz matrix commutes with conjugation followed by reversal, so with a
  simple kernel the reversed conjugate of `ξ` is a unimodular multiple of `ξ`, and `P` is self-inversive:
  `P(z) = a z^n · conj(P(1/conj z))`, `|a| = 1`. At `t = ±ir`, `|P(e^(−σr))| = e^(−nσr) · |P(e^(σr))|`, and both values of
  `xiLine` are `ξ(½ − r)`, so `n_k σ_k → 0`: the degree times the scale must tend to zero. Not in Lean.
* The envelope measured in `compute/receipts/2026-11-12_door_ground_states` ("`Ξ` times an envelope") was taken on the
  line, where the factor is a phase; off the line the centred transform was not measured.

**The repairs** (`GroundStateRepair.lean`), each the sealed door with `c : ℕ → ℂ → ℂ`, every `c k` holomorphic and
zero-free on the door's domain, and the sealed proof (the product's zeros are those of the transform):
* half plane: `GroundLimit.riemannHypothesis_of_weil_ground_states_limit_cfun`, `_envelope_cfun` (since 2026-11-18 the
  sealed `Vendor/Whole/Nov12/GroundStateDoor.lean` and `QiGroundStateDoor.lean` carry this prefactor under the original
  names, `_limit`, `_envelope` and the three `ℚ(i)` doors, re-sealed from the repaired sources);
  `QiGround.riemannHypothesis_of_specialQ_ground_states_limit_cfun`, `riemannHypothesis_of_weilK_ground_states_limit_cfun`
  (the sealed `_limit_dedekind` carries the prefactor since the re-seal);
* whole plane: `Wire.riemannHypothesis_of_specialQ_ground_states_cfun`, `riemannHypothesis_of_weil_ground_states_cfun`
  (the sealed `_weil_pairing_ground_states` is the latter with H2 and H3 rewritten by `qForm_eq_pairing`; not written),
  `rh_of_toeplitz_ground_states_cfun` (proved directly through `rh_iff_realRooted_approximants`: a root of `P_k` at
  `e^(iσ_k t)` has modulus 1, so `Im t = 0`).
  Since 2026-11-18 the sealed `Vendor/Whole/Nov10/WireConnes.lean` carries the prefactor under the original names (its
  four ground-state doors, the Toeplitz one by this proof), and so does `riemannHypothesis_of_density_ground_states` in
  `Vendor/Whole/Nov15/Compositions.lean`, which applies the special-form door; both re-sealed from the repaired sources.

**[by hand]** The prefactors that undo the shift: `c_k · e^(σ_k(s − ½)/2)` on the half plane, `c_k · e^(iσ_k z/2)` on the
whole plane, `c_k · e^(−iσ_k n_k t/2)` for Toeplitz; each turns `hconv` into convergence of the centred transform, which
is even, so the no-go above does not apply to it.

**[by hand] With the prefactor free, the half-plane repairs ask nothing of the ground states.** Under H2, H3 the
transforms `Tθ_k` have no zeros on `Re s > ½` (the doors' own use of Theorem 6.1); under RH `ξ` has none there, so
`c k s = ξ(s)/Tθ_k(s)` is holomorphic and zero-free and `c k · Tθ_k = ξ` at every `k`. So `_limit_cfun`,
`_envelope_cfun` and the two `QiGround` repairs are entered, given H2 and H3, exactly when RH holds; their content is in
a pinned prefactor, `c_k e^(σ_k(s−½)/2)` with `c_k` a constant. The whole-plane repairs (and the Toeplitz one) keep
content with a free entire zero-free prefactor: their `hconv` is then equivalent to the zeros of the rescaled transforms
converging, on every disc, to those of `Ξ` with multiplicity (on a disc `Tθ_k = P_k e^(h_k)`, `Ξ = Q e^h`, `P_k`, `Q` the
zero polynomials; `e^(p_k)`, `p_k` a polynomial close to `h − h_k`, is admissible; conversely Hurwitz).

**What they still need.** H2 and H3 at every level of the sequence (H1 for the special-form doors; the Toeplitz door's
simple kernel), and `hconv`: for the half-plane doors with the pinned prefactor, `c_k Tθ_k → E · Ξ` locally uniformly on
`Re s > ½`; for the whole-plane doors, the zero convergence above (with the pinned prefactor `c_k e^(iσ_k z/2)`, the
same with `E` constant). The pinned forms were measured in `compute/receipts/2026-11-17_centred_envelope/` (both registered parts positive,
every control passing): on `ζ`'s stored levels, at `σ = 0.6 … 3` and heights `≤ 10`, the centred transform over `ξ`,
normalised at 2, falls toward 1 (`max |E − 1|` 2.63 at level 2, 0.77 at level 4; at height 30 still 165 at level 4);
on `ℚ(i)` it settles slowly (its change over a doubling 11.2 at level 2.5, 1.65 at level 10); the zeros of the
transforms carry `ζ`'s six zeros below 40 from level 3 on. **This does not establish `hconv`, and no door is entered by
it**: "positive" there is the registered trend on the stored levels, not convergence, and it shows no limit; `hconv`
is as open as before the run.

## 3. The window tower

`RH.NaturalHodgeWiring.windowRealisation_tower` (frozen, open) is refuted in the sealed DAG:
`RH.RealisationNoGo.windowRealisation_tower_false`, `RH.RealisationNoGo.not_windowRealisation_tower`
(`Vendor/Whole/Nov07/RealisationNoGo.lean`) and `RH.Connections.WindowTower.not_windowRealisation_tower`
(`Vendor/Whole/Nov08/WindowTowerRefuted.lean`), each `¬ windowRealisation_tower_statement`; the intake copy recompiled
2026-11-17 on standard axioms (`lean_verify`). `dag/STATE.md` §6 said "not filed"; corrected. Nothing is in
`Refutations/`.

## 4. Not done

**Quick test, LMFDB (Tom: "we have the lmfb mcp now can we use that insdead of these heavy calcls"; `scratch/lmfdb_zeros_check.py`,
not a receipt).** `lfunc_lfunctions.positive_zeros` holds 30 zeros of `ζ` (to height 101, 100 bits) and 122 of `L(s, χ₋₄)`
(to 199, about 30 digits). Below 40 they equal the target zeros the run above used (`breathing_ladder_2/data/zeros.json`)
at double precision and agree with mpmath at 50 digits to `2·10⁻³¹` and `10⁻²⁹`; mpmath took 1.6 s. The database has
L-function data (zeros, Euler factors, newforms); it has no Weil form, ground state, eigenvalue or trial energy, which are
the cost of these runs. Its classical newforms give `dim S₂(Γ₀(167)) = 2 + 12` (`167.2.a.a`, `.b`) and 82 for
`S₂^new(835, χ₅)`, the counts `2026-10-30_icosian_167` used for its base-change prediction; its Hilbert newforms over
`ℚ(√5)` stop at level norm 4999, below that run's level `(167)` (norm 27889, 167 inert).

The Toeplitz no-go of §2 in Lean; the two mechanical compositions named in §2 (`_weil_pairing_ground_states_cfun`,
`_limit_dedekind_cfun`); the rerun of `door_ground_states` with the centred transform off the line (run,
`2026-11-17_centred_envelope`: a trend to level 4 on `ζ` and 20 on `ℚ(i)`, which does not establish `hconv`; higher levels need new ground states); the two by-hand statements of §2 on the free prefactor,
in Lean.
