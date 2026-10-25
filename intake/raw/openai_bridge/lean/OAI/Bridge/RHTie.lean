import OAI.Bridge.HalfConnect
import OAI.Bridge.GramPhotonSplit

/-!
# The tie: from the photon levels through OpenAI's chain to `RiemannHypothesis` (2026-10-20)

One entry point for the whole bridge. Every step below is proved with standard axioms. The one input is
the wall at `½` on the renormalized photon levels, which is the quantity the hidden-zero runs measure.

**The chain.**
1. *Photon target* (`PhotonRenorm`). The CM(−108) photon levels converge to `L_* = L(η₀)·E`. `E` is the
   Ramanujan factor at 2 and 3 (`heckePoly_ne_zero`), and it equals photon/Ward at both places
   (`heckePoly_two`, `heckePoly_three`, `ward_one`).
2. *Renormalization* (`PhotonRenorm.RenormalizedTower`, `PhotonSignal.RenormalizedTower.tendsto_Lstar`). The
   dual is removed with ε = −1, and the poles cancel (Ward).
3. *Complex time* (`CMShift`, `PhotonSignal.photonSignalShift_tendsto`). The levels' shifted signals
   converge to OpenAI's shifted η₀ signal at every `T`.
4. *OpenAI at `½`* (`ForceHalf`, `HalfFill`, `PhotonSignal.LFunction_ne_zero_of_signal_small`). OpenAI's
   probe step at `θ = ½` for the single character η₀, with `H = 1` and `J = signal`.
5. *ζ* (`HeckeDirichlet.LFunction_eq_dirichlet_product`). `L(η₀) = ζ·L(χ₋₃)`, then Mathlib's
   `RiemannHypothesis` (`CMTower.riemannHypothesis_of_zeta_ne_zero`).
6. *The whole family* (`HalfConnect`). CM cusp towers cover η of order ≥ 3, and the photon covers η₀. This
   gives GRH for OpenAI's Hecke family.

**The wall** (`PhotonWall`): on the renormalized levels, OpenAI's signal satisfies
`‖signal_k(x)‖ ≤ B·x^{½+c+ω}` on the windows. Measured (`PHOTON_RESULTS.md`): at `T = 0` the exponent
goes 0.881 → 0.580 → 0.535 → 0.499, and `max R(½)` = 1.32, 1.40, 1.37, 1.37 for p = 5003 … 100019. This
holds on `x ≤ N ≤ 926`. In Lean it is the hypothesis.

**The second route** (`PhotonRenorm.riemannHypothesis_of_renormalized`, Hurwitz): local zero-freeness of
the renormalized levels. Measured: 6 → 3 → 0 zeros in `[0.55, 1.5] × [0.5, 20]`.
-/

namespace OAI

noncomputable section
open Filter Topology Asymptotics

namespace Bridge.RHTie
open SevenEighths SevenEighths.HeckeFamily SevenEighths.HeckeSignal
open Bridge.PhotonRenorm Bridge.PhotonSignal Bridge.HalfConnect Bridge.Hurwitz

/-- **The wall at `½`** on the renormalized photon levels, at complex time `0` (OpenAI's own signal). -/
def PhotonWall (P : PhotonSignalTower) (c : ℝ) : Prop :=
  ∀ ω : ℝ, 0 < ω → ∃ B X : ℝ, 0 < X ∧ ∀ k, P.WindowBoundShift k c 0 ω B X

/-- **The tie.** Renormalized photon levels with the wall at `½` give Mathlib's `RiemannHypothesis`,
through OpenAI's chain. -/
theorem riemannHypothesis_of_photonWall (P : PhotonSignalTower) (c : ℝ) (hwall : PhotonWall P c) :
    RiemannHypothesis := by
  apply riemannHypothesis_of_eta0_signal c
  intro ω hω
  obtain ⟨B, X, hX, h⟩ := hwall ω hω
  exact (SignalTower.ofPhoton P).signal_isBigO hX (windowBound_ofPhoton P h)

/-- The same wall gives `L(η₀, s) ≠ 0` on `Re s > ½`, so `ζ` and `L(χ₋₃)` are zero-free there. -/
theorem eta0_ne_zero_of_photonWall (P : PhotonSignalTower) (c : ℝ) (hwall : PhotonWall P c)
    {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) : LFunction η₀ s ≠ 0 := by
  refine LFunction_ne_zero_of_signal_small η₀ c (fun ω hω => ?_) hs (Or.inl h1)
  obtain ⟨B, X, hX, h⟩ := hwall ω hω
  exact (SignalTower.ofPhoton P).signal_isBigO hX (windowBound_ofPhoton P h)

/-- **The second route:** locally zero-free renormalized levels (Hurwitz). -/
theorem riemannHypothesis_of_zeroFree_levels (T : RenormalizedTower) (hzf : T.LocallyZeroFree) :
    RiemannHypothesis :=
  riemannHypothesis_of_renormalized T hzf

end Bridge.RHTie

end

end OAI

#print axioms OAI.Bridge.RHTie.riemannHypothesis_of_photonWall
#print axioms OAI.Bridge.RHTie.eta0_ne_zero_of_photonWall
#print axioms OAI.Bridge.RHTie.riemannHypothesis_of_zeroFree_levels
