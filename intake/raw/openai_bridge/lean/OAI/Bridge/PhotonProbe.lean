import OAI.Bridge.PrincipalPhoton
import OAI.Bridge.ContractSpine
import OAI.Bridge.PhotonGeometry
import OAI.Bridge.TailOpenAI
import OAI.NumberTheory.DirichletL.PrincipalMellinResidues
import OAI.NumberTheory.DirichletL.Hecke.Signal

/-!
# The gain-1 photon probe: OpenAI's principal row with `N(L)^{−z}` (2026-10-24)

OpenAI's rows are `u·gen(L)⁶` weighted `N(L)^{−6z}`, so the principal row's integrand is
`sourceMultiplier(x, w, z) · L(χ_S, 6z) · L(χ_S, w)` (`principalRowIntegral_eq_sourceMultiplier`), with
`χ_S = fixedSourcePrincipal S`, whose L-function is the photon target times Euler factors at `S`
(`PrincipalPhoton.LFunction_fixedSourcePrincipal_eq_photon`). Its theta gain `z₀ = 1/6` is the pole of `L(χ_S, 6z)`.

The **gain-1 probe** weights the rows `N(L)^{−z}` over all ideals `L` (untwisted rows `u·gen(L)`): its row series is
`L(χ_S, z)`, pole at `z = 1`. Everything else is OpenAI's, generic in the exponent:

* `gainMultiplier z₀`: OpenAI's `sourceMultiplier` with its Gaussian `exp((x + z − 1)²)` written as
  `exp((x + z − z₀ − 5/6)²)`; at `z₀ = 1/6` it **is** `sourceMultiplier` (`gainMultiplier_sextic`). The centre is the
  only place besides `6z` where the gain is hard-wired: at the pole it must give OpenAI's `exp((x − 5/6)²)`.
* `gainIntegrand n z₀`, `gainRowIntegral n z₀`: OpenAI's principal-row integrand and integral (same lines, same
  `globalClosedCorrection`, `slotMultiplier`) with `L(χ_S, n z)`. **OpenAI's principal row is `gainRowIntegral 6 (1/6)`**
  (`principalRowIntegral_eq_gain`). The photon row is `gainRowIntegral 1 1` (`photonRowIntegral`), written through the
  photon target in `photonRowIntegral_eq_photon`.
* In `ContractHigh`'s frame: `ContractHigh.photonPrincipal` (OpenAI's principal row through the photon target,
  `L_photon(6z)E_S(6z)·L_photon(w)E_S(w)`) is `gainRowIntegral 6 (1/6)` (`photonPrincipal_eq_gain`), and
  `photonPrincipalOne` is the same object with `L_photon(z)E_S(z)` (`photonPrincipalOne_eq`). In `ContractSpine`'s
  frame, `sourcePhotonPrincipal` is OpenAI's slot sum of gain-6 rows (`sourcePhotonPrincipal_eq_gain`), and
  `sourcePhotonPrincipalOne` is the slot sum of gain-1 rows; at gain 1 there is no `sourceFree` (untwisted rows).
* Row series (Dirichlet form of the rows): `L(χ_S, z) = Σ_L rowTerm S z L` over all ideals `L`, with the untwisted
  coefficient `1` on every `L` coprime to `∏ S` (`rowSeries_eq`, `rowTerm_eq`); OpenAI's rows are the same series at
  `6z` (`rowSeries_sextic`).

**High side.** `photon_ordered_double_shift` is OpenAI's `source_ordered_double_shift` with both poles at `1`
(`verticalIntegral_hecke` twice): moving `w` from `cw > 1` to `aw ∈ (0,1)` and then `z` from `cz > 1` to `az ∈ (0,1)`
leaves two contour integrals and the double residue `regL(χ_S,1)² K(1,1)`. `photon_double_residue` evaluates it
(OpenAI's `source_double_residue` at `z₀ = 1`), and `photon_residue_signal` integrates it over the `x` line `Re x = 3`:
it is `N · signal(η, H·B, c₁)` with **OpenAI's signal at the offset `c₁ = −l_x/2`** (`X = Z^{l_x}`), which is
`gainOffset 1 l_x 0`, OpenAI's offset formula `−(1 − z₀) + (½ − z₀) l_x + z₀ ℓ` at `z₀ = 1` (`gainOffset_sextic`:
at `z₀ = 1/6` it is `PhotonGeometry.offsetAt`). The slot term `z₀ ℓ` is absent: the photon probe has no slots.
`photonProbe_decomposition` (proved) is the exact identity `J = N · signal + remainder`, given the contour conditions
(`PhotonContour`). Two named inputs remain on the high side, both standard analysis of explicit integrals:
* `photonContour_holds` (**sorry**): the contour side conditions for the probe with `H = B = 1`;
* `photon_remainder_isBigO` (**sorry**): the remainder is `O(Z^{a + c₁ − σ₁})` for every `a > β`,
  `σ₁ = min(l_y(1 − aw) − (cz − 1)(1 − l_x), (1 − az)(1 − l_x))`.
`photon_high_clause` (compiled from them): `J − N · signal(η, 1, c₁) = O(Z^{a + c₁ − σ₁})`.

OpenAI's own correction at the photon pole: `globalClosedCorrection η S · 1 1` meets OpenAI's Euler clause above
`41999/48000` (`photonCorrection_clause`), so the slotless gain-1 row with it has residue
`N · signal(η_S, globalClosedCorrection η S · 1 1, c₁)` (`photon_residue_signal_openai`). OpenAI's Euler coordinates are
sextic (`coordV Q z = Q^{−6z}`); at `z = 1` the motive coordinate is `A·Q^{−2−6x}` (`coordR_photon`).

The low side and the comparison with `PhotonSignal` are in `PhotonProbeLow`.
-/

namespace OAI

noncomputable section
open scoped Classical
open MeasureTheory Filter Asymptotics Complex

namespace Bridge.PhotonProbe
open SevenEighths SevenEighths.HeckeFamily SevenEighths.ProbePhysical Bridge.Hurwitz Bridge.PhotonEta0
open CompletedGauss SevenEighths.ProbeMellinBoundary SevenEighths.PrincipalMellinResidues
  SevenEighths.ProbeFiniteProductBounds SevenEighths.HeckeSignal SevenEighths.Continuation
local notation "O" => ActualEisensteinCubic.O
local notation "Id" => Ideal O

/-! ## 1. The probe -/

/-- OpenAI's `sourceMultiplier` with the Gaussian centred for theta gain `z₀`: `exp((x + z − z₀ − 5/6)²)`. -/
def gainMultiplier (z0 : ℂ) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta : Character) (s : ℂ)
    (H B : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ :=
  (X:ℂ)^(1/2-z) * (Z:ℂ)^(s+z-1) * (Y:ℂ)^(w-1) *
    Complex.exp ((s+z-z0-5/6)^2) *
    mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) z * mellin W1 w /
      LFunction eta s * H w z * B w z

/-- **At `z₀ = 1/6` it is OpenAI's `sourceMultiplier`.** -/
theorem gainMultiplier_sextic : gainMultiplier (1/6) = sourceMultiplier := by
  funext W0 W1 X Y Z eta s H B w z
  unfold gainMultiplier sourceMultiplier
  rw [show s + z - (1/6 : ℂ) - 5/6 = s + z - 1 by ring]

/-- The gain-`n` principal-row integrand: rows weighted `N(L)^{−n z}`, row series `L(χ_S, n z)`. -/
def gainIntegrand (n : ℕ) (z0 : ℂ) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta principal : Character)
    (s : ℂ) (H B : ℂ → ℂ → ℂ) (w z : ℂ) : ℂ :=
  gainMultiplier z0 W0 W1 X Y Z eta s H B w z * LFunction principal ((n : ℂ) * z) * LFunction principal w

/-- OpenAI's principal-row integral (`principalRowIntegral`, evaluated as in
`principalRowIntegral_eq_sourceMultiplier`) with row weight `N(L)^{−n z}` and Gaussian centre `z₀`. Same lines:
`Re x = 3`, `Re z = 2`, `Re w = 3`. -/
def gainRowIntegral {K : ℕ} (n : ℕ) (z0 : ℂ) (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (P : Fin K → PrimeIdeal) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ)^3 * ∫ t : HeightSpace,
    gainIntegrand n z0 W0 W1 X Y Z (η.excludePrimes S hS.prime) (fixedSourcePrincipal S hS.prime)
      ((3:ℂ)+t.1.1*Complex.I) (globalClosedCorrection η S ((3:ℂ)+t.1.1*Complex.I))
      (slotMultiplier η Finset.univ (fun i => {P i}) (fun _ _ => 1) ((3:ℂ)+t.1.1*Complex.I))
      ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I) ∂heightMeasure

/-- **OpenAI's principal row is the gain-6 row integral** (`n = 6`, `z₀ = 1/6`). -/
theorem principalRowIntegral_eq_gain {K : ℕ} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (P : Fin K → PrimeIdeal) (hP : Function.Injective P) (hPS : ∀ i, (P i).val ∉ S)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) :
    principalRowIntegral η S (fun i => primaryGenerator (P i).val) W0 W1 X Y Z =
      gainRowIntegral 6 (1/6) η S hS P W0 W1 X Y Z := by
  rw [principalRowIntegral_eq_sourceMultiplier η S hS P hP hPS]
  unfold gainRowIntegral gainIntegrand
  rw [gainMultiplier_sextic]
  norm_num only [Nat.cast_ofNat]

/-- **The photon row** (gain `1`): rows weighted `N(L)^{−z}`, row series `L(χ_S, z)`. -/
def photonRowIntegral {K : ℕ} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (P : Fin K → PrimeIdeal) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) : ℂ :=
  gainRowIntegral 1 1 η S hS P W0 W1 X Y Z

/-- **The photon row through the photon target**: both flavours are `photonTargetEta0.L` times the Euler factors at
`S`, now at `z` (not `6z`) and `w`. -/
theorem photonRowIntegral_eq_photon {K : ℕ} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (P : Fin K → PrimeIdeal) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) :
    photonRowIntegral η S hS P W0 W1 X Y Z =
      ((1/(2*Real.pi):ℝ):ℂ)^3 * ∫ t : HeightSpace,
        gainMultiplier 1 W0 W1 X Y Z (η.excludePrimes S hS.prime) ((3:ℂ)+t.1.1*Complex.I)
          (globalClosedCorrection η S ((3:ℂ)+t.1.1*Complex.I))
          (slotMultiplier η Finset.univ (fun i => {P i}) (fun _ _ => 1) ((3:ℂ)+t.1.1*Complex.I))
          ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I) *
        (photonTargetEta0.L ((2:ℂ)+t.1.2*Complex.I) *
          HeckeFiniteDeletion.factors (fixedSourcePrincipal S hS.prime).modulus η₀
            ((2:ℂ)+t.1.2*Complex.I)) *
        (photonTargetEta0.L ((3:ℂ)+t.2*Complex.I) *
          HeckeFiniteDeletion.factors (fixedSourcePrincipal S hS.prime).modulus η₀
            ((3:ℂ)+t.2*Complex.I)) ∂heightMeasure := by
  unfold photonRowIntegral gainRowIntegral gainIntegrand
  congr 1
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  have hz : ((2:ℂ)+t.1.2*Complex.I).re = 2 := by
    norm_num [Complex.add_re, Complex.mul_re]
  have hw : ((3:ℂ)+t.2*Complex.I).re = 3 := by
    norm_num [Complex.add_re, Complex.mul_re]
  have hz1 : (2:ℂ)+t.1.2*Complex.I ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hz] at this; norm_num at this
  have hw1 : (3:ℂ)+t.2*Complex.I ≠ 1 := fun h => by
    have := congrArg Complex.re h; rw [hw] at this; norm_num at this
  dsimp only
  rw [Nat.cast_one, one_mul,
    PrincipalPhoton.LFunction_fixedSourcePrincipal_eq_photon S hS.prime (by rw [hz]; norm_num) hz1,
    PrincipalPhoton.LFunction_fixedSourcePrincipal_eq_photon S hS.prime (by rw [hw]; norm_num) hw1, mul_assoc]

/-! ### In `ContractHigh`'s frame: the photon principal row with `L(·, z)` -/

/-- **`ContractHigh.photonPrincipal` is the gain-6 row**: OpenAI's principal row through the photon target is
`gainRowIntegral 6 (1/6)`. -/
theorem photonPrincipal_eq_gain {K : ℕ} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (P : Fin K → PrimeIdeal) (hP : Function.Injective P) (hPS : ∀ i, (P i).val ∉ S)
    (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) :
    ContractHigh.photonPrincipal η S hS P W0 W1 X Y Z = gainRowIntegral 6 (1/6) η S hS P W0 W1 X Y Z := by
  rw [← principalRowIntegral_eq_gain η S hS P hP hPS,
    PrincipalPhoton.principalRowIntegral_eq_photon η S hS P hP hPS]
  rfl

/-- **The gain-1 photon principal row**: `ContractHigh.photonPrincipal` with the row flavour `L_photon(6z)E_S(6z)`
replaced by `L_photon(z)E_S(z)` (pole at `z = 1`) and the Gaussian recentred (`gainMultiplier 1`). -/
def photonPrincipalOne {K : ℕ} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (P : Fin K → PrimeIdeal) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) : ℂ :=
  ((1/(2*Real.pi):ℝ):ℂ)^3 * ∫ t : HeightSpace,
    gainMultiplier 1 W0 W1 X Y Z (η.excludePrimes S hS.prime) ((3:ℂ)+t.1.1*Complex.I)
      (globalClosedCorrection η S ((3:ℂ)+t.1.1*Complex.I))
      (slotMultiplier η Finset.univ (fun i => {P i}) (fun _ _ => 1) ((3:ℂ)+t.1.1*Complex.I))
      ((3:ℂ)+t.2*Complex.I) ((2:ℂ)+t.1.2*Complex.I) *
    (PhotonEta0.photonTargetEta0.L ((2:ℂ)+t.1.2*Complex.I) *
      HeckeFiniteDeletion.factors (fixedSourcePrincipal S hS.prime).modulus η₀ ((2:ℂ)+t.1.2*Complex.I)) *
    (PhotonEta0.photonTargetEta0.L ((3:ℂ)+t.2*Complex.I) *
      HeckeFiniteDeletion.factors (fixedSourcePrincipal S hS.prime).modulus η₀ ((3:ℂ)+t.2*Complex.I))
    ∂heightMeasure

theorem photonPrincipalOne_eq {K : ℕ} (η : Character) (S : Finset Id) (hS : SourceExclusions S)
    (P : Fin K → PrimeIdeal) (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) :
    photonPrincipalOne η S hS P W0 W1 X Y Z = photonRowIntegral η S hS P W0 W1 X Y Z :=
  (photonRowIntegral_eq_photon η S hS P W0 W1 X Y Z).symm

section Source
variable {Δ : ℝ} {D : SevenEighths.Parameters.HighData Δ} (F : SevenEighths.ProbeFinalAssembly.SourceData D)

/-- **`ContractSpine.sourcePhotonPrincipal` at gain 1**: OpenAI's slot sum over its pools, each principal row at
gain 1. At gain 1 the rows are untwisted, so there is no `ContractSpine.sourceFree`. -/
def sourcePhotonPrincipalOne (η : Character) (Z : ℝ) : ℂ :=
  ∑ P : (∀ j, ContractHigh.sourcePools F Z j),
    (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
    photonPrincipalOne η F.S F.exclusions (fun j => (P j).val) F.W F.W
      (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z

/-- OpenAI's slot sum `ContractSpine.sourcePhotonPrincipal` is the same sum at gain 6, eventually in `Z`. -/
theorem sourcePhotonPrincipal_eq_gain (η : Character) :
    ∀ᶠ Z : ℝ in atTop, ContractSpine.sourcePhotonPrincipal F η Z =
      ∑ P : (∀ j, ContractHigh.sourcePools F Z j),
        (∏ j, ((F.w ((Ideal.absNorm (P j).val.val : ℝ) / Z ^ (D.ell j)) : ℝ) : ℂ)) *
        gainRowIntegral 6 (1/6) η F.S F.exclusions (fun j => (P j).val) F.W F.W
          (Z ^ (17 / 48 : ℝ)) (Z ^ (5747 / 12000 : ℝ)) Z := by
  filter_upwards [ContractHigh.sourcePools_eventually_injective F] with Z hinj
  unfold ContractSpine.sourcePhotonPrincipal
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [photonPrincipal_eq_gain η F.S F.exclusions (fun j => (P j).val) (hinj P)
    (fun j => ContractHigh.sourcePools_outside F Z j _ (P j).property)]

end Source

/-! ### The rows as a Dirichlet series -/

/-- The row term of the untwisted rows `u·gen(L)`: `N(L)^{−z}` on every `L` coprime to `∏ S` (coefficient `1`, the
row phase `u` does not enter), `0` otherwise. -/
def rowTerm (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (z : ℂ) (L : Id) : ℂ :=
  HeckeFamily.idealTerm (fixedSourcePrincipal S hS) z L

theorem rowTerm_eq (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (z : ℂ) (L : Id) :
    rowTerm S hS z L =
      (if IsCoprime L (fixedSourcePrincipal S hS).modulus ∧ L ≠ ⊥ then 1 else 0) / (Ideal.absNorm L : ℂ) ^ z := by
  unfold rowTerm HeckeFamily.idealTerm
  rw [PrincipalPhoton.fixedSourcePrincipal_mask S hS L]
  by_cases hL : L = ⊥
  · subst hL
    rw [← Ideal.zero_eq_bot, idealCoeff_zero]
    simp
  · have hη : idealCoeff η₀ L = 1 := by
      let _ : IsPrincipalIdealRing O := IsCyclotomicExtension.Rat.three_pid ActualEisensteinCubic.K
      have hg : Submodule.IsPrincipal.generator L ≠ 0 := by
        rwa [Ne, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero]
      rw [← Ideal.span_singleton_generator L, idealCoeff_span η₀ hg, PhotonEta0.elementCoeff_eta0]
    by_cases hc : IsCoprime L (fixedSourcePrincipal S hS).modulus
    · simp [hc, hL, hη]
    · simp [hc]

/-- **The photon rows sum to `L(χ_S, z)`** (gain `1`, absolutely convergent for `Re z > 1`). -/
theorem rowSeries_eq (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {z : ℂ} (hz : 1 < z.re) :
    LFunction (fixedSourcePrincipal S hS) z = ∑' L : Id, rowTerm S hS z L :=
  HeckeFamily.LFunction_eq_ideal_tsum _ hz

/-- **OpenAI's rows are the same series at `6z`** (`u·gen(L)⁶` weighted `N(L)^{−6z}`), convergent for `Re z > 1/6`. -/
theorem rowSeries_sextic (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {z : ℂ} (hz : 1 / 6 < z.re) :
    LFunction (fixedSourcePrincipal S hS) (6 * z) = ∑' L : Id, rowTerm S hS (6 * z) L :=
  HeckeFamily.LFunction_eq_ideal_tsum _ (by norm_num [Complex.mul_re]; linarith)

/-! ## 2. High side: both photon poles -/

/-- **OpenAI's ordered double shift with both poles at `1`.** `w` from `cw > 1` to `aw ∈ (0,1)` (pole of
`L(χ, w)`), then `z` from `cz > 1` to `az ∈ (0,1)` (pole of `L(χ, z)`; OpenAI's is `L(χ, 6z)` at `1/6`). -/
theorem photon_ordered_double_shift (χ : Character) (K : ℂ → ℂ → ℂ)
    {cw cz aw az : ℝ} (hcw : 1 < cw) (hcz : 1 < cz) (haw0 : 0 < aw) (haw : aw < 1)
    (haz0 : 0 < az) (haz : az < 1)
    (hwK : ∀ z : ℂ, z.re = cz → DifferentiableOn ℂ (fun w => K w z) {w : ℂ | aw ≤ w.re ∧ w.re ≤ cw})
    (hwB : ∀ z : ℂ, z.re = cz → BoundaryControl
      (fun w => K w z * LFunction χ z * LFunction χ w) aw cw)
    (hzK : DifferentiableOn ℂ (fun z => K 1 z) {z : ℂ | az ≤ z.re ∧ z.re ≤ cz})
    (hzB : BoundaryControl (fun z => K 1 z * LFunction χ z) az cz)
    (houter : Integrable (fun t : ℝ => verticalIntegral aw
      (fun w => K w ((cz:ℂ)+t*I) * LFunction χ ((cz:ℂ)+t*I) * LFunction χ w))) :
    verticalIntegral cz (fun z => verticalIntegral cw
      (fun w => K w z * LFunction χ z * LFunction χ w)) =
    verticalIntegral cz (fun z => verticalIntegral aw
      (fun w => K w z * LFunction χ z * LFunction χ w)) +
    HeckeReciprocal.regularizedL χ 1 * verticalIntegral az (fun z => K 1 z * LFunction χ z) +
    (HeckeReciprocal.regularizedL χ 1)^2 * K 1 1 := by
  have hw (z : ℂ) (hz : z.re = cz) := verticalIntegral_hecke χ
    (fun w => K w z * LFunction χ z) haw0 haw hcw ((hwK z hz).mul_const _) (hwB z hz)
  have hpoint : verticalIntegral cz (fun z => verticalIntegral cw
      (fun w => K w z * LFunction χ z * LFunction χ w)) =
      verticalIntegral cz (fun z => verticalIntegral aw
        (fun w => K w z * LFunction χ z * LFunction χ w) +
        (K 1 z * LFunction χ z) * HeckeReciprocal.regularizedL χ 1) := by
    unfold verticalIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards [] with t
    exact hw _ (by simp)
  rw [hpoint, verticalIntegral_add _ _ _ houter (hzB.right.mul_const _),
    PrincipalMellinResidues.verticalIntegral_mul_const, verticalIntegral_hecke χ (fun z => K 1 z) haz0 haz hcz hzK hzB]
  ring

/-- The photon residue constant: `mellin W₁(1) · mellin(F W₀)(1) · regL(χ_S, 1)²` (OpenAI's
`sourceResidueConstant` has `mellin(F W₀)(1/6)` and `/6`). -/
def photonResidueConstant (W0 W1 : SchwartzMap ℝ ℂ) (principal : Character) : ℂ :=
  mellin W1 1 * mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 *
    (HeckeReciprocal.regularizedL principal 1) ^ 2

/-- **The double residue at the photon poles `w = z = 1`** (OpenAI's `source_double_residue` at `z₀ = 1`):
`X^{−1/2} Z^x exp((x − 5/6)²) / L(η, x)`, OpenAI's signal integrand. -/
theorem photon_double_residue (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta principal : Character) (s : ℂ)
    (H B : ℂ → ℂ → ℂ) :
    (HeckeReciprocal.regularizedL principal 1) ^ 2 * gainMultiplier 1 W0 W1 X Y Z eta s H B 1 1 =
      photonResidueConstant W0 W1 principal *
        ((X:ℂ)^(-(1/2):ℂ) * (Z:ℂ)^s * Complex.exp ((s-5/6)^2) / LFunction eta s * H 1 1 * B 1 1) := by
  unfold photonResidueConstant gainMultiplier
  rw [show (1/2:ℂ) - 1 = -(1/2) by norm_num, show s + 1 - 1 = s by ring]
  simp only [sub_self, Complex.cpow_zero, mul_one]
  ring

/-- OpenAI's offset formula `c = −(1 − z₀) + (½ − z₀) l_x + z₀ ℓ` (`PhotonGeometry.offsetAt` is `z₀ = 1/6`). -/
def gainOffset (z0 lx ell : ℝ) : ℝ := -(1 - z0) + (1 / 2 - z0) * lx + z0 * ell

theorem gainOffset_sextic (lx ell : ℝ) : gainOffset (1 / 6) lx ell = PhotonGeometry.offsetAt lx ell := by
  unfold gainOffset PhotonGeometry.offsetAt; ring

/-- **The photon offset** `c₁ = −l_x/2` (gain `1`, no slots). -/
def photonOffset (lx : ℝ) : ℝ := gainOffset 1 lx 0

theorem photonOffset_eq (lx : ℝ) : photonOffset lx = -lx / 2 := by
  unfold photonOffset gainOffset; ring

/-- `X^{−1/2} Z^x = Z^{x + c₁}` for `X = Z^{l_x}`. -/
theorem photon_power_identity {Z : ℝ} (hZ : 0 < Z) (lx : ℝ) (s : ℂ) :
    ((Z ^ lx : ℝ) : ℂ) ^ (-(1/2) : ℂ) * (Z : ℂ) ^ s = (Z : ℂ) ^ (s + ((photonOffset lx : ℝ) : ℂ)) := by
  have hz : (Z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hZ.ne'
  rw [← Complex.cpow_mul_ofReal_nonneg hZ.le lx (-(1/2)), ← Complex.cpow_add _ _ hz, photonOffset_eq]
  congr 1
  push_cast
  ring

/-- OpenAI's signal on any line `Re s = b ≥ 2`, for `Z ≥ 1` (OpenAI's `contour_shift` is the case `Z ≤ 1`). -/
theorem signal_eq_line (χ : Character) (H : ℂ → ℂ)
    (hH : DifferentiableOn ℂ H {s : ℂ | 41999/48000 < s.re})
    (hb : ∀ s : ℂ, 41999/48000 < s.re → ‖H s - 1‖ ≤ 1/2)
    (c b : ℝ) (hb2 : 2 ≤ b) {Z : ℝ} (hZ : 1 ≤ Z) :
    signal χ H c Z = (1 / (2 * Real.pi) : ℂ) *
      ∫ y : ℝ, gaussianContourIntegrand (quotient χ H) c Z ((b : ℂ) + y * I) := by
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZ
  rw [signal_eq_contour χ H c hZ0]
  congr 1
  apply vertical_integral_eq_of_gaussian_bound (C :=
    Z^(b+c) * Real.exp ((b-5/6)^2) * quotientBound) _ hb2
  · apply gaussianContourIntegrand_differentiableOn _ c hZ0
    intro z hz
    exact (quotient_differentiableAt χ H hH (by linarith [hz.1])).differentiableWithinAt
  · intro a ha y
    rw [norm_gaussianContourIntegrand _ _ _ _ hZ0]
    have hxpow : Z^(a+c) ≤ Z^(b+c) :=
      Real.rpow_le_rpow_of_exponent_le hZ (by linarith [ha.2])
    have hexp : Real.exp ((a-5/6)^2) ≤ Real.exp ((b-5/6)^2) := by
      apply Real.exp_le_exp.mpr
      nlinarith [ha.1, ha.2]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply mul_le_mul _ (quotient_bound χ H hb (by simpa using ha.1)) (norm_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hZ0.le _) (Real.exp_pos _).le)
    exact mul_le_mul hxpow hexp (Real.exp_pos _).le (Real.rpow_nonneg hZ0.le _)

/-- **The double residue, integrated over OpenAI's `x` line `Re x = 3`, is OpenAI's signal at `c₁ = −l_x/2`.** -/
theorem photon_residue_signal (W0 W1 : SchwartzMap ℝ ℂ) (lx Y : ℝ) {Z : ℝ} (hZ : 1 ≤ Z)
    (eta principal : Character) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G {s : ℂ | 41999/48000 < s.re})
    (hGb : ∀ s : ℂ, 41999/48000 < s.re → ‖G s - 1‖ ≤ 1/2)
    (H B : ℂ → ℂ → ℂ → ℂ) (hHB : ∀ s : ℂ, H s 1 1 * B s 1 1 = G s) :
    verticalIntegral 3 (fun s => (HeckeReciprocal.regularizedL principal 1) ^ 2 *
        gainMultiplier 1 W0 W1 (Z ^ lx) Y Z eta s (H s) (B s) 1 1) =
      photonResidueConstant W0 W1 principal * signal eta G (photonOffset lx) Z := by
  have hZ0 : 0 < Z := lt_of_lt_of_le one_pos hZ
  rw [signal_eq_line eta G hG hGb (photonOffset lx) 3 (by norm_num) hZ]
  unfold verticalIntegral
  simp_rw [photon_double_residue]
  rw [integral_const_mul]
  have hfun : ∀ y : ℝ,
      ((Z ^ lx : ℝ) : ℂ) ^ (-(1/2):ℂ) * (Z:ℂ) ^ (((3:ℝ):ℂ) + y * I) *
          Complex.exp (((((3:ℝ):ℂ) + y * I) - 5/6) ^ 2) / LFunction eta (((3:ℝ):ℂ) + y * I) *
          H (((3:ℝ):ℂ) + y * I) 1 1 * B (((3:ℝ):ℂ) + y * I) 1 1 =
        gaussianContourIntegrand (quotient eta G) (photonOffset lx) Z (((3:ℝ):ℂ) + y * I) := by
    intro y
    have h0 : ((3:ℝ):ℂ) + y * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this
    have h1 : ((3:ℝ):ℂ) + y * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; norm_num at this
    unfold gaussianContourIntegrand quotient
    rw [HeckeReciprocal.reciprocal_eq_inv eta h0 h1, ← hHB, photon_power_identity hZ0]
    ring
  simp_rw [hfun]
  push_cast
  ring

/-! ### The probe as iterated contour integrals, and its exact decomposition -/

/-- The photon probe's kernel in `(w, z)` at a point `s` of the `x` line: `gainMultiplier 1`. -/
def photonKernel (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta : Character) (H B : ℂ → ℂ → ℂ → ℂ)
    (s : ℂ) (w z : ℂ) : ℂ :=
  gainMultiplier 1 W0 W1 X Y Z eta s (H s) (B s) w z

/-- **The gain-1 photon probe**, as iterated contour integrals: `x` on `Re x = cx` (outermost), `z` on `Re z = cz`,
`w` on `Re w = cw`. Its integrand is `gainIntegrand 1 1` (`photonProbe_integrand`). Any `cz, cw > 1` give the same
value (no poles right of `1`); OpenAI's lines are `cx = 3`, `cz = 2`, `cw = 3`. -/
def photonProbe (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta principal : Character) (H B : ℂ → ℂ → ℂ → ℂ)
    (cx cz cw : ℝ) : ℂ :=
  verticalIntegral cx (fun s => verticalIntegral cz (fun z => verticalIntegral cw (fun w =>
    photonKernel W0 W1 X Y Z eta H B s w z * LFunction principal z * LFunction principal w)))

theorem photonProbe_integrand (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta principal : Character)
    (H B : ℂ → ℂ → ℂ → ℂ) (s w z : ℂ) :
    photonKernel W0 W1 X Y Z eta H B s w z * LFunction principal z * LFunction principal w =
      gainIntegrand 1 1 W0 W1 X Y Z eta principal s (H s) (B s) w z := by
  unfold gainIntegrand photonKernel
  rw [Nat.cast_one, one_mul]

/-- **The remainder** after both photon residues: `z` on `Re z = cz`, `w` on `Re w = aw` (OpenAI's `19/20`), plus the
`w`-residue with `z` on `Re z = az` (OpenAI's `33/200`). -/
def photonRemainder (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta principal : Character) (H B : ℂ → ℂ → ℂ → ℂ)
    (cx cz aw az : ℝ) : ℂ :=
  verticalIntegral cx (fun s => verticalIntegral cz (fun z => verticalIntegral aw (fun w =>
      photonKernel W0 W1 X Y Z eta H B s w z * LFunction principal z * LFunction principal w))) +
    HeckeReciprocal.regularizedL principal 1 * verticalIntegral cx (fun s => verticalIntegral az (fun z =>
      photonKernel W0 W1 X Y Z eta H B s 1 z * LFunction principal z))

/-- The side conditions of the double shift at every point of the `x` line `Re x = cx`, and the integrability of the
three pieces along that line (the hypotheses of OpenAI's `source_ordered_double_shift`, pointwise in `x`). -/
structure PhotonContour (W0 W1 : SchwartzMap ℝ ℂ) (X Y Z : ℝ) (eta principal : Character)
    (H B : ℂ → ℂ → ℂ → ℂ) (cx cz cw aw az : ℝ) : Prop where
  hwK : ∀ y : ℝ, ∀ z : ℂ, z.re = cz → DifferentiableOn ℂ
    (fun w => photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) w z) {w : ℂ | aw ≤ w.re ∧ w.re ≤ cw}
  hwB : ∀ y : ℝ, ∀ z : ℂ, z.re = cz → BoundaryControl
    (fun w => photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) w z * LFunction principal z *
      LFunction principal w) aw cw
  hzK : ∀ y : ℝ, DifferentiableOn ℂ
    (fun z => photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) 1 z) {z : ℂ | az ≤ z.re ∧ z.re ≤ cz}
  hzB : ∀ y : ℝ, BoundaryControl
    (fun z => photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) 1 z * LFunction principal z) az cz
  houter : ∀ y : ℝ, Integrable (fun t : ℝ => verticalIntegral aw
    (fun w => photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) w ((cz:ℂ)+t*I) *
      LFunction principal ((cz:ℂ)+t*I) * LFunction principal w))
  int_shifted : Integrable (fun y : ℝ => verticalIntegral cz (fun z => verticalIntegral aw (fun w =>
    photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) w z * LFunction principal z * LFunction principal w)))
  int_single : Integrable (fun y : ℝ => verticalIntegral az (fun z =>
    photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) 1 z * LFunction principal z))
  int_residue : Integrable (fun y : ℝ => photonKernel W0 W1 X Y Z eta H B ((cx:ℂ)+y*I) 1 1)

lemma verticalIntegral_const_mul' (a : ℝ) (F : ℂ → ℂ) (c : ℂ) :
    verticalIntegral a (fun z => c * F z) = c * verticalIntegral a F := by
  unfold verticalIntegral
  rw [integral_const_mul]
  ring

/-- **The exact decomposition of the photon probe** (both photon poles crossed): on OpenAI's `x` line `Re x = 3`,
`J = N · signal(η, G, c₁) + remainder`, with `N = photonResidueConstant`, `G(s) = H(s,1,1)·B(s,1,1)`,
`c₁ = −l_x/2` (`X = Z^{l_x}`). -/
theorem photonProbe_decomposition (W0 W1 : SchwartzMap ℝ ℂ) (lx Y : ℝ) {Z : ℝ} (hZ : 1 ≤ Z)
    (eta principal : Character) (H B : ℂ → ℂ → ℂ → ℂ) (G : ℂ → ℂ)
    (hG : DifferentiableOn ℂ G {s : ℂ | 41999/48000 < s.re})
    (hGb : ∀ s : ℂ, 41999/48000 < s.re → ‖G s - 1‖ ≤ 1/2) (hHB : ∀ s : ℂ, H s 1 1 * B s 1 1 = G s)
    {cz cw aw az : ℝ} (hcz : 1 < cz) (hcw : 1 < cw) (haw0 : 0 < aw) (haw : aw < 1)
    (haz0 : 0 < az) (haz : az < 1)
    (hC : PhotonContour W0 W1 (Z ^ lx) Y Z eta principal H B 3 cz cw aw az) :
    photonProbe W0 W1 (Z ^ lx) Y Z eta principal H B 3 cz cw =
      photonResidueConstant W0 W1 principal * signal eta G (photonOffset lx) Z +
        photonRemainder W0 W1 (Z ^ lx) Y Z eta principal H B 3 cz aw az := by
  set K := photonKernel W0 W1 (Z ^ lx) Y Z eta H B with hK
  set r := HeckeReciprocal.regularizedL principal 1 with hr
  have hshift : ∀ y : ℝ,
      verticalIntegral cz (fun z => verticalIntegral cw (fun w =>
        K ((3:ℝ) + y*I) w z * LFunction principal z * LFunction principal w)) =
      (verticalIntegral cz (fun z => verticalIntegral aw (fun w =>
        K ((3:ℝ) + y*I) w z * LFunction principal z * LFunction principal w)) +
        r * verticalIntegral az (fun z => K ((3:ℝ) + y*I) 1 z * LFunction principal z)) +
      r ^ 2 * K ((3:ℝ) + y*I) 1 1 := fun y =>
    photon_ordered_double_shift principal (K ((3:ℝ) + y*I)) hcw hcz haw0 haw haz0 haz
      (hC.hwK y) (hC.hwB y) (hC.hzK y) (hC.hzB y) (hC.houter y)
  have hprobe : photonProbe W0 W1 (Z ^ lx) Y Z eta principal H B 3 cz cw =
      verticalIntegral 3 (fun s =>
        (verticalIntegral cz (fun z => verticalIntegral aw (fun w =>
          K s w z * LFunction principal z * LFunction principal w)) +
          r * verticalIntegral az (fun z => K s 1 z * LFunction principal z)) +
        r ^ 2 * K s 1 1) := by
    unfold photonProbe verticalIntegral
    congr 1
    apply integral_congr_ae
    filter_upwards [] with y
    exact hshift y
  have hsum1 : Integrable (fun y : ℝ =>
      verticalIntegral cz (fun z => verticalIntegral aw (fun w =>
        K ((3:ℝ) + y*I) w z * LFunction principal z * LFunction principal w)) +
        r * verticalIntegral az (fun z => K ((3:ℝ) + y*I) 1 z * LFunction principal z)) :=
    hC.int_shifted.add (hC.int_single.const_mul r)
  rw [hprobe, verticalIntegral_add 3 _ _ hsum1 (hC.int_residue.const_mul (r ^ 2)),
    verticalIntegral_add 3 _ _ hC.int_shifted (hC.int_single.const_mul r),
    verticalIntegral_const_mul' 3 _ r]
  have hres : verticalIntegral 3 (fun s => r ^ 2 * K s 1 1) =
      photonResidueConstant W0 W1 principal * signal eta G (photonOffset lx) Z :=
    photon_residue_signal W0 W1 lx Y hZ eta principal G hG hGb H B hHB
  rw [hres, photonRemainder, ← hK, ← hr]
  ring

/-! ### The two named inputs of the high side, and the high clause -/

/-- `σ₁`: the saving of the remainder below the residue, `min(l_y(1 − aw) − (cz − 1)(1 − l_x), (1 − az)(1 − l_x))`
(the `w` shift saves `Y^{aw − 1}`, the `z` line `cz > 1` costs `(Z/X)^{cz − 1}`; the `z` shift saves `(Z/X)^{az − 1}`). -/
def photonSaving (lx ly cz aw az : ℝ) : ℝ :=
  min (ly * (1 - aw) - (cz - 1) * (1 - lx)) ((1 - az) * (1 - lx))

/-- **Named input (contour conditions)**, for the probe with `H = B = 1` (`x`-part exactly `1/L(η, x)`).
Open because it is not yet formalized, not because it is in doubt: it is standard analysis of explicit integrands.
`mellin W₁` is entire with rapid decay on vertical lines (`W₁` smooth, supported in `[a₁, b₁]`, `a₁ > 0`);
`mellin (paperRadialFourier W₀)` is analytic on `Re z > 0` with rapid decay on vertical strips there;
`L(χ_S, ·)` grows polynomially in vertical strips; `1/L(η, x)` is bounded on `Re x = 3`; and the Gaussian
`exp((x + z − 11/6)²)` decays in `Im(x + z)`. -/
theorem photonContour_holds (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P) (lx ly : ℝ) {Z : ℝ} (hZ : 1 ≤ Z)
    {cz cw aw az : ℝ} (hcz : 1 < cz) (hcw : 1 < cw) (haw0 : 0 < aw) (haw : aw < 1)
    (haz0 : 0 < az) (haz : az < 1) :
    PhotonContour W0 W1 (Z ^ lx) (Z ^ ly) Z eta (fixedSourcePrincipal S hS) (fun _ _ _ => 1) (fun _ _ _ => 1)
      3 cz cw aw az := by
  sorry

/-- **Named input (the remainder's size)**, for the probe with `H = B = 1`: for every `a` with `β < a ≤ 3` the
remainder is `O(Z^{a + c₁ − σ₁})`. Proof outline (not formalized): move the `x` line from `3` to `a` (no zeros of
`L(η, ·)` right of `β`; `1/L` has polynomial growth there, `HeckeReciprocalGrowth.polynomial_reciprocal_bound`); then
`|X^{1/2−z} Z^{x+z−1} Y^{w−1}| = Z^{a + c₁ − saving}` with saving `l_y(1 − aw) − (cz − 1)(1 − l_x)` on the first piece and
`(1 − az)(1 − l_x)` on the second, and the remaining integrals converge absolutely, uniformly in `Z`. -/
theorem photon_remainder_isBigO (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {lx ly : ℝ} (hlx0 : 0 ≤ lx) (hlx1 : lx < 1)
    (hly : 0 < ly) {cz aw az : ℝ} (hcz : 1 < cz) (haw0 : 0 < aw) (haw : aw < 1) (haz0 : 0 < az) (haz : az < 1)
    {a : ℝ} (ha : HeckeZeroSupremum.beta < a) (ha3 : a ≤ 3) :
    (fun Z : ℝ => photonRemainder W0 W1 (Z ^ lx) (Z ^ ly) Z eta (fixedSourcePrincipal S hS)
        (fun _ _ _ => 1) (fun _ _ _ => 1) 3 cz aw az) =O[atTop]
      (fun Z : ℝ => Z ^ (a + photonOffset lx - photonSaving lx ly cz aw az)) := by
  sorry

/-- The photon residue constant is nonzero when the windows' Mellin transforms at `1` are. -/
theorem photonResidueConstant_ne_zero (W0 W1 : SchwartzMap ℝ ℂ) (S : Finset Id) (hS : ∀ P ∈ S, Prime P)
    (h1 : mellin W1 1 ≠ 0) (h0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0) :
    photonResidueConstant W0 W1 (fixedSourcePrincipal S hS) ≠ 0 := by
  unfold photonResidueConstant
  have hr : HeckeReciprocal.regularizedL (fixedSourcePrincipal S hS) 1 ≠ 0 := by
    have : NeZero (∏ P ∈ S, P) := ⟨fixedPrimeProduct_ne_zero S hS⟩
    exact fixedPrincipalResidue_ne_zero (∏ P ∈ S, P)
  exact mul_ne_zero (mul_ne_zero h1 h0) (pow_ne_zero 2 hr)

/-- **The photon probe normalized**: `J₁ = photonProbe / N` with `H = B = 1`, `X = Z^{l_x}`, `Y = Z^{l_y}`, `x` on
`Re x = 3`, `z` on `Re z = cz`, `w` on `Re w = cw`. -/
def photonJ (W0 W1 : SchwartzMap ℝ ℂ) (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P)
    (lx ly cz cw : ℝ) (Z : ℝ) : ℂ :=
  photonProbe W0 W1 (Z ^ lx) (Z ^ ly) Z eta (fixedSourcePrincipal S hS) (fun _ _ _ => 1) (fun _ _ _ => 1)
      3 cz cw / photonResidueConstant W0 W1 (fixedSourcePrincipal S hS)

/-- **The high clause of the gain-1 probe** (compiled from the decomposition and the two named inputs):
`J₁ − signal(η, 1, c₁) = O(Z^{a + c₁ − σ₁})` for every `β < a ≤ 3`. OpenAI's signal, OpenAI's mask `χ = η`, Euler
correction `H = 1`. -/
theorem photon_high_clause (W0 W1 : SchwartzMap ℝ ℂ) {a0 b0 a1 b1 : ℝ} (ha0 : 0 < a0) (ha1 : 0 < a1)
    (hW0 : Function.support W0 ⊆ Set.Icc a0 b0) (hW1 : Function.support W1 ⊆ Set.Icc a1 b1)
    (hM1 : mellin W1 1 ≠ 0) (hM0 : mellin (EisensteinSchwartzPoisson.paperRadialFourier W0) 1 ≠ 0)
    (eta : Character) (S : Finset Id) (hS : ∀ P ∈ S, Prime P) {lx ly : ℝ} (hlx0 : 0 ≤ lx) (hlx1 : lx < 1)
    (hly : 0 < ly) {cz cw aw az : ℝ} (hcz : 1 < cz) (hcw : 1 < cw) (haw0 : 0 < aw) (haw : aw < 1)
    (haz0 : 0 < az) (haz : az < 1) {a : ℝ} (ha : HeckeZeroSupremum.beta < a) (ha3 : a ≤ 3) :
    (fun Z : ℝ => photonJ W0 W1 eta S hS lx ly cz cw Z - signal eta (fun _ => 1) (photonOffset lx) Z) =O[atTop]
      (fun Z : ℝ => Z ^ (a + photonOffset lx - photonSaving lx ly cz aw az)) := by
  have hN : photonResidueConstant W0 W1 (fixedSourcePrincipal S hS) ≠ 0 :=
    photonResidueConstant_ne_zero W0 W1 S hS hM1 hM0
  have hR := photon_remainder_isBigO W0 W1 ha0 ha1 hW0 hW1 eta S hS hlx0 hlx1 hly hcz haw0 haw haz0 haz ha ha3
  refine (hR.const_mul_left (photonResidueConstant W0 W1 (fixedSourcePrincipal S hS))⁻¹).congr' ?_
    (EventuallyEq.refl _ _)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with Z hZ
  have hdec := photonProbe_decomposition W0 W1 lx (Z ^ ly) hZ eta (fixedSourcePrincipal S hS)
    (fun _ _ _ => 1) (fun _ _ _ => 1) (fun _ => 1) (differentiableOn_const (1:ℂ)) (fun s _ => by simp)
    (fun s => by simp) hcz hcw haw0 haw haz0 haz
    (photonContour_holds W0 W1 ha0 ha1 hW0 hW1 eta S hS lx ly hZ hcz hcw haw0 haw haz0 haz)
  unfold photonJ
  rw [hdec]
  field_simp
  ring

/-! ### OpenAI's own correction at the photon pole -/

/-- **OpenAI's Euler correction at the photon pole `(w, z) = (1, 1)` meets OpenAI's Euler clause** on
`Re s > 41999/48000` (OpenAI's `globalClosedCorrection_analytic_x`, `globalClosedCorrection_bound` need only
`9/10 ≤ Re w`, `4/25 ≤ Re z`). So the slotless gain-1 row with OpenAI's correction also has its residue in OpenAI's
signal form (`photon_residue_signal_openai`). -/
theorem photonCorrection_clause (η : Character) (S : Finset Id) (hS : SourceExclusions S) :
    DifferentiableOn ℂ (fun s => globalClosedCorrection η S s 1 1) {s : ℂ | 41999/48000 < s.re} ∧
      ∀ s : ℂ, 41999/48000 < s.re → ‖globalClosedCorrection η S s 1 1 - 1‖ ≤ 1/2 :=
  ⟨(globalClosedCorrection_analytic_x η S hS.tail 1 1 (by norm_num) (by norm_num)).differentiableOn,
    fun s hs => globalClosedCorrection_bound η S hS.tail s 1 1 hs.le (by norm_num) (by norm_num)⟩

/-- **The slotless gain-1 row with OpenAI's correction**: its double residue, integrated over `Re x = 3`, is
`N · signal(η_S, globalClosedCorrection η S · 1 1, c₁)`. -/
theorem photon_residue_signal_openai (W0 W1 : SchwartzMap ℝ ℂ) (lx Y : ℝ) {Z : ℝ} (hZ : 1 ≤ Z)
    (η : Character) (S : Finset Id) (hS : SourceExclusions S) :
    verticalIntegral 3 (fun s => (HeckeReciprocal.regularizedL (fixedSourcePrincipal S hS.prime) 1) ^ 2 *
        gainMultiplier 1 W0 W1 (Z ^ lx) Y Z (η.excludePrimes S hS.prime) s (globalClosedCorrection η S s)
          (slotMultiplier η (Finset.univ : Finset (Fin 0)) (fun i => {Fin.elim0 i}) (fun _ _ => 1) s) 1 1) =
      photonResidueConstant W0 W1 (fixedSourcePrincipal S hS.prime) *
        signal (η.excludePrimes S hS.prime) (fun s => globalClosedCorrection η S s 1 1) (photonOffset lx) Z :=
  photon_residue_signal W0 W1 lx Y hZ _ _ _ (photonCorrection_clause η S hS).1 (photonCorrection_clause η S hS).2
    (fun s => globalClosedCorrection η S s)
    (fun s => slotMultiplier η (Finset.univ : Finset (Fin 0)) (fun i => {Fin.elim0 i}) (fun _ _ => 1) s)
    (fun s => by simp [slotMultiplier])

/-! ### At the photon pole OpenAI's motive coordinate is gone -/

/-- OpenAI's cube-completion coordinate `R = A·Q^{4−6x−6z}` (the motive, the `2/3` wall,
`ForceHalf.coordR_principal`: `A·Q^{3−6x}` at `z = 1/6`) is `A·Q^{−2−6x}` at the photon pole `z = 1`. (OpenAI's Euler
coordinates are themselves sextic: `coordV Q z = Q^{−6z}`; the gain-1 probe above uses `H = 1`.) -/
theorem coordR_photon (Q : ℝ) (A x : ℂ) :
    SevenEighths.ProbeEuler.coordR Q A x 1 = A * (Q : ℂ) ^ (-2 - 6 * x) := by
  unfold SevenEighths.ProbeEuler.coordR
  congr 2
  ring

end Bridge.PhotonProbe

end

end OAI

#print axioms OAI.Bridge.PhotonProbe.principalRowIntegral_eq_gain
#print axioms OAI.Bridge.PhotonProbe.photonRowIntegral_eq_photon
#print axioms OAI.Bridge.PhotonProbe.photon_ordered_double_shift
#print axioms OAI.Bridge.PhotonProbe.photon_residue_signal
#print axioms OAI.Bridge.PhotonProbe.photonProbe_decomposition
#print axioms OAI.Bridge.PhotonProbe.photon_high_clause
#print axioms OAI.Bridge.PhotonProbe.photonPrincipal_eq_gain
#print axioms OAI.Bridge.PhotonProbe.sourcePhotonPrincipal_eq_gain
#print axioms OAI.Bridge.PhotonProbe.photon_residue_signal_openai
