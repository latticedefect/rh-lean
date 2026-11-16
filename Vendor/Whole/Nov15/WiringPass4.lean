-- VENDORED from intake/raw/plans_2026-11-15/wiring_pass/WiringPass4.lean@5e7425a4 (whole file, sealed as it is; source sha256 4ba075e1d0a27908047d851ff0427246f6a5765bf6fa7b2832790896b5dc0600): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
import Theorems.Thm_RH_Shot_zeta_ne_zero_of_tower
import Theorems.Thm_RH_riemann_hypothesis_of_zeta_ne_zero
import Theorems.Thm_RH_PencilGaps_Wire_riemannHypothesis_of_eichlerGram_sectors_no_harch
import Definitions.Def_RH_PencilGaps_BrandtTower
import Vendor.Whole.Nov12.CertTower

/-!
# WiringPass4 — structures that doors need, joined to what builds them
-/

namespace RH.WiringPass

open RH.WeilParity

/-- The Eichler–Gram sector door at two certified Brandt towers: the even sector of the Weil form realised as the Gram
form of one certified tower and the odd sector as that of another gives `RiemannHypothesis`. Route: the even/odd split,
with the towers supplied by the certificates. -/
theorem riemannHypothesis_of_certified_gram_sectors
    {n : ℕ} {c : RH.FillM8.BrandtCert n} {q : ℕ} (hq : Nat.Prime q) (hq2 : q ≠ 2) (hc : c.Good q)
    (r : RH.FillM8.RamCert n) (hr : r.Good c)
    {n' : ℕ} {c' : RH.FillM8.BrandtCert n'} {q' : ℕ} (hq' : Nat.Prime q') (hq2' : q' ≠ 2) (hc' : c'.Good q')
    (r' : RH.FillM8.RamCert n') (hr' : r'.Good c')
    (hW : WeilCriterion)
    (ve : (ℝ → ℝ) → Fin (RH.CertTower.tower hq hq2 hc r hr).H → ℂ)
    (he : ∀ g : ℝ → ℝ, IsTest g → (∀ u : ℝ, g (-u) = g u) →
      weil (conv g g) = ((RH.CertTower.tower hq hq2 hc r hr).ip (ve g) (ve g)).re)
    (vo : (ℝ → ℝ) → Fin (RH.CertTower.tower hq' hq2' hc' r' hr').H → ℂ)
    (ho : ∀ g : ℝ → ℝ, IsTest g → (∀ u : ℝ, g (-u) = -g u) →
      weil (conv g g) = ((RH.CertTower.tower hq' hq2' hc' r' hr').ip (vo g) (vo g)).re) :
    _root_.RiemannHypothesis :=
  RH.PencilGaps.Wire.riemannHypothesis_of_eichlerGram_sectors_no_harch
    (RH.CertTower.tower hq hq2 hc r hr) (RH.CertTower.tower hq' hq2' hc' r' hr') hW ve he vo ho

/-- A Brandt tower read as a Hilbert–Pólya tower: if every zero of `ζ` to the right of the critical line is an eigenvalue
`s (1 - s)` of some level of the tower, `RiemannHypothesis` follows. Route: the self-adjoint tower door, with the tower
supplied by the Brandt operators. -/
theorem riemannHypothesis_of_brandt_hilbertPolya {p : ℕ} (B : RH.BrandtTower p) (f : ℕ → ℕ)
    (h : ∀ s : ℂ, riemannZeta s = 0 → 1 / 2 < s.re →
      ∃ k v, v ≠ 0 ∧ ((RH.PencilGaps.brandtTower B f).A k) v = (s * (1 - s)) • v) : _root_.RiemannHypothesis :=
  RH.riemann_hypothesis_of_zeta_ne_zero (RH.Shot.zeta_ne_zero_of_tower (RH.PencilGaps.brandtTower B f) h)

end RH.WiringPass
