-- VENDORED from intake/raw/plans_2026-11-11/brandt_sites/BrandtSites.lean@85a4e3cf (whole file; commit 85a4e3cf, plans 2026-11-11/brandt sites: BrandtSites): the module laid out at Gate A as Plans.Nov11.BrandtSites, minus the
-- declarations frozen in ['Def_U63_BrandtSites'], namespaces {} applied, node theorems renamed `_vendored`.
-- Generator: scripts/pipeline/vendor.py unit63. Do not edit; regenerate.
import Theorems.Thm_RH_FillM8_BrandtCert_ramanujan_sq
import Theorems.Thm_RH_FillM8_ram167
import Theorems.Thm_RH_ConnectLeeYang_rh_of_siteProd_approximants
import Theorems.Thm_RH_ConnectRuelle_rh_of_leeYang_ising_diagonal
import Vendor.Nov11.VitaliLeeYang
import Definitions.Def_U63_BrandtSites
import Definitions.Def_U63_VitaliLeeYang

-- rh-lean's own. Applies the sealed `RH.FillM8.BrandtCert.ramanujan_sq`, `RH.ConnectLeeYang.rh_of_siteProd_approximants`,
-- `RH.ConnectRuelle.rh_of_leeYang_ising_diagonal`, and the intake `RH.VitaliLeeYang` doors
-- (`../vitali_leeyang/VitaliLeeYang.lean`, compiled as a module by `build.sh`).
/-!
# Brandt sites and Brandt ferromagnets on the Lee–Yang doors

A certified Brandt level (`RH.FillM8.BrandtCert` with its decidable checks `Good q` and a Ramanujan certificate
`RamCert` with `Good`) has every photon-orthogonal eigenvalue `λ` of `B₂(q)` with `λ² ≤ 8` (`ramanujan_sq`). So
`λ / √2` is a squeezed site, `(λ/√2)² ≤ 4`, the free hypothesis of the site-product door; and `(B + Bᵀ)/6` is a
symmetric nonnegative coupling, the free hypotheses of the diagonal Ising door.

* `site_sq_le_four`, `brandtCert_site_sq_le_four`: the site bound.
* `rh_of_brandtCert_sites`, `rh_of_brandtCert_sites_vitali`: RH if site products over certified levels, built from
  photon-orthogonal eigenvalues, converge to `Ξ` (locally uniformly; or, by Vitali, with local bounds and convergence
  on one real segment).
* `certJ`, `certJ_nonneg`, `certJ_symm`, `rh_of_brandtCert_ferromagnets`, `rh_of_brandtCert_ferromagnets_vitali`: the
  same with the Brandt ferromagnets `(B + Bᵀ)/6` of certified levels in the diagonal Ising family.
-/

set_option autoImplicit false
noncomputable section

namespace RH.BrandtSites

open Complex Filter Topology Metric Set Matrix RH.FillM8
open RH.ConnectLeeYang (xiLine siteProd)

/-- A real `λ` with `λ² ≤ 8` gives `(λ/√2)² ≤ 4`. Proof path: Ramanujan at the Hecke prime 2 is the squeezed-site
condition of the Lee–Yang site door. -/
theorem site_sq_le_four_vendored {lam : ℝ} (h : lam ^ 2 ≤ 8) : (lam / Real.sqrt 2) ^ 2 ≤ 4 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- On a certified Brandt level, every photon-orthogonal real eigenvector `v ≠ 0` of `B₂(q)` with eigenvalue `λ` gives
the site `λ/√2` with `(λ/√2)² ≤ 4`. Proof path: the Brandt sites satisfy the site door's free hypothesis. -/
theorem brandtCert_site_sq_le_four_vendored {n : ℕ} (c : BrandtCert n) {q : ℕ} (hg : c.Good q) (r : RamCert n)
    (hr : r.Good c) (v : Fin n → ℝ) (lam : ℝ)
    (hv : (Matrix.of c.B).map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (c.mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) :
    (lam / Real.sqrt 2) ^ 2 ≤ 4 :=
  site_sq_le_four_vendored (c.ramanujan_sq hg r hr v lam hv hperp hne)

/-- At the certified level 167 (`good167`, `ram167`), every photon-orthogonal real eigenvector of its `B₂` gives a site
`λ/√2` with `(λ/√2)² ≤ 4`. Proof path: the certified inputs of the Brandt site door exist at a concrete level. -/
theorem site167_sq_le_four_vendored (v : Fin 15 → ℝ) (lam : ℝ)
    (hv : (Matrix.of c167.B).map (Int.cast : ℤ → ℝ) *ᵥ v = lam • v)
    (hperp : (fun i => (c167.mass i : ℝ)) ⬝ᵥ v = 0) (hne : v ≠ 0) :
    (lam / Real.sqrt 2) ^ 2 ≤ 4 :=
  brandtCert_site_sq_le_four_vendored c167 good167 r167 ram167 v lam hv hperp hne

/-- **The Brandt site door.** Take at each stage `k` a certified level (`c k` with `Good (q k)`, `r k` with `Good`) and
finitely many photon-orthogonal real eigenpairs `(λ k i, v k i)` of its `B₂`, `i ∈ F k`. If
`C k · ∏_{i ∈ F k} (1 − (λ k i/√2) z + z²)` at `z = e^{iσ_k t}` converges locally uniformly to `Ξ`, RH holds. Proof
path: the Lee–Yang route with the Brandt spectra as its sites; its open input is the convergence. -/
theorem rh_of_brandtCert_sites_vendored (n : ℕ → ℕ) (c : ∀ k, BrandtCert (n k)) (q : ℕ → ℕ)
    (hg : ∀ k, (c k).Good (q k)) (r : ∀ k, RamCert (n k)) (hr : ∀ k, (r k).Good (c k))
    (F : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (v : ∀ k, ℕ → Fin (n k) → ℝ)
    (hv : ∀ k, ∀ i ∈ F k, (Matrix.of (c k).B).map (Int.cast : ℤ → ℝ) *ᵥ v k i = lam k i • v k i)
    (hperp : ∀ k, ∀ i ∈ F k, (fun j => ((c k).mass j : ℝ)) ⬝ᵥ v k i = 0)
    (hne : ∀ k, ∀ i ∈ F k, v k i ≠ 0)
    (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ) (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => C k * siteProd (F k) (fun i => lam k i / Real.sqrt 2) (Complex.exp (I * (σ k : ℂ) * t)))
      xiLine atTop) :
    RiemannHypothesis :=
  RH.ConnectLeeYang.rh_of_siteProd_approximants F (fun k i => lam k i / Real.sqrt 2)
    (fun k i hi => brandtCert_site_sq_le_four_vendored (c k) (hg k) (r k) (hr k) (v k i) (lam k i) (hv k i hi)
      (hperp k i hi) (hne k i hi))
    σ hσ C hC hconv

/-- **The Brandt site door, by Vitali.** As `rh_of_brandtCert_sites`, with the locally uniform convergence replaced by
`hbd` (a bound on a tail of the site products near every point) and `hseg` (convergence to `Ξ` at every point of one
real segment). Proof path: the Lee–Yang route's open input on the Brandt sites, split into analytic control and
identification of the limit. -/
theorem rh_of_brandtCert_sites_vitali_vendored (n : ℕ → ℕ) (c : ∀ k, BrandtCert (n k)) (q : ℕ → ℕ)
    (hg : ∀ k, (c k).Good (q k)) (r : ∀ k, RamCert (n k)) (hr : ∀ k, (r k).Good (c k))
    (F : ℕ → Finset ℕ) (lam : ℕ → ℕ → ℝ) (v : ∀ k, ℕ → Fin (n k) → ℝ)
    (hv : ∀ k, ∀ i ∈ F k, (Matrix.of (c k).B).map (Int.cast : ℤ → ℝ) *ᵥ v k i = lam k i • v k i)
    (hperp : ∀ k, ∀ i ∈ F k, (fun j => ((c k).mass j : ℝ)) ⬝ᵥ v k i = 0)
    (hne : ∀ k, ∀ i ∈ F k, v k i ≠ 0)
    (σ : ℕ → ℝ) (hσ : ∀ k, 0 < σ k) (C : ℕ → ℂ) (hC : ∀ k, C k ≠ 0)
    (hbd : ∀ x, ∃ ρ : ℝ, 0 < ρ ∧ ∃ D : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x ρ,
      ‖C k * siteProd (F k) (fun i => lam k i / Real.sqrt 2) (Complex.exp (I * (σ k : ℂ) * z))‖ ≤ D)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto
      (fun k => C k * siteProd (F k) (fun i => lam k i / Real.sqrt 2) (Complex.exp (I * (σ k : ℂ) * t)))
      atTop (𝓝 (xiLine t))) :
    RiemannHypothesis :=
  RH.VitaliLeeYang.rh_of_siteProd_approximants_vitali_vendored F (fun k i => lam k i / Real.sqrt 2)
    (fun k i hi => brandtCert_site_sq_le_four_vendored (c k) (hg k) (r k) (hr k) (v k i) (lam k i) (hv k i hi)
      (hperp k i hi) (hne k i hi))
    σ hσ C hC hbd hab hseg




/-- On a certified level the Brandt ferromagnet is nonnegative. Proof path: the free coupling hypothesis of the
diagonal Ising door. -/
theorem certJ_nonneg_vendored {n : ℕ} (c : BrandtCert n) {q : ℕ} (hg : c.Good q) (i j : Fin n) : 0 ≤ certJ c i j := by
  have h1 : 0 ≤ c.B i j := hg.2.2.2.1 i j
  have h2 : 0 ≤ c.B j i := hg.2.2.2.1 j i
  have h : (0 : ℝ) ≤ ((c.B i j + c.B j i : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ c.B i j + c.B j i)
  unfold certJ
  positivity

/-- The Brandt ferromagnet is symmetric. Proof path: the free symmetry hypothesis of the diagonal Ising door. -/
theorem certJ_symm_vendored {n : ℕ} (c : BrandtCert n) (i j : Fin n) : certJ c i j = certJ c j i := by
  unfold certJ
  rw [add_comm]

/-- **The Brandt ferromagnet door.** If the centred diagonal Ising approximants of the Brandt ferromagnets of certified
levels converge locally uniformly to `Ξ`, RH holds. Proof path: the Lee–Yang route with the Brandt couplings; its open
input is the convergence. -/
theorem rh_of_brandtCert_ferromagnets_vendored (n : ℕ → ℕ) (c : ∀ k, BrandtCert (n k)) (q : ℕ → ℕ)
    (hg : ∀ k, (c k).Good (q k)) (β σ : ℕ → ℝ) (C : ℕ → ℂ) (hβ : ∀ k, 0 < β k) (hσ : ∀ k, 0 < σ k)
    (hC : ∀ k, C k ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun k t => RH.ConnectRuelle.wZ (n k) (certJ (c k)) (β k) (σ k) (fun _ => 1) (C k) t) xiLine atTop) :
    RiemannHypothesis :=
  RH.ConnectRuelle.rh_of_leeYang_ising_diagonal n (fun k => certJ (c k)) β σ C hβ
    (fun k i j => certJ_nonneg_vendored (c k) (hg k) i j) (fun k i j => certJ_symm_vendored (c k) i j) hσ hC hconv

/-- **The Brandt ferromagnet door, by Vitali.** As `rh_of_brandtCert_ferromagnets`, with the convergence replaced by
`hbd` and `hseg`. Proof path: the Lee–Yang route's open input on the Brandt couplings, split in two. -/
theorem rh_of_brandtCert_ferromagnets_vitali_vendored (n : ℕ → ℕ) (c : ∀ k, BrandtCert (n k)) (q : ℕ → ℕ)
    (hg : ∀ k, (c k).Good (q k)) (β σ : ℕ → ℝ) (C : ℕ → ℂ) (hβ : ∀ k, 0 < β k) (hσ : ∀ k, 0 < σ k)
    (hC : ∀ k, C k ≠ 0)
    (hbd : ∀ x, ∃ ρ : ℝ, 0 < ρ ∧ ∃ D : ℝ, ∀ᶠ k in atTop, ∀ z ∈ ball x ρ,
      ‖RH.ConnectRuelle.wZ (n k) (certJ (c k)) (β k) (σ k) (fun _ => 1) (C k) z‖ ≤ D)
    {a b : ℝ} (hab : a < b)
    (hseg : ∀ t ∈ Ioo a b, Tendsto
      (fun k => RH.ConnectRuelle.wZ (n k) (certJ (c k)) (β k) (σ k) (fun _ => 1) (C k) t) atTop (𝓝 (xiLine t))) :
    RiemannHypothesis :=
  RH.VitaliLeeYang.rh_of_leeYang_ising_diagonal_vitali_vendored n (fun k => certJ (c k)) β σ C hβ
    (fun k i j => certJ_nonneg_vendored (c k) (hg k) i j) (fun k i j => certJ_symm_vendored (c k) i j) hσ hC hbd hab hseg

end RH.BrandtSites

#print axioms RH.BrandtSites.site_sq_le_four_vendored
#print axioms RH.BrandtSites.brandtCert_site_sq_le_four_vendored
#print axioms RH.BrandtSites.site167_sq_le_four_vendored
#print axioms RH.BrandtSites.rh_of_brandtCert_sites_vendored
#print axioms RH.BrandtSites.rh_of_brandtCert_sites_vitali_vendored
#print axioms RH.BrandtSites.certJ_nonneg_vendored
#print axioms RH.BrandtSites.certJ_symm_vendored
#print axioms RH.BrandtSites.rh_of_brandtCert_ferromagnets_vendored
#print axioms RH.BrandtSites.rh_of_brandtCert_ferromagnets_vitali_vendored
