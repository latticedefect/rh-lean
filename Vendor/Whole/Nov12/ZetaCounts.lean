-- VENDORED from intake/raw/plans_2026-11-12/weil_eichler_stacks/ZetaCounts.lean@177c7e56 (whole file, sealed as it is; source sha256 e2d9b9d26df0247dfad7eb67c61d03c13d0e5898a588e3a20799fcdfd36dace3): only the import lines are mapped to the
-- build's modules.
-- Generator: scripts/seal_whole.py. Do not edit; regenerate.
-- COPIED from Vendor/P2M/Sol/S_WeilConjectures_weil_conjectures_curves.lean @ 063da8fd (the vendored solution of the sealed
-- RH.P2M.WeilConjectures.weil_conjectures_curves), lines 33-231 (`Bridge/Zeta.lean`) and 275-395 (`Bridge/ZetaField.lean`),
-- verbatim; imports cut to the two those lines use. From the line `-- rh-lean (2026-11-12)` on: rh-lean's own.
import Mathlib
import Vendor.P2M.Definitions.Def_WeilConjectures_zetaFunction

/-! ## Recopié de `Bridge/Zeta.lean` -/

/-!
# Calcul de la fonction zêta de la plateforme (partie A2 du pont)

La plateforme définit `zetaOfCounts N = exp(∑_{m ≥ 1} N m · T^m / m)` par
`PowerSeries.subst` dans `PowerSeries.exp ℚ`. On la caractérise ici par une équation
différentielle :

`Z(0) = 1` et `Z' = (∑_{m ≥ 0} N (m + 1) · T^m) · Z`,

ce qui donne sans logarithme formel les règles de calcul utiles : produit pour une somme de
comptages, et inverse de `1 - aT` pour le comptage géométrique `m ↦ a^m`.

Les indices suivent la plateforme : `N m` est le nombre de points en degré `m`, et `N 0` est
ignoré. Dans `finite_fields` (`Zeta/CountingSeries.lean`, `ZetaCalculus.lean`), l'indice `n`
désigne le degré `n + 1` ; `countingSeries N` ci-dessous y correspond à
`countingSeries (N ∘ Nat.succ)`.
-/

noncomputable section

open PowerSeries

namespace PowerSeries

variable {R : Type*} [CommRing R] [IsAddTorsionFree R]

/-- Unicité pour l'équation différentielle linéaire `f' = f · a` : deux solutions de même terme
constant coïncident. (Porté de `finite_fields`, `Algebra/PowerSeries/LinearODE.lean`.) -/
private theorem eq_of_derivative_eq_mul {f g a : R⟦X⟧}
    (hf : derivative R f = f * a) (hg : derivative R g = g * a)
    (h0 : constantCoeff f = constantCoeff g) : f = g := by
  ext m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa only [coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have e1 := congrArg (coeff n) hf
      have e2 := congrArg (coeff n) hg
      rw [coeff_derivative, coeff_mul] at e1 e2
      have equ : coeff (n + 1) f * (n + 1) = coeff (n + 1) g * (n + 1) := by
        rw [e1, e2]
        refine Finset.sum_congr rfl ?_
        rintro ⟨i, j⟩ hij
        have hsum : i + j = n := by simpa using hij
        rw [ih i (by omega)]
      rw [← Nat.cast_succ, mul_comm, ← nsmul_eq_mul, mul_comm, ← nsmul_eq_mul] at equ
      exact (smul_right_inj (Nat.succ_ne_zero n)).mp equ

end PowerSeries

namespace WeilConjectures.Bridge

/-- La série génératrice des comptages : `∑_{m ≥ 0} N (m + 1) · T^m`, dérivée logarithmique
attendue de la fonction zêta. -/
private def countingSeries (N : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ (N (m + 1) : ℚ)

@[simp]
private theorem coeff_countingSeries (N : ℕ → ℕ) (m : ℕ) :
    coeff m (countingSeries N) = (N (m + 1) : ℚ) := by
  simp [countingSeries]

private theorem countingSeries_add (N₁ N₂ : ℕ → ℕ) :
    countingSeries (N₁ + N₂) = countingSeries N₁ + countingSeries N₂ := by
  ext m
  simp

/-- Caractérisation différentielle de la série zêta associée au comptage `N`. -/
private def IsZetaSeries (N : ℕ → ℕ) (Z : ℚ⟦X⟧) : Prop :=
  constantCoeff Z = 1 ∧ d⁄dX ℚ Z = countingSeries N * Z

/-- Le terme constant et l'équation différentielle déterminent la série zêta. -/
private theorem IsZetaSeries.unique {N : ℕ → ℕ} {Z W : ℚ⟦X⟧}
    (hZ : IsZetaSeries N Z) (hW : IsZetaSeries N W) : Z = W :=
  PowerSeries.eq_of_derivative_eq_mul
    (by rw [hZ.2, mul_comm]) (by rw [hW.2, mul_comm]) (hZ.1.trans hW.1.symm)

/-- Le « logarithme » `∑_{m ≥ 1} N m · T^m / m` substitué dans `exp` par la plateforme. -/
private def zetaLog (N : ℕ → ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ if m = 0 then (0 : ℚ) else (N m : ℚ) / (m : ℚ)

private theorem zetaOfCounts_eq (N : ℕ → ℕ) :
    zetaOfCounts N = (PowerSeries.exp ℚ).subst (zetaLog N) := rfl

@[simp]
private theorem constantCoeff_zetaLog (N : ℕ → ℕ) : constantCoeff (zetaLog N) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, zetaLog, coeff_mk]
  simp

private theorem hasSubst_zetaLog (N : ℕ → ℕ) : HasSubst (zetaLog N) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_zetaLog N)

private theorem derivative_zetaLog (N : ℕ → ℕ) : d⁄dX ℚ (zetaLog N) = countingSeries N := by
  ext m
  rw [coeff_derivative, zetaLog, coeff_mk, coeff_countingSeries]
  have hne : (m : ℚ) + 1 ≠ 0 := by positivity
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
  push_cast
  field_simp

private theorem constantCoeff_zetaOfCounts (N : ℕ → ℕ) : constantCoeff (zetaOfCounts N) = 1 := by
  rw [zetaOfCounts_eq, ← coeff_zero_eq_constantCoeff_apply,
    coeff_subst' (hasSubst_zetaLog N), finsum_eq_single _ 0]
  · simp
  · intro e he
    simp [he, constantCoeff_zetaLog]

private theorem derivative_zetaOfCounts (N : ℕ → ℕ) :
    d⁄dX ℚ (zetaOfCounts N) = countingSeries N * zetaOfCounts N := by
  rw [zetaOfCounts_eq, derivative_subst (hasSubst_zetaLog N), derivative_exp,
    derivative_zetaLog, mul_comm]

/-- **La série zêta de la plateforme vérifie l'équation différentielle.** -/
private theorem zetaOfCounts_isZetaSeries (N : ℕ → ℕ) : IsZetaSeries N (zetaOfCounts N) :=
  ⟨constantCoeff_zetaOfCounts N, derivative_zetaOfCounts N⟩

/-- Toute solution de l'équation différentielle est la série zêta de la plateforme. -/
private theorem IsZetaSeries.eq_zetaOfCounts {N : ℕ → ℕ} {Z : ℚ⟦X⟧} (hZ : IsZetaSeries N Z) :
    Z = zetaOfCounts N :=
  hZ.unique (zetaOfCounts_isZetaSeries N)

/-- La valeur `N 0` est ignorée : seuls les comptages en degré `m ≥ 1` comptent. -/
private theorem zetaOfCounts_congr {N N' : ℕ → ℕ} (h : ∀ m, 1 ≤ m → N m = N' m) :
    zetaOfCounts N = zetaOfCounts N' := by
  have hc : countingSeries N = countingSeries N' := by
    ext m
    simp [h (m + 1) (Nat.succ_pos m)]
  refine (zetaOfCounts_isZetaSeries N).unique ⟨constantCoeff_zetaOfCounts N', ?_⟩
  rw [hc]
  exact derivative_zetaOfCounts N'

/-- **Somme de comptages, produit de séries zêta.** -/
private theorem zetaOfCounts_add (N₁ N₂ : ℕ → ℕ) :
    zetaOfCounts (N₁ + N₂) = zetaOfCounts N₁ * zetaOfCounts N₂ := by
  refine (zetaOfCounts_isZetaSeries _).unique ⟨?_, ?_⟩
  · rw [map_mul, constantCoeff_zetaOfCounts, constantCoeff_zetaOfCounts, one_mul]
  · rw [(derivative ℚ).leibniz, smul_eq_mul, smul_eq_mul,
      derivative_zetaOfCounts, derivative_zetaOfCounts, countingSeries_add]
    ring

private theorem zetaOfCounts_zero : zetaOfCounts 0 = 1 := by
  refine ((zetaOfCounts_isZetaSeries 0).unique ⟨map_one _, ?_⟩)
  have h0 : countingSeries 0 = 0 := by
    ext m
    simp
  rw [h0, zero_mul]
  exact Derivation.map_one_eq_zero _

/-- **Version finie : comptage somme, série zêta produit.** -/
private theorem zetaOfCounts_sum {ι : Type*} (s : Finset ι) (N : ι → ℕ → ℕ) :
    zetaOfCounts (∑ i ∈ s, N i) = ∏ i ∈ s, zetaOfCounts (N i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zetaOfCounts_zero
  | insert i s hi ih => rw [Finset.sum_insert hi, zetaOfCounts_add, Finset.prod_insert hi, ih]

/-- La série géométrique `∑ a^m T^m`. -/
private def geometricSeries (a : ℚ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun m ↦ a ^ m

private theorem geometricSeries_isZetaSeries (a : ℕ) :
    IsZetaSeries (fun m ↦ a ^ m) (geometricSeries (a : ℚ)) := by
  constructor
  · rw [← coeff_zero_eq_constantCoeff_apply]
    simp [geometricSeries]
  · ext n
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [geometricSeries, coeff_mk, coeff_countingSeries, Nat.cast_pow]
    calc
      (a : ℚ) ^ (n + 1) * (n + 1) = ∑ _k ∈ Finset.range n.succ, (a : ℚ) ^ (n + 1) := by
        simp [nsmul_eq_mul, mul_comm]
      _ = ∑ k ∈ Finset.range n.succ, (a : ℚ) ^ (k + 1) * (a : ℚ) ^ (n - k) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← pow_add]
        have hk' : k < n.succ := Finset.mem_range.mp hk
        congr 1
        omega

private theorem geometricSeries_mul_one_sub (a : ℚ) :
    geometricSeries a * (1 - C a * X) = 1 := by
  have h : geometricSeries a = rescale a (PowerSeries.mk 1 : ℚ⟦X⟧) := by
    ext n
    simp [geometricSeries]
  rw [h, ← rescale_X]
  have hsub : (1 : ℚ⟦X⟧) - rescale a X = rescale a (1 - X) := by
    rw [map_sub, map_one]
  rw [hsub, ← map_mul, mk_one_mul_one_sub_eq_one, map_one]

/-- **Comptage géométrique : `exp(∑ a^m T^m / m) · (1 - aT) = 1`.** -/
private theorem zetaOfCounts_pow_mul (a : ℕ) :
    zetaOfCounts (fun m ↦ a ^ m) * (1 - C (a : ℚ) * X) = 1 := by
  rw [← (geometricSeries_isZetaSeries a).eq_zetaOfCounts, geometricSeries_mul_one_sub]

end WeilConjectures.Bridge

end

/-! ## Recopié de `Bridge/ZetaField.lean` -/

section

/-!
# Dérivée logarithmique d'un produit `∏ (1 - aT)` (partie H1)

Sur un corps `K` quelconque, la dérivée logarithmique de `∏_{a ∈ s} (1 - aT)` est
`-∑_m (∑_{a ∈ s} a^{m+1}) T^m`. Si une série `Z` vérifie `Z' = c Z` et
`Z · ∏_{b ∈ β} (1 - bT) = ∏_{a ∈ α} (1 - aT)`, alors `c = S_β - S_α`. Appliqué à la série zêta
de la plateforme envoyée dans `K` (de caractéristique nulle), cela donne les comptages :
`N_m = ∑_{b ∈ β} b^m - ∑_{a ∈ α} a^m`.
-/

open PowerSeries

namespace WeilConjectures.Bridge

section Field

variable {K : Type*} [Field K]

/-- La série des sommes de puissances `∑_m (∑_{a ∈ s} a^{m+1}) T^m`. -/
private def powerSumSeries (s : Multiset K) : K⟦X⟧ :=
  PowerSeries.mk fun m ↦ (s.map (· ^ (m + 1))).sum

@[simp]
private theorem coeff_powerSumSeries (s : Multiset K) (m : ℕ) :
    coeff m (powerSumSeries s) = (s.map (· ^ (m + 1))).sum := by
  simp [powerSumSeries]

private theorem powerSumSeries_zero : powerSumSeries (0 : Multiset K) = 0 := by
  ext
  simp

private theorem powerSumSeries_cons (a : K) (s : Multiset K) :
    powerSumSeries (a ::ₘ s) = PowerSeries.mk (fun m ↦ a ^ (m + 1)) + powerSumSeries s := by
  ext
  simp

private theorem mk_pow_succ_mul_one_sub (a : K) :
    PowerSeries.mk (fun m ↦ a ^ (m + 1)) * (1 - C a * X) = C a := by
  have h : PowerSeries.mk (fun m ↦ a ^ (m + 1)) = C a * rescale a (PowerSeries.mk 1) := by
    ext n
    simp [coeff_rescale, pow_succ, mul_comm]
  rw [h, ← rescale_X, mul_assoc]
  have hsub : (1 : K⟦X⟧) - rescale a X = rescale a (1 - X) := by
    rw [map_sub, map_one]
  rw [hsub, ← map_mul, mk_one_mul_one_sub_eq_one, map_one, mul_one]

/-- Le produit `∏_{a ∈ s} (1 - aT)`. -/
private noncomputable def oneSubProd (s : Multiset K) : K⟦X⟧ :=
  (s.map fun a ↦ (1 - C a * X : K⟦X⟧)).prod

private theorem constantCoeff_oneSubProd (s : Multiset K) : constantCoeff (oneSubProd s) = 1 := by
  rw [oneSubProd, map_multiset_prod, Multiset.map_map]
  simp

private theorem oneSubProd_ne_zero (s : Multiset K) : oneSubProd s ≠ 0 := by
  intro h
  simpa [h] using constantCoeff_oneSubProd s

private theorem derivative_oneSubProd (s : Multiset K) :
    d⁄dX K (oneSubProd s) = -(powerSumSeries s * oneSubProd s) := by
  induction s using Multiset.induction_on with
  | empty => simp [oneSubProd, powerSumSeries_zero]
  | cons a s ih =>
    simp only [oneSubProd] at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, Derivation.leibniz, ih, powerSumSeries_cons]
    have hd : d⁄dX K (1 - C a * X : K⟦X⟧) = -C a := by
      rw [map_sub, Derivation.leibniz, derivative_C, derivative_X]
      simp
    rw [hd, smul_eq_mul, smul_eq_mul]
    linear_combination (s.map fun a ↦ (1 - C a * X : K⟦X⟧)).prod * mk_pow_succ_mul_one_sub a

/-- **Dérivée logarithmique** : si `Z' = c Z` et `Z · ∏_β (1 - bT) = ∏_α (1 - aT)`, alors
`c = S_β - S_α`. -/
private theorem eq_powerSumSeries_sub {Z c : K⟦X⟧} (hZ' : d⁄dX K Z = c * Z) {α β : Multiset K}
    (h : Z * oneSubProd β = oneSubProd α) :
    c = powerSumSeries β - powerSumSeries α := by
  have hd := congrArg (d⁄dX K) h
  rw [Derivation.leibniz, derivative_oneSubProd, derivative_oneSubProd, hZ', smul_eq_mul,
    smul_eq_mul] at hd
  have hz : (c - powerSumSeries β + powerSumSeries α) * (Z * oneSubProd β) = 0 := by
    linear_combination hd + powerSumSeries α * h
  rw [h] at hz
  have := (mul_eq_zero.mp hz).resolve_right (oneSubProd_ne_zero α)
  linear_combination this

end Field

section Map

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem derivative_map (f : R →+* S) (φ : R⟦X⟧) :
    d⁄dX S (PowerSeries.map f φ) = PowerSeries.map f (d⁄dX R φ) := by
  ext n
  simp [coeff_derivative]

end Map

/-- **Comptages par les racines inverses.** Si la série zêta de la plateforme, envoyée dans un corps
`K` de caractéristique nulle, vérifie `Z · ∏_β (1 - bT) = ∏_α (1 - aT)`, alors
`N_m = ∑_{b ∈ β} b^m - ∑_{a ∈ α} a^m` pour `m ≥ 1`. -/
private theorem cast_count_eq_of_map_zetaOfCounts_mul {K : Type*} [Field K] [CharZero K] (N : ℕ → ℕ)
    {α β : Multiset K}
    (h : PowerSeries.map (algebraMap ℚ K) (zetaOfCounts N) * oneSubProd β = oneSubProd α)
    {m : ℕ} (hm : 0 < m) :
    (N m : K) = (β.map (· ^ m)).sum - (α.map (· ^ m)).sum := by
  have hZ' : d⁄dX K (PowerSeries.map (algebraMap ℚ K) (zetaOfCounts N)) =
      PowerSeries.map (algebraMap ℚ K) (countingSeries N) *
        PowerSeries.map (algebraMap ℚ K) (zetaOfCounts N) := by
    rw [derivative_map, derivative_zetaOfCounts, map_mul]
  have hc := congrArg (coeff (m - 1)) (eq_powerSumSeries_sub hZ' h)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hm.ne'
  simpa using hc

end WeilConjectures.Bridge

end

-- rh-lean (2026-11-12): the copied `cast_count_eq_of_map_zetaOfCounts_mul` (private above) at `β = {1, q}`, stated with
-- public names only.

namespace RHIntake.ZetaCount

open PowerSeries

/-- If the image in `ℂ⟦T⟧` of the zeta series `zetaOfCounts N = exp (∑_{m ≥ 1} N m T^m / m)`, times `(1 − T)(1 − q T)`,
is `∏_{a ∈ A} (1 − a T)`, then `N m = 1 + q ^ m − ∑_{a ∈ A} a ^ m` for every `m ≥ 1`. Proof path: `pencil_hodge_of_eichler`
through the Weil–Eichler door `RH.EsTower.WireStacks.eichlerCorrespondence_of_pointCountLe` — it turns the zeta identity
of `RH.P2M.WeilConjectures.weil_conjectures_curves` into the point counts `N m = 1 + ℓ^m − ∑ a^m` that
Deligne's sign lemma compares with the Brandt power sums. -/
theorem count_eq_of_map_zetaOfCounts_mul (N : ℕ → ℕ) (q : ℂ) (A : Multiset ℂ)
    (h : PowerSeries.map (algebraMap ℚ ℂ) (WeilConjectures.zetaOfCounts N) * ((1 - X) * (1 - C q * X)) =
      (A.map fun a => (1 - C a * X : ℂ⟦X⟧)).prod)
    {m : ℕ} (hm : 0 < m) :
    (N m : ℂ) = 1 + q ^ m - (A.map (· ^ m)).sum := by
  have h' : PowerSeries.map (algebraMap ℚ ℂ) (WeilConjectures.zetaOfCounts N) *
      WeilConjectures.Bridge.oneSubProd {1, q} = WeilConjectures.Bridge.oneSubProd A := by
    simpa [WeilConjectures.Bridge.oneSubProd, Multiset.insert_eq_cons] using h
  rw [WeilConjectures.Bridge.cast_count_eq_of_map_zetaOfCounts_mul N h' hm]
  simp [Multiset.insert_eq_cons]

end RHIntake.ZetaCount
