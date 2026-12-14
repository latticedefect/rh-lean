import Mathlib
import Vendor.Whole.Dec14.ShtukaMassLaw.ShtukaMassLaw
import Vendor.Whole.Dec14.ShellDoor.ShellDoor

/-!
# Mass congruence: modulo every mass prime the shtuka's matter is the photon, and this rigidity fixes the twist

Tom, 2026-12-14: "Yes, build it". Unified number theory on the shtuka: every rank `8k`, every prime, no levels.

**Matter ≡ photon** (`massPrime_dvd_cuspDet`, `massPrime_dvd_prod_gaps`, `exists_matter_congr`, `shtuka_matter_congr`,
`shtuka_siegel_matter_congr`). `RH.ShtukaMassLaw.massNum_dvd_cuspDet` puts the numerator of the mass `∑ 1/|Autᵢ|` in the
cusp determinant `Tr adj(N·I − B)` of every reciprocal integer gluing. So a prime `ℓ` of the mass numerator divides the
cusp determinant, and when the cusp operator's spectrum is integral (`χ_L = X·∏(X − μₐ)`, `μₐ ∈ ℤ`) it divides one gap
`μ = N − λ`: some matter mode `λ` of `B` is `≡ N (mod ℓ)`. On every rung `8k` of `RH.ShtukaFamily.Shtuka`, at every
prime `p`, with `N` Kneser's photon count.

* **Rank 16** (`rank16_matter_eigen`, `rank16_matter_congr`, `rank16_genus_matter_congr`, `exchange_matter_congr`): the
  one matter mode `λ = N − b − c` (eigenvector `(b, −c)`) is `≡ N (mod 691)` for every reciprocal gluing at every `p`;
  on the tree's genus `RH.GluedGenus.rank16` under `WardBalanced16`, at every prime, from the counts alone; in
  `RH.ExchangeCoupling`'s form `691 ∣ N16(p) − lam16(p, t)`.
* **Rank 24** (`niemeier_matter_congr`): with an integral cusp spectrum, each of `131, 283, 593, 617, 691, 3617, 43867`
  divides some gap.

**The trace form** (`congr_of_gap`, `trace_congr`, `genus_trace_congr`): if the matter eigenvalue has the `Δ`-block
shape `rank16Matter t p` for some integer `t` (Chenevier–Lannes give the shape with `t = τ(p)`; here `t` is any integer),
then `t ≡ 1 + p¹¹ (mod 691)` at every `p ≢ −1 (mod 691)`. At `p ≡ −1` both factors vanish mod 691 and nothing is
obtained.

**Twist rigidity** (`units_pow_twelve`, `exponent_units5040`, `eq_one_of_sub_one_mem`, `exists_prime_crt`,
`eq_one_of_prime_one_mod`, `twist_rigid`, `twist_rigid_691`, `twist_rigid_691_field`, `twist_rigid_3617`,
`twist_rigid_ladder`, `twist_rigid_int`). `(ℤ/5040)ˣ` has exponent 12, so a Dirichlet character `χ` mod 5040 takes
12th roots of unity on units. In a domain `R`, modulo any proper ideal `I ∋ ℓ` with `ℓ ∤ 12` (a prime of `ℤ[ζ₁₂]` over
691; or `I = 0` in a field `𝔽_{691^f}`), a 12th root of unity `≡ 1` is `1`: `(ζ − 1)∑ζⁱ = 0` and `∑ζⁱ ≡ 12`. If `aₚ`
and `χ(p)aₚ` are both `≡ 1 + p^m (mod I)` at the primes `p ≡ 1 (mod ℓ)` outside a finite set, then at each such `p`
both are `≡ 2`, `2` is invertible, `χ(p) ≡ 1`, so `χ(p) = 1`; Dirichlet's theorem (Mathlib's
`Nat.forall_exists_prime_gt_and_modEq`) with the Chinese remainder theorem puts such primes in every unit class mod
5040 (`5040` is prime to `ℓ`), so `χ = 1`. For integer traces in a field of characteristic 0 (`twist_rigid_int`), the
same holds with no condition on the exponent: `χ(p)^φ(N) = 1` makes `bₚ = ±aₚ`, and `−` gives `ℓ ∣ 4`.

**On `Gal(ℚ̄/ℚ)`** (`cyc_frob`, `trace_twist_galChar_frob`, `twist_rigid_galois`, `tear_breaks_mass_congruence`): at a
Frobenius element over `p ∤ 5040`, `RH.ShellDoor.cyc` is `p`, so the twist `ρ ⊗ galChar χ` has trace `χ(p)·tr ρ`. If
`ρ` and `ρ ⊗ χ` are both woven to integer traces obeying the mass congruence, `χ = 1`; the tear `ρ ⊗ χ₋₃` of
`RH.RhoDelta.tear` is never woven so when `ρ` is. Existence of a Frobenius element at each such `p` is a hypothesis.

**The join** (`mend_of_single_character`, `deligneDelta_of_single_character`, `ramanujan_of_leech`): if a `ρ` is woven
to the rank-16 genus's matter trace `t`, `t` has the `Δ`-block shape in the genus's counts, `t(p) = χ(p)τ(p)` for one
character `χ` mod 5040 (the twist ambiguity), and Ramanujan's congruence holds for `τ`, then `χ = 1`, `t = τ` off
`2, 3, 5, 7`, and `ρ` is woven over `ℚ(ζ₅₀₄₀)` and mended (`RH.RhoDelta.Mend`); with continuity, `DeligneDelta`.

**The other rungs** (`leech_twist_rigid`, `bw_twist_rigid`): the same rigidity where the tree gives the congruence: 691
from the Leech lattice (`RH.Rank24Ladder.ramanujan_of_leech_int`), 3617 and the weight-16 form `E₄Δ` from Barnes–Wall
(`RH.Rank24Ladder.eisenstein3617_of_bw_int`); the weights 18, 20, 22 (`43867`, `283·617`, `131·593`) through
`twist_rigid_ladder`, with their Eisenstein congruences as hypotheses.

Cited, not proved: Kneser's gluings and their reciprocity (hypotheses); the `Δ`-block shape of the rank-16 matter
(Chenevier–Lannes; a hypothesis, `hshape`); Ramanujan's congruence for the record's `RH.Rank16Holonomy.tau` (a
hypothesis; the tree has it for `RH.LeechLock.tau` from the Leech lattice's integrality, and no theorem equates the two
`τ`); the existence of Frobenius elements; that `Θ_Λ`, `Θ_BW` count vectors.
-/

set_option autoImplicit false

namespace RH.MassCongruence

open Finset Matrix Polynomial
open RH.ShtukaMassLaw
open RH.ShtukaFamily (photonPoly photonCount Shtuka)
open RH.Rank24Ladder (bracket rank16Matter niemeier photonPoly_16_sub_rank16Matter)

/-! ## 1. Matter is the photon modulo every mass prime -/

section Matter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A mass prime divides the cusp determinant**: for a reciprocal integer gluing, any divisor `ℓ` of the mass
numerator divides `Tr adj(N·I − B)`. On the shtuka route it is `massNum_dvd_cuspDet` read one prime at a time. -/
theorem massPrime_dvd_cuspDet (aut : ι → ℕ) (haut : ∀ i, 0 < aut i) (B : Matrix ι ι ℤ) (N : ℤ)
    (hrow : ∀ i, ∑ j, B i j = N) (hrec : ∀ i j, B i j * aut j = B j i * aut i) {ℓ : ℤ}
    (hℓ : ℓ ∣ (∑ i, (1 : ℚ) / aut i).num) : ℓ ∣ cuspDet N B :=
  hℓ.trans (massNum_dvd_cuspDet aut haut B N hrow hrec)

/-- **A mass prime divides the product of the cusp gaps** when the cusp operator's spectrum is integral:
`χ_L = X·∏(X − μₐ)` with `μₐ ∈ ℤ`. -/
theorem massPrime_dvd_prod_gaps [Nonempty ι] (aut : ι → ℕ) (haut : ∀ i, 0 < aut i) (B : Matrix ι ι ℤ) (N : ℤ)
    (hrow : ∀ i, ∑ j, B i j = N) (hrec : ∀ i j, B i j * aut j = B j i * aut i) (s : Multiset ℤ)
    (hs : (cuspOp N B).charpoly = X * (s.map fun μ => X - C μ).prod) {ℓ : ℤ}
    (hℓ : ℓ ∣ (∑ i, (1 : ℚ) / aut i).num) : ℓ ∣ s.prod := by
  have h := massPrime_dvd_cuspDet aut haut B N hrow hrec hℓ
  rwa [cuspDet, trace_adjugate_eq_prod _ _ hs] at h

/-- **Matter ≡ photon modulo a mass prime.** With an integral cusp spectrum `s`, a prime `ℓ` of the mass numerator
divides one gap `μ ∈ s`, so the matter eigenvalue `N − μ` of `B` (`mulVec_eq_iff`) is `≡ N (mod ℓ)`. -/
theorem exists_matter_congr [Nonempty ι] (aut : ι → ℕ) (haut : ∀ i, 0 < aut i) (B : Matrix ι ι ℤ) (N : ℤ)
    (hrow : ∀ i, ∑ j, B i j = N) (hrec : ∀ i j, B i j * aut j = B j i * aut i) (s : Multiset ℤ)
    (hs : (cuspOp N B).charpoly = X * (s.map fun μ => X - C μ).prod) {ℓ : ℤ} (hℓ : Prime ℓ)
    (hdvd : ℓ ∣ (∑ i, (1 : ℚ) / aut i).num) : ∃ μ ∈ s, N - μ ≡ N [ZMOD ℓ] := by
  obtain ⟨μ, hμ, hd⟩ := hℓ.exists_mem_multiset_dvd (massPrime_dvd_prod_gaps aut haut B N hrow hrec s hs hdvd)
  exact ⟨μ, hμ, Int.modEq_iff_dvd.2 (by rwa [sub_sub_cancel])⟩

/-- **Every rung `8k`, every prime `p`**: on the shtuka of rank `8k`, a reciprocal `p`-neighbour gluing with an
integral cusp spectrum has, for every prime `ℓ` of the mass numerator, a matter mode `≡` the photon count
`photonCount (8k) p` modulo `ℓ`. -/
theorem shtuka_matter_congr {k : ℕ} (S : Shtuka k) {p : ℕ} (hp : p.Prime) (hbal : S.G.BalancedAt p)
    (s : Multiset ℤ)
    (hs : (cuspOp (photonCount (8 * k) p : ℤ) (nbrZ S.G p)).charpoly = X * (s.map fun μ => X - C μ).prod)
    {ℓ : ℤ} (hℓ : Prime ℓ) (hdvd : ℓ ∣ S.G.mass.num) :
    ∃ μ ∈ s, (photonCount (8 * k) p : ℤ) - μ ≡ photonCount (8 * k) p [ZMOD ℓ] := by
  have := S.nonempty
  have h := hdvd.trans (shtuka_mass_law S hp hbal)
  rw [cuspDet, trace_adjugate_eq_prod _ _ hs] at h
  obtain ⟨μ, hμ, hd⟩ := hℓ.exists_mem_multiset_dvd h
  exact ⟨μ, hμ, Int.modEq_iff_dvd.2 (by rwa [sub_sub_cancel])⟩

/-- **With Siegel's mass formula** (the hypothesis `mass = siegelMass (8k)`): every prime of the numerator of Siegel's
mass, a product of Bernoulli numerators, puts a matter mode `≡` the photon count at every prime `p`. -/
theorem shtuka_siegel_matter_congr {k : ℕ} (S : Shtuka k) {p : ℕ} (hp : p.Prime) (hbal : S.G.BalancedAt p)
    (hsiegel : S.G.mass = RH.GluedGenus.siegelMass (8 * k)) (s : Multiset ℤ)
    (hs : (cuspOp (photonCount (8 * k) p : ℤ) (nbrZ S.G p)).charpoly = X * (s.map fun μ => X - C μ).prod)
    {ℓ : ℤ} (hℓ : Prime ℓ) (hdvd : ℓ ∣ (RH.GluedGenus.siegelMass (8 * k)).num) :
    ∃ μ ∈ s, (photonCount (8 * k) p : ℤ) - μ ≡ photonCount (8 * k) p [ZMOD ℓ] :=
  shtuka_matter_congr S hp hbal s hs hℓ (hsiegel ▸ hdvd)

end Matter

section Rank16

/-- The rank-16 matter mode: for row sums `N`, `(b, −c)` is an eigenvector of `B` with eigenvalue `N − b − c`. -/
theorem rank16_matter_eigen (B : Matrix (Fin 2) (Fin 2) ℤ) (N : ℤ) (hrow : ∀ i, ∑ j, B i j = N) :
    B *ᵥ ![B 0 1, -B 1 0] = (N - (B 0 1 + B 1 0)) • ![B 0 1, -B 1 0] := by
  have h0 := hrow 0
  have h1 := hrow 1
  simp only [Fin.sum_univ_two] at h0 h1
  ext i
  fin_cases i
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (B 0 1) * h0
  · simp [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (-B 1 0) * h1

/-- **Rank 16, every prime: matter ≡ photon mod 691.** For every reciprocal integer gluing of `E₈ ⊕ E₈` and `D₁₆⁺`,
the matter eigenvalue `N − (b + c)` is `≡ N (mod 691)`. -/
theorem rank16_matter_congr (B : Matrix (Fin 2) (Fin 2) ℤ) (N : ℤ) (hrow : ∀ i, ∑ j, B i j = N)
    (hrec : B 0 1 * aut16 1 = B 1 0 * aut16 0) : N - (B 0 1 + B 1 0) ≡ N [ZMOD 691] :=
  Int.modEq_iff_dvd.2 (by rw [sub_sub_cancel]; exact rank16_mass_law B N hrow hrec)

/-- **The genus's own matter eigenvalue, from the counts.** On `RH.GluedGenus.rank16` with ward and reciprocity at
every prime (`WardBalanced16`), at every prime `p` the matter eigenvalue `d16Neighbours p − (b + c)` of the counts is
`≡ d16Neighbours p (mod 691)`. -/
theorem rank16_genus_matter_congr (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : RH.GluedGenus.WardBalanced16 nbrOdd)
    {p : ℕ} (hp : p.Prime) :
    (RH.GluedGenus.d16Neighbours p : ℤ) -
        ((RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 : ℕ) ≡
      RH.GluedGenus.d16Neighbours p [ZMOD 691] := by
  have h := rank16_genus_law nbrOdd p _ (hW p hp).1 (hW p hp).2
  refine Int.modEq_iff_dvd.2 ?_
  rw [sub_sub_cancel]
  exact_mod_cast h

/-- **In `RH.ExchangeCoupling`'s form**: if the gluing has row sums `N₁₆(p)` and matter eigenvalue the `Δ`-block shape
with trace `t`, then `N16 p − lam16 p t` is a multiple of 691. -/
theorem exchange_matter_congr (B : Matrix (Fin 2) (Fin 2) ℤ) (p t : ℤ) (hrow : ∀ i, ∑ j, B i j = photonPoly 16 p)
    (hrec : B 0 1 * aut16 1 = B 1 0 * aut16 0)
    (hmatter : photonPoly 16 p - (B 0 1 + B 1 0) = rank16Matter t p) :
    ∃ k : ℤ, RH.ExchangeCoupling.N16 p - RH.ExchangeCoupling.lam16 p t = 691 * k := by
  obtain ⟨k, hk⟩ := rank16_mass_law B _ hrow hrec
  have hgap : B 0 1 + B 1 0 = bracket 4 p * (1 + p ^ 11 - t) := by
    rw [← photonPoly_16_sub_rank16Matter, ← hmatter]
    ring
  have h : (1 + p + p ^ 2 + p ^ 3) * (1 + p ^ 11 - t) = 691 * k := by
    rw [← hk, hgap, bracket_four]
    ring
  refine ⟨k, ?_⟩
  rw [N16_sub_lam16]
  exact_mod_cast h

end Rank16

section Rank24

/-- **Rank 24: each prime of the Niemeier mass in a gap.** For a reciprocal integer gluing of the 24 classes with an
integral cusp spectrum `s`, each of `131, 283, 593, 617, 691, 3617, 43867` divides some gap, so some matter mode is
`≡ N` modulo it. -/
theorem niemeier_matter_congr (B : Matrix (Fin niemeier.length) (Fin niemeier.length) ℤ) (N : ℤ)
    (hrow : ∀ i, ∑ j, B i j = N) (hrec : ∀ i j, B i j * niemeierAut j = B j i * niemeierAut i) (s : Multiset ℤ)
    (hs : (cuspOp N B).charpoly = X * (s.map fun μ => X - C μ).prod) :
    ∀ ℓ ∈ ({131, 283, 593, 617, 691, 3617, 43867} : Finset ℤ), ∃ μ ∈ s, N - μ ≡ N [ZMOD ℓ] := by
  have : Nonempty (Fin niemeier.length) := ⟨⟨0, by decide⟩⟩
  have hg := (niemeier_mass_law B N hrow hrec).1
  rw [cuspDet, trace_adjugate_eq_prod _ _ hs] at hg
  intro ℓ hℓ
  have hprime : Prime ℓ ∧ ℓ ∣ (1027637932586061520960267 : ℤ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hℓ
    rcases hℓ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨Int.prime_iff_natAbs_prime.2 (by norm_num), by norm_num⟩
  obtain ⟨μ, hμ, hd⟩ := hprime.1.exists_mem_multiset_dvd (hprime.2.trans hg)
  exact ⟨μ, hμ, Int.modEq_iff_dvd.2 (by rwa [sub_sub_cancel])⟩

end Rank24

/-! ## 2. The trace form -/

section TraceForm

/-- **A gap divisible by 691 gives the trace congruence.** If `691 ∣ g = [4]_p (1 + p¹¹ − t)` and `p ≢ −1 (mod 691)`,
then `t ≡ 1 + p¹¹ (mod 691)` (`691 ∤ 1 + p²`, `not_dvd_one_add_sq`). -/
theorem congr_of_gap {p t g : ℤ} (hg : (691 : ℤ) ∣ g) (hgap : g = bracket 4 p * (1 + p ^ 11 - t))
    (hp : ¬ p ≡ -1 [ZMOD 691]) : t ≡ 1 + p ^ 11 [ZMOD 691] := by
  have hp' : ¬ (691 : ℤ) ∣ 1 + p := by
    intro h
    apply hp
    refine Int.modEq_iff_dvd.2 ?_
    rw [show -1 - p = -(1 + p) by ring]
    exact h.neg_right
  have hpr : Prime (691 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)
  rw [hgap, bracket_four] at hg
  refine Int.modEq_iff_dvd.2 ?_
  rcases hpr.dvd_or_dvd hg with h1 | h1
  · rcases hpr.dvd_or_dvd h1 with h2 | h2
    · exact absurd h2 hp'
    · exact absurd h2 (not_dvd_one_add_sq p)
  · exact h1

/-- **The trace form.** If a reciprocal integer gluing of the rank-16 classes has row sums `N₁₆(p)` and its matter
eigenvalue has the `Δ`-block shape `rank16Matter t p`, then `t ≡ 1 + p¹¹ (mod 691)` for every `p ≢ −1 (mod 691)`. With
`t = τ(p)` (Chenevier–Lannes) it is Ramanujan's congruence; the congruence itself needs only the shape. -/
theorem trace_congr (B : Matrix (Fin 2) (Fin 2) ℤ) (p t : ℤ) (hrow : ∀ i, ∑ j, B i j = photonPoly 16 p)
    (hrec : B 0 1 * aut16 1 = B 1 0 * aut16 0) (hmatter : photonPoly 16 p - (B 0 1 + B 1 0) = rank16Matter t p)
    (hp : ¬ p ≡ -1 [ZMOD 691]) : t ≡ 1 + p ^ 11 [ZMOD 691] :=
  congr_of_gap (rank16_mass_law B _ hrow hrec)
    (by rw [← photonPoly_16_sub_rank16Matter, ← hmatter]; ring) hp

theorem d16Neighbours_eq_photonPoly (p : ℕ) : (RH.GluedGenus.d16Neighbours p : ℤ) = photonPoly 16 (p : ℤ) := by
  rw [RH.ShtukaFamily.photonPoly_natCast]
  rfl

/-- **The trace form on the tree's genus.** Under `WardBalanced16`, if at `p` the genus's matter eigenvalue from the
counts has the `Δ`-block shape with trace `t`, then `t ≡ 1 + p¹¹ (mod 691)` for `p ≢ −1 (mod 691)`. -/
theorem genus_trace_congr (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ) (hW : RH.GluedGenus.WardBalanced16 nbrOdd) {p : ℕ}
    (hp : p.Prime) (t : ℤ)
    (hshape : (RH.GluedGenus.d16Neighbours p : ℤ) -
        ((RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 : ℕ) =
      rank16Matter t (p : ℤ))
    (hp1 : ¬ (p : ℤ) ≡ -1 [ZMOD 691]) : t ≡ 1 + (p : ℤ) ^ 11 [ZMOD 691] := by
  have h := rank16_genus_law nbrOdd p _ (hW p hp).1 (hW p hp).2
  refine congr_of_gap (g := (((RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 +
    (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 : ℕ) : ℤ)) (by exact_mod_cast h) ?_ hp1
  rw [← photonPoly_16_sub_rank16Matter, ← hshape, d16Neighbours_eq_photonPoly]
  ring

end TraceForm

/-! ## 3. Twist rigidity -/

section Twelve

theorem pow_twelve_mod_blocks : ∀ i < 70, ∀ j < 72, Nat.Coprime (72 * i + j) 5040 → (72 * i + j) ^ 12 % 5040 = 1 := by
  decide +kernel

theorem pow_twelve_mod (n : ℕ) (hn : n < 5040) (hc : Nat.Coprime n 5040) : n ^ 12 % 5040 = 1 := by
  have h := pow_twelve_mod_blocks (n / 72) (by omega) (n % 72) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at h
  exact h hc

/-- **`(ℤ/5040)ˣ` has exponent dividing 12**: `u¹² = 1` for every unit. -/
theorem units_pow_twelve (u : (ZMod 5040)ˣ) : u ^ 12 = 1 := by
  have h := pow_twelve_mod _ (ZMod.val_lt (u : ZMod 5040)) (ZMod.val_coe_unit_coprime u)
  ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, ← ZMod.natCast_zmod_val (u : ZMod 5040), ← Nat.cast_pow,
    ← ZMod.natCast_mod, h, Nat.cast_one]

theorem eleven_pow_ne : ∀ m < 12, 0 < m → (11 : ZMod 5040) ^ m ≠ 1 := by
  decide +kernel

/-- **`(ℤ/5040)ˣ` has exponent exactly 12**: the unit 11 has order 12. -/
theorem exponent_units5040 : Monoid.exponent (ZMod 5040)ˣ = 12 := by
  apply Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one units_pow_twelve)
  let u : (ZMod 5040)ˣ := ZMod.unitOfCoprime 11 (by norm_num)
  have hu : orderOf u = 12 := by
    rw [orderOf_eq_iff (by norm_num)]
    refine ⟨units_pow_twelve u, fun m hm hm0 h => eleven_pow_ne m hm hm0 ?_⟩
    have := congrArg (fun v : (ZMod 5040)ˣ => (v : ZMod 5040)) h
    simpa [u] using this
  exact hu ▸ Monoid.order_dvd_exponent u

/-- A Dirichlet character's value at an integer prime to the modulus is a root of unity of every exponent of the units. -/
theorem pow_eq_one_of_coprime {R : Type*} [CommMonoidWithZero R] {N e : ℕ} (hexp : ∀ u : (ZMod N)ˣ, u ^ e = 1)
    (χ : DirichletCharacter R N) {p : ℕ} (hp : p.Coprime N) : χ p ^ e = 1 := by
  rw [← ZMod.coe_unitOfCoprime p hp, ← map_pow, ← Units.val_pow_eq_pow_val, hexp, Units.val_one, map_one]

/-- **The values of a character mod 5040 are 12th roots of unity** on the units. -/
theorem dirichlet_pow_twelve {R : Type*} [CommMonoidWithZero R] (χ : DirichletCharacter R 5040) {p : ℕ}
    (hp : p.Coprime 5040) : χ p ^ 12 = 1 :=
  pow_eq_one_of_coprime units_pow_twelve χ hp

end Twelve

section Rigidity

/-- **Roots of unity stay distinct modulo `I`.** In a domain, if `ζᵉ = 1`, `ζ ≡ 1 (mod I)` and `e ∉ I`, then `ζ = 1`:
otherwise `∑_{i<e} ζⁱ = 0`, while it is `≡ e`. -/
theorem eq_one_of_sub_one_mem {R : Type*} [CommRing R] [IsDomain R] {I : Ideal R} {e : ℕ} (he : (e : R) ∉ I)
    {ζ : R} (hζ : ζ ^ e = 1) (h1 : ζ - 1 ∈ I) : ζ = 1 := by
  by_contra hne
  have hsum : ∑ i ∈ range e, ζ ^ i = 0 := by
    have h := mul_geom_sum ζ e
    rw [hζ, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hne)
  apply he
  have hmem : ∑ i ∈ range e, (ζ ^ i - 1) ∈ I := I.sum_mem fun i _ => by
    have := sub_dvd_pow_sub_pow ζ 1 i
    rw [one_pow] at this
    exact I.mem_of_dvd this h1
  have he' : (e : R) = -∑ i ∈ range e, (ζ ^ i - 1) := by
    rw [sum_sub_distrib, hsum]
    simp
  rw [he']
  exact I.neg_mem hmem

/-- **Primes in every class, `≡ 1 (mod ℓ)`, outside any finite set** (Dirichlet with the Chinese remainder theorem): for
`a` prime to `N` and `N` prime to `ℓ`, there is a prime `p ∉ S` with `p ≡ a (mod N)` and `p ≡ 1 (mod ℓ)`. -/
theorem exists_prime_crt {N ℓ : ℕ} (hN : N ≠ 0) (hℓ : ℓ.Prime) (hcop : N.Coprime ℓ) {a : ℕ} (ha : a.Coprime N)
    (S : Finset ℕ) : ∃ p, p.Prime ∧ p ∉ S ∧ p ≡ a [MOD N] ∧ p ≡ 1 [MOD ℓ] := by
  let c := Nat.chineseRemainder hcop a 1
  have hc1 : (c : ℕ) ≡ a [MOD N] := c.2.1
  have hc2 : (c : ℕ) ≡ 1 [MOD ℓ] := c.2.2
  have hcN : Nat.Coprime c N := by
    unfold Nat.Coprime
    rw [hc1.gcd_eq]
    exact ha
  have hcℓ : Nat.Coprime c ℓ := by
    unfold Nat.Coprime
    rw [hc2.gcd_eq]
    exact Nat.gcd_one_left ℓ
  obtain ⟨p, hpS, hp, hpc⟩ := Nat.forall_exists_prime_gt_and_modEq (S.sup id) (q := N * ℓ) (a := c)
    (mul_ne_zero hN hℓ.ne_zero) (Nat.Coprime.mul_right hcN hcℓ)
  refine ⟨p, hp, fun hmem => ?_, (hpc.of_mul_right ℓ).trans hc1, (hpc.of_mul_left N).trans hc2⟩
  have : p ≤ S.sup id := Finset.le_sup (f := id) hmem
  omega

/-- **A character trivial at the primes `≡ 1 (mod ℓ)` outside a finite set is trivial.** On the proof path: the
pointwise rigidity is needed only at those primes, and Dirichlet's theorem spreads it to every unit class. -/
theorem eq_one_of_prime_one_mod {R : Type*} [CommMonoidWithZero R] {N ℓ : ℕ} [NeZero N] (hℓ : ℓ.Prime)
    (hcop : N.Coprime ℓ) (χ : DirichletCharacter R N) (S : Finset ℕ)
    (h : ∀ p, p.Prime → p ∉ S → ¬ p ∣ N → p ≡ 1 [MOD ℓ] → χ p = 1) : χ = 1 := by
  refine MulChar.ext fun u => ?_
  rw [MulChar.one_apply_coe]
  obtain ⟨p, hp, hS, hpN, hp1⟩ :=
    exists_prime_crt (NeZero.ne N) hℓ hcop (ZMod.val_coe_unit_coprime u) S
  have hpu : (p : ZMod N) = u := by
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hpN, ZMod.natCast_zmod_val]
  have hndvd : ¬ p ∣ N := by
    intro hd
    have hcop' : Nat.Coprime p N := by
      unfold Nat.Coprime
      rw [hpN.gcd_eq]
      exact ZMod.val_coe_unit_coprime u
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop' hd)
  rw [← hpu]
  exact h p hp hS hndvd hp1

/-- **Twist rigidity.** `R` a domain, `I` a proper ideal containing the odd prime `ℓ` (a prime of `ℤ[ζ₁₂]` over 691,
say), `N` prime to `ℓ`, the units mod `N` of exponent dividing `e` with `ℓ ∤ e`. If `aₚ` and `χ(p)·aₚ` are both
`≡ 1 + p^m (mod I)` at every prime `p ∤ N`, `p ≡ 1 (mod ℓ)`, outside a finite set, then `χ = 1`. On the proof path: of
the twists of a trace by characters mod `N`, at most one obeys the mass congruence. -/
theorem twist_rigid {R : Type*} [CommRing R] [IsDomain R] (I : Ideal R) {N ℓ m e : ℕ} [NeZero N]
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hcop : N.Coprime ℓ) (hI : I ≠ ⊤) (hℓI : (ℓ : R) ∈ I)
    (hexp : ∀ u : (ZMod N)ˣ, u ^ e = 1) (hℓe : ¬ ℓ ∣ e)
    (χ : DirichletCharacter R N) (a : ℕ → R) (S : Finset ℕ)
    (ha : ∀ p, p.Prime → p ∉ S → ¬ p ∣ N → p ≡ 1 [MOD ℓ] → a p - (1 + (p : R) ^ m) ∈ I)
    (hχa : ∀ p, p.Prime → p ∉ S → ¬ p ∣ N → p ≡ 1 [MOD ℓ] → χ p * a p - (1 + (p : R) ^ m) ∈ I) :
    χ = 1 := by
  have he : (e : R) ∉ I := by
    intro hmem
    obtain ⟨x, y, hxy⟩ : IsCoprime (e : ℤ) (ℓ : ℤ) :=
      Nat.isCoprime_iff_coprime.2 (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hℓ).2 hℓe))
    apply hI
    rw [Ideal.eq_top_iff_one]
    have h1 : (x : R) * e + (y : R) * ℓ = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → R) hxy
    rw [← h1]
    exact I.add_mem (I.mul_mem_left _ hmem) (I.mul_mem_left _ hℓI)
  have hodd : ℓ % 2 = 1 := hℓ.eq_two_or_odd.resolve_left hℓ2
  have hhalf : ∀ x : R, 2 * x ∈ I → x ∈ I := by
    intro x hx
    have hc : (2 : R) * (((ℓ + 1) / 2 : ℕ) : R) = ℓ + 1 := by
      have h2 : 2 * ((ℓ + 1) / 2) = ℓ + 1 := by omega
      have h3 : ((2 * ((ℓ + 1) / 2) : ℕ) : R) = ((ℓ + 1 : ℕ) : R) := by rw [h2]
      push_cast at h3
      exact h3
    have hx' : x = (((ℓ + 1) / 2 : ℕ) : R) * (2 * x) - (ℓ : R) * x := by
      linear_combination (-x) * hc
    rw [hx']
    exact I.sub_mem (I.mul_mem_left _ hx) (I.mul_mem_right _ hℓI)
  refine eq_one_of_prime_one_mod hℓ hcop χ S fun p hp hS hpN hp1 => ?_
  have hp1I : (p : R) - 1 ∈ I := by
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hp.one_le).1 hp1.symm
    have h : (p : R) - 1 = ((p - 1 : ℕ) : R) := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
    rw [h, hk, Nat.cast_mul]
    exact I.mul_mem_right _ hℓI
  have hpm : (p : R) ^ m - 1 ∈ I := by
    have := sub_dvd_pow_sub_pow (p : R) 1 m
    rw [one_pow] at this
    exact I.mem_of_dvd this hp1I
  have ha2 : a p - 2 ∈ I := by
    have h : a p - 2 = (a p - (1 + (p : R) ^ m)) + ((p : R) ^ m - 1) := by ring
    rw [h]
    exact I.add_mem (ha p hp hS hpN hp1) hpm
  have hχa2 : χ p * a p - 2 ∈ I := by
    have h : χ p * a p - 2 = (χ p * a p - (1 + (p : R) ^ m)) + ((p : R) ^ m - 1) := by ring
    rw [h]
    exact I.add_mem (hχa p hp hS hpN hp1) hpm
  have h2 : 2 * (χ p - 1) ∈ I := by
    have h : 2 * (χ p - 1) = χ p * -(a p - 2) + (χ p * a p - 2) := by ring
    rw [h]
    exact I.add_mem (I.mul_mem_left _ (I.neg_mem ha2)) hχa2
  exact eq_one_of_sub_one_mem he (pow_eq_one_of_coprime hexp χ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN))
    (hhalf _ h2)

/-- **Twist rigidity at 691** (weight 12, `Δ`). For a Dirichlet character mod 5040 with values in a domain `R` and a
proper ideal `𝔭 ∋ 691` (a prime of `ℤ[ζ₁₂]` over 691): if `aₚ` and `χ(p)aₚ` are both `≡ 1 + p¹¹ (mod 𝔭)` at the primes
`p ≡ 1 (mod 691)`, `p ∤ 5040`, outside a finite set, then `χ = 1`. -/
theorem twist_rigid_691 {R : Type*} [CommRing R] [IsDomain R] (𝔭 : Ideal R) (h𝔭 : 𝔭 ≠ ⊤) (h691 : (691 : R) ∈ 𝔭)
    (χ : DirichletCharacter R 5040) (a : ℕ → R) (S : Finset ℕ)
    (ha : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 691] → a p - (1 + (p : R) ^ 11) ∈ 𝔭)
    (hχa : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 691] → χ p * a p - (1 + (p : R) ^ 11) ∈ 𝔭) :
    χ = 1 :=
  twist_rigid 𝔭 (by norm_num) (by norm_num) (by norm_num) h𝔭 (by exact_mod_cast h691) units_pow_twelve
    (by norm_num) χ a S ha hχa

/-- **In a field of characteristic 691** (`𝔽_{691^f}`, where `μ₁₂` embeds): if `aₚ = 1 + p¹¹` and
`χ(p)aₚ = 1 + p¹¹` at the primes `p ≡ 1 (mod 691)`, `p ∤ 5040`, outside a finite set, then `χ = 1`. -/
theorem twist_rigid_691_field {F : Type*} [Field F] [CharP F 691] (χ : DirichletCharacter F 5040) (a : ℕ → F)
    (S : Finset ℕ)
    (ha : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 691] → a p = 1 + (p : F) ^ 11)
    (hχa : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 691] → χ p * a p = 1 + (p : F) ^ 11) : χ = 1 :=
  twist_rigid_691 ⊥ bot_ne_top (by rw [Ideal.mem_bot]; exact_mod_cast CharP.cast_eq_zero F 691) χ a S
    (fun p hp hS hpN hp1 => by rw [Ideal.mem_bot, sub_eq_zero]; exact ha p hp hS hpN hp1)
    (fun p hp hS hpN hp1 => by rw [Ideal.mem_bot, sub_eq_zero]; exact hχa p hp hS hpN hp1)

/-- **Twist rigidity at 3617** (weight 16, `E₄Δ`): the same with `1 + p¹⁵` modulo a proper ideal containing 3617. -/
theorem twist_rigid_3617 {R : Type*} [CommRing R] [IsDomain R] (𝔭 : Ideal R) (h𝔭 : 𝔭 ≠ ⊤)
    (h3617 : (3617 : R) ∈ 𝔭) (χ : DirichletCharacter R 5040) (a : ℕ → R) (S : Finset ℕ)
    (ha : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 3617] → a p - (1 + (p : R) ^ 15) ∈ 𝔭)
    (hχa : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 3617] → χ p * a p - (1 + (p : R) ^ 15) ∈ 𝔭) :
    χ = 1 :=
  twist_rigid 𝔭 (by norm_num) (by norm_num) (by norm_num) h𝔭 (by exact_mod_cast h3617) units_pow_twelve
    (by norm_num) χ a S ha hχa

/-- The primes of the ζ ladder's breaks below 24 with their weights `w` (the congruence is `1 + p^{w−1}`): 691 at 12,
3617 at 16, 43867 at 18, 283 and 617 at 20, 131 and 593 at 22. Together they are the primes of the rank-24 mass. -/
def ladderPrimes : List (ℕ × ℕ) := [(691, 12), (3617, 16), (43867, 18), (283, 20), (617, 20), (131, 22), (593, 22)]

theorem ladderPrimes_spec : ∀ q ∈ ladderPrimes, q.1.Prime ∧ q.1 ≠ 2 ∧ Nat.Coprime 5040 q.1 ∧ ¬ q.1 ∣ 12 := by
  intro q hq
  simp only [ladderPrimes, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- **Twist rigidity on every break of the ladder below 24**: for each `(ℓ, w)` in `ladderPrimes`, if `aₚ` and
`χ(p)aₚ` are both `≡ 1 + p^{w−1}` modulo a proper ideal containing `ℓ`, at the primes `p ≡ 1 (mod ℓ)`, `p ∤ 5040`,
outside a finite set, then `χ = 1`. -/
theorem twist_rigid_ladder {R : Type*} [CommRing R] [IsDomain R] {q : ℕ × ℕ} (hq : q ∈ ladderPrimes)
    (𝔭 : Ideal R) (h𝔭 : 𝔭 ≠ ⊤) (hℓ𝔭 : (q.1 : R) ∈ 𝔭) (χ : DirichletCharacter R 5040) (a : ℕ → R) (S : Finset ℕ)
    (ha : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD q.1] → a p - (1 + (p : R) ^ (q.2 - 1)) ∈ 𝔭)
    (hχa : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD q.1] →
      χ p * a p - (1 + (p : R) ^ (q.2 - 1)) ∈ 𝔭) : χ = 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := ladderPrimes_spec q hq
  exact twist_rigid 𝔭 h1 h2 h3 h𝔭 hℓ𝔭 units_pow_twelve h4 χ a S ha hχa

theorem two_sub_dvd {ℓ m p : ℕ} {x : ℤ} (hp1 : p ≡ 1 [MOD ℓ]) (hx : (ℓ : ℤ) ∣ 1 + (p : ℤ) ^ m - x) :
    (ℓ : ℤ) ∣ 2 - x := by
  have h1 : (ℓ : ℤ) ∣ (p : ℤ) - 1 := by
    have := (Nat.modEq_iff_dvd.1 hp1.symm)
    simpa using this
  have h2 : (ℓ : ℤ) ∣ (p : ℤ) ^ m - 1 := by
    have := sub_dvd_pow_sub_pow (p : ℤ) 1 m
    rw [one_pow] at this
    exact h1.trans this
  have h : 2 - x = (1 + (p : ℤ) ^ m - x) - ((p : ℤ) ^ m - 1) := by ring
  rw [h]
  exact dvd_sub hx h2

theorem not_int_dvd_two {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : ¬ (ℓ : ℤ) ∣ 2 := by
  intro h
  have h' : ℓ ∣ 2 := by exact_mod_cast h
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 h')

theorem not_int_dvd_four {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) : ¬ (ℓ : ℤ) ∣ 4 := by
  intro h
  have h' : ℓ ∣ 2 ^ 2 := by exact_mod_cast h
  exact hℓ2 ((Nat.prime_dvd_prime_iff_eq hℓ Nat.prime_two).1 (hℓ.dvd_of_dvd_pow h'))

/-- **Twist rigidity for integer traces, in characteristic 0.** `K` a domain of characteristic 0, `χ` a Dirichlet
character mod `N` with values in `K`, `a`, `b` integer traces with `b(p) = χ(p)·a(p)` in `K`, both
`≡ 1 + p^m (mod ℓ)` at the primes `p ≡ 1 (mod ℓ)`, `p ∤ N`, outside a finite set, `ℓ` an odd prime prime to `N`. Then
`χ = 1`: `χ(p)^φ(N) = 1` makes `b(p) = ±a(p)`, the sign `−` gives `ℓ ∣ 4`, and `a(p) ≡ 2` is nonzero. On the proof
path it is the rigidity in `ℚ̄_ℓ`, where the traces of the genus are integers. -/
theorem twist_rigid_int {K : Type*} [CommRing K] [IsDomain K] [CharZero K] {N ℓ m : ℕ} [NeZero N]
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hcop : N.Coprime ℓ) (χ : DirichletCharacter K N) (a b : ℕ → ℤ)
    (S : Finset ℕ)
    (ha : ∀ p, p.Prime → p ∉ S → ¬ p ∣ N → p ≡ 1 [MOD ℓ] → (ℓ : ℤ) ∣ 1 + (p : ℤ) ^ m - a p)
    (hb : ∀ p, p.Prime → p ∉ S → ¬ p ∣ N → p ≡ 1 [MOD ℓ] → (ℓ : ℤ) ∣ 1 + (p : ℤ) ^ m - b p)
    (htw : ∀ p, p.Prime → p ∉ S → ¬ p ∣ N → p ≡ 1 [MOD ℓ] → (b p : K) = χ p * a p) : χ = 1 := by
  refine eq_one_of_prime_one_mod hℓ hcop χ S fun p hp hS hpN hp1 => ?_
  have ha2 := two_sub_dvd hp1 (ha p hp hS hpN hp1)
  have hb2 := two_sub_dvd hp1 (hb p hp hS hpN hp1)
  have htwp := htw p hp hS hpN hp1
  have hφ : 0 < N.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne N))
  have hpow : χ p ^ N.totient = 1 :=
    pow_eq_one_of_coprime (fun u => ZMod.pow_totient u) χ ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  have hbz : b p ^ N.totient = a p ^ N.totient := by
    have h : (b p : K) ^ N.totient = (a p : K) ^ N.totient := by rw [htwp, mul_pow, hpow, one_mul]
    exact_mod_cast h
  have habs : (b p).natAbs = (a p).natAbs := by
    have h := congrArg Int.natAbs hbz
    rw [Int.natAbs_pow, Int.natAbs_pow] at h
    exact Nat.pow_left_injective hφ.ne' h
  have hba : b p = a p := by
    rcases Int.natAbs_eq_natAbs_iff.1 habs with h | h
    · exact h
    · exfalso
      apply not_int_dvd_four hℓ hℓ2
      have h4 : (4 : ℤ) = (2 - a p) + (2 - b p) := by rw [h]; ring
      rw [h4]
      exact dvd_add ha2 hb2
  have ha0 : (a p : K) ≠ 0 := by
    rw [Int.cast_ne_zero]
    intro h0
    rw [h0, sub_zero] at ha2
    exact not_int_dvd_two hℓ hℓ2 ha2
  rw [hba] at htwp
  exact (mul_eq_right₀ ha0).1 htwp.symm

end Rigidity

/-! ## 4. On `Gal(ℚ̄/ℚ)`: the twist, the tear, and the join to `Mend` -/

section Galois

open RH.GluedGenus (IsFrobeniusAt)
open RH.RhoDelta (WovenAt WovenAt5040 Mend twist twist_apply signChar)
open RH.ShellDoor (cyc galChar galChar_apply zeta zeta_spec)

/-- A prime outside `{2, 3, 5, 7}` does not divide `5040 = 2⁴·3²·5·7`. -/
theorem prime_not_dvd_5040 {p : ℕ} (hp : p.Prime) (h : p ∉ ({2, 3, 5, 7} : Finset ℕ)) : ¬ p ∣ 5040 := by
  intro hd
  rw [show (5040 : ℕ) = 2 ^ 4 * 3 ^ 2 * 5 * 7 by norm_num] at hd
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
  · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
    · rcases (Nat.Prime.dvd_mul hp).1 hd with hd | hd
      · exact h.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow hd))
      · exact h.2.1 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow hd))
    · exact h.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hd)
  · exact h.2.2.2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 hd)

/-- **`cyc` at a Frobenius element is `p`**: a Frobenius element at `p ∤ 5040` acts on the 5040th roots of unity by
`ζ ↦ ζᵖ` (`RH.GluedGenus.frob_rootOfUnity`), so `RH.ShellDoor.cyc σ = p` in `ℤ/5040`. -/
theorem cyc_frob {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime) (hσ : IsFrobeniusAt σ p)
    (hpN : ¬ p ∣ 5040) : ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040) = p := by
  have h1 := RH.ShellDoor.cyc_spec σ zeta_spec.pow_eq_one
  have h2 := RH.GluedGenus.frob_rootOfUnity hp hσ hpN zeta_spec.pow_eq_one
  rw [h1] at h2
  have hfin : IsOfFinOrder zeta := isOfFinOrder_iff_pow_eq_one.2 ⟨5040, by norm_num, zeta_spec.pow_eq_one⟩
  have h3 := hfin.pow_inj_mod.1 h2
  rw [← zeta_spec.eq_orderOf] at h3
  rw [← ZMod.natCast_zmod_val ((cyc σ : (ZMod 5040)ˣ) : ZMod 5040)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h3

/-- **The twist's trace at Frobenius**: `tr (ρ ⊗ galChar χ)(σ) = χ(p) · tr ρ(σ)` at a Frobenius element over
`p ∤ 5040`. On the proof path: the twist ambiguity of `RH.RhoDelta.tear` is `aₚ ↦ χ(p)aₚ` on traces. -/
theorem trace_twist_galChar_frob {n ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) {σ : Field.absoluteGaloisGroup ℚ} {p : ℕ} (hp : p.Prime)
    (hσ : IsFrobeniusAt σ p) (hpN : ¬ p ∣ 5040) :
    Matrix.trace ((twist ρ (galChar χ) σ : Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ)) :
      Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) = χ p * Matrix.trace (ρ σ : Matrix (Fin n) (Fin n) (PadicAlgCl ℓ)) := by
  rw [twist_apply, Matrix.trace_smul, galChar_apply, cyc_frob hp hσ hpN, smul_eq_mul]

/-- **Twist rigidity on `Gal(ℚ̄/ℚ)`.** If `ρ` is woven to integer traces `a` and its twist `ρ ⊗ galChar χ` by a
Dirichlet character mod 5040 is woven to integer traces `b`, both obeying `ℓ ∣ 1 + p^m − ·` at the primes
`p ≡ 1 (mod ℓ)` outside `S` (`ℓ` an odd prime, prime to 5040), and Frobenius elements exist at the primes outside `S`
(cited), then `χ = 1`. On the proof path: the companion of `RH.ShellDoor.twist_eq_of_shells`; there inertia at
2, 3, 5, 7 pins the twist, here the mass congruence at the unramified primes does. -/
theorem twist_rigid_galois {n ℓ' : ℕ} [Fact ℓ'.Prime] {ℓ m : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hcop : Nat.Coprime 5040 ℓ)
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ'))
    (χ : DirichletCharacter (PadicAlgCl ℓ') 5040) (a b : ℕ → ℤ) (S : Finset ℕ)
    (hfrob : ∀ p, p.Prime → p ∉ S → ∃ σ, IsFrobeniusAt σ p)
    (hρ : ∀ p, p.Prime → p ∉ S → WovenAt ρ (fun q => (a q : ℚ)) p)
    (hχρ : ∀ p, p.Prime → p ∉ S → WovenAt (twist ρ (galChar χ)) (fun q => (b q : ℚ)) p)
    (ha : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD ℓ] → (ℓ : ℤ) ∣ 1 + (p : ℤ) ^ m - a p)
    (hb : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD ℓ] → (ℓ : ℤ) ∣ 1 + (p : ℤ) ^ m - b p) : χ = 1 := by
  refine twist_rigid_int hℓ hℓ2 hcop χ a b S (fun p hp hS _ hp1 => ha p hp hS hp1)
    (fun p hp hS _ hp1 => hb p hp hS hp1) fun p hp hS hpN _ => ?_
  obtain ⟨σ, hσ⟩ := hfrob p hp hS
  have h1 := hρ p hp hS σ hσ
  have h2 := hχρ p hp hS σ hσ
  rw [trace_twist_galChar_frob ρ χ hp hσ hpN, h1] at h2
  simp only [eq_ratCast, Rat.cast_intCast] at h2
  exact h2.symm

/-- **The tear breaks the mass congruence.** If `ρ` is woven to integer traces `a` obeying `ℓ ∣ 1 + p^m − a(p)` at the
primes `p ≡ 1 (mod ℓ)` outside `S` (`ℓ` a prime other than 2, 3) and Frobenius elements exist there (cited), then the
tear `ρ ⊗ χ₋₃` of `RH.RhoDelta.tear` is not woven to integer traces obeying the same congruence. On the proof path: the
two representations that every field containing `ζ₅₀₄₀` sees as one are told apart by the mass law, as
`RH.ShellDoor.tear_ramified_at_three` tells them apart at the shell 3. -/
theorem tear_breaks_mass_congruence {n ℓ' : ℕ} [Fact ℓ'.Prime] {ℓ m : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓ3 : ℓ ≠ 3) (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin n) (PadicAlgCl ℓ'))
    (a b : ℕ → ℤ) (S : Finset ℕ)
    (hfrob : ∀ p, p.Prime → p ∉ S → ∃ σ, IsFrobeniusAt σ p)
    (hρ : ∀ p, p.Prime → p ∉ S → WovenAt ρ (fun q => (a q : ℚ)) p)
    (ha : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD ℓ] → (ℓ : ℤ) ∣ 1 + (p : ℤ) ^ m - a p)
    (hb : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD ℓ] → (ℓ : ℤ) ∣ 1 + (p : ℤ) ^ m - b p) :
    ¬ ∀ p, p.Prime → p ∉ S → WovenAt (twist ρ (signChar ℓ' (D := 3) three_pos)) (fun q => (b q : ℚ)) p := by
  intro htear
  obtain ⟨p, hp, hS, hp3, hp1⟩ := exists_prime_crt (N := 3) (by norm_num) hℓ
    ((Nat.coprime_primes Nat.prime_three hℓ).2 (Ne.symm hℓ3)) (a := 2) (by norm_num) S
  obtain ⟨σ, hσ⟩ := hfrob p hp hS
  have hp3' : p % 3 = 2 := hp3
  have h := RH.RhoDelta.trace_twist_frob ρ hp hp3' hσ
  rw [htear p hp hS σ hσ, hρ p hp hS σ hσ] at h
  simp only [eq_ratCast, Rat.cast_intCast] at h
  have hz : b p = -a p := by exact_mod_cast h
  apply not_int_dvd_four hℓ hℓ2
  have h4 : (4 : ℤ) = (2 - a p) + (2 - b p) := by rw [hz]; ring
  rw [h4]
  exact dvd_add (two_sub_dvd hp1 (ha p hp hS hp1)) (two_sub_dvd hp1 (hb p hp hS hp1))

theorem not_neg_one_of_one {p : ℕ} (h : p ≡ 1 [MOD 691]) : ¬ (p : ℤ) ≡ -1 [ZMOD 691] := by
  intro h'
  have h1 : ((p : ℤ) : ZMod 691) = ((-1 : ℤ) : ZMod 691) := (ZMod.intCast_eq_intCast_iff _ _ _).2 h'
  have h2 : (p : ZMod 691) = ((1 : ℕ) : ZMod 691) := (ZMod.natCast_eq_natCast_iff _ _ _).2 h
  rw [Int.cast_natCast, h2] at h1
  revert h1
  decide

/-- **The join to the open node.** Let `ρ` be woven to the rank-16 genus's matter trace `t` at the primes outside `S`,
with `t(p)` the trace of the `Δ`-block shape of the genus's matter eigenvalue from the counts (`hshape`, under
`WardBalanced16`). Suppose the twist ambiguity is one character: `t(p) = χ(p)τ(p)` in `ℚ̄_ℓ` for a Dirichlet character
`χ` mod 5040 (`htwist`), and Ramanujan's congruence holds for `τ` (`hram`, cited). Then `χ = 1`, `t = τ` at the primes
`p ∤ 5040` outside `S`, and `ρ` is woven over `ℚ(ζ₅₀₄₀)` and mended outside `S ∪ {2, 3, 5, 7}`. On the proof path: it
reduces `RH.RhoDelta.Mend` to a `ρ` woven to the genus's own matter trace plus the statement that the trace is `τ` up
to a single character; the mass law then fixes the character. -/
theorem mend_of_single_character {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) (t : ℕ → ℤ) (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ)
    (hW : RH.GluedGenus.WardBalanced16 nbrOdd)
    (hshape : ∀ p, p.Prime → p ∉ S → (RH.GluedGenus.d16Neighbours p : ℤ) -
        ((RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 : ℕ) =
      rank16Matter (t p) (p : ℤ))
    (hwov : ∀ p, p.Prime → p ∉ S → WovenAt ρ (fun q => (t q : ℚ)) p)
    (htwist : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 →
      (t p : PadicAlgCl ℓ) = χ p * (RH.Rank16Holonomy.tau p : PadicAlgCl ℓ))
    (hram : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD 691] → (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - RH.Rank16Holonomy.tau p) :
    χ = 1 ∧ (∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → t p = RH.Rank16Holonomy.tau p) ∧
      WovenAt5040 ρ (S ∪ {2, 3, 5, 7}) ∧ Mend ρ (S ∪ {2, 3, 5, 7}) := by
  have hχ : χ = 1 := by
    refine twist_rigid_int (N := 5040) (ℓ := 691) (m := 11) (by norm_num) (by norm_num) (by norm_num) χ
      (fun q => RH.Rank16Holonomy.tau q) t S (fun p hp hS _ hp1 => by exact_mod_cast hram p hp hS hp1)
      (fun p hp hS _ hp1 => ?_) (fun p hp hS hpN _ => htwist p hp hS hpN)
    have h := genus_trace_congr nbrOdd hW hp (t p) (hshape p hp hS) (not_neg_one_of_one hp1)
    exact_mod_cast h.dvd
  have htp : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → t p = RH.Rank16Holonomy.tau p := by
    intro p hp hS hpN
    have h := htwist p hp hS hpN
    rw [hχ, MulChar.one_apply ((ZMod.isUnit_iff_coprime p 5040).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)),
      one_mul] at h
    exact_mod_cast h
  have hwτ : ∀ p, p.Prime → p ∉ S ∪ {2, 3, 5, 7} → WovenAt ρ (fun q => (RH.Rank16Holonomy.tau q : ℚ)) p := by
    intro p hp hS σ hσ
    rw [Finset.mem_union, not_or] at hS
    rw [hwov p hp hS.1 σ hσ]
    show algebraMap ℚ (PadicAlgCl ℓ) (t p : ℚ) = algebraMap ℚ (PadicAlgCl ℓ) (RH.Rank16Holonomy.tau p : ℚ)
    rw [htp p hp hS.1 (prime_not_dvd_5040 hp hS.2)]
  exact ⟨hχ, htp, fun p hp hS _ => hwτ p hp hS, fun p hp hS _ => hwτ p hp hS⟩

/-- **`DeligneDelta` from a single character.** With `ρ` continuous, the join gives Deligne's `ρ_Δ`
(`RH.RhoDelta.deligneDelta_iff_mend`). -/
theorem deligneDelta_of_single_character {ℓ : ℕ} [Fact ℓ.Prime]
    (ρ : Field.absoluteGaloisGroup ℚ →* Matrix.GeneralLinearGroup (Fin 2) (PadicAlgCl ℓ)) (S : Finset ℕ)
    (hc : Continuous (fun σ => (ρ σ : Matrix (Fin 2) (Fin 2) (PadicAlgCl ℓ))))
    (χ : DirichletCharacter (PadicAlgCl ℓ) 5040) (t : ℕ → ℤ) (nbrOdd : ℕ → Fin 2 → Fin 2 → ℕ)
    (hW : RH.GluedGenus.WardBalanced16 nbrOdd)
    (hshape : ∀ p, p.Prime → p ∉ S → (RH.GluedGenus.d16Neighbours p : ℤ) -
        ((RH.GluedGenus.rank16 nbrOdd).nbr p 0 1 + (RH.GluedGenus.rank16 nbrOdd).nbr p 1 0 : ℕ) =
      rank16Matter (t p) (p : ℤ))
    (hwov : ∀ p, p.Prime → p ∉ S → WovenAt ρ (fun q => (t q : ℚ)) p)
    (htwist : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 →
      (t p : PadicAlgCl ℓ) = χ p * (RH.Rank16Holonomy.tau p : PadicAlgCl ℓ))
    (hram : ∀ p, p.Prime → p ∉ S → p ≡ 1 [MOD 691] → (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - RH.Rank16Holonomy.tau p) :
    RH.Rank16Holonomy.DeligneDelta ℓ := by
  obtain ⟨-, -, hw, hm⟩ := mend_of_single_character ρ S χ t nbrOdd hW hshape hwov htwist hram
  exact (RH.RhoDelta.deligneDelta_iff_mend ℓ).2 ⟨ρ, S ∪ {2, 3, 5, 7}, hc, hw, hm⟩

end Galois

/-! ## 5. The other rungs: where the tree gives the congruence -/

section Rungs

open UpperHalfPlane ModularForm
open RH.LeechLock (ThetaLeech ThetaBW f16)

/-- **Ramanujan's congruence for the record's `τ`, from the Leech lattice**: if `r_Λ(p)` is an integer and the two
`τ`'s of the record agree at `p`, then `691 ∣ 1 + p¹¹ − τ(p)` (`RH.Rank24Ladder.ramanujan_of_leech_int`). On the proof
path it is where the hypothesis `hram` of `mend_of_single_character` can come from. -/
theorem ramanujan_of_leech {p : ℕ} (hp : p.Prime) {r : ℤ} (hr : (qExpansion 1 ThetaLeech).coeff p = r)
    (hτ : RH.LeechLock.tau p = (RH.Rank16Holonomy.tau p : ℂ)) :
    (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - RH.Rank16Holonomy.tau p :=
  RH.Rank24Ladder.ramanujan_of_leech_int hp hr hτ

/-- **Weight 12 through the Leech lattice.** If `Θ_Λ` has integer coefficients at the primes (it counts vectors;
cited), `a` are the integer values of `τ(p)`, and `b(p) = χ(p)a(p)` for integer `b` with `691 ∣ 1 + p¹¹ − b(p)` at the
primes `p ≡ 1 (mod 691)` outside `S`, then `χ = 1`. -/
theorem leech_twist_rigid {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (χ : DirichletCharacter K 5040)
    (a b : ℕ → ℤ) (S : Finset ℕ)
    (hleech : ∀ p, p.Prime → ∃ r : ℤ, (qExpansion 1 ThetaLeech).coeff p = r)
    (ha : ∀ p, p.Prime → RH.LeechLock.tau p = a p)
    (hb : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 691] → (691 : ℤ) ∣ 1 + (p : ℤ) ^ 11 - b p)
    (htw : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 691] → (b p : K) = χ p * a p) : χ = 1 :=
  twist_rigid_int (N := 5040) (ℓ := 691) (m := 11) (by norm_num) (by norm_num) (by norm_num) χ a b S
    (fun p hp _ _ _ => by
      obtain ⟨r, hr⟩ := hleech p hp
      exact_mod_cast RH.Rank24Ladder.ramanujan_of_leech_int hp hr (ha p hp))
    (fun p hp hS hpN hp1 => by exact_mod_cast hb p hp hS hpN hp1) htw

/-- **Weight 16 and 3617 through Barnes–Wall.** If `Θ_BW` has integer coefficients at the primes (it counts vectors;
cited), `a` are the integer values of the `q`-coefficients of `E₄Δ` at the primes, and `b(p) = χ(p)a(p)` for integer
`b` with `3617 ∣ 1 + p¹⁵ − b(p)` at the primes `p ≡ 1 (mod 3617)` outside `S`, then `χ = 1`
(`RH.Rank24Ladder.eisenstein3617_of_bw_int`). -/
theorem bw_twist_rigid {K : Type*} [CommRing K] [IsDomain K] [CharZero K] (χ : DirichletCharacter K 5040)
    (a b : ℕ → ℤ) (S : Finset ℕ)
    (hbw : ∀ p, p.Prime → ∃ r : ℤ, (qExpansion 1 ThetaBW).coeff p = r)
    (ha : ∀ p, p.Prime → (qExpansion 1 f16).coeff p = a p)
    (hb : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 3617] → (3617 : ℤ) ∣ 1 + (p : ℤ) ^ 15 - b p)
    (htw : ∀ p, p.Prime → p ∉ S → ¬ p ∣ 5040 → p ≡ 1 [MOD 3617] → (b p : K) = χ p * a p) : χ = 1 :=
  twist_rigid_int (N := 5040) (ℓ := 3617) (m := 15) (by norm_num) (by norm_num) (by norm_num) χ a b S
    (fun p hp _ _ _ => by
      obtain ⟨r, hr⟩ := hbw p hp
      exact_mod_cast RH.Rank24Ladder.eisenstein3617_of_bw_int hp hr (ha p hp))
    (fun p hp hS hpN hp1 => by exact_mod_cast hb p hp hS hpN hp1) htw

end Rungs

end RH.MassCongruence
