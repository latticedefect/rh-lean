import OAI.Bridge.BrandtProbe.LevelFull
import OAI.Bridge.BrandtProbe.Dual
import OAI.Bridge.BrandtProbe.ForwardZeros

/-!
# Work package O2.3, O5.5: a Brandt row is a strip level; the Brandt forward levels decide `L(η)` (statements fixed)

A `RowFamily` with a `DualRow` at a prime level, for a nonprincipal target `η`, gives at its principal row a
`CMStrip.StripLevel η`: the spectral level data (`exists_level_full`), Deuring's window (`RowFamily.window`), the dual
with its window vanishing and growth bound (`DualRow`), and the Fricke identity. Then `CMStrip.strip_tendsto` and the
Hurwitz statements of `ForwardZeros.lean` apply: over a family of Brandt levels with `q_k → ∞` and
`N_k /(√q_k log q_k) → ∞`, `L(η)` is zero-free on `Re s > θ` iff the forward Brandt levels are eventually zero-free on
compacts of `Re s > θ`. That is the chain's open input stated on the thesis's own object.

Items (LIVE_PROOF §7.10):
* `normFiberCoeff_zero`: the window identity at `n = 0` is `0 = 0` (`idealCoeff_zero`).
* O2.3 `exists_stripLevel_principal`.
* O5.5 `brandt_rows_zeroFree_iff`.
-/

namespace OAI

noncomputable section
open scoped BigOperators
open Complex Matrix Filter Topology

namespace Bridge.BrandtProbe
open Bridge.BrandtTower Bridge.CMStrip SevenEighths SevenEighths.HeckeFamily

/-- The norm-fiber coefficient at `0` vanishes: the only ideal of norm `0` is `⊥`, and `idealCoeff χ 0 = 0`. -/
theorem normFiberCoeff_zero (χ : Character) :
    ShortDraftHeckeBridge.normFiberCoeff (idealCoeff χ) 0 = 0 := by
  classical
  unfold ShortDraftHeckeBridge.normFiberCoeff
  apply Finset.sum_eq_zero
  intro I hI
  have hI' : Ideal.absNorm I = 0 := by
    simpa using hI
  have : I = ⊥ := Ideal.absNorm_eq_zero_iff.mp hI'
  subst this
  exact idealCoeff_zero χ

variable {p : ℕ} {B : BrandtTower p} {η : Character}

/-- **O2.3** The principal row of a row family for a nonprincipal target is a `CMStrip.StripLevel η`, with the row's
coefficients at every index and the row's dual. -/
theorem exists_stripLevel_principal (F : RowFamily B η) (Dl : DualRow F) (hH : 0 < B.H)
    (hη : η.residue ≠ 1) (hmass : F.cuspMass F.principal = 6) (hc : F.c = 6) (hN : 0 < F.N) :
    ∃ L : StripLevel η, L.c = 6 ∧ L.N = F.N ∧ L.q = Dl.q ∧ L.D = Dl.D F.principal ∧
      ∀ n, L.coeff n = F.coeff F.principal n := by
  classical
  have hηc : (F.rowChar F.principal).residue ≠ 1 := by rw [F.principal_char]; exact hη
  have hP : B.ip (photon B.H) (F.rowVec F.principal) = 0 := F.photon_free _ hηc
  have hcusp : B.cusp (F.rowVec F.principal) = F.rowVec F.principal := by
    simp [BrandtTower.cusp, BrandtTower.photonCoeff, hP]
  have hmass' : (B.ip (F.rowVec F.principal) (F.rowVec F.principal)).re = 6 := by
    have h := hmass
    unfold RowFamily.cuspMass RowFamily.cuspRow at h
    rwa [hcusp] at h
  obtain ⟨L₀, h0, hL⟩ := B.exists_level_full hH (F.rowVec F.principal) hP hmass'
  have hcoef : ∀ n, L₀.coeff n = F.coeff F.principal n := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [h0]
      have h := F.window F.principal 0 hN
      rw [F.principal_char, normFiberCoeff_zero] at h
      simp only [RowFamily.coeff]
      rw [h, mul_zero]
    · rw [hL n hn]
      rfl
  have hwin : ∀ n, n < F.N → L₀.coeff n = (6 : ℂ) * ShortDraftHeckeBridge.normFiberCoeff (idealCoeff η) n := by
    intro n hn
    rw [hcoef n]
    have h := F.window F.principal n hn
    rw [F.principal_char, hc] at h
    exact h
  have e : L₀.coeff = fun n => B.ip (F.rowVec F.principal) (B.T n *ᵥ F.rowVec F.principal) := funext hcoef
  refine ⟨{ toLevelOf := { toLevel := L₀, c := 6, c_ne := by norm_num, N := F.N, cm_window := hwin },
            D := Dl.D F.principal, q := Dl.q, q_pos := Dl.q_pos,
            dual_window := Dl.dual_window _, dual_bound := Dl.dual_bound _, fricke := ?_ },
          rfl, rfl, rfl, rfl, hcoef⟩
  intro y hy
  have h := Dl.fricke F.principal y hy
  show theta L₀.coeff Dl.q (1 / y) = -((y : ℂ) ^ 2) * theta (Dl.D F.principal) Dl.q y
  rw [e]
  exact h

/-- **O5.5** Over a family of Brandt levels (one row family and dual per level, `q_k → ∞`,
`N_k/(√q_k log q_k) → ∞`), `L(η)` is zero-free on `Re s > θ` iff the forward Brandt levels are eventually zero-free on
every compact of `Re s > θ`; the levels are the strip levels of O2.3, with the rows' coefficients. -/
theorem brandt_rows_zeroFree_iff (hη : η.residue ≠ 1) {pk : ℕ → ℕ} (Bk : ∀ k, BrandtTower (pk k))
    (Fk : ∀ k, RowFamily (Bk k) η) (Dk : ∀ k, DualRow (Fk k)) (hH : ∀ k, 0 < (Bk k).H)
    (hmass : ∀ k, (Fk k).cuspMass (Fk k).principal = 6) (hc : ∀ k, (Fk k).c = 6) (hN : ∀ k, 0 < (Fk k).N)
    (hq : Tendsto (fun k => (Dk k).q) atTop atTop)
    (hNlog : Tendsto (fun k => ((Fk k).N : ℝ) / (Real.sqrt (Dk k).q * Real.log (Dk k).q)) atTop atTop)
    {θ : ℝ} (hθ : 1 / 2 ≤ θ) :
    ∃ levels : ℕ → StripLevel η,
      (∀ k, (levels k).c = 6 ∧ (levels k).N = (Fk k).N ∧ (levels k).q = (Dk k).q ∧
        ∀ n, (levels k).coeff n = (Fk k).coeff (Fk k).principal n) ∧
      ((∀ s : ℂ, θ < s.re → LFunction η s ≠ 0) ↔
        ∀ K ⊆ {s : ℂ | θ < s.re}, IsCompact K → ∀ᶠ k in atTop, ∀ z ∈ K, (levels k).F z ≠ 0) := by
  classical
  have hex := fun k => exists_stripLevel_principal (Fk k) (Dk k) (hH k) hη (hmass k) (hc k) (hN k)
  choose levels hlev using hex
  refine ⟨levels, fun k => ⟨(hlev k).1, (hlev k).2.1, (hlev k).2.2.1, (hlev k).2.2.2.2⟩, ?_⟩
  have hc' : ∀ k, (levels k).c = 6 := fun k => (hlev k).1
  have hq' : Tendsto (fun k => (levels k).q) atTop atTop := by
    simpa only [fun k => (hlev k).2.2.1] using hq
  have hNlog' : Tendsto (fun k => ((levels k).N : ℝ) / (Real.sqrt (levels k).q * Real.log (levels k).q))
      atTop atTop := by
    simpa only [fun k => (hlev k).2.2.1, fun k => (hlev k).2.1] using hNlog
  exact CMStrip.strip_zeroFree_iff_at hη levels hc' hq' hNlog' hθ

end Bridge.BrandtProbe

end

end OAI

#print axioms OAI.Bridge.BrandtProbe.normFiberCoeff_zero
#print axioms OAI.Bridge.BrandtProbe.exists_stripLevel_principal
#print axioms OAI.Bridge.BrandtProbe.brandt_rows_zeroFree_iff
