import RHClose.HadamardGeneral
import RHClose.WaveDoor
import RHClose.StripApproxAlgebra

/-!
# RHClose.HadamardStripGeneral — zeros in a strip give the strip class (Laguerre–Pólya bridge)

For `E : GrowthEntire` real on the real axis (`F(s̄) = conj F(s)`) with every zero in `|Im| ≤ Δ`,
`StripApprox Δ E.F`: `F` is a locally uniform limit of real polynomials with roots in the strip.

The argument is `RHClose/XiStripApprox.lean` §1–§3 without the change of variable `s = ½ + iz` (not needed: `F` is already in the
strip's coordinate) and without the functional equation (not needed: each partial product is itself in the class, and the
class is closed under locally uniform limits, `StripApproxAlgebra.stripApprox_of_tendstoLocallyUniformly`). The `n`-th partial
Hadamard product over the zeros with `‖u‖ ≤ n` is `κ_n · e^{σ_n s} · P_n(s)` with `κ_n` and `σ_n` real (conjugation symmetry of
the zeros and multiplicities) and `P_n` a real polynomial whose roots are those zeros.

Stands on `RHClose.HadamardGeneral` (the factorization), `RHClose/XiStripApprox.lean` (the conjugation lemmas, transcribed with
`ξ ↦ E.F`), `RHClose.StripApproxAlgebra` (`stripApprox_mul`, `stripApprox_const`, `stripApprox_exp_linear`, `stripApprox_of_poly`,
`stripApprox_mono`, `stripApprox_of_tendstoLocallyUniformly`).
-/

namespace RHClose.HadamardStripGeneral

open Complex Filter Topology Polynomial RHClose.HadamardGeneral RHClose.WaveDoor RHClose.StripApproxAlgebra

noncomputable section

variable {E : GrowthEntire}

/-! ## §1 Conjugation symmetry -/

private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasDerivAt (fun w => (starRingEnd ℂ) (f ((starRingEnd ℂ) w))) ((starRingEnd ℂ) f')
      ((starRingEnd ℂ) z) := by
  rw [hasDerivAt_iff_tendsto_slope] at h ⊢
  have htendsto : Tendsto (fun w : ℂ => (starRingEnd ℂ) w) (𝓝[≠] ((starRingEnd ℂ) z)) (𝓝[≠] z) := by
    have hcont : Continuous (starRingEnd ℂ) := Complex.continuous_conj
    have h1 : ContinuousAt (starRingEnd ℂ) ((starRingEnd ℂ) z) := hcont.continuousAt
    have h2 := h1.tendsto
    rw [Complex.conj_conj] at h2
    apply Tendsto.inf h2
    rw [tendsto_principal_principal]
    intro w hw
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw ⊢
    intro hc
    apply hw
    have := congrArg (starRingEnd ℂ) hc
    simpa using this
  have hcomp : Tendsto ((starRingEnd ℂ) ∘ slope f z ∘ (starRingEnd ℂ))
      (𝓝[≠] ((starRingEnd ℂ) z)) (𝓝 ((starRingEnd ℂ) f')) :=
    (Complex.continuous_conj.continuousAt (x := f')).tendsto.comp (h.comp htendsto)
  apply hcomp.congr'
  filter_upwards [self_mem_nhdsWithin] with w hw
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
  have hne1 : w - (starRingEnd ℂ) z ≠ 0 := by
    intro hc
    apply hw
    linear_combination hc
  simp only [Function.comp_apply, slope_def_field]
  rw [map_div₀]
  have hconjden : (starRingEnd ℂ) ((starRingEnd ℂ) w - z) = w - (starRingEnd ℂ) z := by
    simp
  rw [hconjden, map_sub, Complex.conj_conj]

private theorem analyticAt_conj_comp_conj {A : ℂ → ℂ} {z₀ : ℂ} (hA : AnalyticAt ℂ A z₀) :
    AnalyticAt ℂ (fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t))) ((starRingEnd ℂ) z₀) := by
  have hevA : ∀ᶠ y in nhds z₀, DifferentiableAt ℂ A y :=
    hA.eventually_analyticAt.mono (fun y hy => hy.differentiableAt)
  rw [Metric.eventually_nhds_iff] at hevA
  obtain ⟨ε, hεpos, hballA⟩ := hevA
  have hballB : DifferentiableOn ℂ (fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t)))
      (Metric.ball ((starRingEnd ℂ) z₀) ε) := by
    intro t ht
    apply DifferentiableAt.differentiableWithinAt
    have hdA : DifferentiableAt ℂ A ((starRingEnd ℂ) t) := by
      apply hballA
      rw [Metric.mem_ball] at ht
      rw [dist_eq_norm] at ht ⊢
      have heq : (starRingEnd ℂ) t - z₀ = (starRingEnd ℂ) (t - (starRingEnd ℂ) z₀) := by simp
      rw [heq, Complex.norm_conj]
      exact ht
    have hres := (hasDerivAt_conj_comp_conj hdA.hasDerivAt).differentiableAt
    rwa [Complex.conj_conj] at hres
  exact (hballB.analyticOnNhd Metric.isOpen_ball) _ (Metric.mem_ball_self hεpos)

section Real

variable (hreal : ∀ s : ℂ, E.F ((starRingEnd ℂ) s) = (starRingEnd ℂ) (E.F s))
include hreal

theorem F_reflect (t : ℂ) : E.F t = (starRingEnd ℂ) (E.F ((starRingEnd ℂ) t)) := by
  have h := hreal ((starRingEnd ℂ) t)
  rwa [Complex.conj_conj] at h

theorem F_zero_conj {u : ℂ} (h : E.F u = 0) : E.F ((starRingEnd ℂ) u) = 0 := by
  rw [hreal, h, map_zero]

theorem divisor_conj (u₀ : XiZeros E) :
    xiDivisor E ((starRingEnd ℂ) u₀.val) = xiDivisor E u₀.val := by
  obtain ⟨A, hAan, hA0, hev⟩ := xi_locally_eq_pow_smul (E := E) u₀
  set m : ℕ := (xiDivisor E u₀.val).toNat with hmdef
  set B : ℂ → ℂ := fun t => (starRingEnd ℂ) (A ((starRingEnd ℂ) t)) with hBdef
  have hBan : AnalyticAt ℂ B ((starRingEnd ℂ) u₀.val) := analyticAt_conj_comp_conj hAan
  have hB0 : B ((starRingEnd ℂ) u₀.val) ≠ 0 := by
    rw [hBdef]
    simp only [Complex.conj_conj]
    intro hc
    exact hA0 ((starRingEnd ℂ).injective (by simpa using hc))
  have htendsto : Tendsto (fun t : ℂ => (starRingEnd ℂ) t) (nhds ((starRingEnd ℂ) u₀.val))
      (nhds u₀.val) := by
    have := (Complex.continuous_conj.continuousAt (x := (starRingEnd ℂ) u₀.val)).tendsto
    simpa using this
  have hpull := htendsto.eventually hev
  have heqxi : ∀ᶠ t in nhds ((starRingEnd ℂ) u₀.val),
      E.F t = (t - (starRingEnd ℂ) u₀.val) ^ m • B t := by
    filter_upwards [hpull] with t ht
    have hr := F_reflect hreal t
    rw [ht] at hr
    rw [hr]
    simp only [smul_eq_mul, map_mul, map_pow]
    rw [hBdef]
    congr 2
    simp
  have hordereq : analyticOrderAt E.F ((starRingEnd ℂ) u₀.val) = (m : ℕ∞) :=
    (E.differentiable.analyticAt _).analyticOrderAt_eq_natCast.mpr ⟨B, hBan, hB0, heqxi⟩
  have hmeroU : MeromorphicOn E.F (Set.univ : Set ℂ) :=
    fun w _ => (E.differentiable.analyticAt w).meromorphicAt
  have hdiv2 : xiDivisor E ((starRingEnd ℂ) u₀.val) = (m : ℤ) := by
    rw [xiDivisor, MeromorphicOn.divisor_apply hmeroU (Set.mem_univ _),
      (E.differentiable.analyticAt _).meromorphicOrderAt_eq, hordereq]
    rfl
  have hZnn : (0 : ℤ) ≤ xiDivisor E u₀.val := by exact_mod_cast xiDivisor_nonneg (E := E) u₀.val
  have hdiv1 : xiDivisor E u₀.val = (m : ℤ) := by rw [hmdef]; exact (Int.toNat_of_nonneg hZnn).symm
  rw [hdiv2, hdiv1]

/-- Conjugation as a self-map of the zeros. -/
def conjZeroMap (u : XiZeros E) : XiZeros E :=
  ⟨(starRingEnd ℂ) u.val, F_zero_conj hreal u.property⟩

theorem conjZeroMap_involutive : Function.Involutive (conjZeroMap hreal) := by
  intro u
  apply Subtype.ext
  show (starRingEnd ℂ) ((starRingEnd ℂ) u.val) = u.val
  simp

def conjZeroEquiv : XiZeros E ≃ XiZeros E :=
  Function.Involutive.toPerm (conjZeroMap hreal) (conjZeroMap_involutive hreal)

theorem factor_conj (u : XiZeros E) (s : ℂ) :
    xiFactor E (conjZeroEquiv hreal u) ((starRingEnd ℂ) s) = (starRingEnd ℂ) (xiFactor E u s) := by
  have hval : (conjZeroEquiv hreal u).val = (starRingEnd ℂ) u.val := rfl
  unfold xiFactor
  rw [hval, divisor_conj hreal u, map_pow, map_mul, map_sub, map_one, map_div₀, ← Complex.exp_conj,
    map_div₀]

theorem product_conj (s : ℂ) :
    xiProduct E ((starRingEnd ℂ) s) = (starRingEnd ℂ) (xiProduct E s) := by
  have hmul : Multipliable (fun u : XiZeros E => xiFactor E u s) := xiFactor_multipliable (E := E) s
  have hprodconj : HasProd (fun u : XiZeros E => (starRingEnd ℂ) (xiFactor E u s))
      ((starRingEnd ℂ) (xiProduct E s)) :=
    hmul.hasProd.map (starRingEnd ℂ) Complex.continuous_conj
  have hreindex : HasProd (fun u : XiZeros E => xiFactor E (conjZeroEquiv hreal u) ((starRingEnd ℂ) s))
      ((starRingEnd ℂ) (xiProduct E s)) := by
    have heq : (fun u : XiZeros E => xiFactor E (conjZeroEquiv hreal u) ((starRingEnd ℂ) s))
        = fun u => (starRingEnd ℂ) (xiFactor E u s) := funext (fun u => factor_conj hreal u s)
    rw [heq]
    exact hprodconj
  have h1 : (∏' u : XiZeros E, xiFactor E (conjZeroEquiv hreal u) ((starRingEnd ℂ) s)) =
      (starRingEnd ℂ) (xiProduct E s) :=
    hreindex.tprod_eq
  rw [xiProduct, ← h1]
  exact (Equiv.tprod_eq (conjZeroEquiv hreal) (fun v => xiFactor E v ((starRingEnd ℂ) s))).symm

/-- `B` in the factorization is real. -/
theorem hadamard_B_real :
    ∃ A : ℂ, ∃ B : ℝ, ∀ s : ℂ, E.F s = cexp (A + (B : ℂ) * s) * xiProduct E s := by
  obtain ⟨A₀, B₀, hAB⟩ := hadamard_factorization E
  set G : ℂ → ℂ := fun s => cexp (A₀ + B₀ * s) with hGdef
  have hGcont : Continuous G := by rw [hGdef]; fun_prop
  have hL : Continuous (fun s => (starRingEnd ℂ) (G s)) := Complex.continuous_conj.comp hGcont
  have hR : Continuous (fun s => G ((starRingEnd ℂ) s)) := hGcont.comp Complex.continuous_conj
  have heqOn : Set.EqOn (fun s => (starRingEnd ℂ) (G s)) (fun s => G ((starRingEnd ℂ) s))
      {s : ℂ | E.F s ≠ 0} := by
    intro s hs
    simp only [Set.mem_setOf_eq] at hs
    have hPne : xiProduct E s ≠ 0 := xiProduct_ne_zero (E := E) hs
    have hconjPne : (starRingEnd ℂ) (xiProduct E s) ≠ 0 := by simpa using hPne
    have h1 : (starRingEnd ℂ) (E.F s) = E.F ((starRingEnd ℂ) s) := (hreal s).symm
    have h2 : E.F s = G s * xiProduct E s := hAB s
    have h3 : E.F ((starRingEnd ℂ) s) = G ((starRingEnd ℂ) s) * xiProduct E ((starRingEnd ℂ) s) :=
      hAB ((starRingEnd ℂ) s)
    rw [product_conj hreal] at h3
    rw [h2, map_mul] at h1
    rw [h3] at h1
    exact mul_right_cancel₀ hconjPne h1
  have hdense : Dense {s : ℂ | E.F s ≠ 0} := by
    have hcnt := (xiZeroSet_countable (E := E)).dense_compl ℂ
    simpa [Set.compl_setOf] using hcnt
  have hall : (fun s => (starRingEnd ℂ) (G s)) = (fun s => G ((starRingEnd ℂ) s)) :=
    Continuous.ext_on hdense hL hR heqOn
  have hfun : ∀ s : ℂ, (starRingEnd ℂ) (G s) = G ((starRingEnd ℂ) s) := fun s => congrFun hall s
  have hstep1 : ∀ w : ℂ, cexp ((starRingEnd ℂ) A₀ + (starRingEnd ℂ) B₀ * w) = cexp (A₀ + B₀ * w) := by
    intro w
    have h := hfun ((starRingEnd ℂ) w)
    rw [Complex.conj_conj] at h
    simp only [hGdef] at h
    rw [← Complex.exp_conj] at h
    rw [map_add, map_mul, Complex.conj_conj] at h
    exact h
  have hstep2 : ∀ w : ℂ,
      cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * w) = 1 := by
    intro w
    have h1 := hstep1 w
    have h2 : cexp ((starRingEnd ℂ) A₀ + (starRingEnd ℂ) B₀ * w) * cexp (-(A₀ + B₀ * w))
        = cexp (A₀ + B₀ * w) * cexp (-(A₀ + B₀ * w)) := by rw [h1]
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at h2
    rw [← h2]
    congr 1
    ring
  have hderiv0 : ((starRingEnd ℂ) B₀ - B₀) = 0 := by
    have hh : (fun w => cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * w)) =
        fun _ => (1 : ℂ) := funext hstep2
    have hd1 : HasDerivAt (fun w => cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * w))
        (cexp (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * (0 : ℂ)) *
          ((starRingEnd ℂ) B₀ - B₀)) 0 := by
      have hcomp := (Complex.hasDerivAt_exp
          (((starRingEnd ℂ) A₀ - A₀) + ((starRingEnd ℂ) B₀ - B₀) * (0 : ℂ))).comp 0
        (((hasDerivAt_const (0 : ℂ) (((starRingEnd ℂ) A₀ - A₀))).add
          ((hasDerivAt_id (0 : ℂ)).const_mul ((starRingEnd ℂ) B₀ - B₀))))
      simpa using hcomp
    rw [hh] at hd1
    have hd2 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) 0 0 := hasDerivAt_const 0 1
    have hu := hd1.unique hd2
    rw [hstep2 0] at hu
    simpa using hu
  have hBreal : (starRingEnd ℂ) B₀ = B₀ := by linear_combination hderiv0
  have hB0im : B₀.im = 0 := Complex.conj_eq_iff_im.mp hBreal
  refine ⟨A₀, B₀.re, fun s => ?_⟩
  have hcast : (↑B₀.re : ℂ) = B₀ := by
    apply Complex.ext
    · simp
    · simp [hB0im]
  rw [hcast]
  exact hAB s

end Real

/-! ## §2 The exhaustion by balls at the origin and the partial products -/

/-- The zeros with `‖u‖ ≤ n`. -/
def zerosBall (E : GrowthEntire) (n : ℕ) : Finset (XiZeros E) := by
  classical
  exact (xiZeros_finite_norm_le (E := E) (n : ℝ)).toFinset

theorem mem_zerosBall {n : ℕ} {u : XiZeros E} : u ∈ zerosBall E n ↔ ‖u.val‖ ≤ n := by
  classical
  unfold zerosBall
  simp

theorem zerosBall_mono {m n : ℕ} (h : m ≤ n) : zerosBall E m ⊆ zerosBall E n := by
  intro u hu
  rw [mem_zerosBall] at hu ⊢
  exact hu.trans (by exact_mod_cast h)

theorem zerosBall_exhaust (F : Finset (XiZeros E)) : ∃ n, F ⊆ zerosBall E n := by
  classical
  obtain ⟨R, hR⟩ := (F.image (fun u => ‖u.val‖)).exists_le
  obtain ⟨n, hn⟩ := exists_nat_ge R
  refine ⟨n, fun u hu => ?_⟩
  rw [mem_zerosBall]
  have hle := hR _ (Finset.mem_image_of_mem _ hu)
  linarith

theorem tendsto_partialProduct (A : ℂ) (B : ℝ)
    (hAB : ∀ s : ℂ, E.F s = cexp (A + (B : ℂ) * s) * xiProduct E s) :
    TendstoLocallyUniformly
      (fun n s => cexp (A + (B : ℂ) * s) * ∏ u ∈ zerosBall E n, xiFactor E u s) E.F atTop := by
  have htlu : TendstoLocallyUniformlyOn (fun (F : Finset (XiZeros E)) s => ∏ u ∈ F, xiFactor E u s)
      (xiProduct E) atTop Set.univ :=
    (xiFactor_multipliableLocallyUniformlyOn (E := E)).hasProdLocallyUniformlyOn
  have htlu' : TendstoLocallyUniformly (fun (F : Finset (XiZeros E)) s => ∏ u ∈ F, xiFactor E u s)
      (xiProduct E) atTop := tendstoLocallyUniformlyOn_univ.mp htlu
  have htend : Filter.Tendsto (zerosBall E) atTop atTop :=
    Filter.tendsto_atTop_finset_of_monotone (fun m n h => zerosBall_mono h)
      (fun x => (zerosBall_exhaust {x}).imp (fun n hn => hn (Finset.mem_singleton_self x)))
  have hcompu : TendstoLocallyUniformly (fun n s => ∏ u ∈ zerosBall E n, xiFactor E u s)
      (xiProduct E) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact] at htlu' ⊢
    intro K hK
    have hK' := htlu' K hK
    rw [Metric.tendstoUniformlyOn_iff] at hK' ⊢
    intro ε hε
    exact htend.eventually (hK' ε hε)
  have hbdd : ∀ (f : ℂ → ℂ), Continuous f →
      ∀ x, Filter.IsBoundedUnder (· ≤ ·) (nhds x) (fun y => dist (f y) 0) :=
    fun f hf x => ((hf.dist continuous_const).tendsto x).isBoundedUnder_le
  have hconstseq : TendstoLocallyUniformly (fun (_ : ℕ) (s : ℂ) => cexp (A + (B : ℂ) * s))
      (fun s => cexp (A + (B : ℂ) * s)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards with n z _
    simp only [dist_self]
    exact hε
  have hEcont : Continuous (fun s : ℂ => cexp (A + (B : ℂ) * s)) := by fun_prop
  have hPcont : Continuous (xiProduct E) := (xiProduct_differentiable (E := E)).continuous
  have hmul := hconstseq.mul₀_of_isBoundedUnder hcompu (hbdd _ hEcont) (hbdd _ hPcont)
  have heq1 : (fun (_ : ℕ) (s : ℂ) => cexp (A + (B : ℂ) * s)) *
      (fun n s => ∏ u ∈ zerosBall E n, xiFactor E u s)
      = fun n s => cexp (A + (B : ℂ) * s) * ∏ u ∈ zerosBall E n, xiFactor E u s := rfl
  have heq2 : (fun s : ℂ => cexp (A + (B : ℂ) * s)) * xiProduct E = E.F := by
    funext s
    exact (hAB s).symm
  rw [heq1, heq2] at hmul
  exact hmul

/-! ## §3 Each partial product is in the strip class -/

section Real3

/-- Classical decidable equality on the zeros (for `Finset.image`), as in `XiStripApprox`. -/
noncomputable local instance instDecEqZeros : DecidableEq (XiZeros E) := Classical.decEq _

variable (hreal : ∀ s : ℂ, E.F ((starRingEnd ℂ) s) = (starRingEnd ℂ) (E.F s))
include hreal

theorem zerosBall_conj_invariant (n : ℕ) :
    (zerosBall E n).image (conjZeroEquiv hreal) = zerosBall E n := by
  classical
  have hmem : ∀ u : XiZeros E, u ∈ zerosBall E n → conjZeroEquiv hreal u ∈ zerosBall E n := by
    intro u hu
    rw [mem_zerosBall] at hu ⊢
    show ‖(starRingEnd ℂ) u.val‖ ≤ n
    rwa [Complex.norm_conj]
  apply Finset.Subset.antisymm
  · intro v hv
    simp only [Finset.mem_image] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hmem u hu
  · intro u hu
    exact Finset.mem_image.mpr ⟨conjZeroEquiv hreal u, hmem u hu, conjZeroMap_involutive hreal u⟩

/-- A conjugation-invariant finite product or sum is real: the reindexing step. -/
theorem prod_conj_invariant (n : ℕ) (g : XiZeros E → ℂ)
    (hg : ∀ u, (starRingEnd ℂ) (g u) = g (conjZeroEquiv hreal u)) :
    (starRingEnd ℂ) (∏ u ∈ zerosBall E n, g u) = ∏ u ∈ zerosBall E n, g u := by
  classical
  calc (starRingEnd ℂ) (∏ u ∈ zerosBall E n, g u)
      = ∏ u ∈ zerosBall E n, (starRingEnd ℂ) (g u) := map_prod _ _ _
    _ = ∏ u ∈ zerosBall E n, g (conjZeroEquiv hreal u) := Finset.prod_congr rfl (fun u _ => hg u)
    _ = ∏ v ∈ (zerosBall E n).image (conjZeroEquiv hreal), g v :=
        (Finset.prod_image (f := g) (s := zerosBall E n) (g := conjZeroEquiv hreal)
          (conjZeroEquiv hreal).injective.injOn).symm
    _ = ∏ v ∈ zerosBall E n, g v := by rw [zerosBall_conj_invariant hreal]

theorem sum_conj_invariant (n : ℕ) (g : XiZeros E → ℂ)
    (hg : ∀ u, (starRingEnd ℂ) (g u) = g (conjZeroEquiv hreal u)) :
    (starRingEnd ℂ) (∑ u ∈ zerosBall E n, g u) = ∑ u ∈ zerosBall E n, g u := by
  classical
  calc (starRingEnd ℂ) (∑ u ∈ zerosBall E n, g u)
      = ∑ u ∈ zerosBall E n, (starRingEnd ℂ) (g u) := map_sum _ _ _
    _ = ∑ u ∈ zerosBall E n, g (conjZeroEquiv hreal u) := Finset.sum_congr rfl (fun u _ => hg u)
    _ = ∑ v ∈ (zerosBall E n).image (conjZeroEquiv hreal), g v :=
        (Finset.sum_image (f := g) (s := zerosBall E n) (g := conjZeroEquiv hreal)
          (conjZeroEquiv hreal).injective.injOn).symm
    _ = ∑ v ∈ zerosBall E n, g v := by rw [zerosBall_conj_invariant hreal]

theorem mult_conj (u : XiZeros E) :
    (xiDivisor E (conjZeroEquiv hreal u).val).toNat = (xiDivisor E u.val).toNat := by
  show (xiDivisor E ((starRingEnd ℂ) u.val)).toNat = (xiDivisor E u.val).toNat
  rw [divisor_conj hreal u]

/-- The polynomial with the zeros in the ball as roots, with multiplicity, is real. -/
theorem exists_real_zeroPoly (n : ℕ) :
    ∃ P : ℝ[X], P.map (algebraMap ℝ ℂ) =
      ∏ u ∈ zerosBall E n, (X - C u.val) ^ (xiDivisor E u.val).toNat := by
  classical
  set Q : ℂ[X] := ∏ u ∈ zerosBall E n, (X - C u.val) ^ (xiDivisor E u.val).toNat with hQdef
  have hQconj : Q.map (starRingEnd ℂ) = Q := by
    calc Q.map (starRingEnd ℂ)
        = ∏ u ∈ zerosBall E n, ((X - C u.val) ^ (xiDivisor E u.val).toNat).map (starRingEnd ℂ) := by
          rw [hQdef, Polynomial.map_prod]
      _ = ∏ u ∈ zerosBall E n, (X - C (conjZeroEquiv hreal u).val) ^
            (xiDivisor E (conjZeroEquiv hreal u).val).toNat := by
          apply Finset.prod_congr rfl
          intro u _
          rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
            mult_conj hreal u]
          rfl
      _ = ∏ v ∈ (zerosBall E n).image (conjZeroEquiv hreal), (X - C v.val) ^ (xiDivisor E v.val).toNat :=
          (Finset.prod_image (f := fun v : XiZeros E => (X - C v.val) ^ (xiDivisor E v.val).toNat)
            (s := zerosBall E n) (g := conjZeroEquiv hreal) (conjZeroEquiv hreal).injective.injOn).symm
      _ = Q := by rw [zerosBall_conj_invariant hreal]
  set P : ℝ[X] := ∑ k ∈ Finset.range (Q.natDegree + 1), Polynomial.C (Q.coeff k).re * Polynomial.X ^ k
    with hPdef
  refine ⟨P, ?_⟩
  apply Polynomial.ext
  intro j
  have hPcoeff : P.coeff j = (Q.coeff j).re := by
    rw [hPdef, Polynomial.finset_sum_coeff]
    by_cases hj : j ∈ Finset.range (Q.natDegree + 1)
    · rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro k _ hkj
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hkj]
      · intro hnj
        exact absurd hj hnj
    · have hjdeg : Q.natDegree < j := by
        simp only [Finset.mem_range, not_lt] at hj
        omega
      have hzero : Q.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hjdeg
      rw [hzero]
      simp only [Complex.zero_re]
      apply Finset.sum_eq_zero
      intro k hk
      have hjk : j ≠ k := by
        intro hkj'
        rw [← hkj'] at hk
        exact hj hk
      simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hjk]
  rw [Polynomial.coeff_map, hPcoeff, Complex.coe_algebraMap]
  have hconjcoeff : (starRingEnd ℂ) (Q.coeff j) = Q.coeff j := by
    have h := congrArg (fun p : ℂ[X] => p.coeff j) hQconj
    simp only [Polynomial.coeff_map] at h
    exact h
  exact Complex.conj_eq_iff_re.mp hconjcoeff

omit hreal in
theorem product_zero : xiProduct E 0 = 1 := by
  unfold xiProduct xiFactor
  simp

/-- **Each partial product is in the strip class.** -/
theorem stripApprox_partialProduct {Δ : ℝ} (hΔ : 0 ≤ Δ) (hstrip : ∀ u : ℂ, E.F u = 0 → |u.im| ≤ Δ)
    (A : ℂ) (B : ℝ) (hAB : ∀ s : ℂ, E.F s = cexp (A + (B : ℂ) * s) * xiProduct E s) (n : ℕ) :
    StripApprox Δ (fun s => cexp (A + (B : ℂ) * s) * ∏ u ∈ zerosBall E n, xiFactor E u s) := by
  classical
  obtain ⟨P, hP⟩ := exists_real_zeroPoly hreal n
  set κ : ℂ := ∏ u ∈ zerosBall E n, (-1 / u.val) ^ (xiDivisor E u.val).toNat with hκdef
  set σ : ℂ := ∑ u ∈ zerosBall E n, ((xiDivisor E u.val).toNat : ℂ) / u.val with hσdef
  -- e^A = F 0 is real
  have hA : cexp A = E.F 0 := by
    have := hAB 0
    rw [product_zero (E := E), mul_one, mul_zero, add_zero] at this
    exact this.symm
  have hF0real : (starRingEnd ℂ) (E.F 0) = E.F 0 := by
    have := hreal 0
    rw [map_zero] at this
    exact this.symm
  have hκreal : (starRingEnd ℂ) κ = κ := by
    apply prod_conj_invariant hreal n
    intro u
    rw [map_pow, map_div₀, map_neg, map_one, mult_conj hreal u]
    rfl
  have hσreal : (starRingEnd ℂ) σ = σ := by
    apply sum_conj_invariant hreal n
    intro u
    rw [map_div₀, map_natCast, mult_conj hreal u]
    rfl
  set r : ℝ := (κ * E.F 0).re with hrdef
  have hr : (r : ℂ) = κ * E.F 0 := by
    have hreal' : (starRingEnd ℂ) (κ * E.F 0) = κ * E.F 0 := by
      rw [map_mul, hκreal, hF0real]
    rw [hrdef]
    exact (Complex.conj_eq_iff_re.mp hreal')
  set b : ℝ := B + σ.re with hbdef
  have hσ : (σ.re : ℂ) = σ := Complex.conj_eq_iff_re.mp hσreal
  have hpoly : ∀ s : ℂ, ∏ u ∈ zerosBall E n, (s - u.val) ^ (xiDivisor E u.val).toNat = aeval s P := by
    intro s
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, hP, Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro u _
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hfactor : ∀ s : ℂ, ∀ u : XiZeros E, xiFactor E u s =
      (-1 / u.val) ^ (xiDivisor E u.val).toNat * (s - u.val) ^ (xiDivisor E u.val).toNat *
        cexp (((xiDivisor E u.val).toNat : ℂ) / u.val * s) := by
    intro s u
    have hu : u.val ≠ 0 := xiZero_ne_zero (E := E) u
    unfold xiFactor
    rw [mul_pow, ← Complex.exp_nat_mul]
    have h1 : (1 : ℂ) - s / u.val = -1 / u.val * (s - u.val) := by field_simp; ring
    rw [h1, mul_pow]
    congr 2
    field_simp
  have heq : (fun s => cexp (A + (B : ℂ) * s) * ∏ u ∈ zerosBall E n, xiFactor E u s) =
      fun s => (r : ℂ) * (cexp ((b : ℂ) * s) * aeval s P) := by
    funext s
    rw [Finset.prod_congr rfl (fun u _ => hfactor s u), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib, ← Complex.exp_sum, hpoly s, hr, ← hA]
    have hsum : ∑ u ∈ zerosBall E n, ((xiDivisor E u.val).toNat : ℂ) / u.val * s = σ * s := by
      rw [hσdef, Finset.sum_mul]
    rw [hsum, hbdef]
    push_cast
    rw [hσ, Complex.exp_add, ← hκdef]
    have : cexp (((B : ℂ) + σ) * s) = cexp ((B : ℂ) * s) * cexp (σ * s) := by
      rw [← Complex.exp_add]; ring_nf
    rw [this]
    ring
  rw [heq]
  refine stripApprox_mul (stripApprox_const Δ hΔ r)
    (stripApprox_mul (stripApprox_mono hΔ (stripApprox_exp_linear b)) (stripApprox_of_poly Δ P ?_))
  intro z hz
  rw [← hpoly z, Finset.prod_eq_zero_iff] at hz
  obtain ⟨u, _, hu⟩ := hz
  have hz' : z = u.val := sub_eq_zero.mp (pow_eq_zero_iff'.mp hu).1
  rw [hz']
  exact hstrip u.val u.property

/-- **The Laguerre–Pólya bridge.** A real entire function of order-one growth with `F 0 ≠ 0` whose zeros all lie in
`|Im| ≤ Δ` is a locally uniform limit of real polynomials with roots in `|Im| ≤ Δ`. -/
theorem stripApprox_of_zeros_in_strip {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hstrip : ∀ u : ℂ, E.F u = 0 → |u.im| ≤ Δ) : StripApprox Δ E.F := by
  obtain ⟨A, B, hAB⟩ := hadamard_B_real hreal
  exact stripApprox_of_tendstoLocallyUniformly
    (fun n => stripApprox_partialProduct hreal hΔ hstrip A B hAB n) (tendsto_partialProduct A B hAB)

/-- The real-zero case: `RealRootedApprox`. -/
theorem realRootedApprox_of_real_zeros (hzeros : ∀ u : ℂ, E.F u = 0 → u.im = 0) :
    RHClose.LaguerrePolya.RealRootedApprox E.F :=
  realRootedApprox_of_stripApprox_zero
    (stripApprox_of_zeros_in_strip hreal le_rfl (fun u hu => by rw [hzeros u hu, abs_zero]))

end Real3

end

end RHClose.HadamardStripGeneral

#print axioms RHClose.HadamardStripGeneral.hadamard_B_real
#print axioms RHClose.HadamardStripGeneral.exists_real_zeroPoly
#print axioms RHClose.HadamardStripGeneral.stripApprox_partialProduct
#print axioms RHClose.HadamardStripGeneral.stripApprox_of_zeros_in_strip
#print axioms RHClose.HadamardStripGeneral.realRootedApprox_of_real_zeros
