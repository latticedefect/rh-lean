/-
Copyright (c) 2026 the Brandt-FCC-Kerr framework authors.
Released under Apache 2.0 license.
-/
import RHClose.SpectralDoor
import RHClose.Interlacing
import RiemannHypothesis.PolyaKernelSchwartz

/-!
# RHClose.HankelTower — the moment tower of Pólya's kernel: the candidate, and its honest odds

**REBUILD RULE (verbatim, binds this file).** SEARCH SPHERE PACKING FIRST — the vendored
Sphere-Packing-Lean corpus (and Mathlib under it) almost always already contains or has
REDUCED what you are about to build. Before any build, derivation, or agent dispatch:
(1) search the corpus under MATHEMATICAL names (not our project names — the nomenclature
differs); (2) name the corpus file whose reduction the work stands on; (3) if no file can be
named, the search has not happened — stop and search. Absence claims require an exhaustive
SHOWN search (terms listed). THE THIRD CORPUS: our own sibling namespaces — `ClassicalRH/`
(incl. `Confluence/`), `RiemannHypothesis/`, `PrimeNumberTheoremAnd/` under `lean_rh_final` —
are corpora under the SAME rule. Every search sweeps them; every absence claim covers them.

Searched Mathlib and all three sibling trees for `hankel`, `momentMatrix`, `moment_matrix`: zero
hits. The Hankel/moment-matrix construction is absent everywhere; built here.

## What this is (Tom, 2026-09-04: "best guess" → "go")

Asked for the single most likely candidate for the door's missing half, I named this one and gave it
**ten percent**. It is written down so it is falsifiable rather than a feeling.

The moments of Pólya's kernel, `moment n = ∫_ℝ Φ(u) u^{2n} du` (finite for every `n` because `Φ`
decays doubly exponentially, `polya_decay_two_sided`), assembled into the Hankel matrices
`hankel N i j = moment (i + j)`. Then:

* every `hankel N` is **symmetric** by construction (`hankel_isHermitian`), so its characteristic
  polynomial is real-rooted for free (`SpectralDoor.charpoly_roots_real_of_isHermitian`);
* every `hankel N` is **positive semidefinite** whenever `Φ ≥ 0`, since `xᵀ H x = ∫ Φ(u) (Σ xᵢ u^{2i})²
  du` (`hankel_posSemidef`);
* the tower is **nested** by construction — `hankel N` is the leading principal submatrix of
  `hankel (N+1)` (`hankel_submatrix`) — so `RHClose/Interlacing.lean` applies and the spectra
  interlace at every step.

So the tower satisfies EVERY hypothesis of `SpectralDoor.HermitianApprox` except the last: it is
symmetric, it grows, it is built from `Ξ`'s own data rather than from its zeros (so it is not
circular), and it is not any of the three constructions ruled out on the record (Hadamard partial
products; truncations of `Φ`, Pólya 1926/Hejhal 1990; the translate decomposition, 2026-09-04f).

**Gram matrix versus multiplication operator.** These are the Gram matrices of the
monomials in `x = u²` for the pushforward of `Φ(u) du`. Their characteristic polynomials are
not, in general, the orthogonal polynomials of that measure. Orthogonal polynomials instead
come from the Jacobi matrix of multiplication by `x` in an orthonormal polynomial basis.
Already in dimension one, the raw Gram characteristic polynomial is `z - moment 0`, whereas
the monic orthogonal polynomial is `z - moment 1 / moment 0`.

**Positivity is discharged.** `PhiNonneg` is retained as the hypothesis of the reusable
Gram proof below; `PhiPositivity.phiNonneg_holds` proves it for this kernel, and
`RealRootedClosed.phi_pos_of_nonneg` proves strict positivity on the nonnegative half-line.

## Correction (2026-09-06): the bounded-spectrum rejection does not apply

`sage/292` v2 computed moments through index 19 and matrices through `N = 10`. Its largest
few eigenvalues appeared to settle near `0.2491025`, `0.001011287`, and `2.084e-5` over that
finite range. The earlier claim that this established a bounded limiting spectrum was wrong.
An entry at fixed indices staying unchanged as the dimension grows does not bound the spectra.

`RHClose/HankelGrowth.lean` now proves the opposite for this actual tower. With
`C = ∫_[2,3] Φ(u) du > 0`, every moment satisfies `moment n ≥ C·2^(2n)`. Consequently the last
diagonal entry of `hankel (n+1)` is at least `C·2^(4n)`. Comparing it with the trace proves that
the family has no uniform eigenvalue upper bound (`hankel_eigenvalues_unbounded`).

`BoundedSpectrumObstruction` remains a valid theorem under its explicit uniform root-bound
hypothesis; that hypothesis fails here. The symmetry, nesting, positive semidefiniteness,
and conditional `rh_of_hankel_converges` below remain valid. Convergence to `Ξ` is not
established by the growth result. The earlier numerical rejection and its correction are
recorded chronologically in `proof.md`.

-/

namespace RHClose.HankelTower

open MeasureTheory RiemannHypothesis.PolyaKernel

noncomputable section

/-- Positivity of Pólya's kernel, retained as an explicit hypothesis here and discharged
in `RHClose.PhiPositivity.phiNonneg_holds`. -/
def PhiNonneg : Prop := ∀ u : ℝ, 0 ≤ Phi u

/-- The even moments of `Φ`. Finite for every `n` by the doubly exponential decay. -/
def moment (n : ℕ) : ℝ := ∫ u : ℝ, Phi u * u ^ (2 * n)

/-- **Linear-vs-exponential dominance**, the `t = 0` case of `RHClose.DeBruijnNewman`'s private
`poly_le_exp_two_mul` (re-derived here since that lemma is private to its file): for any `L`,
`L·u ≤ π·e^{2u}` eventually as `u → ∞`, via `u = o(e^{2u})` (`isLittleO_pow_exp_pos_mul_atTop`). -/
private theorem linear_le_pi_exp_two_mul (L : ℝ) :
    ∀ᶠ u : ℝ in Filter.atTop, L * u ≤ Real.pi * Real.exp (2 * u) := by
  by_cases hL : L ≤ 0
  · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with u hu
    have hLu : L * u ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL hu
    nlinarith [Real.exp_pos (2 * u), Real.pi_pos]
  · push_neg at hL
    have h1 : (fun x : ℝ => x ^ 1) =o[Filter.atTop] fun x => Real.exp (2 * x) :=
      isLittleO_pow_exp_pos_mul_atTop 1 (by norm_num : (0 : ℝ) < 2)
    simp only [pow_one] at h1
    have hev := Asymptotics.isLittleO_iff.mp h1 (show (0 : ℝ) < Real.pi / L by positivity)
    filter_upwards [hev, Filter.eventually_ge_atTop (0 : ℝ)] with u hu hu0
    have habs : ‖(u : ℝ)‖ ≤ (Real.pi / L) * ‖Real.exp (2 * u)‖ := hu
    rw [Real.norm_eq_abs, abs_of_nonneg hu0, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)] at habs
    calc L * u ≤ L * ((Real.pi / L) * Real.exp (2 * u)) :=
          mul_le_mul_of_nonneg_left habs hL.le
      _ = Real.pi * Real.exp (2 * u) := by field_simp

/-- The reflection-transfer of integrability across `0`, reproduced from
`RiemannHypothesis.PolyaKernelSchwartz`'s private `polya_integrableOn_Iic_of_comp_neg` (same
neg-measure-preserving embedding technique, specialised to even `f` and `lo = 0`; that declaration
is not importable). -/
private theorem integrableOn_Iic_zero_of_even {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x)
    (h : IntegrableOn f (Set.Ioi (0 : ℝ))) : IntegrableOn f (Set.Iic (0 : ℝ)) := by
  have hA : MeasurableEmbedding (fun x : ℝ => -x) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hmap : (MeasureTheory.volume : MeasureTheory.Measure ℝ).map (fun x => -x)
      = MeasureTheory.volume := MeasureTheory.Measure.map_neg_eq_self MeasureTheory.volume
  have hiff := @MeasurableEmbedding.integrableOn_map_iff ℝ ℝ ℝ _ _ _ _
    (fun x => -x) hA f MeasureTheory.volume (Set.Iic (0 : ℝ))
  rw [hmap] at hiff
  rw [hiff]
  have hpreim : (fun x : ℝ => -x) ⁻¹' (Set.Iic (0 : ℝ)) = Set.Ici (0 : ℝ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    constructor <;> intro h <;> linarith
  rw [hpreim, integrableOn_Ici_iff_integrableOn_Ioi]
  have heq : (fun x : ℝ => f (-x)) = f := by funext x; exact hf x
  show IntegrableOn (f ∘ (fun x => -x)) (Set.Ioi (0 : ℝ))
  rw [Function.comp_def, heq]
  exact h

/-- Each moment integrand is integrable: `|Φ(u)| u^{2n} ≤ C e^{9|u|/2} e^{−π e^{2|u|}} u^{2n}`, and
the double exponential beats every polynomial — via the global bound `u^{2n} ≤ (2n)! e^{u}`
(`Real.pow_div_factorial_le_exp`) on `u ≥ 0`, absorbed into a single-exponential majorant
`D e^{-u}` past a threshold (`linear_le_pi_exp_two_mul`), integrated on `Ioi 0`
(`integrable_of_isBigO_exp_neg`, the corpus route used by `RHClose.DeBruijnNewman`'s
`integrable_majorant`) and reflected to `Iic 0` by evenness (`integrableOn_Iic_zero_of_even`,
using `Phi`'s evenness `polya_even` and `(-u)^{2n} = u^{2n}`). -/
theorem integrable_moment (n : ℕ) : Integrable (fun u : ℝ => Phi u * u ^ (2 * n)) := by
  obtain ⟨C, hC⟩ := polya_decay_two_sided
  have hCnn : (0 : ℝ) ≤ C := by
    have h0 := hC 0
    by_contra hneg
    push_neg at hneg
    have hpos : (0 : ℝ) < Real.exp (9 * |(0 : ℝ)| / 2) * Real.exp (-Real.pi * Real.exp (2 * |(0 : ℝ)|)) := by
      positivity
    nlinarith [h0, abs_nonneg (Phi 0), mul_neg_of_neg_of_pos hneg hpos]
  set D : ℝ := C * (2 * n).factorial with hDdef
  have hDnn : (0 : ℝ) ≤ D := by positivity
  have hcont : Continuous (fun u : ℝ => Phi u * u ^ (2 * n)) :=
    polya_smooth.continuous.mul (continuous_pow (2 * n))
  have hIoi : IntegrableOn (fun u : ℝ => Phi u * u ^ (2 * n)) (Set.Ioi (0 : ℝ)) := by
    apply integrable_of_isBigO_exp_neg (a := 0) (b := 1) one_pos hcont.continuousOn
    apply Asymptotics.IsBigO.of_bound D
    filter_upwards [linear_le_pi_exp_two_mul (13 / 2), Filter.eventually_ge_atTop (0 : ℝ)]
      with u hu hu0
    have h1 : |Phi u| ≤ C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))) := by
      have h1' := hC u
      rwa [abs_of_nonneg hu0] at h1'
    have h2' : (0 : ℝ) ≤ u ^ (2 * n) := pow_nonneg hu0 _
    have h2 : u ^ (2 * n) ≤ (2 * n).factorial * Real.exp u := by
      have hfac := Real.pow_div_factorial_le_exp u hu0 (2 * n)
      rw [div_le_iff₀ (by positivity)] at hfac
      linarith [hfac]
    have hstep : |Phi u * u ^ (2 * n)| ≤ D * Real.exp (-u) := by
      rw [abs_mul, abs_of_nonneg h2']
      calc |Phi u| * u ^ (2 * n)
          ≤ (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u)))) * u ^ (2 * n) :=
            mul_le_mul_of_nonneg_right h1 h2'
        _ ≤ (C * (Real.exp (9 * u / 2) * Real.exp (-Real.pi * Real.exp (2 * u))))
              * ((2 * n).factorial * Real.exp u) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = D * (Real.exp (9 * u / 2) * Real.exp u * Real.exp (-Real.pi * Real.exp (2 * u))) := by
            rw [hDdef]; ring
        _ = D * Real.exp (9 * u / 2 + u - Real.pi * Real.exp (2 * u)) := by
            rw [show 9 * u / 2 + u - Real.pi * Real.exp (2 * u)
                = 9 * u / 2 + u + -Real.pi * Real.exp (2 * u) by ring,
              Real.exp_add, Real.exp_add]
        _ ≤ D * Real.exp (-u) := by
            apply mul_le_mul_of_nonneg_left _ hDnn
            apply Real.exp_le_exp.mpr
            linarith [hu]
    have hnn : (0 : ℝ) ≤ D * Real.exp (-u) := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos (-1 * u))]
    rw [neg_one_mul]
    exact hstep
  have hf_even : ∀ x : ℝ, Phi (-x) * (-x) ^ (2 * n) = Phi x * x ^ (2 * n) := by
    intro x
    rw [polya_even, Even.neg_pow ⟨n, by ring⟩]
  have hIic : IntegrableOn (fun u : ℝ => Phi u * u ^ (2 * n)) (Set.Iic (0 : ℝ)) :=
    integrableOn_Iic_zero_of_even hf_even hIoi
  have huniv : IntegrableOn (fun u : ℝ => Phi u * u ^ (2 * n)) Set.univ := by
    rw [← Set.Iic_union_Ioi (a := (0 : ℝ))]
    exact hIic.union hIoi
  exact MeasureTheory.integrableOn_univ.mp huniv

/-- **The square-into-double-sum identity.** `Φ(u)·(Σᵢ xᵢu^{2i})² = Σᵢ Σⱼ xᵢxⱼ·Φ(u)u^{2(i+j)}` —
shared by `integrable_poly` (integrability, termwise) and `hankel_posSemidef` (the quadratic form,
termwise moments). -/
private theorem poly_sq_eq_double_sum {N : ℕ} (x : Fin N → ℝ) (u : ℝ) :
    Phi u * (∑ i : Fin N, x i * u ^ (2 * (i : ℕ))) ^ 2
      = ∑ i : Fin N, ∑ j : Fin N, (x i * x j) * (Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ)))) := by
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add, pow_add]
  ring

/-- The polynomial-weighted integrand is integrable, for any coefficient vector: expand the square
into the double sum `∑ i ∑ j, xᵢxⱼ·Φ(u)u^{2(i+j)}` (`poly_sq_eq_double_sum`) and apply
`integrable_moment (i+j)` termwise (`MeasureTheory.integrable_finset_sum`, applied twice, nested). -/
theorem integrable_poly {N : ℕ} (x : Fin N → ℝ) :
    Integrable (fun u : ℝ => Phi u * (∑ i : Fin N, x i * u ^ (2 * (i : ℕ))) ^ 2) := by
  have heq : (fun u : ℝ => Phi u * (∑ i : Fin N, x i * u ^ (2 * (i : ℕ))) ^ 2)
      = fun u : ℝ => ∑ i : Fin N, ∑ j : Fin N,
          (x i * x j) * (Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ)))) := by
    funext u; exact poly_sq_eq_double_sum x u
  rw [heq]
  apply MeasureTheory.integrable_finset_sum
  intro i _
  apply MeasureTheory.integrable_finset_sum
  intro j _
  exact (integrable_moment ((i : ℕ) + (j : ℕ))).const_mul (x i * x j)

/-- **The Hankel tower.** `hankel N` is the `N × N` moment matrix of `Φ`. -/
def hankel (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := fun i j => moment ((i : ℕ) + (j : ℕ))

/-- Symmetric by construction — hence real-rooted characteristic polynomial, for free. -/
theorem hankel_isHermitian (N : ℕ) : (hankel N).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, hankel]
  rw [Nat.add_comm]

/-- **Nested by construction**: `hankel N` is the leading principal submatrix of `hankel (N+1)`. -/
theorem hankel_submatrix (N : ℕ) :
    hankel N = (hankel (N + 1)).submatrix (Fin.castSucc) (Fin.castSucc) := by
  ext i j
  simp [hankel]

/-- **Positive semidefinite whenever `Φ ≥ 0`**: the quadratic form is the integral of `Φ` against a
square (`Matrix.PosSemidef.of_dotProduct_mulVec_nonneg`, the route `RHClose.WardPositivity` uses).
`x ⬝ᵥ (hankel N) *ᵥ x = Σᵢ Σⱼ xᵢxⱼ·moment(i+j) = Σᵢ Σⱼ xᵢxⱼ·∫Φ(u)u^{2(i+j)}du`, pulled inside the
integral termwise (`MeasureTheory.integral_finset_sum`, `MeasureTheory.integral_const_mul`) and
recognised as `∫ Φ(u)·(Σᵢ xᵢu^{2i})² du` (`poly_sq_eq_double_sum`), nonnegative pointwise since
`Φ ≥ 0` (`h`) and a square is `≥ 0` (`sq_nonneg`). -/
theorem hankel_posSemidef (h : PhiNonneg) (N : ℕ) : (hankel N).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hankel_isHermitian N) ?_
  intro x
  simp only [star_trivial]
  have hstep1 : x ⬝ᵥ (hankel N).mulVec x
      = ∑ i : Fin N, ∑ j : Fin N,
          (x i * x j) * (∫ u : ℝ, Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ)))) := by
    simp only [dotProduct, Matrix.mulVec, dotProduct, hankel, moment]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, (x i * x j) * (∫ u : ℝ, Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ)))))
        = ∫ u : ℝ, ∑ j : Fin N, (x i * x j) * (Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ)))) := by
    intro i
    have hpull : ∀ j : Fin N, (x i * x j) * (∫ u : ℝ, Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ))))
        = ∫ u : ℝ, (x i * x j) * (Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ)))) := fun j =>
      (MeasureTheory.integral_const_mul (x i * x j) _).symm
    simp_rw [hpull]
    exact (MeasureTheory.integral_finset_sum (Finset.univ : Finset (Fin N)) fun j _ =>
      (integrable_moment ((i : ℕ) + (j : ℕ))).const_mul (x i * x j)).symm
  have hdp : x ⬝ᵥ (hankel N).mulVec x
      = ∫ u : ℝ, Phi u * (∑ i : Fin N, x i * u ^ (2 * (i : ℕ))) ^ 2 := by
    rw [hstep1]
    simp_rw [hinner]
    have heq2 : (fun u : ℝ => Phi u * (∑ i : Fin N, x i * u ^ (2 * (i : ℕ))) ^ 2)
        = fun u : ℝ => ∑ i : Fin N, ∑ j : Fin N,
            (x i * x j) * (Phi u * u ^ (2 * ((i : ℕ) + (j : ℕ)))) :=
      funext fun u => poly_sq_eq_double_sum x u
    rw [heq2]
    exact (MeasureTheory.integral_finset_sum (Finset.univ : Finset (Fin N)) fun i _ =>
      MeasureTheory.integrable_finset_sum (Finset.univ : Finset (Fin N)) fun j _ =>
        (integrable_moment ((i : ℕ) + (j : ℕ))).const_mul (x i * x j)).symm
  rw [hdp]
  apply MeasureTheory.integral_nonneg
  intro u
  exact mul_nonneg (h u) (sq_nonneg _)

/-- Every zero of a Hankel characteristic polynomial is real — the door's real-rootedness half,
supplied by symmetry alone (no positivity needed). -/
theorem hankel_charpoly_roots_real (N : ℕ) (z : ℂ)
    (hz : ((hankel N).charpoly.map (algebraMap ℝ ℂ)).eval z = 0) : z.im = 0 :=
  SpectralDoor.charpoly_roots_real_of_isHermitian (hankel_isHermitian N) z hz

/-- **The whole content of the candidate, stated honestly.** If the scaled Hankel characteristic
polynomials converge locally uniformly to `Ξ` on the critical line, RH follows — and NOTHING else is
needed, because symmetry already gives real-rootedness. Convergence is the open half; I put ten
percent on it (2026-09-04, recorded before any computation). -/
theorem rh_of_hankel_converges (c : ℕ → ℂ) (hc : ∀ N, c N ≠ 0)
    (hconv : TendstoLocallyUniformly
      (fun N z => c N * ((hankel N).charpoly.map (algebraMap ℝ ℂ)).eval z)
      RiemannHypothesis.LeeYangBridge.Xi_line Filter.atTop) :
    RiemannHypothesis.RiemannHypothesis :=
  SpectralDoor.rh_of_hermitianApprox
    ⟨fun N => Fin N, fun _ => inferInstance, fun _ => inferInstance, fun N => hankel N, c, hc,
      fun N => hankel_isHermitian N, hconv⟩

end

end RHClose.HankelTower
