import RHClose.GlobalWaveTraceEnergy

/-!
# GlobalTraceMomentObstruction — what the level trace average can and cannot transport

`GlobalWaveTraceEnergy` proves that the complete trace deficit is a sum of
positive Hecke--Dirac energies.  The classical level-aspect Eichler--Selberg
trace theorem has a square-only main term: for every fixed Hecke index `n`,
the normalized trace tends to `1` when `n` is a square and to `0` otherwise.

This file records the exact finite-sum consequence of that theorem without
postulating it as an axiom.  If `traceRatio k n` has the square-only limit,
then the normalized positive trace deficit has multiplier

`sigma_1(n) - squareIndicator(n)`.

That multiplier is not the unit multiplier of the Pólya prime energy: it is
`3` at `n = 2` and `4` at `n = 3`, and no single scalar normalizes both.
Therefore summing over the whole Eichler coordinate basis is a useful global
trace identity, but cannot itself be the missing all-window transport.  A
successful route must retain window-dependent quadratic Hecke data (a Gram or
`Z^2` object), rather than collapse it to the first trace moment.

The convergence hypothesis below is the precise classical input to be supplied
by a correctly normalized Serre/Eichler--Selberg theorem.  No such theorem is
declared as an axiom here.
-/

namespace RHClose.GlobalTraceMomentObstruction

open Filter
open scoped ArithmeticFunction Topology

/-- The real-valued indicator of a perfect square. -/
def squareIndicator (n : ℕ) : ℝ :=
  if Nat.sqrt n * Nat.sqrt n = n then 1 else 0

/-- The coefficient left by photon subtraction after the square-only trace
moment has been taken. -/
def traceDeficitMultiplier (n : ℕ) : ℝ :=
  (ArithmeticFunction.sigma 1 n : ℝ) - squareIndicator n

/-- The fixed-index consequence of the level-aspect trace moment. -/
theorem normalized_trace_deficit_tendsto
    (traceRatio : ℕ → ℝ) (n : ℕ)
    (htrace : Tendsto traceRatio atTop (nhds (squareIndicator n))) :
    Tendsto (fun k => (ArithmeticFunction.sigma 1 n : ℝ) - traceRatio k)
      atTop (nhds (traceDeficitMultiplier n)) := by
  simpa only [traceDeficitMultiplier] using
    (tendsto_const_nhds.sub htrace :
      Tendsto (fun k => (ArithmeticFunction.sigma 1 n : ℝ) - traceRatio k)
        atTop (nhds ((ArithmeticFunction.sigma 1 n : ℝ) - squareIndicator n)))

/-- The finite-window consequence: termwise square-only trace convergence
passes through every fixed finite weighted sum. -/
theorem finite_weighted_trace_deficit_tendsto
    (s : Finset ℕ) (a : ℕ → ℝ) (traceRatio : ℕ → ℕ → ℝ)
    (htrace : ∀ n ∈ s,
      Tendsto (fun k => traceRatio k n) atTop (nhds (squareIndicator n))) :
    Tendsto
      (fun k => ∑ n ∈ s,
        a n * ((ArithmeticFunction.sigma 1 n : ℝ) - traceRatio k n))
      atTop
      (nhds (∑ n ∈ s, a n * traceDeficitMultiplier n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert n s hn ih =>
      have hnlim := normalized_trace_deficit_tendsto
        (fun k => traceRatio k n) n (htrace n (Finset.mem_insert_self n s))
      have hslim := ih (fun m hm => htrace m (Finset.mem_insert_of_mem hm))
      simpa [Finset.sum_insert, hn] using (hnlim.const_mul (a n)).add hslim

/-- At the first prime tooth, the trace-deficit multiplier is `3`, not `1`. -/
theorem traceDeficitMultiplier_two : traceDeficitMultiplier 2 = 3 := by
  norm_num [traceDeficitMultiplier, squareIndicator,
    ArithmeticFunction.sigma_one_apply]

/-- At the next prime tooth, the trace-deficit multiplier is `4`, not `1`. -/
theorem traceDeficitMultiplier_three : traceDeficitMultiplier 3 = 4 := by
  norm_num [traceDeficitMultiplier, squareIndicator,
    ArithmeticFunction.sigma_one_apply]

/-- No one level-dependent scalar can turn the trace-average multipliers at
both prime teeth `2` and `3` into the unit coefficient required by the Pólya
prime energy. -/
theorem no_scalar_normalizes_two_three :
    ¬ ∃ c : ℝ,
      c * traceDeficitMultiplier 2 = 1 ∧
      c * traceDeficitMultiplier 3 = 1 := by
  rw [traceDeficitMultiplier_two, traceDeficitMultiplier_three]
  rintro ⟨c, h2, h3⟩
  nlinarith

/-- Along every cofinal sequence of level primes, the single Pólya prime term
at the moving ramified endpoint tends to zero.  Thus `T_P(P) = W_P` is an
important compatibility/boundary law, but the endpoint term alone cannot carry
a nonzero limiting Pólya mass.  Any global use of the involution must act on
the complete wave or introduce a proved compensating normalization. -/
theorem moving_level_endpoint_polya_term_tendsto_zero
    {x : ℝ} (hx : 1 < x) {f : ℝ → ℝ}
    (hf : RiemannHypothesis.IsWindow x f)
    (levelPrime : ℕ → ℕ) (hlevels : Tendsto levelPrime atTop atTop) :
    Tendsto
      (fun k => RHClose.PolyaPrimeEnergyLimit.fullWeightedPrimeTerm f (levelPrime k))
      atTop (nhds 0) :=
  (RHClose.PolyaPrimeEnergyLimit.summable_fullWeightedPrimeTerm hx hf).tendsto_atTop_zero.comp
    hlevels

#print axioms normalized_trace_deficit_tendsto
#print axioms finite_weighted_trace_deficit_tendsto
#print axioms traceDeficitMultiplier_two
#print axioms traceDeficitMultiplier_three
#print axioms no_scalar_normalizes_two_three
#print axioms moving_level_endpoint_polya_term_tendsto_zero

end RHClose.GlobalTraceMomentObstruction
