import RHClose.InvoluteQToP
import RHClose.GoldenMetricTraceTransport

/-!
# GoldenWaveShellBridge -- the stored scalar waves determine the intrinsic shell

`GoldenPrimeWaveFamily` stores the two conjugate scalar waves attached to every
golden orbit copy.  `SignedGoldenShellFamily` stores the corresponding affine
two-dimensional operator, but the two structures were previously unrelated.

For distinct roots `a,b`, the values of an affine polynomial at `a,b` determine
its intercept and slope uniquely.  Applying that elementary interpolation at
every level, orbit copy, and Hecke index constructs the intrinsic shell family
directly from `waveA` and `waveB`.  Its trace is exactly `waveA + waveB`; at
`q=2` it is the metric-covariant golden generator, and at the ramified endpoint
it is the scalar endpoint sign.

This is an exact finite algebraic bridge.  It does not construct an embedding
of the intrinsic shell into the ambient Brandt module, an all-level Hecke
tower, or the cross-level Polya transport limit.
-/

namespace RHClose.GoldenWaveShellBridge

open Matrix
open RHClose.InvoluteQToP
open RHClose.InvolutedBornWave
open RHClose.MetricCovariantGolden
open RHClose.SignedMetricCovariantGolden
open RHClose.GoldenMetricTraceTransport

noncomputable section

variable {Level : Type*}
variable {O : RHClose.GoldenEighth.GoldenOrbitFamily Level}

/-- The intrinsic affine golden shell reconstructed from the two stored scalar
wave values.  The generator has trace sign `-1`, matching `X^2 + X - 1`. -/
def scalarWaveShellFamily (G : GoldenPrimeWaveFamily O) :
    SignedGoldenShellFamily (Sigma O.Orbit) where
  traceSign := fun _ => -1
  traceSign_sq := by intro P; norm_num
  coeffI := fun P n =>
    affineIntercept (O.rootA P.1 P.2) (O.rootB P.1 P.2)
      (G.waveA P.1 P.2 n) (G.waveB P.1 P.2 n)
  coeffGolden := fun P n =>
    affineSlope (O.rootA P.1 P.2) (O.rootB P.1 P.2)
      (G.waveA P.1 P.2 n) (G.waveB P.1 P.2 n)

/-- The reconstructed affine coefficients recover the first scalar wave. -/
theorem scalarWaveShellFamily_reconstruct_waveA
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P) (n : ℕ) :
    (scalarWaveShellFamily G).coeffI ⟨P, i⟩ n +
        (scalarWaveShellFamily G).coeffGolden ⟨P, i⟩ n * O.rootA P i =
      G.waveA P i n := by
  exact affine_reconstruct_left (O.roots_ne P i)

/-- The reconstructed affine coefficients recover the second scalar wave. -/
theorem scalarWaveShellFamily_reconstruct_waveB
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P) (n : ℕ) :
    (scalarWaveShellFamily G).coeffI ⟨P, i⟩ n +
        (scalarWaveShellFamily G).coeffGolden ⟨P, i⟩ n * O.rootB P i =
      G.waveB P i n := by
  exact affine_reconstruct_right (O.roots_ne P i)

/-- At `q=2`, interpolation returns the identity polynomial: intercept zero
and golden-generator coefficient one. -/
theorem scalarWaveShellFamily_coefficients_two
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P) :
    (scalarWaveShellFamily G).coeffI ⟨P, i⟩ 2 = 0 ∧
      (scalarWaveShellFamily G).coeffGolden ⟨P, i⟩ 2 = 1 := by
  have h := affine_coefficients_unique (O.roots_ne P i)
    (a := 0) (b := 1)
    (valueA := O.rootA P i) (valueB := O.rootB P i)
    (by ring) (by ring)
  change
    affineIntercept (O.rootA P i) (O.rootB P i)
        (G.waveA P i 2) (G.waveB P i 2) = 0 ∧
      affineSlope (O.rootA P i) (O.rootB P i)
        (G.waveA P i 2) (G.waveB P i 2) = 1
  rw [G.waveA_two P i, G.waveB_two P i]
  exact ⟨h.1.symm, h.2.symm⟩

/-- At the ramified endpoint both conjugate waves equal the same sign, so the
reconstructed shell has that scalar intercept and zero golden part. -/
theorem scalarWaveShellFamily_coefficients_level
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P) :
    (scalarWaveShellFamily G).coeffI ⟨P, i⟩ (G.levelPrime P) =
        (G.endpointSign P i : ℝ) ∧
      (scalarWaveShellFamily G).coeffGolden ⟨P, i⟩ (G.levelPrime P) = 0 := by
  have h := affine_coefficients_unique (O.roots_ne P i)
    (a := (G.endpointSign P i : ℝ)) (b := 0)
    (valueA := (G.endpointSign P i : ℝ))
    (valueB := (G.endpointSign P i : ℝ))
    (by ring) (by ring)
  change
    affineIntercept (O.rootA P i) (O.rootB P i)
        (G.waveA P i (G.levelPrime P))
        (G.waveB P i (G.levelPrime P)) = (G.endpointSign P i : ℝ) ∧
      affineSlope (O.rootA P i) (O.rootB P i)
        (G.waveA P i (G.levelPrime P))
        (G.waveB P i (G.levelPrime P)) = 0
  rw [G.waveA_level P i, G.waveB_level P i]
  exact ⟨h.1.symm, h.2.symm⟩

/-- The `q=2` intrinsic shell is exactly the existing metric-covariant golden
generator. -/
theorem scalarWaveShellFamily_sourceAction_two
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P) :
    (scalarWaveShellFamily G).sourceAction ⟨P, i⟩ 2 =
      covariantGoldenOperator := by
  obtain ⟨hI, hG⟩ := scalarWaveShellFamily_coefficients_two G P i
  rw [SignedGoldenShellFamily.sourceAction, hI, hG]
  simp [scalarWaveShellFamily, signedCovariantShell,
    signedCovariantGoldenOperator]

/-- The ramified endpoint intrinsic shell is the scalar endpoint sign. -/
theorem scalarWaveShellFamily_sourceAction_level
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P) :
    (scalarWaveShellFamily G).sourceAction ⟨P, i⟩ (G.levelPrime P) =
      (G.endpointSign P i : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  obtain ⟨hI, hG⟩ := scalarWaveShellFamily_coefficients_level G P i
  rw [SignedGoldenShellFamily.sourceAction, hI, hG]
  simp [signedCovariantShell]

/-- The intrinsic operator trace is exactly the sum of the two stored scalar
wave values.  This is the operator form of one golden copy's contribution to
`goldenWaveTrace`. -/
theorem trace_scalarWaveShellFamily_sourceAction
    (G : GoldenPrimeWaveFamily O) (P : Level) (i : O.Orbit P) (n : ℕ) :
    Matrix.trace ((scalarWaveShellFamily G).sourceAction ⟨P, i⟩ n) =
      G.waveA P i n + G.waveB P i n := by
  let a := (scalarWaveShellFamily G).coeffI ⟨P, i⟩ n
  let b := (scalarWaveShellFamily G).coeffGolden ⟨P, i⟩ n
  have hA : a + b * O.rootA P i = G.waveA P i n :=
    scalarWaveShellFamily_reconstruct_waveA G P i n
  have hB : a + b * O.rootB P i = G.waveB P i n :=
    scalarWaveShellFamily_reconstruct_waveB G P i n
  have hsum : O.rootA P i + O.rootB P i = -1 :=
    (ClassicalRH.WickFunctionalEquation.orbit_a_vieta
      (O.rootA P i) (O.rootB P i)
      (O.rootA_spec P i) (O.rootB_spec P i) (O.roots_ne P i)).1
  change Matrix.trace (signedCovariantShell (-1) a b) = _
  have htrace : Matrix.trace (signedCovariantShell (-1) a b) = 2 * a - b := by
    simp [signedCovariantShell, signedCovariantGoldenOperator,
      covariantGoldenOperator, Matrix.trace, Fin.sum_univ_two]
    ring
  rw [htrace]
  linear_combination hA + hB - b * hsum

/-- Summing the intrinsic traces over every orbit copy recovers the stored
golden-wave trace with multiplicity. -/
theorem sum_trace_scalarWaveShellFamily_sourceAction
    (G : GoldenPrimeWaveFamily O) (P : Level) (n : ℕ) :
    letI := G.orbitFintype P
    (∑ i : O.Orbit P,
      Matrix.trace ((scalarWaveShellFamily G).sourceAction ⟨P, i⟩ n)) =
      goldenWaveTrace G P n := by
  letI := G.orbitFintype P
  simp_rw [trace_scalarWaveShellFamily_sourceAction]
  rfl

/-! ## Composition with the existing metric packet embedding -/

/-- For a realized metric packet, compression of the actual ambient Hecke
operator has exactly the trace stored by the two scalar waves. -/
theorem orbit_metricCompression_trace_eq_waveA_add_waveB
    (G : GoldenPrimeWaveFamily O)
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (i : O.Orbit P) (n : ℕ) :
    Matrix.trace
        (metricCompression
          (RHClose.HeckeEnergyGram.normGram (T.metric P))
          (realHeckeMatrix (G.tower P) n) (T.packet P i).embed) =
      G.waveA P i n + G.waveB P i n := by
  calc
    Matrix.trace
        (metricCompression
          (RHClose.HeckeEnergyGram.normGram (T.metric P))
          (realHeckeMatrix (G.tower P) n) (T.packet P i).embed) =
        Matrix.trace
          ((scalarWaveShellFamily G).sourceAction ⟨P, i⟩ n) := by
            exact trace_metricCompression_eq _ _ _ _
              (T.packet P i).isometry ((T.packet P i).intertwines n)
    _ = G.waveA P i n + G.waveB P i n :=
      trace_scalarWaveShellFamily_sourceAction G P i n

/-- Summing the compressed ambient packet traces over every orbit copy gives
the exact `goldenWaveTrace` used by the existing photon/golden/complement
decomposition. -/
theorem sum_orbit_metricCompression_trace_eq_goldenWaveTrace
    (G : GoldenPrimeWaveFamily O)
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (n : ℕ) :
    letI := G.orbitFintype P
    (∑ i : O.Orbit P,
      Matrix.trace
        (metricCompression
          (RHClose.HeckeEnergyGram.normGram (T.metric P))
          (realHeckeMatrix (G.tower P) n) (T.packet P i).embed)) =
      goldenWaveTrace G P n := by
  letI := G.orbitFintype P
  simp_rw [orbit_metricCompression_trace_eq_waveA_add_waveB]
  rfl

/-- The existing photon/golden/complement decomposition with its golden term
realized as the sum of compressed ambient packet traces. -/
theorem waveTrace_eq_photon_add_compressedGolden_add_complement
    (G : GoldenPrimeWaveFamily O)
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) {Q : ℕ} (hQ : Q ∈ primeWaveSupport (G.levelPrime P)) :
    waveTrace (G.tower P) Q =
      wavePhotonEigenvalue (G.levelPrime P) Q +
        (letI := G.orbitFintype P
         ∑ i : O.Orbit P,
          Matrix.trace
            (metricCompression
              (RHClose.HeckeEnergyGram.normGram (T.metric P))
              (realHeckeMatrix (G.tower P) Q) (T.packet P i).embed)) +
        G.complementTrace P Q := by
  rw [waveTrace_eq_photon_add_golden_add_complement G P hQ]
  rw [sum_orbit_metricCompression_trace_eq_goldenWaveTrace G T P Q]

/-- Weighted finite-wave form of the source-coupled decomposition.  Every
base prime `Q ≤ P` is retained and every orbit copy is counted with its actual
multiplicity. -/
theorem finite_waveTrace_eq_photon_add_compressedGolden_add_complement
    (G : GoldenPrimeWaveFamily O)
    (T : GoldenPrimeMetricTraceFamily G (scalarWaveShellFamily G))
    (P : Level) (c : ℕ → ℝ) :
    ∑ Q ∈ primeWaveSupport (G.levelPrime P),
        c Q * waveTrace (G.tower P) Q =
      (∑ Q ∈ primeWaveSupport (G.levelPrime P),
        c Q * wavePhotonEigenvalue (G.levelPrime P) Q) +
      (∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q *
        (letI := G.orbitFintype P
         ∑ i : O.Orbit P,
          Matrix.trace
            (metricCompression
              (RHClose.HeckeEnergyGram.normGram (T.metric P))
              (realHeckeMatrix (G.tower P) Q) (T.packet P i).embed))) +
      ∑ Q ∈ primeWaveSupport (G.levelPrime P),
        c Q * G.complementTrace P Q := by
  calc
    ∑ Q ∈ primeWaveSupport (G.levelPrime P),
        c Q * waveTrace (G.tower P) Q =
      ∑ Q ∈ primeWaveSupport (G.levelPrime P), c Q *
        (wavePhotonEigenvalue (G.levelPrime P) Q +
          (letI := G.orbitFintype P
           ∑ i : O.Orbit P,
            Matrix.trace
              (metricCompression
                (RHClose.HeckeEnergyGram.normGram (T.metric P))
                (realHeckeMatrix (G.tower P) Q) (T.packet P i).embed)) +
          G.complementTrace P Q) := by
            apply Finset.sum_congr rfl
            intro Q hQ
            rw [waveTrace_eq_photon_add_compressedGolden_add_complement
              G T P hQ]
    _ = _ := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

#print axioms scalarWaveShellFamily_reconstruct_waveA
#print axioms scalarWaveShellFamily_reconstruct_waveB
#print axioms scalarWaveShellFamily_coefficients_two
#print axioms scalarWaveShellFamily_coefficients_level
#print axioms scalarWaveShellFamily_sourceAction_two
#print axioms scalarWaveShellFamily_sourceAction_level
#print axioms trace_scalarWaveShellFamily_sourceAction
#print axioms sum_trace_scalarWaveShellFamily_sourceAction
#print axioms orbit_metricCompression_trace_eq_waveA_add_waveB
#print axioms sum_orbit_metricCompression_trace_eq_goldenWaveTrace
#print axioms waveTrace_eq_photon_add_compressedGolden_add_complement
#print axioms finite_waveTrace_eq_photon_add_compressedGolden_add_complement

end

end RHClose.GoldenWaveShellBridge
