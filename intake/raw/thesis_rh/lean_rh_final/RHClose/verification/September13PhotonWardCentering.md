# Photon Ward centering verification — 2026-09-13

## Result

`RHClose/PhotonWardCentering.lean` constructs an exact finite centering of the
complete coherent horizon wave.  It changes only the coefficient at `n = 1`,
where `T₁ = I`; every prime and nontrivial prime-power coefficient is unchanged.
The centered coherent Ward moment is exactly zero, and the resulting assembled
operator kills the all-ones photon vector.

## Serialized Lean check

```text
LEAN_NUM_THREADS=2 lake env lean -j2 -M6144 \
  -o .lake/build/lib/lean/RHClose/PhotonWardCentering.olean \
  -i .lake/build/lib/lean/RHClose/PhotonWardCentering.ilean \
  RHClose/PhotonWardCentering.lean
```

Result: exit code `0`.

The umbrella `RHClose.lean` import was subsequently checked with two threads
and a 12 GiB cap; it also exited `0`.

The five selected declarations printed exactly:

```text
[propext, Classical.choice, Quot.sound]
```

Declarations:

1. `completeHeckeOperator_photon_eigen`
2. `coherentHorizonOperator_photon_eigen`
3. `coherentCoefficient_centered_one`
4. `coherentHorizonWardMoment_centered`
5. `centeredCoherentHorizonOperator_kills_photon`

No full project or Gate build was run.  This proves the finite photon
cancellation constructor; it does not construct the simultaneous arithmetic
Jacquet--Langlands lift, identify the cuspidal trace with the FLT cut trace,
establish either continuum limit, or prove RH.
