# V119 proof status

## Actual-object Lean endpoints

- PhaseDifferential: exact original overlap phase (log q_k-log q_l)/8 and
  differential +F/(8q_kq_l) on nonzero profiles; profile-zero derivative control.
- PhaseCutoff and EscapeOscillation: globally smooth cutoff, escape field and
  localized oscillatory coefficients across profile zeros; Dphase(V)=chi.
- SphereRotations and SphereIntegration: actual coordinate isometries and
  sphere integration by parts, proved by differentiating measure invariance.
- RotationFrame: ordered coordinate directions reconstruct twice a tangent
  vector; diagonal directions vanish and escape coefficients include1/2.
- PairLocalization: actual localization error is at most the probability of
  ||F||<=2epsilon, uniformly bounded by C*(n^8*(2epsilon))^(1/3840).
- PairIntegration: for one absolute C>0, every n>=1, every noncolliding pair
  in the complete shell, every epsilon>0 and t!=0:

      ||pairOverlap n t k l|| <= C*(n^8*(2epsilon))^(1/3840)
                                + escapeCost(n,k,l,epsilon)/|t|.

  escapeCost is the integral of the absolute value of the exact real rotation-
  frame divergence. Continuity on the compact actual sphere proves its
  integrability. The integration identity and localization are proved, with
  no assumed IBP or decay input. This estimate is not uniform pair decay.

## Exact next analytic obligation

Prove an absolute K>0, independent of n,k,l,epsilon, such that all actual
complete-shell pairs at n>=1 and all 0<epsilon<=1 satisfy

      escapeCost(n,k,l,epsilon) <= K*epsilon^(-2).

Use the actual normalized profiles' identification as rotations of one fixed
polynomial to bound the needed derivatives uniformly, including the scalar
cutoff transition region. Separate per-pair compactness constants do not meet
this target. If proved, optimization with the verified exponent1/3840 should
give a pair bound proportional to (n^16/|t|)^(1/7681). This optimization and
the ensuing complete-shell/original-weight polylogarithmic limit are not yet
Lean theorems. Do not reuse the old stronger paper rate1/421.

## Discovery and RH boundaries

SignedCompressionGate proves that positive variance need not preserve order
under the actual cosine weights, even eventually. It supplies no signed upper
estimate. RegularizedMarginal proves the exact marginal integral. The full
sphere-energy and state-loss argument at epsilon=t^(-2/3) remains paper-level;
modular growing-degree checks remain exact external evidence.

The actual-height connection is preserved. Uniform transfer, an independent
signed same-height upper bound, and an actual-zeta implication with the exact
quantifiers remain separate open RH obligations. No statistics constitute proof.
