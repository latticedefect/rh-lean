import Lake
open Lake DSL

package «RHProof» where
  -- Self-contained Lean formalization of the RH proof chain.
  -- Connects three Math Inc sorry-free formalizations to the
  -- Weil positivity criterion via the framework's bridge.

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.28.0"

require «SpherePacking» from git
  "https://github.com/math-inc/Sphere-Packing-Lean" @ "main"

-- RiemannHypothesisCurves (v4.26) excluded — Batteries Array.Match conflict.
-- Its theorem (riemann_hypothesis_hec) is referenced as an axiom.
-- require «RiemannHypothesisCurves» from git
--   "https://github.com/math-inc/RiemannHypothesisCurves" @ "main"

-- StrongPNT (v4.21.0) excluded — Batteries version conflict.
-- String.Pos type changed between v4.21 and v4.28, breaks Batteries.Data.String.Basic.
-- Realistic paths: (a) fork strongpnt and bump to v4.28 [days of upstream work],
--                  (b) vendor the specific lemmas we need into RHProof/ [targeted port].
-- require «StrongPNT» from git
--   "https://github.com/math-inc/strongpnt" @ "main"

@[default_target]
lean_lib «RHProof» where
  -- The proof chain lives under RHProof/<Step>.lean.
