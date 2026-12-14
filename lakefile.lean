import Lake
open Lake DSL

/-! THE one pin of this workspace: Prove2me's default environment, Lean v4.33.1 / Mathlib 0df444a.
Every file verifies on the server exactly as it builds here. Change the pin only by a `bump/` branch. -/
package «rh» where
  leanOptions := #[⟨`autoImplicit, false⟩]

/-- Blueprint data generated from `@[blueprint]` annotations (hanwenzhu/LeanArchitect), tag matching the pin. -/
require LeanArchitect from git
  "https://github.com/hanwenzhu/LeanArchitect.git" @ "v4.33.1"

/-- leanblueprint's declaration checker (`leanblueprint checkdecls`), pinned. -/
require checkdecls from git
  "https://github.com/PatrickMassot/checkdecls.git" @ "3d425859e73f"

/-- Mathlib last, so its dependency pins take precedence (Lake's advice). -/
require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

/-- Prove2me workspace tactics (`p2m_exact_reverting`, `#p2m_type_eq`, namespace plumbing), verbatim from
anthropics/fermats-last-theorem `P2M/Util.lean` (Apache-2.0, see LICENSE.flt-tools). -/
lean_lib «P2M» where
  globs := #[.andSubmodules `P2M]

/-- Kernel-checked data from `compute/` (`decide`/`rfl` only). -/
lean_lib «Certificates» where
  globs := #[.andSubmodules `Certificates]

/-- Vendored source modules (Tom 2026-11-01: "yeah please here"): each plan module laid out at Gate A, compiled once,
minus the declarations frozen in Definitions/; a Solution may import it and point at the compiled theorem
(scripts/pipeline/vendor.py). -/
lean_lib «Vendor» where
  globs := #[.andSubmodules `Vendor]

lean_lib «Definitions» where
  globs := #[.andSubmodules `Definitions]

/-- grh-compact's cone of `sphericalCompat_std` (lsernau/grh-lean @72fead10, `grh-compact/src`, Apache-2.0), under its own
module names `Lib.*`, repaired for this pin with `-- PORT:` lines (Tom 2026-12-13: the ports in their own libraries, built
only when targeted). Options are grh-compact's lakefile's. Notes: intake/raw/plans_2026-12-13/rho_delta/NOTES.md.
Since 2026-12-14 the whole proof (`New.*`, `Statements`; Tom: "copy it over the parts and just port it", "just fix the
errors"). Notes: intake/raw/plans_2026-12-14/grh_full_port/NOTES.md. -/
lean_lib «GrhCompact» where
  srcDir := "Ports/GrhCompact"
  globs := #[.submodules `Lib, .submodules `New, .one `Statements]
  leanOptions := #[⟨`autoImplicit, false⟩, ⟨`relaxedAutoImplicit, false⟩, ⟨`maxSynthPendingDepth, (3 : Nat)⟩,
    ⟨`maxHeartbeats, (4000000 : Nat)⟩]
  moreLeanArgs := #["--tstack=400000"]

/-- OpenAI's ERH proof (openai/math @0a7d702b, `lean/`, Apache-2.0), under its own module names `OAI.*`, repaired for
this pin with `-- PORT:` lines (Tom 2026-12-13: the ports in their own libraries, built only when targeted). Options are
theirs. Notes: intake/raw/plans_2026-12-12/openai_erh/port/NOTES.md. -/
lean_lib «OAIPort» where
  srcDir := "Ports/OpenaiErh"
  globs := #[.submodules `OAI]
  leanOptions := #[⟨`autoImplicit, false⟩]
  moreLeanArgs := #["--tstack=400000"]


lean_lib «Theorems» where
  globs := #[.andSubmodules `Theorems]

@[default_target]
lean_lib «Solutions» where
  globs := #[.andSubmodules `Solutions]

/-- The axiom gate (Gate C): `#guard_msgs` on `#print axioms RH.riemann_hypothesis`. Fails until the root closes on the
three standard axioms; explicit target until then, then default. An executable, not a library, so that
`leanblueprint checkdecls` (which imports every library root) does not import it. -/
lean_exe «FinalCheck» where
  root := `FinalCheck
