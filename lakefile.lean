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
  globs := #[.submodules `P2M]

/-- Kernel-checked data from `compute/` (`decide`/`rfl` only). -/
lean_lib «Certificates» where
  globs := #[.submodules `Certificates]

lean_lib «Definitions» where
  globs := #[.submodules `Definitions]

lean_lib «Theorems» where
  globs := #[.submodules `Theorems]

@[default_target]
lean_lib «Solutions» where
  globs := #[.submodules `Solutions]
