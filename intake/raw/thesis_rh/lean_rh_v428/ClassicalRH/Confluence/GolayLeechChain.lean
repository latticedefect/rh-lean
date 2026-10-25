import SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.LeechIsometry
import SpherePacking.Dim24.Uniqueness.BS81.CodingTheory.GolayConcrete

/-!
# `GolayLeechChain` — the formal Golay → Leech chain

Wraps `SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.LeechIsometry` (+
`CodingTheory.GolayConcrete`): the formal Golay→Leech chain — the package
ancestor of receipt 145's Sage build (golden Leech via Golay); the golden
program's formal ground.

Import audit (per-theorem, all `public structure`/`public theorem`,
accessible directly — the defining file `LeechIsometry.lean` `public import`s
`LatticeL`, `LeechLattice.Defs`, `CodingTheory.GolayConcrete`,
`Thm15.Lemma20.ContainsDn`, `Thm14.Package`, `Shell4.Basic` and
`ShellToLeechLattice`, so all referenced types resolve transitively from the
one import):
* `CodeFromLattice` re-exports the package's `public structure CodeFromLattice`
  via `abbrev` — a package of coding-theoretic data (length-24 binary code
  with Golay parameters: `code`, `linear`, `minDist_ge : 8 ≤ minDist code`,
  `card_le : Set.ncard code ≤ 2^12`, `isGolay`) associated to a lattice
  `L : Submodule ℤ ℝ²⁴`.
* `golay_code_exists` re-exports `exists_codeFromLattice` verbatim — the
  extended binary Golay code witnesses `Nonempty (CodeFromLattice L)` for
  every `L`.
* `equality_case_lattice_is_leech` re-exports `latticeL_isometric_leech`
  verbatim — in the dimension-24 Cohn–Elkies equality case, `latticeL C` is
  linearly isometric to `LeechLattice`.
* `equality_case_shell_is_leech_minvectors` re-exports
  `latticeShell4_eq_leech_min_vectors` verbatim — the norm-4 shell
  `latticeShell4 C` is carried by a linear isometry onto the Leech minimal
  vectors (`‖x‖² = 4`).
-/

namespace ClassicalRH.Confluence.GolayLeechChain

noncomputable section

open scoped RealInnerProductSpace

local notation "ℝ²⁴" => EuclideanSpace ℝ (Fin 24)

/-- **A code-from-lattice package**: a length-24 binary code with Golay
parameters (`minDist ≥ 8`, `|code| ≤ 2¹²`, `IsExtendedBinaryGolayCode`)
associated to a lattice `L` (package `LeechIsometry.CodeFromLattice`). -/
abbrev CodeFromLattice (L : Submodule ℤ ℝ²⁴) : Type :=
  SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.CodeFromLattice L

/-- **The Golay code witnesses `CodeFromLattice`**: every lattice `L`
admits a `CodeFromLattice L` package, via the concrete extended binary
Golay code (package `exists_codeFromLattice`). -/
theorem golay_code_exists (L : Submodule ℤ ℝ²⁴) : Nonempty (CodeFromLattice L) :=
  SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.exists_codeFromLattice L

/-- **The equality-case lattice IS the Leech lattice**: in the dimension-24
Cohn–Elkies equality case, `latticeL C` is linearly isometric to
`LeechLattice` (package `latticeL_isometric_leech`). -/
theorem equality_case_lattice_is_leech
    (C : Set ℝ²⁴) (h : SpherePacking.Dim24.Uniqueness.BS81.Thm14.EqCase24Pkg C)
    (hDn : SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24) :
    ∃ e : ℝ²⁴ ≃ₗᵢ[ℝ] ℝ²⁴,
      e '' (SpherePacking.Dim24.Uniqueness.BS81.latticeL C : Set ℝ²⁴) =
        (SpherePacking.Dim24.LeechLattice : Set ℝ²⁴) :=
  SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.latticeL_isometric_leech C h hDn

/-- **The equality-case shell IS the Leech minimal vectors**: the norm-4
shell `latticeShell4 C` is carried by a linear isometry onto the Leech
norm-4 shell (the minimal vectors, `‖x‖² = 4`) (package
`latticeShell4_eq_leech_min_vectors`). -/
theorem equality_case_shell_is_leech_minvectors
    (C : Set ℝ²⁴) (h : SpherePacking.Dim24.Uniqueness.BS81.Thm14.EqCase24Pkg C)
    (hDn : SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma20.ContainsDn C 24) :
    ∃ e : ℝ²⁴ ≃ₗᵢ[ℝ] ℝ²⁴,
      e '' (SpherePacking.Dim24.Uniqueness.BS81.latticeShell4 C) =
        {x : ℝ²⁴ | x ∈ (SpherePacking.Dim24.LeechLattice : Set ℝ²⁴) ∧ ‖x‖ ^ 2 = (4 : ℝ)} :=
  SpherePacking.Dim24.Uniqueness.BS81.Thm15.Lemma21.latticeShell4_eq_leech_min_vectors C h hDn

end

end ClassicalRH.Confluence.GolayLeechChain
