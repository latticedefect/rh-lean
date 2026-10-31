-- NEW statement (no source): written 2026-10-26 for Gate A from dag/plans/2026-10-26_lean_candidates.md item 4;
-- mathematics fixed by compute/receipts/2026-10-26_sector_split/RESULTS.md (Λ⁺ = Re Λ_S, Λ⁻ = i·Im Λ_S on Re s = 1;
-- the sign convention D_Lean = −D_Sage); statement only, by sorry. Not generated: there is no source declaration;
-- a solution will need one.
import Architect
import P2M.Util
import Solutions.S_RH_CMStrip_StripLevel_Lam_re_im_on_line
import Definitions.Def_RH_Theta
import Definitions.Def_RH_CMStrip_StripLevel
import Definitions.Def_RH_CMStrip_Lam
import Mathlib.Data.Complex.Basic

namespace RH

noncomputable section
open Complex

namespace CMStrip
open CMWindow Theta

variable {Tg : StripTarget}

namespace StripLevel

variable (L : StripLevel Tg)

/-- **The two Fricke sectors are the real and imaginary parts of `Λ_S` on the level's line.** For every strip level
`L` and real `t`, at `s = 1 + i t`, with `Λ_S = L.Lam = completed L.coeff L.D L.q` and
`Λ_D = completed L.D L.coeff L.q` (the dual's completed function in the Lean's convention):
`(Λ_S(s) − Λ_D(s))/2 = Re Λ_S(s)` and `(Λ_S(s) + Λ_D(s))/2 = i · Im Λ_S(s)`.

*Convention.* In the Lean `Λ_S(s) = −Λ_D(2 − s)` identically (`completed_swap`); the Sage runs store the dual with the
opposite sign, `D_Sage = −L.D`, so `Λ_{D,Sage} = −Λ_D` and the receipts' sectors `Λ± = (Λ_S ± Λ_{D,Sage})/2` are
`Λ⁺ = (Λ_S − Λ_D)/2` and `Λ⁻ = (Λ_S + Λ_D)/2` here. No hypothesis: the level coefficients are real by construction
(`Level.coeff = Σ_f w_f λ_f` with real `w_f, λ_f`), the dual theta function is real on `(0, ∞)` by the field `fricke`,
so `Λ_S(s̄) = conj Λ_S(s)`, and `2 − s = s̄` on `Re s = 1`. -/
@[blueprint "thm:cmstrip-striplevel-lam-re-im-on-line"]
theorem Lam_re_im_on_line (t : ℝ) :
    (L.Lam (1 + t * I) - completed L.D L.coeff L.q (1 + t * I)) / 2 = ((L.Lam (1 + t * I)).re : ℂ) ∧
      (L.Lam (1 + t * I) + completed L.D L.coeff L.q (1 + t * I)) / 2 =
        I * ((L.Lam (1 + t * I)).im : ℂ) := by p2m_exact_reverting @P2MW.S_RH_CMStrip_StripLevel_Lam_re_im_on_line.solution

end StripLevel

end CMStrip

end

end RH
