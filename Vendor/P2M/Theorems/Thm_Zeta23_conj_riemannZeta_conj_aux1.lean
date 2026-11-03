import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import P2M.Util
import Vendor.P2M.Sol.S_Zeta23_conj_riemannZeta_conj_aux1

open scoped Complex ComplexConjugate

theorem Zeta23_conj_riemannZeta_conj_aux1 (s : ℂ) (hs : 1 < s.re) :
    conj (riemannZeta (conj s)) = riemannZeta s := by p2m_exact_reverting @_root_.P2MW.S_Zeta23_conj_riemannZeta_conj_aux1.solution

