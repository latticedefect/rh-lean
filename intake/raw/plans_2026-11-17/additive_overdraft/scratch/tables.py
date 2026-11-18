"""Tables from run.jsonl (quick test). python3 tables.py run.jsonl > tables.md"""
import sys, json
from fractions import Fraction
rows = [json.loads(l) for l in open(sys.argv[1])]
key = lambda r: (r["x"], r["parity"], r["J"])
R = {key(r): r for r in rows}
xs = sorted({r["x"] for r in rows}, key=lambda s: float(Fraction(s)))
Js = sorted({r["J"] for r in rows}); Jh, Jl = Js[-1], Js[-2]
def dJ(x, par, k):
    return abs(R[(x, par, Jh)][k] - R[(x, par, Jl)][k])
print(f"# Residual map on rh-lean's exact form (J = {Jh}; in brackets |J{Jh} − J{Jl}|)\n")
print("## A. Additive (033): R = A − Σ_n d_n†d_n = Ar − ΣD_n + pole\n")
print("| x | √x = e^L | ψ½(x) = Σ_{n<x}Λ(n)n^{−1/2} | sector | bottom(A) | bottom(R) | bottom(R)/√x | bottom(R⊥) off pole | R on pole rep. | pole frac of bottom | edge frac (|y|>a/2) | occupancy of bottom |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|")
for x in xs:
    for par in (0, 1):
        r = R[(x, par, Jh)]
        s = "even (cosh)" if par == 0 else "odd (sinh)"
        print(f"| {x} | {r['sqrtx']:.3f} | {r['psi_half']:.3f} | {s} | {r['botA']:+.1e} | {r['botR']:+.4f} [{dJ(x,par,'botR'):.0e}] | "
              f"{r['botR']/r['sqrtx']:+.3f} | {r['botR_perp']:+.4f} [{dJ(x,par,'botR_perp'):.0e}] | {r['R_pole']:+.4f} [{dJ(x,par,'R_pole'):.0e}] | "
              f"{r['pole_frac']:.2f} | {r['edge_frac']:.2f} | {r['occ_of_bottom']:.3f} |")
print("\n## B. Each prime as its whole Euler factor\n")
print("Natural tail (the sections kernel `Ex` as it is): on level-x windows identical to A (the powers p^m ≥ x are invisible and "
      "their windowed squares are empty). On the line, one prime's factor `log p (1 − P_r(θ))` has least value "
      "`−2 log p · r/(1 − r)` at θ ≡ 0: the sum of all its powers' diagonals.\n")
print("Free far tail (Carathéodory–Toeplitz / Krein): the least constant diagonal δ with δ‖g‖² − T(g) ≥ 0 on the window is "
      "the top eigenvalue of the windowed prime operator T = −ΣPr; per prime δ_p, jointly δ_P. Then R_E = Ar + pole − Σδ_p, "
      "R_J = Ar + pole − δ_P.\n")
print("| x | sector | ψ½(x) (additive edge occ.) | Σ_p 2log p/(√p−1) (natural, line) | Σ_p δ_p (per prime) | δ_P (joint) | bottom(Ar + pole) | bottom(Ar) off pole | (Ar+pole) on pole rep. | bottom R_E | bottom R_J | R_J off pole | R_J on pole rep. |")
print("|---|---|---|---|---|---|---|---|---|---|---|---|---|")
for x in xs:
    for par in (0, 1):
        r = R[(x, par, Jh)]
        s = "even" if par == 0 else "odd"
        sp = sum(r["delta_p"].values()); dj = r["delta_joint"]
        print(f"| {x} | {s} | {r['psi_half']:.3f} | {r['euler_nat']:.3f} | {sp:.3f} | {dj:.3f} | {r['botS']:+.3f} | {r['botAr_perp']:+.3f} | "
              f"{r['S_pole']:+.3f} | {r['botS']-sp:+.3f} | {r['botS']-dj:+.3f} | {r['botAr_perp']-dj:+.3f} | {r['S_pole']-dj:+.3f} |")
print("\n## C. per-prime δ_p (even sector, J = %d)\n" % Jh)
for x in xs:
    r = R[(x, 0, Jh)]; ro = R[(x, 1, Jh)]
    print(f"- x = {x}: " + ", ".join(f"p={p}: {v:.3f} / {ro['delta_p'][p]:.3f}" for p, v in r["delta_p"].items()) + "  (even / odd)")
