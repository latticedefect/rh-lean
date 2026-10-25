# =============================================================================
# 28_spectral_action_four_forces.sage
# Connes spectral-action route across the FOUR FORCES B_q, q in {2,3,5,7}.
# (Tom: "B3, b5, b7?")  For each Hecke frequency:
#   - real structure J=W:  W^2=I, [W, T_q]=0  (does it survive every force?)
#   - Seeley-DeWitt a_{2n} = non-backtracking walk counts N_B{2n} of D=T_q,
#     general-q polynomials p_2=B^2-qI, p_4=B^4-3qB^2+q^2 I,
#     p_6=B^6-5qB^4+6q^2 B^2-q^3 I  =>
#       a_2 = sig2 - q*dim         (EINSTEIN-HILBERT at force q)
#       a_4 = sig4 - 3q*sig2 + q^2*dim
#       a_6 = sig6 - 5q*sig4 + 6q^2*sig2 - q^3*dim
#   - Krein index n+-n- (the signature/curvature at force q)
#   - cross-check vs Weyl-Ricci R(q)=q^2-3q+1+Norm(a_q) (11.6.5): {-2,0,12,34}
#
# DATE: 2026-06-30
# =============================================================================

from sage.all import *

print("=" * 72)
print(" SPECTRAL ACTION ACROSS THE FOUR FORCES  B_q,  q in {2,3,5,7}")
print("=" * 72)

M = BrandtModule(167)
N = M.dimension()
W = M.hecke_matrix(167)
forces = {2: "EM", 3: "YM/strong", 5: "weak", 7: "gravity"}
FCnames = {15: "H(167)", 20: "sig1*S", 12: "Z_A", 8: "rank E8", 6: "Z_B",
           34: "sig3", 0: "RICCI-FLAT", -2: "-q", 38: "", 144: "Z_A^2"}

def fc(v):
    return FCnames.get(int(v), "")

print("\n(A) REAL STRUCTURE J=W survives every force?  W^2=I and [W,T_q]=0")
print("-" * 60)
print("  W^2 = I ? %s" % (W*W == identity_matrix(QQ, N)))
for q in [2, 3, 5, 7]:
    Tq = M.hecke_matrix(q)
    comm = W*Tq - Tq*W
    print("  q=%d (%-9s): [W, T_q] = 0 ? %s" %
          (q, forces[q], comm == 0))

print("\n(B) SEELEY-DEWITT a_{2n} (EINSTEIN-HILBERT a_2) per force")
print("-" * 60)
print("  %3s %-9s | %5s %6s %7s | %6s %6s %6s" %
      ("q", "force", "sig2", "sig4", "sig6", "a_2(EH)", "a_4", "a_6"))
rows = {}
for q in [2, 3, 5, 7]:
    Tq = M.hecke_matrix(q)
    T2 = Tq*Tq; T4 = T2*T2; T6 = T4*T2
    s2, s4, s6 = T2.trace(), T4.trace(), T6.trace()
    a2 = s2 - q*N
    a4 = s4 - 3*q*s2 + q**2*N
    a6 = s6 - 5*q*s4 + 6*q**2*s2 - q**3*N
    rows[q] = (s2, s4, s6, a2, a4, a6)
    print("  %3d %-9s | %5d %6d %7d | %4d %-3s %6d %6d" %
          (q, forces[q], s2, s4, s6, a2, fc(a2), a4, a6))

print("\n(C) KREIN INDEX (signature/curvature) and Weyl-Ricci R(q) per force")
print("-" * 60)
print("  %3s %-9s | %3s %3s %5s | %-10s | %s" %
      ("q", "force", "n+", "n-", "index", "Weyl-Ricci", "a_2(EH)"))
# Weyl-Ricci R(q) = (q^2-3q+1) + Norm(a_q), Norm = orbit-a block determinant (computed, not hardcoded)
B2m = M.hecke_matrix(2)
Vg = (B2m*B2m + B2m - identity_matrix(QQ, N)).right_kernel().basis_matrix().transpose()
Rqs = {q: (q**2 - 3*q + 1)
          + ((Vg.transpose()*Vg).inverse() * Vg.transpose() * M.hecke_matrix(q) * Vg).det()
       for q in [2, 3, 5, 7]}
for q in [2, 3, 5, 7]:
    Tq = matrix(RDF, M.hecke_matrix(q))
    evs = Tq.eigenvalues()
    npos = sum(1 for e in evs if e.real() > 1e-7)
    nneg = sum(1 for e in evs if e.real() < -1e-7)
    a2 = rows[q][3]
    print("  %3d %-9s | %3d %3d %5d | R(%d)=%-4d %s | a_2=%d %s" %
          (q, forces[q], npos, nneg, npos-nneg, q, Rqs[q],
           fc(Rqs[q]), a2, fc(a2)))

print("=" * 72)
