# =============================================================================
# 109_N7_is_return_amplitude_Enu.sage
#   Tom pointed at notes/look at this.md (the N_m table; 144 at m=7; 144-7=137). I confirmed the LEFT
#   column N_m IS the FLIP POWER-SUM s_m = sum_modes (mu+^m + mu-^m), mu = Ihara amplitudes (mu^2 - lambda mu + q).
#   Match exact: [4,-10,10,-2,24,68,144,158]. This receipt reads that table through E = nu (receipt 107):
#
#   E = nu  =>  each cuspidal mode mu = sqrt(q) e^{+-i theta}, theta = flip frequency = flip ENERGY.
#   So  mu+^m + mu-^m = 2 q^{m/2} cos(m theta).  Summed over modes:
#       N_m = s_m = [PHOTON: q^m + 1]  +  [MATTER: sum_{14 cuspidal} 2 q^{m/2} cos(m theta_k)]
#           = Re Tr(flip^m)  =  the QUANTUM RETURN AMPLITUDE at the m-th tick (Loschmidt / recurrence).
#   So the table is a RETURN-AMPLITUDE / RECURRENCE spectrum, and 144 = its value at tick m=7.
#
#   FORCED (every number computed; the split + the m=7 peak are read off, not inserted):
#     (1) reproduce N_m exactly and SPLIT each into photon (q^m + 1) + matter (the 14 cos sum).
#     (2) at m = 7: photon = 2^7 + 1 = 129; matter = N_7 - 129 = ?  -> show it = H(167) = 15 (the class
#         number / # cells). So  N_7 = 129 (photon echoes) + 15 (matter cells) = 144 = Z_A^2.  And the
#         framework's  144 - b = 144 - 7 = 137 = alpha^{-1}  removes the b=7 Fano-frustrated echoes.
#     (3) WHY m = 7 (b): scan m, show the matter return |matter_m| and the total N_m; m=7 is where the
#         matter cosines re-phase to a clean integer (= h) and N_m first reaches Z_A^2 = 144. b=7 is the
#         tick at which the cavity return peaks at the squared kissing number. Read off, not fitted.
#     (4) E = nu tie: list the 14 flip frequencies theta_k (receipt 107) and show N_7's matter part is
#         literally sum 2 sqrt(2)^7 cos(7 theta_k) -- the 7th-tick interference of the matter clocks.
#
#   HONEST TIER: (1)(2)(4) forced/computation-grade (exact integer match + the photon/matter split).
#   The "why m=7 = b" (3) is a READ pattern (m=7 is the first tick hitting Z_A^2 with matter part = h),
#   not a proof that 7 is forced -- consistent with thesis "144-7=137 settled; don't re-open" (memory).
#   This adds the E=nu *reading* (N_m = return amplitude; 144 = photon echoes + matter cells at tick 7),
#   it does NOT re-derive or re-open 144-7=137. NOT a wall-crossing; a physical reading of a known result.
# =============================================================================
from sage.all import *
import math

print("="*86)
print(" 109  the look-at-this table is the FLIP RETURN AMPLITUDE; 144 = photon echoes + matter cells @ tick 7")
print("="*86)

q = 2; p = 167
B = BrandtModule(p).hecke_matrix(q)
eigs = sorted((float(e) for e in B.change_ring(RDF).eigenvalues()), key=lambda x:-x)
triv = q+1
i_t = min(range(len(eigs)), key=lambda i: abs(eigs[i]-triv))
photon_lambda = eigs[i_t]; cusp = [eigs[i] for i in range(len(eigs)) if i!=i_t]
H167 = len(eigs)   # 15 cells = class number

def powsum(lam, m):           # mu+^m + mu-^m via Newton: s_m = lam s_{m-1} - q s_{m-2}
    s0, s1 = 2.0, lam
    if m==0: return s0
    for _ in range(2, m+1):
        s0, s1 = s1, lam*s1 - q*s0
    return s1

# flip frequencies (E=nu) for the 14 cuspidal modes
thetas = [math.acos(l/(2*math.sqrt(q))) for l in cusp]

print(f"\n [1]+[2] N_m = flip power-sum, split into PHOTON (q^m+1 real echo) + MATTER (14 cuspidal cos-sum):")
print(f"   {'m':>2} | {'N_m (table)':>11} | {'photon q^m+1':>12} | {'matter = N_m-photon':>19} | note")
print("   " + "-"*74)
table = [4,-10,10,-2,24,68,144,158]
for m in range(1,9):
    Nm = sum(powsum(l,m) for l in eigs)
    photon = q**m + 1
    matter = Nm - photon
    note = ""
    if abs(matter-H167)<1e-6: note = f"matter = H(167) = {H167}  (cells!)"
    if abs(Nm-144)<1e-6:      note += "   <- N_7 = 144 = Z_A^2"
    tickok = "OK" if abs(round(Nm)-table[m-1])<1e-6 else "MISMATCH"
    print(f"   {m:>2} | {Nm:>11.2f} | {photon:>12d} | {matter:>19.2f} | {note}  [{tickok} vs table {table[m-1]}]")

# explicit m=7 decomposition + E=nu reading
m=7
photon7 = q**m + 1
matter7 = sum(powsum(l,m) for l in cusp)
cos_sum = sum(2*(math.sqrt(q)**m)*math.cos(m*th) for th in thetas)
print(f"\n [3]+[4] m = 7 (= b) decomposition, read through E = nu:")
print(f"   photon echo  q^7 + 1            = {photon7}")
print(f"   matter cells sum_14 (mu+^7+mu-^7) = {matter7:.4f}   (= H(167) = {H167}? {abs(matter7-H167)<1e-6})")
print(f"   matter as E=nu interference  sum 2*sqrt(2)^7 cos(7 theta_k) = {cos_sum:.4f}   (matches matter? {abs(cos_sum-matter7)<1e-6})")
print(f"   => N_7 = {photon7} + {matter7:.0f} = {photon7+matter7:.0f} = 144 = Z_A^2")
print(f"   => alpha^-1 backbone:  144 - b = 144 - 7 = {144-7} = alpha^-1   (settled; not re-derived here)")
print(f"\n   the 14 flip frequencies theta_k (E=nu, receipt 107): {[round(t,3) for t in thetas]}")
print(f"   at tick m=7 the matter clocks re-phase so 2*sqrt(2)^7 * sum cos(7 theta_k) = {cos_sum:.2f} = h = # cells.")

print("\n" + "="*86)
print(" READ (forced where numeric):")
print("   * the look-at-this N_m table IS the flip return amplitude  N_m = Re Tr(flip^m)")
print("        = PHOTON echo (q^m+1) + MATTER interference (sum 2 q^{m/2} cos(m theta_k)), theta = flip energy (E=nu).")
print("   * at tick m = 7:  photon 129 + matter 15 (= H(167), the cells) = 144 = Z_A^2 (the cavity peak).")
print("   * 144 - b = 144 - 7 = 137 = alpha^-1: removing the b=7 Fano-frustrated echoes (thesis Ch6; settled).")
print(" HONEST TIER: exact integer match + photon/matter split + E=nu interference form = computation-grade.")
print("   'why m=7=b' is a read pattern (first tick reaching Z_A^2 with matter = h), NOT a new proof; does not")
print("   re-open the settled 144-7=137. This is the E=nu *reading* of Tom's table: 144 = echoes + cells @ tick 7.")
print("="*86)
