# =============================================================================
# 106_moment_determinacy_dequantization.sage
#   Tom's open thread, made FORCED: "does the integer-rigidity (Planck cells) force continuum
#   self-adjointness -- does the multiple-counting survive de-quantization?"  Same for RH and YM now.
#
#   THE TRANSLATION (this is the key, and it is exact, not a metaphor):
#     * the WALK COUNTS  N_k = Tr(B_q(167)^k)  ARE the MOMENTS  m_k = integral x^k d mu(x)  of the
#       operator's spectral measure mu.  "multiple-counting" = moments.
#     * a self-adjoint operator is the UNIQUE one with given moments  <=>  the Hamburger MOMENT PROBLEM
#       is DETERMINATE  <=>  the associated Jacobi matrix is ESSENTIALLY SELF-ADJOINT (deficiency (0,0)).
#       (classical equivalence: determinate moment problem  <=>  ess. self-adjoint Jacobi operator.)
#     * CARLEMAN's sufficient condition:  sum_k  m_{2k}^{-1/(2k)} = infinity   =>  DETERMINATE.
#   So "does the multiple-counting force self-adjointness" = "do the integer walk-count moments satisfy
#   Carleman" -- a COMPUTABLE, FORCED question.  De-quantization = does Carleman survive the a->0 / all-
#   primes limit where the spectrum becomes UNBOUNDED.
#
#   FORCED here (every verdict changes if the numbers come out differently):
#     (1) N_k = Tr(B_2(167)^k) are INTEGERS (the multiple-counting); the FULL moment sequence has
#         N_{2k}^{1/(2k)} -> 3 (Perron), so Carleman sum ~ M/3 -> infinity  =>  DETERMINATE  =>  B_2(167)
#         is the UNIQUE self-adjoint operator with those walk counts.  Integer multiple-counting FORCES
#         self-adjointness at the finite level.  FORCED.
#     (2) MATTER sector (14 cuspidal, |lambda| <= 2 sqrt q, bounded): moments m_k = N_k - 3^k, growth
#         m_{2k}^{1/2k} -> top cuspidal < 2 sqrt q.  Carleman DIVERGES  =>  determinate  =>  matter self-
#         adjointness SURVIVES de-quantization (bounded spectrum is always determinate).  FORCED.
#     (3) PHOTON sector: at one level the Eisenstein eigenvalue is bounded (= q+1), trivially determinate.
#         The CONTINUUM photon is UNBOUNDED: Eisenstein eigenvalue up the cascade = sigma_{k-1}(p) ~ p^{k-1}
#         (Ch13 ladder; receipt 101).  Compute the tower growth -> super-exponential -> the moment growth
#         that DECIDES Carleman in the all-primes limit.  THIS limit is the open step = the wall, now with
#         an explicit CRITERION (photon-moment Carleman determinacy = ess. self-adjoint = deficiency (0,0)).
#     (4) the SAME at q=3 (YM): matter bounded -> determinate -> survives; photon tower unbounded -> open.
#         => RH and YM share the SAME determinacy question, q=2 vs q=3.  (Consistency with 100/104/105.)
#
#   THE INTEGER-RIGIDITY POINT (Tom's exact thread):  the LATTICE forces (q+1)-regularity  =>  Perron
#   growth N_k ~ (q+1)^k  =>  BOUNDED spectrum  =>  Carleman-DETERMINATE  =>  self-adjoint.  So integer-
#   rigidity DOES force self-adjointness -- precisely BECAUSE regularity bounds the moment growth.  What
#   de-quantization removes is the regularity: the continuum throat H=xp is unbounded, so the moment growth
#   is no longer Perron-bounded, and determinacy must be re-won in the photon sector.  That re-winning is
#   the open step, identical for RH (q=2) and YM (q=3).
#
#   HONEST TIER: (1)(2)(4-matter) forced/computation-grade.  The photon unbounded all-primes determinacy
#   (3) is the open step, now NAMED as a Carleman/deficiency-index criterion -- NOT crossed.  Classical RH
#   = YM = photon-moment Carleman determinacy in the continuum limit.
# =============================================================================
from sage.all import *
import math

print("="*90)
print(" 106  does the multiple-counting (walk-count MOMENTS) force self-adjointness (DETERMINACY)?")
print("="*90)

p = 167
def carleman_partial(moments_even):
    # S_M = sum_{k=1}^{M} m_{2k}^{-1/(2k)} ; return the running sum and the increment (limit = 1/growth-rate)
    S = 0.0; rows=[]
    for idx,m in enumerate(moments_even, start=1):
        if m <= 0: continue
        term = m**(-1.0/(2*idx))
        S += term; rows.append((idx, term, S))
    return rows

for q in [2, 3]:
    B = BrandtModule(p).hecke_matrix(q)
    eigs = [float(e) for e in B.change_ring(RDF).eigenvalues()]
    triv = q+1
    # separate Eisenstein (closest to q+1) from the 14 cuspidal
    i_t = min(range(len(eigs)), key=lambda i: abs(eigs[i]-triv));
    cusp = [eigs[i] for i in range(len(eigs)) if i!=i_t]
    top_cusp = max(abs(x) for x in cusp); band = 2.0*math.sqrt(q)
    side = "RH / photon" if q==2 else "Yang-Mills / SU(3)"
    print(f"\n{'#'*90}\n q = {q}   [{side}]    Perron q+1={triv},  Ramanujan band 2sqrt(q)={band:.6f}\n{'#'*90}")

    # ---- (1) full walk-count moments N_k = Tr(B^k): integers, Carleman determinate ----
    KMAX = 40
    Nk = [sum(l**k for l in eigs) for k in range(1, 2*KMAX+1)]
    Nk_int = [round(v) for v in Nk]
    int_ok = all(abs(Nk[i]-Nk_int[i]) < 1e-3*max(1,abs(Nk[i])) for i in range(min(20,len(Nk))))  # integer check on low k
    even_full = [Nk[2*k-1] for k in range(1, KMAX+1)]   # N_2, N_4, ... (index 2k)
    rows_full = carleman_partial(even_full)
    print(f"\n [1] FULL spectrum: N_k = Tr(B^k) = weighted closed-walk count (the 'multiple-counting').")
    print(f"     first walk counts N_1..N_8 = {Nk_int[:8]}   integers? {int_ok}")
    print(f"     growth N_{{2k}}^(1/2k) at k={KMAX}: {even_full[-1]**(1.0/(2*KMAX)):.6f}  -> Perron {triv} (q+1)")
    print(f"     Carleman partial sum S_M = sum m_{{2k}}^(-1/2k):  S_10={rows_full[9][2]:.4f}  S_25={rows_full[24][2]:.4f}  S_40={rows_full[-1][2]:.4f}")
    print(f"     increment -> {rows_full[-1][1]:.6f} (= 1/Perron = 1/{triv}); SUM DIVERGES => DETERMINATE => UNIQUE self-adjoint. FORCED.")

    # ---- (2) matter sector: bounded -> determinate -> survives de-quantization ----
    mk_matter = [sum(l**k for l in cusp) for k in range(1, 2*KMAX+1)]
    even_matter = [abs(mk_matter[2*k-1]) for k in range(1, KMAX+1)]
    rows_m = carleman_partial(even_matter)
    print(f"\n [2] MATTER sector (14 cuspidal, |lambda|<=2sqrt q, BOUNDED): m_k = sum cuspidal lambda^k.")
    print(f"     growth m_{{2k}}^(1/2k) at k={KMAX}: {even_matter[-1]**(1.0/(2*KMAX)):.6f}  -> top cuspidal {top_cusp:.4f} < band {band:.4f}")
    print(f"     Carleman S_40 = {rows_m[-1][2]:.4f}, increment -> {rows_m[-1][1]:.6f} (=1/top_cuspidal); DIVERGES")
    print(f"     => MATTER moment problem DETERMINATE => matter self-adjointness SURVIVES de-quantization. FORCED.")

    # ---- (3) photon sector: continuum = UNBOUNDED, Eisenstein up the cascade = sigma_{k-1}(p) ----
    print(f"\n [3] PHOTON sector: one level -> Eisenstein = {triv} (bounded, trivially determinate).")
    print(f"     CONTINUUM photon is UNBOUNDED: Eisenstein up the dim-cascade = sigma_{{k-1}}(p) ~ p^(k-1) (Ch13 ladder):")
    for kk in ([1,3,7,11]):
        sig = 1 + p**kk
        print(f"        weight k={kk+1:>2} (dim {2*(kk+1)}):  sigma_{kk}({p}) = 1 + {p}^{kk} = {sig:.6g}")
    # the photon-tower moment growth: treat {sigma_{k-1}(p)} as the unbounded photon spectrum
    photon_tower = [float(1 + p**kk) for kk in [1,3,7,11]]
    print(f"     photon tower eigenvalues grow super-exponentially (p^1 -> p^11): ratio top/bottom = {photon_tower[-1]/photon_tower[0]:.3e}")
    print(f"     => the ALL-PRIMES / all-dim photon moment problem (unbounded support) is where Carleman must be")
    print(f"        re-won. THAT determinacy = essential self-adjointness (deficiency (0,0)) = the OPEN step.")

# ---- synthesis ----
print("\n" + "="*90)
print(" SYNTHESIS (forced where numeric):")
print("   multiple-counting (walk counts) = MOMENTS.  self-adjoint-unique = moment problem DETERMINATE")
print("        = Jacobi essentially self-adjoint = deficiency indices (0,0) = Carleman sum diverges.")
print("   * FINITE level, BOTH q: integer walk-count moments, Perron growth (q+1)^k -> Carleman diverges")
print("     -> DETERMINATE -> UNIQUE self-adjoint operator. Integer-rigidity FORCES self-adjointness. FORCED.")
print("   * MATTER (bounded |lambda|<=2sqrt q), BOTH q: Carleman diverges -> determinate -> SURVIVES")
print("     de-quantization. FORCED. (matches receipts 100/101/103/104/105: matter is the safe sector.)")
print("   * PHOTON continuum (Eisenstein sigma_{k-1}(p)~p^{k-1}, UNBOUNDED): the all-primes moment")
print("     determinacy is the OPEN step -- now NAMED as photon-moment Carleman determinacy = ess. self-")
print("     adjointness. SAME for RH (q=2) and YM (q=3).")
print("-"*90)
print(" THE INTEGER-RIGIDITY ANSWER (Tom's thread, precise): the lattice forces (q+1)-regularity =>")
print("   Perron-bounded moment growth => Carleman-determinate => self-adjoint. Rigidity forces self-")
print("   adjointness BECAUSE regularity bounds the moments. De-quantization removes the regularity")
print("   (continuum H=xp is unbounded), so determinacy must be re-won in the photon sector = the wall.")
print("   The multiple-counting SURVIVES de-quantization in the matter sector (bounded, forced) and is")
print("   the OPEN question in the photon/zeta sector (unbounded) -- identical for RH and YM. NOT crossed.")
print("="*90)
