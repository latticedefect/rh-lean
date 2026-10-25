# =============================================================================
# 55_affine_theta_reach_to_zeta.sage
#   The kharel2008 / affine-A1^(1) lever, tested honestly (Tom: "the answer is in the Lie algebra").
#   kharel2008: the string-theoretic modular forms are theta functions of QUADRATIC number fields
#   (the affine A1^(1) realization), and a higher-weight motive = a product of them, with RCFT unitarity
#   = a positivity. The framework's matter sectors live on quadratic fields: golden sqrt(5), CM sqrt(-167),
#   QED-loop sqrt(-3). The sharp question for ZETA: does the quadratic-field/affine structure REACH zeta,
#   or is zeta the degenerate trivial-character base of it?
#
#   TEST (all real Sage, no baked conclusion):
#   (1) For each framework quadratic field K, verify the Dedekind factorization  zeta_K(s) = zeta(s) * L(s, chi_K).
#       -> chi_K (nontrivial quadratic char) is the affine/dihedral/string part; zeta(s) is the SHARED factor.
#   (2) Show zeta(s) is the SAME trivial-character factor across ALL framework fields (the common base),
#       while L(s, chi_K) differs per field (carries the string structure).
#   (3) Build the actual genus-1 dihedral theta of Q(sqrt(-167)) (h=11) from reduced binary quadratic forms
#       -> the affine-A1^(1)-type theta form (kharel2008 Theta^k); report its raw vector counts.
#   Report the numbers; I write the verdict in chat from them.
# =============================================================================
from sage.all import (QuadraticField, kronecker_character, DirichletGroup, RR, CC,
                      BinaryQF_reduced_representatives, prime_range, ZZ, prod, ComplexField)

print("="*84)
print(" 55  does the affine/quadratic-field (kharel2008 A1^(1)) structure reach zeta? -- raw")
print("="*84)

C = ComplexField(60)
from sage.all import zeta as rzeta

# ---- (1)+(2) Dedekind factorization zeta_K = zeta * L(chi_K) for the framework's quadratic fields ----
fields = [(-167,"CM bridge"), (5,"golden orbit-a"), (-3,"QED-loop cubic")]
test_s = [C(2.0), C(3.0), C(C(0.5), C(14.134725))]   # incl. a point near zeta's first zero
print("\n (1) zeta_K(s) = zeta(s) * L(s, chi_K)?  residual |zeta_K - zeta*L| at sample s (real Sage):")
print("   field          disc   s                       |zeta_K - zeta*L(chi_K)|")
print("   " + "-"*72)
for d,name in fields:
    K = QuadraticField(d)
    D = K.discriminant()
    chi = kronecker_character(D)              # the quadratic character chi_K
    # zeta_K(s) = zeta(s) * L(s,chi_K) is the class-number-formula factorization for quadratic fields
    for s in test_s:
        zK = K.zeta_function()(s)
        z  = rzeta(s)
        L  = chi.lfunction()(s) if hasattr(chi,'lfunction') else None
        # use Sage Dirichlet L via the L-series of chi
        from sage.all import Dokchitser
        # build L(s,chi) numerically through the primitive Dirichlet character
        chi_prim = chi.primitive_character()
        Lval = chi_prim.lfunction()(s) if hasattr(chi_prim,'lfunction') else None
        try:
            resid = abs(complex(zK) - complex(z)*complex(Lval))
        except Exception as e:
            resid = f"(L eval n/a: {e})"
        print(f"   {name:<14} {int(D):>5}   {str(s.n(20)):<22}  {resid}")

print("\n (2) zeta(s) is the SAME factor for every field; L(s,chi_K) is what differs (carries the string part):")
for s in [C(2.0), C(3.0)]:
    print(f"   s={float(s.real()):.1f}:  zeta(s) = {complex(rzeta(s)):.8f}   (identical across all three fields above)")
    for d,name in fields:
        chi = kronecker_character(QuadraticField(d).discriminant()).primitive_character()
        try:
            Lv = complex(chi.lfunction()(s))
        except Exception:
            Lv = None
        print(f"        L(s,chi_{int(QuadraticField(d).discriminant())}) [{name}] = {Lv}")

# ---- (3) the actual dihedral theta of Q(sqrt(-167)) from reduced binary quadratic forms ----
print("\n (3) genus-1 theta of Q(sqrt(-167)): reduced binary quadratic forms of disc -167 (h should be 11):")
forms = BinaryQF_reduced_representatives(-167)
print(f"   number of reduced forms (class number h(-167)) = {len(forms)}")
print(f"   the forms: {[ (f[0],f[1],f[2]) for f in forms ]}")
# total theta (trivial character) = sum over forms of their representation numbers = zeta_K direction
NTERMS = 16
def form_counts(f, N):
    a,b,c = f[0],f[1],f[2]
    cnt = [0]*N
    R = 40
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            v = a*x*x + b*x*y + c*y*y
            if 0 <= v < N:
                cnt[v]+=1
    return cnt
tot = [0]*NTERMS
for f in forms:
    fc = form_counts(f, NTERMS)
    for i in range(NTERMS): tot[i]+=fc[i]
print(f"   trivial-character theta (sum of all classes), coeffs n=0..{NTERMS-1}:")
print(f"     {tot}")
print("   (n=0 term is 11 = one zero-vector per form; the rest are the ideal-norm representation numbers.)")

print("\n" + "="*84)
print(" RAW (no verdict here): the factorization residuals, the shared zeta(s) values, and the")
print(" disc-(-167) reduced forms + their trivial-character theta are above. Reading them in chat.")
print("="*84)
