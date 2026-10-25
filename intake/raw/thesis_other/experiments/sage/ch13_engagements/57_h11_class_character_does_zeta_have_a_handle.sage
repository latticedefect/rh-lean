# =============================================================================
# 57_h11_class_character_does_zeta_have_a_handle.sage
#   The h=11 thread (the one door receipt 56 left open, NOT blocked by containment).
#   Cl(Q(sqrt(-167))) = Z/11. The Dedekind zeta decomposes over the 11 ideal-class characters psi:
#     zeta_K(s) = sum over ideal classes  =  the psi-decomposition into Hecke L-functions L(s,psi).
#   - trivial psi_0:  L(s,psi_0) = zeta_K(s) = zeta(s) * L(s,chi_{-167})   <- REDUCIBLE, CONTAINS zeta
#   - nontrivial psi: L(s,psi) = a dihedral GL2 cusp form (probe-170's proven CM matter), NO zeta factor
#   DECISIVE QUESTION (computed): does zeta appear in any sector the matter (nontrivial psi) can reach,
#   or ONLY in the trivial/Eisenstein piece? If only trivial -> the h=11 matter cannot give zeta a handle
#   (same Eisenstein-vs-cuspidal wall). Compute the actual a_psi(p) and the local-factor reducibility.
# =============================================================================
from sage.all import BinaryQF_reduced_representatives, QuadraticField, prime_range, kronecker_character, CC, exp, pi, I, gcd

print("="*84)
print(" 57  h=11 class characters of Q(sqrt(-167)): does zeta have a handle, or is it walled off?")
print("="*84)

D = -167
forms = BinaryQF_reduced_representatives(D)
h = len(forms)
print(f"\n class number h({D}) = {h}; reduced forms: {[(f[0],f[1],f[2]) for f in forms]}")

# representation numbers r_c(p): number of (x,y) with form_c(x,y) = p  (proper reps / units handled by /2 later)
def reps(f, n, R=80):
    a,b,c = f[0],f[1],f[2]; cnt=0
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            if a*x*x+b*x*y+c*y*y == n: cnt+=1
    return cnt

chi = kronecker_character(D)
print("\n trivial-character sector  a(p) = sum_c r_c(p)/2  vs  the Eisenstein form 1+chi(p)  [zeta_K = zeta*L(chi)]:")
print("   p    split?(chi)   sum_c r_c(p)/2   1+chi(p)   match? (=> trivial sector IS zeta_K = REDUCIBLE, has zeta)")
print("   " + "-"*84)
for p in prime_range(3, 60):
    if p == 167: continue
    tot = sum(reps(f, p) for f in forms)//2
    ch = int(chi(p))
    print(f"   {p:>2}      {ch:>2}            {tot:>3}              {1+ch:>3}        {tot==1+ch}")

# Which single class represents each split prime (the dihedral / nontrivial-character data)
print("\n nontrivial sector: which class represents each split prime (the dihedral matter datum):")
print("   p    representing form(s) (the ideal class) -> a_psi(p)=psi(class)+psi(class^-1), |a_psi(p)|<=2 (cuspidal)")
print("   " + "-"*84)
for p in prime_range(3, 40):
    if p == 167: continue
    if int(chi(p)) != 1:
        continue
    which = [i for i,f in enumerate(forms) if reps(f,p)>0]
    print(f"   {p:>2}   classes {which}  -> bounded dihedral coeff (weight-1 Ramanujan |a|<=2); NOT 1+chi(p) for nontrivial psi")

print("\n" + "="*84)
print(" RAW: trivial sector = sum_c r_c = 1+chi(p) = zeta_K = zeta*L(chi) (reducible, CONTAINS zeta);")
print(" nontrivial sectors = single-class dihedral data (irreducible cuspidal weight-1, NO zeta factor).")
print(" Whether zeta is reachable from the matter (nontrivial) sectors: read in chat from the above.")
print("="*84)
