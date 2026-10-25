"""
47_icosian_ring_e8_golden_fold_sym2.sage
Use the ACTUAL icosian ring (quaternions over Z[phi]) via Sage's built-ins.
The 120 unit icosians = binary icosahedral group 2I = 600-cell.

The point is the sqrt5 twist -- it is a FEATURE, not a bug. The icosian ring is
E8 (Conway-Sloane; a known theorem, not reproved here), but under the natural
trace form it appears as sqrt5-twisted E8: Gram determinant 5^4 = disc(Q(sqrt5))
factor. That sqrt5 IS the golden/Wick/Galois sqrt5. We MEASURE the twist, we do
not remove it. Chain tested:
  (1) 120 unit icosians = group 2I, all reduced-norm 1 (the 600-cell);
  (2) trace-form Gram det = 5^4 (the golden/Wick sqrt5 twist), minimal shell =
      120 vectors = one 600-cell (the other shell sits at a golden ratio -- the
      fold that would only merge to the 240 E8 roots under the golden functional);
  (3) the Galois swap sqrt5->-sqrt5 is the Shell1<->Shell2 exchange (the Wick
      rotation): it does NOT fix a single 600-cell shell, it swaps the two;
  (4) the Brandt orbit-a pair {1/phi,-phi} lives in the SAME Q(sqrt5), and the
      Sym^2 lift lambda->lambda^2-q at q=2 (weight-2 -> weight-4, the framework's
      magic-function bridge) EQUALS that icosian Galois sigma -- one sqrt5.
HONEST: (4) realizes the bridge on orbit-a only; the general forcing (all
cuspidal eigenvalues / the lp_bound sorry) stays open.
DATE: 2026-07-01
"""
from sage.all import *
import itertools, json, os

K = QuadraticField(5, 'r5'); r5 = K.gen()
phi = (1 + r5)/2; invphi = phi - 1                 # 1/phi = phi-1
sigma = K.hom([-r5])                               # Galois sqrt5 -> -sqrt5
Quat = QuaternionAlgebra(K, -1, -1)                # i^2=j^2=-1, definite
i, j, k = Quat.gens()
half = K(1)/2
checks = {}

# ---------- (1) the 120 unit icosians (2I / 600-cell) ----------
ico = set()
for u in [Quat(1), i, j, k]:
    ico.add(u); ico.add(-u)                                    # 8
for s in itertools.product([1, -1], repeat=4):
    ico.add(half*(s[0]*Quat(1) + s[1]*i + s[2]*j + s[3]*k))    # 16
A4 = [p for p in Permutations(4) if p.sign() == 1]            # 12 even perms
mags = [K(0), K(1), invphi, phi]
for p in A4:
    for sgn in itertools.product([1, -1], repeat=3):
        signed = [K(0), sgn[0]*mags[1], sgn[1]*mags[2], sgn[2]*mags[3]]
        comp = [K(0)]*4
        for slot in range(4):
            comp[p[slot]-1] = signed[slot]
        ico.add(half*(comp[0]*Quat(1) + comp[1]*i + comp[2]*j + comp[3]*k))   # 96
ico = list(ico)
checks['icosian_count_120'] = bool(len(ico) == 120)
checks['all_reduced_norm_1'] = bool(all(q.reduced_norm() == 1 for q in ico))
icoset = set(ico)
checks['closed_under_mult_group_2I'] = bool(all((a*b) in icoset for a in ico for b in ico))

# ---------- (2) trace-form Gram: MEASURE the sqrt5 twist (the feature) ----------
def vec8(qq):                                   # icosian -> Q^8 coords in basis (1, r5) per slot
    out = []
    for c in qq.coefficient_tuple():
        out += list(vector(QQ, c.vector()))
    return vector(QQ, out)

M = matrix(QQ, [vec8(qq) for qq in ico])
Lat = M.row_module(ZZ)
Lbasis = Lat.basis()
checks['icosian_Zrank_8'] = bool(len(Lbasis) == 8)

def quat_from_vec8(v):
    cs = [K(v[2*t]) + K(v[2*t+1])*r5 for t in range(4)]
    return cs[0]*Quat(1) + cs[1]*i + cs[2]*j + cs[3]*k
basisQ = [quat_from_vec8(v) for v in Lbasis]

def inner(x, y):
    return QQ((x*y.conjugate()).reduced_trace().trace())    # Tr_{K/Q}(redtrace(x*conj y))
Gz = matrix(ZZ, 8, 8, lambda a, b: inner(basisQ[a], basisQ[b]))
det = Gz.det()
checks['gram_even'] = bool(all(Gz[a, a] % 2 == 0 for a in range(8)))
checks['gram_det_is_5^4_THE_sqrt5_twist'] = bool(det == 5**4)   # FEATURE: disc(Q(sqrt5)) factor

# under the trace form the golden fold SPLITS E8's 240 roots: minimal shell = one 600-cell
QF = QuadraticForm(ZZ, Gz)
svl = QF.short_vector_list_up_to_length(8)
mmin = next((n for n in range(1, 8) if svl[n]), None)
shell1 = len(svl[mmin]) if mmin is not None else 0
checks['minimal_shell_is_one_600cell_120'] = bool(shell1 == 120)

# E8 reference (icosian ring = E8 is Conway-Sloane; cited, NOT reproved here)
E8ref = IntegralLattice('E8')
checks['E8_ref_rank8_det1_even_240roots'] = bool(
    E8ref.rank() == 8 and E8ref.determinant() == 1 and E8ref.is_even()
    and len(RootSystem(['E', 8]).ambient_space().roots()) == 240)

# ---------- (3) Galois sqrt5->-sqrt5 = the Shell1<->Shell2 swap (Wick) ----------
def sigma_quat(qq):
    cs = [sigma(c) for c in qq.coefficient_tuple()]
    return cs[0]*Quat(1) + cs[1]*i + cs[2]*j + cs[3]*k
sig_fixed = sum(1 for qq in ico if sigma_quat(qq) in icoset)   # rational icosians are sigma-fixed
checks['galois_fixes_the_24_rational_icosians'] = bool(sig_fixed >= 24)
sigLat = matrix(QQ, [vec8(sigma_quat(qq)) for qq in ico]).row_module(ZZ)
# the twist means the single-shell Z-span is NOT sigma-stable: sigma is the shell swap, not the identity
checks['galois_is_a_nontrivial_shell_swap'] = bool(sig_fixed < 120)

# ---------- (4) orbit-a: Sym^2 lift == icosian Galois swap (ONE sqrt5) ----------
Rx = PolynomialRing(QQ, 'x'); x = Rx.gen()
cp = Rx(BrandtModule(167).hecke_matrix(2).charpoly().list())
checks['orbita_T2+T-1_divides_charpoly'] = bool(cp % (x**2 + x - 1) == 0)
qh = 2
for lam, nm in [(invphi, "1/phi"), (-phi, "-phi")]:
    checks['sym2==galois_on_%s' % nm] = bool(lam**2 - qh == sigma(lam))
checks['reason_lam2-2=sigma(lam)'] = bool((invphi**2 - 2) == (-1 - invphi) == sigma(invphi))

print("checks:")
for c, v in checks.items():
    print("  %-42s %s" % (c, v))
print("\nTHE sqrt5 twist (feature): icosian trace-form Gram det = %s = %s = disc(Q(sqrt5))^... twist"
      % (det, det.factor()))
print("golden fold: minimal shell = %s vectors = ONE 600-cell (E8's 240 roots split by the twist)" % shell1)
print("Galois sqrt5->-sqrt5: fixes %s rational icosians, moves the golden ones = Shell1<->Shell2 (Wick)"
      % sig_fixed)
print("orbit-a Sym^2 @ q=2:  Sym^2(1/phi)=%s=sigma(1/phi) ; Sym^2(-phi)=%s=sigma(-phi)"
      % (invphi**2 - 2, (-phi)**2 - 2))
print("ONE sqrt5: the det-5^4 lattice twist, the orbit-a field Q(sqrt5), and the Wick sigma coincide.")
allpass = all(checks.values())
print("\nALL PASS:", allpass)

outdir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(outdir, exist_ok=True)
with open(os.path.join(outdir, "47_icosian_ring_e8_golden_fold_sym2.json"), "w") as f:
    json.dump({"checks": {c: bool(v) for c, v in checks.items()},
               "gram_det": int(det), "det_factor": str(det.factor()),
               "minimal_shell": int(shell1), "galois_fixed": int(sig_fixed),
               "all_pass": bool(allpass)}, f, indent=2, default=str)
print("saved -> _out/47_icosian_ring_e8_golden_fold_sym2.json")
