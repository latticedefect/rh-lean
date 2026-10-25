# =============================================================================
# 13_rhs_reconstruction.sage — GROUND-UP: reconstruct all RHS from digit arrays
#
# For every particle with a known digit array, compute RHS = A · digits
# (the FORWARD direction), then identify each RHS value as a framework
# constant. This is the systematic derivation of the RHS formulas that
# the genuine engine needs.
#
# TIER: computation-grade (RHS = A·digits is exact linear algebra).
# =============================================================================

from sage.all import *
RF = RealField(200)

sep = "=" * 90

print(sep)
print(" GROUND-UP RHS RECONSTRUCTION: A * digits for every particle")
print(sep)

# ═══════════════════════════════════════════════════════════════════════
# §1  BRANDT MATRIX AND UNIVERSAL CONSTRAINT SYSTEM
# ═══════════════════════════════════════════════════════════════════════

B = BrandtModule(167).hecke_matrix(2)
N = B.nrows()

sig = {}
for k in range(1, 7):
    sig[k] = int((B**k).trace())

I_mat = identity_matrix(ZZ, N)
f = [I_mat, B]
for k in range(2, 7):
    f.append(B * f[-1] - 2 * f[-2])
NB = {}
for k in range(1, 7):
    NB[k] = int(f[k].trace())

Rp = PolynomialRing(QQ, 'x')
xv = Rp.gen()
cp = Rp(B.charpoly())
Qb = cp // ((xv - 3) * (xv**2 + xv - 1))
Qb1p = int(Qb.derivative()(1))

L = [2, 1]
for _ in range(2, 9):
    L.append(L[-1] + L[-2])
L8 = L[8]

print("\n  Walk counts from B_2(167):")
print("    sig1=%d, sig2=%d, sig3=%d, sig4=%d" % (sig[1], sig[2], sig[3], sig[4]))
print("    NB6=%d, Qb'(1)=%d, L8=%d, H=%d" % (NB[6], Qb1p, L8, N))

# Framework constants
n_c   = 3
S     = 5
b     = 7
Z_A   = 12
Z_B   = 6
sig1  = sig[1]   # 4
sig1b = 2
H     = N        # 15
N_plus = 13
beta0 = 11
beta1 = 102
rankE8 = 8
hE8   = 30
dimE8 = 248
m3    = 11
m5    = 17
m6    = 19
m7    = 23
m8    = 29
NB6   = NB[6]    # 144
dimF4 = 52
dimG2 = 14
dimE6 = 78
dimE7 = 133
F10   = 55
F11   = 89
n_e   = 107

# ═══════════════════════════════════════════════════════════════════════
# §2  UNIVERSAL CONSTRAINT MATRIX A
# ═══════════════════════════════════════════════════════════════════════

A = Matrix(QQ, [
    [ 1,  1,  1,  1,  1,  1,  1,  1],    # g(1):   total sum
    [-1,  1, -1,  1, -1,  1, -1,  1],    # g(-1):  alternating sum
    [ 1,  2,  3,  4,  5,  6,  7,  8],    # g'(1):  weighted sum
    [ 1, -2,  3, -4,  5, -6,  7, -8],    # g'(-1): alternating weighted
    [ 0, -1,  0,  1,  0, -1,  0,  1],    # Re g(i): phase
    [ 1,  0, -1,  0,  1,  0, -1,  0],    # Im g(i): phase
    [ 1,  0,  0,  1,  0,  0,  1,  0],    # mod-3_1: Fano color
    [ 0,  1,  0,  0,  1,  0,  0,  1],    # mod-3_2: Fano color
])

detA = int(A.det())
print("\n  det A = %d" % detA)
assert detA == -768

channel_names = ["g(1)", "g(-1)", "g'(1)", "g'(-1)", "Re g(i)", "Im g(i)", "mod-3_1", "mod-3_2"]

def delta_sum(dg, base=240):
    return sum(Rational(dg[k]) / Rational(base)**(k+1) for k in range(8))

# ═══════════════════════════════════════════════════════════════════════
# §3  ALL KNOWN DIGIT ARRAYS
# ═══════════════════════════════════════════════════════════════════════

# (name, digits, backbone, base, anchor_type, PDG_MeV, backbone_formula)
particles = [
    # --- Genuine engine (authoritative) ---
    ("alpha",   [1, -2, 16, -8, -97, 113, 35, -26],
     137, 240, "1", 137.035999084, "NB6-b"),
    ("pion",    [32, -51, -116, 20, 13, -69, 82, 85],
     273, 240, "m_e", 139.57039, "sig4-S"),
    ("proton",  [37, -86, -37, 37, 119, 55, -120, 35],
     1836, 240, "m_e", 938.27208816, "sig3*Qb'(1)"),
    ("neutron", [-76, 19, -55, 64, -15, 68, 115, 56],
     1839, 240, "m_e", 939.56542052, "sig3*Qb'(1)+e1"),
    ("Z",       [45, -44, -27, 55, 111, 101, -51, -47],
     97, 240, "m_p", 91187.6, "sig2+L8"),
    ("Higgs",   [6, -1, -5, -2, -1, 4, -3, 3],
     133, 12, "m_p", 125250., "NB6-beta0"),

    # --- Strange sector (from old ch2, unchecked) ---
    ("Lambda",  [81, -19, -80, 89, 25, -48, 0, -80],
     2183, 240, "m_e", 1115.683, "sig3*rank^2+b"),
    ("Xi0",     [28, 9, 94, 79, -71, 94, 91, -63],
     2573, 240, "m_e", 1314.86, "31*83"),
    ("Omega",   [-23, -67, -13, -25, -100, -84, -3, -31],
     3273, 240, "m_e", 1672.45, "3*1091"),
    ("Kaon",    [24, 103, -1, 64, 21, 65, -87, 59],
     966, 240, "m_e", 493.677, "sig1b*nc*b*m7"),
    ("Jpsi",    [116, -70, -81, -50, -97, 36, 93, -9],
     6060, 240, "m_e", 3096.900, "ZA*S*(120-m6)"),

    # --- Quarks (from old ch2) ---
    ("up",      [94, -101, 13, -12, 99, 105, -73, 39],
     QQ(50)/QQ(13), 240, "m_e", 2.16, "sig2/N+"),
    ("down",    [33, 75, 7, 106, 14, 62, -72, 41],
     9, 240, "m_e", 4.67, "nc^2"),
    ("strange", [57, 60, -8, 56, -35, -33, -65, -106],
     184, 240, "m_e", 93.4, "rank*H(263)"),
    ("bottom",  [11, -91, -25, 85, 42, -109, -28, -32],
     8180, 240, "m_e", 4180.0, "8180"),
]

# ═══════════════════════════════════════════════════════════════════════
# §4  COMPUTE PROTON MASS (anchor for EW sector)
# ═══════════════════════════════════════════════════════════════════════

m_e_val = RF("0.51099895069")
dg_p = [37, -86, -37, 37, 119, 55, -120, 35]
m_p = (RF(1836) + RF(delta_sum(dg_p))) * m_e_val
print("\n  Derived m_p = %.3f MeV" % float(m_p))

# ═══════════════════════════════════════════════════════════════════════
# §5  RHS RECONSTRUCTION FOR EVERY PARTICLE
# ═══════════════════════════════════════════════════════════════════════

print("\n" + sep)
print(" RHS = A * digits   (forward computation for every particle)")
print(sep)

for name, dg, bb, base, anch_type, pdg, bb_formula in particles:
    dg_vec = vector(QQ, dg)
    rhs = list(A * dg_vec)

    # Compute mass
    d = delta_sum(dg, base)
    ratio = RF(bb) + RF(d)
    if anch_type == "1":
        mass = ratio
    elif anch_type == "m_e":
        mass = ratio * m_e_val
    elif anch_type == "m_p":
        mass = ratio * m_p

    if pdg > 0:
        dev = float(abs(mass - RF(pdg)) / RF(pdg)) * 1e6
    else:
        dev = 0

    print("\n  %s  (bb=%s, base=%d, anchor=%s)" % (name.upper(), str(bb), base, anch_type))
    print("    bb formula: %s" % bb_formula)
    print("    mass = %.6f,  PDG = %.6f,  dev = %.1f ppm" % (float(mass), pdg, dev))
    print("    digits = %s" % dg)
    print("    RHS    = %s" % rhs)
    print("    Channel-by-channel:")
    for k in range(8):
        print("      %-10s = %6d" % (channel_names[k], rhs[k]))

# ═══════════════════════════════════════════════════════════════════════
# §6  CROSS-CHECK: verify A^-1 * RHS recovers the digits
# ═══════════════════════════════════════════════════════════════════════

print("\n" + sep)
print(" CROSS-CHECK: A^-1 * RHS recovers digits for every particle")
print(sep)

all_ok = True
for name, dg, bb, base, anch_type, pdg, bb_formula in particles:
    dg_vec = vector(QQ, dg)
    rhs = A * dg_vec
    recovered = list(A.solve_right(rhs))
    match = all(int(recovered[k]) == dg[k] for k in range(8))
    if not match:
        print("  %s: MISMATCH!" % name)
        print("    original:  %s" % dg)
        print("    recovered: %s" % [int(x) for x in recovered])
        all_ok = False

if all_ok:
    print("  All %d particles: A^-1 * (A * digits) = digits  [PASS]" % len(particles))

# ═══════════════════════════════════════════════════════════════════════
# §7  FRAMEWORK-CONSTANT IDENTIFICATION OF RHS VALUES
#     For each RHS value, attempt to express it as a product/sum
#     of framework constants.
# ═══════════════════════════════════════════════════════════════════════

print("\n" + sep)
print(" FRAMEWORK-CONSTANT IDENTIFICATION TABLE")
print(sep)

# Build a vocabulary of named framework constants
vocab = {
    0: "0", 1: "1", -1: "-1", 2: "sig1b", -2: "-sig1b",
    3: "nc=e1", -3: "-nc", 4: "sig1", -4: "-sig1",
    5: "S", -5: "-S", 6: "ZB", -6: "-ZB", 7: "b", -7: "-b",
    8: "rankE8", -8: "-rankE8", 9: "nc^2=h(F4)v", -9: "-nc^2",
    10: "2*S", -10: "-2*S",
    11: "beta0=m3", -11: "-beta0",
    12: "ZA", -12: "-ZA", 13: "N+", -13: "-N+",
    14: "dimG2", -14: "-dimG2", 15: "H", -15: "-H",
    16: "sig1^2", -16: "-sig1^2",
    17: "m5=H(197)", -17: "-m5", 18: "h(E7)=P1", -18: "-h(E7)",
    19: "m6", -19: "-m6", 20: "sig1*S", -20: "-sig1*S",
    21: "nc*b", -21: "-nc*b", 22: "g(X0(263))", -22: "-g(X0(263))",
    23: "m7=H(263)", -23: "-m7", 24: "nc*rankE8", -24: "-nc*rankE8",
    25: "S^2", -25: "-S^2", 26: "2*N+", -26: "-2*N+",
    27: "nc^3=dimJ3O", -27: "-nc^3",
    28: "sig1*b", -28: "-sig1*b",
    29: "m8=H(349)", -29: "-m8",
    30: "hE8", -30: "-hE8",
    32: "2^S", -32: "-2^S",
    33: "nc*m3", -33: "-nc*m3",
    34: "sig3", -34: "-sig3",
    35: "S*b", -35: "-S*b",
    36: "nc*ZA", -36: "-nc*ZA",
    37: "ZB^2+1", -37: "-(ZB^2+1)",
    40: "rankE8*S", -40: "-rankE8*S",
    42: "b*ZB", -42: "-b*ZB",
    45: "dimF4-b", -45: "-(dimF4-b)",
    47: "L8=|Qb(1)|", -47: "-L8",
    48: "|Phi(F4)|", -48: "-|Phi(F4)|",
    50: "sig2", -50: "-sig2",
    51: "nc*m5", -51: "-nc*m5",
    52: "dimF4", -52: "-dimF4",
    53: "sig2(197)", -53: "-sig2(197)",
    54: "Qb'(1)", -54: "-Qb'(1)",
    55: "F10", -55: "-F10",
    56: "dim(E7fund)", -56: "-dim(E7fund)",
    60: "S*ZA", -60: "-S*ZA",
    62: "sig2+ZA", -62: "-(sig2+ZA)",
    63: "nc*m7", -63: "-nc*m7",
    64: "rankE8^2", -64: "-rankE8^2",
    65: "S*N+", -65: "-S*N+",
    68: "2*sig3", -68: "-2*sig3",
    69: "nc*m7", -69: "-nc*m7",
    72: "ZA*ZB=sig2*sig1b", -72: "-ZA*ZB",
    77: "dimG2^[3,0]", -77: "-dimG2^[3,0]",
    78: "dimE6", -78: "-dimE6",
    79: "ZA*ZB+b", -79: "-(ZA*ZB+b)",
    80: "sig1^2*S", -80: "-(sig1^2*S)",
    81: "nc^4", -81: "-nc^4",
    82: "120-sig2b", -82: "-(120-sig2b)",
    84: "ZA*b", -84: "-ZA*b",
    85: "S*m5", -85: "-S*m5",
    86: "120-sig3", -86: "-(120-sig3)",
    87: "nc*m8", -87: "-nc*m8",
    89: "F11", -89: "-F11",
    97: "sig2+L8", -97: "-(sig2+L8)",
    100: "4*S^2", -100: "-(4*S^2)",
    101: "120-m6", -101: "-(120-m6)",
    102: "beta1", -102: "-beta1",
    103: "120-m5", -103: "-(120-m5)",
    105: "S*m7", -105: "-(S*m7)",
    106: "2*53", -106: "-2*sig2(197)",
    107: "n_e", -107: "-n_e",
    111: "nc*(sig3+nc)", -111: "-(nc*(sig3+nc))",
    112: "rankE8*dimG2", -112: "-(rankE8*dimG2)",
    113: "sig1*sig3+1-H", -113: "-113",
    115: "S*m7", -115: "-(S*m7)",
    116: "sig1*m8", -116: "-(sig1*m8)",
    119: "m5*b", -119: "-(m5*b)",
    120: "sum_mi=|2I|", -120: "-sum_mi",
    122: "bb_a-H", -122: "-(bb_a-H)",
    124: "2*(sig2+ZA)", -124: "-2*(sig2+ZA)",
    125: "S^3", -125: "-S^3",
    130: "2*S*N+", -130: "-(2*S*N+)",
    133: "dimE7", -133: "-dimE7",
    134: "sig4-ZA^2", -134: "-(sig4-ZA^2)",
    137: "alpha_bb", -137: "-(alpha_bb)",
    143: "ZA^2-1", -143: "-(ZA^2-1)",
    144: "ZA^2=NB6", -144: "-ZA^2",
    145: "ZA^2+1", -145: "-(ZA^2+1)",
    147: "nc*b^2", -147: "-nc*b^2",
    148: "ZB^2+b+1", -148: "-(ZB^2+b+1)",
    151: "ZA^2+b", -151: "-(ZA^2+b)",
    164: "sig1*(ZA*sig3+1)", -164: "?",
    176: "dimE8-ZA*ZB", -176: "-(dimE8-ZA*ZB)",
    186: "ZB*(hE8+1)", -186: "-(ZB*(hE8+1))",
    200: "rankE8*S^2", -200: "-(rankE8*S^2)",
    225: "H^2", -225: "-H^2",
    228: "ZA*m6", -228: "-ZA*m6",
    234: "(ZA+ZB)*N+", -234: "-((ZA+ZB)*N+)",
    238: "240-sig1b", -238: "-(240-sig1b)",
    240: "|Phi(E8)|", -240: "-|Phi(E8)|",
    243: "nc^S", -243: "-(nc^S)",
    248: "dimE8", -248: "-dimE8",
    261: "h(F4)v*m8", -261: "-(h(F4)v*m8)",
    266: "2*dimE7", -266: "-(2*dimE7)",
    267: "nc*F11", -267: "-(nc*F11)",
    302: "2*151", -302: "?",
    313: "2*ZA*(ZA+1)+1", -313: "-(2*ZA*(ZA+1)+1)",
    334: "2*167", -334: "-(2*167)",
    346: "2*173", -346: "-(2*173)",
    524: "2*(263-1)", -524: "-(2*(263-1))",
    567: "b*3^sig1=b*81", -567: "-(b*81)",
    625: "S^sig1", -625: "-(S^sig1)",
    661: "137*S-24", -661: "-(137*S-24)",
    894: "?", -894: "?",
    905: "hE8^2+S", -905: "-(hE8^2+S)",
    1639: "1836-197", -1639: "-(1836-197)",
    1654: "?", -1654: "?",
}

for name, dg, bb, base, anch_type, pdg, bb_formula in particles:
    dg_vec = vector(QQ, dg)
    rhs = list(A * dg_vec)
    print("\n  %s:" % name.upper())
    for k in range(8):
        val = int(rhs[k])
        fw_id = vocab.get(val, "???")
        print("    %-10s = %6d  =  %s" % (channel_names[k], val, fw_id))

print("\n" + sep)
print(" DONE")
print(sep)
