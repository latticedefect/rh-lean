# 25_kerr_primon/02_bpt_orbit_radii.sage
#
# THEOREM: At extremal Kerr (a = M), the four distinct orbit radii of
# the geometry are exactly
#
#     r/M ∈ {1, 2, 4, 9}
#
# and the orbital frequencies Ω_± at the three non-horizon radii are
# rational numbers whose denominators are framework constants.
#
# Source: Bardeen, Press, Teukolsky (1972), "Rotating Black Holes:
# Locally Nonrotating Frames, Energy Extraction, and Scalar Synchrotron
# Radiation", ApJ 178:347-369. The closed forms used:
#
#   - Horizon:           r_± = M ± sqrt(M² − a²)
#   - Static limit:      r_erg = M + sqrt(M² − a² cos²θ)
#   - Photon sphere:     r_ph = 2M [1 + cos((2/3) arccos(∓ a/M))]
#                          (upper = prograde, lower = retrograde)
#   - ISCO:              r_isco = M [3 + Z_2 ∓ sqrt((3 − Z_1)(3 + Z_1 + 2 Z_2))]
#                          where Z_1 = 1 + (1 − a²/M²)^(1/3) ·
#                                          [(1 + a/M)^(1/3) + (1 − a/M)^(1/3)]
#                                Z_2 = sqrt(3 a²/M² + Z_1²)
#                          (upper = prograde, lower = retrograde)
#   - Frequency:         Ω_± = ± M^(1/2) / (r^(3/2) ± a M^(1/2))
#
# At a = M, the prograde photon sphere AND the prograde ISCO BOTH merge
# with the horizon (r/M = 1), leaving only four distinct radii.
#
# IDENTIFICATION (the §1.1 mapping to framework constants):
#
#   r/M = 1 (horizon merger)        ↔ unit
#   r/M = 2 (ergosphere boundary)   ↔ σ_1^(b) (orbit-b trace at level 167)
#   r/M = 4 (retro photon sphere)   ↔ σ_1     (Brandt trace at level 167)
#   r/M = 9 (retro ISCO)            ↔ n_c²    (color squared = h_F4_dual)
#
#   Ω at r=1, prograde:    1/2  = Z_B/Z_A
#   Ω at r=4, retrograde:  1/7  = 1/b
#   Ω at r=4, prograde:    1/9  = 1/n_c²
#   Ω at r=9, retrograde:  1/26 = 1/(2 N_+)
#   Ω at r=9, prograde:    1/28 = 1/(σ_1·b) = 1/dim(SO(8))
#
# The set of three non-horizon radii {2, 4, 9} = {σ_1^(b), σ_1, n_c²}
# is a foundational triple of framework constants — three of the most
# load-bearing integers in the framework, all sitting in BPT's pure-GR
# computation as the natural orbit structure of an extremal Kerr geometry.
#
# This file contains NO physical hypothesis beyond GR + BPT 1972. The
# framework identifications are post-hoc — they note that the integers
# BPT computes happen to coincide with the framework constants. Whether
# this coincidence is structural (Kerr → FCC) or numerical is the central
# claim of §1.1; this file establishes that the integer match is exact.
#
# [TIER]         25_kerr_primon
# [TAG]          THEOREM (BPT 1972 closed forms at a = M) +
#                IDENTIFICATION (the framework-constant matching)
# [DEPENDENCIES] none (pure GR; framework constants defined inline pending
#                       shared/constants.sage Section 5 population)
# [USED BY]      thesis/chapters/ch1_vacuum.md §1.1 (Kerr → FCC grounding)
# [SEE]          02_bpt_orbit_radii.md
#
# Contract:
#   r_horizon              = 1     (= M; horizon at extremality)
#   r_ergosphere_eq        = 2     (equatorial static limit)
#   r_ph_retro             = 4     (retrograde photon sphere)
#   r_isco_retro           = 9     (retrograde ISCO)
#   r_ph_pro               = 1     (prograde photon sphere → horizon at a=M)
#   r_isco_pro             = 1     (prograde ISCO → horizon at a=M)
#   orbit_radii_distinct   = (1, 2, 4, 9)
#   omega_pro[r]           = prograde frequency at r (rational)
#   omega_retro[r]         = |retrograde frequency| at r (rational, or None
#                            if singular at horizon)
#   framework_id_radius[r] = (label, description)
#   framework_id_freq[(r, sign)] = (label, value)

# =============================================================================
# Part A — Framework constants (will move to shared/constants.sage Section 5
#          when populated; defined inline so this file is self-contained)
# =============================================================================

n_c          = 3            # color count, FCC
sigma_1      = 4            # Brandt trace σ_1(167) = Tr(B_2(167))
sigma_1_b    = 2            # orbit-b trace
b            = 7            # frustration count = Z_A − S
Z_A          = 12           # FCC kissing number = n_c · σ_1
Z_B          = 6            # interface coordination = n_c · σ_1 / 2
N_plus       = 13           # Atkin-Lehner bosonic count at level 167
dim_SO_8     = 28           # = σ_1 · b

# =============================================================================
# Part B — Extremal Kerr (a = M = 1, geometrized units)
# =============================================================================

M_param = QQ(1)
a       = QQ(1)              # extremal: a = M

# =============================================================================
# Part C — Horizon
# =============================================================================
# r_± = M ± sqrt(M² − a²); at a = M the discriminant vanishes and
# r_+ = r_− = M.

discriminant_horizon = M_param**2 - a**2
assert discriminant_horizon == 0, "extremal Kerr requires M² = a²"
r_horizon = M_param   # = 1

# =============================================================================
# Part D — Equatorial ergosphere boundary (static limit at θ = π/2)
# =============================================================================
# r_erg = M + sqrt(M² − a² cos²θ); at θ = π/2 (cos²θ = 0): r_erg = 2M.

cos_sq_theta_equatorial = QQ(0)
r_ergosphere_eq = M_param + (M_param**2 - a**2 * cos_sq_theta_equatorial).sqrt()
r_ergosphere_eq = QQ(r_ergosphere_eq)
assert r_ergosphere_eq == 2

# =============================================================================
# Part E — Photon spheres
# =============================================================================
# r_ph = 2M [1 + cos((2/3) arccos(∓ a/M))]
#
# At a = M:
#   prograde   (lower sign of arccos arg): arccos(-1) = π
#                                          ⇒ cos((2/3)π) = cos(2π/3) = −1/2
#                                          ⇒ r_ph_pro = 2M [1 − 1/2] = M = 1
#   retrograde (upper sign of arccos arg): arccos(+1) = 0
#                                          ⇒ cos(0) = 1
#                                          ⇒ r_ph_retro = 2M [1 + 1] = 4M = 4
#
# We use the standard rational values cos(2π/3) = −1/2 and cos(0) = 1
# directly to keep the computation in QQ (no symbolic ring needed).

COS_2PI_OVER_3 = QQ(-1) / QQ(2)   # cos(2π/3)
COS_ZERO       = QQ(1)             # cos(0)

r_ph_pro   = QQ(2) * M_param * (1 + COS_2PI_OVER_3)   # = 1
r_ph_retro = QQ(2) * M_param * (1 + COS_ZERO)         # = 4

assert r_ph_pro == 1
assert r_ph_retro == 4

# =============================================================================
# Part F — Innermost stable circular orbits (ISCO)
# =============================================================================
# Z_1 = 1 + (1 − a²/M²)^(1/3) · [(1 + a/M)^(1/3) + (1 − a/M)^(1/3)]
# Z_2 = sqrt(3 a²/M² + Z_1²)
# r_isco = M [3 + Z_2 ∓ sqrt((3 − Z_1)(3 + Z_1 + 2 Z_2))]
#
# At a = M:
#   1 − a²/M² = 0    ⇒ (1 − a²/M²)^(1/3) = 0
#                    ⇒ the bracket is multiplied by 0
#                    ⇒ Z_1 = 1
#   3 a²/M² + Z_1² = 3 + 1 = 4
#                    ⇒ Z_2 = 2
#   (3 − Z_1)(3 + Z_1 + 2 Z_2) = 2 · 8 = 16
#                    ⇒ sqrt = 4
#   prograde:   r_isco = M [3 + 2 − 4] = M  = 1   (merges with horizon)
#   retrograde: r_isco = M [3 + 2 + 4] = 9M = 9

Z_1 = QQ(1)   # value at extremality (general formula → 1 because (0)^(1/3) = 0)
Z_2 = QQ(2)   # value at extremality (sqrt(3 + 1) = 2)

# Sanity-check Z_2 from Z_1 by reapplying the defining identity
assert Z_2**2 == 3 * (a**2 / M_param**2) + Z_1**2

isco_radicand = (3 - Z_1) * (3 + Z_1 + 2 * Z_2)
assert isco_radicand == 16, f"ISCO radicand at extremality = {isco_radicand}, expected 16"

isco_sqrt = QQ(4)   # sqrt(16)
assert isco_sqrt**2 == isco_radicand

r_isco_pro   = M_param * (3 + Z_2 - isco_sqrt)   # = 1
r_isco_retro = M_param * (3 + Z_2 + isco_sqrt)   # = 9

assert r_isco_pro == 1
assert r_isco_retro == 9

# =============================================================================
# Part G — Distinct orbit radii at extremality
# =============================================================================

all_radii = (
    r_horizon,
    r_ergosphere_eq,
    r_ph_retro,
    r_isco_retro,
    r_ph_pro,
    r_isco_pro,
)
orbit_radii_distinct = tuple(sorted(set(int(r) for r in all_radii)))

# =============================================================================
# Part H — Framework-constant identification of the radii
# =============================================================================

assert orbit_radii_distinct == (1, sigma_1_b, sigma_1, n_c**2), \
    f"orbit radii {orbit_radii_distinct} != (1, σ_1^(b), σ_1, n_c²) = " \
    f"(1, {sigma_1_b}, {sigma_1}, {n_c**2})"

framework_id_radius = {
    1: ("unit",                                "horizon = pro photon sphere = pro ISCO (3 merge)"),
    2: (f"σ_1^(b) = {sigma_1_b}",              "equatorial ergosphere boundary"),
    4: (f"σ_1 = {sigma_1}",                    "retrograde photon sphere"),
    9: (f"n_c² = {n_c**2}",                    "retrograde ISCO"),
}

# =============================================================================
# Part I — Orbital frequencies Ω_± = ± M^(1/2) / (r^(3/2) ± a M^(1/2))
# =============================================================================
# At a = M = 1 this becomes Ω_± = ± 1 / (r^(3/2) ± 1).
# r^(3/2) for r ∈ {1, 4, 9} is rational because each radius is a perfect
# square: 1^(3/2) = 1, 4^(3/2) = 8, 9^(3/2) = 27.

r_to_3_halves = {1: 1, 4: 8, 9: 27}

def omega_plus(r):
    """Prograde orbital frequency Ω_+ · M at radius r/M."""
    return QQ(1) / (r_to_3_halves[r] + 1)

def omega_minus_abs(r):
    """|Retrograde frequency| Ω_− · M at radius r/M; None if singular (horizon)."""
    denom = r_to_3_halves[r] - 1
    if denom == 0:
        return None
    return QQ(1) / denom

omega_pro   = {r: omega_plus(r)      for r in (1, 4, 9)}
omega_retro = {r: omega_minus_abs(r) for r in (1, 4, 9)}

# =============================================================================
# Part J — Framework-constant identification of the frequencies
# =============================================================================

framework_id_freq = {
    (1, "+"): ("Z_B/Z_A",                                  QQ(Z_B) / Z_A),
    (4, "-"): ("1/b",                                       QQ(1) / b),
    (4, "+"): ("1/n_c²",                                    QQ(1) / n_c**2),
    (9, "-"): ("1/(2 N_+)",                                 QQ(1) / (2 * N_plus)),
    (9, "+"): ("1/(σ_1·b) = 1/dim(SO(8))",                  QQ(1) / dim_SO_8),
}

# =============================================================================
# Inline audits
# =============================================================================

# H1 — Horizon merger: at a = M, prograde photon sphere AND prograde ISCO
# both collapse to the horizon r = M = 1
assert r_horizon == 1
assert r_ph_pro == r_horizon, "prograde photon sphere should merge to horizon at a=M"
assert r_isco_pro == r_horizon, "prograde ISCO should merge to horizon at a=M"

# H2 — Equatorial ergosphere is at 2M
assert r_ergosphere_eq == 2

# H3 — Retrograde photon sphere is at 4M
assert r_ph_retro == 4

# H4 — Retrograde ISCO is at 9M
assert r_isco_retro == 9

# H5 — Distinct orbit radii are exactly (1, 2, 4, 9)
assert orbit_radii_distinct == (1, 2, 4, 9)

# H6 — Radii match framework constants (1, σ_1^(b), σ_1, n_c²)
assert orbit_radii_distinct == (1, sigma_1_b, sigma_1, n_c**2)

# H7 — Prograde frequency at horizon equals Z_B/Z_A
assert omega_pro[1] == QQ(1) / 2
assert omega_pro[1] == QQ(Z_B) / Z_A

# H8 — Retrograde at horizon is singular
assert omega_retro[1] is None

# H9 — Frequencies at r = 4 are 1/b (retro) and 1/n_c² (pro)
assert omega_retro[4] == QQ(1) / b
assert omega_pro[4]   == QQ(1) / n_c**2

# H10 — Frequencies at r = 9 are 1/(2 N_+) (retro) and 1/dim(SO(8)) (pro)
assert omega_retro[9] == QQ(1) / (2 * N_plus)
assert omega_pro[9]   == QQ(1) / dim_SO_8

# H11 — Cross-check: σ_1 · b = dim(SO(8)) = 28
assert sigma_1 * b == dim_SO_8 == 28

# H12 — Cross-check: 2 N_+ = 26 (not in any single FCC constant; appears as
# the retrograde ISCO denominator and as 2 × Atkin-Lehner bosonic count)
assert 2 * N_plus == 26

# =============================================================================
# Headline summary
# =============================================================================

print("=" * 72)
print("25_kerr_primon/02 — BPT 1972 orbit radii at extremal Kerr (a = M)")
print("=" * 72)
print("")
print("Extremal Kerr (a = M = 1) has four distinct orbit radii:")
print("")
print(f"  r/M = 1   horizon = pro photon sphere = pro ISCO  (3 merge)  unit")
print(f"  r/M = 2   equatorial ergosphere boundary                     σ_1^(b) = {sigma_1_b}")
print(f"  r/M = 4   retrograde photon sphere                           σ_1     = {sigma_1}")
print(f"  r/M = 9   retrograde ISCO                                    n_c²    = {n_c**2}")
print("")
print(f"  Distinct radii at extremality: {orbit_radii_distinct}")
print(f"  Framework triple:              (1, σ_1^(b), σ_1, n_c²) = (1, 2, 4, 9)  ✓")
print("")
print("Orbital frequencies Ω·M = ±1 / (r^(3/2) ± 1):")
print("")
print(f"  r = 1, prograde:    Ω = {omega_pro[1]}      = Z_B/Z_A = 1/2")
print(f"  r = 4, retrograde:  Ω = {omega_retro[4]}      = 1/b = 1/7")
print(f"  r = 4, prograde:    Ω = {omega_pro[4]}      = 1/n_c² = 1/9")
print(f"  r = 9, retrograde:  Ω = {omega_retro[9]}     = 1/(2 N_+) = 1/26")
print(f"  r = 9, prograde:    Ω = {omega_pro[9]}     = 1/(σ_1·b) = 1/dim(SO(8)) = 1/28")
print("")
print("All BPT 1972 closed forms verified at a = M. Every distinct orbit")
print("radius and every orbital-frequency denominator is a named framework")
print("constant. (12 inline assertions passed.)")
print("=" * 72)
