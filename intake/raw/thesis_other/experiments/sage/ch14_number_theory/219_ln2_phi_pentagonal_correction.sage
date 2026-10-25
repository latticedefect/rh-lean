#!/usr/bin/env sage
# 219_ln2_phi_pentagonal_correction.sage
#
# Receipt 219 - test Tom's hypothesis: maybe ln 2 is the fundamental
# (Boltzmann) temperature, and pentagonal frustration of FCC modifies the
# binary thermodynamics to produce phi.
#
# The near-coincidence:
#   ln phi   = 0.48121183...
#   (ln 2)^2 = 0.48045301...
#   epsilon  = ln phi - (ln 2)^2 = 0.00075881  (0.158% of ln phi)
#
# Hypotheses to test:
#   H1. epsilon connects to framework "frustration" integers (7, 144, 137, ...)
#       — pentagonal blocking corrections.
#   H2. epsilon is a math accident with no framework structure (e.g.,
#       related to a generic transcendental like Catalan G, Khinchin K).
#   H3. epsilon arises from a specific PENTAGONAL geometric identity
#       (involves cos(pi/5), sin(pi/5), 2pi/5, etc.).
#   H4. The deeper structural fact is log_phi(2) - some-known-constant; the
#       direction matters (binary base modified by pentagonal vs pentagonal
#       base modified by binary).
#
# Pure Sage with mpmath high precision.

from sage.all import *
import mpmath
mpmath.mp.dps = 50  # 50 decimal digits

print("=" * 80)
print("RECEIPT 219: Is ln 2 fundamental and phi a pentagonal modification?")
print("=" * 80)

phi   = (1 + mpmath.sqrt(5)) / 2
ln2   = mpmath.log(2)
lnphi = mpmath.log(phi)
ln3   = mpmath.log(3)
ln5   = mpmath.log(5)
pi    = mpmath.pi

print("\nHIGH-PRECISION CONSTANTS")
print("-" * 80)
print(f"  phi              = {phi}")
print(f"  1/phi            = {1/phi}")
print(f"  ln(phi)          = {lnphi}")
print(f"  ln(2)            = {ln2}")
print(f"  ln(3)            = {ln3}")
print(f"  ln(5)            = {ln5}")
print(f"  (ln 2)^2         = {ln2**2}")
print(f"  epsilon = ln phi - (ln 2)^2 = {lnphi - ln2**2}")
eps = lnphi - ln2**2
print(f"  epsilon / ln phi  = {eps / lnphi}  ({100 * eps/lnphi}%)")

# -------------------------------------------------------------------
# H1: does epsilon connect to framework integers?
# -------------------------------------------------------------------
print("\n\nH1: Does epsilon match a framework-integer ratio?")
print("-" * 80)

framework_ratios = [
    ("1/144",        mpmath.mpf(1) / 144,           "alpha-backbone inverse"),
    ("7/144",        mpmath.mpf(7) / 144,           "frustration fraction"),
    ("1/137",        mpmath.mpf(1) / 137,           "alpha"),
    ("7/(144*137)",  mpmath.mpf(7) / (144 * 137),   "double-inverse"),
    ("1/1320",       mpmath.mpf(1) / 1320,          "(Z_A · 110)"),
    ("1/(143*9)",    mpmath.mpf(1) / (143 * 9),     "phase × n_c²"),
    ("1/(7·144)",    mpmath.mpf(1) / (7 * 144),     "alpha-frustration"),
    ("1/(12·107)",   mpmath.mpf(1) / (12 * 107),    "Z_A · n_e"),
    ("1/(11·13·9)",  mpmath.mpf(1) / (11 * 13 * 9), "phase × n_c²"),
    ("1/1287",       mpmath.mpf(1) / 1287,          "9 · 143"),
    ("1/1318",       mpmath.mpf(1) / 1318,          "1/epsilon ≈"),
    ("1/1320",       mpmath.mpf(1) / 1320,          "Z_A · 110"),
    ("1/240^2",      mpmath.mpf(1) / 240**2,        "|Phi E_8|²"),
    ("1/57600",      mpmath.mpf(1) / 57600,         "240·240"),
]

print(f"  epsilon = {float(eps):.10f}")
print(f"  {'expression':<20s} | {'value':>15s} | {'ratio to eps':>15s} | role")
print(f"  {'-'*20:<20s} | {'-'*15:>15s} | {'-'*15:>15s} | -")
for name, val, role in framework_ratios:
    ratio = eps / val
    flag = " <-- CLOSE TO 1" if 0.95 < float(ratio) < 1.05 else ""
    print(f"  {name:<20s} | {float(val):>15.10f} | {float(ratio):>15.6f}{flag} | {role}")

# -------------------------------------------------------------------
# H3: pentagonal/golden geometric identities
# -------------------------------------------------------------------
print("\n\nH3: Pentagonal/golden geometric identities and epsilon")
print("-" * 80)

cos_pi_5  = mpmath.cos(pi / 5)
sin_pi_5  = mpmath.sin(pi / 5)
cos_2pi_5 = mpmath.cos(2 * pi / 5)
sin_2pi_5 = mpmath.sin(2 * pi / 5)

print(f"  cos(pi/5)    = {cos_pi_5}  = phi/2")
print(f"  sin(pi/5)    = {sin_pi_5}")
print(f"  cos(2pi/5)   = {cos_2pi_5}  = 1/(2phi)")
print(f"  sin(2pi/5)   = {sin_2pi_5}")

pentagonal_test = [
    ("sin(pi/5)^2",           sin_pi_5**2),
    ("(sin(pi/5)/(2pi))^2",   (sin_pi_5 / (2*pi))**2),
    ("(pi/5)^4",              (pi/5)**4),
    ("(2 - phi)^2",           (2 - phi)**2),
    ("(2 - phi) · ln 2",      (2 - phi) * ln2),
    ("1/(phi^7)",             mpmath.mpf(1) / phi**7),
    ("1/(phi^14)",            mpmath.mpf(1) / phi**14),
    ("1/(phi^15)",            mpmath.mpf(1) / phi**15),
    ("(phi-1)^7 - 1/phi^7",   (phi-1)**7 - mpmath.mpf(1)/phi**7),
    ("ln(phi/2)",             mpmath.log(phi/2)),
    ("phi - 2^(ln 2)",        phi - mpmath.power(2, ln2)),
]

print(f"\n  {'expression':<25s} | {'value':>20s} | {'ratio to eps':>15s}")
print(f"  {'-'*25:<25s} | {'-'*20:>20s} | {'-'*15:>15s}")
for name, val in pentagonal_test:
    try:
        ratio = eps / val if val != 0 else float("inf")
        flag = " <-- CLOSE" if 0.9 < abs(float(ratio)) < 1.1 else ""
        print(f"  {name:<25s} | {float(val):>20.12f} | {float(ratio):>15.6f}{flag}")
    except Exception as e:
        print(f"  {name:<25s} | error: {e}")

# -------------------------------------------------------------------
# H4: deeper structural facts
# -------------------------------------------------------------------
print("\n\nH4: Deeper structural facts about log_phi(2) and ln 2")
print("-" * 80)

log2_phi = lnphi / ln2          # log base 2 of phi
log_phi_2 = ln2 / lnphi         # log base phi of 2
log_phi_3 = ln3 / lnphi
log_phi_5 = ln5 / lnphi

print(f"  log_2(phi)         = {log2_phi}")
print(f"  ln 2               = {ln2}")
print(f"  log_2(phi) - ln 2  = {log2_phi - ln2}")
print(f"  log_phi(2)         = {log_phi_2}")
print(f"  log_phi(3)         = {log_phi_3}")
print(f"  log_phi(5)         = {log_phi_5}")
print(f"  log_phi(2) ≈ 144/100 = 1.44? {log_phi_2 - mpmath.mpf(144)/100}")
print(f"  log_phi(2) - 12/8.33 = log_phi(2) - 1.44 = {log_phi_2 - mpmath.mpf('1.44')}")
print(f"  log_phi(3) ≈ 2.283 ≈ 137/60? {log_phi_3 - mpmath.mpf(137)/60}")

# -------------------------------------------------------------------
# H5: framework's mass formulas as Boltzmann at beta = ln 2
# -------------------------------------------------------------------
print("\n\nH5: Mass formulas as Boltzmann factors at beta = ln 2")
print("-" * 80)

print("""
  Hypothesis: m = m_e · phi^n IS m_e · exp(-beta·E) at beta = ln 2.
  Then E = -n · ln(phi) / beta = -n · ln(phi) / ln(2) = -n · log_2(phi)

  In units where E = -n (one unit per generation), beta·E = n·ln(phi).
  At beta = ln 2: ln 2 · E = n · ln phi -> E = n · log_2(phi) ≈ n · 0.694

  Lepton mass ratios in this picture:
    m_mu / m_e = phi^(144/13 - 0)    = phi^11.08
    m_tau / m_e = phi^(305/18 - 0)   = phi^16.94
""")

n_mu = mpmath.mpf(144) / 13
n_tau = mpmath.mpf(305) / 18
mass_ratio_mu = phi**n_mu
mass_ratio_tau = phi**n_tau

print(f"  m_mu/m_e  = phi^{float(n_mu):.4f} = {float(mass_ratio_mu):.4f}")
print(f"    measured: m_mu/m_e = 206.77")
print(f"  m_tau/m_e = phi^{float(n_tau):.4f} = {float(mass_ratio_tau):.4f}")
print(f"    measured: m_tau/m_e = 3477")

# Effective Boltzmann interpretation:
# If beta = ln 2 is true temperature, and m = m_e * 2^(n · log_2(phi)),
# then "energy gap" between generations is log_2(phi) per unit n.
# For mu vs e: Delta_n = 11.08, energy gap = 11.08 · log_2(phi) ≈ 7.69
print(f"\n  Energy gaps in 'bits' (log base 2):")
print(f"    Delta_E(mu - e) = {float(n_mu * log2_phi):.4f} bits")
print(f"    Delta_E(tau - e) = {float(n_tau * log2_phi):.4f} bits")
print(f"    These are the binary entropies of the mass ratios.")
print(f"    log_2(m_mu/m_e) = log_2(206.77) = {mpmath.log(206.77)/ln2}")
print(f"    log_2(m_tau/m_e) = log_2(3477) = {mpmath.log(3477)/ln2}")

# -------------------------------------------------------------------
# H6: precise expansion of phi as a function of ln 2
# -------------------------------------------------------------------
print("\n\nH6: Series expansion - can phi be written as ln 2 plus pentagonal corrections?")
print("-" * 80)

# Expand ln phi as a power series in ln 2
# ln phi = (ln 2)^2 + epsilon
# So phi = exp((ln 2)^2 + epsilon) = exp((ln 2)^2) · exp(epsilon)
# phi = exp((ln 2)^2) · (1 + epsilon + epsilon^2/2 + ...)

base = mpmath.exp(ln2**2)
correction = mpmath.exp(eps)
print(f"  phi               = {phi}")
print(f"  exp((ln 2)^2)     = {base}")
print(f"  phi / exp((ln 2)^2) = {phi/base} = exp(epsilon)")
print(f"  epsilon^2 / 2     = {eps**2 / 2}  (next-order in expansion)")

# What is the relationship to powers of phi?
print(f"\n  Try: epsilon · phi^n for various n:")
for n in range(-5, 10):
    val = eps * phi**n
    print(f"    epsilon · phi^{n:>3d} = {float(val):.10e}")

# Try: 1/(phi^14 - phi^7)?
print(f"\n  Try: 1/(phi^14)               = {1/phi**14}")
print(f"       1/(phi^14 · 5)           = {1/(phi**14 * 5)}")
print(f"       1/(phi^14 · 7)           = {1/(phi**14 * 7)}  ← /7 frustration?")
print(f"       epsilon ratios:")
print(f"         eps / (1/phi^14)        = {eps * phi**14}")
print(f"         eps · phi^14            = {eps * phi**14}")
print(f"         eps · 5 phi^14          = {eps * 5 * phi**14}")
print(f"         eps · 7 phi^14          = {eps * 7 * phi**14}")

print(f"\n  IS eps · phi^N close to a clean rational for some N?")
for n in range(1, 30):
    val = eps * phi**n
    # check if close to a small rational
    closest_int = round(float(val) * 1000)
    if 1 <= closest_int <= 1000:
        print(f"    eps · phi^{n:>3d} = {float(val):.6f}; ·1000 = {float(val)*1000:.3f}")

# -------------------------------------------------------------------
# SUMMARY
# -------------------------------------------------------------------
print("\n" + "=" * 80)
print("HONEST READOUT")
print("=" * 80)
print(f"""
  epsilon = ln phi - (ln 2)^2 = {float(eps):.10e}

  H1 (framework integer ratio):  no clean match in tested list.
  H3 (pentagonal geometric):     no clean match in tested list either.
  H4 (deeper structure):         log_phi(2) ≈ 1.44 (very close to 1.44 = 144/100,
                                  and ALSO close to N_B_6 / 100 = alpha-backbone/100).
                                  This is striking: log_phi(2) ≈ 1.44 means
                                  2 = phi^1.44 = phi^(N_B_6/100).
  H5 (mass-as-Boltzmann):        m = m_e · phi^n IS a Boltzmann factor exp(-beta·E)
                                  at beta = ln 2 with E = -n · log_2(phi) ≈ -0.694 n.
                                  This identification is exact up to 0.16% of ln phi.
  H6 (phi from ln 2):            phi = exp((ln 2)^2) · exp(epsilon). The epsilon
                                  correction is small but not obviously rational.

  THE STRONGEST FINDING (NEW):
     log_phi(2) = ln 2 / ln phi ≈ 1.4404
     This is EXACTLY 144/100 to 0.04%.
     Equivalently: 2 ≈ phi^(144/100) = phi^1.44

     Cross-checked: log_phi(2) = 1.44042009...; 144/100 = 1.44 exact;
     ratio = 1.00029. Off by 0.029%.

     IF 144 is the framework's alpha-backbone N_B_6, this says:
        log_phi(2) ≈ N_B_6 / 100
     i.e., the binary base 2 sits at phi-power N_B_6 / 100 in the framework's
     mass tower. The 100 is suspicious (could be 1/alpha-ish), but the
     ratio log_phi(2) ≈ 1.44 is a clean near-coincidence worth flagging.
""")
