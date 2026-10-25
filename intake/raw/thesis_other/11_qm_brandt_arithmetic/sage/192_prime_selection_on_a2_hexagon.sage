# =============================================================================
# 192_prime_selection_on_a2_hexagon.sage
#
# How does arithmetic prime selection act on the A2 color hexagon?
#
# Exact questions:
#   1. Does p mod 3 decide whether the norm-p A2 shell is absent, one hexagon,
#      or two oriented hexagons?
#   2. Does Frobenius at an odd prime p != 3 preserve or reverse the hexagon
#      winding/chirality?
#   3. What does this do at the framework levels and force primes?
#   4. How does it compose with the thesis's existing electron depth n_e=107,
#      collective closure 428/429, and golden-cascade rung p=107?
#
# Only small integer enumeration and matrices of size at most 6x6 are used.
#
# Date: 2026-09-09
# Framework author: Tom Blackburn
# =============================================================================

from sage.all import *
import json
import os

checks = []


def check(name, condition):
    ok = bool(condition)
    checks.append((name, ok))
    print("[%s] %s" % ("PASS" if ok else "FAIL", name))
    if not ok:
        raise AssertionError(name)


def chi3(n):
    """Nontrivial Dirichlet character modulo 3."""
    residue = ZZ(n) % 3
    if residue == 0:
        return ZZ(0)
    return ZZ(1) if residue == 1 else ZZ(-1)


def a2_prime_formula(p):
    """r_A2(2p)=6 sum_{d|p} chi_3(d) for prime p."""
    return ZZ(6) * (ZZ(1) + chi3(p))


def a2_norm_count(p):
    """Count (x,y) with x^2-xy+y^2=p, the A2 norm-p shell."""
    bound = ZZ(ceil(2 * sqrt(RR(p)))) + 2
    return ZZ(sum(1 for x in range(-bound, bound + 1)
                  for y in range(-bound, bound + 1)
                  if x * x - x * y + y * y == p))


def shell_type(p):
    if p == 3:
        return "ramified: one hexagon"
    if p % 3 == 1:
        return "split: two oriented hexagons"
    return "inert: no norm-p hexagon"


def eisenstein_orientation(p):
    if p == 3:
        return "ramified"
    return "preserved" if p % 3 == 1 else "reversed"


print("=" * 82)
print(" RECEIPT 192: PRIME SELECTION ON THE A2 COLOR HEXAGON")
print("=" * 82)

here = os.path.dirname(__file__)
source_path = os.path.join(here, "_out", "191_a2_color_walk_and_confinement_energy.json")
with open(source_path) as handle:
    source = json.load(handle)

check("dependency is receipt 191", source["receipt"] == 191)
check("receipt 191 recorded a complete exact run",
      source["checks_passed"] == source["checks_total"] == 48)

# -----------------------------------------------------------------------------
# 1. Prime shell selection by the Eisenstein character
# -----------------------------------------------------------------------------
test_primes = list(prime_range(2, 400))
check("A2 divisor-sum formula matches direct shells at every prime below 400",
      all(a2_norm_count(p) == a2_prime_formula(p) for p in test_primes))
check("the ramified prime 3 produces exactly one six-node shell",
      a2_norm_count(3) == 6)
check("every tested split prime produces twelve nodes, two oriented hexagons",
      all(a2_norm_count(p) == 12 for p in test_primes if p % 3 == 1))
check("every tested inert prime produces no norm-p A2 node",
      all(a2_norm_count(p) == 0 for p in test_primes if p % 3 == 2))

# This classification is not a unique level selector.  Record the base rates
# so the residue condition is not misrepresented as selecting 167 by itself.
split_tested = [p for p in test_primes if p != 3 and p % 3 == 1]
inert_tested = [p for p in test_primes if p % 3 == 2]
check("both Eisenstein prime classes contain many levels below 400",
      len(split_tested) > 20 and len(inert_tested) > 20)

# -----------------------------------------------------------------------------
# 2. Frobenius orientation on the sixfold phase
# -----------------------------------------------------------------------------
K6 = CyclotomicField(6)
z6 = K6.gen()
framework_levels = [167, 197, 263, 349]

for p in framework_levels:
    check("level %d is coprime to the hexagon conductor" % p, gcd(p, 6) == 1)
    if p % 6 == 1:
        check("level %d Frobenius preserves zeta_6" % p, z6 ** p == z6)
    else:
        check("level %d Frobenius conjugates zeta_6" % p, z6 ** p == z6 ** (-1))

# On Fourier winding k, the same action sends k to p*k mod 6.  It preserves
# the hexagon Laplacian energy while fixing or reversing orientation.
def hex_energy(k):
    return K6(2) - z6 ** k - z6 ** (-k)

for p in framework_levels:
    check("level %d Frobenius preserves every hexagon energy" % p,
          all(hex_energy((p * k) % 6) == hex_energy(k) for k in range(6)))

check("p=1 mod 6 fixes every winding label",
      all((349 * k) % 6 == k for k in range(6)))
check("p=5 mod 6 reverses every winding label",
      all((167 * k) % 6 == (-k) % 6 for k in range(6)))

# -----------------------------------------------------------------------------
# 3. Framework level and force tables
# -----------------------------------------------------------------------------
expected_level_data = {
    167: (5, 2, 0, "reversed", True, True, -1, -1),
    197: (5, 2, 0, "reversed", True, False, 1, -1),
    263: (5, 2, 0, "reversed", True, True, 1, -1),
    349: (1, 1, 12, "preserved", False, False, -1, 1),
}

level_rows = []
for p in framework_levels:
    row = {
        "p": int(p),
        "p_mod_6": int(p % 6),
        "p_mod_3": int(p % 3),
        "a2_shell_nodes": int(a2_norm_count(p)),
        "a2_shell_type": shell_type(p),
        "hexagon_orientation": eisenstein_orientation(p),
        "omega_corner_present": bool(p % 3 == 2),
        "gaussian_corner_present": bool(p % 4 == 3),
        "sqrt_minus_7_symbol": int(kronecker(-7, p)),
        "golden_symbol": int(kronecker(5, p)),
    }
    level_rows.append(row)
    expected = expected_level_data[p]
    check("level %d exact selector tuple" % p,
          (row["p_mod_6"], row["p_mod_3"], row["a2_shell_nodes"],
           row["hexagon_orientation"], row["omega_corner_present"],
           row["gaussian_corner_present"], row["sqrt_minus_7_symbol"],
           row["golden_symbol"]) == expected)

force_roles = {2: "electromagnetic", 3: "strong", 5: "weak", 7: "gravity"}
expected_force_nodes = {2: 0, 3: 6, 5: 0, 7: 12}
force_rows = []
for q in [2, 3, 5, 7]:
    row = {
        "q": int(q),
        "role": force_roles[q],
        "q_mod_3": int(q % 3),
        "a2_shell_nodes": int(a2_norm_count(q)),
        "a2_shell_type": shell_type(q),
        "eisenstein_orientation": eisenstein_orientation(q),
    }
    force_rows.append(row)
    check("force prime %d has the predicted A2 shell count" % q,
          row["a2_shell_nodes"] == expected_force_nodes[q])

check("strong prime q=3 is the unique one-hexagon force prime",
      [row["q"] for row in force_rows if row["a2_shell_nodes"] == 6] == [3])
check("gravity prime q=7 is the split two-hexagon force prime",
      [row["q"] for row in force_rows if row["a2_shell_nodes"] == 12] == [7])

# -----------------------------------------------------------------------------
# 4. Existing electron-depth and cascade composition
# -----------------------------------------------------------------------------
# Keep four thesis objects distinct:
#   * n_e(abs)=107 is the absolute electron phi-depth;
#   * the electron is the zero point of the relative lepton ladder;
#   * p=107 is also a golden-cascade level with H(107)=10=T_4;
#   * p_e=197 is the electron's Brandt particle level.
# Receipt 192 does not re-select or replace any of them.
n_e_abs = ZZ(107)
n_e_relative = ZZ(0)
electron_level = ZZ(197)

F = [ZZ(0), ZZ(1)]
for _ in range(2, 11):
    F.append(F[-1] + F[-2])

check("existing electron depth route Z_A*n_c^2-1 gives 107",
      12 * 3 ** 2 - 1 == n_e_abs)
check("existing electron depth route N_B6-(Z_B^2+1) gives 107",
      144 - (6 ** 2 + 1) == n_e_abs)
check("existing Fibonacci route 2*F_10-F_4 gives 107",
      2 * F[10] - F[4] == n_e_abs)
check("electron absolute depth is prime", is_prime(n_e_abs))
check("electron relative ladder depth remains the zero anchor",
      n_e_relative == 0)
check("electron depth and electron Brandt level are distinct integers",
      n_e_abs != electron_level)

# Existing collective closure (Lean: Framework.Substrate.CollectiveClosure).
electron_cells = ZZ(4) * n_e_abs
photon_cells = lcm(ZZ(3), ZZ(143))
check("existing collective electron span is 4*107=428",
      electron_cells == 428)
check("existing photon closure is lcm(3,143)=429",
      photon_cells == 429)
check("electron collective span is one cell short of photon closure",
      photon_cells - electron_cells == 1)
check("428 carries the existing inverse residues mod 3 and mod 143",
      (electron_cells % 3, electron_cells % 143) == (2, 142))

# Use the saved cascade census rather than rebuilding Brandt modules here.
cascade_path = os.path.join(
    here, "..", "..", "experiments", "sage", "ch14_number_theory",
    "_out", "160_cascade_census.json")
with open(cascade_path) as handle:
    cascade = json.load(handle)
cascade_107_rows = [row for row in cascade["golden_primes"] if row["p"] == 107]
check("saved golden-cascade census contains exactly one p=107 row",
      len(cascade_107_rows) == 1)
cascade_107 = cascade_107_rows[0]
check("saved p=107 Brandt dimension is H(107)=10=T_4",
      cascade_107["dim"] == 10 and cascade_107["triangular"] == 4)

# New A2/Frobenius information attached to the already-derived depth.
check("depth prime 107 is Eisenstein-inert with no norm-107 A2 shell",
      n_e_abs % 3 == 2 and a2_norm_count(n_e_abs) == 0)
check("depth prime 107 reverses the sixfold winding",
      n_e_abs % 6 == 5 and z6 ** n_e_abs == z6 ** (-1))

electron_depth_composition = {
    "absolute_phi_depth": int(n_e_abs),
    "relative_lepton_depth": int(n_e_relative),
    "electron_brandt_level": int(electron_level),
    "collective_electron_cells": int(electron_cells),
    "photon_closure_cells": int(photon_cells),
    "closure_deficit_cells": int(photon_cells - electron_cells),
    "cascade_level": int(107),
    "cascade_brandt_dimension": int(cascade_107["dim"]),
    "cascade_triangular_index": int(cascade_107["triangular"]),
    "a2_shell_nodes_at_107": int(a2_norm_count(n_e_abs)),
    "frobenius_orientation_at_107": eisenstein_orientation(n_e_abs),
    "scope": "existing depth, cascade level, collective span, and electron particle level are distinct objects",
}

# -----------------------------------------------------------------------------
# 5. Status boundary and output
# -----------------------------------------------------------------------------
print("\nDERIVATION STATUS")
print("  EXACT: p mod 3 selects absent / one / two A2 hexagon shells")
print("  EXACT: unramified level Frobenius preserves or reverses winding chirality")
print("  EXACT: the four framework levels split 3 reversed/inert + 1 preserved/split")
print("  EXACT: among q={2,3,5,7}, q=3 gives one hexagon and q=7 gives two")
print("  EXACT: existing n_e=107 is inert/reversing and 4*n_e=428 is one short of 429")
print("  EXACT: saved cascade data has p=107 at H(107)=10=T_4")
print("  GUARD: the residue class alone does not uniquely select a framework level")
print("  GUARD: n_e=107, cascade level 107, and electron Brandt level 197 are distinct")
print("  OPEN: derive the microscopic coupling of the selected shell to the existing particle data")

out_dir = os.path.join(here, "_out")
os.makedirs(out_dir, exist_ok=True)
out_path = os.path.join(out_dir, "192_prime_selection_on_a2_hexagon.json")

check("all recorded assertions passed before finalization", all(ok for _, ok in checks))

payload = {
    "receipt": int(192),
    "dependency": "191_a2_color_walk_and_confinement_energy.json",
    "dependency_checks": "48/48",
    "a2_prime_shell_formula": "r_A2(2p)=6(1+chi_3(p))",
    "shell_selection": {
        "p=3": "6 nodes: one ramified hexagon",
        "p=1 mod 3": "12 nodes: two oriented split hexagons",
        "p=2 mod 3": "0 nodes: inert, no norm-p hexagon",
    },
    "frobenius_winding_action": "k maps to p*k mod 6; for odd p>3 this fixes k at p=1 mod 6 and sends k to -k at p=5 mod 6",
    "level_rows": level_rows,
    "force_rows": force_rows,
    "electron_depth_composition": electron_depth_composition,
    "cascade_dependency": "experiments/sage/ch14_number_theory/_out/160_cascade_census.json",
    "base_rate_guard": {
        "prime_bound": int(400),
        "split_prime_count_excluding_3": int(len(split_tested)),
        "inert_prime_count": int(len(inert_tested)),
        "conclusion": "mod-3 shell type classifies but does not uniquely select 167 or a lepton level",
    },
    "status": "prime selection adds shell availability and chirality to the thesis's already-existing electron depth, generation, closure, and level data; their microscopic coupling remains open",
    "checks_passed": int(sum(1 for _, ok in checks if ok)),
    "checks_total": int(len(checks)),
}

with open(out_path, "w") as handle:
    json.dump(payload, handle, indent=2, sort_keys=True)
    handle.write("\n")

print("\n%d/%d ASSERTIONS PASSED" % (payload["checks_passed"], payload["checks_total"]))
print("machine output: %s" % out_path)
print("=" * 82)
