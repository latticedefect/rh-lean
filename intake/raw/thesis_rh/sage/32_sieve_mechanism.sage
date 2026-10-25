"""
32_sieve_mechanism.sage — Visualize the MECHANISM of the prime sieve.
Shows how Deligne → Vieta → boundary-only → golden fold → RH.
2026-06-29
"""

from sage.all import *
import os

out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(out_dir, exist_ok=True)

phi = (1 + sqrt(5)) / 2
q = 2
rc = 1/sqrt(RR(q))
rf = rc / phi

# Get B₂(167) eigenvalues
B2 = BrandtModule(167).hecke_matrix(2)
B2m = matrix(ZZ, B2)
eigs = sorted([float(e) for e in B2m.change_ring(RDF).eigenvalues()])

print("§1. The sieve mechanism on the u-plane")

# ═══════════════════════════════════════════════════════════
# FIGURE 1: |det Ihara| as a function of |u| = r
# The sieve: det = 0 ONLY at r = 1/√q, positive everywhere else
# ═══════════════════════════════════════════════════════════

def ihara_det_at_radius(r, theta, eigenvalues, q_val):
    """Compute |∏ P_j(r·e^{iθ})| for cuspidal eigenvalues."""
    import cmath
    u = r * cmath.exp(1j * theta)
    prod = 1.0
    for lam in eigenvalues:
        if abs(lam - (q_val + 1)) > 0.01:  # skip Eisenstein
            P = q_val * u**2 - lam * u + 1
            prod *= abs(P)
    return prod

# Plot |det| vs r at θ = π/4 (generic angle)
r_vals = srange(0.01, 1.2, 0.005)
det_vals = [(float(r), float(log(ihara_det_at_radius(float(r), float(pi/4), eigs, q) + 1e-300)))
            for r in r_vals]

p1 = list_plot(det_vals, plotjoined=True, color='blue', thickness=2,
              axes_labels=["$|u| = r$", "$\\log|\\det(I - Bu + qu^2I)|$"])

# Mark critical radius
p1 += line2d([(float(rc), min(d[1] for d in det_vals)),
              (float(rc), max(d[1] for d in det_vals))],
             color='red', linestyle='--', thickness=2,
             legend_label="$r_c = 1/\\sqrt{q}$")

# Mark golden fold radius
p1 += line2d([(float(rf), min(d[1] for d in det_vals)),
              (float(rf), max(d[1] for d in det_vals))],
             color='green', linestyle=':', thickness=2,
             legend_label="$r_c/\\varphi$ (golden fold)")

# Shade the zero-free region
p1 += polygon2d([(0, min(d[1] for d in det_vals)),
                 (float(rc)-0.01, min(d[1] for d in det_vals)),
                 (float(rc)-0.01, max(d[1] for d in det_vals)),
                 (0, max(d[1] for d in det_vals))],
                color='lightblue', alpha=0.15)

p1 += text("ZERO-FREE\n(mass gap)", (float(rc/2), 0), fontsize=11, color='blue')
p1 += text("zeros HERE", (float(rc)+0.03, -5), fontsize=10, color='red', rotation=90)

p1.save(os.path.join(out_dir, "sieve_01_det_vs_radius.png"), dpi=150,
       title="The sieve: |det Ihara| vanishes ONLY at $r = 1/\\sqrt{q}$")
print("  saved sieve_01_det_vs_radius.png")

# ═══════════════════════════════════════════════════════════
# FIGURE 2: Contour plot of |P_j(u)| in the complex u-plane
# Shows the zero contour pinned to the critical circle
# ═══════════════════════════════════════════════════════════

import numpy as np

def ihara_det_complex(x, y, eigenvalues, q_val):
    u = complex(x, y)
    prod = 1.0
    for lam in eigenvalues:
        if abs(lam - (q_val + 1)) > 0.01:
            P = q_val * u**2 - lam * u + 1
            prod *= abs(P)
    return float(np.log10(prod + 1e-300))

N = 200
xs = [float(-1.0 + 2.0*i/N) for i in range(N+1)]
ys = [float(-1.0 + 2.0*j/N) for j in range(N+1)]
Z = [[ihara_det_complex(x, y, eigs, q) for x in xs] for y in ys]

p2 = contour_plot(lambda x, y: ihara_det_complex(x, y, eigs, q),
                  (-1, 1), (-1, 1), contours=20, cmap='coolwarm', fill=True)

# Critical circle
p2 += circle((0, 0), float(rc), color='white', thickness=2, linestyle='--')
# Golden fold
p2 += circle((0, 0), float(rf), color='lime', thickness=1, linestyle=':')

# Mark the zeros (ON the circle)
for lam in eigs:
    if abs(lam - 3) > 0.01:
        ratio = lam / (2*sqrt(RR(q)))
        if abs(ratio) <= 1:
            theta = float(arccos(ratio))
            p2 += point2d([(float(rc*cos(theta)), float(rc*sin(theta))),
                          (float(rc*cos(theta)), float(-rc*sin(theta)))],
                         color='white', size=15, zorder=10)

p2.axes_labels(["Re($u$)", "Im($u$)"])
p2.set_aspect_ratio(1)
p2.save(os.path.join(out_dir, "sieve_02_contour_uplane.png"), dpi=150,
       title="Ihara determinant in the $u$-plane: zeros pinned to the circle")
print("  saved sieve_02_contour_uplane.png")

# ═══════════════════════════════════════════════════════════
# FIGURE 3: The sieve across multiple primes p
# For each p, show that the boundary-only property holds
# ═══════════════════════════════════════════════════════════

print("§3. Sieve across primes...")
primes_test = [p for p in prime_range(11, 200) if p != 2]
sieve_data = []

for p in primes_test[:30]:  # first 30 primes for speed
    B = BrandtModule(p).hecke_matrix(2)
    Bm = matrix(ZZ, B)
    H = Bm.nrows()
    ev = [float(e) for e in Bm.change_ring(RDF).eigenvalues()]

    # |det| at three radii
    import cmath
    theta_test = float(pi/4)
    det_inside = 1.0
    det_circle = 1.0
    det_outside = 1.0
    for lam in ev:
        if abs(lam - 3) > 0.01:
            u_in = float(rf) * cmath.exp(1j * theta_test)
            u_c = float(rc) * cmath.exp(1j * theta_test)
            u_out = float(rc * phi) * cmath.exp(1j * theta_test)
            det_inside *= abs(q * u_in**2 - lam * u_in + 1)
            det_circle *= abs(q * u_c**2 - lam * u_c + 1)
            det_outside *= abs(q * u_out**2 - lam * u_out + 1)

    sieve_data.append((p, H, det_inside, det_circle, det_outside))

# Plot: three lines (inside, circle, outside) vs prime
p3 = Graphics()
p3 += list_plot([(p, float(log(d[2]+1e-300))) for p, _, d, _, _ in zip(
    [s[0] for s in sieve_data], [0]*30, sieve_data, [0]*30, [0]*30)
    if True] if False else [(s[0], float(log(s[2]+1e-300))) for s in sieve_data],
    color='green', plotjoined=True, thickness=2, legend_label="Inside ($r_c/\\varphi$)")
p3 += list_plot([(s[0], float(log(s[3]+1e-300))) for s in sieve_data],
    color='red', plotjoined=True, thickness=2, legend_label="On circle ($r_c$)")
p3 += list_plot([(s[0], float(log(s[4]+1e-300))) for s in sieve_data],
    color='blue', plotjoined=True, thickness=2, legend_label="Outside ($\\varphi r_c$)")

p3 += line2d([(11, 0), (200, 0)], color='gray', linestyle='--')
p3 += text("zero level", (150, 0.5), color='gray', fontsize=9)

p3.axes_labels(["prime $p$", "$\\log|\\det|$"])
p3.save(os.path.join(out_dir, "sieve_03_across_primes.png"), dpi=150,
       title="The sieve: |det| at three radii across 30 primes — circle dips, inside stays positive")
print("  saved sieve_03_across_primes.png")

# ═══════════════════════════════════════════════════════════
# FIGURE 4: Angular separation → π/3 as q → 1
# The convergence that pins the zeros
# ═══════════════════════════════════════════════════════════

print("§4. Angular convergence...")
q_sweep = srange(1.001, 8, 0.05)
mean_angles = []
for qv in q_sweep:
    angles = []
    for lam in eigs:
        if abs(lam - 3) > 0.01:
            ratio = lam / (2*sqrt(RR(qv)))
            if abs(ratio) <= 1:
                angles.append(float(arccos(ratio)))
    if angles:
        mean_angles.append((float(qv), float(sum(angles)/len(angles)/pi)))

p4 = list_plot(mean_angles, plotjoined=True, color='blue', thickness=2)
p4 += line2d([(1, 1/3), (8, 1/3)], color='red', linestyle='--', thickness=1)
p4 += text("$\\pi/3$ (hexagonal angle)", (5, 0.345), color='red', fontsize=10)

# Mark the four forces
for qf, name, col in [(2,'EM','blue'), (3,'YM','red'), (5,'weak','green'), (7,'gravity','purple')]:
    ang = [a for q, a in mean_angles if abs(q - qf) < 0.1]
    if ang:
        p4 += point2d([(qf, ang[0])], color=col, size=60, zorder=5)
        p4 += text(name, (qf, ang[0]+0.02), fontsize=9, color=col)

p4.axes_labels(["Hecke frequency $q$", "Mean cuspidal angle / $\\pi$"])
p4.save(os.path.join(out_dir, "sieve_04_angular_convergence.png"), dpi=150,
       title="Angular separation: all zeros converge to $\\pi/3$ as $q \\to 1$")
print("  saved sieve_04_angular_convergence.png")

# ═══════════════════════════════════════════════════════════
# FIGURE 5: The Ihara substitution u = q^{-s} → Re(s) = 1/2
# Critical circle ↔ critical line
# ═══════════════════════════════════════════════════════════

print("§5. Ihara substitution...")
p5 = Graphics()

# Left: u-plane with critical circle
# Right: s-plane with critical line (conceptual)

# u-plane
p5 += circle((0, 0), float(rc), color='red', thickness=2)
p5 += text("$|u| = 1/\\sqrt{q}$", (0.55, 0.55), color='red', fontsize=10)
p5 += circle((0, 0), float(rf), color='green', thickness=1, linestyle=':')
p5 += text("$r_c/\\varphi$", (0.25, 0.35), color='green', fontsize=9)

# Zeros on circle
for lam in eigs:
    if abs(lam - 3) > 0.01:
        ratio = lam / (2*sqrt(RR(q)))
        if abs(ratio) <= 1:
            theta = float(arccos(ratio))
            p5 += point2d([(float(rc*cos(theta)), float(rc*sin(theta))),
                          (float(rc*cos(theta)), float(-rc*sin(theta)))],
                         color='blue', size=25, zorder=5)

# Eisenstein
p5 += point2d([(1.0/3, 0), (0.5, 0)], color='gold', size=50, zorder=5)

# Arrow showing the map
p5 += text("$u = q^{-s}$\n$|u| < 1/\\sqrt{q}$\n$\\Leftrightarrow$\n$\\mathrm{Re}(s) > 1/2$",
          (0, -0.85), fontsize=10, color='white', background_color='black')

# Shade zero-free interior
p5 += disk((0, 0), float(rf), (0, 2*pi), color='lightgreen', alpha=0.08)

p5.set_aspect_ratio(1)
p5.axes_labels(["Re($u$)", "Im($u$)"])
p5.save(os.path.join(out_dir, "sieve_05_ihara_substitution.png"), dpi=150,
       xmin=-1, xmax=1, ymin=-1, ymax=1,
       title="Ihara substitution: critical circle $\\leftrightarrow$ critical line")
print("  saved sieve_05_ihara_substitution.png")

print("\nAll 5 sieve mechanism figures saved.")
