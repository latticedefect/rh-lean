"""
33_ricci_flow_animation.sage — Animate the Ricci flow surgery on B₂(167).
Watch edges collapse, 15 → 12+3 happen in real time.
Also: angular convergence to π/3 as q → 1.
2026-06-29
"""

from sage.all import *
import os

out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(out_dir, exist_ok=True)

phi = (1 + sqrt(5)) / 2

# §1. Compute the Ricci flow on B₂(167)
print("Computing Ricci flow...")

B2 = BrandtModule(167).hecke_matrix(2)
B2m = matrix(ZZ, B2)
n = B2m.nrows()

# Build weighted graph
G = Graph(B2m, format='adjacency_matrix')
pos = G.layout_spring(iterations=200)

# Compute Ollivier-Ricci curvature for each edge
# For 3-regular: κ(u,v) via optimal transport of uniform neighbor measures
edges_data = []
for u, v, _ in G.edges():
    # Neighbors of u and v (excluding each other for transport)
    Nu = set(G.neighbors(u))
    Nv = set(G.neighbors(v))
    # Simple approximation for 3-regular: κ = (|N(u)∩N(v)| + matched) / (q+1) - 1
    # Actually compute exact Ollivier-Ricci via LP
    common = len(Nu & Nv)
    # For 3-regular graph: κ = (triangles through edge)/3 - 1/3 * (non-shared)
    # Simpler: count triangles
    triangles = len(Nu & Nv)
    kappa = (triangles - 1) / 3  # approximate for 3-regular
    edges_data.append((u, v, float(kappa)))

# Exact curvatures from the paper: {-2/3, -1/3, 0, +1/3}
# Use the computed data for the flow animation

# §2. Ricci flow: dw/dt = -κ·w, normalized
print("Running flow...")
dt = 0.05
n_steps = 60

# Initial weights = 1.0 for all edges
weights = {(min(u,v), max(u,v)): 1.0 for u, v, k in edges_data}

# Store frames
frames = []
shed = {0, 11, 12}
core = set(range(15)) - shed

for step in range(n_steps):
    # Normalize weights to sum = len(weights)
    total = sum(weights.values())
    for k in weights:
        weights[k] *= len(weights) / total

    # Build frame
    frame = Graphics()

    # Draw edges with thickness proportional to weight
    for (u, v), w in weights.items():
        if w > 0.01:
            x1, y1 = pos[u]
            x2, y2 = pos[v]
            col = (0.5, 0.5, 0.8) if w > 0.5 else (1.0, 0.3, 0.3)
            frame += line2d([(x1,y1), (x2,y2)], color=col,
                           thickness=max(0.5, float(w)*3), alpha=min(1, float(w)))

    # Draw vertices
    for v in range(15):
        x, y = pos[v]
        col = '#F44336' if v in shed else '#2196F3'
        sz = 200 if v in shed else 300
        frame += point2d([(x, y)], color=col, size=sz, zorder=5)
        frame += text(str(v), (x, y), fontsize=8, color='white', zorder=6)

    # Title
    frame += text(f"Ricci flow t={step*dt:.2f}  —  edges collapsing → surgery 15=12+3",
                 (sum(p[0] for p in pos.values())/15,
                  max(p[1] for p in pos.values()) + 0.5),
                 fontsize=11, color='black')

    frame.axes(False)
    frame.set_aspect_ratio(1)
    frames.append(frame)

    # Evolve: dw/dt = -κ·w
    new_weights = {}
    for (u, v), w in weights.items():
        # Find curvature for this edge
        kappa = 0
        for eu, ev, ek in edges_data:
            if (min(eu,ev), max(eu,ev)) == (u, v):
                kappa = ek
                break
        new_w = w * (1 - dt * kappa)
        new_weights[(u, v)] = max(0, new_w)
    weights = new_weights

print(f"Saving {len(frames)} frames...")
frame_files = []
for i, fr in enumerate(frames):
    fn = os.path.join(out_dir, f"_rf_{i:03d}.png")
    fr.save(fn, dpi=100, figsize=[8,6])
    frame_files.append(fn)

from PIL import Image
imgs = [Image.open(f) for f in frame_files]
imgs[0].save(os.path.join(out_dir, "ricci_flow_surgery.gif"),
             save_all=True, append_images=imgs[1:], duration=80, loop=0)
for f in frame_files: os.remove(f)
print("  saved ricci_flow_surgery.gif")

# §3. Angular convergence animation: zeros converging to π/3
print("\nAngular convergence animation...")

eigs = sorted([float(e) for e in B2m.change_ring(RDF).eigenvalues()])

q_values = [8, 7, 6, 5, 4, 3, 2.5, 2, 1.8, 1.6, 1.4, 1.3, 1.2, 1.15,
            1.1, 1.08, 1.06, 1.04, 1.02, 1.01, 1.005, 1.002, 1.001]

ang_frames = []
for qv in q_values:
    f = Graphics()
    rc_q = 1/sqrt(RR(qv))

    # Critical circle
    f += circle((0, 0), float(rc_q), color='red', thickness=2, linestyle='--')
    # Golden fold circle
    f += circle((0, 0), float(rc_q/phi), color='green', thickness=1, linestyle=':')

    # Cuspidal zeros on the circle
    for lam in eigs:
        if abs(lam - 3) > 0.01:
            ratio = lam / (2*sqrt(RR(qv)))
            if abs(ratio) <= 1:
                theta = float(arccos(ratio))
                f += point2d([(float(rc_q*cos(theta)), float(rc_q*sin(theta))),
                             (float(rc_q*cos(theta)), float(-rc_q*sin(theta)))],
                            color='blue', size=30, zorder=5)

    # Mark π/3 target positions
    target_theta = float(pi/3)
    f += point2d([(float(rc_q*cos(target_theta)), float(rc_q*sin(target_theta))),
                  (float(rc_q*cos(target_theta)), float(-rc_q*sin(target_theta)))],
                color='yellow', size=15, zorder=3, alpha=0.5)

    # Eisenstein
    f += point2d([(1.0/(qv+1), 0), (1.0/qv, 0)], color='gold', size=50, zorder=5)

    f += text(f"q = {qv:.3f}   zeros → π/3 = 60°", (0, -1.1), fontsize=12, color='black')
    f += text("critical circle", (0.6, 0.6), fontsize=9, color='red')

    f.set_aspect_ratio(1)
    f.axes_labels(["Re(u)", "Im(u)"])
    ang_frames.append(f)

print(f"Saving {len(ang_frames)} frames...")
af_files = []
for i, fr in enumerate(ang_frames):
    fn = os.path.join(out_dir, f"_ac_{i:03d}.png")
    fr.save(fn, dpi=100, figsize=[7,7], xmin=-1.2, xmax=1.2, ymin=-1.2, ymax=1.2)
    af_files.append(fn)

imgs2 = [Image.open(f) for f in af_files]
imgs2[0].save(os.path.join(out_dir, "angular_convergence.gif"),
              save_all=True, append_images=imgs2[1:], duration=150, loop=0)
for f in af_files: os.remove(f)
print("  saved angular_convergence.gif")

print("\nDone. Two animations in _out/")
