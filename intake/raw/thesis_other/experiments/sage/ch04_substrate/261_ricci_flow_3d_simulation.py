"""
SIMULATION 261: Real 3D Ricci flow on B₂(167) — PyVista animation
==================================================================
Runs the full Wasserstein-1 Ollivier-Ricci flow on the actual Brandt
matrix and renders the graph in 3D with edge tubes whose thickness
evolves with the flow weights.

Exports frames as PNG for assembly into video.

Tom Blackburn, 2026-06-22
"""
import numpy as np
import pyvista as pv
import networkx as nx
from scipy.optimize import linprog
import os, time

start = time.time()

# ═══════════════════════════════════════════════════════════════════
# Build B₂(167) from scratch (no Sage dependency for visualization)
# ═══════════════════════════════════════════════════════════════════

# The explicit 15x15 Brandt matrix (from Sage BrandtModule(167).hecke_matrix(2))
B = np.array([
    [1,2,0,0,0,0,0,0,0,0,0,0,0,0,0],
    [1,0,1,1,0,0,0,0,0,0,0,0,0,0,0],
    [0,1,0,0,0,0,0,0,0,1,0,1,0,0,0],
    [0,1,0,0,1,0,1,0,0,0,0,0,0,0,0],
    [0,0,0,1,0,1,0,0,1,0,0,0,0,0,0],
    [0,0,0,0,1,0,1,0,0,0,1,0,0,0,0],
    [0,0,0,1,0,1,0,1,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,1,0,1,0,0,0,0,1,0],
    [0,0,0,0,1,0,0,1,0,0,0,0,0,1,0],
    [0,0,1,0,0,0,0,0,0,0,1,0,1,0,0],
    [0,0,0,0,0,1,0,0,0,1,0,0,0,0,1],
    [0,0,3,0,0,0,0,0,0,0,0,0,0,0,0],
    [0,0,0,0,0,0,0,0,0,1,0,0,2,0,0],
    [0,0,0,0,0,0,0,1,1,0,0,0,0,0,1],
    [0,0,0,0,0,0,0,0,0,0,1,0,0,1,1],
], dtype=float)

n = 15

# Build undirected edge list
edges = []
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            edges.append((i, j))

print(f"B₂(167): {n} vertices, {len(edges)} edges")

# Shortest path distances
nxG = nx.Graph()
for i, j in edges:
    nxG.add_edge(i, j)
dist = dict(nx.all_pairs_shortest_path_length(nxG))

# ═══════════════════════════════════════════════════════════════════
# Ollivier-Ricci curvature via linear programming
# ═══════════════════════════════════════════════════════════════════

def ollivier_curvature(W, i, j):
    """Full Wasserstein-1 Ollivier-Ricci curvature."""
    d_ij = dist[i][j]
    if d_ij == 0:
        return 0.0
    deg_i = W[i].sum()
    deg_j = W[j].sum()
    if deg_i < 1e-15 or deg_j < 1e-15:
        return 0.0
    mu_i = W[i] / deg_i
    mu_j = W[j] / deg_j

    # Wasserstein-1 via LP
    # Variables: f[a*n + b] = transport from a to b
    nn = n * n
    c = np.array([dist[a][b] for a in range(n) for b in range(n)], dtype=float)

    # Equality constraints: row sums = mu_i, col sums = mu_j
    A_eq = np.zeros((2*n, nn))
    b_eq = np.zeros(2*n)
    for a in range(n):
        for b in range(n):
            A_eq[a, a*n + b] = 1.0  # row sum for source a
            A_eq[n + b, a*n + b] = 1.0  # col sum for target b
        b_eq[a] = mu_i[a]
        b_eq[n + a] = mu_j[a]

    result = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method='highs')
    if result.success:
        return 1.0 - result.fun / d_ij
    return 0.0

# ═══════════════════════════════════════════════════════════════════
# 3D layout — force-directed in 3D
# ═══════════════════════════════════════════════════════════════════

pos_3d = nx.spring_layout(nxG, dim=3, iterations=200, seed=42)
coords = np.array([pos_3d[i] for i in range(n)])

# Scale up for visibility
coords *= 5.0

# Vertex classifications
shed_verts = {0, 11, 12}
triangle_verts = {7, 8, 13}
dead_edges = {(0,1), (2,11), (7,8), (9,12)}
triangle_edges_set = {(7,8), (7,13), (8,13)}

# ═══════════════════════════════════════════════════════════════════
# Run flow and capture frames
# ═══════════════════════════════════════════════════════════════════

outdir = "/Users/tbids/Projects/New Physics/thesis_final/experiments/sage/ch04_substrate/_out/261_frames"
os.makedirs(outdir, exist_ok=True)

W = B.copy().astype(float)
dt_flow = 0.05
recompute_every = 50
total_steps = 2000

# Capture frames at these steps
frame_steps = list(range(0, 2001, 25))  # every 25 steps = 80 frames
frame_data = []

step = 0
kappas = {}

print("Running Ricci flow and generating frames...")

# Initial curvatures
for (i,j) in edges:
    kappas[(i,j)] = ollivier_curvature(W, i, j)

# Store initial state
frame_data.append({
    'step': 0,
    'weights': {(i,j): float(W[i,j]) for (i,j) in edges}
})

while step < total_steps:
    # Recompute curvatures
    for (i,j) in edges:
        kappas[(i,j)] = ollivier_curvature(W, i, j)

    for sub in range(recompute_every):
        step += 1
        total_before = sum(W[i,j] for (i,j) in edges)

        for (i,j) in edges:
            k = kappas[(i,j)]
            dw = -k * W[i,j] * dt_flow
            W[i,j] += dw
            W[j,i] += dw
            W[i,j] = max(0, W[i,j])
            W[j,i] = max(0, W[j,i])

        total_after = sum(W[i,j] for (i,j) in edges)
        if total_after > 1e-15:
            factor = total_before / total_after
            for (i,j) in edges:
                W[i,j] *= factor
                W[j,i] *= factor

        if step in frame_steps:
            frame_data.append({
                'step': step,
                'weights': {(i,j): float(W[i,j]) for (i,j) in edges}
            })
            if step % 200 == 0:
                bridge_sum = sum(W[i,j] for (i,j) in dead_edges)
                print(f"  Step {step}: bridge weight = {bridge_sum:.6f}")

print(f"  Flow complete. {len(frame_data)} frames captured.")

# ═══════════════════════════════════════════════════════════════════
# Render frames with PyVista
# ═══════════════════════════════════════════════════════════════════

print("Rendering 3D frames...")
pv.global_theme.background = 'white'
pv.global_theme.font.color = 'black'

for frame_idx, frame in enumerate(frame_data):
    step_num = frame['step']
    weights = frame['weights']

    plotter = pv.Plotter(off_screen=True, window_size=(1200, 900))

    # Draw edges as tubes with thickness = weight
    max_w = max(weights.values()) if weights.values() else 1.0
    max_w = max(max_w, 0.01)

    for (i, j) in edges:
        w = weights[(i, j)]
        if w < 1e-8 and step_num > 0:
            continue

        p1 = coords[i]
        p2 = coords[j]

        # Tube radius proportional to weight
        radius = 0.02 + 0.15 * (w / max_w)

        # Color by edge type
        if (i,j) in dead_edges:
            if w < 0.01:
                color = '#ffcccc'  # faded red
                opacity = 0.3
            else:
                color = '#ff2222'
                opacity = 0.9
        elif (i,j) in triangle_edges_set:
            color = '#ff8800'
            opacity = 0.9
        else:
            # Core edges: blue intensity proportional to weight
            intensity = 0.3 + 0.7 * (w / max_w)
            r_val = int(30 * (1 - intensity))
            g_val = int(100 * (1 - intensity) + 80)
            b_val = int(200 * intensity + 55)
            color = f'#{r_val:02x}{g_val:02x}{b_val:02x}'
            opacity = 0.9

        # Create tube
        line = pv.Line(p1, p2)
        tube = line.tube(radius=radius)
        plotter.add_mesh(tube, color=color, opacity=opacity, smooth_shading=True)

    # Draw vertices as spheres
    for v in range(n):
        center = coords[v]
        if v in shed_verts:
            color = '#ff3333'
            radius = 0.25
        elif v in triangle_verts:
            color = '#ff8800'
            radius = 0.22
        else:
            color = '#3377cc'
            radius = 0.20

        sphere = pv.Sphere(radius=radius, center=center)
        plotter.add_mesh(sphere, color=color, smooth_shading=True)

        # Label
        plotter.add_point_labels(
            [center + np.array([0, 0, 0.3])],
            [str(v)],
            font_size=14,
            text_color='black',
            shape=None,
            render_points_as_spheres=False
        )

    # Title and annotations
    bridge_sum = sum(weights.get(e, 0) for e in dead_edges)
    phase = "Initial" if step_num == 0 else \
            "Shear phase" if bridge_sum > 1.0 else \
            "Compression" if bridge_sum > 0.01 else \
            "Surgery complete: 12 + 3"

    plotter.add_text(
        f"Ricci Flow on B₂(167)  —  Step {step_num}\n"
        f"Bridge weight: {bridge_sum:.4f}  |  {phase}",
        position='upper_left', font_size=12, color='black'
    )

    plotter.add_text(
        f"Red: CM defects (shed)  |  Orange: triangle  |  Blue: core",
        position='lower_left', font_size=9, color='gray'
    )

    # Camera
    plotter.camera_position = 'iso'
    plotter.camera.zoom(1.3)

    # Save frame
    fname = f"{outdir}/frame_{frame_idx:04d}.png"
    plotter.screenshot(fname)
    plotter.close()

    if frame_idx % 10 == 0:
        print(f"  Frame {frame_idx}/{len(frame_data)} (step {step_num})")

print(f"\n  {len(frame_data)} frames saved to {outdir}/")

# ═══════════════════════════════════════════════════════════════════
# Also render the final state as a standalone high-res image
# ═══════════════════════════════════════════════════════════════════

print("Rendering final state...")
final_weights = frame_data[-1]['weights']
max_w = max(final_weights.values())

plotter = pv.Plotter(off_screen=True, window_size=(1600, 1200))

for (i, j) in edges:
    w = final_weights[(i, j)]
    if w < 1e-8:
        # Draw ghost edge
        line = pv.Line(coords[i], coords[j])
        tube = line.tube(radius=0.01)
        plotter.add_mesh(tube, color='#ffcccc', opacity=0.15, smooth_shading=True)
        continue

    radius = 0.03 + 0.18 * (w / max_w)
    if (i,j) in triangle_edges_set:
        color = '#ff8800'
    else:
        intensity = w / max_w
        color = [0.1, 0.3 + 0.2*intensity, 0.5 + 0.5*intensity]

    line = pv.Line(coords[i], coords[j])
    tube = line.tube(radius=radius)
    plotter.add_mesh(tube, color=color, opacity=0.95, smooth_shading=True)

for v in range(n):
    center = coords[v]
    if v in shed_verts:
        color, radius = '#ff3333', 0.28
    elif v in triangle_verts:
        color, radius = '#ff8800', 0.24
    else:
        color, radius = '#3377cc', 0.22
    sphere = pv.Sphere(radius=radius, center=center)
    plotter.add_mesh(sphere, color=color, smooth_shading=True)
    plotter.add_point_labels(
        [center + np.array([0, 0, 0.35])],
        [str(v)], font_size=16, text_color='black', shape=None
    )

plotter.add_text(
    "B₂(167) after Ricci Flow Surgery\n"
    "15 → 12 + 1 + 1 + 1  =  Z_A + n_c\n"
    "Core det = 21 = n_c · b  |  Golden eigenvalues preserved",
    position='upper_left', font_size=12, color='black'
)

plotter.camera_position = 'iso'
plotter.camera.zoom(1.2)

final_fname = "/Users/tbids/Projects/New Physics/thesis_final/experiments/sage/ch04_substrate/_out/261_final_surgery.png"
plotter.screenshot(final_fname)
plotter.close()
print(f"  Final state saved: {final_fname}")

elapsed = time.time() - start
print(f"\n  Total elapsed: {elapsed:.1f}s")
print(f"  To make video: ffmpeg -framerate 15 -i {outdir}/frame_%04d.png -c:v libx264 -pix_fmt yuv420p ricci_flow_167.mp4")
