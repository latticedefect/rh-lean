"""
VISUALIZATION 260: B₂(167) Ricci flow — real graph with real weights
====================================================================
Uses the actual edge weights from the converged Ollivier-Ricci flow
(receipt 259) to draw the graph at multiple flow stages, showing
the four edges dying and the 12-vertex core emerging.

Outputs PNG frames at key flow moments.

Tom Blackburn, 2026-06-22
"""
from sage.all import *
import time

start = time.time()

B = BrandtModule(167).hecke_matrix(2)
n = B.nrows()

# Build the graph with spring layout
G = Graph(n)
edge_data = {}
for i in range(n):
    for j in range(i+1, n):
        if B[i,j] > 0 or B[j,i] > 0:
            G.add_edge(i, j)
            edge_data[(i,j)] = {'brandt': int(B[i,j] + B[j,i])}

# Fixed layout — use spring but pin it
pos = G.layout_spring(iterations=500)

# Vertex colors by role
vertex_colors = {}
shed_verts = {0, 11, 12}
golden_verts = set()  # we'll identify from eigenvectors
cm_verts = {0: 'j=1728', 11: 'j=0', 12: 'self-2'}
triangle_verts = {7, 8, 13}

v_colors = []
v_sizes = []
for v in range(n):
    if v in shed_verts:
        v_colors.append('red')
        v_sizes.append(400)
    elif v in triangle_verts:
        v_colors.append('orange')
        v_sizes.append(350)
    else:
        v_colors.append('steelblue')
        v_sizes.append(300)

# Edge classification
dead_edges = {(0,1), (2,11), (7,8), (9,12)}
triangle_edges = {(7,8), (7,13), (8,13)}

# Distance cache and curvature function
dist_cache = {}
for i in range(n):
    for j in range(n):
        dist_cache[(i,j)] = G.distance(i,j) if i != j else 0

def ollivier_curvature(W_mat, i, j):
    nn = W_mat.nrows()
    d_ij = dist_cache.get((i,j), 1)
    if d_ij == 0: return 0.0
    deg_i = sum(W_mat[i,k] for k in range(nn))
    deg_j = sum(W_mat[j,k] for k in range(nn))
    if deg_i < 1e-15 or deg_j < 1e-15: return 0.0
    mu_i = [float(W_mat[i,k]) / float(deg_i) for k in range(nn)]
    mu_j = [float(W_mat[j,k]) / float(deg_j) for k in range(nn)]
    p = MixedIntegerLinearProgram(maximization=False, solver='GLPK')
    f = p.new_variable(real=True, nonnegative=True)
    p.set_objective(sum(f[a,b] * dist_cache[(a,b)] for a in range(nn) for b in range(nn)))
    for a in range(nn):
        p.add_constraint(sum(f[a,b] for b in range(nn)) == mu_i[a])
    for b in range(nn):
        p.add_constraint(sum(f[a,b] for a in range(nn)) == mu_j[b])
    try:
        p.solve()
        return 1.0 - p.get_objective_value() / d_ij
    except: return 0.0

# Run the flow and capture snapshots
W = Matrix(RDF, B)
dt = 0.05
edges_list = list(G.edges(labels=False))
recompute_every = 50

snapshots = []
snapshot_steps = [0, 50, 100, 200, 500, 1000, 2000]
step = 0

# Initial snapshot
snapshots.append({
    'step': 0,
    'weights': {(i,j): float(W[i,j]) for (i,j) in edges_list}
})

while step < 2000:
    kappas = {}
    for (i,j) in edges_list:
        kappas[(i,j)] = ollivier_curvature(W, i, j)

    for sub in range(recompute_every):
        step += 1
        total_before = sum(W[i,j] for (i,j) in edges_list)
        for (i,j) in edges_list:
            k = kappas[(i,j)]
            dw = -k * W[i,j] * dt
            W[i,j] += dw; W[j,i] += dw
            if W[i,j] < 0: W[i,j] = 0; W[j,i] = 0
        total_after = sum(W[i,j] for (i,j) in edges_list)
        if total_after > 1e-15:
            factor = total_before / total_after
            for (i,j) in edges_list:
                W[i,j] *= factor; W[j,i] *= factor

    if step in snapshot_steps:
        snapshots.append({
            'step': step,
            'weights': {(i,j): float(W[i,j]) for (i,j) in edges_list}
        })

# Generate plots
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.patches as mpatches
import networkx as nx

outdir = "/Users/tbids/Projects/New Physics/thesis_final/experiments/sage/ch04_substrate/_out"
import os
os.makedirs(outdir, exist_ok=True)

# Convert sage pos to networkx format
nx_pos = {v: (float(pos[v][0]), float(pos[v][1])) for v in pos}

for snap in snapshots:
    step_num = snap['step']
    weights = snap['weights']

    fig, ax = plt.subplots(1, 1, figsize=(10, 8))

    # Build networkx graph
    nxG = nx.Graph()
    for v in range(n):
        nxG.add_node(v)

    edge_widths = []
    edge_colors_list = []
    edge_alphas = []
    edges_to_draw = []

    max_w = max(weights.values()) if weights.values() else 1
    for (i,j) in edges_list:
        w = weights[(i,j)]
        if w < 1e-8 and step_num > 0:
            continue  # don't draw dead edges after step 0

        nxG.add_edge(i, j)
        edges_to_draw.append((i,j))

        # Width proportional to weight
        width = max(0.3, 6.0 * w / max_w)
        edge_widths.append(width)

        # Color by type
        if (i,j) in dead_edges:
            if w < 0.01:
                edge_colors_list.append('#ff000030')  # faded red
                edge_alphas.append(0.2)
            else:
                edge_colors_list.append('red')
                edge_alphas.append(0.9)
        elif (i,j) in triangle_edges:
            edge_colors_list.append('orange')
            edge_alphas.append(0.9)
        else:
            edge_colors_list.append('steelblue')
            edge_alphas.append(0.9)

    # Draw
    nx.draw_networkx_edges(nxG, nx_pos, edgelist=edges_to_draw,
                           width=edge_widths, edge_color=edge_colors_list,
                           alpha=0.8, ax=ax)

    # Node colors
    node_colors = []
    for v in range(n):
        if v in shed_verts:
            node_colors.append('#ff4444')
        elif v in triangle_verts:
            node_colors.append('#ff8800')
        else:
            node_colors.append('#4488cc')

    nx.draw_networkx_nodes(nxG, nx_pos, node_color=node_colors,
                           node_size=[v_sizes[v] for v in range(n)],
                           edgecolors='black', linewidths=1.5, ax=ax)

    nx.draw_networkx_labels(nxG, nx_pos, font_size=9, font_weight='bold',
                            font_color='white', ax=ax)

    # Annotations
    bridge_sum = sum(weights.get(e, 0) for e in dead_edges)
    core_sum = sum(weights.get(e, 0) for e in edges_list if e not in dead_edges)

    title = f"Ricci Flow on B₂(167) — Step {step_num}"
    if step_num == 0:
        title += " (Initial)"
    elif bridge_sum < 0.001:
        title += " (Surgery complete: 12+3)"

    ax.set_title(title, fontsize=14, fontweight='bold')

    # Legend
    legend_elements = [
        mpatches.Patch(facecolor='#4488cc', edgecolor='black', label=f'Core vertices (12)'),
        mpatches.Patch(facecolor='#ff4444', edgecolor='black', label=f'Shed: {{0,11,12}} (CM defects)'),
        mpatches.Patch(facecolor='#ff8800', edgecolor='black', label=f'Triangle {{7,8,13}}'),
    ]
    ax.legend(handles=legend_elements, loc='lower left', fontsize=9)

    # Stats box
    stats = f"Bridge weight: {bridge_sum:.4f}\nCore weight: {core_sum:.2f}\nTotal: {bridge_sum+core_sum:.2f}"
    ax.text(0.02, 0.98, stats, transform=ax.transAxes, fontsize=9,
            verticalalignment='top', fontfamily='monospace',
            bbox=dict(boxstyle='round', facecolor='wheat', alpha=0.8))

    ax.set_xlim(ax.get_xlim()[0]-0.3, ax.get_xlim()[1]+0.3)
    ax.set_ylim(ax.get_ylim()[0]-0.3, ax.get_ylim()[1]+0.3)
    ax.axis('off')

    fname = f"{outdir}/260_ricci_flow_step_{step_num:04d}.png"
    fig.savefig(fname, dpi=150, bbox_inches='tight', facecolor='white')
    plt.close(fig)
    print(f"  Saved: {fname}")

# Combined figure
fig, axes = plt.subplots(2, 3, figsize=(18, 12))
plot_steps = [0, 50, 200, 500, 1000, 2000]

for idx, step_num in enumerate(plot_steps):
    ax = axes[idx // 3][idx % 3]
    snap = [s for s in snapshots if s['step'] == step_num][0]
    weights = snap['weights']

    nxG = nx.Graph()
    for v in range(n): nxG.add_node(v)

    edges_to_draw = []
    edge_widths = []
    edge_colors_list = []
    max_w = max(weights.values()) if weights.values() else 1

    for (i,j) in edges_list:
        w = weights[(i,j)]
        nxG.add_edge(i, j)
        edges_to_draw.append((i,j))
        width = max(0.3, 5.0 * w / max_w)
        edge_widths.append(width)
        if (i,j) in dead_edges:
            edge_colors_list.append('red' if w > 0.01 else '#ff000020')
        elif (i,j) in triangle_edges:
            edge_colors_list.append('orange')
        else:
            edge_colors_list.append('steelblue')

    nx.draw_networkx_edges(nxG, nx_pos, edgelist=edges_to_draw,
                           width=edge_widths, edge_color=edge_colors_list,
                           alpha=0.8, ax=ax)
    nx.draw_networkx_nodes(nxG, nx_pos, node_color=node_colors,
                           node_size=200, edgecolors='black', linewidths=1, ax=ax)
    nx.draw_networkx_labels(nxG, nx_pos, font_size=7, font_weight='bold',
                            font_color='white', ax=ax)

    bridge_sum = sum(weights.get(e, 0) for e in dead_edges)
    ax.set_title(f"Step {step_num} (bridge={bridge_sum:.3f})", fontsize=11)
    ax.axis('off')

fig.suptitle("Fuller Jitterbug on B₂(167): Ricci Flow Surgery", fontsize=16, fontweight='bold')
fig.tight_layout()
fname = f"{outdir}/260_ricci_flow_combined.png"
fig.savefig(fname, dpi=150, bbox_inches='tight', facecolor='white')
plt.close(fig)
print(f"  Saved: {fname}")

elapsed = time.time() - start
print(f"\n  Total elapsed: {elapsed:.1f}s")
print(f"  Images in: {outdir}/260_*.png")
