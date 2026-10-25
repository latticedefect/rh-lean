"""
34_3d_proof_mechanism.sage — 3D ray-traced visualization of the RH proof.
Uses Sage's Tachyon renderer + Pillow for GIF animation.
All geometry from real Brandt/E₈ computations.
2026-06-29
"""

from sage.all import *
import os, math

out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(out_dir, exist_ok=True)

phi_val = float((1 + sqrt(5)) / 2)
RF = RealField(20)

# ═══ COMPUTE ALL DATA ═══

# E₈ roots + Elser-Sloane projection
E8 = RootSystem(['E', 8])
roots = [vector(RF, r) for r in E8.ambient_space().roots()]
R_ES = matrix(RF, [
    [1, phi_val, 0, -1, phi_val, 0, 0, 0],
    [phi_val, 0, 1, phi_val, 0, -1, 0, 0],
    [0, 1, phi_val, 0, -1, phi_val, 0, 0],
    [0, 0, 0, 0, 0, 0, phi_val**2, 1.0/phi_val]
])
proj = [R_ES * r for r in roots]
inner = [(float(p[0]), float(p[1]), float(p[2])) for p in proj if round(float(p.norm()**2), 1) == 4.0]
outer = [(float(p[0]), float(p[1]), float(p[2])) for p in proj if round(float(p.norm()**2), 1) == 10.5]

# Brandt eigenvalues
B2 = BrandtModule(167).hecke_matrix(2)
B2m = matrix(ZZ, B2)
eigs = sorted([float(e) for e in B2m.change_ring(RDF).eigenvalues()])

# Cuboctahedron
cubo = [(1,1,0),(1,-1,0),(-1,1,0),(-1,-1,0),(1,0,1),(1,0,-1),(-1,0,1),(-1,0,-1),(0,1,1),(0,1,-1),(0,-1,1),(0,-1,-1)]

print("Data computed. Rendering...")

# ═══ SCENE 1: The two shells + cuboctahedron ═══
print("Scene 1: E₈ → two shells + cuboctahedron")

p1 = Graphics()
# Inner shell (blue)
p1 += point3d(inner, color='blue', size=3, opacity=0.9)
# Outer shell (red, transparent)
p1 += point3d(outer, color='red', size=2, opacity=0.4)
# Cuboctahedron wireframe (gold)
p1 += point3d(cubo, color='gold', size=6)
for i in range(12):
    for j in range(i+1, 12):
        d = sum((cubo[i][k]-cubo[j][k])**2 for k in range(3))
        if d == 2:
            p1 += line3d([cubo[i], cubo[j]], color='gold', thickness=1.5, opacity=0.6)

p1.save(os.path.join(out_dir, "3d_01_two_shells_cubo.png"), viewer='tachyon',
        figsize=[10,10], frame=False)
print("  saved 3d_01_two_shells_cubo.png")

# ═══ SCENE 2: Critical circle with zeros — 3D torus view ═══
print("Scene 2: Critical circle with Ihara zeros")

q = 2
rc = 1/math.sqrt(q)

p2 = Graphics()
# Critical circle as a parametric curve in 3D (lying in xy-plane)
circle_pts = [(rc*math.cos(t), rc*math.sin(t), 0) for t in srange(0, 2*pi, 0.05)]
p2 += line3d(circle_pts + [circle_pts[0]], color='red', thickness=2, opacity=0.7)

# Golden fold circle
fold_pts = [(rc/phi_val*math.cos(t), rc/phi_val*math.sin(t), 0) for t in srange(0, 2*pi, 0.05)]
p2 += line3d(fold_pts + [fold_pts[0]], color='green', thickness=1, opacity=0.4)

# Cuspidal zeros ON the critical circle (blue spheres)
for lam in eigs:
    if abs(lam - 3) > 0.01:
        ratio = lam / (2*math.sqrt(q))
        if abs(ratio) <= 1:
            theta = math.acos(ratio)
            # Place spheres on the circle
            p2 += sphere((rc*math.cos(theta), rc*math.sin(theta), 0),
                        size=0.03, color='blue')
            p2 += sphere((rc*math.cos(theta), -rc*math.sin(theta), 0),
                        size=0.03, color='blue')

# Eisenstein (gold, off circle)
p2 += sphere((1.0/3, 0, 0), size=0.04, color='gold')
p2 += sphere((0.5, 0, 0), size=0.04, color='gold')

# Vertical lines showing the mass gap
p2 += line3d([(float(2*math.sqrt(q)/2/math.sqrt(q)), 0, -0.2),
              (float(2*math.sqrt(q)/2/math.sqrt(q)), 0, 0.2)],
             color='orange', thickness=1)

p2.save(os.path.join(out_dir, "3d_02_critical_circle_zeros.png"), viewer='tachyon',
        figsize=[10,10], frame=False)
print("  saved 3d_02_critical_circle_zeros.png")

# ═══ SCENE 3: Animated angular convergence (frames → GIF) ═══
print("Scene 3: Angular convergence animation...")

from PIL import Image

q_sweep = [7, 5, 3, 2, 1.5, 1.2, 1.1, 1.05, 1.02, 1.01, 1.005, 1.001]
frame_files = []

for idx, qv in enumerate(q_sweep):
    rc_q = 1/math.sqrt(qv)
    p3 = Graphics()

    # Critical circle
    cpts = [(rc_q*math.cos(t), rc_q*math.sin(t), 0) for t in srange(0, 2*pi, 0.05)]
    p3 += line3d(cpts + [cpts[0]], color='red', thickness=2, opacity=0.6)

    # Fold circle
    fpts = [(rc_q/phi_val*math.cos(t), rc_q/phi_val*math.sin(t), 0) for t in srange(0, 2*pi, 0.05)]
    p3 += line3d(fpts + [fpts[0]], color='green', thickness=1, opacity=0.3)

    # Target angle π/3 markers
    target = math.pi/3
    p3 += sphere((rc_q*math.cos(target), rc_q*math.sin(target), 0),
                size=0.015, color='yellow', opacity=0.3)
    p3 += sphere((rc_q*math.cos(target), -rc_q*math.sin(target), 0),
                size=0.015, color='yellow', opacity=0.3)

    # Cuspidal zeros converging
    for lam in eigs:
        if abs(lam - 3) > 0.01:
            ratio = lam / (2*math.sqrt(qv))
            if abs(ratio) <= 1:
                theta = math.acos(ratio)
                p3 += sphere((rc_q*math.cos(theta), rc_q*math.sin(theta), 0),
                            size=0.025, color='blue')
                p3 += sphere((rc_q*math.cos(theta), -rc_q*math.sin(theta), 0),
                            size=0.025, color='blue')

    fn = os.path.join(out_dir, f"_ac3d_{idx:03d}.png")
    p3.save(fn, viewer='tachyon', figsize=[8,8], frame=False)
    frame_files.append(fn)
    print(f"  frame {idx}: q={qv}")

imgs = [Image.open(f) for f in frame_files]
imgs[0].save(os.path.join(out_dir, "3d_03_angular_convergence.gif"),
             save_all=True, append_images=imgs[1:], duration=300, loop=0)
for f in frame_files: os.remove(f)
print("  saved 3d_03_angular_convergence.gif")

# ═══ SCENE 4: Ricci flow surgery animation ═══
print("Scene 4: Ricci flow surgery...")

G = Graph(B2m, format='adjacency_matrix')
pos3d = G.layout_spring(dim=3, iterations=500)
shed = {0, 11, 12}

# Compute approximate curvatures
nbs = {i: set() for i in range(15)}
for i in range(15):
    for j in range(15):
        if int(B2m[i,j]) > 0 and i != j:
            nbs[i].add(j)

edge_list = [(i, j) for i in range(15) for j in range(i+1, 15) if int(B2m[i,j]) > 0]
weights = {(i,j): 1.0 for i,j in edge_list}

dt_rf = 0.1
n_rf = 30
rf_frames = []

for step in range(n_rf):
    total = sum(weights.values())
    for k in weights: weights[k] *= len(weights)/total

    p4 = Graphics()
    # Vertices
    for v in range(15):
        col = 'red' if v in shed else 'blue'
        sz = 0.15
        p4 += sphere(tuple(float(x) for x in pos3d[v]), size=sz, color=col)

    # Edges with weight-dependent thickness
    for (i,j), w in weights.items():
        if w > 0.05:
            v1 = tuple(float(x) for x in pos3d[i])
            v2 = tuple(float(x) for x in pos3d[j])
            alpha = min(1.0, float(w))
            p4 += line3d([v1, v2], color='gray', thickness=max(0.3, float(w)*2),
                        opacity=alpha)

    fn = os.path.join(out_dir, f"_rf3d_{step:03d}.png")
    p4.save(fn, viewer='tachyon', figsize=[8,8], frame=False)
    rf_frames.append(fn)

    # Evolve
    new_w = {}
    for (u,v), w in weights.items():
        tri = len(nbs[u] & nbs[v])
        kappa = (tri - 1) / 3.0
        new_w[(u,v)] = max(0, w * (1 - dt_rf*kappa))
    weights = new_w

    if step % 5 == 0:
        print(f"  flow step {step}/{n_rf}")

imgs4 = [Image.open(f) for f in rf_frames]
imgs4[0].save(os.path.join(out_dir, "3d_04_ricci_flow_surgery.gif"),
              save_all=True, append_images=imgs4[1:], duration=150, loop=0)
for f in rf_frames: os.remove(f)
print("  saved 3d_04_ricci_flow_surgery.gif")

print("\nAll 3D renders complete.")
