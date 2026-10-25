"""
31_interactive_600cell.sage — Compute the full 600-cell geometry from E₈
and output an interactive Three.js HTML. All math in Sage.
2026-06-29
"""

from sage.all import *
import json, os, math

out_dir = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out")
os.makedirs(out_dir, exist_ok=True)

phi = float((1 + sqrt(5)) / 2)
RF = RealField(20)

# §1. Elser-Sloane projection of 240 E₈ roots
E8 = RootSystem(['E', 8])
roots = [vector(RF, r) for r in E8.ambient_space().roots()]

R = matrix(RF, [
    [1, phi, 0, -1, phi, 0, 0, 0],
    [phi, 0, 1, phi, 0, -1, 0, 0],
    [0, 1, phi, 0, -1, phi, 0, 0],
    [0, 0, 0, 0, 0, 0, phi**2, 1.0/phi]
])

proj = [R * r for r in roots]
inner_4d = [p for p in proj if round(float(p.norm()**2), 1) == 4.0]
outer_4d = [p for p in proj if round(float(p.norm()**2), 1) == 10.5]

# 3D projection (first 3 coords of 4D)
inner_3d = [[float(p[0]), float(p[1]), float(p[2])] for p in inner_4d]
outer_3d = [[float(p[0]), float(p[1]), float(p[2])] for p in outer_4d]

print(f"Shells: {len(inner_3d)} inner, {len(outer_3d)} outer")

# §2. 600-cell edges: unit inner products = φ/2
inner_unit = []
for p in inner_4d:
    n = float(p.norm())
    if n > 0.001:
        inner_unit.append([float(p[i])/n for i in range(4)])
    else:
        inner_unit.append([0, 0, 0, 0])

edges_600 = []
for i in range(len(inner_unit)):
    for j in range(i+1, len(inner_unit)):
        dot = sum(a*b for a, b in zip(inner_unit[i], inner_unit[j]))
        if abs(dot - phi/2) < 0.015:
            edges_600.append([i, j])

print(f"600-cell edges: {len(edges_600)} (expect 720)")

# §3. 600-cell edge midpoints → find triangular faces
# A face of the 600-cell is a triangle (i,j,k) where all three pairs are edges
adj = {i: set() for i in range(120)}
for i, j in edges_600:
    adj[i].add(j)
    adj[j].add(i)

faces_600 = []
for i in range(120):
    for j in adj[i]:
        if j > i:
            common = adj[i] & adj[j]
            for k in common:
                if k > j:
                    faces_600.append([i, j, k])

print(f"600-cell faces: {len(faces_600)} (expect 1200)")

# §4. Cuboctahedron
cubo = [[1,1,0],[1,-1,0],[-1,1,0],[-1,-1,0],
        [1,0,1],[1,0,-1],[-1,0,1],[-1,0,-1],
        [0,1,1],[0,1,-1],[0,-1,1],[0,-1,-1]]
cubo_edges = [[i,j] for i in range(12) for j in range(i+1,12)
              if sum((cubo[i][k]-cubo[j][k])**2 for k in range(3)) == 2]

# §5. Brandt graph B₂(167)
B2 = BrandtModule(167).hecke_matrix(2)
B2m = matrix(ZZ, B2)
eigs = sorted([float(e) for e in B2m.change_ring(RDF).eigenvalues()])

q = 2
rc = 1/math.sqrt(q)
circle_pts = []
for lam in eigs:
    if abs(lam - 3) > 0.01:
        r = lam / (2*math.sqrt(q))
        if abs(r) <= 1:
            th = math.acos(r)
            circle_pts.append([rc*math.cos(th), rc*math.sin(th), 0])
            circle_pts.append([rc*math.cos(th), -rc*math.sin(th), 0])

brandt_adj = [[int(i), int(j)] for i in range(15) for j in range(i+1, 15) if int(B2m[i,j]) > 0]

# §6. Output Three.js HTML
class SE(json.JSONEncoder):
    def default(self, o):
        try: return float(o)
        except:
            try: return int(o)
            except: return str(o)

data = json.dumps({
    'inner': inner_3d,
    'outer': outer_3d,
    'edges': edges_600,
    'faces': faces_600,
    'cubo': cubo,
    'cuboE': cubo_edges,
    'circle': circle_pts,
    'eigs': eigs,
    'brandt': brandt_adj,
    'rc': rc,
    'rf': rc/phi,
    'shed': [0, 11, 12]
}, cls=SE)

html = f'''<!DOCTYPE html>
<html><head><meta charset="utf-8">
<title>The Mass Gap — E₈ → 600-cell → Cuboctahedron</title>
<style>
*{{margin:0;padding:0}}body{{background:#04040e;overflow:hidden;font-family:system-ui}}
canvas{{display:block}}
#hud{{position:fixed;top:24px;left:24px;z-index:10}}
#hud h1{{font-size:26px;color:#4fc3f7;font-weight:300;letter-spacing:1px}}
#hud p{{font-size:12px;color:#556;margin:4px 0;line-height:1.6}}
#hud .c1{{color:#64b5f6}}#hud .c2{{color:#e57373}}#hud .cg{{color:#ffd54f}}
#bar{{position:fixed;bottom:16px;left:50%;transform:translateX(-50%);z-index:10;
  display:flex;gap:4px;background:rgba(8,8,24,0.9);padding:8px 14px;border-radius:14px;
  border:1px solid rgba(100,180,255,0.1)}}
#bar button{{background:rgba(30,30,60,0.8);color:#789;border:1px solid #223;
  padding:5px 12px;border-radius:8px;cursor:pointer;font:11px monospace;transition:.2s}}
#bar button:hover{{color:#bcd;border-color:#456}}
#bar button.a{{background:rgba(21,101,192,0.6);color:#cde;border-color:#2979ff}}
</style></head><body>
<div id="hud">
<h1>The Mass Gap</h1>
<p>240 E₈ roots → Elser-Sloane projection → <b style="color:#64b5f6">600-cell</b></p>
<p><span class="c1">● Inner shell (120)</span> — the 600-cell, 720 edges, 1200 faces</p>
<p><span class="c2">● Outer shell (120)</span> — ratio φ² = {round(phi**2, 4)}</p>
<p><span class="cg">● Cuboctahedron (12)</span> — Ricci flow IR fixed point</p>
<p style="color:#334;margin-top:8px">drag · scroll · buttons below</p>
</div>
<div id="bar">
<button class="a" id="bS1">Shell 1</button>
<button class="a" id="bE">Edges</button>
<button id="bF">Faces</button>
<button class="a" id="bS2">Shell 2</button>
<button id="bC">Cubo</button>
<button id="bB">Bloom</button>
</div>
<script src="https://cdnjs.cloudflare.com/ajax/libs/three.js/r128/three.min.js"></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.128.0/examples/js/controls/OrbitControls.js"></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.128.0/examples/js/postprocessing/EffectComposer.js"></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.128.0/examples/js/postprocessing/RenderPass.js"></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.128.0/examples/js/postprocessing/UnrealBloomPass.js"></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.128.0/examples/js/shaders/LuminosityHighPassShader.js"></script>
<script src="https://cdn.jsdelivr.net/npm/three@0.128.0/examples/js/shaders/CopyShader.js"></script>
<script>
const D={data};

const W=innerWidth, H=innerHeight;
const scene=new THREE.Scene();
const cam=new THREE.PerspectiveCamera(50,W/H,0.1,200);
cam.position.set(5,3.5,6);
const ren=new THREE.WebGLRenderer({{antialias:true}});
ren.setSize(W,H);ren.setPixelRatio(Math.min(devicePixelRatio,2));
ren.toneMapping=THREE.ACESFilmicToneMapping;ren.toneMappingExposure=1.0;
document.body.appendChild(ren.domElement);

const ctl=new THREE.OrbitControls(cam,ren.domElement);
ctl.enableDamping=true;ctl.dampingFactor=0.04;ctl.autoRotate=true;ctl.autoRotateSpeed=0.35;

const comp=new THREE.EffectComposer(ren);
comp.addPass(new THREE.RenderPass(scene,cam));
const blm=new THREE.UnrealBloomPass(new THREE.Vector2(W,H),0.4,0.3,0.9);
comp.addPass(blm);
let useBloom=false;

// Stars
const sg=new THREE.BufferGeometry(),sp=new Float32Array(6000);
for(let i=0;i<6000;i++)sp[i]=(Math.random()-0.5)*120;
sg.setAttribute("position",new THREE.BufferAttribute(sp,3));
scene.add(new THREE.Points(sg,new THREE.PointsMaterial({{color:0x223344,size:0.04}})));

// Shell 1 vertices
const s1=new THREE.Group();
D.inner.forEach(p=>{{
  const m=new THREE.Mesh(new THREE.SphereGeometry(0.055,10,10),
    new THREE.MeshStandardMaterial({{color:0x2196f3,emissive:0x0d47a1,emissiveIntensity:0.5,metalness:0.4,roughness:0.4}}));
  m.position.set(...p);s1.add(m);
}});scene.add(s1);

// 600-cell edges
const eg=new THREE.Group();
const eM=new THREE.LineBasicMaterial({{color:0x1976d2,transparent:true,opacity:0.12}});
D.edges.forEach(([i,j])=>{{
  const g=new THREE.BufferGeometry().setFromPoints([
    new THREE.Vector3(...D.inner[i]),new THREE.Vector3(...D.inner[j])]);
  eg.add(new THREE.Line(g,eM));
}});scene.add(eg);

// 600-cell faces
const fg=new THREE.Group();
const fM=new THREE.MeshBasicMaterial({{color:0x1565c0,transparent:true,opacity:0.03,side:THREE.DoubleSide}});
D.faces.forEach(([i,j,k])=>{{
  const g=new THREE.BufferGeometry();
  const v=new Float32Array([...D.inner[i],...D.inner[j],...D.inner[k]]);
  g.setAttribute("position",new THREE.BufferAttribute(v,3));
  g.computeVertexNormals();
  fg.add(new THREE.Mesh(g,fM));
}});fg.visible=false;scene.add(fg);

// Shell 2
const s2=new THREE.Group();
D.out.forEach(p=>{{
  const m=new THREE.Mesh(new THREE.SphereGeometry(0.035,8,8),
    new THREE.MeshStandardMaterial({{color:0xf44336,emissive:0xc62828,emissiveIntensity:0.3,transparent:true,opacity:0.35}}));
  m.position.set(...p);s2.add(m);
}});scene.add(s2);

// Cuboctahedron
const cg=new THREE.Group();
D.cubo.forEach(p=>{{
  const m=new THREE.Mesh(new THREE.SphereGeometry(0.1,14,14),
    new THREE.MeshStandardMaterial({{color:0xffd54f,emissive:0xff8f00,emissiveIntensity:0.7,metalness:0.6,roughness:0.2}}));
  m.position.set(...p);cg.add(m);
}});
const cM=new THREE.LineBasicMaterial({{color:0xffb300,transparent:true,opacity:0.5}});
D.cuboE.forEach(([i,j])=>{{
  const g=new THREE.BufferGeometry().setFromPoints([
    new THREE.Vector3(...D.cubo[i]),new THREE.Vector3(...D.cubo[j])]);
  cg.add(new THREE.Line(g,cM));
}});cg.visible=false;scene.add(cg);

// Lighting
scene.add(new THREE.AmbientLight(0x0a0a2e,1));
const d1=new THREE.DirectionalLight(0x4fc3f7,0.6);d1.position.set(5,8,5);scene.add(d1);
const d2=new THREE.DirectionalLight(0xef5350,0.3);d2.position.set(-5,-3,5);scene.add(d2);
scene.add(new THREE.PointLight(0x2196f3,0.2,15));

// Toggle
const vis={{s1:true,eg:true,fg:false,s2:true,cg:false}};
function T(k,g,btn){{vis[k]=!vis[k];g.visible=vis[k];btn.classList.toggle('a',vis[k])}}
document.getElementById('bS1').onclick=function(){{T('s1',s1,this)}};
document.getElementById('bE').onclick=function(){{T('eg',eg,this)}};
document.getElementById('bF').onclick=function(){{T('fg',fg,this)}};
document.getElementById('bS2').onclick=function(){{T('s2',s2,this)}};
document.getElementById('bC').onclick=function(){{T('cg',cg,this)}};
document.getElementById('bB').onclick=function(){{useBloom=!useBloom;blm.strength=useBloom?1.8:0.4;this.classList.toggle('a',useBloom)}};

window.addEventListener("resize",()=>{{cam.aspect=innerWidth/innerHeight;cam.updateProjectionMatrix();ren.setSize(innerWidth,innerHeight);comp.setSize(innerWidth,innerHeight)}});
(function a(){{requestAnimationFrame(a);ctl.update();if(useBloom)comp.render();else ren.render(scene,cam)}})();
</script></body></html>'''

with open(os.path.join(out_dir, "mass_gap_geometry.html"), "w") as f:
    f.write(html)
print(f"Written: mass_gap_geometry.html")
print(f"  600-cell: {len(inner_3d)} vertices, {len(edges_600)} edges, {len(faces_600)} faces")
print(f"  Cuboctahedron: 12 vertices, {len(cubo_edges)} edges")
