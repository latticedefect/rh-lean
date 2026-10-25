"""Receipt 204: Fano incidence, its Levi graph, and level-167 dimension counts, 2026-09-10."""

from sage.all import *
import json
from pathlib import Path

out = {}

# --- Fano plane PG(2,2) ---
F = designs.ProjectiveGeometryDesign(2, 1, GF(2))
pts = F.ground_set()
lines = [tuple(sorted(b)) for b in F.blocks()]
out['fano_points'] = len(pts)
out['fano_lines'] = len(lines)
out['fano_aut_order'] = int(GL(3, GF(2)).order())

# --- Levi (incidence) graph of the Fano plane ---
L = F.incidence_graph()
out['levi_vertices'] = int(L.order())
out['levi_edges'] = int(L.size())
out['levi_degrees'] = sorted(set(int(d) for d in L.degree()))
out['levi_girth'] = int(L.girth())
out['levi_bipartite'] = bool(L.is_bipartite())
out['levi_aut_order'] = int(L.automorphism_group().order())
out['levi_is_heawood'] = bool(L.is_isomorphic(graphs.HeawoodGraph()))
out['aut_ratio_levi_over_fano'] = int(L.automorphism_group().order()) // int(GL(3, GF(2)).order())

# --- level 167 dimension counts ---
X = Gamma0(167)
out['genus_X0_167'] = int(X.genus())
out['dim_cusp_forms_wt2'] = int(CuspForms(Gamma0(167), 2).dimension())
B = BrandtModule(167)
out['brandt_dimension'] = int(B.dimension())
B2 = B.hecke_matrix(2)
out['brandt_row_sums'] = sorted(set(int(s) for s in B2 * vector([1]*B.dimension())))
cp = B2.charpoly()
out['brandt_charpoly_factors'] = [[str(f), int(m)] for f, m in cp.factor()]
out['brandt_eigen_multiplicities'] = {str(f): int(f.degree()*m) for f, m in cp.factor()}

# --- spectra comparison ---
out['heawood_spectrum'] = [str(x) for x in graphs.HeawoodGraph().adjacency_matrix().charpoly().factor()]

for k, v in out.items():
    print(k, '=', v, flush=True)

Path('_out').mkdir(exist_ok=True)
Path('_out/204_levi_heawood_fano_involution.json').write_text(json.dumps(out, indent=2))
