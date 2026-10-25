"""
25_explore_saved_data.sage
EXPLORATION (post-processing only) of the saved raw cells in _out/raw_hecke/.
Manipulate the data several ways and see what it says -- no recompute.

Per (p,q) derived from saved spectrum / walks / per-edge kappa:
  - Eisenstein lambda_max (= q+1?), 2nd eigenvalue lambda_2, spectral gap, Ramanujan 2 sqrt(q)
  - normalized gap g = 1 - lambda_2/(q+1)  vs  mean Ollivier curvature <kappa>   (curvature<->gap)
  - Seeley-DeWitt at THIS q: N_B2(q)=sig2-q*dim, N_B4(q)=sig4-3q*sig2+q^2*dim,
                              N_B6(q)=sig6-5q*sig4+6q^2*sig2-q^3*dim
  - golden pair present? (eigenvalue ~ 0.618 = 1/phi)
  - Krein (n+, n-)
Then auto-surface: curvature<->gap relationship, where N_B{2n} hit framework constants,
the golden-pair map across the (level, force) grid.
2026-06-29.
"""
import json, os, glob

RAW = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_out", "raw_hecke")
FRAMEWORK = [23, 47, 67, 107, 167, 197, 263, 349]
FC = {2:'q',3:'n_c',4:'sig1',5:'S',6:'Z_B',7:'b',8:'rkE8',9:'n_c^2',10:'T4',11:'b0',12:'Z_A',
      13:'N+',14:'dimG2',15:'H167',16:'2rk',17:'H197',18:'hE7',20:'N_B2',23:'H263',24:'Leech',
      27:'n_c^3',28:'SO8',29:'H349',34:'sig3',38:'N_B4',48:'F4',56:'E7f',137:'alpha',144:'cavity'}
def fc(v):
    v=int(round(v)); return FC.get(v,'')

def load(p,q):
    with open(os.path.join(RAW,"p%d_q%d.json"%(p,q))) as f: return json.load(f)

def cells_for(p):
    out={}
    for fn in glob.glob(os.path.join(RAW,"p%d_q*.json"%p)):
        c=json.load(open(fn)); out[c['q']]=c
    return out

OUT=[]
def w(s=""):OUT.append(s)

allrows=[]
for p in FRAMEWORK:
    cs=cells_for(p)
    w("="*100)
    w("p=%d  dim=H(%d)=%d"%(p,p,cs[2]['dim']))
    w("  %4s %4s | %7s %7s %7s %7s | %8s %8s | %5s %5s %6s | %s"%(
        "q","reg","lam_max","lam_2","gap","2sqrtq","<kappa>","normgap","NB2","NB4","NB6","golden/Krein"))
    for q in sorted(cs):
        c=cs[q]; n=c['dim']; ev=sorted(c['eigenvalues'],reverse=True)
        lmax=ev[0]; l2=ev[1] if n>1 else 0.0; gap=lmax-l2; ram=2*(q**0.5)
        kap=[e[5] for e in c['edges']]; mk=(sum(kap)/len(kap)) if kap else 0.0
        ngap=1-l2/(q+1)
        s=c['walk_counts_sigma_k']; s2,s4,s6=s[1],s[3],s[5]
        NB2=s2-q*n; NB4=s4-3*q*s2+q*q*n; NB6=s6-5*q*s4+6*q*q*s2-q**3*n
        gold=any(abs(e-0.6180339887)<1e-4 for e in ev)
        npos=sum(1 for e in ev if e>1e-6); nneg=sum(1 for e in ev if e<-1e-6)
        tag=("GOLD " if gold else "")+("(%d,%d)"%(npos,nneg))
        w("  %4d %4d | %7.3f %7.3f %7.3f %7.3f | %8.4f %8.4f | %5d%-3s %5d%-3s | %s"%(
            q,q+1,lmax,l2,gap,ram,mk,ngap,NB2,('*'+fc(NB2))[:3],NB4,('*'+fc(NB4))[:3],tag))
        allrows.append((p,q,n,lmax,l2,gap,ram,mk,ngap,NB2,NB4,NB6,gold,npos,nneg))
    w("")

# ---- auto-surfaced patterns ----
w("="*100)
w("PATTERNS THE DATA SHOWS")
w("="*100)

# (1) curvature <-> normalized gap: correlation across all 281 cells
import statistics
mk=[r[7] for r in allrows]; ng=[r[8] for r in allrows]
mean_mk=sum(mk)/len(mk); mean_ng=sum(ng)/len(ng)
cov=sum((a-mean_mk)*(b-mean_ng) for a,b in zip(mk,ng))/len(mk)
sd_mk=statistics.pstdev(mk); sd_ng=statistics.pstdev(ng)
corr=cov/(sd_mk*sd_ng) if sd_mk*sd_ng>0 else float('nan')
w("(1) <kappa> vs normalized spectral gap (1 - lam_2/(q+1)), over all %d cells:"%len(allrows))
w("    Pearson r = %.4f   (Ollivier-Ricci <-> spectral gap, the discrete Lichnerowicz link)"%corr)
ratios=[r[7]/r[8] for r in allrows if r[8]>0.01]
w("    median <kappa>/normgap = %.4f   (if ~1, curvature = gap)"%statistics.median(ratios))

# (2) where Eisenstein lam_max deviates from q+1 (should be exact = Ward)
dev=[(r[0],r[1],r[3]-(r[1])) for r in allrows if abs(r[3]-r[1])>1e-4]
w("")
w("(2) Eisenstein lam_max = q+1 (Ward identity) holds exactly except: %s"%(dev[:10] if dev else "NONE (exact at all 281 cells)"))

# (3) golden-pair map: which (p,q) carry {1/phi,-phi}
w("")
w("(3) golden pair {1/phi,-phi} present at (p,q):")
for p in FRAMEWORK:
    gs=sorted(q for (pp,q,*_rest,g,_np,_nn) in allrows if pp==p and g)
    w("    p=%d: q=%s"%(p,gs))

# (4) Seeley-DeWitt N_B2(q) hitting framework constants across the grid
w("")
w("(4) N_B2(q) (the q-EH coefficient) = framework constant, by (p,q):")
for p in FRAMEWORK:
    hits=[(q,int(round(NB2)),fc(NB2)) for (pp,q,n,lm,l2,gp,rm,mkk,ngg,NB2,NB4,NB6,g,_np,_nn) in allrows if pp==p and fc(NB2)]
    if hits: w("    p=%d: %s"%(p,hits))

text="\n".join(OUT)
outpath=os.path.join(os.path.dirname(os.path.abspath(__file__)),"_out","25_explore_saved_data.txt")
open(outpath,"w").write(text+"\n")
print(text)
print("\nSaved to %s"%outpath)
