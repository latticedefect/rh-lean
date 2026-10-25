import re
L='/Users/tomblackburn/Developer/new-physics/openai-math/lean/'
D=L+'OAI/NumberTheory/DirichletL/'
DECL=r'^(theorem|lemma|def|end|include|noncomputable|namespace|section|variable|open|@\[|/--|private|local|omit)'
def header(path):
    T=open(D+path+'.lean').read().split('\n')
    i=next(k for k,l in enumerate(T) if l.startswith('namespace SevenEighths.'))
    ns=T[i].split()[1]
    out=[]; j=i+1
    while j<len(T) and not re.match(r'^(theorem|lemma|def|include|@\[|/--|private|noncomputable def)',T[j]):
        out.append(T[j]); j+=1
    return ns,'\n'.join(l for l in out if l.strip())
def grab(path,name):
    T=open(D+path+'.lean').read().split('\n')
    t=next(k for k,l in enumerate(T) if re.match(r'^(theorem|lemma) '+re.escape(name)+r'(\s|$)',l))
    s=t-1 if T[t-1].startswith('include') else t
    j=t+1
    while j<len(T) and not re.match(DECL,T[j]): j+=1
    return '\n'.join(T[s:j]).rstrip()+'\n'
G=[('Detector/HighRowsSelectedTerms',['sourceRowTerm_selected_base']),
   ('Detector/HighRowsSelectedBound',['rowBaseFinite_selected_bound','rowClosedMarked_selected_bound']),
   ('Detector/HighRowsSelectedRamified',['ramifiedSelected_bound']),
   ('Detector/HighRowsSelectedError',['unramifiedMarked_selected_error']),
   ('Detector/HighRowsSelectedUnramified',['unramifiedSelected_error_bound','unramifiedSelected_bound']),
   ('Detector/HighRowsSelectedActual',['actualUnramifiedSelected_bound']),
   ('PrimeRows/SelectedBounds',['continuedCompensatedLocal_ramified_bound','continuedCompensatedLocal_unramified_bound','continuedCompensatedLocal_bound']),
   ('PrimeRows/SlotSums',['continued_selected_slot_bound']),
   ('PrimeRows/TupleSums',['continued_selected_tuple_bound'])]
names=[n for _,ns in G for n in ns]
rx=re.compile(r"(?<![\w'.])("+'|'.join(sorted(names,key=len,reverse=True))+r")(?![\w'])")

EU=['first_region_R_half','ramifiedClosed_first_region_bound','unramifiedClosed_first_region_bound']
def rep(b,o,n,cnt=None):
    assert o in b,(o[:60])
    if cnt is not None: assert b.count(o)==cnt,(o[:60],b.count(o))
    return b.replace(o,n)
def fix(path,b):
    b=re.sub(r"(?<![\w'.])("+'|'.join(EU)+r")(?![\w'])",r'\1_line',b)
    # the ramified factors: on Re x ≥ ½ the row-term exponent is ≤ −Re x + ½ (OpenAI: −Re x + max(1 − Re w, 0))
    if path in ('Detector/HighRowsSelectedTerms','Detector/HighRowsSelectedBound','Detector/HighRowsSelectedRamified','PrimeRows/SelectedBounds'):
        b=b.replace('max (1-w.re) 0','(1/2:ℝ)')
        b=b.replace('have hb0 : (0:ℝ)≤(1/2:ℝ) := le_max_right _ _','have hb0 : (0:ℝ)≤(1/2:ℝ) := by norm_num')
        b=b.replace('have hb1 : 1-w.re≤(1/2:ℝ) := le_max_left _ _','have hb1 : 1-w.re≤(1/2:ℝ) := by linarith')
        b=b.replace('have hB0 : 0≤B := le_max_right _ _','have hB0 : 0≤B := by norm_num [B]')
    # the unramified factor: OpenAI's first-region bound with a margin μ (1 + μ ≤ Re x + Re w)
    MU='(μ : ℝ) (hμ : 0<μ) (hxw : 1+μ≤x.re+w.re)'
    if path=='Detector/HighRowsSelectedUnramified':
        b=rep(b,"""    (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖unramifiedSelected Q A eta v x w z‖≤961 := by""","""    (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) """+MU+""" :
    ‖unramifiedSelected Q A eta v x w z‖≤961 := by""")
        b=rep(b,"""  have hd := unramifiedClosed_first_region_bound_line Q A eta v x w z (1/4) hQ hA heta.le hv.le
    (by norm_num) (by linarith) hz (by linarith) (by linarith)
  have hpow : Q^(-1-min (1/4:ℝ) (1/50))≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)""","""  have hd := unramifiedClosed_first_region_bound_line Q A eta v x w z μ hQ hA heta.le hv.le
    hμ hx hz (by linarith) hxw
  have hpow : Q^(-1-min μ (1/50))≤1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by have := lt_min hμ (by norm_num : (0:ℝ)<1/50);linarith)""")
    if path=='Detector/HighRowsSelectedActual':
        b=rep(b,"""    (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖actualUnramifiedSelected eta p u hg x w z‖≤961 := by""","""    (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) """+MU+""" :
    ‖actualUnramifiedSelected eta p u hg x w z‖≤961 := by""")
        b=rep(b,'heta hv hx hw hz','heta hv hx hw hz μ hμ hxw')
    if path=='PrimeRows/SelectedBounds':
        b=rep(b,"""    (x w z : ℂ) (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))‖≤961 := by""","""    (x w z : ℂ) (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) """+MU+""" :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))‖≤961 := by""")
        b=rep(b,'(hspan.symm ▸ hQ) x w z hx hw hz\n','(hspan.symm ▸ hQ) x w z hx hw hz μ hμ hxw\n')
        b=rep(b,"""    (x w z : ℂ) (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))‖≤
        961*(if""","""    (x w z : ℂ) (hx : (1/2:ℝ)≤x.re) (hw : (1/2:ℝ)≤w.re) (hz : (17/50:ℝ)≤z.re) """+MU+""" :
    ‖continuedCompensatedLocal η u P hs x w z
      (star (idealCoeff η P.val)*(P.val.absNorm:ℂ)^x) ((P.val.absNorm:ℂ)^(-w))‖≤
        961*(if""")
        b=rep(b,'continuedCompensatedLocal_unramified_bound_line η u P hs hp hQ x w z hx hw hz','continuedCompensatedLocal_unramified_bound_line η u P hs hp hQ x w z hx hw hz μ hμ hxw')
    if path in ('PrimeRows/SlotSums','PrimeRows/TupleSums'):
        b=rep(b,'(1/2:ℝ)≤x.re → (1/2:ℝ)≤w.re → z.re=r →','(1/2:ℝ)≤x.re → (1/2:ℝ)≤w.re → z.re=r → ∀μ : ℝ,0<μ → 1+μ≤x.re+w.re →')
        b=rep(b,'W hWS hWB x w z hx hw hz\n','W hWS hWB x w z hx hw hz μ hμ hxw\n')
    if path=='PrimeRows/SlotSums':
        b=rep(b,'(hT P.val P.property).2 x w z hx hw (by rw [hz];exact hr)','(hT P.val P.property).2 x w z hx hw (by rw [hz];exact hr) μ hμ hxw')
        b=rep(b,'(max_le (by linarith) (by norm_num))','le_rfl')
    if path=='PrimeRows/TupleSums':
        b=rep(b,'(hWB i) x w z hx hw hz','(hWB i) x w z hx hw hz μ hμ hxw')
    return b
blocks=[]
for path,ns_ in G:
    ns,h=header(path)
    body='\n'.join(grab(path,n) for n in ns_)
    body=rx.sub(lambda m:m.group(1)+'_line',body)
    body=body.replace('(41999/48000:ℝ)≤x.re','(1/2:ℝ)≤x.re')
    body=fix(path,body)
    blocks.append(f'namespace {ns}\n{h}\n\n{body}\nend {ns}\n')
head='''import OAI.Bridge.HalfLinesEuler
import OAI.NumberTheory.DirichletL.PrimeRows.TupleSums

/-!
# OpenAI's selected local factors on the free-row line `Re x ≥ ½`

The selected primes of a free row carry OpenAI's local factors `continuedCompensatedLocal` (unramified:
`unramifiedSelected ≤ 961`; ramified: `ramifiedSelected ≤ 385 N(p)^{max(1 − Re w, 0)}`), which OpenAI bounds on
`Re x ≥ θ`, `Re w ≥ ½`. They hold on `Re x ≥ ½`: OpenAI's proofs go through (the row-term exponents, `‖R‖ ≤ 1/2`,
`‖B R‖ ≤ 1`, `‖B K V‖ ≤ 1` need only `Re x ≥ ½`, `Re w ≥ ½`, `Re z ≥ 17/50`), except the unramified bound, whose
`‖unramifiedClosed‖ ≤ 241` is OpenAI's first-region bound at `1 + 1/4 ≤ Re x + Re w`. On a line `½ + μ` it is the
same bound with margin `μ` (`unramifiedClosed_first_region_bound_line`), so the unramified factors take a margin
`0 < μ`, `1 + μ ≤ Re x + Re w`; the constants do not depend on `μ`. Each declaration is OpenAI's, renamed `_line`.
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators

'''
txt=head+'\n'.join(blocks)+'\nend\n\nend OAI\n'
open(L+'OAI/Bridge/HalfLinesSelected.lean','w').write(txt)
print(len(txt.split('\n')))
