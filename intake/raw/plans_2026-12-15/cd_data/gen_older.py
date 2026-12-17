import re, json
S='/private/tmp/claude-501/s/118674322886/scratchpad'
def groups(sig):
    """Return (list of (kind, text, names)), conclusion) for sig = text after the name up to ':= by'."""
    i=0; out=[]; n=len(sig)
    while i<n:
        c=sig[i]
        if c in '([{':
            j=i; d=0
            while True:
                if sig[j] in '([{': d+=1
                elif sig[j] in ')]}': d-=1
                j+=1
                if d==0: break
            grp=sig[i:j]
            names=[]
            if c in '({':
                head=grp[1:-1].split(' : ',1)[0]
                names=[t for t in head.split() if t!='_']
            out.append((c,grp,names)); i=j; continue
        if c==':' and sig[i:i+2]!=':=':
            return out, sig[i+1:]
        i+=1
    raise ValueError
def extract(path, decl, end=':= by'):
    s=open(path).read()
    k=s.index('theorem '+decl)
    start=k+len('theorem '+decl)
    cands=[x for x in (s.find(':= by',start), s.find(':=\n',start), s.find(':= rfl',start)) if x!=-1]
    e=min(cands)
    return s[start:e]
def wrap(gs):
    return ''.join('\n    '+g for _,g,_ in gs)
items=[]
def fintype_item(path, decl, full, new, term, pre='', extra='', drop=None):
    sig=pre+extract(path,decl)
    gs,concl=groups(sig)
    k=next(i for i,(c,g,_) in enumerate(gs) if g.startswith('[Fintype (ClassSet'))
    before,after=gs[:k],gs[k+1:]
    if drop: before=[g for g in before]
    bexp=[nm for c,g,ns in before if c=='(' for nm in ns]
    aintro=[]
    aexp=[]
    for c,g,ns in after:
        if c=='(':
            aintro+=ns; aexp+=ns
        elif c=='{':
            aintro+=ns
        else:
            aintro.append('_')
    head=f"theorem {new}{wrap(before)}{extra} :\n    letI := {term}\n"
    if after:
        stmt=head+"    ∀"+''.join(' '+g for _,g,_ in after)+",\n   "+concl.rstrip()
    else:
        stmt=head+"   "+concl.rstrip()
    proof=" := by\n"
    if aintro: proof+="  intro "+' '.join(aintro)+"\n"
    proof+=f"  let := {term}\n  exact {full} {' '.join(bexp+aexp)}\n"
    return stmt+proof
out=[]
LI='Vendor/Nov01/LevelInvolution.lean'
for d in ['levelHecke_sq_vendored','levelHecke_mulVec_one_vendored','levelHecke_sq_complex_vendored','levelHecke_mulVec_one_complex_vendored']:
    out.append(('LevelInv',f"/-- `RH.Thesis.Ricci.LevelInv.{d}` with the class set finite by `finite_classSet_of_isOrder`. -/\n"+
      fintype_item(LI,d,'RH.Thesis.Ricci.LevelInv.'+d,d.replace('_vendored','_of_definite'),'fintypeClassSet hdef.1 hdef.2.1 S hS.isOrder')))
out.append(('Bridge',"/-- `Bridge167.level_eq_frob167_vendored` with the class set finite by `finite_classSet_of_isOrder` (the bridge's `hdef`\nand `hS`). -/\n"+
  fintype_item('Vendor/Nov01/Bridge167.lean','Bridge167.level_eq_frob167_vendored','RH.Thesis.Bridge167.Bridge167.level_eq_frob167_vendored','level_eq_frob167_of_definite',
    'fintypeClassSet br.hdef.1 br.hdef.2.1 S br.hS.isOrder', pre=' {a b : ℚ} {S : Submodule ℤ ℍ[ℚ, a, b]} (br : RH.Thesis.Bridge167.Bridge167 S)')))
out.append(('Brandt',"/-- `RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/\n"+
  fintype_item('Vendor/Nov16/BrandtRamanujanFLT.lean','brandt_ramanujan_of_flt_vendored','RHIntake.BrandtRamanujan.brandt_ramanujan_of_flt_vendored','brandt_ramanujan_of_flt_of_definite',
    'fintypeClassSet hdef.1 hdef.2.1 Λ hΛ.isOrder')))
GT="fintypeClassSet hdef.1 hdef.2.1 R (by rw [hR]; exact hΛ₁.isOrder.inf hm.isOrder)"
out.append(('Glued',"/-- `RH.GluedGenus.frob_eq_heckeAt_brandtGenus_vendored` with the class set finite by `finite_classSet_of_isOrder`. -/\n"+
  fintype_item('Vendor/Dec12/ShtukaJoin.lean','RH.GluedGenus.frob_eq_heckeAt_brandtGenus_vendored','RH.GluedGenus.frob_eq_heckeAt_brandtGenus_vendored','frob_eq_heckeAt_brandtGenus_vendored_of_definite',GT)))
for d in ['RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_vendored','RH.GluedGenus.hecke_eq_heckeAt_brandtGenus_of_geom_vendored']:
    out.append(('Glued',f"/-- `{d}` with the class set finite by `finite_classSet_of_isOrder`. -/\n"+
      fintype_item('Vendor/Dec12/HeckeJoin.lean',d,d,d.split('.')[-1]+'_of_definite',GT)))
for d in ['heckeAt_brandtGenus_vendored','mass_brandtGenus_vendored']:
    sig_extra=''
    s=fintype_item('Vendor/Dec12/BrandtGenus.lean',d,'RH.GluedGenus.'+d,d+'_of_definite','fintypeClassSet ha hb R hR')
    s=s.replace(f"theorem {d}_of_definite\n    (R : Submodule ℤ ℍ[ℚ, a, b])",f"theorem {d}_of_definite\n    (ha : a < 0) (hb : b < 0) (R : Submodule ℤ ℍ[ℚ, a, b]) (hR : IsOrder R)")
    out.append(('Genus',f"/-- `RH.GluedGenus.{d}` for an order of a definite algebra, with the genus finite by\n`finite_classSet_of_isOrder`. -/\n"+s))
s=fintype_item('Vendor/Nov06/CosetConditions.lean','heckeIncidence_forget_eichler_vendored','RH.FLTLaws.heckeIncidence_forget_eichler_vendored','heckeIncidence_forget_eichler_of_definite',
   "fintypeClassSet ha hb Λ' ⟨hone', fun x y hx hy => hmul' x hx y hy, hspan', hfg'⟩")
s=s.replace("theorem heckeIncidence_forget_eichler_of_definite\n    (Λ' R : Submodule ℤ ℍ[ℚ, a, b])","theorem heckeIncidence_forget_eichler_of_definite\n    (ha : a < 0) (hb : b < 0) (Λ' R : Submodule ℤ ℍ[ℚ, a, b])")
out.append(('Coset',"/-- `RH.FLTLaws.heckeIncidence_forget_eichler_vendored` on a definite algebra, with the class set of `Λ'` finite by\n`finite_classSet_of_isOrder`. -/\n"+s))
# CMFrobFixed hdef
CM='Vendor/Nov01/CMFrobFixed.lean'
for d,form,var,hpn,fam,hdtext in [
 ('classSetHeckeMatrix_primeHeckeSet_one_one_Lam0_vendored',"(-3) (-(3 * (k : ℚ) + 2)) p","(3 * (k : ℚ) + 2)","hp","isDefiniteRamifiedExactlyAt_neg_three_family p hpp (by omega) hp2"," (hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) p)"),
 ('classSetHeckeMatrix_primeHeckeSet_one_one_Lam1_vendored',"(-1) (-(4 * (k : ℚ) + 3)) p","(4 * (k : ℚ) + 3)","hp","isDefiniteRamifiedExactlyAt_neg_one_family p hpp (by omega)","\n    (hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) p)"),
 ('frobOnPlacesGeomLevel_fixed_Lam0_vendored',"(-3) (-(3 * (k : ℚ) + 2)) q'","(3 * (k : ℚ) + 2)","hq'","isDefiniteRamifiedExactlyAt_neg_three_family q' Fact.out (by omega) hq'2","\n    (hdef : IsDefiniteRamifiedExactlyAt (-3) (-(3 * (k : ℚ) + 2)) q')"),
 ('frobOnPlacesGeomLevel_fixed_Lam1_vendored',"(-1) (-(4 * (k : ℚ) + 3)) q'","(4 * (k : ℚ) + 3)","hq'","isDefiniteRamifiedExactlyAt_neg_one_family q' Fact.out (by omega)","\n    (hdef : IsDefiniteRamifiedExactlyAt (-1) (-(4 * (k : ℚ) + 3)) q')")]:
    sig=extract(CM,d)
    gs0,_=groups(sig)
    names0=[nm for c,g,ns in gs0 if c=='(' for nm in ns]
    assert sig.count(hdtext)==1,(d,)
    sig=sig.replace(hdtext,'')
    gs,concl=groups(sig)
    pvar=form.split()[-1]
    stmt=f"""/-- `RH.Thesis.Ricci.CMFrob.{d}` with `hdef` discharged by the family theorem. -/
theorem {d.replace('_vendored','_vendored_of_prime')}{wrap(gs)} :{concl.rstrip()} := by
  have hdef : IsDefiniteRamifiedExactlyAt {form} := by
    rw [show {var} = ({pvar} : ℚ) by exact_mod_cast {hpn}.symm]
    exact {fam}
  exact RH.Thesis.Ricci.CMFrob.{d} {' '.join(names0)}
"""
    if 'frobOn' in d:
        stmt="set_option synthInstance.maxHeartbeats 1600000 in\nset_option maxHeartbeats 4000000 in\n"+stmt
    out.append(('CM',stmt))
json.dump(out,open(f'{S}/older.json','w'))
for k,s in out:
    print('==',k, s.split('\n')[1][:100] if s.startswith('/--') else '')
    print(s[-350:])
