import sys, re, os, json, collections
ROOT=sys.argv[1]
vocab = {
 'LSeries/zeta':r'LSeries|dedekindZeta|riemannZeta|LFunction|Gammaℝ|Gammaℂ|Complex\.Gamma|\bGamma\b',
 'complex-analysis':r'Differentiable|AnalyticAt|cauchy|Cauchy|deriv\b|HasDerivAt|meromorphic|Meromorphic|BorelCaratheodory|RemovableSingularity|dslope',
 'Fourier/integral':r'Fourier|fourier|∫|IntegrableOn|MeasureTheory|volume|Poisson',
 'NumberField':r'NumberField|𝓞|InfinitePlace|discr\b|mixedEmbedding|ClassGroup|FractionalIdeal|HeightOneSpectrum|absNorm',
 'Galois/Frobenius':r'IsGalois|Gal\(|AlgEquiv|≃ₐ|IsArithFrobAt|inertia|fixingSubgroup|IntermediateField',
 'RepTheory':r'Representation|FDRep|character|Subgroup\.index|MulChar|DirichletCharacter',
 'p-adic/ZMod':r'padicVal|ZMod|AlgebraicClosure|Padic|Nat\.Primes',
 'Matrix/linear':r'Matrix|Submodule|LinearMap|Module\.finrank|mulVec|det\b',
 'Ultrafilter/topology':r'Ultrafilter|hyperfilter|IsClosed|IsCompact|Filter\.Tendsto|Tendsto',
 'entropy/prob':r'binEntropy|entropy|ProbabilityTheory|gaussian|Gaussian',
 'combinatorics/SignType':r'SignType|Fin \(2 \^|Finset\.card|Nat\.log 2|Equiv\.Perm',
 'real-estimates':r'Real\.log|rexp|Real\.exp|rpow|isLittleO|atTop|nlinarith',
}
pat={k:re.compile(v) for k,v in vocab.items()}
rows=[]
for d in ("P","Q","Statements"):
    for f in os.listdir(os.path.join(ROOT,d)):
        if not f.endswith(".lean"): continue
        txt=open(os.path.join(ROOT,d,f),encoding="utf-8").read()
        nss=re.findall(r"^namespace\s+(\S+)",txt,re.M)
        ns=nss[0] if nss else "(none)"
        counts={k:len(p.findall(txt)) for k,p in pat.items()}
        rows.append((d+"/"+f, ns, txt.count("\n")+1, counts, nss))
json.dump(rows,open(sys.argv[2],"w"))
