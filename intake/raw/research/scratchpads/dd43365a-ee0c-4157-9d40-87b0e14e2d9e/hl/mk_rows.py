import re
L='/Users/tomblackburn/Developer/new-physics/openai-math/lean/'
H=L+'OAI/Bridge/HalfChain/PrimeRows/'
def grab(f,name):
    T=open(H+f+'.lean').read().split('\n')
    for i,l in enumerate(T):
        if re.match(r'^(theorem|lemma) '+re.escape(name)+r'(\s|$)',l): t=i;break
    else: raise SystemExit(name)
    j=t+1
    while j<len(T) and not re.match(r'^(theorem|lemma|def|end|include|noncomputable|namespace|section|variable|open|@\[|/--|private)',T[j]): j+=1
    return '\n'.join(T[t:j]).rstrip()+'\n'
LN=['ramified_product_first_subpower','continuedCorrection_first_subpower','unselectedCorrection_first_subpower',
    'continuedCorrection_first_boundary_x','physicalCompensatedRow_buffered_differentiableAt_x',
    'continuedPhysicalRowKernel_buffered_differentiableAt_x','physicalRow_first_x_growth',
    'continuedPhysicalRowKernel_x_gaussian','first_x_integral_eq']
EU=['ramifiedCorrection_first_bound','unramifiedProduct_first_defect','continuedCompensatedLocal_first_bound','unramifiedProduct_first_analytic_x']
def tr(t):
    t=re.sub(r"(?<![\w'.])("+'|'.join(LN)+r")_half(?![\w'])",r'\1_line',t)
    t=re.sub(r"(?<![\w'.])("+'|'.join(EU)+r")(?![\w'])",r'\1_line',t)
    t=t.replace('(51/100 : ℝ)≤ x.re','(1/2 : ℝ)≤ x.re').replace('(51/100:ℝ)≤ x.re','(1/2:ℝ)≤ x.re').replace('(51/100:ℝ)≤ l)','(1/2:ℝ)≤ l)')
    return t
blocks=[]
def sec(opens, body):
    blocks.append('section\n'+opens+'\n\n'+body+'\nend\n')
o_fc='open HeckeFamily HeckeInverseAmplification ProbePhysical ProbeEuler ProbeRow\nopen CanonicalQuadraticSieve CanonicalRowCompletion CompletedGauss ConcretePrimeRowBridge'
o_mh='open HeckeFamily HeckeInverseAmplification ProbePhysical'
o_bc='open MeasureTheory Set Complex\nopen HeckeFamily HeckeInverseAmplification ProbePhysical'
o_xb='open MeasureTheory Set Complex\nopen HeckeFamily HeckeInverseAmplification ProbePhysical ProbeMellinBoundary'
# FirstContinuation
b=tr(grab('FirstContinuation','ramified_product_first_subpower_half'))+'\n'+tr(grab('FirstContinuation','continuedCorrection_first_subpower_half'))
sec(o_fc,b)
sec(o_mh,tr(grab('MarkedHolomorphic','unselectedCorrection_first_subpower_half')))
# FirstBoundary: strict line, OpenAI's first-region analyticity on Re x > ½
b=tr(grab('FirstBoundary','continuedCorrection_first_boundary_x_half'))
b=b.replace('(hx : (1/2:ℝ)≤ x.re)','(hx : (1/2:ℝ)< x.re)')
old="""  apply AnalyticAt.mul _ ((unramifiedProduct_first_neighborhood_analytic_x (eps/2) S hfirst
    η u w z (by linarith) (by linarith)) x (by change max (101/200:ℝ) (1+eps/2-w.re)< x.re; exact max_lt (by linarith) (by linarith)))"""
new="""  apply AnalyticAt.mul _ ((unramifiedProduct_first_analytic_x_line (eps/2) S hfirst
    η u w z hw hz) x (by change max (1/2:ℝ) (1+eps/2-w.re)< x.re; exact max_lt hx (by linarith)))"""
assert old in b; b=b.replace(old,new)
sec(o_mh,b)
b=tr(grab('BufferedContour','physicalCompensatedRow_buffered_differentiableAt_x_half'))+'\n'+tr(grab('BufferedContour','continuedPhysicalRowKernel_buffered_differentiableAt_x_half'))
assert b.count('(hx : (1/2:ℝ)≤ x.re)')==2
b=b.replace('(hx : (1/2:ℝ)≤ x.re)','(hx : (1/2:ℝ)< x.re)')
sec(o_bc,b)
sec(o_mh,tr(grab('XGrowth','physicalRow_first_x_growth_half')))
sec(o_xb,tr(grab('XBoundary','continuedPhysicalRowKernel_x_gaussian_half')))
b=tr(grab('XShift','first_x_integral_eq_half'))
b=b.replace('(hl : (1/2:ℝ)≤ l)','(hl : (1/2:ℝ)< l)')
o1='η u W0 W1 X Y Z hZ w z l r hl hlβ hw hz (by linarith)'; assert o1 in b; b=b.replace(o1,'η u W0 W1 X Y Z hZ w z l r hl.le hlβ hw hz (by linarith)')
o2='(hl.trans hx.1)'; assert o2 in b; b=b.replace(o2,'(hl.trans_le hx.1)')
sec(o_bc,b)
head='''import OAI.Bridge.HalfLinesEuler
import OAI.Bridge.HalfChain.PrimeRows.FirstContinuation
import OAI.Bridge.HalfChain.PrimeRows.MarkedHolomorphic
import OAI.Bridge.HalfChain.PrimeRows.FirstBoundary
import OAI.Bridge.HalfChain.PrimeRows.BufferedContour
import OAI.Bridge.HalfChain.PrimeRows.XGrowth
import OAI.Bridge.HalfChain.PrimeRows.XBoundary
import OAI.Bridge.HalfChain.PrimeRows.XShift

/-!
# The ½ chain's free-row `x`-contour on a line `l > ½`

OpenAI moves a free row's `x`-contour between lines `l ≤ r` with `l ≥ 51/100` (`first_x_integral_eq`): the growth
bound on the strip (`physicalRow_first_x_growth`, `continuedPhysicalRowKernel_x_gaussian`) and the analyticity on it
(`continuedCorrection_first_boundary_x`, `..._buffered_differentiableAt_x`) come from the first-region Euler bounds.
Those hold on `Re x ≥ ½` (`HalfLinesEuler`), so the same proofs give the contour move on any line `l > ½`, with the
margin carried by OpenAI's tail `FirstTail (eps/2) S` and `1 + eps ≤ l + Re w`. Each declaration is the ½ chain's
`_half` copy of OpenAI's, renamed `_line`, with `51/100 → ½` (strict `½ < Re x` where analyticity needs an open
region: OpenAI's own `unramifiedProduct_first_analytic_x` on `max(½, 1 + eps − Re w) < Re x` replaces its
`101/200` neighborhood).
-/

namespace OAI

noncomputable section
open scoped Classical BigOperators
namespace SevenEighths.ProbeHighRowFamily
local notation "O" => HeckeFamily.O

'''
txt=head+'\n'.join(blocks)+'\nend SevenEighths.ProbeHighRowFamily\n\nend\n\nend OAI\n'
open(L+'OAI/Bridge/HalfLinesRows.lean','w').write(txt)
print(len(txt.split('\n')))
