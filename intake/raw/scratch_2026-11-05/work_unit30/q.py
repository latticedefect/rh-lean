import json,sys,os
W='/Users/tomblackburn/Developer/rh-lean/work_unit30/w/run/'
def rows(m):
    out={}
    for l in open(W+'Plans.Nov02.'+m+'/decl_graph.jsonl'):
        if l.strip():
            r=json.loads(l); out[r['userName']]=r
    return out
if __name__=='__main__':
    m=sys.argv[1]; R=rows(m)
    print(list(next(iter(R.values())).keys()))
    for n in sys.argv[2:]:
        c=[k for k,r in R.items() if (k==n or k.endswith('.'+n)) and r['module']=='Plans.Nov02.'+m and r['startLine']>0]
        print(n,'->',[(k,R[k]['kind']) for k in c])
