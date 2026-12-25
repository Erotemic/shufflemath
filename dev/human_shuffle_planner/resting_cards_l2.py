"""Cross-check with numpy of experiments/human_shuffle/resting.py, and how few passes sharper norms would need.

    python resting_cards_l2.py 50 2      (needs numpy; about 10 minutes)

Degrees 1 and 2 of the L2 distance are computed from the two-card kernels; the rest is
bounded as in docs/planning/proof-strategies/2026-12-25-resting-cards.md.  Prints, for
each threshold and number of routes, the best split of each total number of passes.
"""
import sys
import numpy as np
from itertools import product
from math import sqrt
from few_card_distance import *
def setup(s,b,top):
    n=s+b; pw=powers(s,top); ix=pairs(n); N2=n*(n-1)
    src=np.r_[0:s-b,s:n,s-b:s]
    i,j=np.array([(i,j) for i in range(n) for j in range(n) if i!=j]).T; move=pairs(n)[src[i],src[j]]
    a,c=np.array([(x,y) for x in range(s) for y in range(s) if x!=y]).T; k,m=(z.ravel() for z in np.indices((s,b)))
    ops={}
    for r in range(4,top+1):
        A1=np.eye(n); A1[:s,:s]=pw[r][0]; A2=np.eye(N2)
        q=ix[a,c]; A2[np.ix_(q,q)]=pw[r][1]
        for q in (ix[k,s+m],ix[s+m,k]): A2[np.ix_(q,q)]=np.kron(pw[r][0],np.eye(b))
        ops[r]=(A1,A2)
    # norms
    nu={}; share={}
    for r in ops:
        o1=np.linalg.norm(centred(pw[r][0]),2); o2=np.linalg.norm(centred(pw[r][1]),2)
        low=shares(centred(pw[r][0]),centred(pw[r][1])); share[r]=total(s,r)
        nu[r]=max(o1,o2,sqrt(max(share[r]-sum(low),0)/(s*(s-1)*(s-5)/6)))
    return n,src,move,ops,nu,share
if __name__=='__main__':
    s,b=int(sys.argv[1]),int(sys.argv[2]); n,src,move,ops,nu,share=setup(s,b,11)
    print({r:'%.2e'%v for r,v in nu.items()})
    idx=1
    for q in range(b): idx*=n-q
    def high(p):
        pr=np.prod([nu[r]**2 for r in p]); return idx*min(share[r]*pr/nu[r]**2 for r in p)
    cache={}
    def pre(p):
        if p not in cache:
            if len(p)==1: cache[p]=tuple(centred(x) for x in ops[p[0]])
            else:
                x1,x2=pre(p[:-1]); cache[p]=(x1[:,src]@ops[p[-1]][0],x2[:,move]@ops[p[-1]][1])
        return cache[p]
    import time; t=time.time()
    for eps,Rs in ((.01,(2,3,4)),(.001,(3,4,5))):
        for R in Rs:
            found=0
            for tot in range(4*(R+1),12*(R+1)):
                C=[p for p in product(range(4,12),repeat=R+1) if sum(p)==tot and high(p)<4*eps**2]
                res=[]
                for p in C[:400]:
                    if len(cache)>60: cache.clear()
                    low=shares(*pre(p)); res.append((.5*sqrt(max(sum(low),0)+high(p)),p,['%.1e'%x for x in low],'%.1e'%high(p)))
                res.sort(key=lambda z:z[0])
                if res: print(eps,'R',R,tot,res[0],'%.0fs'%(time.time()-t),flush=True)
                if res and res[0][0]<=eps: break
