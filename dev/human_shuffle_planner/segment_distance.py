"""Lead, not a bound: how far r riffles of a pile are from uniform when only the segment each card lands in matters.

The law of a segment pattern is exact, the distance is sampled.  "10 parts of 5" is a pile that is shared out among ten.  Needs numpy.
"""
import numpy as np, sys
from math import lgamma,log,exp
from concurrent.futures import ProcessPoolExecutor as P
def prob_ratio(w,seg,rs):
    n=len(w); M=np.zeros((n+1,n+1))
    for i in range(n+1):
        M[i,i]=1; c=0; run=0; lw=0.
        for j in range(i,n):
            if j>i and w[j]<w[j-1]: break
            run = run+1 if (j>i and w[j]==w[j-1]) else 1
            lw-=log(run); M[i,j+1]=exp(lw)
    # number of w: n!/prod seg!; P(w)=a^-n prod seg! [M^a]_{0n}; ratio=P*n!/prod seg! = n! a^-n [M^a]
    out=[]; A=M; r=0
    for t in range(max(rs)+1):
        if t in rs: out.append(exp(lgamma(n+1)-n*t*log(2)+log(max(A[0,n],1e-300))))
        A=A@A
    return out
def go(a):
    seg,rs,S,seed=a; g=np.random.default_rng(seed); w=np.repeat(np.arange(len(seg)),seg)
    x=np.array([prob_ratio(g.permutation(w),seg,rs) for _ in range(S)])
    return np.maximum(1-x,0).mean(0)
if __name__=='__main__':
    rs=list(range(3,11))
    cases={'order of all 50':[1]*50,'10 parts of 5':[5]*10,'6 of 5, rest 20':[5]*6+[20],'2 of 8, rest 34':[8,8,34],'17 on top':[17,33],'10 on top':[10,40],'halves':[25,25]}
    print(' '*18,rs)
    with P(14) as ex:
        for k,s in cases.items():
            v=np.mean(list(ex.map(go,[(s,rs,400,i) for i in range(14)])),0); print('%-18s'%k,np.round(v,4),flush=True)
