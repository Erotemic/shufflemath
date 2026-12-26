"""How much could rearranging the deck between riffles help, if it were free?  (needs numpy)

    python free_rearrangements.py 5 400        # cards, beam width; 6 40 takes under two minutes

One hand holds the whole deck.  Between passes any fixed rearrangement is allowed at no cost.
A beam search gives the least TV it finds after m passes, next to plain riffling: an upper bound on
the true least TV, so it limits what a lower bound that counts passes alone can ever prove.
"""
import sys; import numpy as np
from itertools import product,permutations
from math import factorial
n=int(sys.argv[1]); B=int(sys.argv[2]); D=list(permutations(range(n))); ix={d:i for i,d in enumerate(D)}; M=len(D)
A=np.array(D)
# R: law row vector -> after pass; deck places
T=[]; W={}
for w in product((0,1),repeat=n):
    h=n-sum(w); at=[0,h]; l=[]
    for c in w: l.append(at[c]); at[c]+=1
    W[tuple(l)]=W.get(tuple(l),0)+2.0**-n
def table(l): return np.array([ix[tuple(r)] for r in A[:,list(l)]])
ps=[(table(l),p) for l,p in W.items()]
R=np.zeros((M,M))
for t,p in ps: R[np.arange(M),t]+=p
P=np.array([table(d) for d in D]); inv=np.argsort(P,1)   # move law by perm: new[x]=v[inv[x]]
beam=np.eye(M)[:1]; plain=beam[0]
for m in range(1,10):
    v=beam@R; plain=plain@R
    tv=abs(v-1/M).sum(1)/2
    print(n,m,'plain %.4f best %.4f'%(abs(plain-1/M).sum()/2,tv.min()),flush=True)
    c=v[:,inv].reshape(-1,M)                              # all perms
    u=c@R; s=abs(u-1/M).sum(1)+0.3*np.sqrt(M*((u-1/M)**2).sum(1))
    o=np.argsort(s); keep=[]; seen=set()
    for k in o:
        key=round(float(s[k]),10)
        if key in seen: continue
        seen.add(key); keep.append(k)
        if len(keep)==B: break
    beam=c[keep]
