#!/usr/bin/env python3
"""Shares of statistics of 1 to 8 cards in plans for two piles of 50, bounded degree by degree. Floating point, not a bound:
norms from 9 passes on are extrapolated, degrees above 4 inside a pile are left out, and so are statistics of more than 8 cards.
See docs/planning/proof-strategies/2026-12-25-degree-by-degree.md, "Freezing random cards". About a minute on many cores.

    python3 dev/human_shuffle_planner/frozen_trace.py
"""
import subprocess
import tempfile
from pathlib import Path
from math import comb,factorial,sqrt
s=50; K=4
EXE=Path(tempfile.mkdtemp())/'frozen_trace'
subprocess.run(['g++','-O3','-march=native','-fopenmp',str(Path(__file__).with_suffix('.cpp')),'-o',str(EXE)],check=True)
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def f(l):
    n=sum(l)
    if n==0: return 1
    c=[sum(1 for x in l if x>j) for j in range(l[0])]; h=1
    for i,x in enumerate(l):
        for j in range(x): h*=x-j+c[j]-i-1
    return factorial(n)//h
def fix(nu,j): # dim of vectors of (s-|nu|,nu) fixed by S_{s-j}: remove a horizontal strip of s-j
    mu=(s-sum(nu),)+nu; tot=0
    def go(i,left,ka):
        nonlocal tot
        if i==len(mu):
            if left==0: tot+=f(tuple(x for x in ka if x))
            return
        lo=mu[i+1] if i+1<len(mu) else 0
        for x in range(lo,mu[i]+1):
            if mu[i]-x<=left: go(i+1,left-mu[i]+x,ka+(x,))
    go(0,s-j,()); return tot
E={k:[(f((s-k,)+nu) ,[fix(nu,j) for j in range(K+1)]) for nu in parts(k)] for k in range(K+1)}
def weights(nu): # smallest eigenvalue on degree k equal to nu[k]
    w=[0]*(K+1)
    for k in range(K,-1,-1):
        w[k]=max((nu[k]-sum(w[j]*fx[j]/d for j in range(k+1,K+1)))/(fx[k]/d) for d,fx in E[k])
    w[0]=1-sum(w[1:]); return w
def eig(w): return [[sum(a*b for a,b in zip(w,fx))/d for d,fx in E[k]] for k in range(K+1)]
def nus(r):
    a=2**r; t={5:(.089,.09),6:(.046,.046),7:(.023,.023),8:(.012,.012)}.get(r,(3/a,3/a)); sh={5:3180,6:7.4,7:.24,8:.013}.get(r,.013*18**(8-r))
    return [1,t[0],t[1],sqrt(sh/18375),sqrt(sh/min(d for d,_ in E[4]))]
def q(n0,n1): return [float(x) for x in subprocess.run([str(EXE),str(K)]+['%.17g'%x for x in weights(n0)+weights(n1)],capture_output=True,text=True).stdout.split()]
print('check spread',[['%.3g'%x for x in y] for y in eig(weights(nus(7)))],nus(7))
print('ideal',['%.2e'%x for x in q([1,0,0,0,0],[1,0,0,0,0])])
for plan in ((7,9,7),(8,9,8),(9,9,9),(10,10,10),(6,7,7,6),(7,8,8,7),(8,9,9,8)):
    n=[nus(r) for r in plan]; n[0]=[x*x for x in n[0]]; n[-1]=[x*x for x in n[-1]]
    b=[q(n[i],n[i+1]) for i in range(len(n)-1)]
    sh=[comb(100,J) for J in range(9)]
    for x in b: sh=[a*y for a,y in zip(sh,x)]
    print(plan,2*sum(plan),'shares J=1..8',['%.1e'%x for x in sh[1:]],'q',['%.1e'%x for x in b[0][1:]],flush=True)
