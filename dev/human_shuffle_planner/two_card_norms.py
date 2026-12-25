"""Squared norms behind section 1 of docs/planning/reviews/2026-12-25-progress-review.md (needs numpy).

    python dev/human_shuffle_planner/two_card_norms.py 6,11,6      # from the repo root; about a minute
"""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
import numpy as np
from math import sqrt
from experiments.human_shuffle.resting import *
s=50; ms=[np.array(m) for m in one_pass(s)]; b=Resting(50,2); old=b.error; new={}
for r in (6,7,8,9,10,11):
    f=[(np.linalg.matrix_power(m,r)**2).sum() for m in ms]
    h=f[0]-1; e=f[1]-1-h; o=f[2]-h; chi=float(pile_moments(s,r)[0])
    low=(s-1)*h+s*(s-3)/2*e+(s-1)*(s-2)/2*o
    rest=max(0,chi-low)/(s*(s-1)*(s-5)/6); conj=s**2*(s-1)**2*2.0**(-r*(s-5))
    new[r]=(chi,max(h,e,o,rest,conj)*(1+1e-9)); print(r,'nu %.4e was %.4e; rest %.2e'%(sqrt(new[r][1]),sqrt(old(r)[1]),sqrt(rest)))
b.error=lambda r:new.get(r) or old(r)
q=tuple(map(int,sys.argv[1].split(','))); print(q,sum(q),'TV <= %.4e'%b.tv(q))
