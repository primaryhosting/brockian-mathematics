#!/usr/bin/env python3
"""Exact finite n-cycle root counts vs polynomial von Mangoldt counts.
No third-party libraries; field elements encoded as radix-p coefficients.
This is a finite test of the arithmetic identity on manuscript p. 2,
not a test of its large-q theorem or geometry. """
from itertools import product
from collections import Counter
from fractions import Fraction
import json, hashlib

def intpoly(x,p,d):
    a=[]
    for _ in range(d): a.append(x%p); x//=p
    return a
def remprime(a,b,p):
    a=list(a)
    for i in range(len(a)-1,len(b)-2,-1):
        k=a[i]
        for j in range(len(b)):a[i-len(b)+1+j]=(a[i-len(b)+1+j]-k*b[j])%p
    return a[:len(b)-1]
def irreducible_modulus(p,d):
    for x in range(p**d):
        if d>1 and x%p==0:continue
        f=intpoly(x,p,d)+[1]
        if all(any(remprime(f,intpoly(y,p,k)+[1],p)) for k in range(1,d//2+1) for y in range(p**k)):return f
    raise AssertionError("no irreducible modulus")
class Field:
    def __init__(self,p,d):
        self.p,self.d,self.size=p,d,p**d;self.mod=irreducible_modulus(p,d)
        self.digits=[intpoly(x,p,d) for x in range(self.size)]
        self.pows=[p**i for i in range(d)]
    def pack(self,a):return sum((v%self.p)*w for v,w in zip(a,self.pows))
    def add(self,a,b):return self.pack([x+y for x,y in zip(self.digits[a],self.digits[b])])
    def neg(self,a):return self.pack([-x for x in self.digits[a]])
    def mul(self,a,b):
        c=[0]*(2*self.d-1);p=self.p
        for i,x in enumerate(self.digits[a]):
            for j,y in enumerate(self.digits[b]):c[i+j]+=x*y
        for i in range(len(c)-1,self.d-1,-1):
            x=c[i]%p
            for j in range(self.d):c[i-self.d+j]-=x*self.mod[j]
        return self.pack(c)
    def power(self,a,n):
        v=1
        while n:
            if n%2:v=self.mul(v,a)
            a=self.mul(a,a);n//=2
        return v
    def pmul(self,a,b):
        c=[0]*(len(a)+len(b)-1)
        for i,x in enumerate(a):
            for j,y in enumerate(b):c[i+j]=self.add(c[i+j],self.mul(x,y))
        return tuple(c)
    def pdiv(self,a,b):
        # monic divisor
        a=list(a);q=[0]*max(0,len(a)-len(b)+1)
        for i in range(len(a)-1,len(b)-2,-1):
            k=a[i];q[i-len(b)+1]=k
            for j in range(len(b)):a[i-len(b)+1+j]=self.add(a[i-len(b)+1+j],self.neg(self.mul(k,b[j])))
        return tuple(q),tuple(a[:len(b)-1])

def run_case(p,s,n):
    F=Field(p,s*n);q=p**s
    K=tuple(x for x in range(F.size) if F.power(x,q)==x)
    assert len(K)==q
    # Independent truth: monic irreducibility by trial division in K[T].
    monics={d:[a+(1,) for a in product(K,repeat=d)] for d in range(1,n+1)}
    primes={d:[f for f in monics[d] if not any(not any(F.pdiv(f,g)[1]) for k in range(1,d//2+1) for g in monics[k])] for d in range(1,n+1)}
    expected={}
    for d in range(1,n+1):
        if n%d:continue
        for g in primes[d]:
            f=(1,)
            for _ in range(n//d):f=F.pmul(f,g)
            assert f not in expected;expected[f]=d
    # Separate algorithm: generate n-cycle fixed tuples from x in F_(q^n).
    # Tuple (x,Fr(x),...,Fr^(n-1)(x)); polynomial includes multiplicities.
    actual=Counter();squarefree_only=Counter()
    for x in range(F.size):
        y=x;f=(1,);orbit=[]
        for _ in range(n):
            orbit.append(y);f=F.pmul(f,(F.neg(y),1));y=F.power(y,q)
        assert y==x and all(c in K for c in f)
        actual[f]+=1
        if len(set(orbit))==n:squarefree_only[f]+=1
    assert sum(actual.values())==q**n
    assert all(actual[f]==expected.get(f,0) for f in monics[n])
    neg=[f for f in monics[n] if squarefree_only[f]!=expected.get(f,0)]
    # For all linear moduli T-a, separately aggregate by residue. Include zero/nonunit.
    progression_cases=0
    for a in K:
        g=(F.neg(a),1)
        u,v=Counter(),Counter()
        for f in monics[n]:
            r=F.pdiv(f,g)[1]
            u[r]+=actual[f];v[r]+=expected.get(f,0)
        assert u==v
        progression_cases+=q
    # Independent direct sum of prime weights must be q^n.
    assert sum(expected.values())==q**n
    return dict(p=p,s=s,q=q,n=n,field_size=F.size,modulus=F.mod,
                polynomial_checks=q**n,root_tuples=F.size,progression_checks=progression_cases,
                prime_power_negative_controls=len(neg),
                first_negative_control=list(neg[0]) if neg else None,
                status="PASS")
if __name__=='__main__':
    cases=[(3,1,n) for n in range(1,5)]+[(5,1,n) for n in range(1,4)]+[(3,2,n) for n in range(1,4)]+[(5,2,n) for n in range(1,3)]
    rows=[]
    for case in cases:
        r=run_case(*case);rows.append(r);print(json.dumps(r),flush=True)
    totals={k:sum(row[k] for row in rows) for k in ['polynomial_checks','root_tuples','progression_checks','prime_power_negative_controls']}
    out={'benchmark':'RL-TGFQ-01 root-cycle pilot','cases':rows,'totals':totals,'scope':'finite arithmetic only; q below manuscript theorem threshold','source_sha256':hashlib.sha256(open(__file__,'rb').read()).hexdigest()}
    with open('root_trace_results.json','w') as f:json.dump(out,f,indent=2)
    print('TOTAL',json.dumps(totals))
