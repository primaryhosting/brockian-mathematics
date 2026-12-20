"""Exact arithmetic checks for positive squarefree areas up to one million.

Run from this directory with Python 3.10+ and NumPy. Signed ordered triples
are counted with each zero coordinate occurring only once. No floating point
arithmetic is used for the tests. The labels describe counts, not rank.
"""
from math import isqrt, gcd
from pathlib import Path
import csv, json
import numpy as np

LIMIT=10**6
BOUND=1000  # first-release regression with primitive parameters u <= 1000
DENOMINATOR=10**6

def require(condition, message):
    if not condition:
        raise ArithmeticError(message)

def squarefree(N):
    keep=np.ones(N+1, dtype=bool)
    keep[0]=False
    for i in range(2,isqrt(N)+1):
        keep[i*i::i*i] = False
    return keep

def mu_table(K):
    mu=[1]*(K+1)
    prime=[True]*(K+1)
    for p in range(2,K+1):
        if prime[p]:
            for i in range(p,K+1,p):
                prime[i]=False
                mu[i]*=-1
            for i in range(p*p,K+1,p*p):
                mu[i]=0
    return mu

def direct(N,b,c):
    """Direct ternary search, with independent calls for c=8 and 32.

    The target is odd in both branches, hence x is odd, positive up to sign.
    All x in a single vector have different squares. No duplicate scatter.
    """
    out=np.zeros(N+1,dtype=np.int64)
    squares=np.arange(1,isqrt(N)+1,2,dtype=np.int64)**2
    for z in range(isqrt(N//c)+1):
        cz=c*z*z
        for y in range(isqrt((N-cz)//b)+1):
            base=cz+b*y*y
            stop=(isqrt(N-base)+1)//2
            out[base+squares[:stop]]+=2*(2 if y else 1)*(2 if z else 1)
    return out

def parity(N,b):
    """Separate binary theta coefficients, using signed x and y explicitly.
    Reuse each coefficient array at the possible shifts 8z².
    """
    r=np.zeros(N+1,dtype=np.int64)
    for y in range(-isqrt(N//b),isqrt(N//b)+1):
        start=b*y*y
        m=isqrt(N-start)
        x=np.arange(-m,m+1,dtype=np.int64)
        np.add.at(r,start+x*x,1)
    even=np.zeros_like(r)
    odd=np.zeros_like(r)
    for z in range(-isqrt(N//8),isqrt(N//8)+1):
        j=8*z*z
        target=odd if z%2 else even
        target[j:]+=r[:N+1-j]
    return even,odd

def witnesses(bound,N):
    """Generate right triangles independently. No counts used in discovery.

    The four factors u, v, u+v, u-v are pairwise coprime under these
    restrictions. Removing squares separately therefore gives the core.
    """
    core=list(range(2*bound+1))
    for j in range(1,len(core)):
        for d in range(2,isqrt(j)+1):
            while core[j]%(d*d)==0:
                core[j]//=d*d
    found={}
    visited=0
    for u in range(2,bound+1):
        for v in range(1+u%2,u,2):
            if gcd(u,v)!=1:
                continue
            visited+=1
            n=core[u]*core[v]*core[u+v]*core[u-v]
            if n>N: continue
            a,b,c=u*u-v*v,2*u*v,u*u+v*v
            d=isqrt((a*b)//(2*n))
            require(a*a+b*b==c*c and a*b==2*n*d*d and d>0,(n,u,v))
            if n not in found or d<found[n][-1]:
                found[n]=(min(a,b),max(a,b),c,d)
    return found,visited

def read_certificates(path):
    rows = {}
    with open(path, newline='') as f:
        reader = csv.reader(f)
        require(next(reader)==['s','a','b','c','d'],('header',path))
        for raw in reader:
            s,a,b,c,d=map(int,raw)
            require(s not in rows and 0<s<=LIMIT and min(a,b,c,d)>0, (path,raw))
            require(a*a+b*b==c*c and a*b==2*s*d*d and gcd(a,b)==1, (path,raw))
            rows[s]=(a,b,c,d)
    return rows

def combine_certificates():
    """Retain bounded minima, then add larger certificates for small targets.

    The supplemental certificates are positive witnesses only. Their
    minimality beyond the exhaustive denominator bound is not asserted.
    """
    bounded=read_certificates('heights/height.csv')
    small=read_certificates('small/small.csv')
    require(len(bounded)==17187 and len(small)==73,'certificate source sizes')
    require(all(r[3]<=DENOMINATOR for r in bounded.values()), 'height bound')
    extra=small.keys()-bounded.keys()
    overlap=small.keys() & bounded.keys()
    require(len(extra)==30 and all(small[s][3]>DENOMINATOR for s in extra),
            'supplemental rows')
    require(all(bounded[s][3]<=small[s][3] for s in overlap),'minimum comparison')
    baseline,trial=witnesses(BOUND,LIMIT)
    require(len(baseline)==6460 and baseline.keys()<=bounded.keys(), 'prior coverage')
    require(all(bounded[s][3]<=row[3] for s,row in baseline.items()),'prior denominators')
    out={**small, **bounded}
    stats=dict(
        common_denominator_limit=DENOMINATOR,
        bounded_squarefree_areas=len(bounded),
        bounded_scaled_areas=sum(isqrt(LIMIT//s) for s in bounded),
        small_certificates=len(small), overlap=len(overlap),
        additional_large_denominator_certificates=len(extra),
        combined_squarefree_areas=len(out),
        combined_scaled_areas=sum(isqrt(LIMIT//s) for s in out),
        earlier_parameter_limit=BOUND, earlier_primitive_parameters=trial,
        earlier_areas_retained=len(baseline),
        earlier_denominators_improved=sum(bounded[s][3]<baseline[s][3] for s in baseline))
    return out, small, stats

def normalized(s,e,o):
    """Reproduce the signed integer entries of Tunnell's Table 1."""
    d=s if s%2 else s//2
    tau=sum(d%j==0 for j in range(1,d+1))
    q,r=divmod(e-o,2*tau)
    require(r==0,(s,e,o,q,r))
    return q

def main():
    N=LIMIT
    keep=squarefree(N)
    mu=mu_table(isqrt(N))
    expected=sum(mu[d]*(N//(d*d)) for d in range(1,len(mu)))
    require(int(keep.sum())==expected,'Möbius count')
    high=np.zeros(N+1,dtype=np.int64)
    low=np.zeros_like(high)
    for b,k in [(2,1),(4,2)]:
        bound=N//k
        ev,od=parity(bound,b)
        a=direct(bound,b,8)
        c=direct(bound,b,32)
        require(np.array_equal(a[1::2],(ev+od)[1::2]),(b,8))
        require(np.array_equal(c[1::2],ev[1::2]),(b,32))
        high[k::2*k]=c[1::2]
        low[k::2*k]=a[1::2]
    certs,small,cert_stats=combine_certificates()
    for n in certs:
        require(keep[n] and low[n]==2*high[n],('witness',n))
    require(all(low[i]==high[i]==0 for i in range(1,N+1) if keep[i] and i%8 in (5,6,7)), 'local')
    ok=keep & (low==2*high)
    require(set(small)=={s for s in range(1,201) if ok[s]},'small target coverage')
    stats={}
    for limit in [200,999,10000,100000,N]:
        take=keep[:limit+1]
        good=ok[:limit+1]
        vac=good & (low[:limit+1]==0)
        stats[limit]=dict(squarefree=int(take.sum()),odd=int(take[1::2].sum()),even=int(take[::2].sum()),
            unequal=int(take.sum()-good.sum()),balanced=int(good.sum()),both_zero=int(vac.sum()),
            positive_balanced=int(good.sum()-vac.sum()),witnesses=sum(s<=limit for s in certs))
    table={n:normalized(n,int(high[n]),int(low[n]-high[n])) for n in range(1,1000) if keep[n] and not ok[n]}
    require(Path('table1983.csv').exists(),'missing table1983.csv')
    with open('table1983.csv') as f:
        rows=list(csv.DictReader(f))
    paper={int(r['n']):int(r['value']) for r in rows}
    require(len(rows)==len(paper),'duplicate entry in transcription')
    errors=[(n,table.get(n),paper.get(n)) for n in sorted(set(table)|set(paper)) if table.get(n)!=paper.get(n)]
    require(not errors,errors)
    stats['table_1983_nonzero_entries_matched']=len(paper)
    stats['certificates']=cert_stats
    stats['count_mismatches']=0
    stats['witnesses_with_positive_counts']=sum(int(low[n]>0) for n in certs)
    stats['local_567']=sum(int(keep[r::8].sum()) for r in (5,6,7))
    print(json.dumps(stats,indent=2))
    Path('summary.json').write_text(json.dumps(stats,indent=2)+'\n')
    with open('counts.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['s','R8','R32','even_z','odd_z','balance'])
        for n in np.flatnonzero(keep):
            out.writerow([n,low[n],high[n],high[n],low[n]-high[n],
                          'unequal' if not ok[n] else 'zero' if low[n]==0 else 'positive'])
    with open('triangles.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['s','a','b','c','d'])
        for s in sorted(certs): out.writerow([s,*certs[s]])
    with open('computed1983.csv','w',newline='') as f:
        out=csv.writer(f)
        out.writerow(['n','value'])
        out.writerows(table.items())

if __name__=='__main__':
    main()
