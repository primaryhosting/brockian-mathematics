"""Reproduce the finite graph checks in Riemann Lab's Palomar research note. Python 3.9+."""
from collections import Counter
from math import gcd, prod

# Only the Python standard library is needed. Run with python3 wheel_check.py.
# Checks compare component counts. Multiplicities use the exact P1, P2 and P3 spectra.
# The independent matrix test below verifies the entire M = 105 example.

def direct(m):
    remaining={a for a in range(m) if gcd(a,m)==gcd(a+2,m)==1}
    components=[]
    while remaining:
        search=[remaining.pop()]
        vertices=[]
        while search:
            a=search.pop()
            vertices.append(a)
            for b in ((a+3)%m,(a-3)%m):
                if b in remaining:
                    remaining.remove(b)
                    search.append(b)
        components.append(tuple(sorted(vertices)))
    return components

def products(m):
    # Distinct prime divisors of a small positive wheel modulus
    n=m
    primes=[]
    for p in range(2,m+1):
        if n%p==0:
            primes.append(p)
            while n%p==0: n//=p
        if n==1:break
    lift=m//prod(primes)
    def runs(k):
        return lift*prod(p-len({(3*i+j)%p for i in range(k) for j in (0,2)}) for p in primes)
    v,e,t=runs(1),runs(2),runs(3)
    return [v-2*e+t,e-2*t,t]

def determinant(matrix):
    # Fraction-free elimination, including row swaps at zero pivots.
    a=[row[:] for row in matrix]
    n=len(a)
    sign,prev=1,1
    for k in range(n-1):
        if a[k][k]==0:
            r=next((j for j in range(k+1,n) if a[j][k]),None)
            if r is None: return 0
            a[k],a[r]=a[r],a[k]
            sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                value,rem=divmod(pivot*a[i][j]-a[i][k]*a[k][j],prev)
                if rem: raise ArithmeticError("Non-integral elimination")
                a[i][j]=value
        prev=pivot
    return sign*a[-1][-1]


def check_example():
    # xI-H has x-2 on its diagonal and +1 on edges.
    m=105
    vertices=[a for a in range(m) if gcd(a*(a+2),m)==1]
    if len(vertices)!=15: raise ValueError("Wrong order")
    for x in range(-6,10):
        matrix=[[x-2 if a==b else int((a-b)%m in (3,m-3))
                 for b in vertices] for a in vertices]
        expected=(x-2)**5*(x-1)**4*(x-3)**4*(x*x-4*x+2)
        if determinant(matrix)!=expected: raise ValueError(("charpoly",x))
    print("M = 105. The degree-15 characteristic polynomials agree at 16 distinct integers.")


if __name__=="__main__":
    check_example()
    hist=Counter()
    for m in range(15,15001,15):
        paths=direct(m)
        sizes=Counter(map(len,paths))
        counts=products(m)
        if max(sizes)>3 or [sizes[1],sizes[2],sizes[3]]!=counts:
            raise ValueError((m,sizes,counts))
        one,two,three=counts
        multiplicities=[three,two,one+three,two,three]
        num=sum(int(x>0) for x in multiplicities)
        q=m
        for p in (3,5):
            while q%p==0: q//=p
        predicted=1 if m%2==0 else 3 if q==1 else 5
        if predicted!=num: raise ValueError((m,num,predicted))
        hist[num]+=1
        if m in [15,30,45,105,735,1155]:
            print("M",m,"path counts",counts,"multiplicities",multiplicities)
            if m==105: print(paths)
    print("Passed",sum(hist.values()),"moduli. Number of distinct eigenvalues and frequencies",sorted(hist.items()))
