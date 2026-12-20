"""Print the 36 demonstrations from the interactive lab. Python standard library."""
from math import isqrt
import csv
import sys

def prime(n):
    return n > 1 and all(n % a for a in range(2, isqrt(n)+1))

def example(k, c):
    t = 0
    while True:
        u = c + 8*t
        x = (4*k)**2 * u
        p = 2*x+1
        if prime(p):
            break
        t += 1
    # Search all square divisors independently of the browser factor loop.
    r = u*(1+x)
    b = next(q for q in range(isqrt(r), 0, -1) if r % (q*q) == 0)
    j = r // (b*b)
    s, d = p*j, 4*k*b
    a, leg, hyp = p, (p*p-1)//2, (p*p+1)//2
    if (j % p == 0 or s % 8 != c or d % k or a*a + leg*leg != hyp*hyp
            or a*leg != 2*s*d*d or p**3-p != 4*s*d*d):
        raise ArithmeticError((k,c))
    return k,c,t,p,s,d,a,leg,hyp

if __name__ == '__main__':
    out = csv.writer(sys.stdout)
    out.writerow(['divisor','residue','t','prime','area','minimum_denominator','leg1_num','leg2_num','hyp_num'])
    for k in range(1,13):
        for c in (5,6,7):
            out.writerow(example(k,c))
