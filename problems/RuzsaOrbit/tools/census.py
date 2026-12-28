"""Exact small-modulus census and a constructive uniform basis. Pure Python 3."""
from itertools import combinations
from math import gcd, isqrt
import argparse
import json


def require(prop, data):
    if not prop:
        raise AssertionError(data)


def primes_of(n):
    out = []
    p = 2
    while p*p <= n:
        if n % p == 0:
            out.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        out.append(n)
    return out


def reps(A, m):
    counts = [0]*m
    for x in A:
        for y in A:
            counts[(x+y) % m] += 1
    return counts


def units(m):
    return [u for u in range(m) if gcd(u,m) == 1]


def move(A, m, u, t):
    return frozenset((u*x+t)%m for x in A)


def census(m):
    """Count labelled sets, without identifying translates or unit multiples.

    A set with k elements has k^2 ordered pairs. Once k^2 exceeds the
    current best times m, no larger set can attain or improve that best.
    """
    if m < 1:
        raise ValueError("m must be positive")
    best = m
    found = []
    examined = 0
    mask = (1 << m)-1
    for k in range(isqrt(m-1)+1,m+1):
        if k*k > m*best:
            break
        for subset in combinations(range(m),k):
            examined += 1
            bits = sum(1 << x for x in subset)
            reflected = sum(1 << ((-x)%m) for x in subset)
            mx = 0
            # Intersect A with s-A, rotating the latter by one at each step.
            for _ in range(m):
                r = (bits & reflected).bit_count()
                if r == 0 or r > best:
                    break
                mx = max(mx,r)
                reflected = ((reflected << 1) & mask) | (reflected >> (m-1))
            else:
                if mx < best:
                    best = mx
                    found.clear()
                found.append(frozenset(subset))
    require(bool(found), ("empty optimum",m))
    return best, found, examined


def orbit_data(m, found):
    pool = set(found)
    U = units(m)
    result = []
    while pool:
        A = min(pool, key=lambda a: (len(a), sorted(a)))
        images = set()
        stabilizer = set()
        for u in U:
            for t in range(m):
                B = move(A,m,u,t)
                images.add(B)
                if B == A:
                    stabilizer.add((u,t))
        require(images <= pool, ("orbit missing",m,A))
        pool.difference_update(images)
        require(len(images)*len(stabilizer) == m*len(U), ("orbit identity",m,A))
        result.append((A,len(images),stabilizer))
    return result


def curve_basis(p):
    """Return the three-parabola set S in F_p^2 and its parameter."""
    if p < 11 or primes_of(p) != [p]:
        raise ValueError("p must be prime and at least 11")
    squares = {x*x%p for x in range(p)}
    t = next(v for v in range(1,p) if v not in squares and
             v not in {p-1,p-3,pow(-3,-1,p)})
    coeff = {2,(1+t)%p,(1+pow(t,-1,p))%p}
    require(all((a+b)%p for a in coeff for b in coeff), (p,t,coeff))
    return {(x,a*x*x%p) for a in coeff for x in range(p)}, t


def uniform_basis(m):
    """A concrete basis for testing the uniform bound, not an optimality claim."""
    if m < 1:
        raise ValueError("m must be positive")
    if m < 100:
        return frozenset(range(m)), None, None
    p = isqrt(m)+1
    while primes_of(p) != [p]:
        p += 1
    S,t = curve_basis(p)
    require(m <= p*p <= 4*m, ("prime bounds",m,p))
    return frozenset((x+p*y-i)%m for x,y in S for i in (0,p,p*p,p*p+p)), p, t


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("m", type=int, help="positive modulus")
    ap.add_argument("--basis", action="store_true", help="construct a basis without enumerating all sets")
    args = ap.parse_args()
    m = args.m
    if m < 1:
        ap.error("m must be positive")
    if args.basis:
        A,p,t = uniform_basis(m)
        r = reps(A,m)
        require(min(r) >= 1 and max(r) <= 4608, (m,A))
        print(json.dumps(dict(m=m,p=p,t=t,size=len(A),basis=sorted(A),
                              minimum=min(r),maximum=max(r)),indent=2))
    else:
        best,found,examined = census(m)
        orbits = orbit_data(m,found)
        print(json.dumps(dict(m=m,R=best,number_of_optimal_sets=len(found),
                              examined=examined,orbits=[
                                  dict(representative=sorted(A),orbit=size,stabilizer=len(H))
                                  for A,size,H in orbits]),indent=2))


if __name__ == "__main__":
    main()
