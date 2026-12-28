"""Independent finite checks for the uniform stabilizer argument.

All congruences, subset charges, and divisor identities use exact arithmetic.
These are regression tests. The uniform assertions are proved in Lean.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import gcd, prod


def require(test, details):
    if not test:
        raise ArithmeticError(details)


def subsets(s):
    return [frozenset(t) for n in range(len(s)+1) for t in combinations(sorted(s), n)]


def fragments():
    masks = subsets({2, 3, 5, 7})
    t = 5
    def mass(w):
        return Q((t-1)**(4-len(w)), t**4)
    require(sum(map(mass, masks)) == 1, "Mask normalization")
    families = charges = ties = 0
    for family in combinations_with_replacement(masks[1:], 3):
        families += 1
        bins = defaultdict(list)
        for w in masks:
            for i, source in enumerate(family):
                candidates = [d - w for d in family if d <= w | source]
                r = min(candidates, key=len)
                ties += sum(len(a) == len(r) for a in candidates) > 1
                v = w | r
                chosen = next(a for a in family if a <= v)
                require(r <= source and r <= chosen and v - r == w, (family, w, i, r))
                bins[(v, r)].append((w, i))
                charges += 1
        for (v, r), data in bins.items():
            contains = sum(r <= a for a in family)
            require(len(data) <= contains and len({i for w,i in data}) == len(data), "Multiplicity")
            require(sum(mass(w) for w,i in data) <= mass(v)*t**len(r)*contains, "Charge")
    require(ties and charges == families*3*16, "Incomplete families")
    print(f"Fragments: {families} indexed families up to permutation, {charges} input pairs, {ties} tied minima.")


def coordinate_tests():
    # All four original actions have fixed points. Their independent odd
    # components are sign changes. All share one extra 2-adic coordinate.
    primes = (3, 5, 7, 11)
    base = (32, *primes)
    m = prod(base)
    def crt(row):
        return sum(x*(m//q)*pow(m//q,-1,q) for x,q in zip(row,base)) % m
    def fix(i, u, a):
        x = crt([u]+[-1 if j==i else 1 for j in range(4)])
        require(gcd(x,m) == 1, "Slope")
        return x, a*(1-x) % m
    def apply(g,x):
        return (g[0]*x+g[1]) % m
    def compose(g,h):
        return g[0]*h[0] % m, apply(g,h[1])
    def power(g,r):
        f = (1,0)
        for _ in range(r):
            f = compose(f,g)
        return f
    def relative(g,h):
        v = pow(g[0],-1,m)
        return v*h[0] % m, v*(h[1]-g[1]) % m
    a, b, c, d = fix(0,5,0), fix(1,9,1), fix(2,5,0), fix(3,5,1)
    # Ignoring powers of 2 would give a false mixed-displacement identity.
    require((a[0]-1)*(apply(c,1)-1) % m != 0, "Uncancelled counterexample")
    g, h = relative(power(a,6),b), relative(c,d)
    require(g[0]%32 == h[0]%32 == 1 and g[1]%32 and h[1]%32, "Residual translations")
    for x in range(m):
        require(apply(g,apply(h,x)) == apply(h,apply(g,x)) ==
                (apply(g,x)+apply(h,x)-x) % m, ("Mixed term",x))
    actions = ((1,0),g,h,compose(g,h))
    for x in range(m):
        y = (3*x + 7) % m
        z = (2*x + 1 - y) % m
        triples = {(apply(f,x),apply(f,y),apply(f,z)) for f in actions}
        require(len(triples) == 4, ("Three test points",x))
    print(f"Component tests: {m} inputs, {m} test triples, residual translations {g[1]%32} and {h[1]%32} mod 32.")


def divisor_tests():
    limit = 10000
    factors = [[] for _ in range(limit+1)]
    for p in range(2,limit+1):
        if not factors[p]:
            for i in range(p,limit+1,p):
                factors[i].append(p)
    phi = list(range(limit+1))
    total = 0
    for m in range(1,limit+1):
        ps = factors[m]
        for p in ps:
            phi[m] = phi[m]//p*(p-1)
        rad = prod(ps)
        ds = [prod(t) for t in subsets(ps)]
        total += len(ds)
        require(len(ds)==len(set(ds)) and all(rad%d==0 for d in ds), ("Divisors",m))
        value = sum(Q(1,d) for d in ds)
        correction = prod(Q(p*p,p*p-1) for p in ps)
        require(correction <= 2 and phi[m]*correction*value == m, ("Totient",m))
        # Verify each coefficient of log p in the unnormalized log moment.
        for p in ps:
            require(sum(Q(1,d) for d in ds if d%p==0)*(p+1) == value, ("Moment",m,p))
    print(f"Divisor tests: {limit} moduli, {total} squarefree divisors counted with their moduli.")


if __name__ == "__main__":
    fragments()
    coordinate_tests()
    divisor_tests()
    print("PASS. Retained multiplicities, cancellation, triple separation, and divisor identities.")
