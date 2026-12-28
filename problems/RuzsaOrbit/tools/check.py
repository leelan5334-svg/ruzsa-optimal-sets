"""Independent checks. Enumerate sets at small m and directly test structural lemmas."""
import argparse
from collections import defaultdict
from itertools import combinations
from math import prod
from pathlib import Path
from census import (census, curve_basis, move, orbit_data, primes_of, reps,
                    require, uniform_basis, units)

ROOT = Path(__file__).resolve().parents[1]
report = []


def say(line):
    report.append(line)
    print(line,flush=True)


def structure(m, A, H, C):
    P = primes_of(m)
    k = len(A)
    periods = {b for u,b in H if u == 1%m}
    t = len(periods)
    require(1 <= t <= C, ("periods",m,A))
    require(k*k >= m and k*k <= m*C, ("size",m,A))
    classes = defaultdict(list)
    for a in A:
        S = tuple(p for p in P if any((u*a+b)%m == a and u%p != 1 for u,b in H))
        classes[S].append(a)
    for S,B in classes.items():
        d = prod(S)
        require(len({t*x % d for x in B}) == 1, ("support",m,S,B))
        require(d*len(B)**2 <= C*t*m, ("fibre",m,B))
        for a in B:
            labels = defaultdict(list)
            for u,b in H:
                labels[((u*a+b)%m,u%(4*d))].append((u,b))
            require(max(map(len,labels.values())) <= C*C, ("label",m,A,a))
    require(min(prod(S) for S in classes) <= C*C*4**len(P), ("light",m,A))
    require(len(H) <= 4*C**4*4**len(P)*k, ("stabilizer",m,A))
    if P == [m] and C < m:
        require(len(H) <= k, ("prime",m,A))


def unrestricted(m):
    """A separate direct check with no shortcuts and no bit operations."""
    best, result = m+1, set()
    for k in range(1,m+1):
        for A in combinations(range(m),k):
            r = reps(A,m)
            if min(r) < 1:
                continue
            mx = max(r)
            if mx < best:
                best = mx
                result.clear()
            if mx == best:
                result.add(frozenset(A))
    return best,result


def enumerate_small():
    say("m   R_m   optimal_sets   affine_orbits   max_stabilizer   examined")
    total = number = orbit_count = 0
    for m in range(1,21):
        R,found,examined = census(m)
        if m <= 12:
            require(unrestricted(m) == (R,set(found)), ("unrestricted mismatch",m))
        orbits = orbit_data(m,found)
        for A,size,H in orbits:
            r = reps(A,m)
            require(min(r) >= 1 and max(r) == R, ("representative",m,A))
            structure(m,A,H,R)
            require(size*len(H) == m*len(units(m)), ("orbit",m,A))
        N = len(found)
        w = len(primes_of(m))
        require(m**3 <= 16*R**9*64**w*N**2, ("global",m))
        if primes_of(m) == [m] and m >= 3:
            require(m*(m-1)**2 <= R*N**2, ("prime count",m))
        say(f"{m:2} {R:5} {N:14} {len(orbits):15} {max(len(H) for _,_,H in orbits):16} {examined:10}")
        number += N
        orbit_count += len(orbits)
        total += examined
    say(f"Exact census m=1,...,20: {total} sets after cardinality bounds, "
        f"{number} optimal sets, {orbit_count} affine orbits.")
    say("Independent ordered-pair enumeration, with no pruning, agrees through m=12.")


def reflection_checks():
    num = 0
    for m in range(1,513):
        P = primes_of(m)
        for u in units(m):
            if any(u%p != 1 for p in P) or (m%4 == 0 and u%4 != 1):
                continue
            orbit = {1%m}
            v = u
            while v not in orbit:
                orbit.add(v)
                v = v*u%m
            coset = {(1+j*(u-1))%m for j in range(m)}
            require(orbit == coset and (2-u)%m in orbit, ("reflection",m,u))
            num += 1
    require({pow(3,i,8) for i in range(8)} == {1,3} and (2-3)%8 == 7, "negative control")
    say(f"Powers equal additive cosets for all {num} principal units at 1 <= m <= 512.")
    say("Negative control m=8, u=3: powers are {1,3}, reflection is 7. The mod-4 restriction matters.")


def vector_checks():
    count = 0
    for p in range(11,102):
        if primes_of(p) != [p]:
            continue
        S,t = curve_basis(p)
        tally = [0]*(p*p)
        for x,y in S:
            for u,v in S:
                tally[(x+u)%p+p*((y+v)%p)] += 1
        require(min(tally)>=1 and max(tally)<=18, ("curve",p,t))
        count += 1
    say(f"All vector sums and ordered multiplicities checked in {count} prime planes (11 <= p <= 101).")
    count = 0
    for m in [*range(100,201),255,256,257,512,997,1024,2048,4608,4609,10000,10007]:
        A,p,t = uniform_basis(m)
        r = reps(A,m)
        require(min(r) >= 1 and max(r) <= 4608, ("lift",m,p,t))
        count += 1
    say(f"All cyclic sums and multiplicities verified for {count} lifted bases, up to m=10007.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",action="store_true")
    args = parser.parse_args()
    enumerate_small()
    reflection_checks()
    vector_checks()
    say("PASS. Finite checks are independent of the Lean proof.")
    if args.record:
        (ROOT/"verification"/"census.txt").write_text("\n".join(report)+"\n",encoding="utf-8")
