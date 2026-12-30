"""Finite cyclic certificates for colorings of the whole diagonal grid.
Run python3 packing.py for examples or python3 packing.py k for a family member.
C. T. Terrapin
"""
import sys
from itertools import product


def require(b):
    if not b:
        raise ValueError('invalid parameter or failed check')


def check(k, M, low):
    q = k+1
    require(k >= 8 and k%2 == 0 and M >= q*q)
    require(all(0 <= z < M for z in low))
    # Every displacement of a prohibited high-color pair is tested.
    for i, j in product(range(-k, k+1), repeat=2):
        if i or j:
            require((i-q*j)%M != 0)
    # Every possible low residue against all eight neighbors.
    for i, j in product(range(-1,2), repeat=2):
        if i or j:
            require(all((z+i-q*j)%M not in low for z in low))
    C = 1+M-len(low)
    predicted = (3*k*k+7*k+11)//4
    print(k, q, M, len(low), C, predicted, predicted-C)
    return predicted-C


def example():
    low = {0,2,4,12,14,16,24,26,28}
    require(check(30, 962, {z for z in range(962) if z%37 in low}) == 1)


def intervals(g, d, t):
    require(g > 2*t and t >= 1 and d >= 5 and d%2 and t*(d+1) >= 2*g)
    a = g*d
    q = 2*a+1
    L = q-t*d
    D = q-2*g+t
    start = 0
    low = set()
    for j in range(D):
        n = a + (g if j < L else 0)
        for h in range(n):
            if (h//g+max(0,j-L))%2:
                low.add(start+2*h+1)
        start += 2*n+1
    require(start == q*q+t and 4*len(low) == start-D)
    require(check(2*a, start, low) == (2*g-4*t+3)//4)


def ranked(k, use_six=True):
    """Return an explicit callable coloring and check all windows of its low mask."""
    require(k >= 8 and k % 2 == 0)
    a, q = k//2, k+1
    h, b = a//2, a//3
    R, D, B = 3*h+1, q-h, h*a+b
    S = [(min(j,R)*B+R-1)//R for j in range(D+1)]
    M = D*q+2*B
    extra = int(use_six and k%24 == 22)
    if extra:
        g = (k+2)//24
        L, M = 96*g-5, q*q+2*g
        runs = [(8*g,16*g-2), (24*g,32*g-4), (40*g-1,48*g-3),
                (56*g-3,64*g-5), (72*g-2,80*g-6), (88*g-4,96*g-6)]
        block = {u for left,right in runs for u in range(left,right+1,2)}
        low = {z for z in range(M) if z%L in block}
        require(len(low) == 144*g*g-16*g)
    else:
        low = set()
        for j in range(D):
            for y in range(S[j], S[j+1]+a):
                if (y*R//B+j)%2 == 1:
                    low.add(j*q+2*y+1)
        require(4*len(low) == M-D-2*abs(a*R-3*B))
    t = M-q*q
    require(t >= 0)

    # Check the local run conditions in the variable-run theorem as well.
    starts = sorted(z for z in low if (z-2)%M not in low)
    require(len(starts) > 2)
    starts += [starts[0]+M,starts[1]+M]
    ends = []
    for start in starts:
        end = start
        while (end+2)%M in low:
            end += 2
        ends.append(end)
    for i in range(len(starts)-2):
        require(starts[i+1]-ends[i] >= 3)
        require(ends[i+1]-starts[i] <= q-2)
        require(starts[i+2]-ends[i] >= q+2)

    require(all(0 <= z < M for z in low))
    for delta in (1, q-1, q, q+1):
        require(all((z+delta)%M not in low for z in low))
    prefix = [0]
    for z in range(M):
        prefix.append(prefix[-1]+(z not in low))

    def rank(z):
        whole, part = divmod(z, M)
        return whole*prefix[-1]+prefix[part]

    H = M-len(low)-t//2
    peak = max(rank(i+q*q)-rank(i) for i in range(M))
    require(0 < peak <= H)

    def color(x,y):
        z = x-q*y
        return 0 if z%M in low else 1+rank(z)%H

    F = (3*k*k+7*k+11)//4
    require(F-(H+1) == k//6-(k+4)//8+extra)
    print(k, M, len(low), peak, H+1, F, F-H-1)
    return color


if __name__ == '__main__':
    print('Rank construction with the six-run improvement')
    print('k modulus low peak-high colors conjecture saving')
    if len(sys.argv) > 1:
        for value in sys.argv[1:]:
            ranked(int(value))
    else:
        for k in list(range(8, 82, 2))+[98,112,280,600]:
            ranked(k)
        print('Earlier constructions without rank compression')
        print('k q modulus low colors conjecture saving')
        example()
        for args in [(3,7,1),(3,9,1),(4,7,1),(4,9,1),(7,7,2),(8,7,2),(20,7,5)]:
            intervals(*args)
