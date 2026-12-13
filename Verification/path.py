"""Verify the entropy upper state and path with Gaussian integer arithmetic.

Multiply the two amplitude vectors by all nine measurement transforms directly.
Logarithms are independently enclosed by a rational series. No NumPy, external
field table, symbolic solver or floating point arithmetic is used.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product

K = range(8)
W = [(1,-1), (0,0), (-1,1), (0,0), (-1,1), (2,0), (-1,-1), (0,0)]
D = [(1,-1), (-2,0), (-1,1), (-2,0), (1,-1), (0,0), (-1,-1), (0,-2)]
I = [(1,0), (0,1), (-1,0), (0,-1)]


def mul(a, b):
    z = 0
    while b:
        if b & 1:
            z ^= a
        a <<= 1
        b >>= 1
        if a & 8:
            a ^= 11
    return z


def sign(a, b):
    return 1-2*(mul(a, b) & 1)


def phase(t, a):
    bits = [x for x in (1, 2, 4) if a & x]
    e = sum(mul(t, mul(x, x)) & 1 for x in bits)
    e += 2*sum(mul(t, mul(x, y)) & 1 for x in bits for y in bits if x < y)
    return I[e % 4]


def cmul(z, y):
    a, b = z
    c, d = y
    return a*c-b*d, a*d+b*c


def transform(v, t):
    if t is None:
        return v
    terms = [cmul(phase(t, i), v[i]) for i in K]
    return [tuple(sum(sign(i, j)*terms[i][k] for i in K) for k in range(2)) for j in K]


def profiles():
    for t in K:
        for i, j in product(K, repeat=2):
            x = cmul(phase(t, i), phase(t, j))
            assert phase(t, i ^ j) == cmul(x, (sign(t, mul(i, j)), 0))
    for t in (None, *K):
        denominator = 1 if t is None else 8
        row = []
        for (a,b), (c,d) in zip(transform(W,t), transform(D,t)):
            values = a*a+b*b, 2*(a*c+b*d), c*c+d*d
            assert all(x % denominator == 0 for x in values)
            row.append(tuple(x//denominator for x in values))
        assert tuple(map(sum, zip(*row))) == (12, 8, 20)
        # Recover the seven nonidentity biases by Fourier inversion at t_path=0.
        assert all(abs(sum(row[j][0]*sign(j, x) for j in K)) == 4 for x in range(1, 8))
        yield row


def ln_unit(x):
    """Enclose the natural log on [1,2] using the atanh series."""
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    n = 20
    a = 2*sum(y**(2*i+1)/(2*i+1) for i in range(n))
    return a, a+2*y**(2*n+1)/((2*n+1)*(1-y*y))


LOW, HIGH = ln_unit(F(2))


def neg_log2(p):
    assert 0 < p <= 1
    n = 0
    x = 1/p
    while x > 2:
        x /= 2
        n += 1
    lo, hi = ln_unit(x)
    return n+lo/HIGH, n+hi/LOW


def entropy(rows, t):
    Q = 12+8*t+20*t*t
    lo = hi = F(0)
    for row in rows:
        for a, b, c in row:
            p = (a+b*t+c*t*t)/Q
            assert 0 <= p <= 1
            if p:
                x, y = neg_log2(p)
                lo += p*x
                hi += p*y
    assert lo < hi and hi-lo < F(1,10**16)
    return lo, hi


def print_range(name, bounds):
    lo, hi = bounds
    d = 10**12
    a, b = int(d*lo), int(d*hi)+1
    assert a < b
    print(f"{name} in ({a//d}.{a%d:012d}, {b//d}.{b%d:012d}) bits")


def main():
    rows = list(profiles())
    first = Counter({(2,4,2):3, (2,-4,2):1, (4,0,0):1, (0,0,4):3})
    second = Counter({(1,0,1):7, (5,8,13):1})
    assert sum(Counter(r) == first for r in rows) == 7
    assert sum(Counter(r) == second for r in rows) == 2
    zero = entropy(rows, F(0))
    step = entropy(rows, F(1,1000))
    assert step[1] < F('20.9962714') < F('20.996389') < zero[0] < zero[1] < 21
    print("All 72 probability polynomials and all 63 nontrivial SIC biases agree.")
    print_range("H(0)", zero)
    print_range("H(1/1000)", step)
    # Check that the claimed low-entropy stabilizer example is a stabilizer.
    example = [(1,0), (1,0)] + [(0,0)]*6
    h = 0
    for t in (None, *K):
        row = [F(x*x+y*y, 2 if t is None else 16) for x, y in transform(example, t)]
        assert sum(row) == 1
        assert all(sum(p*sign(j, x) for j,p in enumerate(row)) in (-1,0,1) for x in K)
        size = len([p for p in row if p])
        assert size in (1,2,4,8) and all(p == 0 or p*size == 1 for p in row)
        h += size.bit_length()-1
    assert h == 21
    print("The stabilizer example has entropy sum 21 bits.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    main()
