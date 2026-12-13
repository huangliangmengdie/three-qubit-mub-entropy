"""Finite-field indexing of the averaged degree (5,5) moments in F_8."""
from functools import reduce
from operator import xor
from itertools import product

K = range(8)


def mul(x, y):
    z = 0
    while y:
        if y & 1:
            z ^= x
        y >>= 1
        x <<= 1
        if x & 8:
            x ^= 11
    return z


def affine(a, u, x, power):
    def apply(i):
        z = mul(i, u) ^ x
        for _ in range(power):
            z = mul(z, z)
        return z
    return tuple(sorted(map(apply, a)))


def key(a):
    s = t = 0
    for i in a:
        t ^= mul(s, i)
        s ^= i
    return s, t


def label_table(reps):
    labels = {}
    for j, (a, b) in enumerate(reps):
        assert len(a) == len(b) == 5 and key(a) == key(b)
        for x, u, power in product(K, range(1, 8), range(3)):
            l = affine(a, u, x, power)
            r = affine(b, u, x, power)
            assert labels.setdefault((l, r), j) == j
            assert labels.setdefault((r, l), j) == j
    return labels


def sign(a, b):
    return 1 - 2 * (reduce(xor, map(mul, a, b)) & 1)
