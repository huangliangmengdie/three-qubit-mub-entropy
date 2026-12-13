#!/usr/bin/env python3
"""Exact degree-five moment inequality used for the entropy lower bound.

Requires orbits.json and entropy.json, no numerical libraries. This verifies
the linear identity on the 40 orbits and a scalar log
minorant by rational endpoint tests plus a factored derivative. The analytic
implications of the checks are also proved in Lean.
"""
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod
from pathlib import Path
from orbits import label_table, key, sign, K


def algebra():
    folder = Path(__file__).parent
    certificate = json.loads((folder / 'entropy.json').read_text())
    shared = json.loads((folder / 'orbits.json').read_text())
    assert len(shared['reps']) == 40
    labels = label_table(shared['reps'])
    assert len(labels) == 8*(15**2+7*12**2)

    def index(a, b):
        return labels[tuple(sorted(a)), tuple(sorted(b))]

    n = certificate['N']
    assert type(n) is int and n > 0 and certificate['R'] == 713284239
    balance = Counter()
    blocks = {}
    for a in product(K, repeat=5):
        blocks.setdefault(key(a), []).append(a)
        j = index(a, a)
        # The monomial with five free indices gives W^5.
        balance[j] -= n * certificate['R']
        for k, c in enumerate((31817357, -5263746, 312759), 3):
            if len(set(a[:k])) == 1:
                balance[j] += n * c * 9 * 8 ** (k-1)
    count = 0
    for gram in certificate['grams']:
        terms = [(tuple(a), tuple(b)) for a, b in gram['terms']]
        assert all(len(a) == 3 and len(b) == 2 for a, b in terms)
        pairs = [[index(a + d, c + b) for c, d in terms] for a, b in terms]
        for weight, z in gram['weighted']:
            assert type(weight) is int and weight > 0
            assert len(z) == len(terms) and all(type(x) is int for x in z)
            for i, j in product(range(len(z)), repeat=2):
                balance[pairs[i][j]] -= weight * z[i] * z[j]
            count += 1
    assert count == 17
    assert len(certificate['weights']) == len(shared['equations']) == 31
    for weight, (l, r) in zip(certificate['weights'], shared['equations']):
        assert type(weight) is int
        a, b = tuple(l), tuple(r)
        for t in blocks[key(a)]:
            balance[index(a, t)] -= weight * sign(b, t)
        for t in blocks[key(b)]:
            balance[index(b, t)] += weight * sign(a, t)
    assert set(balance.values()) == {0}
    print("17 nonnegative terms and 31 Walsh identities checked in 40 coordinates.")
    print("31817357 P3 - 5263746 P4 + 312759 P5 >= 713284239.")


def scalar():
    a, b, c, d = roots = F(112, 93), F(73, 38), F(167, 59), F(20, 3)
    A = F(135848384, 10**8)
    B = -F(12658539, 6826960)
    coeffs = [A, B] + [F(k, 54615680) for k in (31817357, -5263746, 312759)]
    assert 0 < a < b < c < d < 8
    # Five evaluation points imply equality of the two quartics.
    for z in range(5):
        assert 1 + sum(k*coeffs[k]*z**k for k in range(1, 5)) == prod(1-z/u for u in roots)
    # log z + polynomial can have maxima only at a, c or 8.
    def exp_lower(y):
        return sum(y**k / factorial(k) for k in range(30))
    for x in (a, c, F(8)):
        y = -sum(u*x**k for k, u in enumerate(coeffs))
        assert y > 0 and x <= exp_lower(y)
    lower_log2 = 2 * sum(F(1, (2*k+1)*3**(2*k+1)) for k in range(13))
    assert (27-F(206799, 10000))*lower_log2 + 9*A + 16*B + F(713284239, 54615680) > 0
    print("Rational tests for the log minorant passed, giving H > 20.6799 bits.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    algebra()
    scalar()
