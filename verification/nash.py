#!/usr/bin/env python3
"""Independent, exact Nash-product checks. Python 3.10+, standard library only."""
from collections import Counter
from itertools import product
from math import comb, prod
import json


def utility(v, owners):
    ans = [0, 0, 0]
    for g, i in enumerate(owners):
        ans[i] += v[i][g]
    return tuple(ans)


def full_histogram(v):
    return Counter(prod(utility(v, a)) for a in product(range(3), repeat=len(v[0])))


def first_example():
    v = ((2, 2, 2, 1, 1), (1, 2, 2, 4, 1), (1, 1, 1, 4, 2))
    a = (0, 1, 1, 2, 2)
    b = (0, 0, 0, 1, 2)
    hist = full_histogram(v)
    assert sum(hist.values()) == 243
    assert min(map(min, v)) > 0
    assert utility(v, a) == (2, 4, 6)
    assert utility(v, b) == (6, 4, 2)
    assert max(hist) == prod(utility(v, a)) == prod(utility(v, b)) == 48
    assert utility(v, a)[0] + max(v[0]) < utility(v, b)[0]
    for g, owner in enumerate(b):
        if owner == 0:
            value_after = sum(v[0][j] for j, who in enumerate(b) if j != g and who == 0)
            assert value_after > utility(v, a)[0]
    # One deterministic MNW rule on all ordered inputs, not just two unrelated outputs.
    swap = (1, 0, 2)
    w = tuple(v[i] for i in swap)
    target = tuple(swap[i] for i in b)
    def rule(profile):
        if profile == v:
            return a
        if profile == w:
            return target
        return max(product(range(3), repeat=len(profile[0])),
                   key=lambda d: prod(utility(profile, d)))
    assert w != v
    assert rule(v) == a
    assert utility(w, rule(w))[swap[0]] == 6
    assert full_histogram(w) == hist
    assert prod(utility(w, rule(w))) == max(hist)
    return dict(allocations=sum(hist.values()), optimum=max(hist),
                maximizers=hist[max(hist)], first=utility(v, a), second=utility(v, b))


def scaled(t):
    """Multiplying every valuation by D clears the positive perturbation 1/D."""
    d = 1024 * (t + 1) ** 3
    m = 2 * t + 1
    v = ((d,) * m + (1, 1), (d,) * m + (2*t*d, 1),
         (1,) * m + ((3*t+1)*d, (t+1)*d))
    return v, d


def family(t, direct):
    v, d = scaled(t)
    m = 2*t + 1
    assert min(map(min, v)) > 0
    a = (0,)*t + (1,)*(t+1) + (2, 2)
    b = (0,)*m + (1, 2)
    ua, ub = utility(v, a), utility(v, b)
    cap = t*(t+1)*(4*t+2) * d**3
    assert prod(ua) == cap == prod(ub)
    # Ordinary items agree for all agents. This loop covers every allocation;
    # multinomial multiplicities permit comparison with complete enumeration.
    histogram = Counter()
    for x in range(m+1):
        for y in range(m+1-x):
            z = m-x-y
            ways = comb(m, x) * comb(m-x, y)
            for i, j in product(range(3), repeat=2):
                u = [x*d, y*d, z]
                u[i] += v[i][m]
                u[j] += v[j][m+1]
                value = prod(u)
                assert value <= cap
                # Every optimum gives all goods to a supported agent.
                if value == cap:
                    assert z == 0 and i != 0 and j == 2
                histogram[value] += ways
    assert sum(histogram.values()) == 3**(m+2)
    assert max(histogram) == cap
    assert histogram[cap] == 2 * comb(m, t) + 1 + m
    if direct:
        assert histogram == full_histogram(v)
    best = sorted((v[0][g] for g, who in enumerate(b) if who == 0), reverse=True)
    assert ub[0] - sum(best[:t]) > ua[0]
    assert ub[0] - sum(best[:t+1]) == ua[0]
    return (9 * comb(m+2, 2), 3**(m+2) if direct else 0)


def main():
    if not __debug__:
        raise SystemExit('Run without the optimization flag.')
    n_classes = n_full = 0
    for t in range(1, 65):
        classes, size = family(t, direct=t <= 4)
        n_classes += classes
        n_full += size
    print(json.dumps(dict(integer_example=first_example(),
                          family=dict(t_min=1, t_max=64,
                                      count_classes=n_classes,
                                      full_t_max=4, direct_allocations=n_full,
                                      largest_number_of_goods=131)),
                     sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
