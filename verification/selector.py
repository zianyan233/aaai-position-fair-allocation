#!/usr/bin/env python3
"""An explicit selector and exhaustive finite checks of all orderings."""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product, permutations, combinations
from math import prod
import json


def utilities(profile, owners):
    sums = [0] * len(profile)
    for g, i in enumerate(owners):
        sums[i] += profile[i][g]
    return tuple(sums)


def positive_margin(profile):
    """The minimum of 1 and all strictly positive within-row subset-sum gaps."""
    d = Q(1)
    for row in profile:
        totals = {Q(0)}
        for weight in row:
            totals |= {s + weight for s in totals}
        d = min([d] + [b-a for a, b in combinations(sorted(totals), 2)])
    assert d > 0
    return d


@lru_cache(maxsize=None)
def base_rule(canonical):
    """First maximizer in lexicographic order on ownership vectors."""
    d = positive_margin(canonical)
    allocations = product(range(len(canonical)), repeat=len(canonical[0]))
    return max(allocations, key=lambda a: prod(u+d for u in utilities(canonical, a)))


def mechanism(ordered):
    """Rows indexed by input position. This function cannot see any agent identity."""
    normalized = []
    for row in ordered:
        scale = sum(row) or 1
        normalized.append(tuple(Q(x)/scale for x in row))
    order = sorted(range(len(ordered)), key=lambda p: (normalized[p], p))
    canonical = tuple(normalized[p] for p in order)
    return tuple(order[i] for i in base_rule(canonical))


def value(row, bundle):
    return sum(row[g] for g in bundle)


def one_gap(row, s, t):
    return not t or any(value(row, t-{g}) <= value(row, s) for g in t)


def check(profile):
    n, m = len(profile), len(profile[0])
    assert n and all(len(r) == m and all(x >= 0 for x in r) for r in profile)
    outcomes = []
    contenders = [utilities(profile, a) for a in product(range(n), repeat=m)]
    for pi in permutations(range(n)):  # pi maps each original agent to a position
        ordered = [None]*n
        scaled = [None]*n
        for i in range(n):
            ordered[pi[i]] = profile[i]
            scaled[pi[i]] = tuple(Q(2*i+3, i+2)*x for x in profile[i])
        owners = mechanism(ordered)
        assert owners == mechanism(scaled)
        assert len(owners) == m and all(0 <= p < n for p in owners)
        bundles = tuple(frozenset(g for g in range(m) if owners[g] == pi[i])
                        for i in range(n))
        outcomes.append(bundles)
        for i, row in enumerate(profile):
            for other in bundles:
                assert one_gap(row, bundles[i], other)
        actual = tuple(value(r, s) for r, s in zip(profile, bundles))
        for challenger in contenders:
            assert challenger == actual or any(x < y for x, y in zip(challenger, actual))
    for first, second in product(outcomes, repeat=2):
        for i, row in enumerate(profile):
            assert one_gap(row, first[i], second[i])
    return len(outcomes), len(outcomes)**2 * n, len(outcomes)*len(contenders)


def main():
    if not __debug__:
        raise SystemExit('Run without the optimization flag.')
    # Different profile sizes include no goods, fewer goods than agents, zero rows,
    # identical rows, proportional rows and non-involutory orderings.
    grids = [(1, 0, 1), (1, 3, 3), (2, 0, 1), (2, 3, 3), (3, 0, 1),
             (3, 1, 3), (3, 2, 3), (3, 3, 2), (4, 2, 2)]
    stats = [0, 0, 0]
    count = 0
    for n, m, alphabet in grids:
        for entries in product(range(alphabet), repeat=n*m):
            v = tuple(entries[i*m:(i+1)*m] for i in range(n))
            stats = [x+y for x, y in zip(stats, check(v))]
            count += 1
    for v in (((2, 2, 2, 1, 1), (1, 2, 2, 4, 1), (1, 1, 1, 4, 2)),
              ((0, 0, 0), (1, 0, 2), (7, 0, 14), (2, 0, 1))):
        stats = [x+y for x, y in zip(stats, check(v))]
        count += 1
    print(json.dumps(dict(profiles=count, orderings=stats[0],
                          agent_order_pair_tests=stats[1], pareto_comparisons=stats[2],
                          scale_tests=stats[0]), indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
