#!/usr/bin/env python3
"""Independent, exact finite replay; Python standard library only."""
from collections import Counter
from functools import cache
from itertools import permutations
from math import comb


def trace(n, strategy, labels):
    # Heap indices enumerate all possible *strict* label histories.
    node, mistakes = 1, 0
    for i in range(n):
        y = (labels >> i) & 1
        pred = (strategy >> (node - 1)) & 1
        mistakes |= (y ^ pred) << i
        node = 2 * node + y
    return mistakes


def decode(n, strategy, mistakes):
    node, labels = 1, 0
    for i in range(n):
        y = ((strategy >> (node - 1)) ^ (mistakes >> i)) & 1
        labels |= y << i
        node = 2 * node + y
    return labels


def run():
    total_codes = 0
    for n in range(5):
        strategies = 1 << ((1 << n) - 1)
        for strategy in range(strategies):
            codes = [trace(n, strategy, labels) for labels in range(1 << n)]
            assert set(codes) == set(range(1 << n))
            assert all(decode(n, strategy, code) == labels
                       for labels, code in enumerate(codes))
            counts = Counter(code.bit_count() for code in codes)
            assert all(counts[j] == comb(n, j) for j in range(n + 1))
        total_codes += strategies * (1 << n)
        print(f'n={n}: {strategies} strategies; inverse and binomial layers exact')

    total_classes = 0
    for n in range(4):
        labelings = tuple(range(1 << n))
        yes = [sum(1 << f for f in labelings if f & (1 << i)) for i in range(n)]

        @cache
        def ld(h):
            branch = [(h & b, h & ~b) for b in yes]
            return max((1 + min(ld(a), ld(b)) for a, b in branch if a and b),
                       default=0)

        @cache
        def minimax(h, seq):
            if not seq:
                return 0
            i, rest = seq[0], seq[1:]
            a, b = h & yes[i], h & ~yes[i]
            if not a or not b:
                return minimax(a or b, rest)
            va, vb = minimax(a, rest), minimax(b, rest)
            return min(max(va, 1 + vb), max(1 + va, vb))

        equality = 0
        for h in range(1, 1 << len(labelings)):
            d = ld(h)
            worst = max(minimax(h, seq) for seq in permutations(range(n)))
            ball = sum(comb(n, j) for j in range(worst + 1))
            assert 2**d <= h.bit_count() <= ball <= (n + 1)**worst
            equality += 2**d == ball
        count = (1 << len(labelings)) - 1
        total_classes += count
        print(f'n={n}: {count} nonempty classes, {equality} exact equalities')
    print(f'PASS: {total_codes} strategy/label pairs and {total_classes} classes')


if __name__ == '__main__':
    run()
