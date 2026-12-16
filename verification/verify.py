#!/usr/bin/env python3
"""Finite, exact adversarial checks for the compressed-tree tradeoff.

These instances test the proof mechanisms, not the asymptotic existence theorem.
No simulation of randomness or floating point arithmetic is used.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, isqrt
from functools import lru_cache
import json

stat = Counter()


def subsets(n, k):
    for c in combinations(range(n), k):
        yield sum(1 << x for x in c)


def positions(mask):
    while mask:
        x = mask & -mask
        yield x.bit_length() - 1
        mask ^= x


class Tree:
    def __init__(self, h, q, L):
        assert len(L) == 2**h - 1 and all(0 <= x < q for x in L)
        self.h, self.q, self.D = h, q, h*q
        self.U = (1 << self.D) - 1
        self.b = range(2**h)
        self.node = [tuple((1 << i) - 1 + (b >> (h-i)) for i in range(h))
                     for b in self.b]
        self.point = [tuple(i*q + L[v] for i, v in enumerate(row))
                      for row in self.node]
        self.on = [sum(1 << x for x in row) for row in self.point]
        self.ones = [sum(1 << x for i, x in enumerate(self.point[b])
                         if (b >> (h-1-i)) & 1) for b in self.b]
        self.nodeset = [sum(1 << x for x in row) for row in self.node]
        assert all(s.bit_count() == h for s in self.on)
        # First differing bit must induce opposite labels on one identical point.
        for b, c in combinations(self.b, 2):
            i = h - (b ^ c).bit_length()
            x = self.point[b][i]
            assert x == self.point[c][i] and (self.ones[b]^self.ones[c]) >> x & 1

    def hypotheses(self, noise):
        assert len(noise) == len(self.b)
        F = tuple((noise[b] & (self.U ^ self.on[b])) | self.ones[b] for b in self.b)
        assert len(set(F)) == len(self.b)
        return F

    def covers(self, S, T):
        """All maximal greedy runs, merging identical prefix states.

        At each pair of sibling leaves, the two last-bit variants are identical
        for every node set and every prototype j<h, so use the even one.
        """
        cand = tuple(self.b[::2])
        hits = {b:sum(1 << v for v, x in zip(self.node[b], self.point[b])
                    if S >> x & 1) for b in cand}
        stack = [(0, ())]; visited = set()
        while stack:
            used, C = stack.pop()
            if C in visited:
                continue
            visited.add(C)
            nxt = [b for b in cand if (hits[b] & ~used).bit_count() >= T]
            if not nxt:
                yield C
            for b in nxt:
                stack.append((used | self.nodeset[b], tuple(sorted(C + (b,)))))

    def experts(self, S, T, C):
        C = C or (0,)
        ex = tuple(self.ones[c] & ((1 << (self.q*j)) - 1)
                   for c in C for j in range(self.h))
        assigned = []
        used = set().union(*(set(self.node[c]) for c in C))
        for b in self.b:
            j = max(i for i, v in enumerate(self.node[b]) if v in used)
            ci = next(i for i, c in enumerate(C) if self.node[c][j] == self.node[b][j])
            e = ci*self.h + j
            assert ex[e] & ~self.ones[b] == 0
            assert ex[e] == self.ones[b] & ((1 << (self.q*j)) - 1)
            missed = S & self.ones[b] & ~ex[e]
            assert missed.bit_count() <= T
            assert sum(1 for v, x in zip(self.node[b], self.point[b])
                       if v not in used and S >> x & 1) < T
            if missed.bit_count() == T:
                stat["tight_one_sided_cover"] += 1
            assigned.append(e)
        return ex, tuple(assigned)

    def lists(self, F, R, T):
        # Independent, direct enumeration of the two list bounds.
        B = max(max(Counter(f & S for f in F).values())
                for S in subsets(self.D, R))
        Amax = max((sum(f & A == A and (A & self.on[b]).bit_count() <= T
                        for b, f in enumerate(F)) for A in subsets(self.D, 2*T)),
                   default=0)
        return B, Amax

    def replay(self, order, F, R, T, B, Amax, ex, assignment, target):
        # Weights scaled by two per step; no rounding, ties predict zero.
        seen = y = err = cost = suffix = 0
        active = list(self.b)
        scores = [1]*len(ex)
        errors = [0]*len(ex)
        first = True
        start = 0
        for x in order:
            bit = 1 << x
            actual = bool(F[target] & bit)
            if seen & bit:
                assert actual == bool(y & bit)
                stat["memoized_repeats"] += 1
                continue
            seen |= bit
            if actual:
                y |= bit
            if first:
                pre = sum(scores)
                pred = 2*sum(s for s, e in zip(scores, ex) if e & bit) > pre
                err += pred != actual
                for j, e in enumerate(ex):
                    if bool(e & bit) == actual:
                        scores[j] *= 2
                    else:
                        errors[j] += 1
                cost += 1
                assert min(errors) <= 2*T
                assert 2**cost <= (2**(2*T)) * sum(scores)
                assert 4**err * sum(scores) <= 3**err * len(ex) * 2**cost
                if pred != actual:
                    assert 2*sum(scores) <= 3*pre
            else:
                pred = 2*sum(bool(F[b] & bit) for b in active) > len(active)
                suffix += pred != actual
            active = [b for b in active if bool(F[b] & bit) == actual]
            assert target in active
            if not first:
                assert len(active)*2**suffix <= start
            elif min(errors) >= 2*T or cost == R:
                if min(errors) >= 2*T:
                    stat["alarm"] += 1
                    # Freeze the same witness set for each group, not each target.
                    for i, p in enumerate(ex):
                        group = [b for b in active if assignment[b] == i]
                        if not group:
                            continue
                        assert not (p & seen & ~y)
                        A = sum(1 << a for a in list(positions(y & ~p))[:2*T])
                        assert A.bit_count() == 2*T
                        for b in group:
                            assert F[b] & A == A and (self.on[b] & A).bit_count() <= T
                        assert len(group) <= Amax
                    assert len(active) <= len(ex)*Amax
                    if cost < R:
                        stat["early_alarm"] += 1
                    if len(active) > 1 and cost < R:
                        stat["early_alarm_nontrivial_list"] += 1
                if cost == R:
                    assert len(active) <= B
                    stat["full_prefix"] += 1
                first = False
                start = len(active)
            stat["distinct_steps"] += 1
        stat["plays"] += 1
        stat["max_prefix_errors"] = max(stat["max_prefix_errors"], err)
        stat["max_suffix_errors"] = max(stat["max_suffix_errors"], suffix)


def game_value(F, order):
    """Exact minimax value for one preannounced sequence, identity labels."""
    @lru_cache(None)
    def dp(i, V):
        if i == len(order) or len(V) <= 1:
            return 0
        x = order[i]
        supported = {}
        for b in V:
            supported.setdefault((F[b] >> x) & 1, []).append(b)
        return min(max(int(y != g) + dp(i+1, tuple(U))
                       for y, U in supported.items()) for g in (0, 1))
    return dp(0, tuple(range(len(F))))


def layered(t, F, cap):
    """Track the preannounced layered split schedule; compare to minimax.

    A vanished frontier witnesses an overoptimistic mistake budget. In
    particular the schedule is computed before consulting the minimax oracle.
    """
    m = 1 << (cap + 2)
    front = [(tuple(t.b), 0)]
    order = []
    for i in range(t.h):
        group = []
        for V, j in front:
            assert len(set(b >> (t.h-i) for b in V)) == 1
            group.append(t.point[V[0]][i])
        assert len(group) <= (1 << cap)
        for x in group:
            order.append(x)
            nxt = []
            for V, j in front:
                kids = [tuple(b for b in V if (F[b] >> x) & 1 == y)
                        for y in (0, 1)]
                small = min(map(len, kids))
                if (m+1)*small >= len(V):
                    if j < cap:
                        nxt.extend((W, j+1) for W in kids)
                    else:
                        stat["discarded_over_budget"] += 1
                else:
                    stat["imbalanced_nonzero"] += small > 0
                    nxt.append((max(kids, key=len), j))
            front = nxt
            assert sum(1 << (cap-j) for V, j in front) <= 1 << cap
            for V, j in front:
                assert V
                assert (1 << t.h)*m**len(order) <= len(V)*(m+1)**(j + len(order))
        for V, j in front:
            assert len(set(b >> (t.h-i-1) for b in V)) == 1
    assert all(len(V) == 1 for V, j in front)
    assert len(order) <= t.h*(1 << cap)
    val = game_value(F, tuple(order))
    if not front:
        assert val > cap
        stat["frontier_refutations"] += 1
    else:
        assert t.h <= 2*(cap+3)*cap
    stat["layered_cases"] += 1
    return val


def product_replay():
    # A full 2-level block plus a truncated 1-level block with an unused
    # constant point. Exact minimax values add even for interleaved repeats.
    for L in product(range(2), repeat=3):
        t = Tree(2, 2, L)
        F = t.hypotheses((0, 1, 2, 4))
        G = tuple(f & 3 for f in F[::2])
        H = tuple(f | (g << 4) for f in F for g in G)
        assert len(set(H)) == 8
        for p in permutations(range(6)):
            order = p[:3] + (6,p[1]) + p[3:] + (p[4],6)
            left = tuple(x for x in order if x < 4)
            right = tuple(x-4 for x in order if 4 <= x < 6)
            actual = game_value(H, order)
            assert actual == game_value(F, left) + game_value(G, right)
            assert actual == game_value(H, p)
            stat["product_games"] += 1


def adversarial_frontier():
    # A highly biased split outside another state's path. Set the budget
    # deliberately low to stress branch deletion and the majority fallback.
    t = Tree(7, 2, (0,1,0)+tuple(i%2 for i in range(124)))
    noise = [0]*128
    noise[0] = 1 << 2
    F = t.hypotheses(noise)
    for u in (0,1,2,3):
        layered(t, F, u)
    assert stat["imbalanced_nonzero"] and stat["discarded_over_budget"]


def exhaustive_two():
    # Every node labeling, every off-path completion, every full distinct
    # announcement, every realizable adaptive labeling (one full path suffices).
    # For shorter announcements, our deterministic rule appends missing points
    # in increasing order, hence each is a prefix of one such run.
    for L in product(range(2), repeat=3):
        t = Tree(2, 2, L)
        R, T = 3, 1
        lookup = {}
        for S in subsets(t.D, R):
            Cs = list(t.covers(S, T))
            assert all(len(C) < R for C in Cs)
            lookup[S] = [t.experts(S, T, C) for C in Cs]
        for off in product(*(tuple(j for j in range(16) if j & a == 0) for a in t.on)):
            F = t.hypotheses(off)
            B, A = t.lists(F, R, T)
            stat["complete_two_trees"] += 1
            stat["two_good"] += B < R and A < R
            u = max(game_value(F, order) for order in permutations(range(4)))
            assert 1 <= u <= 2
            assert layered(t, F, u) <= u
            layered(t, F, 1)
            for seq in permutations(range(4)):
                S = sum(1 << x for x in seq[:R])
                for ex, assignment in lookup[S]:
                    # Coding lower bound via a second, explicit mistake-set map.
                    codes = set()
                    for b in t.b:
                        t.replay(seq, F, R, T, B, A, ex, assignment, b)
                        active = tuple(t.b)
                        code = 0
                        for x in seq:
                            label = (F[b] >> x) & 1
                            pred = 2 * sum(f >> x & 1 for f in (F[a] for a in active)) > len(active)
                            if pred != label:
                                code |= 1 << x
                            active = tuple(a for a in active if F[a] >> x & 1 == label)
                        codes.add(code)
                    assert len(codes) == 4
                    stat["coding_injections"] += 1
    assert stat["complete_two_trees"] == 2048


def exhaustive_three():
    # Worst hash collisions, all announced sets and every maximal path family
    # up to sibling equivalence. This tests all greedily reachable fresh-node
    # sets; no tail labels are needed by the deterministic covering lemma.
    for L in product(range(2), repeat=7):
        t = Tree(3, 2, L)
        for S in range(64):
            for T in (1, 2, 3):
                for C in t.covers(S, T):
                    ex, assigned = t.experts(S, T, C)
                    stat["three_cover_families"] += 1
                    stat["empty_cover"] += not C
                    # Dropping the last shared level from the allowance can fail.
                    if any((S & t.ones[b] & ~ex[assigned[b]]).bit_count() == T for b in t.b):
                        stat["cannot_replace_T_by_T_minus_one"] += 1
                    # An incorrect count by *hashed points* need not capture
                    # all fresh hits. Exhibit this, not merely lack of failure.
                    covered = 0
                    for c in C:
                        covered |= t.on[c]
                    for b in t.b:
                        fresh = sum(1 for v,x in zip(t.node[b],t.point[b])
                                    if S >> x & 1 and all(v not in t.node[c] for c in C))
                        if fresh > (S & t.on[b] & ~covered).bit_count():
                            stat["fresh_aliases"] += 1
    assert stat["empty_cover"] and stat["fresh_aliases"]
    assert stat["cannot_replace_T_by_T_minus_one"]


def malicious():
    # All nodes on a level collide. Four early positives off path; the first
    # two surviving leaves agree there but disagree at a later path query.
    t = Tree(5, 3, (0,)*31)
    T, R = 2, 7
    A = sum(1 << x for x in (1,2,4,5))
    F = t.hypotheses([A, A] + [0]*30)
    seq = (1,1,2,4,5,5,7,8,10,12,12,0,3,6,9,11,13,14)
    S = sum(1 << x for x in tuple(dict.fromkeys(seq))[:R])
    assert S.bit_count() == R
    assert list(t.covers(S, T)) == [()]
    ex, assignment = t.experts(S, T, ())
    B, K = t.lists(F, R, T)
    assert K == 2
    for b in t.b:
        t.replay(seq, F, R, T, B, K, ex, assignment, b)
    assert stat["early_alarm_nontrivial_list"] and stat["memoized_repeats"]
    # Demand separation between the two list tests: the off-path gate
    # does not imply the terminal prefix bound for this adversarial fixture.
    assert B >= R
    stat["malicious_full_list"] = B
    stat["malicious_positive_list"] = K


def endpoint(d, N):
    # The extremal integer theorem has no division by u. Lowest feasible
    # u for the two lower inequalities, greatest offered u from each cap.
    assert 1 <= d <= N
    ell = (1+N//d).bit_length()-1
    assert (1 << ell)*d <= d+N < (2 << ell)*d
    k = min(isqrt(d), ell//7)
    price = min(isqrt(d)+1, ell+1)
    assert ell >= 1 and price <= 14 * max(1, k)
    sq = (isqrt(9+2*d)-3)//2
    if 2*(sq+3)*sq < d:
        sq += 1
    assert sq >= 1 and 2*(sq+2)*(sq-1) < d <= 2*(sq+3)*sq
    tiny = max(sq, (d+2*(ell+3)-1)//(2*(ell+3)))
    assert tiny >= 1 and d <= 8*tiny**2 and d <= 8*ell*tiny
    cap = d if k < 16 else 26*k*((d+k*k-1)//(k*k))
    assert tiny <= cap and cap*max(1,k) <= 52*d and price*cap <= 728*d
    stat["endpoint_checks"] += 1


def dimensions():
    # Every threshold discontinuity in the specified test grid, calculated
    # with integer arithmetic only. Universal bounds are proved in the paper.
    for k in range(16, 4097):
        h, m = k*k, 1 << k
        R, T, q = m**2, 2*k, m**6
        D = h*q
        assert h + 1 <= m and 3*h <= m and R - h >= 2*m*h
        assert D <= 1 << (7*k) and 2*T <= R and R <= D
        assert R*h <= 1 << (3*k)
        # Base-2 exponents per R, without constructing powers exponential in R.
        assert 7*k + h + T*(2*k - 6*k) == 7*k - 7*h
        assert max(7*k - 7*h, 7*k+1-h, 7*k-h) <= -2
        assert (3*k + 2*T)*3 + 5*k == 26*k
        stat["scale_checks"] += 1
    assert 2*3**3 < 4**3
    for d in range(1, 641):
        for N in range(d,d+64):
            endpoint(d,N)
    for d in list(range(1,1025))+[k*k+a for k in (50,100,1024) for a in (-1,0,1)]:
        for j in (1,2,5,14,15,16,17,25,32,50,99,100,101,1024,1025):
            for a in (-1,0,1):
                N = (2**(7*j)-1)*d+a
                endpoint(d,N)
                k = min(isqrt(d), ((1+N//d).bit_length()-1)//7)
                assert d*(2**(7*k)-1) <= N and k*k <= d
                assert (k+1)**2 > d or d*(2**(7*(k+1))-1) > N
                if k >= 16:
                    blocks = (d+k*k-1)//(k*k)
                    assert d*2**(6*k) <= N
                    assert 26*k*blocks*k <= 52*d
                stat["rounding_checks"] += 1
    for n in range(1,97):
        for m in range(1,n+1):
            s = sum(comb(n,i) for i in range(m+1))
            # s <= (1+m/n)^n*(n/m)^m without floats.
            assert s*m**m*n**(n-m) <= (n+m)**n
            stat["binomial_checks"] += 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O: assertions are part of this check.")
    exhaustive_two()
    exhaustive_three()
    malicious()
    product_replay()
    adversarial_frontier()
    dimensions()
    print(json.dumps({"status":"PASS", "counts":dict(sorted(stat.items()))}, indent=2))

