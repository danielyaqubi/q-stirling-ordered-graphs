#!/usr/bin/env python3
"""Checks for the paper "q-Stirling numbers of ordered graphs"
(D. Yaqubi and M. Mirzavaziri).

Only the Python standard library is used (Python 3.8 or newer).
    python3 verify.py          all checks
    python3 verify.py --fast   smaller ranges
Every line of output ends with OK or FAILED.
"""
import sys
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb

FAST = "--fast" in sys.argv
FAILED = []


def report(name, ok):
    print(f"{name:<78s}{'OK' if ok else 'FAILED'}", flush=True)
    if not ok:
        FAILED.append(name)


# ---------- permutations: s[v] is the image of v, s[0] is unused ----------
def cycles(s):
    seen, out = set(), []
    for i in range(1, len(s)):
        if i not in seen:
            c, j = [], i
            while j not in seen:
                seen.add(j)
                c.append(j)
                j = s[j]
            out.append(c)
    return out


def inv(w):
    return sum(a > b for a, b in combinations(w, 2))


def iota(s):
    """The statistic of Definition 2.1."""
    cs = cycles(s)
    return sum(m - 2 for c in cs for m in c[1:]) - inv([a for c in cs for a in c])


def iota_insertion(s):
    """The same statistic computed by removing n, n-1, ... (Lemma 2.2)."""
    s, total = list(s), 0
    while len(s) > 2:
        n = len(s) - 1
        if s[n] != n:
            u = s.index(n, 1)
            s[u] = s[n]
            s = s[:n]
            total += [a for c in cycles(s) for a in c].index(u)
        else:
            s = s[:n]
    return total


def iota_decomposed(s):
    """The right-hand side of Lemma 2.3."""
    cs, t = cycles(s), 0
    for c in cs:
        t += (c[0] - 1) * (len(c) - 1) + sum(a < b for a, b in combinations(c[1:], 2))
    for d in cs:
        for c in cs:
            if d[0] < c[0]:
                t += sum(c[0] < j < m for j in d for m in c)
    return t


_cache = {}


def table(n):
    if n not in _cache:
        rows = []
        for p in permutations(range(1, n + 1)):
            s = (0,) + p
            e = frozenset(frozenset((v, s[v])) for v in range(1, n + 1) if s[v] != v)
            rows.append((s, e, len(cycles(s)), iota(s)))
        _cache[n] = rows
    return _cache[n]


# ---------- polynomials in x and q: {(deg x, deg q): coefficient} ----------
def clean(p):
    return {k: v for k, v in p.items() if v}


def mul(p, r):
    out = Counter()
    for (a, b), u in p.items():
        for (c, d), v in r.items():
            out[a + c, b + d] += u * v
    return clean(out)


def add(*ps):
    out = Counter()
    for p in ps:
        for k, v in p.items():
            out[k] += v
    return clean(out)


def gauss(m, j):
    """Gaussian binomial as a polynomial in q."""
    if j < 0 or j > m:
        return {}
    c = Counter(sum(a) - j * (j - 1) // 2 for a in combinations(range(m), j))
    return {(0, d): v for d, v in c.items()}


def cq(n, edges):
    """c_q(G,<;x) for a graph on {1,...,n} in the natural order."""
    edges = {frozenset(e) for e in edges}
    return dict(Counter((k, t) for s, e, k, t in table(n) if e <= edges))


# ---------- graphs up to isomorphism ----------
def graphs(n):
    pairs = list(combinations(range(1, n + 1), 2))
    index = {frozenset(e): i for i, e in enumerate(pairs)}
    maps = []
    for i in range(1, n):
        g = {v: v for v in range(1, n + 1)}
        g[i], g[i + 1] = i + 1, i
        maps.append([index[frozenset((g[a], g[b]))] for a, b in pairs])
    seen = set()
    for start in range(1 << len(pairs)):
        if start in seen:
            continue
        orbit, stack = {start}, [start]
        while stack:
            m = stack.pop()
            for f in maps:
                k = sum(1 << f[i] for i in range(len(pairs)) if m >> i & 1)
                if k not in orbit:
                    orbit.add(k)
                    stack.append(k)
        seen |= orbit
        yield [[pairs[i] for i in range(len(pairs)) if m >> i & 1] for m in orbit]


def components(n, edges):
    comp = {v: {v} for v in range(1, n + 1)}
    for a, b in edges:
        if comp[a] is not comp[b]:
            comp[a] |= comp[b]
            for v in comp[b]:
                comp[v] = comp[a]
    return {frozenset(c) for c in comp.values()}


def connected_without(n, edges, v=None):
    left = [u for u in range(1, n + 1) if u != v]
    seen, stack = {left[0]}, [left[0]]
    while stack:
        a = stack.pop()
        for e in edges:
            if a in e and v not in e:
                b = e[0] if e[1] == a else e[1]
                if b not in seen:
                    seen.add(b)
                    stack.append(b)
    return len(seen) == len(left)


# ---------- chord data (Section 4) ----------
def crosses(a, b, c, d):
    lo, hi = min(a, b), max(a, b)
    return (lo < c < hi) != (lo < d < hi)


def disjoint_pairs(edges):
    return [(e, f) for e, f in combinations(edges, 2) if not set(e) & set(f)]


def chord_data(edges, pairs, r):
    return (tuple(min(r[a], r[b]) for a, b in edges),
            tuple(crosses(r[a], r[b], r[c], r[d]) for (a, b), (c, d) in pairs))


def relabel(s, r):
    t = [0] * len(s)
    for v in range(1, len(s)):
        t[r[v]] = r[s[v]]
    return tuple(t)


# ---------- matchings and real zeros (Section 6) ----------
def matching_poly(edges):
    """{(|M|, iota): number of matchings}"""
    out = Counter()

    def go(i, m):
        if i == len(edges):
            out[len(m), sum(min(e) - 1 for e in m)
                + sum(crosses(*e, *f) for e, f in combinations(m, 2))] += 1
            return
        go(i + 1, m)
        if not any(set(edges[i]) & set(e) for e in m):
            go(i + 1, m + [edges[i]])
    go(0, [])
    return out


def rem(a, b):
    a = a[:]
    while len(a) >= len(b):
        f = a[0] / b[0]
        for i in range(len(b)):
            a[i] -= f * b[i]
        a.pop(0)
    while a and a[0] == 0:
        a.pop(0)
    return a


def only_real_zeros(p):
    """Exact test by a Sturm sequence; p lists coefficients, highest first."""
    p = [Fraction(c) for c in p]
    if len(p) <= 2:
        return True
    n = len(p) - 1
    seq = [p, [c * (n - i) for i, c in enumerate(p[:-1])]]
    while True:
        r = rem(seq[-2], seq[-1])
        if not r:
            break
        seq.append([-c for c in r])

    def changes(signs):
        return sum(a != b for a, b in zip(signs, signs[1:]))
    plus = [s[0] > 0 for s in seq]
    minus = [(s[0] > 0) == (len(s) % 2 == 1) for s in seq]
    distinct = n - (len(seq[-1]) - 1)
    return changes(minus) - changes(plus) == distinct


def prufer(code, n):
    deg, out = [1] * (n + 1), []
    for a in code:
        deg[a] += 1
    for a in code:
        leaf = next(i for i in range(1, n + 1) if deg[i] == 1)
        out.append((min(a, leaf), max(a, leaf)))
        deg[leaf] -= 1
        deg[a] -= 1
    out.append(tuple(i for i in range(1, n + 1) if deg[i] == 1))
    return out


# =====================================================================
def section2():
    top = 6 if FAST else 7
    ok1 = ok2 = True
    for n in range(1, top + 1):
        for s, _, _, t in table(n):
            ok1 &= t == iota_insertion(s)
            ok2 &= t == iota_decomposed(s)
    report(f"Lemma 2.2: insertion rule, all permutations, n <= {top}", ok1)
    report(f"Lemma 2.3: decomposition into cycles, all permutations, n <= {top}", ok2)
    ok = True
    for n in range(1, top + 1):
        rhs = {(0, 0): 1}
        for i in range(n):
            rhs = mul(rhs, add({(1, 0): 1}, {(0, j): 1 for j in range(i)}))
        ok &= cq(n, combinations(range(1, n + 1), 2)) == rhs
    report(f"Lemma 2.2: product formula for complete graphs, n <= {top}", ok)


def section3():
    top = 5 if FAST else 6
    ok = ok0 = okq = True
    for n in range(2, top + 1):
        full = comb(n, 2)
        for orbit in graphs(n):
            polys = [cq(n, g) for g in orbit]
            e = len(orbit[0])
            for q0 in (Fraction(2), Fraction(1, 3), Fraction(-1), Fraction(-5, 2)):
                vals = set()
                for p in polys:
                    c = Counter()
                    for (k, t), v in p.items():
                        c[k] += v * q0 ** t
                    vals.add(tuple(sorted(clean(c).items())))
                ok &= (len(vals) == 1) == (e in (0, full))
            zero = {tuple(sorted((k, v) for (k, t), v in p.items() if t == 0)) for p in polys}
            comp = components(n, orbit[0])
            nice = (len({len(c) for c in comp}) == 1
                    and e == sum(comb(len(c), 2) for c in comp))
            ok0 &= (len(zero) == 1) == nice
            for f in (lambda k, t: Fraction(2) ** t, lambda k, t: t):
                vals = {sum(v * f(k, t) for (k, t), v in p.items()) for p in polys}
                okq &= (len(vals) == 1) == (e in (0, full))
    report(f"Theorem 3.1: all graphs, q = 2, 1/3, -1, -5/2, n <= {top}", ok)
    report(f"Theorem 3.2: all graphs, q = 0, n <= {top}", ok0)
    report(f"Question 8.1: (x,q) = (1,2) and mean of iota, n <= {top}", okq)


def section4():
    top = 4 if FAST else 5
    ok = True
    for n in range(2, top + 1):
        for orbit in graphs(n):
            edges = orbit[0]
            es = {frozenset(e) for e in edges}
            pairs = disjoint_pairs(edges)
            sup = [(s, tuple(sorted(tuple(sorted((v, s[v]))) for v in range(1, n + 1) if s[v] != v)))
                   for s, e, _, _ in table(n) if e <= es]
            value = {s: t for s, _, _, t in table(n)}
            one, two = {}, {}
            for p in permutations(range(1, n + 1)):
                r = (0,) + p
                key = frozenset(Counter((w, value[relabel(s, r)]) for s, w in sup).items())
                data = chord_data(edges, pairs, r)
                ok &= one.setdefault(key, data) == data
                ok &= two.setdefault(data, key) == key
    report(f"Theorem 4.1: all graphs and all pairs of orders, n <= {top}", ok)

    ok, conv = True, True
    for n in range(4, top + 2):
        for orbit in graphs(n):
            edges = orbit[0]
            if not connected_without(n, edges):
                continue
            two = all(connected_without(n, edges, v) for v in range(1, n + 1))
            pairs, seen, total = disjoint_pairs(edges), set(), 0
            for p in permutations(range(1, n + 1)):
                total += 1
                seen.add(chord_data(edges, pairs, (0,) + p))
            if two:
                ok &= len(seen) == total
            else:
                conv &= len(seen) < total
    report(f"Corollary 4.5: 2-connected graphs, 4 <= n <= {top + 1}", ok)
    report(f"Question 8.2: no other connected graph, 4 <= n <= {top + 1}", conv)
    edges = [(1, 2), (2, 3), (3, 4), (4, 1), (1, 5), (5, 6), (6, 7), (7, 1)]
    pairs = disjoint_pairs(edges)
    seen = {chord_data(edges, pairs, (0,) + p) for p in permutations(range(1, 8))}
    report("Question 8.2: two 4-cycles sharing a vertex, 5040 different orders", len(seen) == 5040)

    ok = True
    for n in (3, 4, 5):
        for orbit in graphs(n):
            for edges in orbit:
                pairs = disjoint_pairs(edges)
                nat = tuple(range(n + 1))
                for i in range(1, n):
                    r = list(nat)
                    r[i], r[i + 1] = i + 1, i
                    nb = [{a + b - v for a, b in edges if v in (a, b)} - {i, i + 1} for v in (i, i + 1)]
                    cond = (all(w < i for w in nb[0] | nb[1])
                            and (not nb[0] or not nb[1] or (nb[0] == nb[1] and len(nb[0]) == 1)))
                    ok &= cond == (chord_data(edges, pairs, nat) == chord_data(edges, pairs, r))
    report("Proposition 4.6: all graphs, all consecutive pairs, n <= 5", ok)
    t1 = [(1, 2), (1, 4), (1, 5), (2, 3), (2, 6)]
    t2 = [(1, 2), (2, 4), (2, 5), (1, 3), (1, 6)]
    want = {(6, 0): 1, (5, 0): 3, (5, 1): 2, (4, 1): 2, (4, 2): 2}
    report("Example 4.7", cq(6, t1) == cq(6, t2) == want)


def path_formula(n):
    return add(*({(n - j, j * (j - 1) + d): v for (_, d), v in gauss(n - j, j).items()}
                 for j in range(n // 2 + 1)))


def section5():
    top = 6 if FAST else 7
    ok = ok2 = True
    for n in range(1, top + 1):
        path = [(i, i + 1) for i in range(1, n)]
        ok &= cq(n, path) == path_formula(n)
        if n >= 3:
            extra = [{(n - j, (j - 1) ** 2 + d): v for (_, d), v in gauss(n - j - 1, j - 1).items()}
                     for j in range(1, n // 2 + 1)]
            rhs = add(path_formula(n), {(1, 0): 1}, {(1, comb(n - 1, 2)): 1}, *extra)
            ok2 &= cq(n, path + [(1, n)]) == rhs
    report(f"Theorem 5.1: paths, n <= {top}", ok)
    report(f"Theorem 5.1: cycles, n <= {top}", ok2)

    N = 30

    def product_side(residues):
        s = [1] + [0] * N
        for k in range(1, N + 1):
            if k % 5 in residues:
                for d in range(k, N + 1):
                    s[d] += s[d - k]
        return s
    G, H = product_side((1, 4)), product_side((2, 3))
    n = N + 4

    def limit(a, cyc):
        """q^(an) c_q(.; q^-a) up to degree N, from the formulas of Theorem 5.1"""
        s = [0] * (N + 1)
        for j in range(n // 2 + 1):
            for shift, m, k in [(j * (j - 1), n - j, j)] + ([((j - 1) ** 2, n - j - 1, j - 1)] if cyc and j else []):
                base = shift + a * j
                if base <= N:
                    row = [1] + [0] * N        # Gaussian binomial, truncated
                    for i in range(1, k + 1):
                        for d in range(N, m - k + i - 1, -1):
                            row[d] -= row[d - (m - k + i)]
                        for d in range(i, N + 1):
                            row[d] += row[d - i]
                    for d in range(N + 1 - base):
                        s[base + d] += row[d]
        return s
    sh = lambda s: [0] + s[:-1]
    ok = (limit(1, False) == G and limit(2, False) == H
          and limit(1, True) == [a + b for a, b in zip(G, sh(H))]
          and limit(2, True) == [a + b - c for a, b, c in zip(sh(G), H, sh(H))])
    report(f"Theorem 5.2: the four limits, up to degree {N}", ok)

    ok = True
    for n in range(4, top + (1 if FAST else 2)):
        std, target, count = matching_poly([(i, i + 1) for i in range(1, n)]), comb(n - 1, 2), 0
        for p in permutations(range(1, n + 1)):
            if p[0] < p[-1]:
                e = list(zip(p, p[1:]))
                if sum(min(a) - 1 for a in e) == target and matching_poly(e) == std:
                    count += 1
        ok &= count == n - 1
    report(f"Section 5: n-1 orders of the path, 4 <= n <= {top if FAST else top + 1}", ok)


def section6():
    qs = [Fraction(1, 20), Fraction(3, 10), Fraction(1), Fraction(3), Fraction(20)]
    want = {5: (125, 70, 20), 6: (1296, 1023, 403)}
    ok = nc = True
    for n in ((5,) if FAST else (5, 6)):
        cr = bad = total = 0
        memo = {}
        for code in product(range(1, n + 1), repeat=n - 2):
            e = prufer(code, n)
            p = matching_poly(e)
            key = frozenset(p.items())
            if key not in memo:
                d = max(k for k, _ in p)
                memo[key] = all(only_real_zeros([sum(v * q ** t for (k, t), v in p.items() if k == j)
                                                 for j in range(d + 1)]) for q in qs)
            total += 1
            if any(crosses(*a, *b) for a, b in disjoint_pairs(e)):
                cr += 1
                bad += not memo[key]
            else:
                nc &= memo[key]
        ok &= (total, cr, bad) == want[n]
    report("Theorem 6.1: noncrossing trees, five values of q", nc)
    report("Question 8.4: the numbers of crossing trees", ok)
    report("Section 6: c_1(C_4;x) has nonreal zeros", not only_real_zeros([1, 4, 2, 2]))


def section7():
    n, ok = 5, True
    by_type, size = defaultdict(Counter), Counter()
    typ = lambda s: tuple(sorted(map(len, cycles(s))))
    for s, _, _, t in table(n):
        by_type[typ(s)][t] += 1
        size[typ(s)] += 1
    for orbit in graphs(n):
        mean, rhs = Counter(), Counter()
        for g in orbit:
            for k, v in cq(n, g).items():
                mean[k] += Fraction(v, len(orbit))
        es = {frozenset(e) for e in orbit[0]}
        for s, e, k, _ in table(n):
            if e <= es:
                for t, v in by_type[typ(s)].items():
                    rhs[k, t] += Fraction(v, size[typ(s)])
        ok &= clean(mean) == clean(rhs)
    report("Proposition 7.1: all graphs with five vertices", ok)


if __name__ == "__main__":
    for part in (section2, section3, section4, section5, section6, section7):
        part()
    print("\nAll checks passed." if not FAILED else f"\n{len(FAILED)} check(s) FAILED.")
    sys.exit(bool(FAILED))
