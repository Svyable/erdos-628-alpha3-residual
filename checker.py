#!/usr/bin/env python3
"""Independent checker for the Erdős 628 α≤3 residual obstruction core.
Controls: positive (K9 obstruction), negative (K4+K6 split), boundary
(Paley17 + 2 cones: α=3, ω=5, χ=8), degenerate (empty graph)."""
import itertools, random, sys
if not __debug__:
    raise SystemExit("checker must not run under python -O")

def chi(adj, verts):
    verts = list(verts)
    if not verts: return 0
    for k in range(1, len(verts) + 1):
        col = {}
        order = sorted(verts, key=lambda x: -len(adj[x] & set(verts)))
        def rec(i):
            if i == len(order): return True
            v = order[i]; used = {col[u] for u in adj[v] if u in col}
            for c in range(k):
                if c in used: continue
                col[v] = c
                if rec(i + 1): return True
                del col[v]
            return False
        if rec(0): return k
    return len(verts)

def alpha(adj):
    n = len(adj)
    return max((len(s) for r in range(n + 1)
                for s in itertools.combinations(range(n), r)
                if all(j not in adj[i] for i, j in itertools.combinations(s, 2))),
               default=0)

def omega(adj):
    n = len(adj)
    return max((len(s) for r in range(n + 1)
                for s in itertools.combinations(range(n), r)
                if all(j in adj[i] for i, j in itertools.combinations(s, 2))),
               default=0)

def splittable46(adj):
    n = len(adj)
    for mask in range(1 << n):
        S = [i for i in range(n) if mask >> i & 1]
        rest = [i for i in range(n) if not (mask >> i & 1)]
        if chi(adj, S) >= 4 and chi(adj, rest) >= 6: return True
        if chi(adj, S) >= 6 and chi(adj, rest) >= 4: return True
    return False

def coloring9(adj):
    n = len(adj); col = [-1] * n
    order = sorted(range(n), key=lambda x: -len(adj[x]))
    def rec(i):
        if i == n: return True
        v = order[i]; used = {col[u] for u in adj[v] if col[u] >= 0}
        for c in range(9):
            if c in used: continue
            col[v] = c
            if rec(i + 1): return True
            col[v] = -1
        return False
    return col if rec(0) else None

def obstruction_holds(adj, col):
    n = len(adj)
    for F in itertools.combinations(range(9), 4):
        A = [v for v in range(n) if col[v] in F]
        B = [v for v in range(n) if col[v] not in F]
        if chi(adj, A) < 4: return False  # subfamily exactness needs χ=9 premise; checked by caller
        for x in A:
            if not (chi(adj, [v for v in A if v != x]) <= 3 or chi(adj, B + [x]) <= 5):
                return False
    return True

def complete(n):
    return [set(range(n)) - {i} for i in range(n)]

def join(a, b):
    na, nb = len(a), len(b)
    adj = [set(s) | set(range(na, na + nb)) for s in a]
    adj += [{x + na for x in s} | set(range(na)) for s in b]
    return adj

def paley17():
    qr = {pow(i, 2, 17) for i in range(1, 17)}
    return [{j for j in range(17) if j != i and (j - i) % 17 in qr} for i in range(17)]

def main():
    # positive control: K9, χ=9, not (4,6)-splittable, obstruction holds
    g = complete(9); col = list(range(9))
    assert chi(g, range(9)) == 9 and not splittable46(g), "K9 control"
    assert obstruction_holds(g, col), "K9 obstruction"
    # negative control: K4+K6 join is splittable
    g = join(complete(4), complete(6))
    assert chi(g, range(10)) == 10 and splittable46(g), "join control"
    # boundary: Paley17 + 2 cones, α=3 ω=5 χ=8 (one below residual χ)
    g = join(complete(2), paley17())
    assert len(g) == 19 and alpha(g) == 3 and omega(g) == 5, "Paley alpha/omega"
    assert chi(g, range(19)) == 8, "Paley chi"
    # degenerate: empty graph
    g = [set() for _ in range(18)]
    assert chi(g, range(18)) == 1 and alpha(g) == 18 and not splittable46(g)
    # random small graphs: partition additivity + obstruction implication
    rng = random.Random(628)
    checked = 0
    for _ in range(60):
        n = 11
        adj = [set() for _ in range(n)]
        for i, j in itertools.combinations(range(n), 2):
            if rng.random() < 0.55:
                adj[i].add(j); adj[j].add(i)
        A = [i for i in range(n) if rng.random() < 0.5]
        B = [i for i in range(n) if i not in A]
        assert chi(adj, range(n)) <= chi(adj, A) + chi(adj, B), "additivity"
        if chi(adj, range(n)) == 9 and not splittable46(adj):
            c = coloring9(adj); assert c is not None
            assert obstruction_holds(adj, c), "random obstruction"
            checked += 1
    print(f"OK controls=K9,join,Paley+2cones,empty random_additivity=60 random_chi9_checked={checked}")

if __name__ == "__main__":
    main()
