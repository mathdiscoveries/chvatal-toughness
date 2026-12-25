"""Hermetic exact verification and number generation for `chvatal-toughness` (Draft 4)."""

from __future__ import annotations

from fractions import Fraction
import itertools
import json
from pathlib import Path
import random
import re

from ouropen_emit import Emitter, format_tex_int


M_EDGES = [
    (0, 1), (0, 2), (0, 4), (1, 2), (1, 4), (1, 5),
    (1, 6), (2, 4), (2, 5), (3, 4), (3, 6), (4, 6),
]
L_EDGES = [
    (0, 3), (0, 4), (1, 2), (1, 5), (2, 3), (2, 5),
    (2, 7), (3, 4), (3, 7), (4, 5), (4, 6), (5, 6),
]
PETERSEN = [
    (0, 1), (1, 2), (2, 3), (3, 4), (4, 0),
    (5, 7), (7, 9), (9, 6), (6, 8), (8, 5),
    (0, 5), (1, 6), (2, 7), (3, 8), (4, 9),
]

GM = (7, M_EDGES, (0, 1))
GL = (8, L_EDGES, (0, 1))
GP = (2, [(0, 1)], (0,))


def run_instant_witness_box() -> None:
    """Execute the exact Box 1 snippet (kept verbatim and in order)."""
    from fractions import Fraction as F
    from itertools import combinations as C, permutations as P
    V = [frozenset(s) for s in C(range(5), 2)]  # adjacent if disjoint
    def c(X):  # number of components of the subgraph on X
        Y = [*X][:1]
        for u in Y: Y += [v for v in X if not (u & v or v in Y)]
        return 1 + (c(X - {*Y}) if len(Y) < len(X) else 0)
    print(min(F(10 - k, c({*X})) for k in range(2, 10)
              for X in C(V, k) if c({*X}) > 1),
          any(all(not p[i-1] & p[i] for i in range(10)) for p in P(V)))


def adjacency(n: int, edges: list[tuple[int, int]]) -> list[int]:
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    return adj


def components(adj: list[int], rest: int) -> list[int]:
    """Components, as bit masks, of the graph induced on `rest`."""
    out: list[int] = []
    while rest:
        comp = 0
        new = rest & -rest
        while new:
            comp |= new
            reach = 0
            while new:
                low = new & -new
                reach |= adj[low.bit_length() - 1]
                new ^= low
            new = reach & rest & ~comp
        out.append(comp)
        rest &= ~comp
    return out


def toughness(adj: list[int]) -> Fraction | None:
    """Exact toughness over all vertex subsets; None for a complete graph."""
    n = len(adj)
    best: Fraction | None = None
    for kept in range(1, 1 << n):
        comps = components(adj, kept)
        cnt = len(comps)
        if cnt > 1:
            value = Fraction(n - bin(kept).count('1'), cnt)
            if best is None or value < best:
                best = value
    return best


def hamiltonian(adj: list[int], ends: tuple[int, int] | None = None) -> bool:
    """Hamilton cycle (`ends` is None) or Hamilton path between two endpoints."""
    n = len(adj)
    start = 0 if ends is None else ends[0]
    reach = {(1 << start): 1 << start}
    for _ in range(n - 1):
        nxt: dict[int, int] = {}
        for mask, lasts in reach.items():
            for v in range(n):
                if not (mask >> v & 1) and (adj[v] & lasts):
                    key = mask | (1 << v)
                    nxt[key] = nxt.get(key, 0) | (1 << v)
        reach = nxt
    lasts = reach.get((1 << n) - 1, 0)
    if ends is None:
        return n > 2 and bool(lasts & adj[start])
    return bool(lasts >> ends[1] & 1)


def joined(ell: int, gadgets: list[tuple[int, list[tuple[int, int]], tuple[int, ...]]]) -> list[int]:
    """Join K_ell to all gadgets and make all ports pairwise adjacent."""
    edges: list[tuple[int, int]] = []
    ports: list[int] = []
    n = ell
    for size, own, gports in gadgets:
        edges.extend((n + u, n + v) for u, v in own)
        ports.extend(n + p for p in gports)
        n += size
    edges.extend((u, v) for u in range(ell) for v in range(u + 1, n))
    edges.extend(itertools.combinations(ports, 2))
    return adjacency(n, edges)


_PROFILE_CACHE: dict[int, dict[tuple[int, bool], int]] = {}


def profiles(gadget: tuple[int, list[tuple[int, int]], tuple[int, ...]]) -> dict[tuple[int, bool], int]:
    """Minimum deletions in a gadget for each (portless-components, port-kept) signature."""
    size, edges, ports = gadget
    adj = adjacency(size, edges)
    pmask = sum(1 << p for p in ports)
    out: dict[tuple[int, bool], int] = {}
    for kept in range(1 << size):
        comps = components(adj, kept)
        key = (sum(1 for c in comps if not (c & pmask)), bool(kept & pmask))
        cost = size - bin(kept).count('1')
        out[key] = min(out.get(key, size + 1), cost)
    return out


def profiles_cached(g: tuple[int, list[tuple[int, int]], tuple[int, ...]]) -> dict[tuple[int, bool], int]:
    gid = id(g)
    if gid not in _PROFILE_CACHE:
        _PROFILE_CACHE[gid] = profiles(g)
    return _PROFILE_CACHE[gid]


def tough_joined(ell: int, gadgets: list[tuple[int, list[tuple[int, int]], tuple[int, ...]]]) -> Fraction:
    """Exact toughness of a joined graph (any separating set must contain K_ell)."""
    table: dict[tuple[int, bool], int] = {(0, False): 0}
    for g in gadgets:
        nxt: dict[tuple[int, bool], int] = {}
        prof = profiles_cached(g)
        for (c, f), cost in table.items():
            for (d, h), more in prof.items():
                key = (c + d, f or h)
                val = cost + more
                if val < nxt.get(key, 10**9):
                    nxt[key] = val
        table = nxt
    return min(
        Fraction(ell + cost, c + int(f))
        for (c, f), cost in table.items()
        if c + int(f) > 1
    )


def min_cut(n: int, x: dict[tuple[int, int], Fraction]) -> Fraction:
    """Exact Stoer-Wagner minimum cut weight."""
    w = [[Fraction(0)] * n for _ in range(n)]
    for (u, v), value in x.items():
        w[u][v] += value
        w[v][u] += value
    alive = list(range(n))
    best: Fraction | None = None
    while len(alive) > 1:
        weight = {v: Fraction(0) for v in alive}
        order: list[int] = []
        while weight:
            v = max(weight, key=lambda u: weight[u])
            last = weight.pop(v)
            order.append(v)
            for u in weight:
                weight[u] += w[v][u]
        best = last if best is None else min(best, last)
        a, b = order[-2], order[-1]
        for u in alive:
            w[a][u] += w[b][u]
            w[u][a] = w[a][u]
        alive.remove(b)
    if best is None:
        raise RuntimeError('min_cut called on graph with < 2 vertices')
    return best


def is_fractional_cycle(adj: list[int], x: dict[tuple[int, int], Fraction], total: Fraction | None = None) -> bool:
    n = len(adj)
    ok = all(0 <= v <= 1 and (adj[a] >> b & 1) for (a, b), v in x.items())
    ok = ok and (min_cut(n, x) == 2)
    if total is not None:
        return ok and sum(x.values()) == total
    return ok and all(sum(v for edge, v in x.items() if u in edge) == 2 for u in range(n))


def _edge_weights(pairs: str, value: Fraction | int) -> dict[tuple[int, int], Fraction]:
    return {(int(p[0]), int(p[1])): Fraction(value) for p in pairs.split()}


def point_m(ell: int, m: int) -> dict[tuple[int, int], Fraction]:
    theta = Fraction(4 * ell, m) - 1
    half = Fraction(1, 2)
    w0 = {**_edge_weights('02 04 15 24', half), **_edge_weights('16 25 34 36', 1)}
    w1 = {**_edge_weights('02 04 15 16 24 34 46', half), **_edge_weights('25 36', 1)}
    x: dict[tuple[int, int], Fraction] = {}
    for c in range(m):
        o = ell + 7 * c
        for k in range(ell):
            x[k, o + 5] = Fraction(1, 2 * ell)
            x[k, o + 3] = theta / (2 * ell)
        for edge in {**w0, **w1}:
            x[o + edge[0], o + edge[1]] = (1 - theta) * w0.get(edge, Fraction(0)) + theta * w1.get(edge, Fraction(0))
        for d in range(m):
            q = ell + 7 * d
            if c < d:
                x[o, q] = (1 - theta) / (2 * (m - 1))
            if c != d:
                x[min(o, q + 1), max(o, q + 1)] = (1 + theta) / (2 * (m - 1))
    return x


def point_l(ell: int, m: int) -> dict[tuple[int, int], Fraction]:
    inner = {
        **_edge_weights('27 37 46 56', 1),
        **_edge_weights('03 04 12 15 25 34', Fraction(1, 2)),
    }
    x: dict[tuple[int, int], Fraction] = {}
    ports: list[tuple[int, int]] = []
    for c in range(m):
        o = ell + 8 * c
        ports.extend(((c, o), (c, o + 1)))
        for k in range(ell):
            x[k, o] = x[k, o + 1] = Fraction(1, m)
        for (a, b), v in inner.items():
            x[o + a, o + b] = v
    for (c, p), (d, q) in itertools.combinations(ports, 2):
        if c != d:
            x[p, q] = Fraction(m - ell, 2 * m * (m - 1))
    return x


def point_split(ell: int) -> dict[tuple[int, int], Fraction]:
    k = 2 * ell + 1
    x: dict[tuple[int, int], Fraction] = {}
    for r in range(k):
        o = ell + 2 * r
        x[o, o + 1] = Fraction(1)
        q = ell + 2 * ((r + 1) % k)
        x[min(o, q), max(o, q)] = Fraction(1, 2)
        for a in range(ell):
            x[a, o + 1] = Fraction(1, ell)
    return x


def dual_value(adj: list[int], y: list[tuple[Fraction, set[int]]]) -> Fraction | None:
    for u in range(len(adj)):
        for v in range(u):
            if (adj[u] >> v & 1) and sum(c for c, s in y if (u in s) != (v in s)) > 1:
                return None
    return 2 * sum((c for c, _ in y), Fraction(0))


def chordal_order(adj: list[int]) -> list[int] | None:
    left = set(range(len(adj)))
    order: list[int] = []
    while left:
        found: int | None = None
        for v in left:
            nb = [u for u in left if adj[v] >> u & 1]
            if all(adj[a] >> b & 1 for a, b in itertools.combinations(nb, 2)):
                found = v
                break
        if found is None:
            return None
        order.append(found)
        left.remove(found)
    return order


def hybrid(ell: int, a: int, b: int) -> list[int]:
    return joined(ell, [GM] * a + [GP] * b)


def hybrid_tree_leaves(ell: int, a: int, b: int) -> int:
    adj = hybrid(ell, a, b)
    n = len(adj)
    k = set(range(ell))
    ports = [ell + 7 * c + p for c in range(a) for p in (0, 1)]
    ports.extend(ell + 7 * a + 2 * r for r in range(b))
    bags = [k | set(ports)]
    links: list[tuple[int, int]] = []
    for c in range(a):
        o = ell + 7 * c
        base = len(bags)
        for bag, parent in (((0, 1, 2, 4), 0), ((1, 2, 5), base), ((1, 4, 6), base), ((3, 4, 6), base + 2)):
            links.append((parent, len(bags)))
            bags.append(k | {o + x for x in bag})
    for r in range(b):
        o = ell + 7 * a + 2 * r
        links.append((0, len(bags)))
        bags.append(k | {o, o + 1})
    covered: set[tuple[int, int]] = set()
    for bag in bags:
        for u, v in itertools.combinations(sorted(bag), 2):
            if not (adj[u] >> v & 1):
                raise RuntimeError('non-clique bag in hybrid clique tree')
            covered.add((u, v))
    if len(covered) * 2 != sum(bin(x).count('1') for x in adj):
        raise RuntimeError('uncovered edge in hybrid clique tree')
    tree = adjacency(len(bags), links)
    for v in range(n):
        mask = sum(1 << i for i, bag in enumerate(bags) if v in bag)
        if len(components(tree, mask)) != 1:
            raise RuntimeError('disconnected vertex subtree in hybrid clique tree')
    return sum(1 for x in tree if bin(x).count('1') == 1)


def asteroidal(ell: int, a: int, b: int) -> int:
    adj = hybrid(ell, a, b)
    ys = [ell + 7 * c + x for c in range(a) for x in (3, 5)]
    ys.extend(ell + 7 * a + 2 * r + 1 for r in range(b))
    full = (1 << len(adj)) - 1
    for y in ys:
        comps = components(adj, full & ~(adj[y] | (1 << y)))
        others = sum(1 << z for z in ys if z != y)
        if not any((others & ~comp) == 0 for comp in comps):
            return 0
    return len(ys)


def witness(n: int) -> list[int]:
    if n == 10:
        return adjacency(10, PETERSEN)
    if n >= 7:
        edges = list(itertools.combinations(range(n - 3), 2))
        edges.extend((n - 3 + j, v) for j in range(3) for v in (0, j + 1))
        return adjacency(n, edges)
    parts = {3: [1, 1], 4: [1, 2], 5: [1, 1, 1], 6: [1, 1, 2]}[n]
    k = n - sum(parts)
    edges = [(u, v) for u in range(k) for v in range(u + 1, n)]
    o = k
    for p in parts:
        edges.extend(itertools.combinations(range(o, o + p), 2))
        o += p
    return adjacency(n, edges)


def census_blocks(text: str) -> list[tuple[int, int, list[str]]] | None:
    lines = text.rstrip('\n').split('\n')
    if not lines or lines[-1] != 'CENSUS CHECK: PASS':
        return None
    blocks: list[tuple[int, int, list[str]]] = []
    for line in lines[:-1]:
        m = re.match(r'n = (\d+) .* toughness above 1: (\d+)$', line)
        if m:
            blocks.append((int(m.group(1)), int(m.group(2)), []))
        elif line.startswith('    '):
            if not blocks:
                return None
            blocks[-1][2].append(line[4:])
        elif not re.match(r'(geng|nonham)\.c sha256 [0-9a-f]{64}$', line):
            return None
    return blocks


def valid_g6(g6: str, n: int) -> bool:
    bits = n * (n - 1) // 2
    if len(g6) != 1 + -(-bits // 6) or g6[0] != chr(63 + n) or any(not 63 <= ord(c) <= 126 for c in g6):
        return False
    tail = [ord(c) - 63 for c in g6[1:]]
    return not tail or (tail[-1] & ((1 << (6 * len(tail) - bits)) - 1)) == 0


def is_petersen(g6: str) -> bool:
    data = [ord(c) - 63 for c in g6]
    bits = [x >> (5 - i) & 1 for x in data[1:] for i in range(6)]
    pairs = [(u, v) for v in range(data[0]) for u in range(v)]
    edges = [p for p, b in zip(pairs, bits) if b]
    adj = adjacency(data[0], edges)
    cubic = all(bin(x).count('1') == 3 for x in adj)
    strong = all(bin(adj[u] & adj[v]).count('1') == (1 - (adj[u] >> v & 1)) for u, v in pairs)
    return data[0] == 10 and len(edges) == 15 and cubic and strong


def census_accepts(text: str) -> bool:
    blocks = census_blocks(text)
    if blocks is None or [b[0] for b in blocks] != list(range(3, 12)):
        return False
    if any(count != len(listed) for _, count, listed in blocks):
        return False
    listed = [(n, x) for n, _, xs in blocks for x in xs]
    if len(listed) != 1 or listed[0][0] != 10:
        return False
    fields = listed[0][1].split(' ')
    return (
        len(fields) == 4
        and fields[:3] == ['W', '4', '3']
        and valid_g6(fields[3], 10)
        and is_petersen(fields[3])
    )


def degrees(n: int, edges: list[tuple[int, int]]) -> list[int]:
    deg = [0] * n
    for u, v in edges:
        deg[u] += 1
        deg[v] += 1
    return deg


def counts(
    n: int,
    edges: list[tuple[int, int]],
    gray: list[tuple[int, int]],
    cut: list[tuple[int, int]],
) -> tuple[int, int, int, int, int]:
    deg = degrees(n, edges)
    adj = adjacency(n, [e for e in edges if e not in cut])
    low = sum(1 << v for v in range(n) if deg[v] <= 2)
    comps = components(adj, (1 << n) - 1)
    r = sum(1 for c in comps if c & low)
    touched = {v for e in cut for v in e}
    f = sum(1 for g in gray if touched & set(g))
    lam = sum(1 for e in cut for v in e if deg[v] == 1)
    return r, len(comps) - r, f, lam, 2 * len(cut) + f


def caterpillar(leaves: int) -> tuple[int, list[tuple[int, int]], list[tuple[int, int]], list[tuple[int, int]]]:
    b = leaves - 2
    edges = [(i, i + 1) for i in range(b - 1)]
    gray: list[tuple[int, int]] = []
    cut = list(edges)
    n = b
    ends = [0, 0, 0] if b == 1 else ([0] + list(range(b)) + [b - 1])
    for v in ends:
        leaf, x1, x2 = n, n + 1, n + 2
        n += 3
        edges.extend(((leaf, x1), (x1, x2), (x2, v)))
        gray.append((x1, x2))
        cut.append((x2, v))
    return n, edges, gray, cut


def leaf_path(n: int, edges: list[tuple[int, int]]) -> tuple[int, list[int]]:
    deg = degrees(n, edges)
    nb: list[list[int]] = [[] for _ in range(n)]
    for u, v in edges:
        nb[u].append(v)
        nb[v].append(u)
    best: tuple[int, list[int]] | None = None
    for s in range(n):
        if deg[s] != 1:
            continue
        prev: dict[int, int | None] = {s: None}
        todo = [s]
        for v in todo:
            for w in nb[v]:
                if w not in prev:
                    prev[w] = v
                    todo.append(w)
        for t in range(n):
            if deg[t] == 1 and t != s:
                path: list[int] = []
                cur: int | None = t
                while cur is not None:
                    path.append(cur)
                    cur = prev[cur]
                score = sum(1 for v in path if deg[v] > 2)
                if best is None or score > best[0]:
                    best = (score, path)
    if best is None:
        raise RuntimeError('tree has fewer than two leaves')
    return best


def main() -> None:
    e = Emitter()

    # 1. Exact Box 1 Petersen check
    run_instant_witness_box()
    pet_adj = adjacency(10, PETERSEN)
    pet_tau = toughness(pet_adj)
    pet_ham = hamiltonian(pet_adj)
    e.check('petersen_box1', pet_tau == Fraction(4, 3) and not pet_ham)
    e.emit('petersen_tau', pet_tau, note='Exact Petersen toughness via subset search')

    # 2. Gadgets M and L + joined toughness cross-check
    m_adj, l_adj = adjacency(7, M_EDGES), adjacency(8, L_EDGES)
    pm, pl = profiles(GM), profiles(GL)
    e.check(
        'gadgets_m_l',
        len(M_EDGES) == 12
        and len(L_EDGES) == 12
        and not hamiltonian(m_adj, (0, 1))
        and not hamiltonian(l_adj, (0, 1))
        and max(k[0] for k in pm) == 2
        and all(3 * k[0] <= 2 * v for k, v in pm.items())
        and max(k[0] for k in pl) == 2
        and all(2 * k[0] <= v for k, v in pl.items()),
    )
    e.check(
        'joined_toughness_agrees_with_subsets',
        all(
            tough_joined(ell, g) == toughness(joined(ell, g))
            for ell, g in (
                (1, [GP] * 3),
                (1, [GM] + [GP] * 2),
                (2, [GP] * 5),
                (3, [GP] * 7),
            )
        ),
    )

    # 3. Two-port family checks + exact extremal orders
    gl_targets = {
        1: (3, Fraction(3, 2)),
        2: (5, Fraction(2)),
        3: (7, Fraction(31, 15)),
    }
    gl_records: dict[int, tuple[int, Fraction]] = {}
    for ell, (m, expected_t) in gl_targets.items():
        t_val = tough_joined(ell, [GL] * m)
        order_val = ell + 8 * m
        e.check(f'gl_{ell}_{m}', t_val == expected_t)
        gl_records[ell] = (order_val, t_val)
    e.emit('gl_1_3_order', gl_records[1][0], note='Order of G(L; 1, 3)')
    e.emit('gl_2_5_order', gl_records[2][0], note='Order of G(L; 2, 5)')
    e.emit('gl_3_7_order', gl_records[3][0], note='Order of G(L; 3, 7)')
    e.emit('gl_3_7_tau', gl_records[3][1], note='Toughness of G(L; 3, 7)')

    gm_ok = all(
        tough_joined(ell, [GM] * m) == Fraction(ell + 3 * m, 2 * m + 1)
        for ell in range(2, 6)
        for m in (1, 2, 2 * ell + 1, 4 * ell + 1)
    )
    frac_ok = all(
        (ell + 7 * (4 * ell + 1)) + Fraction(1, 4) == Fraction(29 * (4 * ell + 1), 4)
        and Fraction(ell + 3 * (4 * ell + 1), 2 * (4 * ell + 1) + 1) == Fraction(13 * ell + 3, 8 * ell + 3)
        and Fraction(13, 8) - Fraction(13 * ell + 3, 8 * ell + 3) == Fraction(15, 8 * (8 * ell + 3))
        for ell in (2, 10, 100, 1000)
    )
    split_ok = all(
        tough_joined(ell, [GP] * (2 * ell + 1)) == Fraction(3 * ell, 2 * ell + 1)
        and Fraction(10 * ell + 5, 2) == 5 * ell + 2 + Fraction(1, 2)
        for ell in range(1, 7)
    )
    e.check('gm_and_split_families', gm_ok and frac_ok and split_ok)

    # 4. Subtour LP primal & dual checks
    dual_m = [
        (Fraction(a, 8), {int(d) for d in s})
        for a, s in (
            (3, '0'), (2, '1'), (3, '2'), (4, '3'), (3, '4'), (5, '5'),
            (4, '6'), (1, '25'), (1, '36'), (1, '346'), (1, '123456'), (1, '0123456'),
        )
    ]
    subtour_m_primal = all(
        is_fractional_cycle(joined(ell, [GM] * m), point_m(ell, m))
        for ell in (1, 2, 3)
        for m in range(2 * ell + 1, 4 * ell + 1)
    )
    subtour_m_dual = all(
        dual_value(
            joined(ell, [GM] * m),
            [(c, {ell + 7 * k + d for d in s}) for k in range(m) for c, s in dual_m],
        ) == Fraction(29 * m, 4)
        for ell in (1, 2, 3)
        for m in range(1, 7)
    )
    subtour_l_primal = all(
        is_fractional_cycle(joined(ell, [GL] * m), point_l(ell, m))
        for ell in (1, 2, 3)
        for m in range(2 * ell + 1, 2 * ell + 4)
    )
    subtour_split = all(
        is_fractional_cycle(
            joined(ell, [GP] * (2 * ell + 1)),
            point_split(ell),
            Fraction(5 * ell + 2) + Fraction(1, 2),
        )
        and dual_value(
            joined(ell, [GP] * (2 * ell + 1)),
            [
                (c, {ell + 2 * r + d for d in s})
                for r in range(2 * ell + 1)
                for c, s in ((Fraction(3, 4), (1,)), (Fraction(1, 4), (0,)), (Fraction(1, 4), (0, 1)))
            ],
        ) == Fraction(5 * ell + 2) + Fraction(1, 2)
        for ell in range(1, 6)
    )
    e.check('subtour_primal_dual', subtour_m_primal and subtour_m_dual and subtour_l_primal and subtour_split)

    # 5. Hybrid chordal family H(l, a, b), 3 <= L <= 14 -> Table 1
    best_hybrid: dict[int, list[tuple[Fraction, int, int, int, int]]] = {}
    for ell in range(1, 8):
        for a in range(0, 2 * ell + 2):
            b = 2 * ell + 1 - a
            t_val = tough_joined(ell, [GM] * a + [GP] * b)
            best_hybrid.setdefault(2 * a + b, []).append((t_val, -(ell + 7 * a + 2 * b), ell, a, b))

    hybrid_entries: list[tuple[int, int, int, int, int, Fraction]] = []
    for leaf in range(3, 15):
        t_val, neg_ord, ell, a, b = max(best_hybrid[leaf])
        order_val = -neg_ord
        e.check(
            f'hybrid_L{leaf}',
            hybrid_tree_leaves(ell, a, b) == leaf
            and asteroidal(ell, a, b) == leaf
            and chordal_order(hybrid(ell, a, b)) is not None,
        )
        hybrid_entries.append((leaf, ell, a, b, order_val, t_val))

    e.check(
        'hybrid_small_exhaustive_nonham',
        not any(hamiltonian(hybrid(*h)) for h in ((1, 0, 3), (1, 1, 2), (2, 0, 5), (3, 0, 7))),
    )
    h241 = [row for row in hybrid_entries if row[0] == 9][0]
    e.emit('h241_leafage', h241[0], note='Leafage of H(2,4,1)')
    e.emit('h241_order', h241[4], note='Order of H(2,4,1)')
    e.emit('h241_tau', h241[5], note='Toughness of H(2,4,1)')

    hybrid_rows: list[str] = []
    for i in range(6):
        l_row = hybrid_entries[i]
        r_row = hybrid_entries[i + 6]
        ltau = str(l_row[5].numerator) if l_row[5].denominator == 1 else f'{l_row[5].numerator}/{l_row[5].denominator}'
        rtau = str(r_row[5].numerator) if r_row[5].denominator == 1 else f'{r_row[5].numerator}/{r_row[5].denominator}'
        hybrid_rows.append(
            f'{l_row[0]} & $({l_row[1]},{l_row[2]},{l_row[3]})$ & {l_row[4]} & ${ltau}$ & '
            f'{r_row[0]} & $({r_row[1]},{r_row[2]},{r_row[3]})$ & {r_row[4]} & ${rtau}$\\\\'
        )
    e.emit_table('hybrid_table', '\n'.join(hybrid_rows))

    # 6. Small orders brute-force (n=3..6) + witnesses (n=3..11) + census.out (n=3..11)
    expected_tau = {3: '1/2', 4: '1/2', 5: '2/3', 6: '2/3', 7: '1', 8: '1', 9: '1', 10: '4/3', 11: '1'}
    for n, val_s in expected_tau.items():
        adj = witness(n)
        e.check(f'witness_n{n}', toughness(adj) == Fraction(val_s) and not hamiltonian(adj))

    bf_best: dict[int, Fraction] = {}
    for n in range(3, 7):
        pairs = list(itertools.combinations(range(n), 2))
        for bits in range(1 << len(pairs)):
            adj = adjacency(n, [p for i, p in enumerate(pairs) if bits >> i & 1])
            if len(components(adj, (1 << n) - 1)) > 1 or hamiltonian(adj):
                continue
            t_cur = toughness(adj)
            if t_cur is not None:
                bf_best[n] = max(bf_best.get(n, Fraction(0)), t_cur)
    e.check('bruteforce_n3_to_6', [str(bf_best[n]) for n in range(3, 7)] == ['1/2', '1/2', '2/3', '2/3'])

    census_text = Path('cert/census.out').read_text(encoding='utf-8')
    w_line = '    W 4 3 ICOf@pSb?\n'
    s10_line = 'attained by 1 toughness above 1: 1\n'
    s11_line = 'attained by 9374 toughness above 1: 0\n'
    bad_variants = [
        census_text.replace(w_line, w_line + '    W 5 4 ICOf@pSb?\n'),
        census_text.replace(s10_line, s10_line.replace(': 1', ': 2')),
        census_text.replace(s11_line, s11_line.replace(': 0', ': 1')),
        census_text.replace(w_line, '').replace(s11_line, s11_line.replace(': 0', ': 1') + w_line),
        census_text.replace(w_line, '    W 4 3 ICOf@pSb\n'),
        census_text.replace(w_line, '    W 4 3 ICOf@pSb?x\n'),
        census_text.replace(w_line, '    W 4 3 ICOf@pSb? x\n'),
        census_text.replace(w_line, '    W 5 4 ICOf@pSb?\n'),
    ]
    e.check('census_out_valid', census_accepts(census_text) and all(not census_accepts(v) for v in bad_variants))

    c_rows = re.findall(
        r'^n = (\d+) connected (\d+) non-Hamiltonian (\d+) .*?largest toughness (\S+) attained by (\d+)',
        census_text,
        re.M,
    )
    e.check('census_rows_8', len(c_rows) == 8 and [r[3] for r in c_rows] == ['1/2', '1/2', '2/3', '2/3', '1', '1', '1', '4/3'])
    census_tex_rows: list[str] = []
    n10_conn = 0
    for n_s, conn_s, nh_s, tau_s, att_s in c_rows:
        conn_i, nh_i, att_i = int(conn_s), int(nh_s), int(att_s)
        if int(n_s) == 10:
            n10_conn = conn_i
        census_tex_rows.append(
            f'{n_s} & {format_tex_int(conn_i)} & {format_tex_int(nh_i)} & ${tau_s}$ & {format_tex_int(att_i)}\\\\'
        )
    e.emit_table('census_table', '\n'.join(census_tex_rows))
    e.emit('n10_connected', n10_conn, note='Total connected isomorphism classes of order 10 from cert/census.out')

    m11 = re.search(
        r'^n = 11 .*?: (\d+) non-Hamiltonian (\d+) largest toughness (\S+) attained by (\d+)',
        census_text,
        re.M,
    )
    if m11 is None:
        raise RuntimeError('missing n=11 summary line in cert/census.out')
    n11_tested, n11_nonham, n11_attained = int(m11.group(1)), int(m11.group(2)), int(m11.group(4))
    e.check('census_n11_tau1', m11.group(3) == '1')
    e.emit('n11_tested', n11_tested, note='2-connected min-degree >= 3 graphs of order 11 in cert/census.out')
    e.emit('n11_nonham', n11_nonham, note='Non-Hamiltonian tested graphs of order 11 in cert/census.out')
    e.emit('n11_attained', n11_attained, note='Order-11 graphs attaining toughness 1 in cert/census.out')

    time_text = Path('cert/census-time.txt').read_text(encoding='utf-8')
    tm = re.search(
        r'wall time (\d+) s, CPU time of the generator processes (\d+) s, on Darwin arm64 with (\d+) logical CPUs, (\d+) parallel parts',
        time_text,
    )
    if tm is None:
        raise RuntimeError('unexpected format in cert/census-time.txt')
    e.emit('census_wall_s', int(tm.group(1)), note='Recorded geng wall time in cert/census-time.txt')
    e.emit('census_cpu_s', int(tm.group(2)), note='Recorded geng CPU time in cert/census-time.txt')
    e.emit('census_cpus', int(tm.group(3)), note='Logical CPUs reported in cert/census-time.txt')
    e.emit('census_parts', int(tm.group(4)), note='Parallel parts at order 11 reported in cert/census-time.txt')

    # 7. Discharging equality caterpillars (3..12 leaves), seeded random trees, threshold checks
    cat_ok = True
    for leaves in range(3, 13):
        n, edges, gray, cut = caterpillar(leaves)
        r, s, f, lam, q = counts(n, edges, gray, cut)
        cat_ok = cat_ok and ((r, s, len(cut), f, lam, q) == (leaves, leaves - 2, 2 * leaves - 3, leaves, 0, 5 * leaves - 6))
    e.check('caterpillars_3_to_12', cat_ok)

    rng = random.Random(1973)
    tested_trees = 0
    tree_ok = True
    for _ in range(4000):
        n = rng.randint(2, 24)
        edges = [(rng.randint(max(0, v - rng.randint(1, 5)), v - 1), v) for v in range(1, n)]
        deg = degrees(n, edges)
        gray: list[tuple[int, int]] = []
        used: set[int] = set()
        for edge in rng.sample(edges, len(edges)):
            if deg[edge[0]] == 2 and deg[edge[1]] == 2 and not (used & set(edge)):
                gray.append(edge)
                used.update(edge)
        black = [edge for edge in edges if edge not in gray]
        cut = [edge for edge in edges if rng.randint(1, 5) <= 2]
        if not cut:
            continue
        tested_trees += 1
        r, s, f, lam, q = counts(n, edges, gray, cut)
        b = sum(1 for d in deg if d > 2)
        lv = sum(1 for d in deg if d == 1)
        tree_ok = tree_ok and (
            r + s == len(cut) + 1
            and s <= r - 2
            and s <= b <= lv - 2
            and q <= 4 * r + s - 4 - lam
        )
        bcut = [edge for edge in black if edge in cut]
        if bcut:
            score, path = leaf_path(n, edges)
            on = {frozenset(edge) for edge in zip(path, path[1:])}
            b_on = [edge for edge in bcut if frozenset(edge) in on]
            b_off = [edge for edge in bcut if frozenset(edge) not in on]
            touched = {v for edge in bcut for v in edge}
            f_off = sum(1 for g in gray if frozenset(g) not in on and (touched & set(g)))
            adj = adjacency(n, [edge for edge in edges if edge not in bcut])
            low = sum(1 << v for v in range(n) if deg[v] <= 2)
            pmask = sum(1 << v for v in path)
            comps = components(adj, (1 << n) - 1)
            rr = sum(1 for comp in comps if comp & low)
            s_off = sum(1 for comp in comps if not (comp & low) and not (comp & pmask))
            qp = 2 * len(b_off) + len(b_on) + f_off
            tree_ok = tree_ok and (qp <= 4 * rr + s_off - 4 - 3 * bool(b_on))
            tree_ok = tree_ok and (s_off <= b - score <= max(0, lv // 2 - 2, lv - 7))
    e.check('random_trees_discharging', tree_ok and tested_trees > 3000)
    e.emit('random_trees_tested', tested_trees, note='Seeded random trees and cuts checked for discharging inequalities')

    thresh_ok = True
    for lv in range(2, 60):
        for c in range(2, 400):
            ham = min(5 * c - 7, 4 * c + lv - 7)
            con = min(5 * c - 5, 4 * c + lv - 5)
            off = max(0, lv // 2 - 2, lv - 7)
            tra = min(5 * c - 7, 4 * c + off - 5)
            thresh_ok = thresh_ok and (ham < 4 * c if lv <= 6 else Fraction(ham, c) <= 5 - Fraction(7, lv))
            thresh_ok = thresh_ok and (con < 4 * c if lv <= 4 else Fraction(con, c) <= 5 - Fraction(5, lv))
            thresh_ok = thresh_ok and (tra < 4 * c if lv <= 11 else Fraction(tra, c) <= 5 - Fraction(7, lv - 5))
    e.check('leafage_threshold_arithmetic', thresh_ok)

    # 8. Derive Lean & claim ledger summary counts dynamically from trust-boundary.json
    tb = json.loads(Path('trust-boundary.json').read_text(encoding='utf-8'))
    claims = tb.get('claims', [])
    main_claims = [c for c in claims if c.get('in_main')]
    main_lean = [c for c in main_claims if c.get('tier') == 'lean_kernel']
    given_claims = [c for c in main_lean if (c.get('external_hypothesis') or '').strip()]
    uncond_main = [c for c in main_lean if c not in given_claims]
    cert_main = [c for c in main_claims if c.get('tier') == 'cert_only']
    all_lean = [c for c in claims if c.get('tier') == 'lean_kernel']
    all_uncond_lean = [c for c in all_lean if not (c.get('external_hypothesis') or '').strip()]
    supp_claims = [c for c in claims if not c.get('in_main')]
    supp_lean = [c for c in supp_claims if c.get('tier') == 'lean_kernel']
    closure_count = len((tb.get('lean') or {}).get('closure_hashes') or {})

    e.emit('main_theorems_count', len(main_claims), note='Main theorems tracked in trust-boundary.json')
    e.emit('uncond_lean_count', len(uncond_main), note='Main theorems proved unconditionally in Lean 4')
    e.emit('given_lean_count', len(given_claims), note='Main theorems parameterized by HuangTheorem1_1')
    e.emit('cert_main_count', len(cert_main), note='Main theorems combining certificate search with partial Lean')
    e.emit('uncond_all_lean_count', len(all_uncond_lean), note='Unconditional Lean 4 claims across all tracked claims')
    e.emit('total_claims_count', len(claims), note='Total claims tracked in trust-boundary.json')
    e.emit('supp_claims_count', len(supp_claims), note='Supporting lemmas and propositions in trust-boundary.json')
    e.emit('supp_lean_count', len(supp_lean), note='Supporting lemmas and propositions proved unconditionally in Lean 4')
    e.emit('lean_modules_count', closure_count, note='Receipted closure modules in VerifyDraft2')
    e.emit_ratio('total_claim_ratio', len(all_lean), len(claims), note='Total Lean-kernel claims (unconditional plus conditional) out of all claims')

    if not all(c['ok'] for c in e.checks):
        bad = [c['name'] for c in e.checks if not c['ok']]
        raise RuntimeError(f'Exact computation checks failed: {bad}')

    e.save()


if __name__ == '__main__':
    main()
