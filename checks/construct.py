"""Polynomial packing or covering algorithm from the article.

Inputs are explicit, finite and use hashable point names. A paired group is
specified by its two four-sets, not by the core and its two end points.
"""
from collections import defaultdict
from itertools import combinations, product

S = frozenset


def need(ok, what):
    if not ok:
        raise ValueError(what)


def key(t):
    return tuple(sorted(map(repr, t)))


def meet(t, u):
    return len(t & u) >= 3


def independent(rows):
    return all(not meet(t, u) for t, u in combinations(rows, 2))


def faces(t):
    return S(t - {v} for v in t)


def read_data(rows, singles, representatives, pairs):
    family = S(map(S, rows))
    U = list(map(S, singles))
    E = list(map(S, representatives))
    G = [tuple(map(S, pair)) for pair in pairs]
    need(all(len(t) == 4 for t in family), "row size")
    need(len(E) == len(U), "one representative set per single")
    need(all(len(e) == 2 and e <= u for e, u in zip(E, U)), "bad representative")
    need(len(S().union(*E)) == 2 * len(E), "representatives overlap")
    need(all(len(g) == 2 and len(g[0] & g[1]) == 3 for g in G), "bad pair")
    groups = [(u,) for u in U] + G
    need(all(t in family for g in groups for t in g), "absent row")
    need(not any(meet(t, u) for g, h in combinations(groups, 2)
                 for t in g for u in h), "two different groups touch")
    return family, U, E, G


def check(family, U, E, G, answer):
    """Check a certificate against normalized, validated input.

    Recompute the exceptions solely from the defining conditions.
    """
    kind, paid, exceptions = answer
    m = len(U) + len(G)
    if kind == "packing":
        need(not exceptions, "packing with exceptions")
        need(len(paid) == m + 1 and paid <= family, "wrong packing")
        need(independent(paid), "packing has a contact")
        return
    need(kind == "cover", "bad certificate kind")
    need(len(paid) <= 3 * m and all(len(f) == 3 for f in paid), "bad face budget")
    expected = set()
    for i, j in combinations(range(len(U)), 2):
        t = E[i] | E[j]
        if (U[i] & E[j] and U[j] & E[i] and t in family
                and not any(meet(a, t) and meet(b, t) for a, b in G)):
            expected.add(t)
    need(exceptions == expected, "wrong exceptions")
    need(all(any(f <= t for f in paid) for t in family - exceptions), "uncovered")


def purchase(clauses, budget):
    """Select a face in each clause, with a constant budget of at most 8."""
    if not clauses:
        return set()
    if not budget:
        return None
    options = min(clauses, key=lambda a: (len(a), sorted(map(key, a))))
    for f in sorted(options, key=key):
        more = purchase([a for a in clauses if f not in a], budget - 1)
        if more is not None:
            return more | {f}
    return None


def solve(rows, singles, representatives, pairs, trace=None):
    """Return kind, certificate, exceptions. Empty exceptions give a full cover."""
    family, U, E, G = read_data(rows, singles, representatives, pairs)
    D = [u - e for u, e in zip(U, E)]
    H = [p & q for p, q in G]
    ends = [p ^ q for p, q in G]
    owner = {p: i for i, e in enumerate(E) for p in e}
    initial = {d | {v} for d, e in zip(D, E) for v in e}
    report = [] if trace is None else trace

    def finish(kind, cert, exc=S()):
        answer = kind, S(cert), S(exc)
        check(family, U, E, G, answer)
        return answer

    def blocked(extra, omit=-1):
        return [k for k, g in enumerate(G) if k != omit and
                all(any(meet(r, t) for t in extra) for r in g)]

    def augment(extra, drop=(), omit=-1):
        pack = list(extra) + [u for i, u in enumerate(U) if i not in drop]
        for k, g in enumerate(G):
            if k != omit:
                pack.append(next(r for r in g if not any(meet(r, t) for t in extra)))
        report.append(("augment", len(extra)))
        return finish("packing", pack)

    # Section 4. Store the rows in each local star, indexed by the tip.
    local = [{z: {} for z in d} for d in D]
    exc = set()
    for t in sorted(family, key=key):
        if initial & faces(t) or blocked([t]):
            continue
        singles_met = [i for i, u in enumerate(U) if meet(t, u)]
        if not singles_met:
            return augment([t])
        if len(singles_met) > 1:
            exc.add(t)
            continue
        i, = singles_met
        z, = t & D[i]
        tip, = t - U[i]
        local[i][z][tip] = t

    # Sections 5 and 6. Every request is checked before any extra-group use.
    assigned = [dict() for _ in G]
    for i, lists in enumerate(local):
        x, y = sorted(D[i], key=repr)
        seen = set()
        for u, v in product(lists[x], lists[y]):
            tips = S([u, v])
            if u == v or tips in seen:
                continue
            seen.add(tips)
            two = lists[x][u], lists[y][v]
            choices = blocked(two)
            if not choices:
                return augment(two, [i])
            k = min(choices, key=lambda j: (not E[i] <= H[j], j))
            need(i not in assigned[k], "ambiguous request")
            report.append(("I" if E[i] <= H[k] else "II", i, k))
            assigned[k][i] = tips, two

    # Partition the paired groups into blocks of at most four. Each block
    # will buy its cores and at most two other faces per group on average.
    classes = defaultdict(list)
    for k, h in enumerate(H):
        ids = S(owner[v] for v in h if v in owner)
        if len(ids) == 3 and all(D[i] == ends[k] for i in ids):
            classes[ids].append(k)
    blocks = []
    used = set()

    def join(block):
        need(len(block) <= 4 and len(set(block)) == len(block), "invalid block")
        need(not used.intersection(block), "extra group used twice")
        blocks.append(block)
        used.update(block)

    for ks in classes.values():
        if len(ks) >= 2 and H[ks[0]] & H[ks[1]]:
            report.append(("collect", len(ks)))
            join(ks)

    # Sections 8 to 11. Opposite arrows with distinct labels can also
    # be found by testing each pair of owners for four avoiding rows.
    for k, requests in enumerate(assigned):
        if k in used or len(requests) < 3:
            continue
        need(len(requests) == 3, "too many requests")
        i, j = next((i, j) for i, j in combinations(requests, 2)
                    if independent(requests[i][1] + requests[j][1]))
        four = requests[i][1] + requests[j][1]
        extras = blocked(four, k)
        if not extras:
            return augment(four, [i, j], k)
        other = extras[0]
        report.append(("extra", k, other))
        join([k, other])
    for k in range(len(G)):
        if k not in used:
            join([k])

    # The proof gives a feasible selection in each block. Enumerate the
    # constant-size choices directly instead of encoding the allocation table.
    paid = initial.copy()
    for block in blocks:
        clauses = []
        for k in block:
            paid.add(H[k])
            for h in H[k]:
                q = (H[k] - {h}) | ends[k]
                if not initial & faces(q):
                    clauses.append(faces(q))
            for i, (tips, _) in assigned[k].items():
                clauses.append(S(E[i] | {t} for t in tips))
        add = purchase(clauses, 2 * len(block))
        need(add is not None, "no local allocation")
        paid.update(add)
    for i, lists in enumerate(local):
        left = [t for d in lists.values() for t in d.values() if not paid & faces(t)]
        if left:
            choices = S.intersection(*(faces(t) for t in left))
            need(choices, "no final face")
            paid.add(min(choices, key=key))
    return finish("cover", paid, exc)
