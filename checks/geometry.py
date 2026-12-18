"""Two independent derivations of the extra groups in Section 9.

The first inspects pairs of four-sets. The second completes free faces.
A group has five points and contains at least four of the original eight,
since it contains two triples from rows intersecting in at most two points.
The search allows two spare points and identifies them in its output.
"""
from itertools import combinations as choose, product
from collections import defaultdict

S = frozenset
points = S("xyabcABCdD")
fixed = list(map(S, ["xyaA", "xybB", "xycC", "xabc", "yabc"]))
rows = list(map(S, ["xaAb", "yaAc", "ybBa", "xbBc"]))
table = {
    "12": [("aAB", "bc"), ("aAC", "bc"), ("aAd", "bc")],
    "13": [("abC", "AB"), ("abd", "AB")],
    "14": [("bBA", "ac")],
    "23": [("aAB", "bc")],
    "24": [("ABc", "xy"), ("ABc", "by"), ("ABc", "ax"), ("ABc", "ab")],
    "34": [("bBA", "ac"), ("bBC", "ac"), ("bBd", "ac")],
}


def require(ok, text):
    if not ok:
        raise RuntimeError(text)


def tag(i, j):
    return str(i + 1) + str(j + 1)


def independent_of_group(p):
    return all(len(p & a) <= 2 for a in fixed)


def brute():
    four = [S(s) for s in choose(points, 4)]
    pairs = [(p, q) for p, q in choose(four, 2) if len(p & q) == 3]
    ans = defaultdict(set)
    for p, q in pairs:
        if not (independent_of_group(p) and independent_of_group(q)):
            continue
        for i, j in choose(range(4), 2):
            x, y = rows[i], rows[j]
            if ((len(x & p) >= 3 > len(x & q) and len(y & q) >= 3 > len(y & p))
                    or (len(x & q) >= 3 > len(x & p) and len(y & p) >= 3 > len(y & q))):
                require(len((p | q) & S("dD")) <= 1, "two external points")
                ans[tag(i, j)].add((p & q, p ^ q))
    return ans, len(pairs)


def complete(u, v):
    if len(u & v) == 2:
        for z in points - u - v:
            yield u | {z}, v | {z}
    if len(u & v) == 1:
        for x, y in product(u - v, v - u):
            yield (u | v) - {y}, (u | v) - {x}


def by_faces():
    avail = [list(map(S, vs)) for vs in (
        ["aAb", "xAb"], ["aAc", "yAc"], ["bBa", "yBa"], ["bBc", "xBc"])]
    ans = defaultdict(set)
    for i, j in choose(range(4), 2):
        for s, t in product(avail[i], avail[j]):
            for p, q in complete(s, t):
                if (independent_of_group(p) and independent_of_group(q)
                        and len(q & rows[i]) < 3 and len(p & rows[j]) < 3):
                    ans[tag(i, j)].add((p & q, p ^ q))
    return ans


def orientation_tests():
    # Check every choice of one x-arrow per anchor.
    for arrows in product("bc", "ac", "ab"):
        visiting = dict(zip("abc", arrows))
        opposite = 0
        for p, q in choose("abc", 2):
            if (visiting[p] == q) == (visiting[q] == p):
                continue
            opposite += 1
            four = []
            for h in (p, q):
                other, = set("abc") - {h, visiting[h]}
                four.extend([S("x" + h + h.upper() + visiting[h]),
                             S("y" + h + h.upper() + other)])
            require(all(len(s & t) < 3 for s, t in choose(four, 2)), "opposite arrows")
        require(opposite % 2, "parity")


def mixed():
    # Section 11. The second isolated group can use the complementary
    # representative or a point in an entirely different representative set.
    total = 0
    for z in "Cd":
        for t in ("B", z):
            old = [S(r) for r in ("xyaA", "xabc", "yabc", "ab" + z + "A",
                                  "ab" + z + "B", "xAB" + z, "yAB" + z)]
            require(all(len(p & q) < 3 for p in old[1:3] for q in old[3:]), "group clash")
            left, right = S("xaAb"), S("yaA" + t)
            # Permit one additional fresh point in any proposed witness.
            extra = points | S("e")
            four = [S(r) for r in choose(extra, 4)
                    if all(len(S(r) & x) < 3 for x in old)]
            candidates = old[1:3], old[3:5], old[5:7]
            for p, q in list(candidates) + list(choose(four, 2)):
                if len(p & q) != 3:
                    continue
                total += 1
                for a, b in ((p, q), (q, p)):
                    require(not (len(a & left) >= 3 > len(b & left)
                                 and len(b & right) >= 3 > len(a & right)),
                            "mixed use admits a witness")
    return total


if __name__ == "__main__":
    actual, mult = brute()
    require(actual == by_faces(), "free-face reconstruction disagrees")
    normalized = {k: {(S("d" if v == "D" else v for v in h), tips) for h, tips in vs}
                  for k, vs in actual.items()}
    expected = {k: {(S(h), S(ends)) for h, ends in vs} for k, vs in table.items()}
    require(expected == normalized, "table mismatch")
    orientation_tests()
    print("Section 9: %d pairs before filtering, %d labelled cases, %d patterns." %
          (mult, sum(map(len, actual.values())), sum(map(len, expected.values()))))
    print("Two independent tables agree. All eight arrow patterns passed.")
    print("Mixed uses: %d candidate pairs checked, no witness." % mixed())
