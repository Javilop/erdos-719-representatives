"""Independent finite checks of the local implications in Mixed.lean."""
from itertools import combinations

# The roles t and v stand for B and z, in either order.
U, P, Q, E = map(frozenset, ("xyaA", "xabc", "xAtv", "aAb"))
X, Y = map(frozenset, ("xaAb", "yaAt"))
D = U, P, Q, E


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def contacts(rows, left, right, diameter=True):
    # A two-row obstruction has each substitution feasible separately.
    l = [f for f in rows if len(f & left) >= 3 and len(f & right) <= 2]
    r = [g for g in rows if len(g & right) >= 3 and len(g & left) <= 2]
    return [(f, g) for f in l for g in r if len(f & g) >= 3 or not diameter]


def main():
    known = frozenset("xyaAbctv")
    # A touching pair against X and Y has union size <=5. At least 3+3-2=4
    # points of this union are known. One fresh symbol therefore suffices.
    pool = [frozenset(s) for s in combinations(sorted(known | {"*"}), 4)]

    def outside(excluded=None):
        return [s for s in pool if all(len(s & d) <= 2 for d in D if d != excluded)]

    ordinary = outside()
    check(not contacts(ordinary, X, Y), "opposite contacts in a foreign pair")
    check(all((s & Y) <= {"A"} for s in ordinary if len(s & X) >= 3),
          "the one-point conclusion failed")

    for z in "tv":
        # Representatives outside aA can be taken as bB and cz.
        B = "v" if z == "t" else "t"
        example = [
            [U], [frozenset("xyb" + B)], [frozenset("xyc" + z)],
            [P, frozenset("yabc")], [Q, frozenset("yAtv")],
            [E | {z}, frozenset("abtv")]]
        for i, group in enumerate(example):
            for f in group:
                check(len(f) == 4, "bad size")
                check(all(len(f & g) >= 3 for g in group), "loose group")
                check(all(len(f & g) <= 2 for prev in example[:i] for g in prev),
                      "not a product")
        selected = [X, Y] + [group[k] for group, k in zip(example[1:], (0, 0, 1, 0, 1))]
        check(len(selected) == len(example) + 1 and
              all(len(f & g) <= 2 for f, g in combinations(selected, 2)), "exchange")
    # Each omission permits a two-row obstruction under the relaxed assumptions.
    # This concerns the local lemma, not necessity in the full product theorem.
    counts = [len(contacts(outside(d), X, Y)) for d in D]
    check(counts == [3, 1, 1, 1], "shield controls")
    check(contacts(ordinary, X, Y, False), "near control")
    check(any(len(f & X) >= 3 and len(f & Y) <= 2 for f in ordinary), "first control")
    check(any(len(f & Y) >= 3 and len(f & X) <= 2 for f in ordinary), "second control")
    print(f"PASS: {len(ordinary)} foreign rows, 0 colliding pairs, "
          "2 six-to-seven examples, 7 hypothesis controls")


if __name__ == "__main__":
    main()
