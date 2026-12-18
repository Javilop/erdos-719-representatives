"""Direct tests, including malformed input and corrupted output."""
from itertools import combinations as choose
from collections import Counter
from choices import example, inputs, verify
from construct import solve, check, read_data

S = frozenset


def negative():
    rejected = 0

    def reject(f, *args):
        nonlocal rejected
        try:
            f(*args)
        except ValueError:
            rejected += 1
            return
        raise RuntimeError("negative control accepted")

    rows, singles, reps, pairs = inputs(example())
    reject(solve, rows[1:], singles, reps, pairs)
    reject(solve, rows, singles, ["xa", "xb", "cC", "dD"], pairs)
    reject(solve, rows, singles, reps[1:], pairs)
    reject(solve, rows, singles, ["a1"] + reps[1:], pairs)
    reject(solve, rows, singles, reps, [("xabc", "abdB")])
    reject(solve, rows, singles, reps, [("xabc", "xabc")])
    reject(solve, rows + ["123"], singles, reps, pairs)
    reject(solve, rows, singles, reps, pairs + [("xaAb", "xyaA")])
    good = read_data(rows, singles, reps, pairs)
    _, paid, _ = solve(rows, singles, reps, pairs)
    t = S("xabc")
    reject(check, *good, ("cover", S(f for f in paid if not f <= t), S()))
    reject(check, *good, ("cover", paid | {S("wxyz")}, S()))
    reject(check, *good, ("cover", paid, {t}))
    reject(check, *good, ("cover", paid | {S([i, i+1, i+2]) for i in range(19)}, S()))
    reject(check, *good, ("packing", S(map(S, rows[:7])), S()))
    reject(check, *good, ("packing", S(map(S, rows[:6])), S()))
    reject(check, *good, ("packing", S([S("wx23")]) | S(map(S, rows[:6])), S()))
    reject(check, *good, ("other", paid, S()))
    return rejected


def full_extension_test():
    # For five specified products on six points, take every family
    # containing all displayed group members.
    data = [
        (["0123", "0145"], ["23", "45"], []),
        (["0123", "0145"], ["02", "14"], []),
        (["0123", "0145", "2345"], ["01", "45", "23"], []),
        (["0123"], ["02"], [("0145", "0245")]),
        ([], [], [("0123", "0124"), ("0345", "1345")]),
    ]
    freq = Counter()
    possible = list(map(S, choose("012345", 4)))
    for singles, reps, pairs in data:
        base = set(map(S, singles + [r for pair in pairs for r in pair]))
        left = [t for t in possible if t not in base]
        m = len(singles) + len(pairs)
        for mask in range(1 << len(left)):
            f = base | {t for i, t in enumerate(left) if (mask >> i) & 1}
            kind, c, exc = solve(f, singles, reps, pairs)
            if kind == "cover":
                verify(len(c) <= 3*m and all(len(q) == 3 for q in c), "budget")
                covered = {t for t in f if any(c0 == t - {z} for z in t for c0 in c)}
                verify(covered | exc == f, "invalid cover")
                # The second product is the only one with a reciprocal pair.
                expected = {S("0124")} & f if reps[0:1] == ["02"] and not pairs else set()
                verify(exc == expected, "exception set mismatch")
            else:
                verify(len(c) == m+1 and c <= f, "invalid packing")
                triples = [q - {p} for q in c for p in q]
                verify(len(set(triples)) == 4*(m+1), "duplicate packed face")
            freq["exception" if exc else kind] += 1
    print("All %d extensions of five fixed products: %d covers, %d with exceptions, %d packings."
          % (sum(freq.values()), freq["cover"], freq["exception"], freq["packing"]))


def small():
    verify(solve([], [], [], []) == ("cover", S(), S()), "empty")
    verify(solve(["abcd"], [], [], [])[0] == "packing", "no groups")
    verify(solve(["abcd", "abce", "abdf"], ["abcd"], ["ab"], [])[0] == "packing",
           "two-row augmentation")
    s, r, p, more = example()
    trace = []
    ans = solve(*inputs((s, r, p[:1], more)), trace)
    verify(("augment", 4) in trace and ans[0] == "packing", "four-row augmentation")


if __name__ == "__main__":
    small()
    full_extension_test()
    print("All %d negative controls rejected." % negative())
