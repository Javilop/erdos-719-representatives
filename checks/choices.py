"""Check the small allocations and operate the construction on examples."""
from itertools import combinations as choose, product
from construct import solve

S = frozenset


def verify(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def clauses(h, ends, bases):
    # The three secondary blockers Q.
    for a in h:
        target = (h - {a}) | ends
        if not any(b <= target for b in bases):
            yield {target - {z} for z in target}


def allow(e, tips):
    return {e | {z} for z in tips}


def lookup(conditions, budget):
    # Independent exhaustive enumeration of all allowed sets of faces
    # of the specified size. A smaller hitting set can be padded.
    cand = sorted(set.union(set(), *conditions), key=lambda t: sorted(t))
    return any(all(set(q) & opts for opts in conditions)
               for q in choose(cand, min(budget, len(cand))))


def patterns():
    reps = list(map(S, ("aA", "bB", "cC")))
    cores = [S(s) for s in product("aA", "bB", "cC")]
    total = 0
    for k in range(2, 5):
        for hs in choose(cores, k):
            if any(len(p & q) >= 2 for p, q in choose(hs, 2)):
                continue
            if len(hs[0] & hs[1]) == 0:
                verify(k == 2, "complement with further labels")
                continue
            bases = [S("xy") | {a} for a in "aAbBcC"]
            obligations = []
            for h in hs:
                obligations.extend(clauses(h, S("xy"), bases))
                obligations.extend(allow(e, h - e) for e in reps)
            verify(lookup(obligations, 2 * k), "collective payment")
            total += 1
    return total


def allocations():
    # All choices of tips for one form I and one form II request
    # at a single paired group with H=abz, ends xy, reps ab and zZ.
    for p, q in product("xy", "ab"):
        must = list(clauses(S("abz"), S("xy"), [S("xyz")]))
        must += [{S("ab" + p)}, {S("zZ" + q)}]
        verify(lookup(must, 2), "mixed single group")
    # Use 1, with and without a separate form II request.
    for mode in ("", "a", "b"):
        must = list(clauses(S("abd"), S("AB"), [S("ABd")] if mode else []))
        must.append({S("aAb")})
        if mode:
            must.append({S("dD" + mode)})
        verify(lookup(must, 2), "use 1")
    for tips in ("by", "ax", "ab"):
        must = list(clauses(S("ABc"), S(tips), []))
        must.append({S("aAc" if "a" in tips else "bBc")})
        verify(lookup(must, 2), "use 2")


def example():
    return (["xyaA", "xybB", "xycC", "xydD"], ["aA", "bB", "cC", "dD"],
            [("xabc", "yabc"), ("abdA", "abdB")],
            ["xaAb", "yaAc", "ybBa", "xbBc", "xcCb", "ycCa", "xyad"])


def inputs(spec):
    singles, reps, pairs, more = spec
    return singles + [v for g in pairs for v in g] + more, singles, reps, pairs


def check_example():
    data = inputs(example())
    family = list(map(S, data[0]))
    def independent(pack):
        return all(len(a | b) >= 6 for a, b in choose(pack, 2))
    cnt = sum(independent(p) for p in choose(family, 6))
    verify(cnt and not any(independent(p) for p in choose(family, 7)), "maximum")
    log = []
    kind, paid, exc = solve(*data, trace=log)
    verify(("extra", 0, 1) in log, "did not use extra group")
    verify(kind == "cover" and not exc, "example")
    print("Section 13: %d maximum packings of size 6, %d faces returned." %
          (cnt, len(paid)))


def family_tests():
    base, reps, _, extra = example()
    total = 0
    for g in [("abdA", "abdB"), ("abCA", "abCB"), ("ABcb", "ABcy"),
              ("ABca", "ABcx"), ("ABca", "ABcb"), ("ABcx", "ABcy")]:
        pairs = [("xabc", "yabc"), g]
        for mask in range(8):
            for ordering in (0, 1):
                order = [0, 1, 2] if not ordering else [2, 0, 1]
                rest = []
                for i in order:
                    old = extra[2*i:2*i+2]
                    if (mask >> i) & 1:
                        old = [t.translate(str.maketrans("xy", "yx")) for t in old]
                    rest.extend(old)
                trace = []
                solve(*inputs(([base[i] for i in order], [reps[i] for i in order],
                               pairs, rest)), trace=trace)
                total += 1
    # The use 1 auxiliary group itself has a form II request at a fourth single.
    more = extra[:6] + ["dDAa", "dDBb"]
    trace = []
    ans = solve(*inputs((base[:3] + ["dDAB"], reps, example()[2], more)), trace)
    verify(("extra", 0, 1) in trace and ("II", 3, 1) in trace and ans[0] == "cover",
           "fourth single")
    # Request of form I simultaneously with a request of form II.
    both = (["abuv", "xyzZ"], ["ab", "zZ"], [("abzx", "abzy")],
            ["abux", "abvy", "zZxa", "zZyb"])
    trace = []
    ans = solve(*inputs(both), trace)
    verify(ans[0] == "cover" and ("I", 0, 0) in trace and ("II", 1, 0) in trace,
           "overlap I and II")
    print("Construction on %d ordered/oriented auxiliary configurations and two mixed cases." % total)


if __name__ == "__main__":
    allocations()
    print("Both auxiliary uses and all %d joint label classes passed." % patterns())
    check_example()
    family_tests()
