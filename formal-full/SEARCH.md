# A polynomial construction from the proof

The input gives every row, each position and the two representatives of every single. The labels of points can be replaced by integers using pairwise comparison of the input strings. Only the points appearing in the input family are needed. There is no search for a maximum packing.

The procedure below deliberately uses generous search bounds so its correctness can be checked directly against the local theorems. For practical checks, the earlier [Python construction](../checks/construct.py) exploits the specific cases in the article. Its execution is a separate check.

## Procedure

1. Encode the positions using [RepTwin](RepTwin.lean) and [RepGroups](RepGroups.lean). Write *S* for the marked singles and *P* for the pairs with cores and ends.
2. Enumerate at most three discarded singles, at most three discarded paired positions and at most four input rows to insert. Test `Trade` in [RepTrade](RepTrade.lean). It requires at most three discarded positions **in total** and exactly one more inserted row than discarded positions. Every retained paired position must have an end avoiding all inserted rows. If successful, pick any such end at each retained pair and return the resulting packing. `Trade.realize` proves its size. Exhausting this search proves `Stable` by `trade_search` in [RepSmall](RepSmall.lean).
3. Compute the owner sets, demands, label classes, hard sources and regular positions in [RepAnchors](RepAnchors.lean), [RepLabel](RepLabel.lean), [RepBoxes](RepBoxes.lean) and [RepPlan](RepPlan.lean). For each hard source *g*, scan `jobCandidates F S P g` in [RepJobPool](RepJobPool.lean). Take **any** valid choice with source *g*. It exists by `pick_job`. Put the choices in a set *V*. By `assemble_jobs` these choices form a plan. The two local purchases per hard source are now fixed by `own` in [RepBill](RepBill.lean).
4. Write *Q* for all triples on the support of the input. For each jointly paid class search subsets of *Q* of size at most eight for `Joint`. This check also enforces a cost at most twice the actual class size. For each regular position search subsets of size at most two for `Each` with the fixed plan *V*. The tests and existence proofs are in [RepSearch](RepSearch.lean). In particular the regular-position test checks every prescribed bill and has access to the already fixed local purchases.
5. Form the union of all purchases, the two initial faces per single and the core of each pair. The formula is `stage` in [RepAssemble](RepAssemble.lean). Its `assemble_stage` theorem proves the intermediate budget and all blocking and payment obligations for **every** successful set of local choices.
6. For each single search the empty set and all singleton subsets of *Q* for `Last`, using the intermediate union from step 5. Take any successful choice. Return the union including these last choices. Existence is `final_search`. Correctness is `assemble_last`, together with `Input.rest_eq` for the target in the original coordinates.

In steps 4 and 6 [RepTrim](RepTrim.lean) justifies restricting purchases to *Q* even when the ambient type is infinite. No step requires enumerating combinations of successful outputs at different positions. Local choices use only previously fixed stages.

## Size and running time

Let *f*, *s*, *p* count input rows, singles and paired positions. Set *v* = 4*f*, *q* = *v*³, and *B*(*k*,*n*) = (*k* + 1)(*n* + 1)ᵏ. The support has size at most *v*. The pool has size at most *q*. To scan subsets of size at most *k*, enumerate increasing index tuples of lengths 0 through *k* directly. There are at most *B*(*k*,*n*) candidates for an *n*-element set. These are mathematical candidate sets. Running a naive powerset implementation that materializes all subsets first would lose the time bound.

| Searches | Upper bound on candidates in all searches of that kind |
| --- | --- |
| Exchange test | *B*(3,*s*) *B*(3,*p*) *B*(4,*f*) |
| Assignment of helpers | 2*p*²*s*³*v*⁵ |
| Joint payments | *p* *B*(8,*q*) |
| Regular payments | *p* *B*(2,*q*) |
| Last payments | *s* *B*(1,*q*) |

[RepVolume](RepVolume.lean) defines `scans` by summing the sizes of these search spaces. Its `input_scan_bound` proves the sum is at most the displayed polynomial. The assignment candidates use one helper, three singles, five named points and one Boolean per fixed source. [RepBoxSize](RepBoxSize.lean) justifies the constant eight in the third search. The number of jointly paid classes is bounded by the number of paired positions.

For explicit lists, the remaining time argument is elementary. Rows and cores have constant size. Membership, intersections, subset checks and de-duplicating a union of polynomially many faces take polynomial time by direct list scans. Tests of `Ask` need only the two directions and the proposed tips. For `Served` one tests full representatives and the actual demands. For `Clears` one tests directions and support points. The equivalences `ask_iff`, `served_iff` and `clears_iff` justify these restrictions. The other tests use only the displayed finite inputs, their filters, or previously fixed finite choices. The number of nested loops per test is fixed independently of the input. Thus preprocessing, each candidate test and assembling the output all take polynomial time.

The formal statements concern candidate counts and mathematical correctness. The preceding list-implementation argument supplies the running-time conclusion. The definitions of the extremal numbers are used only in the corollaries.
