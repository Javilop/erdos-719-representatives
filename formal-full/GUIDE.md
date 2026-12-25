# Reviewing the proof

Start with `checkMain` in [RepAudit](RepAudit.lean). The input is `F`, the singles `A`, the touching pairs `J`, and a marking function `mark`. Positions need not exhaust `F`. The function can take arbitrary values outside `A`. The exceptional set is tested only on actual input rows.

## Rows, products and exceptions

- [RepTwin](RepTwin.lean) and [RepInput](RepInput.lean) convert a pair of rows into its three-point intersection and two distinct ends. The two sides are recovered exactly. Different pairs remain distinct because equal encodings would share a row. Blocking is preserved in both directions.
- [RepGroups](RepGroups.lean) converts a single into the ordered pair of its representative and its remaining points. Union recovers the single, so the position count is unchanged. The equivalence `Input.excluded` includes both reciprocal incidences and the absence of a blocker.
- [RepTrade](RepTrade.lean) proves that a local insertion replacing at most three positions and increasing the count by one can be completed independently. `Stable` means that no such insertion exists. No theorem assumes stability at the input. [RepCriterion](RepCriterion.lean) first splits off the successful insertion case.
- [RepNear](RepNear.lean) treats the two faces on each single containing its direction pair. A row missed by them and touching the single contains both representatives and exactly one direction. Two such contacts force a union of disjoint representatives. Each contact supplies a direction belonging to the other representative pair. If no pair is blocked, this is precisely an allowed exception.
- [RepBlocked](RepBlocked.lean) checks a row touching both sides of a pair. It contains the core or it contains one of the three sets formed by deleting a core point and adding both ends. `Held` asks for coverage of all three such quadrilaterals, including ones absent from the input. The core itself costs one face.

## Requests and ordinary groups, Sections 4–6

A remaining row at single *i* has form *eᵢ* + *x* + *a*, with *x* a direction and *a* a fresh tip. Two local rows with different directions and different tips avoid one another. Each local row has an avoiding choice at every paired position and avoids every other single. If their two-row insertion fails, some pair admits no common choice. [RepRequest](RepRequest.lean) extracts opposite contacts on that pair.

[RepWitness](RepWitness.lean) and [RepForms](RepForms.lean) derive the two forms from those contacts. Form I has the whole representative in the core and the tips as ends. Form II has the directions as ends, one representative point in the core, and the other two core points as tips. Preference for form I depends only on the **unordered tip set**. In particular `Assigned` excludes every form I witness for that request, in either orientation.

The proof pays even for all potential form I obligations. A form II demand needs an actual request and no form I alternative. [RepAnchors](RepAnchors.lean) bounds the number of owners at a core by three. [RepPurchase](RepPurchase.lean) and [RepOrdinary](RepOrdinary.lean) cover the quadrilaterals and satisfy all required payments for at most two further faces whenever fewer than three demands remain. A full representative in the core is handled separately.

## Working in classes, Section 7

For three demands the three owners have the same direction pair. Each contributes exactly one core point. A label class groups positions on the same three owners. [RepBoxSize](RepBoxSize.lean) proves that specifying the first two anchors determines the position, since two core points together with a common end give a shared triple. Consequently each class has at most four positions.

When two positions share an anchor of owner *i*, pay for *i* using both possible anchors of owner *j*. In a two-position class each other owner needs just the shared anchor. In any larger class each of them may use both possible anchors of *i*. The costs are at most four or six, respectively. All quadrilaterals are already covered by initial faces. [RepBoxes](RepBoxes.lean) charges each class exactly once.

## Four simultaneous insertions, Sections 8–10

The remaining hard positions have three demands and no other position on the same owners sharing an anchor.

1. [RepTrio](RepTrio.lean) and [RepArrows](RepArrows.lean) extract the three oriented requests. If opposite arrows always agreed, the number with direction *x* would be even. In fact it is three. Lean checks the orientation cases directly and renames the owners.
2. With representatives *aA*, *bB*, *cC* and directions *xy*, the four rows are *xaAb*, *yaAc*, *ybBa*, *xbBc*. [RepChart](RepChart.lean) constructs an injection of the seven used points into the ground type. [RepExchange](RepExchange.lean) proves distinctness, mutual avoidance and availability for the exchange. Removing the first two singles and the original pair would leave a gain of one, unless another pair obstructs it. Each end of that pair is touched and each inserted row still avoids some end.
3. [RepProjection](RepProjection.lean) proves both obstructing ends belong to the seven points. Indeed a row touching one side and avoiding the other must contain the first end. The core may use outside points. Project it onto the seven named points. All required intersection counts are unchanged because the compared rows lie entirely on those points.
4. [RepPattern](RepPattern.lean) checks every projected core of size **at most three** and every admissible pair of distinct ends by `decide +kernel`. The conclusion groups the possibilities by the consequences needed in the proof. It does not import the paper's table or presume bounds on the ambient vertex set.
5. [RepExtra](RepExtra.lean) applies that conclusion. Two branches give forbidden form I witnesses for already assigned requests. A further possibility agrees at the third anchor in the same class and is excluded by isolation. The remaining possibilities are the two kinds of helper in [RepJobs](RepJobs.lean). In the second kind, interchanging the first two owners if necessary puts an anchor *a* at one end. Every end outside *xy* is an original anchor.

## Why helpers do not compete, Section 11

[RepEnds](RepEnds.lean) proves uniqueness within each kind of use. For the first kind the ends determine the two representative pairs and their mates. The source therefore has two specified core points and specified ends. For the second kind the helper core identifies the three owners and their common directions. An end outside those directions gives an anchor shared by any two candidate sources. Isolation forces equality.

The mixed case has two independent checks.

- **Exclusion after the improvement test.** [RepOverlap](RepOverlap.lean) identifies the second label and proves that the two source cores are disjoint. The additional core is *abz* and its ends are *A,B*. The second source has core *ABz*, with *z* different from *c*. [RepMixed](RepMixed.lean) combines the request at *aA* with tip *b* and the opposite direction in its second request. The new tip *t* belongs to the second core outside *aA*. A form I witness would contain the face *aAb*, already on the additional pair, whose core omits *A*. A form II witness would share two core points and a common end with one of the sources, but equality would contradict disjointness. Thus this request has no witness. `mixed_gain` obtains an improving insertion and a packing of size *m* + 1. Only after excluding such insertions does `Plan.helper_injective` assert injectivity.
- **Direct payment.** [RepPrimary](RepPrimary.lean) and [RepSecondary](RepSecondary.lean) charge one prescribed face at a helper. The first kind can support at most one ordinary demand and the second none. Neither can be a hard source or in a jointly paid class. [RepCombined](RepCombined.lean) also handles a putative use of each kind together. In the second source's coordinates the helper has core *A,B,c* and ends *a,b*. The first bill covers the quadrilateral missing *c*. The second bill *aAc* covers the one missing *B*. The face *bBc*, already bought at the second source, covers the one missing *A*. This is a variant of the direct-payment argument of Section 7.3 of the [single-positions supplement](https://github.com/Javilop/erdos-719/blob/2e577454d42a4a71a68e2b6ab1b24aa117c34656/supplements/single-positions/paper.pdf).

The main proof uses the direct route. Its verification of the exclusion route is separate. Neither relies on the earlier incidence assumptions in [Mixed.lean](../formal/Mixed.lean).

## Assembling the cover, Section 12

[RepPlan](RepPlan.lean) chooses one valid helper assignment per hard source. Each source buys two faces locally in [RepBill](RepBill.lean). [RepRegular](RepRegular.lean) includes prescribed payments in the two faces allowed at each ordinary helper. [RepTotal](RepTotal.lean) proves the partition identity for jointly paid, hard and regular groups. The combined cost beyond the cores is at most twice the number of pairs.

After all requests are paid, two remaining tips with different directions must be equal. Hence either every remaining row at a single has a common direction or all have a common tip. [RepLast](RepLast.lean) covers them with at most one further face per single. The two initial faces plus this last allowance cost at most three per single.

[RepChoices](RepChoices.lean) and [RepThree](RepThree.lean) prove the two exception-free special cases. With a common pair, remove that pair. For three singles, choose two points of each row outside its successor around a cycle. Two singles use the two differences. Empty and one-element cases are included.

[RepPieces](RepPieces.lean) and [RepApplication](RepApplication.lean) count the four faces per packed tetrahedron, prove disjointness of their shadows and partition all remaining triples as single pieces. Deletion of a minimum cover leaves a tetrahedron-free system on the same vertices. The extremal maximum is attained on that finite vertex set. The result is a partition with the claimed number and size bound.
