# Constructing and checking the certificates

Run `python3 -B checks/verify.py` from the repository root with Python 3.10 or later. No third-party packages are needed.

## Section 13

From this directory run the following in Python.

```python
from construct import solve
from choices import example, inputs

rows, singles, representatives, pairs = inputs(example())
trace = []
kind, cert, exceptions = solve(rows, singles, representatives, pairs, trace)
print(kind, len(cert), len(exceptions))  # cover 17 0
print(trace)  # includes the use of group 1 as an extra group for group 0
```

[construct.py](construct.py) accepts an explicit family of four-sets, a list of singles, their two-element representative sets in the same order, and a list of pairs. Each pair is given by both four-sets. Point labels must be hashable. Ordinary letters or integers work. Representatives have to be supplied and are validated for containment and pairwise disjointness. A supplied list for the trace records the intermediate choices.

The return value consists of a string, a set of four-sets or triples, and the exceptions. For `packing` the certificate has one more four-set than the number of groups. For `cover` each nonexceptional row contains a returned triple. The exceptions are exactly those in Section 2, whether incidentally covered or not. An empty set of exceptions gives a full cover. Neither certificate asserts that a packing is maximum. The returned object is checked directly against the input.

Sections 5 to 11 give an allocation for each block of at most four paired groups. The implementation searches these bounded blocks for valid payments, with at most eight choices of faces made in sequence. It checks all formal secondary blockers of each pair, including ones absent from the family. Larger packings are tested first as specified in Section 12.

## Scope of the checks

- [geometry.py](geometry.py) enumerates paired groups directly and then by completing free faces. The two tables must agree with Section 9. Two spare labels are supplied even though the five-point support permits at most one. A further test covers the mixed use in Section 11.
- [choices.py](choices.py) checks all joint binary label classes at their full possible demand, both uses of extra groups, two mixed cases and the maximum packing size in Section 13 by exhaustive search. It runs the algorithm on variants of the example.
- [controls.py](controls.py) runs the construction on every extension of five fixed products on six points and checks the answers by a second set of output tests. The products include one with reciprocal representatives. The negative tests alter the input, the cover, the exception set or the packing.
- [verify.py](verify.py) compares the output to [counts.txt](counts.txt) and repeats the controls with two explicit hash seeds.

The finite checks are supplementary. The general theorem is proved in the [article](../paper.pdf).
