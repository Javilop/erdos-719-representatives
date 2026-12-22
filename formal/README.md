# Two uses of the same extra group

[Article](../paper.pdf) · 22 December 2026. The [formal proof](Mixed.lean) gives a direct exchange in the mixed case of Section 11. Starting from the named incidences and separate local choices, it constructs a packing of size m+1. Identifying the forced incidences in Sections 7–11 remains a written argument.

## From the two assignments to the inputs of the theorem

In the mixed case, the extra pair has core abz and ends A,B. The second use forces all three owners of a,b,z to have directions xy. Its label is ABz since both A,B are ends outside xy. The original groups have labels abc and ABz. We have z distinct from c because otherwise the extra pair would touch the first group. All eight points x,y,a,A,b,B,c,z are distinct.

At owner U = xyaA the two requests have tips b,c and B,z respectively. Call the direction with tip b in the first request x. The other request has some tip t in direction y. Write v for the unused element of {B,z}. Thus the family contains X = xaAb and Y = yaAt. Each is local, so each individually has an avoiding choice at every position other than U. These are precisely the individual hypotheses called swap at the ordinary positions in Lean. No simultaneous choice is assumed.

## Short replacement for the mixed witness argument

Use yabc at the first original position, xAtv at the second, and abtv at the extra position. They all avoid both X and Y. Consider any row f from another position distinct from these three and U. It must avoid xyaA, xabc, xAtv and the triple aAb contained in the extra end abzA. If it touches X the only available face is xAb. Then it cannot contain a or y by xyaA, nor t by xAtv. Hence its only possible point of Y is A. Any row in the same position differs from f in at most one point and so avoids Y too. Choose one avoiding X. If no such f touched X in the first place, choose one avoiding Y. Now replace U by X,Y. The selected rows in different old positions still avoid each other. This gives m+1 rows directly.

## Scope

Mixed.lean proves Representatives.mixedExchange, from these local incidences and the product assumptions to a packing of cardinality m+1, in arbitrary ambient types and for any number m of positions. Even a clique of more than two options works at a foreign position. The identification of the labels and local requests above remains written. This file does not establish the entire covering theorem or other sections in Lean.

## Reproduction

Run in this directory with Lean 4.36.0 and Python 3.10 or later.

```sh
python3 -B controls.py
lake exe cache get Mathlib.Data.Finset.Card Mathlib.Data.Fintype.Card
lake build
bash ci/check.sh
```

The Python check uses one fresh point since two obstructing foreign ends have at most five points in their union, of which at least four belong to X or Y. It also checks two explicit six-to-seven exchanges. Seven relaxed hypotheses admit counterexamples to the local choice condition, including each of the four removed contact restrictions individually. These controls concern the local lemma alone.

The formal check inspects the axioms of 3 declarations in `Representatives`, reruns the original source, requires rejection of 2 changed conclusions and performs a fresh kernel replay. A rejected edit shows the original proof no longer establishes the modified statement.
