# Disjoint representatives in products of four-sets

[Full statement](RepAudit.lean) · [Proof guide](GUIDE.md) · [Search bounds](SEARCH.md) · [Paper](../paper.pdf) · [Workflow](../.github/workflows/full.yml)

This supplement proves the covering alternative of Section 2 in Lean 4.36.0, including the two principal corollaries and the Erdős–Sauer application. The input is a finite family of four-sets, any subfamily of singles and any collection of pairs of distinct touching rows. Rows in different positions must share at most two points. A representative is a two-element subset of its single. Representatives of different singles must be disjoint.

Write *m* for the number of singles plus the number of paired positions. Given those representatives, one gets either a packing of size *m* + 1 or a cover of the specified subfamily by at most 3*m* triples. The only possible exclusions are rows equal to the union of two representatives, with each single's remaining points meeting the other representative and with the row touching at most one side of every paired position.

### Where to start

All names are in `Representatives.Full`. [RepAudit.lean](RepAudit.lean) expands the hypotheses, the exceptions and both conclusions of `checkMain`. No intermediate witness, certificate or table is supplied as a hypothesis. The ground type requires decidable equality and may be infinite.

| Statement | File |
| --- | --- |
| `disjoint_representatives`, `full_bound`, `input_three_bound`, `input_common_bound` | [RepMain](RepMain.lean) |
| The four-row exchange and the extra position | [RepExchange](RepExchange.lean), [RepProjection](RepProjection.lean), [RepExtra](RepExtra.lean) |
| Distinct sources cannot compete after the improvement test | [RepEnds](RepEnds.lean), [RepMixed](RepMixed.lean) |
| Direct payment even if a helper were used both ways | [RepCombined](RepCombined.lean) |
| `erdos_sauer`, `erdos_three`, `erdos_common` | [RepApplication](RepApplication.lean) |
| Polynomial bound `input_scan_bound` and validity of arbitrary successful local choices | [RepVolume](RepVolume.lean), [RepAssemble](RepAssemble.lean) |

### Scope

If *m* equals the maximum packing size and there are no excluded rows, then τ ≤ 3ν. For at most three singles or any number containing a common pair of points, the proof constructs suitable representatives and requires no exception test. In the common-pair case the paired positions are unrestricted beyond the usual product conditions.

On the family of **all** tetrahedra of a finite simple triple system, the same hypotheses give a partition into complete pieces on three or four vertices. There are exactly |G| − 3ν pieces, at most the extremal number of a tetrahedron-free triple system on the same vertex set. These are sufficient conditions for a case of Erdős Problem 719. The general conjecture remains outside the proof.

Lean checks the cardinalities of the search spaces, the existence of successful choices at every step and the correctness of their assembly. [SEARCH.md](SEARCH.md) gives the running-time argument for explicit input. No machine-cost semantics or verification of the historical Python implementation is claimed. The optional examples in Sections 3 and 13 are outside this supplement, except that `oriented_marks` checks the implication from a supplied orientation in Section 3.

### Reproduce

From the repository root, use Python 3.10 or later and the toolchain named in [formal/lean-toolchain](../formal/lean-toolchain).

```sh
sha256sum --check SHA256SUMS
python3 -B checks/verify.py
cd formal
lake exe cache get Mathlib.Algebra.BigOperators.Group.Finset.Basic \
  Mathlib.Algebra.Order.BigOperators.Group.Finset \
  Mathlib.Data.Finset.Card Mathlib.Data.Finset.Powerset \
  Mathlib.Data.Finset.Union Mathlib.Data.Fintype.Fin \
  Mathlib.Data.Nat.Choose.Bounds
lake env python3 -B -u ../formal-full/verify.py --fresh
```

The verifier reuses the [Lake lock](../formal/lake-manifest.json) and checks [input hashes](inputs.sha256). It compiles 49 modules into a new temporary directory with warnings as errors, checks the axiom reports of all 328 named theorems, requires rejection of 75 altered signatures on the original proof lines, then runs `leanchecker -v --fresh RepAudit`. Omitting `--fresh` skips only the last step. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The finite projection uses kernel reduction. A failed mutation shows that this proof does not establish that altered statement.

### Provenance

Javi Lopez directed the work. OpenAI Codex (GPT-6) developed and checked the Lean proofs, scripts and exposition. A prior Claude reading of the written argument helped identify steps to spell out. No independent human verification is claimed.

The [18 December article](https://github.com/Javilop/erdos-719-representatives/tree/f379fbeb2433a459df1ae091fd00ac8e3a438429) supplies the theorem and the witness and exchange arguments. The [19 December single-positions paper](https://github.com/Javilop/erdos-719/blob/2e577454d42a4a71a68e2b6ab1b24aa117c34656/supplements/single-positions/paper.pdf) also treats direct payment for mixed use in Section 7.3. We give both checks here. The earlier [Lean mixed exchange](../formal/Mixed.lean) is preserved and is independent of this proof. The decomposition follows the counting argument also used in the [positive-radius project](https://github.com/Javilop/erdos-719/tree/51de82fa76b170504371463a2440525294898f28/supplements/positive-radius/formal-unique).

The new Lean files and verifier are available under the [Apache 2.0 licence](../formal/LICENSE-APACHE). The article and notes use the [data licence](../LICENSE-DATA).
