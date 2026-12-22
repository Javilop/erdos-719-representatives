# Disjoint representatives in products of four-sets

Javi Lopez · 18 December 2026

[Article (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Algorithm](checks/construct.py) · [Reproduction and scope](checks/README.md) · [GitHub Actions](https://github.com/Javilop/erdos-719-representatives/actions/workflows/verify.yml)

## Result

Two four-element sets touch if they have a triple in common. A packing contains no two touching sets. A cover consists of triples and must contain at least one triple from each four-set.

Suppose a packing of maximum size *m* comes with independent choices. Each position is either a single four-set or a pair of touching four-sets. Sets from different positions must avoid each other. We prove that **3*m* triples suffice** in particular in either of these cases.

- There are at most three single positions.
- All single positions contain the same two points. Their number is arbitrary, and the paired positions need not contain those two points.

The more general theorem uses two disjoint representatives per single and identifies the precise family excluded from its cover guarantee. It yields the corresponding case of [Erdős Problem 719](https://www.erdosproblems.com/719) when applied to all tetrahedra of a triple system with no exceptions. This is a partial result. The theorem does not impose a maximum number of rows through a triple.

In the key step, three requests reach a paired position after only two payments remain. Four simultaneous replacements would improve the packing unless a second pair intervenes. Section 11 proves that these second pairs can be used simultaneously. The example in Section 13 has four singles and a common contact not covered by the full-cover hypothesis of [the earlier product criterion](https://github.com/Javilop/erdos-719-packing-products/blob/59f0085b074d65cf6a99e7754d628c8174ec9879/paper.pdf) on the same presentation.

## Two uses of the same extra group

The [formal proof](formal/Mixed.lean) gives a direct exchange in the mixed case of Section 11. Starting from the named incidences and separate local choices, it constructs a packing of size m+1. Identifying the forced incidences in Sections 7–11 remains a written argument. See the [proof guide and reproduction commands](formal/README.md).

## Reproduction

Run the following command at the repository root with Python 3.10 or later. No third-party Python packages are required.

```sh
python3 -B checks/verify.py
```

The general proofs are written arguments. The programs reconstruct the table by two methods, test the allocations, check the outputs directly and reject invalid certificates. The Lean project checks the stated part of the proof. [SHA256SUMS](SHA256SUMS) lists the hashes of the release files other than the manifest itself.

## Attribution and licences

Javi Lopez directed the work and made extensive use of OpenAI Codex (GPT-6) for the mathematics, implementation, checks and writing. The paper cites the antecedents. See [sources](THIRD-PARTY-NOTICES.md), [Python licence](LICENSE) and [article and data licence](LICENSE-DATA).

The [formal directory](formal/) is licensed under [Apache 2.0](formal/LICENSE-APACHE). The article is unchanged.
