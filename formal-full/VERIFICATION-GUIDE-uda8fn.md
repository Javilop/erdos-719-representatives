# Disjoint representatives: checking the running-time claim

Repository `Javilop/erdos-719-representatives`, commit `dd2e7332b645d5fe838b8aece04b0dbb34fa1b85`. EPAD row [uda8fn](https://erdosproblemaday.com/submission/uda8fn).

The verdict was raised to PARTIAL on 25 December. The update reads: "the existence statement is formally proved according to audited CI; the running-time claim is a written argument we did not read." This guide checks that written argument, `formal-full/SEARCH.md`, line by line. We found no gap. Sections 2–4 make the argument self-contained. Section 5 lists minor imprecisions, none of them an error. Section 6 records two independent checks.

## 1. The claim

From `paper.tex`, lines 93–98:

> **Theorem.** Given the groups and representatives above, one can construct, **in polynomial time in the explicit input**, either a packing of size m+1 or at most 3m faces covering F∖Bad.

The existence half is `checkMain` in `formal-full/RepAudit.lean`, already audited by EPAD. The time half needs two further facts, which `SEARCH.md` asserts and which we verify:

- **(A)** A fixed sequence of six finite searches always succeeds. Whatever it returns satisfies the conclusion of `checkMain`. This must hold for *every* successful choice at every step, with no backtracking.
- **(B)** Every search space has polynomially many candidates, and each candidate is tested in polynomial time on explicit lists.

Lean proves (A) and the candidate counts in (B). The per-test cost in (B) is the only part that is purely on paper, since Lean has no cost model. Section 4 gives it in full.

## 2. Input model

The input is a finite list F of f four-element rows, the singles A ⊆ F (s of them), the pairs J (p pairs of distinct touching rows of F) and, for each single t, a two-element mark(t) ⊆ t, with the marks pairwise disjoint. These are the hypotheses of `checkMain`. Point labels are replaced by integers 0,…,v−1 through pairwise comparison of the input strings.

Sizes:

- v ≤ 4f, where v is the number of points that occur. This is `support_size`.
- Rows in different positions share at most two points, so they are distinct. The two rows of a pair are distinct. Hence **s + 2p ≤ f**, and in particular s, p ≤ f.
- The pool Q consists of the triples on the support: |Q| = C(v,3) ≤ v³ = 64f³ =: q. This is `pool_size`.
- Each hypothesis of `checkMain` is a quantifier over at most f² pairs of rows, so the input can be validated in O(f²) set operations if desired. The theorem itself presumes valid input.

The encoding is S = `marked A mark`, the positions (mark t, t∖mark t), and P = `foldAll J`, the pairs as (core h₁∩h₂, ends h₁△h₂). It is computed in O(f) and justified by:

- `Input.attach` and `Groups.attach`: the encoded data form a `Product`;
- `Marks.count` and `Input.count`: #S = s and #P = p;
- `Input.rest_eq`: `target F S P = rest F A J mark`, which is exactly the set of rows that `checkMain` must cover.

## 3. The six steps, with the Lean theorem that discharges each one

Every theorem named below is in `formal-full/` at dd2e733. Each has a standard-axiom report in the audited run and in our rebuild (§6.1). The column "hypotheses" lists what the theorem assumes. Each assumption is established by an earlier step, so the chain closes.

| Step of SEARCH.md | Computation | Lean theorem (file) | Hypotheses and where they come from | Conclusion used |
|---|---|---|---|---|
| 1 | Encode S, P | `Input.attach`, `Groups.attach` (RepInput, RepGroups) | input hypotheses | `o : Product F S P` |
| 2 | Scan (I, J, A) ∈ `small 3 S × small 3 P × small 4 F` for `Trade` | `trade_search` (RepSmall) | none | ¬Stable ⇔ some candidate in the scanned set is a `Trade` |
| 2, success | Return A ∪ {owner i : i ∈ S∖I} ∪ {side g a_g : g ∈ P∖J}, where a_g is any end of g avoiding all of A | `Trade.realize` (RepTrade) | `o`, the found Trade | packing ⊆ F of size #S+#P+1. The proof picks a_g with `choose` from the `Trade.choose` field and uses `o.ss`, `o.sp`, `o.pp`, so **any** admissible a_g works. Each side is an original row, by `Twin.sides`. |
| 2, failure | — | `trade_search` | — | `s : Stable F S P` |
| 3 | For each g ∈ `hardSet`, scan `jobCandidates F S P g` for a job w with `w.src = g ∧ Valid F S P w`. Keep the first. | `pick_job` (RepJobPool) | `o`, `s`, g ∈ hardSet | such a w exists in the scanned list |
| 3 | Collect the chosen jobs into V | `assemble_jobs` (RepJobPool) | any function giving each hard g a valid job with source g | `Plan F S P V` |
| 4 | For each J ∈ `classes S P`, scan `small 8 (pool F)` for `Joint` | `joint_search` (RepSearch) | `o`, J ∈ classes | a successful C exists in the scanned set |
| 4 | For each g ∈ `regular F S P`, scan `small 2 (pool F)` for `Each … V g` | `regular_search` (RepSearch) | `o`, `Plan V` (step 3), g ∈ regular | a successful C exists in the scanned set |
| 5 | C₀ := `stage` = pre S ∪ (purchases of step 4) ∪ `localFaces V` ∪ {cores} | `assemble_stage` (RepAssemble) | `o`, `s`, `Plan V`, **every** class with some successful `joint`, **every** regular g with some successful `each` | `Budget C₀ (2s+3p) ∧ Settled F S P C₀` |
| 6 | For each i ∈ S, scan `small 1 (pool F)` for `Last F S P C₀ i` | `final_search` (RepSearch) | `o`, `Settled C₀` (step 5), i ∈ S | a successful A exists |
| 6 | Output C₀ ∪ ⋃ᵢ last(i) | `assemble_last` (RepAssemble) | `o`, `s`, step 5, every i with a successful `last` | `Covers (target F S P) (…)` and size ≤ 3(s+p) |

Why no backtracking is needed. `assemble_jobs` accepts any selection function. `assemble_stage` is quantified over arbitrary `joint` and `each` that succeed on their domains. `assemble_last` is quantified over an arbitrary successful `last`. So the first success found at each position can be kept. Values of `joint` and `each` outside `classes` and `regular` are never read, because `buys` takes `biUnion` over exactly those sets.

Two further points:

- Helpers never need a joint payment. `Valid.regular_helper` shows that the helper of a valid job lies in `regular`, so its bill is checked by `Each`.
- Restricting purchases to the pool loses nothing. `Budget.restrict`, `Done.restrict`, `Assists.restrict` and `Clears.restrict` (RepTrim) are used inside the three `*_search` proofs, so the existence statements are already about `small n (pool F)`, even when the type of points is infinite.

Therefore (A) holds: the six steps return a valid outcome on every valid input.

## 4. Cost

### 4.1 Candidate counts (Lean)

`small n X` is the union of the `powersetCard k X` for k ≤ n. By `small_bound`, its size is at most B(n,m) = (n+1)(m+1)ⁿ when #X ≤ m. Increasing index tuples enumerate it without materialising the power set. `scan_bound` and `input_scan_bound` (RepVolume) prove `scans F S P ≤ scanVolume #F #A #J`, where `scans` is the sum of the actual search-space sizes:

| Search | `scans` term (Lean) | Bound in `scanVolume` | Table in SEARCH.md |
|---|---|---|---|
| Exchange | #(small 3 S × small 3 P × small 4 F) | B(3,s)·B(3,p)·B(4,f) | same |
| Jobs | Σ over hardSet of #jobCandidates | p · (p·s³·v⁵·2) | 2p²s³v⁵, same |
| Joint | #classes · #(small 8 pool) | p · B(8,q) | same, with `classes_size` |
| Regular | #regular · #(small 2 pool) | p · B(2,q) | same |
| Last | #S · #(small 1 pool) | s · B(1,q) | same |

We recomputed these from the Lean source, and the table in SEARCH.md matches term by term. With s, p ≤ f, v = 4f and q + 1 ≤ 65f³ (for f ≥ 1):

- Exchange: B(3,s)B(3,p)B(4,f) ≤ 80(f+1)¹⁰
- Jobs: 2p²s³v⁵ ≤ 2048 f¹⁰
- Joint: p·B(8,q) ≤ 9·65⁸·f²⁵ ≈ 2.87·10¹⁵ f²⁵
- Regular: p·B(2,q) ≤ 3·65²·f⁷
- Last: s·B(1,q) ≤ 130 f⁴

So `scanVolume` ≤ 3·10¹⁵·f²⁵ for every f ≥ 1. We checked this numerically for 1 ≤ f ≤ 59 over the allowed (s,p). We also checked Σ_{i≤k} C(n,i) ≤ B(k,n) for n < 60 and k < 10.

### 4.2 Cost of one test (on paper, verified here)

Rows, cores and candidate face sets have constant size (≤ 5 points, ≤ 8 faces). After relabelling, an operation on such sets costs O(1). Membership in a list of N sets costs O(N). Every quantifier in the tested predicates is bounded by an explicit input list. Three of them are bounded only after the Lean equivalences `ask_iff`, `served_iff` and `clears_iff`, which we checked against the definitions:

- `Ask F S P i T` quantifies over x, y, a, b in the type. `ask_iff` restricts x, y to i.2 and a, b to T: 16 combinations.
- `Served F S P g C` quantifies over every T with `Need`. `served_iff` reduces it to "i ∈ S with i.1 ⊆ g.1 is paid on g.2" and "i ∈ demand g is paid on g.1∖i.1". This matches the definitions: `Need` forces T = g.2 (form I) or T = g.1∖i.1 (form II).
- `Clears F S P C i A` quantifies over x, a. `clears_iff` restricts x to i.2 and a to the support. Indeed `Remains` implies `AtTip`, whose `spot` is a row of F.

All other predicates are written in Lean with bounded quantifiers only. We checked each definition: `Touch`, `Avoid`, `Packing`, `Hits`, `Blocks`, `Blocked`, `Reciprocal`, `Exceptional` (RepBase); `Trade` (RepTrade); `Local`, `AtTip`, `Paid` (RepRequest); `FormI`, `FormII` (RepWitness); `Assigned`, `Need` (RepForms); `pre`, `quad`, `Held`, `members`, `heads`, `demand`, `Rich` (RepAnchors); `box`, `Popular` (RepLabel); `Done`, `crowded` (RepBoxes); `classes` (RepBoxSize); `Hard`, `Job`, `One`, `Two`, `Valid` (RepJobs); `Trio` (RepTrio); `hardSet`, `regular`, `localFaces` (RepPlan); `bill`, `own` (RepBill); `Assists` (RepRegular); `Budget` (RepBudget); `Remains` (RepLast); `Joint`, `Each`, `Last` (RepSearch); `stage` (RepAssemble).

Precompute once, in polynomial time:

| Table | Cost |
|---|---|
| `Blocked P t` for any 4-set t | O(p) per row |
| `AtTip F S P i x u` for all i ∈ S, x ∈ i.2, u in the support | O(s·2·v) entries × O(f + s + p) = O(f³) |
| `Ask` on two-element T | O(1) each from the AtTip table |
| `Assigned F S P g i` for all g ∈ P, i ∈ S | O(p·s·p) = O(f³) |
| `heads`, `demand`, `Rich`, `box`, `Popular`, `crowded`, `classes`, `Hard`, `hardSet`, `regular` | O(p·(ps + p²)) = O(f³) |
| `pre S` | 2s faces |

Cost of one candidate test, given the tables:

| Test | Cost |
|---|---|
| `Trade F S P I J A` (\|A\| ≤ 4) | A ⊆ F: O(f). Packing: O(1). Ordinary: ≤ 4s. Choose: ≤ 8p. Total **O(f)**. |
| `Valid F S P w` | Hard from table. help ∈ P: O(p). Trio: O(s). One/Two: O(1). Total **O(f)**. |
| `Joint F S P J C` (\|C\| ≤ 8, \|box\| ≤ 4 by `box_bound`) | per g: Held 3 × O(s), Served O(s). Total **O(f)**. |
| `Each F S P V g C` (\|C\| ≤ 2, \|localFaces V\| ≤ 2p) | Held O(s + p). Served O(s·p). Bills O(p). Total **O(f²)**. |
| `Last F S P C₀ i A` (\|A\| ≤ 1, \|C₀\| ≤ 2s+3p) | 2v pairs (x, a), each AtTip O(1) plus Hits O(f). Total **O(f²)**. |
| Output assembly | union of O(f) faces with duplicates removed: O(f²) |

### 4.3 Total

Summing candidates × test cost: exchange O(f¹¹), jobs O(f¹¹), joint O(f²⁶), regular O(f⁹), last O(f⁶), plus O(f³) precomputation. The input length is at least f, so the construction runs in time **O(f²⁶)**, which is polynomial in the explicit input. This proves (B) and with it the theorem's time claim.

### 4.4 Optional: a much smaller exponent (not needed for the claim)

The joint search can be restricted to a constant-size set of relevant faces. For g ∈ box J, let R_g consist of:

- the triples inside some `quad g a`, for a ∈ g.1 (3 quads of 4 points, so 12 triples);
- the faces `insert a i.1` with i ∈ S, i.1 ⊆ g.1 and a ∈ g.2;
- the faces `insert a i.1` with i ∈ demand g and a ∈ g.1∖i.1.

Put R = ⋃ R_g.

- `Done g C` depends only on C ∩ R_g and is monotone in C. `Held` reads only faces of C inside the quads, since `pre S` is fixed. By `served_iff`, `Served` reads only membership of the faces in the last two items.
- So if C passes `Joint`, so does C ∩ R, which has no more faces.
- At most one i has i.1 ⊆ g.1, because representatives are disjoint 2-sets and g.1 has three points. At most three i lie in demand g ⊆ heads g. So |R_g| ≤ 12 + 2 + 6 = 20, and |R| ≤ 80 because \|box J\| ≤ 4.

The joint search then has at most B(8,80) candidates per class, a constant, and the whole construction runs in O(f¹¹). This shortcut is not formalised. The guide does not depend on it.

## 5. Remarks on SEARCH.md (imprecisions, not errors)

1. The exchange bound B(3,s)B(3,p)B(4,f) also counts pairs (I,J) with \|I\|+\|J\| up to 6, which `Trade` rejects by its `bound` field. This only overcounts.
2. SEARCH.md lists the theorems for each step but not the hypothesis chain: `Stable` for `pick_job`, `assemble_stage` and `assemble_last`; `Plan` for `regular_search`; `Settled` for `final_search`. The table in §3 spells it out. It closes.
3. The polynomial has degree about 26. It is polynomial but useless in practice. §4.4 shows the degree drops to about 11 with a one-line monotonicity argument. A reader might want the degree stated.
4. The construction presumes valid input, as the theorem says. Validity can be checked in O(f²).
5. The historical `checks/construct.py` is a different, case-specific implementation. Nothing here depends on it, and SEARCH.md says the same.

## 6. Independent checks run on 25 December 2026

### 6.1 Local rebuild of the formal supplement

macOS arm64, Lean 4.36.0, and a locally built Mathlib at exactly `fc4f59e577fe` (the revision in `formal/lake-manifest.json`), with all dependency revisions matching. We ran `formal-full/verify.py --fresh` unchanged, after reading it. Output:

- `formal-full/SHA256SUMS` OK; pinned paper, archive checks, Lake lock and toolchain checked;
- 49 modules compiled with warnings as errors;
- "All 328 axiom reports passed". Every name used in §3 reports exactly `propext, Classical.choice, Quot.sound`: `trade_search`, `Trade.realize`, `pick_job`, `assemble_jobs`, `Valid.listed`, `joint_search`, `regular_search`, `final_search`, `assemble_stage`, `assemble_last`, `Budget.restrict`, `ask_iff`, `served_iff`, `clears_iff`, `box_bound`, `input_scan_bound`, `Input.rest_eq`, `Input.count`, `Marks.count`, `checkMain`;
- "All 75 altered signatures rejected on the proof lines";
- "Fresh replay of RepAudit passed".

A grep of the 49 sources finds no `sorry`, `admit`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` or `axiom` declaration.

### 6.2 Executable transcription of the six steps

We wrote a Python transcription of SEARCH.md, standard library only. Each predicate is copied from its Lean definition, with exactly the restrictions of `ask_iff`, `served_iff` and `clears_iff`. Every search scans in the order of §3. A separate checker tests the output against the **conclusion of `checkMain` only**: either a packing of F of size s+p+1, or triples covering every row that is not `Excluded`, with at most 3(s+p) of them.

- **Example of Section 13.** Ten points, four singles with common directions xy, two pairs and seven further rows, so m = ν = 6. The exchange test fails, which agrees with ν = 6 computed by brute force. Then:
  - `hardSet` = {core abc}, `regular` = {core abd}, `classes` = ∅;
  - the demands at abc come from the singles aA, bB, cC;
  - the job found has helper abd with ends AB, of the first kind (`One`), bill aAb ("aA + b" in the paper) and local purchases bBc and acC;
  - the output cover has 17 faces (≤ 18) and passes the checker.
- **Random products.** 3,000 unconstrained random products: 2,896 packings and 104 covers, all valid. 438 of them contain exceptional rows.
- **Stable products** (extra rows used by improving trades deleted until the exchange test fails, so that Steps 3–6 always run). 4,150 instances, every outcome a valid cover:
  - 159 with a hard source, where the job search and the helper bill were exercised;
  - 272 with a crowded class, where the joint search was exercised (using the pruning of §4.4, then checking `Joint` exactly on the chosen set);
  - 143 with exceptional rows.
  - Searches tested in the 3,150 structured instances: 1.36·10⁸ exchange candidates, 1.78·10⁵ job candidates, 2.8·10⁷ regular candidates, 5·10³ joint candidates.

No run failed. The searches never came back empty, so the existence theorems were confirmed on every instance. The tests also show that SEARCH.md's order of steps, the uniform choice rule and the definitions as transcribed fit together. They complement the Lean proof and do not replace it.

These scripts are not part of this repository.

## 7. Conclusion for the reviewer

The running-time claim follows from three facts:

1. Lean proves that each of six finite searches succeeds under hypotheses established by the previous steps, and that every combination of successful local choices gives a valid output (§3).
2. Lean proves a polynomial bound, of order f²⁵, on the total number of candidates (§4.1).
3. Each candidate test is a bounded-quantifier check on explicit lists. `ask_iff`, `served_iff` and `clears_iff` remove the only unbounded quantifiers, and each test costs O(f²) or less (§4.2).

Together these give a deterministic O(f²⁶)-time construction. We found no gap in SEARCH.md.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
