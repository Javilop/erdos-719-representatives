module

public import RepVolume

/-! Review interfaces. The first statement expands all assumptions, the exception set and both possible conclusions. The companion script challenges these proofs under deliberate changes of statement. -/

@[expose] public section
noncomputable section
namespace Representatives.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}

variable {mark : Row α → Row α}

variable {V : Row α} {G M : Family α}

variable {v₁ v₂ : Job α} {Z : Finset (Job α)} {φ : Pattern.Point ↪ α}

theorem explicit_outcome (p : Input F A J) (m : Marks A mark) :
    (∃ B ⊆ F, Packing B ∧ #B = #A + #J + 1) ∨
    ∃ C : Family α, (Faces C ∧ ∀ t ∈ F, ¬Excluded A J mark t → Hits C t) ∧ #C ≤ 3 * (#A + #J) := by
  rcases disjoint_representatives p m with r | ⟨C,c,d⟩
  · exact .inl r
  exact .inr ⟨C,⟨c.1,fun t h e => c.2 _ (mem_filter.mpr ⟨h,e⟩)⟩,d⟩

theorem checkMain (size : ∀ t ∈ F, #t = 4) (sub : A ⊆ F)
    (pair : ∀ g ∈ J, g.1 ∈ F ∧ g.2 ∈ F ∧ g.1 ≠ g.2 ∧ 3 ≤ #(g.1 ∩ g.2))
    (ss : ∀ r ∈ A, ∀ s ∈ A, r ≠ s → #(r ∩ s) ≤ 2)
    (sp : ∀ r ∈ A, ∀ g ∈ J, ∀ s ∈ ({g.1,g.2} : Family α), #(r ∩ s) ≤ 2)
    (pp : ∀ g ∈ J, ∀ h ∈ J, g ≠ h → ∀ r ∈ ({g.1,g.2} : Family α),
      ∀ s ∈ ({h.1,h.2} : Family α), #(r ∩ s) ≤ 2)
    (inside : ∀ t ∈ A, mark t ⊆ t) (two : ∀ t ∈ A, #(mark t) = 2)
    (apart : ∀ r ∈ A, ∀ s ∈ A, r ≠ s → Disjoint (mark r) (mark s)) :
    (∃ B ⊆ F, (∀ u ∈ B, ∀ v ∈ B, u ≠ v → #(u ∩ v) ≤ 2) ∧ #B = #A + #J + 1) ∨
    ∃ C : Family α, ((∀ q ∈ C, #q = 3) ∧
      ∀ t ∈ F, ¬((∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧
        ((u \ mark u) ∩ mark v).Nonempty ∧ ((v \ mark v) ∩ mark u).Nonempty ∧
        t = mark u ∪ mark v) ∧ ¬∃ g ∈ J, 3 ≤ #(t ∩ g.1) ∧ 3 ≤ #(t ∩ g.2)) →
        ∃ q ∈ C, q ⊆ t) ∧ #C ≤ 3 * (#A + #J) :=
  explicit_outcome (F := F) (A := A) (J := J) (mark := mark) ⟨size,sub,pair,ss,sp,pp⟩ ⟨inside,two,apart⟩

theorem checkBound (p : Input F A J) (m : Marks A mark) (h : ∀ t ∈ F, ¬Excluded A J mark t)
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  full_bound p m h n

theorem checkThree (p : Input F A J) (h : #A ≤ 3) (n : #A + #J = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F :=
  input_three_bound p h n

theorem checkCommon (p : Input F A J) (c : #D = 2) (l : ∀ t ∈ A, D ⊆ t)
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  input_common_bound p c l n

theorem checkErdos (h : G ⊆ V.powersetCard 3) (p : Input (tetrahedra V G) A J)
    (m : Marks A mark) (e : ∀ t ∈ tetrahedra V G, ¬Excluded A J mark t)
    (n : #A + #J = packingNumber (tetrahedra V G)) :
    ∃ C, ((∀ t ∈ C, t ⊆ V ∧ (#t = 3 ∨ #t = 4) ∧ t.powersetCard 3 ⊆ G) ∧
      ∀ q ∈ G, ∃! t, t ∈ C ∧ q ⊆ t) ∧ #C + 3 * packingNumber (tetrahedra V G) = #G ∧
      #C ≤ exThree V :=
  erdos_sauer h p m e n

theorem checkTrade (o : Product F S P) (d : Trade F S P I J A) :
    ∃ B ⊆ F, Packing B ∧ #B = #S + #P + 1 :=
  d.realize o

theorem checkWitness (o : Product F S P) (s : Stable F S P) (l : i ∈ S)
    (r : Ask F S P i T) : ∃ g ∈ P, Need F S P g i T :=
  s.witness o l r

theorem checkClass (o : Product F S P) (p : Popular S P J) :
    ∃ C, Budget C (2 * #(box S P J)) ∧ ∀ g ∈ box S P J, Done F S P g C :=
  box_budget o p

theorem checkExchange (c : Pattern.Chart F S P g i j k φ) (o : Product F S P)
    (p : g ∈ P) (s : Stable F S P) : ∃ h ∈ P, g ≠ h ∧ Pattern.Foreign φ h :=
  c.foreign o p s

theorem checkProjection (r : Pattern.Foreign φ g) (p : Pair F g) :
    ∃ d e, g.2 = ({d,e} : Pattern.Word).map φ ∧ Pattern.good (Pattern.projection φ g.1) d e :=
  r.classify p

theorem checkJob (o : Product F S P) (s : Stable F S P) (r : Hard F S P g) :
    ∃ z : Job α, z.src = g ∧ Valid F S P z :=
  Pattern.build_job o s r

theorem checkMixed (o : Product F S P) (s : Stable F S P)
    (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) : False :=
  no_mixed o s p q u v e

theorem checkGain (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) :
    (∃ I J A, Trade F S P I J A) ∧ ∃ B ⊆ F, Packing B ∧ #B = #S + #P + 1 :=
  mixed_gain o p q u v e

theorem checkDirect (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (k : v₁.kind = false) (l : v₂.kind = true) (e : v₁.help = v₂.help)
    (a : bill v₁ ∈ C) (b : bill v₂ ∈ C) (d : own v₂ ⊆ C) : Done F S P v₂.help C :=
  mixed_done o p q k l e a b d

theorem checkUnique (p : Plan F S P Z) (o : Product F S P) (s : Stable F S P)
    (a : v₁ ∈ Z) (b : v₂ ∈ Z) (e : v₁.help = v₂.help) : v₁ = v₂ :=
  p.helper_injective o s a b e

theorem checkTotal (o : Product F S P) (s : Stable F S P) :
    ∃ C, Budget C (2 * #P) ∧ ∀ g ∈ P, Done F S P g C :=
  pair_budget o s

theorem checkScans (p : Input F A J) (m : Marks A mark) :
    scans F (marked A mark) (foldAll J) ≤ scanVolume #F #A #J :=
  input_scan_bound p m

theorem checkSearch :
    (¬ Stable F S P) ↔ ∃ I ∈ small 3 S, ∃ J ∈ small 3 P, ∃ A ∈ small 4 F, Trade F S P I J A :=
  trade_search

theorem checkLocal (o : Product F S P) (p : Plan F S P Z) (m : g ∈ regular F S P) :
    ∃ C ∈ small 2 (pool F), Each F S P Z g C :=
  regular_search o p m

theorem checkFinish {last : Part α → Family α} (o : Product F S P) (s : Stable F S P)
    (u : Budget C (2 * #S + 3 * #P) ∧ Settled F S P C)
    (v : ∀ i ∈ S, Last F S P C i (last i)) :
    Covers (target F S P) (C ∪ S.biUnion last) ∧ #(C ∪ S.biUnion last) ≤ 3 * (#S + #P) :=
  assemble_last o s u v

end Representatives.Full
