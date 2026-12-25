module

public import RepMain

/-! Tetrahedral packing gives an actual partition of all triples into complete parts on three or four vertices. The same counting argument was used in the earlier positive-radius development. -/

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

variable {V : Row α} {G M : Family α}

def tetrahedra (V : Row α) (G : Family α) :=
  (V.powersetCard 4).filter fun t => t.powersetCard 3 ⊆ G

def shadow (M : Family α) := M.biUnion (powersetCard 3)

def pieces (G M : Family α) := M ∪ (G \ shadow M)

def Partition (V : Row α) (G C : Family α) :=
  (∀ t ∈ C, t ⊆ V ∧ (#t = 3 ∨ #t = 4) ∧ t.powersetCard 3 ⊆ G) ∧
  ∀ q ∈ G, ∃! t, t ∈ C ∧ q ⊆ t

theorem mem_tetra : t ∈ tetrahedra V G ↔ t ⊆ V ∧ #t = 4 ∧ t.powersetCard 3 ⊆ G := by
  rw [tetrahedra,mem_filter,mem_powersetCard,and_assoc]

theorem shadow_spec (s : M ⊆ tetrahedra V G) (p : Packing M) :
    shadow M ⊆ G ∧ #(shadow M) = 4 * #M := by
  refine ⟨?_,?_⟩
  · intro q e
    obtain ⟨_,i,j⟩ := mem_biUnion.mp e
    exact (mem_tetra.mp (s i)).2.2 j
  have d : (M : Set (Row α)).PairwiseDisjoint (powersetCard 3) := by
    intro t i u j n
    apply disjoint_left.mpr
    intro q a b
    obtain ⟨l,m⟩ := mem_powersetCard.mp a
    exact (p _ i _ j n).excludes (touch_sub m l (mem_powersetCard.mp b).1)
  have f : ∀ t ∈ M, #(t.powersetCard 3) = 4 := by
    intro t i
    rw [card_powersetCard,(mem_tetra.mp (s i)).2.1]
    decide
  rw [shadow,card_biUnion d,sum_congr rfl f,sum_const,Nat.mul_comm]
  rfl

theorem pieces_count (h : G ⊆ V.powersetCard 3) (s : M ⊆ tetrahedra V G) (p : Packing M) :
    #(pieces G M) + 3 * #M = #G := by
  have d : Disjoint M (G \ shadow M) := by
    apply disjoint_left.mpr
    intro t i j
    have := (mem_tetra.mp (s i)).2.1
    have := (mem_powersetCard.mp (h (mem_sdiff.mp j).1)).2
    omega
  obtain ⟨a,b⟩ := shadow_spec s p
  have := card_sdiff_add_card_eq_card a
  rw [pieces,card_union_of_disjoint d]
  omega

theorem pieces_part (h : G ⊆ V.powersetCard 3) (s : M ⊆ tetrahedra V G) (p : Packing M) :
    Partition V G (pieces G M) := by
  constructor
  · intro t j
    rcases mem_union.mp j with i | i
    · obtain ⟨a,b,c⟩ := mem_tetra.mp (s i)
      exact ⟨a,.inr b,c⟩
    have d := (mem_sdiff.mp i).1
    obtain ⟨a,b⟩ := mem_powersetCard.mp (h d)
    refine ⟨a,.inl b,?_⟩
    intro q k
    obtain ⟨l,m⟩ := mem_powersetCard.mp k
    exact (eq_of_subset_of_card_le l (b.le.trans m.ge)).symm ▸ d
  intro q i
  have m := (mem_powersetCard.mp (h i)).2
  have e : ∀ u ∈ G \ shadow M, q ⊆ u → u = q := by
    intro u j l
    exact (eq_of_subset_of_card_le l
      ((mem_powersetCard.mp (h (mem_sdiff.mp j).1)).2.le.trans m.ge)).symm
  by_cases k : q ∈ shadow M
  · obtain ⟨t,a,b⟩ := mem_biUnion.mp k
    have c := (mem_powersetCard.mp b).1
    refine ⟨t,⟨mem_union_left _ a,c⟩,?_⟩
    rintro u ⟨j,l⟩
    rcases mem_union.mp j with r | r
    · exact by_contra fun ng => (p _ r _ a ng).excludes (touch_sub m l c)
    obtain rfl := e _ r l
    exact False.elim ((mem_sdiff.mp r).2 k)
  refine ⟨q,⟨mem_union_right _ (mem_sdiff.mpr ⟨i,k⟩),Subset.refl _⟩,?_⟩
  rintro t ⟨j,l⟩
  rcases mem_union.mp j with r | r
  · exact False.elim (k (mem_biUnion.mpr ⟨_,r,mem_powersetCard.mpr ⟨l,m⟩⟩))
  exact e _ r l

end Representatives.Full
