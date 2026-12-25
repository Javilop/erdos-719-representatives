module

public import RepNear

/-! Core faces, the three possible quadrilaterals, and requests. At this stage every block is covered and every request has a paid tip. -/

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

theorem Blocks.quad_sub (h : Blocks g t) (p : Pair F g) (f : a ∈ g.1) (k : a ∉ t) :
    quad g a ⊆ t := by
  apply union_subset
  · obtain ⟨x,l⟩ := p.has_end
    intro b m
    obtain ⟨n,i⟩ := mem_erase.mp m
    by_contra ng
    exact n ((h _ l).flip.missing (p.count l) (mem_insert_of_mem i) ng
      (mem_insert_of_mem f) k)
  intro x l
  by_contra ng
  have n := (h _ l).flip.missing (p.count l) (mem_insert_self _ _) ng (mem_insert_of_mem f) k
  exact disjoint_left.mp p.apart.symm l (n.symm ▸ f)

theorem Held.block (h : Held S g C) (p : Pair F g) (r : Blocks g t) (l : ¬g.1 ⊆ t) :
    Hits (pre S ∪ C) t := by
  obtain ⟨a,m,n⟩ := not_subset.mp l
  obtain ⟨q,e,v⟩ := h a m
  exact ⟨_,e,v.trans (r.quad_sub p m n)⟩

theorem pre_budget (o : Product F S P) : Budget (pre S) (2 * #S) := by
  apply Budget.total
  intro i l
  have h := o.single _ l
  rw [←h.left]
  exact Budget.image fun _ e => insert_face h.right (disjoint_left.mp h.apart e)

structure Settled (F : Family α) (S P : Parts α) (C : Family α) : Prop where
  singles : pre S ⊆ C
  blocks : ∀ t, Blocked P t → Hits C t
  paid : ∀ i ∈ S, ∀ T, Ask F S P i T → Paid C i T

theorem settle_budget (o : Product F S P) (s : Stable F S P) :
    ∃ C, Budget C (2 * #S + 3 * #P) ∧ Settled F S P C := by
  obtain ⟨A,b,h⟩ := pair_budget o s
  have d : Budget (P.image Prod.fst) #P := Budget.image fun _ l => (o.pair _ l).core
  have u := ((pre_budget o).union b).union d
  refine ⟨_,u.grow (by omega),subset_union_left.trans subset_union_left,?_,?_⟩
  · rintro t ⟨g,l,r⟩
    by_cases q : g.1 ⊆ t
    · exact ⟨_,mem_union_right _ (mem_image_of_mem _ l),q⟩
    exact ((h _ l).1.block (o.pair _ l) r q).mono subset_union_left
  intro i l T m
  obtain ⟨g,j,k⟩ := s.witness o l m
  exact ((h _ j).2 _ l _ k).mono (subset_union_right.trans subset_union_left)

end Representatives.Full
