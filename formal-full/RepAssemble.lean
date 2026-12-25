module

public import RepSearch

/-! Universal assembly rules. Every collection of successful local purchases produces a valid final cover, without coordination beyond the specified jobs. -/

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

variable {v₁ v₂ v₃ : Job α}

variable {V : Finset (Job α)}

variable {joint : Parts α → Family α} {each last : Part α → Family α}

def buys (F : Family α) (S P : Parts α) (V : Finset (Job α))
    (joint : Parts α → Family α) (each : Part α → Family α) :=
  ((regular F S P).biUnion each ∪ localFaces V) ∪ (classes S P).biUnion joint

def stage (F : Family α) (S P : Parts α) (V : Finset (Job α))
    (joint : Parts α → Family α) (each : Part α → Family α) :=
  pre S ∪ buys F S P V joint each ∪ P.image Prod.fst

theorem Plan.combine (p : Plan F S P V) (o : Product F S P)
    (u : ∀ J ∈ classes S P, Joint F S P J (joint J))
    (v : ∀ g ∈ regular F S P, Each F S P V g (each g)) :
    Budget (buys F S P V joint each) (2 * #P) ∧
    ∀ g ∈ P, Done F S P g (buys F S P V joint each) := by
  have a : Budget ((classes S P).biUnion joint) (2 * #(crowded S P)) := by
    rw [←classes_sum]
    exact Budget.collect (fun _ m => (u _ m).1)
  have b : Budget ((regular F S P).biUnion each) (2 * #(regular F S P)) :=
    Budget.total (fun _ m => (v _ m).1)
  have f := (b.union (p.local_budget o)).union a
  rw [←Nat.mul_add,←Nat.mul_add,partition_size] at f
  refine ⟨f,?_⟩
  have e : ∀ g ∈ regular F S P, ∃ A ⊆ (regular F S P).biUnion each, Assists F S P V g A :=
    fun _ m => ⟨_,fun _ l => mem_biUnion.mpr ⟨_,m,l⟩,(v _ m).2⟩
  intro g h
  by_cases k : g ∈ crowded S P
  · have m : heads S g ∈ classes S P := mem_image_of_mem _ k
    exact ((u _ m).2 g (mem_box.mpr ⟨h,rfl⟩)).mono
      (fun _ l => mem_union_right _ (mem_biUnion.mpr ⟨_,m,l⟩))
  by_cases l : g ∈ hardSet F S P
  · exact (p.supply o e l).mono subset_union_left
  obtain ⟨_,z,r,_⟩ := e g (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,k⟩,l⟩)
  exact r.mono ((union_subset_union z (Subset.refl _)).trans subset_union_left)

theorem assemble_stage (o : Product F S P) (s : Stable F S P) (p : Plan F S P V)
    (u : ∀ J ∈ classes S P, Joint F S P J (joint J))
    (v : ∀ g ∈ regular F S P, Each F S P V g (each g)) :
    Budget (stage F S P V joint each) (2 * #S + 3 * #P) ∧
    Settled F S P (stage F S P V joint each) := by
  obtain ⟨b,h⟩ := p.combine o u v
  have d : Budget (P.image Prod.fst) #P := Budget.image fun _ l => (o.pair _ l).core
  have w := ((pre_budget o).union b).union d
  refine ⟨w.grow (by omega),subset_union_left.trans subset_union_left,?_,?_⟩
  · rintro t ⟨g,l,r⟩
    by_cases q : g.1 ⊆ t
    · exact ⟨_,mem_union_right _ (mem_image_of_mem _ l),q⟩
    exact ((h _ l).1.block (o.pair _ l) r q).mono subset_union_left
  intro i l T m
  obtain ⟨g,j,k⟩ := s.witness o l m
  exact ((h _ j).2 _ l _ k).mono (subset_union_right.trans subset_union_left)

theorem assemble_last (o : Product F S P) (s : Stable F S P)
    (u : Budget C (2 * #S + 3 * #P) ∧ Settled F S P C)
    (v : ∀ i ∈ S, Last F S P C i (last i)) :
    Covers (target F S P) (C ∪ S.biUnion last) ∧ #(C ∪ S.biUnion last) ≤ 3 * (#S + #P) := by
  have d : Budget (S.biUnion last) (1 * #S) := Budget.total (fun _ m => (v _ m).1)
  have r : ∀ i ∈ S, ∃ A ⊆ S.biUnion last, Clears F S P C i A :=
    fun _ m => ⟨_,fun _ l => mem_biUnion.mpr ⟨_,m,l⟩,(v _ m).2⟩
  have h := u.1.union d
  exact ⟨⟨h.1,fun _ l => u.2.finish o s r l⟩,h.2.trans (by omega)⟩

end Representatives.Full
