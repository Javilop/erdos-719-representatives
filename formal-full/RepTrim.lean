module

public import RepJobPool

/-! Restricting each local purchase to triples on the support of the input preserves all its obligations. -/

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

def trim (F C : Family α) := C.filter fun q => q ⊆ support F

theorem Budget.restrict {m n : ℕ} (h : Budget C m) (F : Family α) (l : m ≤ n) :
    trim F C ∈ small n (pool F) ∧ Budget (trim F C) m := by
  have b := (card_filter_le C (fun q => q ⊆ support F)).trans h.2
  refine ⟨mem_small.mpr ⟨?_,b.trans l⟩,fun _ i => h.1 _ (mem_filter.mp i).1,b⟩
  intro q i
  obtain ⟨d,e⟩ := mem_filter.mp i
  exact mem_powersetCard.mpr ⟨e,h.1 _ d⟩

theorem Hits.restrict (h : Hits C t) (l : t ⊆ support F) : Hits (trim F C) t := by
  obtain ⟨_,i,j⟩ := h
  exact ⟨_,mem_filter.mpr ⟨i,j.trans l⟩,j⟩

theorem Hits.keep (h : Hits (A ∪ (C ∪ B)) t) (l : t ⊆ support F) :
    Hits (A ∪ (trim F C ∪ B)) t := by
  obtain ⟨q,i,j⟩ := h
  refine ⟨q,?_,j⟩
  rcases mem_union.mp i with v | v
  · exact mem_union_left _ v
  apply mem_union_right
  rcases mem_union.mp v with m | m
  · exact mem_union_left _ (mem_filter.mpr ⟨m,j.trans l⟩)
  exact mem_union_right _ m

theorem Need.sub (h : Need F S P g i T) (r : Pair F g) : T ⊆ support F := by
  rcases h with ⟨_,rfl⟩ | ⟨⟨_,_,rfl⟩,_⟩
  · exact r.ends_sub
  exact sdiff_subset.trans r.core_sub

theorem Done.keep (h : Done F S P g (C ∪ B)) (o : Product F S P) (l : g ∈ P) :
    Done F S P g (trim F C ∪ B) := by
  have r := o.pair _ l
  refine ⟨fun _ a => (h.1 _ a).keep
    (union_subset ((erase_subset _ _).trans r.core_sub) r.ends_sub),?_⟩
  intro i m T e
  obtain ⟨x,v,d⟩ := h.2 _ m _ e
  refine ⟨_,v,?_⟩
  rcases mem_union.mp d with y | y
  · exact mem_union_left _ (mem_filter.mpr
      ⟨y,insert_subset (e.sub r v) (o.single _ m).rep_sub⟩)
  exact mem_union_right _ y

theorem Done.restrict (h : Done F S P g C) (o : Product F S P) (l : g ∈ P) :
    Done F S P g (trim F C) := by
  have a : Done F S P g (C ∪ ∅) := by rwa [union_empty]
  simpa only [union_empty] using a.keep o l

theorem Valid.bill_sub (p : Valid F S P v₁) (o : Product F S P) : bill v₁ ⊆ support F := by
  apply insert_subset _ (o.single _ p.trio.first).rep_sub
  split
  · exact (o.single _ p.trio.third).rep_sub p.trio.ck
  exact (o.single _ p.trio.second).rep_sub p.trio.bj

theorem Assists.restrict (h : Assists F S P V g C) (o : Product F S P) (l : g ∈ P)
    (p : Plan F S P V) : Assists F S P V g (trim F C) :=
  ⟨h.1.keep o l,fun _ i e => mem_filter.mpr ⟨h.2 _ i e,(p.valid _ i).bill_sub o⟩⟩

theorem Clears.restrict (h : Clears F S P C i A) : Clears F S P C i (trim F A) :=
  fun _ _ e => (h _ _ e).restrict (row_sub e.1.here.present)

end Representatives.Full
