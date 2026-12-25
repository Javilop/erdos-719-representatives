module

public import RepThree

/-! A pair of distinct touching rows is precisely the core with its two ends. This change of coordinates preserves blocking. -/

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

def foldPair (h : Part α) : Part α := (h.1 ∩ h.2,(h.1 \ h.2) ∪ (h.2 \ h.1))

def Twin (F : Family α) (h : Part α) :=
  h.1 ∈ F ∧ h.2 ∈ F ∧ h.1 ≠ h.2 ∧ Touch h.1 h.2

theorem Touch.outside (q : Touch t u) (l : #t = 4) (m : #u = 4) (n : t ≠ u) :
    ∃ x ∈ t, x ∉ u ∧ t \ u = {x} := by
  obtain ⟨x,h,j⟩ := not_subset.mp (show ¬t ⊆ u from fun s =>
    n (eq_of_subset_of_card_le s (by omega)))
  exact ⟨x,h,j,(eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨h,j⟩))
    ((q.one l).trans (card_singleton _).ge)).symm⟩

theorem Twin.shape (p : Twin F h) (o : ∀ t ∈ F, #t = 4) :
    ∃ x y, x ≠ y ∧ (foldPair h).2 = {x,y} ∧ side (foldPair h) x = h.1 ∧
      side (foldPair h) y = h.2 := by
  have a := o _ p.1
  have b := o _ p.2.1
  obtain ⟨x,m,_,d⟩ := p.2.2.2.outside a b p.2.2.1
  obtain ⟨y,_,n,e⟩ := p.2.2.2.flip.outside b a p.2.2.1.symm
  refine ⟨x,y,fun eq => n (eq ▸ m),?_,?_,?_⟩
  · rw [foldPair]
    exact (by simp only [d,e,singleton_union])
  · have u := sdiff_union_inter h.1 h.2
    rw [d,singleton_union] at u
    exact u
  have u := sdiff_union_inter h.2 h.1
  rw [e,singleton_union,inter_comm] at u
  exact u

theorem Twin.sides (p : Twin F h) (o : ∀ t ∈ F, #t = 4) :
    t ∈ ({h.1,h.2} : Family α) ↔ ∃ x ∈ (foldPair h).2, side (foldPair h) x = t := by
  obtain ⟨x,y,_,d,u,v⟩ := p.shape o
  rw [d,mem_insert,mem_singleton]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨_,mem_insert_self _ _,u⟩
    exact ⟨_,by simp,v⟩
  rintro ⟨z,l,rfl⟩
  rw [mem_insert,mem_singleton] at l
  rcases l with rfl | rfl
  · exact .inl u
  exact .inr v

theorem Twin.encode (p : Twin F h) (o : ∀ t ∈ F, #t = 4) : Pair F (foldPair h) := by
  obtain ⟨x,y,n,d,_,_⟩ := p.shape o
  refine ⟨?_,by rw [d];exact card_pair_eq_two_iff.mpr n,?_,?_⟩
  · obtain ⟨_,_,_,s⟩ := p.2.2.2.outside (o _ p.1) (o _ p.2.1) p.2.2.1
    have e := card_sdiff_add_card_inter h.1 h.2
    rw [s,card_singleton,o _ p.1] at e
    change #(h.1 ∩ h.2) = 3
    omega
  · apply disjoint_left.mpr
    intro z l e
    obtain ⟨a,b⟩ := mem_inter.mp l
    rcases mem_union.mp e with m | m
    · exact (mem_sdiff.mp m).2 b
    exact (mem_sdiff.mp m).2 a
  intro z l
  have q := (p.sides o).mpr ⟨_,l,rfl⟩
  rw [mem_insert,mem_singleton] at q
  exact q.elim (fun e => e.symm ▸ p.1) (fun e => e.symm ▸ p.2.1)

theorem Twin.blocks (p : Twin F h) (o : ∀ t ∈ F, #t = 4) :
    Blocks (foldPair h) t ↔ Touch t h.1 ∧ Touch t h.2 := by
  obtain ⟨x,y,_,d,u,v⟩ := p.shape o
  constructor
  · intro l
    exact ⟨u ▸ l x (by rw [d];simp),v ▸ l y (by rw [d];simp)⟩
  rintro ⟨a,b⟩ z m
  rw [d,mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · rwa [u]
  rwa [v]

end Representatives.Full
