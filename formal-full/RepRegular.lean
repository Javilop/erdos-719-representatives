module

public import RepPlan

/-! At a regular group buy at most two faces. This includes every bill from a hard source using that helper. -/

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

def Assists (F : Family α) (S P : Parts α) (V : Finset (Job α)) (g : Part α) (C : Family α) :=
  Done F S P g (C ∪ localFaces V) ∧ ∀ w ∈ V, w.help = g → bill w ∈ C

def Calls (V : Finset (Job α)) (g : Part α) (k : Bool) :=
  ∃ w ∈ V, w.help = g ∧ w.kind = k

theorem Plan.solo (p : Plan F S P V) (o : Product F S P) (a : v₁ ∈ V)
    (h : ∀ w ∈ V, w.help = v₁.help → w.kind = v₁.kind) :
    ∃ C, Budget C 2 ∧ Assists F S P V v₁.help C := by
  have r := p.valid _ a
  have s : ∃ C, Budget C 2 ∧ Done F S P v₁.help C ∧ bill v₁ ∈ C := by
    cases l : v₁.kind with
    | false => exact r.primary_done o l
    | true => exact r.secondary_done o l
  obtain ⟨C,c,d,u⟩ := s
  refine ⟨C,c,d.mono subset_union_left,?_⟩
  intro w m l
  rw [p.sole o m a l (h _ m l)]
  exact u

theorem Plan.dual (p : Plan F S P V) (o : Product F S P)
    (a : v₁ ∈ V) (b : v₂ ∈ V) (e : v₁.help = v₂.help)
    (k : v₁.kind = false) (l : v₂.kind = true) :
    ∃ C, Budget C 2 ∧ Assists F S P V v₂.help C := by
  have r := p.valid _ a
  have s := p.valid _ b
  refine ⟨_,Budget.two (r.bill_size o) (s.bill_size o),mixed_done o r s k l e
    (mem_union_left _ (mem_insert_self _ _))
    (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
    ((own_sub b).trans subset_union_right),?_⟩
  intro w m u
  cases h : w.kind with
  | false =>
    rw [p.sole o m a (u.trans e.symm) (h.trans k.symm)]
    exact mem_insert_self _ _
  | true =>
    rw [p.sole o m b u (h.trans l.symm)]
    simp

theorem Plan.pay (p : Plan F S P V) (o : Product F S P) (m : g ∈ regular F S P) :
    ∃ C, Budget C 2 ∧ Assists F S P V g C := by
  by_cases a : Calls V g false
  · obtain ⟨w,i,rfl,k⟩ := a
    by_cases b : Calls V w.help true
    · obtain ⟨v,j,e,l⟩ := b
      rw [←e]
      exact p.dual o i j e.symm k l
    apply p.solo o i
    intro v j d
    rw [k]
    cases h : v.kind with
    | false => rfl
    | true => exact False.elim (b ⟨_,j,d,h⟩)
  by_cases b : Calls V g true
  · obtain ⟨w,i,rfl,k⟩ := b
    apply p.solo o i
    intro v j d
    rw [k]
    cases h : v.kind with
    | false => exact False.elim (a ⟨_,j,d,h⟩)
    | true => rfl
  obtain ⟨q,_,h⟩ := mem_regular.mp m
  obtain ⟨C,r,d,s,t⟩ := ordinary o q h
  refine ⟨C,⟨r,d⟩,⟨s.mono subset_union_left,t.mono subset_union_left⟩,?_⟩
  intro w i l
  cases k : w.kind with
  | false => exact False.elim (a ⟨_,i,l,k⟩)
  | true => exact False.elim (b ⟨_,i,l,k⟩)

end Representatives.Full
