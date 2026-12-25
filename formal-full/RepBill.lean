module

public import RepEnds

/-! For each hard group two faces are bought locally. The third is chosen to serve its helper as well. -/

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

def bill (w : Job α) := insert (if w.kind then w.c else w.b) w.i.1

def own (w : Job α) : Family α := {insert w.c w.j.1, insert w.a w.k.1}

theorem bill_one (m : v₁.kind = false) : bill v₁ = insert v₁.b v₁.i.1 := by
  simp [bill,m]

theorem bill_two (m : v₁.kind = true) : bill v₁ = insert v₁.c v₁.i.1 := by
  simp [bill,m]

theorem Product.other_face (o : Product F S P) (l : i ∈ S) (m : j ∈ S) (n : i ≠ j)
    (e : a ∈ j.1) : #(insert a i.1) = 3 :=
  insert_face (o.single _ l).left (disjoint_left.mp (o.reps _ m _ l n.symm) e)

theorem Valid.bill_size (p : Valid F S P v₁) (o : Product F S P) : #(bill v₁) = 3 := by
  have t := p.trio
  cases m : v₁.kind with
  | false =>
    rw [bill_one m]
    exact o.other_face t.first t.second t.ij t.bj
  | true =>
    rw [bill_two m]
    exact o.other_face t.first t.third t.ik t.ck

theorem Valid.own_size (p : Valid F S P v₁) (o : Product F S P) : Budget (own v₁) 2 := by
  have t := p.trio
  exact Budget.two (o.other_face t.second t.third t.jk t.ck)
    (o.other_face t.third t.first t.ik.symm t.ai)

theorem Valid.source (p : Valid F S P v₁) (o : Product F S P)
    (h : bill v₁ ∈ C) (m : own v₁ ⊆ C) : Done F S P v₁.src C := by
  have t := p.trio
  have e := t.label o p.hard.1
  refine ⟨e.held o _,e.served o p.hard.1 ?_⟩
  intro i l
  rw [t.list o p.hard.1,mem_insert,mem_insert,mem_singleton] at l
  rcases l with rfl | rfl | rfl
  · rw [t.tips o]
    refine ⟨_,?_,h⟩
    split <;> simp
  · rw [t.rotate.tips o]
    exact ⟨_,mem_insert_self _ _,m (mem_insert_self _ _)⟩
  rw [t.rotate.rotate.tips o]
  exact ⟨_,mem_insert_self _ _,m (mem_insert_of_mem (mem_singleton_self _))⟩

end Representatives.Full
