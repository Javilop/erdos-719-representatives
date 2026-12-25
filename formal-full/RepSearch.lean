module

public import RepTrim

/-! Local searches after the exchange test. Every free quantifier in a request, service check, or last-face check can be bounded by an explicit input set. -/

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

theorem ask_iff : Ask F S P i T ↔
    ∃ x ∈ i.2, ∃ y ∈ i.2, ∃ a ∈ T, ∃ b ∈ T, AtTip F S P i x a ∧ AtTip F S P i y b ∧
      x ≠ y ∧ a ≠ b ∧ T = {a,b} := by
  constructor
  · rintro ⟨x,y,a,b,h,j,n,d,rfl⟩
    exact ⟨_,h.direction,_,j.direction,a,by simp,b,by simp,h,j,n,d,rfl⟩
  rintro ⟨x,_,y,_,a,_,b,_,h,j,n,d,e⟩
  exact ⟨x,y,a,b,h,j,n,d,e⟩

theorem served_iff : Served F S P g C ↔
    (∀ i ∈ S, i.1 ⊆ g.1 → Paid C i g.2) ∧
    ∀ i ∈ demand F S P g, Paid C i (g.1 \ i.1) := by
  constructor
  · intro l
    refine ⟨fun _ m e => l _ m _ (.inl ⟨e,rfl⟩),?_⟩
    intro i d
    obtain ⟨a,b⟩ := mem_demand.mp d
    obtain ⟨m,e⟩ := mem_heads.mp a
    exact l _ (head_sub _ _ a) _ (.inr ⟨⟨e,(mem_members.mp m).2,rfl⟩,b⟩)
  exact fun q => served_from q.1 q.2

theorem clears_iff : Clears F S P C i A ↔
    ∀ x ∈ i.2, ∀ a ∈ support F, Remains F S P C i x a → Hits A (spot i x a) := by
  constructor
  · exact fun h x _ a _ => h x a
  exact fun h x a l => h _ l.1.direction _ (row_sub l.1.here.present (mem_insert_self _ _)) l

def Joint (F : Family α) (S P J : Parts α) (C : Family α) :=
  Budget C (2 * #(box S P J)) ∧ ∀ g ∈ box S P J, Done F S P g C

def Each (F : Family α) (S P : Parts α) (V : Finset (Job α)) (g : Part α) (C : Family α) :=
  Budget C 2 ∧ Assists F S P V g C

def Last (F : Family α) (S P : Parts α) (C : Family α) (i : Part α) (A : Family α) :=
  Budget A 1 ∧ Clears F S P C i A

theorem joint_search (o : Product F S P) (d : J ∈ classes S P) :
    ∃ C ∈ small 8 (pool F), Joint F S P J C := by
  have v := class_popular d
  obtain ⟨B,h,b⟩ := box_budget o v
  obtain ⟨l,r⟩ := h.restrict F (show 2 * #(box S P J) ≤ 8 from
    Nat.mul_le_mul_left _ (box_bound o v.1))
  exact ⟨_,l,r,fun _ e => (b _ e).restrict o (mem_box.mp e).1⟩

theorem regular_search (o : Product F S P) (p : Plan F S P V) (m : g ∈ regular F S P) :
    ∃ C ∈ small 2 (pool F), Each F S P V g C := by
  obtain ⟨B,h,b⟩ := p.pay o m
  obtain ⟨l,r⟩ := h.restrict F (Nat.le_refl _)
  exact ⟨_,l,r,b.restrict o (mem_regular.mp m).1 p⟩

theorem final_search (o : Product F S P) (h : Settled F S P C) (m : i ∈ S) :
    ∃ A ∈ small 1 (pool F), Last F S P C i A := by
  obtain ⟨B,u,b⟩ := h.last o m
  obtain ⟨l,r⟩ := u.restrict F (Nat.le_refl _)
  exact ⟨_,l,r,b.restrict⟩

end Representatives.Full
