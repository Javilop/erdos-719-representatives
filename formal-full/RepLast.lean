module

public import RepBlocked

/-! The remaining tips at one owner have either a common direction or a common tip. One last face per single suffices. -/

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

def Remains (F : Family α) (S P : Parts α) (C : Family α) (i : Part α) (x a : α) :=
  AtTip F S P i x a ∧ ¬ Hits C (spot i x a)

def Clears (F : Family α) (S P : Parts α) (C : Family α) (i : Part α) (A : Family α) :=
  ∀ x a, Remains F S P C i x a → Hits A (spot i x a)

theorem Settled.equal (s : Settled F S P C) (m : i ∈ S)
    (r : Remains F S P C i x a) (t : Remains F S P C i y b) (n : x ≠ y) : a = b := by
  by_contra ng
  obtain ⟨z,h,j⟩ := s.paid _ m {a,b} ⟨x,y,a,b,r.1,t.1,n,ng,rfl⟩
  rw [mem_insert,mem_singleton] at h
  rcases h with rfl | rfl
  · exact r.2 ⟨_,j,insert_subset_insert _ (subset_insert _ _)⟩
  exact t.2 ⟨_,j,insert_subset_insert _ (subset_insert _ _)⟩

theorem Settled.last (s : Settled F S P C) (o : Product F S P) (m : i ∈ S) :
    ∃ B, Budget B 1 ∧ Clears F S P C i B := by
  have f := o.single _ m
  by_cases d : ∃ x a, Remains F S P C i x a
  · obtain ⟨x,a,r⟩ := d
    by_cases q : ∃ y b, Remains F S P C i y b ∧ x ≠ y
    · obtain ⟨y,b,t,n⟩ := q
      obtain rfl := s.equal m r t n
      have l : a ∉ i.1 := fun k => r.1.fresh (mem_union_left _ k)
      refine ⟨_,Budget.one (insert_face f.left l),?_⟩
      intro z c u
      have g : a = c := by
        by_cases e : x = z
        · exact s.equal m t u (by rw [←e];exact n.symm)
        exact s.equal m r u e
      subst c
      exact ⟨_,mem_singleton_self _,insert_subset_insert _ (subset_insert _ _)⟩
    have l := disjoint_left.mp f.apart.symm r.1.direction
    refine ⟨_,Budget.one (insert_face f.left l),?_⟩
    intro z c u
    have g : x = z := by_contra fun ng => q ⟨_,_,u,ng⟩
    subst z
    exact ⟨_,mem_singleton_self _,subset_insert _ _⟩
  exact ⟨∅,⟨by simp [Faces],by simp⟩,fun _ _ h => False.elim (d ⟨_,_,h⟩)⟩

theorem Settled.finish (l : Settled F S P C) (o : Product F S P) (s : Stable F S P)
    (r : ∀ i ∈ S, ∃ A ⊆ B, Clears F S P C i A) (f : t ∈ target F S P) :
    Hits (C ∪ B) t := by
  by_cases q : Hits C t
  · exact q.mono subset_union_left
  have h : ¬Blocked P t := fun m => q (l.blocks _ m)
  obtain ⟨i,m,x,a,j,rfl⟩ := s.locate o f h (fun k => q (k.mono l.singles))
  obtain ⟨_,u,y⟩ := r _ m
  exact (y x a ⟨j,q⟩).mono (u.trans subset_union_right)

theorem stable_cover (o : Product F S P) (s : Stable F S P) :
    ∃ C, Covers (target F S P) C ∧ #C ≤ 3 * (#S + #P) := by
  obtain ⟨A,b,h⟩ := settle_budget o s
  obtain ⟨B,d,e⟩ := Budget.fixed (f := Clears F S P A) (V := S) (fun _ m => h.last o m)
  have f := b.union d
  exact ⟨_,⟨f.1,fun _ l => h.finish o s e l⟩,f.2.trans (by omega)⟩

end Representatives.Full
