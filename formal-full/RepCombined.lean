module

public import RepSecondary

/-! The direct payment of the single-positions supplement, Section 7.3. Two bills cover two quadrilaterals, and one face already bought at the second source covers the third. -/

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

theorem mixed_ends (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) :
    v₂.help.2 = {v₂.a,v₂.b} := by
  have f : v₁.i ∈ members S v₂.help := mem_members.mpr
    ⟨p.trio.first,_,mem_inter.mpr ⟨p.trio.ai,by rw [←e];exact u.2.1⟩⟩
  rw [q.two_core o v] at f
  have d := p.trio.di.symm.trans (mem_heads.mp f).2
  apply eq_of_subset_of_card_le _ (by rw [(o.pair _ q.help).ends];exact card_le_two)
  intro x m
  have l : x ∉ v₂.src.2 := by
    rw [←e,u.1,mem_insert,mem_singleton] at m
    rw [←d]
    rcases m with rfl | rfl
    · rw [←p.trio.di]
      exact disjoint_left.mp (o.single _ p.trio.first).apart p.mateL
    rw [←p.trio.dj]
    exact disjoint_left.mp (o.single _ p.trio.second).apart p.mateR
  rw [mem_insert,mem_singleton]
  exact v.2.2 x m l

theorem Valid.third_distinct (q : Valid F S P v₂) (o : Product F S P)
    (r : v₂.help.2 = {v₂.a,v₂.b}) (m : i ∈ S) (u : a ∈ i.1)
    (l : b ∈ i.1) (f : b ∈ v₂.help.2) : a ≠ v₂.c := by
  rw [r,mem_insert,mem_singleton] at f
  rcases f with rfl | rfl
  · obtain rfl := o.rep_unique m q.trio.first l q.trio.ai
    exact o.anchor_ne q.trio.first q.trio.third q.trio.ik u q.trio.ck
  obtain rfl := o.rep_unique m q.trio.second l q.trio.bj
  exact o.anchor_ne q.trio.second q.trio.third q.trio.jk u q.trio.ck

theorem mixed_erase (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) :
    v₁.help.1.erase v₂.c = {v₁.a,v₁.b} := by
  have d := mixed_ends o p q u v e
  have n := q.third_distinct o d p.trio.first p.trio.ai p.mateL (by rw [←e,u.1];simp)
  have m := q.third_distinct o d p.trio.second p.trio.bj p.mateR (by rw [←e,u.1];simp)
  have f : v₂.c ∈ v₁.help.1 := by rw [e,v.1];simp
  have h := card_erase_add_one f
  rw [(o.pair _ p.help).core] at h
  exact (eq_of_subset_of_card_le (insert_subset (mem_erase.mpr ⟨n,u.2.1⟩)
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨m,u.2.2⟩))) (by
      rw [card_pair_eq_two_iff.mpr (p.trio.ab o)];omega)).symm

theorem Valid.third_face (q : Valid F S P v₂) (o : Product F S P) (v : Two v₂) :
    insert v₂.c v₂.j.1 = insert v₂.b (v₂.help.1.erase v₂.A) := by
  obtain ⟨u,n,_⟩ := q.secondary_points o
  rw [q.second,v.1]
  ext x
  simp only [mem_insert,mem_singleton,mem_erase]
  grind only

theorem mixed_done (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (k : v₁.kind = false) (l : v₂.kind = true) (e : v₁.help = v₂.help)
    (i : bill v₁ ∈ C) (j : bill v₂ ∈ C) (t : own v₂ ⊆ C) :
    Done F S P v₂.help C := by
  have u := p.one k
  have v := q.two l
  have d := mixed_ends o p q u v e
  refine ⟨?_,q.secondary_served o v _⟩
  intro x r
  rw [v.1,mem_insert,mem_insert,mem_singleton] at r
  rcases r with rfl | rfl | rfl
  · apply exact_quad (show v₂.b ∈ v₂.help.2 by rw [d];simp)
    rw [←q.third_face o v]
    exact t (mem_insert_self _ _)
  · exact exact_quad v.2.1 (by rw [←q.secondary_bill o l];exact j)
  rw [←e]
  apply exact_quad (show v₁.A ∈ v₁.help.2 by rw [u.1];simp)
  rw [←p.primary_bill k (mixed_erase o p q u v e)]
  exact i

end Representatives.Full
