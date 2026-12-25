module

public import RepCombined

/-! A second check of Section 11, independent of the coordinated allocation. If both types use the same helper, the source cores are disjoint. -/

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

theorem Product.common_core (o : Product F S P) (m : g ∈ P) (n : h ∈ P)
    (e : g.1 = h.1) : g = h := by
  obtain ⟨x,u⟩ := (o.pair _ m).has_end
  obtain ⟨y,v⟩ := (o.pair _ n).has_end
  exact o.pair_unique m n u v (touch_sub (o.pair _ m).core (subset_insert _ _)
    (by rw [e];exact subset_insert _ _))

theorem Product.common_end (o : Product F S P) (m : g ∈ P) (n : h ∈ P)
    (e : g.2 = h.2) (s : a ∈ g.1) (t : b ∈ g.1) (d : a ≠ b)
    (u : a ∈ h.1) (v : b ∈ h.1) : g = h := by
  obtain ⟨x,l⟩ := (o.pair _ m).has_end
  have f : ({a,b} : Row α) ⊆ g.1 := insert_subset s (singleton_subset_iff.mpr t)
  have w : ({a,b} : Row α) ⊆ h.1 := insert_subset u (singleton_subset_iff.mpr v)
  have r : x ∉ ({a,b} : Row α) := fun j => disjoint_left.mp (o.pair _ m).apart.symm l (f j)
  exact o.pair_unique m n l (show x ∈ h.2 by rw [←e];exact l)
    (touch_sub (insert_face (card_pair_eq_two_iff.mpr d) r)
      (insert_subset_insert _ f) (insert_subset_insert _ w))

theorem mixed_head (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) :
    v₁.i ∈ heads S v₂.src := by
  rw [←q.two_core o v]
  exact mem_members.mpr ⟨p.trio.first,_,mem_inter.mpr ⟨p.trio.ai,by rw [←e];exact u.2.1⟩⟩

theorem Valid.primary_separate (p : Valid F S P v₁) (o : Product F S P) (u : One v₁) :
    Disjoint v₁.src.1 v₁.help.2 := by
  apply disjoint_left.mpr
  intro x i m
  rw [p.trio.core,mem_insert,mem_insert,mem_singleton] at i
  rcases i with rfl | rfl | rfl
  · exact disjoint_left.mp (o.pair _ p.help).apart u.2.1 m
  · exact disjoint_left.mp (o.pair _ p.help).apart u.2.2 m
  rw [u.1,mem_insert,mem_singleton] at m
  exact m.elim (o.anchor_ne p.trio.third p.trio.first p.trio.ik.symm p.trio.ck p.mateL)
    (o.anchor_ne p.trio.third p.trio.second p.trio.jk.symm p.trio.ck p.mateR)

theorem mixed_fresh (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) : v₂.c ∉ v₁.src.1 := by
  have y := mixed_erase o p q u v e
  have a : v₁.a ≠ v₂.c := (mem_erase.mp (show v₁.a ∈ v₁.help.1.erase v₂.c by rw [y];simp)).1
  have b : v₁.b ≠ v₂.c := (mem_erase.mp (show v₁.b ∈ v₁.help.1.erase v₂.c by rw [y];simp)).1
  intro i
  rw [p.trio.core,mem_insert,mem_insert,mem_singleton] at i
  have d := (i.resolve_left a.symm).resolve_left b.symm
  have z : v₁.c ∈ v₁.help.1 := by rw [←d,e,v.1];simp
  have r : v₁.src.1 = v₁.help.1 := by
    refine eq_of_subset_of_card_le ?_ (by rw [(o.pair _ p.help).core,(o.pair _ p.hard.1).core])
    rw [p.trio.core]
    exact insert_subset u.2.1 (insert_subset u.2.2 (singleton_subset_iff.mpr z))
  have g := o.common_core p.hard.1 p.help r
  have l : v₁.A ∈ v₁.i.2 := by rw [p.trio.di,g,u.1];simp
  exact disjoint_left.mp (o.single _ p.trio.first).apart p.mateL l

theorem mixed_disjoint (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) : Disjoint v₁.src.1 v₂.src.1 := by
  apply disjoint_left.mpr
  intro x i j
  rw [q.trio.core,mem_insert,mem_insert,mem_singleton] at j
  have d : x ≠ v₂.c := fun z => mixed_fresh o p q u v e (z ▸ i)
  apply disjoint_left.mp (p.primary_separate o u) i
  rw [e,mixed_ends o p q u v e,mem_insert,mem_singleton]
  tauto

end Representatives.Full
