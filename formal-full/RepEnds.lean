module

public import RepExtra

/-! Each paired group can support at most one original group in the first way, and at most one in the second. The proof allows one of each kind simultaneously. -/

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

theorem Valid.mateL (p : Valid F S P v₁) : v₁.A ∈ v₁.i.1 := by rw [p.first];simp
theorem Valid.mateR (p : Valid F S P v₁) : v₁.B ∈ v₁.j.1 := by rw [p.second];simp

theorem Valid.one_marker (p : Valid F S P v₁) (o : Product F S P) (r : One v₁)
    (e : x ∈ v₁.help.2) :
    ∃ i ∈ S, x ∈ i.1 ∧ i.2 = v₁.src.2 ∧ ∃ a ∈ v₁.src.1, i.1 = {a,x} ∧ a ≠ x := by
  rw [r.1,mem_insert,mem_singleton] at e
  rcases e with rfl | rfl
  · have f := (o.single _ p.trio.first).left
    rw [p.first,card_pair_eq_two_iff] at f
    exact ⟨_,p.trio.first,p.mateL,p.trio.di,_,by rw [p.trio.core];simp,p.first,f⟩
  have f := (o.single _ p.trio.second).left
  rw [p.second,card_pair_eq_two_iff] at f
  exact ⟨_,p.trio.second,p.mateR,p.trio.dj,_,by rw [p.trio.core];simp,p.second,f⟩

theorem Valid.one_mate (p : Valid F S P v₁) (o : Product F S P) (r : One v₁)
    (m : i ∈ S) (l : i.1 = {a,x}) (f : x ∈ v₁.help.2) (n : a ≠ x) :
    a ∈ v₁.src.1 ∧ i.2 = v₁.src.2 := by
  obtain ⟨j,d,e,u,b,k,w,z⟩ := p.one_marker o r f
  obtain rfl := o.rep_unique m d (by rw [l];simp) e
  have q : a ∈ ({b,x} : Row α) := by rw [←w,l];simp
  rw [mem_insert,mem_singleton] at q
  exact ⟨(q.resolve_right n).symm ▸ k,u⟩

theorem single_type_one (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (m : One v₁) (l : One v₂) (h : v₁.help = v₂.help) : v₁.src = v₂.src := by
  have e := (o.single _ p.trio.first).left
  have f := (o.single _ p.trio.second).left
  rw [p.first,card_pair_eq_two_iff] at e
  rw [p.second,card_pair_eq_two_iff] at f
  obtain ⟨a,d⟩ := q.one_mate o l p.trio.first p.first (by rw [←h,m.1];simp) e
  obtain ⟨b,_⟩ := q.one_mate o l p.trio.second p.second (by rw [←h,m.1];simp) f
  have y := p.trio.di.symm.trans d
  obtain ⟨x,k⟩ := (o.pair _ p.hard.1).has_end
  have z : x ∉ v₁.src.1 := disjoint_left.mp (o.pair _ p.hard.1).apart.symm k
  have s : ({v₁.a,v₁.b} : Row α) ⊆ v₁.src.1 := by rw [p.trio.core];simp [insert_subset_iff]
  apply o.pair_unique p.hard.1 q.hard.1 k (show x ∈ v₂.src.2 by rw [←y];exact k)
  exact touch_sub (insert_face (card_pair_eq_two_iff.mpr (p.trio.ab o)) (fun j => z (s j)))
    (insert_subset_insert _ s)
    (insert_subset_insert _ (insert_subset a (singleton_subset_iff.mpr b)))

theorem Valid.two_core (p : Valid F S P v₁) (o : Product F S P) (r : Two v₁) :
    members S v₁.help = heads S v₁.src :=
  (p.trio.members o p.help p.mateL p.mateR r.1).trans (p.trio.list o p.hard.1).symm

theorem Valid.two_external (p : Valid F S P v₁)
    (r : Two v₁) (l : x ∈ v₁.help.2) (e : x ∉ v₁.src.2) : x ∈ v₁.src.1 := by
  have u := r.2.2 x l e
  rw [p.trio.core]
  simp only [mem_insert,mem_singleton]
  tauto

theorem single_type_two (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (m : Two v₁) (l : Two v₂) (h : v₁.help = v₂.help) : v₁.src = v₂.src := by
  have e : heads S v₂.src = heads S v₁.src := by
    rw [←q.two_core o l,←p.two_core o m,h]
  have z : v₁.i ∈ heads S v₂.src := by rw [e];exact p.trio.head
  have f := (mem_heads.mp z).2
  have a : v₁.a ∉ v₂.src.2 := by
    rw [←f]
    exact disjoint_left.mp (o.single _ p.trio.first).apart p.trio.ai
  exact p.hard.alone o q.hard.1 e (a := v₁.a) (by rw [p.trio.core];simp)
    (q.two_external l (h ▸ m.2.1) a)

end Representatives.Full
