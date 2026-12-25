module

public import RepOrdinary

/-! A three-owner label has one core point per representative set. The direction sets of the owners all equal the two ends. -/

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

def Label (S : Parts α) (g : Part α) := #(heads S g) = 3

def box (S P J : Parts α) := P.filter fun g => heads S g = J

def Popular (S P J : Parts α) :=
  #J = 3 ∧ ∃ g ∈ box S P J, ∃ h ∈ box S P J, g ≠ h ∧ (g.1 ∩ h.1).Nonempty

theorem mem_box : g ∈ box S P J ↔ g ∈ P ∧ heads S g = J := mem_filter

theorem head_sub (S : Parts α) (g : Part α) : heads S g ⊆ S :=
  (heads_sub _ _).trans (members_sub _ _)

theorem Label.all (d : Label S g) (o : Product F S P) (p : g ∈ P) :
    heads S g = members S g :=
  eq_of_subset_of_card_le (heads_sub _ _) ((o.members_bound p).trans (Eq.ge d))

theorem Product.anchor_ne (o : Product F S P) (u : i ∈ S) (v : j ∈ S)
    (n : i ≠ j) (c : a ∈ i.1) (d : b ∈ j.1) : a ≠ b :=
  fun q => n (o.rep_unique u v (q ▸ c) d)

theorem three_core (o : Product F S P) (p : g ∈ P) (u : i ∈ S) (v : j ∈ S) (w : k ∈ S)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (e : a ∈ g.1) (a' : a ∈ i.1) (f : b ∈ g.1) (b' : b ∈ j.1)
    (h : c ∈ g.1) (c' : c ∈ k.1) : g.1 = {a,b,c} := by
  have count := card_triple_eq_three_iff.mpr ⟨o.anchor_ne u v ij a' b',
    o.anchor_ne u w ik a' c',o.anchor_ne v w jk b' c'⟩
  exact (eq_of_subset_of_card_le (insert_subset e (insert_subset f (singleton_subset_iff.mpr h)))
    ((o.pair _ p).core.le.trans count.ge)).symm

theorem Label.point (d : Label S g) (o : Product F S P) (p : g ∈ P)
    (e : a ∈ g.1) : ∃ i ∈ heads S g, a ∈ i.1 := by
  obtain ⟨i,j,k,ij,ik,jk,q⟩ := card_eq_three.mp d
  have u : i ∈ heads S g := by rw [q];simp
  have v : j ∈ heads S g := by rw [q];simp
  have w : k ∈ heads S g := by rw [q];simp
  obtain ⟨x,l,m⟩ := anchor (mem_heads.mp u).1
  obtain ⟨y,r,s⟩ := anchor (mem_heads.mp v).1
  obtain ⟨z,t,h⟩ := anchor (mem_heads.mp w).1
  have c := three_core o p (head_sub _ _ u) (head_sub _ _ v) (head_sub _ _ w)
    ij ik jk l m r s t h
  simp only [c,mem_insert,mem_singleton] at e
  rcases e with rfl | rfl | rfl
  · exact ⟨_,u,m⟩
  · exact ⟨_,v,s⟩
  exact ⟨_,w,h⟩

theorem Label.free (d : Label S g) (o : Product F S P) (p : g ∈ P) :
    BaseFree S g := by
  intro i m s
  obtain ⟨a,e⟩ := card_pos.mp (by rw [(o.single _ m).left];decide : 0 < #i.1)
  have f : i ∈ members S g := mem_members.mpr ⟨m,a,mem_inter.mpr ⟨e,s e⟩⟩
  rw [←d.all o p] at f
  exact exclude_both o p m s f e e

theorem Label.held (d : Label S g) (o : Product F S P) (C : Family α) : Held S g C := by
  obtain ⟨i,j,k,n,_,_,q⟩ := card_eq_three.mp d
  exact two_heads o (by rw [q];simp) (by rw [q];simp) n _

theorem Label.served (d : Label S g) (o : Product F S P) (p : g ∈ P)
    (s : ∀ i ∈ heads S g, Paid C i (g.1 \ i.1)) : Served F S P g C :=
  no_base (d.free o p) (fun _ m => s _ (mem_demand.mp m).1)

theorem pay_other (o : Product F S P) (u : i ∈ S) (v : j ∈ S) (n : j ≠ i)
    (e : a ∈ g.1) (m : a ∈ j.1) (c : insert a i.1 ∈ C) : Paid C i (g.1 \ i.1) :=
  ⟨a,mem_sdiff.mpr ⟨e,disjoint_left.mp (o.reps _ v _ u n) m⟩,c⟩

theorem Label.separated (d : Label S g) (o : Product F S P) (p : g ∈ P)
    (l : i ∈ heads S g) (x : a ∈ g.1) (y : b ∈ g.1) (n : a ≠ b)
    (u : a ∈ i.1) (v : b ∈ i.1) : False := by
  have m := head_sub _ _ l
  exact d.free o p i m (by rw [near_two u v n (o.single _ m).left]; exact insert_subset x (singleton_subset_iff.mpr y))

end Representatives.Full
