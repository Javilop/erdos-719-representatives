module

public import RepBoxes

/-! A labelled triple of owners in cyclic order. Its three core points are anchors belonging to the respective disjoint representative pairs. -/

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

structure Trio (S : Parts α) (g i j k : Part α) (a b c : α) : Prop where
  first : i ∈ S
  second : j ∈ S
  third : k ∈ S
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  ai : a ∈ i.1
  bj : b ∈ j.1
  ck : c ∈ k.1
  di : i.2 = g.2
  dj : j.2 = g.2
  dk : k.2 = g.2
  core : g.1 = {a,b,c}

theorem Trio.rotate (t : Trio S g i j k a b c) : Trio S g j k i b c a :=
  ⟨t.second,t.third,t.first,t.jk,t.ij.symm,t.ik.symm,t.bj,t.ck,t.ai,t.dj,t.dk,t.di,by
    rw [t.core];ext u;simp only [mem_insert,mem_singleton];tauto⟩

theorem Trio.swap (t : Trio S g i j k a b c) : Trio S g j i k b a c :=
  ⟨t.second,t.first,t.third,t.ij.symm,t.jk,t.ik,t.bj,t.ai,t.ck,t.dj,t.di,t.dk,by
    rw [t.core,insert_comm]⟩

theorem Trio.flip (t : Trio S g i j k a b c) : Trio S g i k j a c b := t.swap.rotate

theorem Trio.head (t : Trio S g i j k a b c) : i ∈ heads S g :=
  mem_heads.mpr ⟨mem_members.mpr ⟨t.first,a,mem_inter.mpr ⟨t.ai,by rw [t.core];simp⟩⟩,t.di⟩

theorem Trio.list (t : Trio S g i j k a b c) (o : Product F S P) (h : g ∈ P) :
    heads S g = {i,j,k} := by
  have l := card_triple_eq_three_iff.mpr ⟨t.ij,t.ik,t.jk⟩
  exact (eq_of_subset_of_card_le (insert_subset t.head (insert_subset t.rotate.head
    (singleton_subset_iff.mpr t.rotate.rotate.head))) ((o.heads_bound h).trans l.ge)).symm

theorem Trio.label (t : Trio S g i j k a b c) (o : Product F S P) (h : g ∈ P) :
    Label S g := by
  rw [Label,t.list o h]
  exact card_triple_eq_three_iff.mpr ⟨t.ij,t.ik,t.jk⟩

theorem Trio.ab (t : Trio S g i j k a b c) (o : Product F S P) : a ≠ b :=
  o.anchor_ne t.first t.second t.ij t.ai t.bj

theorem Trio.tips (t : Trio S g i j k a b c) (o : Product F S P) :
    g.1 \ i.1 = {b,c} := by
  have v := disjoint_left.mp (o.reps _ t.second _ t.first t.ij.symm) t.bj
  have w := disjoint_left.mp (o.reps _ t.third _ t.first t.ik.symm) t.ck
  have e := t.ai
  ext u
  simp only [t.core,mem_sdiff,mem_insert,mem_singleton]
  grind only

theorem Trio.requests (t : Trio S g i j k a b c) (o : Product F S P)
    (h : g ∈ P) (r : Rich F S P g) :
    Ask F S P i {b,c} ∧ ¬∃ w ∈ P, FormI w i {b,c} := by
  have m : i ∈ demand F S P g := by rw [r.equal o h];exact t.head
  rw [←t.tips o]
  exact (mem_demand.mp m).2

theorem Label.trio (d : Label S g) (o : Product F S P) (p : g ∈ P) :
    ∃ i j k a b c, Trio S g i j k a b c := by
  obtain ⟨i,j,k,ij,ik,jk,q⟩ := card_eq_three.mp d
  have u : i ∈ heads S g := by rw [q];simp
  have v : j ∈ heads S g := by rw [q];simp
  have w : k ∈ heads S g := by rw [q];simp
  obtain ⟨x,l,m⟩ := anchor (mem_heads.mp u).1
  obtain ⟨y,r,s⟩ := anchor (mem_heads.mp v).1
  obtain ⟨z,t,h⟩ := anchor (mem_heads.mp w).1
  have c := three_core o p (head_sub _ _ u) (head_sub _ _ v) (head_sub _ _ w)
    ij ik jk l m r s t h
  exact ⟨i,j,k,x,y,z,head_sub _ _ u,head_sub _ _ v,head_sub _ _ w,ij,ik,jk,
    m,s,h,(mem_heads.mp u).2,(mem_heads.mp v).2,(mem_heads.mp w).2,c⟩

end Representatives.Full
