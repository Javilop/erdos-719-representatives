module

public import RepExchange

/-! A hard group has all three assigned requests and no second label with a shared anchor. A job passes one of its requests to a paired group outside its label class. -/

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

def Hard (F : Family α) (S P : Parts α) (g : Part α) :=
  g ∈ P ∧ Rich F S P g ∧ ¬Popular S P (heads S g)

theorem Hard.alone (r : Hard F S P g) (o : Product F S P)
    (p : h ∈ P) (l : heads S h = heads S g) (m : a ∈ g.1) (j : a ∈ h.1) : g = h := by
  by_contra ng
  exact r.2.2 ⟨r.2.1.three o r.1,g,mem_box.mpr ⟨r.1,rfl⟩,h,
    mem_box.mpr ⟨p,l⟩,ng,a,mem_inter.mpr ⟨m,j⟩⟩

theorem Trio.members (t : Trio S g i j k a b c) (o : Product F S P) (p : h ∈ P)
    (u : a' ∈ i.1) (v : b' ∈ j.1) (e : h.1 = {a',b',c}) :
    Full.members S h = {i,j,k} := by
  have bound := o.members_bound p
  have count := card_triple_eq_three_iff.mpr ⟨t.ij,t.ik,t.jk⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le _ (bound.trans count.ge)
  exact insert_subset (mem_members.mpr ⟨t.first,a',mem_inter.mpr ⟨u,by rw [e];simp⟩⟩)
    (insert_subset (mem_members.mpr ⟨t.second,b',mem_inter.mpr ⟨v,by rw [e];simp⟩⟩)
      (singleton_subset_iff.mpr (mem_members.mpr ⟨t.third,c,mem_inter.mpr ⟨t.ck,by rw [e];simp⟩⟩)))

theorem Trio.companion (t : Trio S g i j k a b c) (o : Product F S P)
    (r : Hard F S P g) (p : h ∈ P) (u : a' ∈ i.1) (v : b' ∈ j.1)
    (e : h.1 = {a',b',c}) (d : h.2 = g.2) : g = h := by
  have s : Trio S h i j k a' b' c :=
    ⟨t.first,t.second,t.third,t.ij,t.ik,t.jk,u,v,t.ck,
      t.di.trans d.symm,t.dj.trans d.symm,t.dk.trans d.symm,e⟩
  exact r.alone o p ((s.list o p).trans (t.list o r.1).symm)
    (a := c) (by rw [t.core];simp) (by rw [e];simp)

structure Job (α : Type*) where
  src : Part α
  help : Part α
  i : Part α
  j : Part α
  k : Part α
  a : α
  b : α
  c : α
  A : α
  B : α
  kind : Bool

def One (w : Job α) :=
  w.help.2 = {w.A,w.B} ∧ w.a ∈ w.help.1 ∧ w.b ∈ w.help.1

def Two (w : Job α) :=
  w.help.1 = {w.A,w.B,w.c} ∧ w.a ∈ w.help.2 ∧
  ∀ x ∈ w.help.2, x ∉ w.src.2 → x = w.a ∨ x = w.b

structure Valid (F : Family α) (S P : Parts α) (w : Job α) : Prop where
  hard : Hard F S P w.src
  help : w.help ∈ P
  trio : Trio S w.src w.i w.j w.k w.a w.b w.c
  first : w.i.1 = {w.a,w.A}
  second : w.j.1 = {w.b,w.B}
  data : if w.kind then Two w else One w

variable {z₁ z₂ : Job α}

theorem Valid.one (q : Valid F S P z₁) (m : z₁.kind = false) : One z₁ := by
  simpa only [m,Bool.false_eq_true,↓reduceIte] using q.data

theorem Valid.two (q : Valid F S P z₁) (m : z₁.kind = true) : Two z₁ := by
  simpa only [m,↓reduceIte] using q.data

theorem job_one (r : Hard F S P g) (p : h ∈ P) (t : Trio S g i j k a b c)
    (u : i.1 = {a,a'}) (v : j.1 = {b,b'}) (z : h.2 = {a',b'})
    (m : a ∈ h.1) (l : b ∈ h.1) :
    ∃ w : Job α, w.src = g ∧ Valid F S P w := by
  refine ⟨⟨g,h,i,j,k,a,b,c,a',b',false⟩,rfl,r,p,t,u,v,?_⟩
  exact ⟨z,m,l⟩

theorem job_two (r : Hard F S P g) (p : h ∈ P) (t : Trio S g i j k a b c)
    (u : i.1 = {a,a'}) (v : j.1 = {b,b'}) (z : h.1 = {a',b',c})
    (m : a ∈ h.2) (l : ∀ x ∈ h.2, x ∉ g.2 → x = a ∨ x = b) :
    ∃ w : Job α, w.src = g ∧ Valid F S P w := by
  refine ⟨⟨g,h,i,j,k,a,b,c,a',b',true⟩,rfl,r,p,t,u,v,?_⟩
  exact ⟨z,m,l⟩

end Representatives.Full
