module

public import RepTrio

/-! Orient the two tips of each request. Three opposite pairs cannot all agree, so two owners supply the four rows for the simultaneous exchange. -/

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

theorem order_pair (f : a ≠ b) (h : ({a,b} : Row α) = {x,y}) :
    a = x ∧ b = y ∨ a = y ∧ b = x := by
  have p : a ∈ ({x,y} : Row α) := by rw [←h];simp
  have q : b ∈ ({x,y} : Row α) := by rw [←h];simp
  simp only [mem_insert,mem_singleton] at p q
  grind only

theorem Ask.order (h : Ask F S P i {a,b}) (i₀ : Single F i) :
    ∃ x y, i.2 = {x,y} ∧ x ≠ y ∧ AtTip F S P i x a ∧ AtTip F S P i y b := by
  obtain ⟨x,y,u,v,p,q,m,n,e⟩ := h
  rcases order_pair n e.symm with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨x,y,near_two p.direction q.direction m i₀.right,m,p,q⟩
  exact ⟨y,x,near_two q.direction p.direction m.symm i₀.right,m.symm,q,p⟩

theorem Ask.either (h : Ask F S P i {a,b}) (i₀ : Single F i) (d : i.2 = {x,y}) :
    AtTip F S P i x a ∧ AtTip F S P i y b ∨
    AtTip F S P i y a ∧ AtTip F S P i x b := by
  obtain ⟨u,v,e,n,p,q⟩ := h.order i₀
  rcases order_pair n (e.symm.trans d) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl ⟨p,q⟩
  exact .inr ⟨p,q⟩

structure Arrows (F : Family α) (S P : Parts α) (g i j k : Part α) (a b c x y : α) : Prop where
  trio : Trio S g i j k a b c
  ends : g.2 = {x,y}
  diff : x ≠ y
  first : AtTip F S P i x b
  second : AtTip F S P i y c
  third : AtTip F S P j y a
  fourth : AtTip F S P j x c

theorem Rich.arrows (r : Rich F S P g) (o : Product F S P) (h : g ∈ P) :
    ∃ i j k a b c x y, Arrows F S P g i j k a b c x y := by
  have l : Label S g := r.three o h
  obtain ⟨i,j,k,a,b,c,t⟩ := l.trio o h
  obtain ⟨x,y,f,d,A,B⟩ := (t.requests o h r).1.order (o.single _ t.first)
  have e := t.di.symm.trans f
  have e' : g.2 = {y,x} := e.trans (pair_comm _ _)
  have p := (t.swap.requests o h r).1.either (o.single _ t.second) (t.dj.trans e)
  have q := (t.rotate.rotate.requests o h r).1.either (o.single _ t.third) (t.dk.trans e)
  rcases p with ⟨C,D⟩ | ⟨C,D⟩
  swap
  · exact ⟨i,j,k,a,b,c,x,y,t,e,d,A,B,C,D⟩
  rcases q with ⟨E,G⟩ | ⟨E,G⟩
  · exact ⟨i,k,j,a,c,b,y,x,t.flip,e',d.symm,B,A,E,G⟩
  exact ⟨j,k,i,b,c,a,y,x,t.rotate,e',d.symm,D,C,G,E⟩

end Representatives.Full
