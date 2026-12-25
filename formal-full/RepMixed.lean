module

public import RepOverlap
public import RepPlan

/-! Section 11. Opposite directions at the common owner give a request which has neither possible form of witness. Thus the original injectivity assertion also follows. -/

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

theorem Valid.no_first (p : Valid F S P v₁) (o : Product F S P)
    (u : One v₁) (j : g ∈ P) (r : FormI g v₁.i {v₁.b,x}) : False := by
  have a : v₁.A ∈ v₁.help.2 := by rw [u.1];simp
  have b : v₁.b ∈ g.2 := by rw [←r.2];simp
  have z : insert v₁.b v₁.i.1 ⊆ side v₁.help v₁.A := by
    rw [p.first]
    exact insert_subset (mem_insert_of_mem u.2.2)
      (insert_subset (mem_insert_of_mem u.2.1) (singleton_subset_iff.mpr (mem_insert_self _ _)))
  have d := o.pair_unique j p.help b a (touch_sub
    (o.other_face p.trio.first p.trio.second p.trio.ij p.trio.bj)
    (insert_subset_insert _ r.1) z)
  have f := r.1 p.mateL
  rw [d] at f
  exact disjoint_left.mp (o.pair _ p.help).apart f a

theorem mixed_no_second (o : Product F S P) (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help)
    (d : x ∈ v₂.src.1 \ v₁.i.1) (j : g ∈ P) (r : FormII g v₁.i {v₁.b,x}) : False := by
  have b : v₁.b ∈ g.1 := (mem_sdiff.mp (show v₁.b ∈ g.1 \ v₁.i.1 by rw [←r.2.2];simp)).1
  have f : x ∈ g.1 := (mem_sdiff.mp (show x ∈ g.1 \ v₁.i.1 by rw [←r.2.2];simp)).1
  have n := mixed_disjoint o p q u v e
  have z := (mem_sdiff.mp d).1
  have b' : v₁.b ∈ v₁.src.1 := by rw [p.trio.core];simp
  obtain ⟨y,h⟩ := r.2.1
  obtain ⟨l,m⟩ := mem_inter.mp h
  rw [p.first,mem_insert,mem_singleton] at l
  rcases l with rfl | rfl
  · have w := o.common_end j p.hard.1 (r.1.symm.trans p.trio.di) m b
      (p.trio.ab o) (by rw [p.trio.core];simp) b'
    exact disjoint_left.mp n (w ▸ f) z
  have a : v₁.A ∈ v₂.src.1 := by
    have t : v₁.A ∈ v₂.help.2 := by rw [←e,u.1];simp
    rw [mixed_ends o p q u v e] at t
    rw [q.trio.core]
    simp only [mem_insert,mem_singleton] at t ⊢
    tauto
  have k : v₁.A ≠ x := fun t => (mem_sdiff.mp d).2 (t ▸ p.mateL)
  have w := o.common_end j q.hard.1
    (r.1.symm.trans (mem_heads.mp (mixed_head o p q u v e)).2) m f k a z
  exact disjoint_left.mp n b' (w ▸ b)

theorem Ask.opposite (a : Ask F S P i T) (x : α) :
    ∃ y b, x ≠ y ∧ b ∈ T ∧ AtTip F S P i y b := by
  obtain ⟨u,v,b,c,l,r,n,_,rfl⟩ := a
  by_cases h : x = u
  · exact ⟨v,c,by rw [h];exact n,by simp,r⟩
  exact ⟨u,b,h,mem_insert_self _ _,l⟩

theorem no_mixed (o : Product F S P) (s : Stable F S P)
    (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) : False := by
  have h := mixed_head o p q u v e
  have d : v₁.i ∈ demand F S P v₂.src := by rw [q.hard.2.1.equal o q.hard.1];exact h
  obtain ⟨x,_,_,_,l,_⟩ :=
    (p.trio.requests o p.hard.1 p.hard.2.1).1.order (o.single _ p.trio.first)
  obtain ⟨y,b,n,t,r⟩ := (mem_demand.mp d).2.1.opposite x
  have f : v₁.b ≠ b := fun m => disjoint_left.mp (mixed_disjoint o p q u v e)
    (show v₁.b ∈ v₁.src.1 by rw [p.trio.core];simp) (m.symm ▸ (mem_sdiff.mp t).1)
  have a : Ask F S P v₁.i {v₁.b,b} := ⟨x,y,v₁.b,b,l,r,n,f,rfl⟩
  obtain ⟨_,j,k⟩ := s.witness o p.trio.first a
  exact k.elim (p.no_first o u j) (fun w => mixed_no_second o p q u v e t j w.1)

theorem mixed_gain (o : Product F S P)
    (p : Valid F S P v₁) (q : Valid F S P v₂)
    (u : One v₁) (v : Two v₂) (e : v₁.help = v₂.help) :
    (∃ I J A, Trade F S P I J A) ∧ Gain F S P := by
  have t : ¬Stable F S P := fun s => no_mixed o s p q u v e
  unfold Stable at t
  push Not at t
  obtain ⟨I,J,A,w⟩ := t
  exact ⟨⟨I,J,A,w⟩,w.realize o⟩

theorem Plan.helper_injective {V : Finset (Job α)} (p : Plan F S P V)
    (o : Product F S P) (s : Stable F S P)
    (a : v₁ ∈ V) (b : v₂ ∈ V) (e : v₁.help = v₂.help) : v₁ = v₂ := by
  have r := p.valid _ a
  have t := p.valid _ b
  apply p.sole o a b e
  cases h : v₁.kind <;> cases k : v₂.kind
  · rfl
  · exact False.elim (no_mixed o s r t (r.one h) (t.two k) e)
  · exact False.elim (no_mixed o s t r (t.one k) (r.two h) e.symm)
  rfl

end Representatives.Full
