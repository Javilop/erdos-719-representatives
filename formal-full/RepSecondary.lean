module

public import RepPrimary

/-! Second type of helper. The three representatives meeting its core have a common direction different from the helper ends. -/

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

theorem three_members_free (o : Product F S P) (h : g ∈ P) (d : #(members S g) = 3) :
    BaseFree S g := by
  intro i m s
  obtain ⟨a,u⟩ := card_pos.mp (by rw [(o.single _ m).left];decide : 0 < #i.1)
  have f := mem_members.mpr ⟨m,a,mem_inter.mpr ⟨u,s u⟩⟩
  obtain ⟨j,k,ij,ik,jk,e⟩ := head_triple d f
  have r : j ∈ members S g := by rw [e];simp
  have t : k ∈ members S g := by rw [e];simp
  have w := members_sub _ _ r
  have z := members_sub _ _ t
  obtain ⟨x,l,b⟩ := anchor r
  obtain ⟨y,c,p⟩ := anchor t
  have q : #(g.1 \ i.1) ≤ 1 := by rw [card_sdiff_of_subset s,(o.single _ m).left,(o.pair _ h).core]
  exact o.anchor_ne w z jk b p (card_le_one.mp q x (mem_sdiff.mpr ⟨l,
    disjoint_left.mp (o.reps _ w _ m ij.symm) b⟩) y (mem_sdiff.mpr ⟨c,
    disjoint_left.mp (o.reps _ z _ m ik.symm) p⟩))

theorem Valid.no_head (p : Valid F S P v₁) (o : Product F S P) (r : Two v₁)
    (l : i ∈ heads S v₁.help) : False := by
  obtain ⟨m,e⟩ := mem_heads.mp l
  rw [p.two_core o r] at m
  have u := (mem_heads.mp m).2
  exact disjoint_left.mp (o.single _ p.trio.first).apart p.trio.ai
    (by rw [p.trio.di,←u,e];exact r.2.1)

theorem Valid.secondary_served (p : Valid F S P v₁) (o : Product F S P) (r : Two v₁)
    (C : Family α) : Served F S P v₁.help C := by
  have d : #(members S v₁.help) = 3 := by
    rw [p.two_core o r]
    exact p.trio.label o p.hard.1
  exact no_base (three_members_free o p.help d) fun _ i =>
    False.elim (p.no_head o r (mem_demand.mp i).1)

theorem Valid.secondary_points (p : Valid F S P v₁) (o : Product F S P) :
    v₁.A ≠ v₁.B ∧ v₁.A ≠ v₁.c ∧ v₁.B ≠ v₁.c :=
  ⟨o.anchor_ne p.trio.first p.trio.second p.trio.ij p.mateL p.mateR,
   o.anchor_ne p.trio.first p.trio.third p.trio.ik p.mateL p.trio.ck,
   o.anchor_ne p.trio.second p.trio.third p.trio.jk p.mateR p.trio.ck⟩

theorem Valid.secondary_bill (p : Valid F S P v₁) (o : Product F S P)
    (k : v₁.kind = true) :
    bill v₁ = insert v₁.a (v₁.help.1.erase v₁.B) := by
  obtain ⟨u,_,v⟩ := p.secondary_points o
  rw [bill_two k,p.first,(p.two k).1]
  ext x
  simp only [mem_insert,mem_singleton,mem_erase]
  grind only

theorem Valid.secondary_done (p : Valid F S P v₁) (o : Product F S P)
    (k : v₁.kind = true) :
    ∃ C, Budget C 2 ∧ Done F S P v₁.help C ∧ bill v₁ ∈ C := by
  have r := p.two k
  have e : v₁.B ∈ v₁.help.1 := by rw [r.1];simp
  have a := o.pair _ p.help
  have w := prescribed S e r.2.1
  rw [←p.secondary_bill o k] at w
  exact ⟨_,Budget.two (p.bill_size o) (insert_face a.ends (disjoint_left.mp a.apart e)),
    ⟨w,p.secondary_served o r _⟩,mem_insert_self _ _⟩

theorem Valid.few_heads (p : Valid F S P v₁) (o : Product F S P) :
    #(heads S v₁.help) ≤ 1 := by
  cases k : v₁.kind with
  | false => exact p.primary_size o (p.one k)
  | true => exact card_le_one.mpr fun _ l _ _ => False.elim (p.no_head o (p.two k) l)

end Representatives.Full
