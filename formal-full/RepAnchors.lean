module

public import RepForms

/-! A single owning a core point and having the right directions pays all but one of the possible blockers at that paired group. -/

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

def pre (S : Parts α) := S.biUnion fun i => i.1.image fun x => insert x i.2

def quad (g : Part α) (a : α) := (g.1.erase a) ∪ g.2

def Held (S : Parts α) (g : Part α) (C : Family α) :=
  ∀ a ∈ g.1, Hits (pre S ∪ C) (quad g a)

def Served (F : Family α) (S P : Parts α) (g : Part α) (C : Family α) :=
  ∀ i ∈ S, ∀ T, Need F S P g i T → Paid C i T

def members (S : Parts α) (g : Part α) :=
  S.filter fun i => (i.1 ∩ g.1).Nonempty

def heads (S : Parts α) (g : Part α) :=
  (members S g).filter fun i => i.2 = g.2

def demand (F : Family α) (S P : Parts α) (g : Part α) :=
  (heads S g).filter (Assigned F S P g)

def Rich (F : Family α) (S P : Parts α) (g : Part α) := 3 ≤ #(demand F S P g)

theorem mem_pre (m : i ∈ S) (e : a ∈ i.1) : insert a i.2 ∈ pre S :=
  mem_biUnion.mpr ⟨i,m,mem_image_of_mem _ e⟩

theorem mem_members : i ∈ members S g ↔ i ∈ S ∧ (i.1 ∩ g.1).Nonempty := mem_filter
theorem mem_heads : i ∈ heads S g ↔ i ∈ members S g ∧ i.2 = g.2 := mem_filter
theorem mem_demand : i ∈ demand F S P g ↔ i ∈ heads S g ∧ Assigned F S P g i := mem_filter

theorem demand_sub (F : Family α) (S P : Parts α) (g : Part α) :
    demand F S P g ⊆ heads S g := filter_subset _ _

theorem heads_sub (S : Parts α) (g : Part α) : heads S g ⊆ members S g := filter_subset _ _

theorem members_sub (S : Parts α) (g : Part α) : members S g ⊆ S := filter_subset _ _

theorem anchor (l : i ∈ members S g) : ∃ a ∈ g.1, a ∈ i.1 := by
  obtain ⟨a,h⟩ := (mem_members.mp l).2
  exact ⟨a,(mem_inter.mp h).2,(mem_inter.mp h).1⟩

theorem Product.members_bound (o : Product F S P) (h : g ∈ P) : #(members S g) ≤ 3 := by
  have pick : ∀ i : Part α, ∃ a, i ∈ members S g → a ∈ g.1 ∧ a ∈ i.1 := by
    intro i
    by_cases q : i ∈ members S g
    · obtain ⟨a,m⟩ := anchor q
      exact ⟨a,fun _ => m⟩
    obtain ⟨a,_⟩ := card_pos.mp (by rw [(o.pair g h).core];decide : 0 < #g.1)
    exact ⟨a,fun x => False.elim (q x)⟩
  choose f j using pick
  apply le_trans _ (o.pair _ h).core.le
  apply card_le_card_of_injOn f (fun _ x => (j _ x).1)
  exact fun _ a _ b e => o.rep_unique (members_sub _ _ a) (members_sub _ _ b)
    (j _ a).2 (e.symm ▸ (j _ b).2)

theorem Product.heads_bound (o : Product F S P) (h : g ∈ P) : #(heads S g) ≤ 3 :=
  (card_le_card (heads_sub _ _)).trans (o.members_bound h)

theorem Rich.equal (r : Rich F S P g) (o : Product F S P) (h : g ∈ P) :
    demand F S P g = heads S g :=
  eq_of_subset_of_card_le (demand_sub _ _ _ _) ((o.heads_bound h).trans r)

theorem Rich.three (r : Rich F S P g) (o : Product F S P) (h : g ∈ P) :
    #(heads S g) = 3 :=
  Nat.le_antisymm (o.heads_bound h) (le_trans r (card_le_card (demand_sub _ _ _ _)))

theorem Held.mono (h : Held S g A) (s : A ⊆ B) : Held S g B :=
  fun _ i => (h _ i).mono (union_subset_union (Subset.refl _) s)

theorem Served.mono (h : Served F S P g A) (s : A ⊆ B) : Served F S P g B :=
  fun _ i _ l => (h _ i _ l).mono s

theorem head_payment (m : i ∈ heads S g) (e : a ∈ i.1) (f : a ∈ g.1)
    (b : α) (n : a ≠ b) : Hits (pre S ∪ C) (quad g b) := by
  obtain ⟨j,r⟩ := mem_heads.mp m
  refine ⟨_,mem_union_left _ (mem_pre (members_sub _ _ j) e),?_⟩
  rw [r]
  exact insert_subset (mem_union_left _ (mem_erase.mpr ⟨n,f⟩)) subset_union_right

theorem two_heads (o : Product F S P) (m : i ∈ heads S g) (l : j ∈ heads S g)
    (n : i ≠ j) (C : Family α) : Held S g C := by
  obtain ⟨a,f,e⟩ := anchor (mem_heads.mp m).1
  obtain ⟨b,h,k⟩ := anchor (mem_heads.mp l).1
  intro c _
  by_cases q : a = c
  swap
  · exact head_payment m e f c q
  exact head_payment l k h c fun d => n
    (o.rep_unique (members_sub _ _ (mem_heads.mp m).1) (members_sub _ _ (mem_heads.mp l).1)
      e ((d.trans q.symm) ▸ k))

end Representatives.Full
