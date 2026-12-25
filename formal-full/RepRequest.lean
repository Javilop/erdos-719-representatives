module

public import RepTrade

/-! Requests come from two local rows of one single using opposite directions and different tips. In the absence of an improving trade, some paired group has its two ends touched separately. -/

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

def spot (i : Part α) (x u : α) := insert u (insert x i.1)

structure Local (F : Family α) (S P : Parts α) (i : Part α) (t : Row α) : Prop where
  present : t ∈ F
  avoids : ∀ j ∈ S, j ≠ i → Avoid t (owner j)
  free : ¬Blocked P t

structure AtTip (F : Family α) (S P : Parts α) (i : Part α) (x u : α) : Prop where
  direction : x ∈ i.2
  fresh : u ∉ owner i
  here : Local F S P i (spot i x u)

def Ask (F : Family α) (S P : Parts α) (i : Part α) (T : Row α) :=
  ∃ x y a b, AtTip F S P i x a ∧ AtTip F S P i y b ∧ x ≠ y ∧ a ≠ b ∧ T = {a,b}

def Paid (C : Family α) (i : Part α) (T : Row α) :=
  ∃ a ∈ T, insert a i.1 ∈ C

theorem Paid.mono (h : Paid A i T) (s : A ⊆ B) : Paid B i T :=
  let ⟨p,j,k⟩ := h;⟨p,j,s k⟩

theorem Ask.size (h : Ask F S P i T) : #T = 2 := by
  obtain ⟨_,_,_,_,_,_,_,n,rfl⟩ := h
  exact card_pair_eq_two_iff.mpr n

theorem Stable.owned (s : Stable F S P) (m : t ∈ F)
    (b : ¬Blocked P t) : ∃ i ∈ S, Touch t (owner i) := by
  by_contra ng
  apply s ∅ ∅ {t}
  refine ⟨empty_subset _,empty_subset _,by simp,singleton_subset_iff.mpr m,?_,by simp,?_,?_⟩
  · simp [Packing]
  · intro i j _ v l
    rw [mem_singleton.mp l]
    exact not_touch.mp fun h => ng ⟨_,j,h⟩
  intro g j _
  have x : ¬Blocks g t := fun h => b ⟨g,j,h⟩
  unfold Blocks at x
  push Not at x
  obtain ⟨a,d,e⟩ := x
  exact ⟨a,d,fun _ l => (mem_singleton.mp l).symm ▸ not_touch.mp e⟩

theorem Local.clear (h : Local F S P i t) (m : g ∈ P) :
    ∃ a ∈ g.2, Avoid t (side g a) := by
  have x : ¬ Blocks g t := fun q => h.free ⟨_,m,q⟩
  unfold Blocks at x
  push Not at x
  exact ⟨_,x.choose_spec.1,not_touch.mp x.choose_spec.2⟩

theorem near_two (a : x ∈ T) (b : y ∈ T) (n : x ≠ y) (m : #T = 2) : T = {x,y} :=
  (eq_of_subset_of_card_le (insert_subset a (singleton_subset_iff.mpr b))
    (m.le.trans (card_pair_eq_two_iff.mpr n).ge)).symm

theorem AtTip.apart (h : AtTip F S P i x a) (l : AtTip F S P i y b) (u : Single F i)
    (d : x ≠ y) (e : a ≠ b) : Avoid (spot i x a) (spot i y b) := by
  have sub : spot i x a ∩ spot i y b ⊆ i.1 := by
    intro w j
    have q := h.fresh
    have p := l.fresh
    have r := h.direction
    have s := l.direction
    simp only [owner,mem_union,not_or] at p q
    simp only [spot,mem_inter,mem_insert] at j
    grind only
  exact (card_le_card sub).trans u.left.le

structure Clash (g : Part α) (t u : Row α) (x y : α) : Prop where
  ends : g.2 = {x,y}
  ne : x ≠ y
  first : Touch t (side g x)
  second : Touch u (side g y)
  first_avoid : Avoid t (side g y)
  second_avoid : Avoid u (side g x)

theorem Stable.clash (o : Product F S P) (s : Stable F S P) (m : i ∈ S)
    (v : Local F S P i t) (w : Local F S P i u) (n : Avoid t u) :
    ∃ g ∈ P, ∃ x y, Clash g t u x y := by
  by_contra ng
  apply s {i} ∅ {t,u}
  refine ⟨singleton_subset_iff.mpr m,empty_subset _,by simp,
    insert_subset v.present (singleton_subset_iff.mpr w.present),?_,?_,?_,?_⟩
  · intro a j b k r
    simp only [mem_insert,mem_singleton] at j k
    rcases j with rfl | rfl <;> rcases k with rfl | rfl <;> first | exact n | exact n.flip | exact False.elim (r rfl)
  · rw [card_pair_eq_two_iff.mpr (n.ne (o.size _ v.present))]
    simp
  · intro j k e r l
    have b : j ≠ i := fun y => e (mem_singleton.mpr y)
    rcases (by simpa only [mem_insert,mem_singleton] using l : r = t ∨ r = u) with rfl | rfl
    · exact v.avoids j k b
    exact w.avoids j k b
  intro g k _
  obtain ⟨x,a,h⟩ := w.clear k
  obtain ⟨y,b,q⟩ := v.clear k
  by_cases f : Touch t (side g x)
  swap
  · exact ⟨x,a,by simp only [mem_insert,mem_singleton]; grind only [not_touch]⟩
  by_cases l : Touch u (side g y)
  swap
  · exact ⟨y,b,by simp only [mem_insert,mem_singleton]; grind only [not_touch]⟩
  have d : x ≠ y := fun e => q.excludes (e ▸ f)
  exact False.elim (ng ⟨g,k,x,y,near_two a b d (o.pair g k).ends,d,f,l,q,h⟩)

end Representatives.Full
