module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The disjoint representative criterion. A single is recorded by its two marked points and its two other points. A paired group is recorded by its common triple and its two ends. -/

@[expose] public section
noncomputable section
namespace Representatives.Full
open Finset
open scoped Classical
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

abbrev Row (α : Type*) := Finset α
abbrev Family (α : Type*) := Finset (Row α)
abbrev Part (α : Type*) := Row α × Row α
abbrev Parts (α : Type*) := Finset (Part α)
variable
  {F A B C L R : Family α} {S P I J K : Parts α} {i j k l g h f : Part α}
  {U W H T E D Q t u v w p q r s : Row α}
  {a b c d e x y z a' b' c' x' y' : α}

def owner (i : Part α) := i.1 ∪ i.2
def side (g : Part α) (a : α) := insert a g.1

def Touch (t u : Row α) := 3 ≤ #(t ∩ u)
def Avoid (t u : Row α) := #(t ∩ u) ≤ 2
def Packing (A : Family α) := ∀ t ∈ A, ∀ u ∈ A, t ≠ u → Avoid t u
def Faces (A : Family α) := ∀ t ∈ A, #t = 3
def Hits (A : Family α) (t : Row α) := ∃ q ∈ A, q ⊆ t
def Covers (F C : Family α) := Faces C ∧ ∀ t ∈ F, Hits C t
def Blocks (g : Part α) (t : Row α) := ∀ a ∈ g.2, Touch t (side g a)
def Blocked (P : Parts α) (t : Row α) := ∃ g ∈ P, Blocks g t

def Reciprocal (i j : Part α) :=
  i ≠ j ∧ (i.2 ∩ j.1).Nonempty ∧ (j.2 ∩ i.1).Nonempty

def Exceptional (S P : Parts α) (t : Row α) :=
  (∃ i ∈ S, ∃ j ∈ S, Reciprocal i j ∧ t = i.1 ∪ j.1) ∧ ¬Blocked P t

def target (F : Family α) (S P : Parts α) := F.filter fun t => ¬ Exceptional S P t

structure Single (F : Family α) (i : Part α) : Prop where
  left : #i.1 = 2
  right : #i.2 = 2
  apart : Disjoint i.1 i.2
  present : owner i ∈ F

structure Pair (F : Family α) (g : Part α) : Prop where
  core : #g.1 = 3
  ends : #g.2 = 2
  apart : Disjoint g.1 g.2
  present : ∀ a ∈ g.2, side g a ∈ F

structure Product (F : Family α) (S P : Parts α) : Prop where
  size : ∀ t ∈ F, #t = 4
  single : ∀ i ∈ S, Single F i
  pair : ∀ g ∈ P, Pair F g
  ss : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Avoid (owner i) (owner j)
  sp : ∀ i ∈ S, ∀ g ∈ P, ∀ a ∈ g.2, Avoid (owner i) (side g a)
  pp : ∀ g ∈ P, ∀ h ∈ P, g ≠ h → ∀ a ∈ g.2, ∀ b ∈ h.2, Avoid (side g a) (side h b)
  reps : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint i.1 j.1

theorem mem_target : t ∈ target F S P ↔ t ∈ F ∧ ¬ Exceptional S P t := mem_filter

theorem Touch.flip (h : Touch t u) : Touch u t := by rwa [Touch,inter_comm]
theorem Avoid.flip (h : Avoid t u) : Avoid u t := by rwa [Avoid,inter_comm]
theorem not_touch : ¬Touch t u ↔ Avoid t u := by unfold Touch Avoid;omega
theorem not_avoid : ¬Avoid t u ↔ Touch t u := by unfold Touch Avoid;omega
theorem Avoid.excludes (a : Avoid t u) (b : Touch t u) : False := not_touch.mpr a b

theorem Avoid.ne (h : Avoid t u) (s : #t = 4) : t ≠ u := by
  rintro rfl
  unfold Avoid at h
  rw [inter_self,s] at h
  omega

theorem Avoid.mono (h : Avoid t u) (s : p ⊆ t) (w : q ⊆ u) : Avoid p q :=
  le_trans (card_le_card (inter_subset_inter s w)) h

theorem touch_sub (s : #p = 3) (a : p ⊆ t) (b : p ⊆ u) : Touch t u :=
  le_trans s.ge (card_le_card (subset_inter a b))

theorem Touch.one (h : Touch t u) (s : #t = 4) : #(t \ u) ≤ 1 := by
  have := card_sdiff_add_card_inter t u
  unfold Touch at h
  omega

theorem Touch.missing (h : Touch t u) (s : #t = 4)
    (i : a ∈ t) (j : a ∉ u) (k : b ∈ t) (l : b ∉ u) : a = b :=
  card_le_one.mp (h.one s) _ (mem_sdiff.mpr ⟨i,j⟩) _ (mem_sdiff.mpr ⟨k,l⟩)

theorem Single.count (h : Single F i) : #(owner i) = 4 := by
  rw [owner,card_union_of_disjoint h.apart,h.left,h.right]

theorem Pair.count (h : Pair F g) (a : x ∈ g.2) : #(side g x) = 4 := by
  rw [side,card_insert_of_notMem (disjoint_left.mp h.apart.symm a),h.core]

omit [DecidableEq α] in
theorem Hits.mono (h : Hits A t) (s : A ⊆ B) : Hits B t :=
  let ⟨p,i,j⟩ := h; ⟨p,s i,j⟩

theorem Faces.union (h : Faces A) (s : Faces B) : Faces (A ∪ B) :=
  fun _ i => (mem_union.mp i).elim (h _) (s _)

theorem Product.rep_unique (o : Product F S P) (f : i ∈ S) (l : j ∈ S)
    (m : a ∈ i.1) (n : a ∈ j.1) : i = j :=
  by_contra fun ng => disjoint_left.mp (o.reps i f j l ng) m n

theorem Product.pair_unique (o : Product F S P) (f : g ∈ P) (l : h ∈ P)
    (m : a ∈ g.2) (n : b ∈ h.2) (t : Touch (side g a) (side h b)) : g = h :=
  by_contra fun ng => (o.pp _ f _ l ng _ m _ n).excludes t

end Representatives.Full
