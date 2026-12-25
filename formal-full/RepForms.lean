module

public import RepWitness

/-! Every request is covered by one of the two witness forms. Form I takes precedence whenever any such witness exists. -/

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

theorem internal_anchor (l : AtTip F S P i x a) (v : Touch (spot i x a) (side g x))
    (p : Avoid (owner i) (side g x)) :
    a ∈ g.1 ∧ a ∉ i.1 ∧ (i.1 ∩ g.1).Nonempty := by
  obtain ⟨e,f,r⟩ := l.footprint v p
  have n : a ≠ x := fun q => l.fresh (q.symm ▸ mem_union_right _ l.direction)
  refine ⟨(mem_insert.mp e).resolve_left n,fun j => l.fresh (mem_union_left _ j),?_⟩
  have z : ¬owner i ∩ side g x ⊆ {x} := by
    intro k
    have := card_le_card k
    rw [card_singleton,f] at this
    omega
  obtain ⟨y,h,d⟩ := not_subset.mp z
  have q : y ≠ x := fun s => d (mem_singleton.mpr s)
  exact ⟨_,mem_inter.mpr ⟨(mem_insert.mp (r h)).resolve_left q,
    (mem_insert.mp (mem_inter.mp h).2).resolve_left q⟩⟩

theorem internal_form (l : AtTip F S P i x a) (m : AtTip F S P i y b) (s : Single F i)
    (u : Pair F g) (f : g.2 = {x,y}) (d : x ≠ y) (e : a ≠ b)
    (v : Touch (spot i x a) (side g x)) (w : Touch (spot i y b) (side g y))
    (p : Avoid (owner i) (side g x)) (q : Avoid (owner i) (side g y)) :
    FormII g i {a,b} := by
  obtain ⟨j,k,z⟩ := internal_anchor l v p
  obtain ⟨r,h,_⟩ := internal_anchor m w q
  refine ⟨(near_two l.direction m.direction d s.right).trans f.symm,z,?_⟩
  apply eq_of_subset_of_card_le (insert_subset (mem_sdiff.mpr ⟨j,k⟩)
    (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨r,h⟩)))
  have l' := card_pos.mpr z
  have b := card_sdiff_add_card_inter g.1 i.1
  rw [inter_comm,u.core] at b
  rw [card_pair_eq_two_iff.mpr e]
  omega

theorem Clash.forms (o : Product F S P) (h : i ∈ S) (k : g ∈ P)
    (l : AtTip F S P i x a) (m : AtTip F S P i y b) (z : x ≠ y) (n : a ≠ b)
    (r : Clash g (spot i x a) (spot i y b) c d) :
    FormI g i {a,b} ∨ FormII g i {a,b} := by
  have u := o.pair _ k
  have p : c ∈ g.2 := by rw [r.ends];simp
  have q : d ∈ g.2 := by rw [r.ends];simp
  have e := disjoint_left.mp u.apart.symm p
  have f := disjoint_left.mp u.apart.symm q
  have g₁ := tip_or_dir r.first r.first_avoid r.second r.second_avoid f e
  have g₂ := tip_or_dir r.second r.second_avoid r.first r.first_avoid e f
  have y₁ := o.sp _ h _ k _ p
  have y₂ := o.sp _ h _ k _ q
  rcases g₁ with rfl | rfl <;> rcases g₂ with rfl | rfl
  · exact .inl ⟨external_base l m (o.single _ h) r.first r.second y₁ y₂ z,r.ends.symm⟩
  · have t := (l.footprint r.first y₁).2.1
    rw [core_eq l.fresh] at t
    exact False.elim (other_external u q t y₂ (mem_union_right _ m.direction))
  · have t := (m.footprint r.second y₂).2.1
    rw [core_eq m.fresh] at t
    exact False.elim (other_external u p t y₁ (mem_union_right _ l.direction))
  exact .inr (internal_form l m (o.single _ h) u r.ends z n r.first r.second y₁ y₂)

def Assigned (F : Family α) (S P : Parts α) (g i : Part α) :=
  Ask F S P i (g.1 \ i.1) ∧ ¬∃ h ∈ P, FormI h i (g.1 \ i.1)

def Need (F : Family α) (S P : Parts α) (g i : Part α) (T : Row α) :=
  FormI g i T ∨ FormII g i T ∧ Assigned F S P g i

theorem Stable.witness (o : Product F S P) (s : Stable F S P) (h : i ∈ S)
    (l : Ask F S P i T) : ∃ g ∈ P, Need F S P g i T := by
  by_cases q : ∃ h ∈ P, FormI h i T
  · obtain ⟨g,f,j⟩ := q
    exact ⟨g,f,.inl j⟩
  have l' := l
  obtain ⟨x,y,a,b,p,r,m,n,rfl⟩ := l
  obtain ⟨g,k,c,d,w⟩ := s.clash o h p.here r.here (p.apart r (o.single _ h) m n)
  have f := (w.forms o h k p r m n).resolve_left (fun f => q ⟨g,k,f⟩)
  exact ⟨g,k,.inr ⟨f,by rw [Assigned,←f.2.2]; exact ⟨l',q⟩⟩⟩

end Representatives.Full
