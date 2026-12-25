module

public import RepTotal

/-! Structure of the rows left by the two initial single faces. A double contact is precisely the obstruction that the theorem allows. -/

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

theorem Touch.includes (h : Touch t u) (k : #t = 4) (m : #E = 2) (s : E ⊆ t) :
    (E ∩ u).Nonempty := by
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp m
  have x : a ∈ ({a,b} : Row α) := by simp
  have y : b ∈ ({a,b} : Row α) := by simp
  by_cases q : a ∈ u
  · exact ⟨a,mem_inter.mpr ⟨x,q⟩⟩
  exact ⟨b,mem_inter.mpr ⟨y,by_contra (fun l => n (h.missing k (s x) q (s y) l))⟩⟩

structure Near (i : Part α) (t : Row α) : Prop where
  rep : i.1 ⊆ t
  someDir : (i.2 ∩ t).Nonempty
  notAll : ¬ i.2 ⊆ t

theorem near_of_miss (o : Product F S P) (m : i ∈ S) (l : Touch t (owner i))
    (f : ¬Hits (pre S) t) : Near i t := by
  have r := o.single _ m
  obtain ⟨x,u⟩ := l.flip.includes r.count r.left subset_union_left
  have e : ¬ i.2 ⊆ t := fun s => f
    ⟨_,mem_pre m (mem_inter.mp u).1,insert_subset (mem_inter.mp u).2 s⟩
  refine ⟨?_,l.flip.includes r.count r.right subset_union_right,e⟩
  obtain ⟨a,k,y⟩ := not_subset.mp e
  intro b d
  by_contra ng
  have n := l.flip.missing r.count (mem_union_right _ k) y (mem_union_left _ d) ng
  exact disjoint_left.mp r.apart d (n ▸ k)

theorem Near.cross (u : Near i t) (v : t = i.1 ∪ j.1) (w : Single F i) :
    (i.2 ∩ j.1).Nonempty := by
  obtain ⟨x,q⟩ := u.someDir
  obtain ⟨r,s⟩ := mem_inter.mp q
  rw [v,mem_union] at s
  exact ⟨x,mem_inter.mpr ⟨r,s.resolve_left (disjoint_left.mp w.apart.symm r)⟩⟩

theorem double_contact (o : Product F S P) (m : i ∈ S) (l : j ∈ S)
    (n : i ≠ j) (z : t ∈ F) (u : Near i t) (v : Near j t) :
    Reciprocal i j ∧ t = i.1 ∪ j.1 := by
  have a := o.single _ m
  have b := o.single _ l
  have e : t = i.1 ∪ j.1 := (eq_of_subset_of_card_le (union_subset u.rep v.rep)
    (by rw [o.size _ z,card_union_of_disjoint (o.reps _ m _ l n),a.left,b.left])).symm
  exact ⟨⟨n,u.cross e a,v.cross (e.trans (union_comm _ _)) b⟩,e⟩

theorem extend_face (l : #E = 3) (f : #t = 4) (u : E ⊆ t) :
    ∃ a ∈ t, a ∉ E ∧ t = insert a E := by
  obtain ⟨a,k,y⟩ := not_subset.mp (show ¬t ⊆ E by
    intro m
    have := card_le_card m
    omega)
  exact ⟨a,k,y,(eq_of_subset_of_card_le (insert_subset k u) (by
    rw [f,card_insert_of_notMem y,l])).symm⟩

theorem Near.locate (h : Near i t) (r : Single F i) (f : #t = 4) :
    ∃ x ∈ i.2, ∃ a ∉ owner i, t = spot i x a := by
  obtain ⟨x,u⟩ := h.someDir
  obtain ⟨l,m⟩ := mem_inter.mp u
  have e := insert_face r.left (disjoint_left.mp r.apart.symm l)
  obtain ⟨a,j,k,y⟩ := extend_face e f (insert_subset m h.rep)
  refine ⟨x,l,a,?_,y⟩
  intro b
  rcases mem_union.mp b with c | c
  · exact k (mem_insert_of_mem c)
  have n : x ≠ a := fun e => k (e ▸ mem_insert_self _ _)
  exact h.notAll (by rw [near_two l c n r.right];exact insert_subset m (singleton_subset_iff.mpr j))

theorem Stable.locate (s : Stable F S P) (o : Product F S P)
    (f : t ∈ target F S P) (b : ¬Blocked P t) (d : ¬Hits (pre S) t) :
    ∃ i ∈ S, ∃ x a, AtTip F S P i x a ∧ t = spot i x a := by
  obtain ⟨m,e⟩ := mem_target.mp f
  obtain ⟨i,l,q⟩ := s.owned m b
  have n := near_of_miss o l q d
  have w : Local F S P i t := by
    refine ⟨m,?_,b⟩
    intro j h y
    apply not_touch.mp
    intro a
    exact e ⟨⟨i,l,j,h,double_contact o l h y.symm m n (near_of_miss o h a d)⟩,b⟩
  obtain ⟨x,u,a,v,rfl⟩ := n.locate (o.single _ l) (o.size _ m)
  exact ⟨i,l,x,a,⟨u,v,w⟩,rfl⟩

end Representatives.Full
