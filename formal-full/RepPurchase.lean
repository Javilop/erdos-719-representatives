module

public import RepAnchors

/-! Elementary purchases for paired groups. A prescribed face handles the omitted core point, and the face on that point and both ends handles all other blockers. -/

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

theorem insert_face (h : #E = 2) (m : a ∉ E) : #(insert a E) = 3 := by
  rw [card_insert_of_notMem m,h]

theorem Pair.has_end (p : Pair F g) : ∃ a, a ∈ g.2 :=
  card_pos.mp (by rw [p.ends];decide)

theorem Pair.has_core (p : Pair F g) : ∃ a, a ∈ g.1 :=
  card_pos.mp (by rw [p.core];decide)

theorem Pair.omitted (p : Pair F g) (f : #E = 2) (m : E ⊆ g.1) :
    ∃ a ∈ g.1, a ∉ E ∧ g.1.erase a = E := by
  obtain ⟨a,j,k⟩ := not_subset.mp (show ¬g.1 ⊆ E by
    intro q
    have := card_le_card q
    rw [p.core,f] at this
    omega)
  refine ⟨a,j,k,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro b i
    exact mem_erase.mpr ⟨fun l => k (l ▸ i),m i⟩
  have b := card_erase_add_one j
  rw [p.core] at b
  omega

theorem Pair.tip (p : Pair F g) (i : a ∈ g.1) (k : x ∈ g.2) :
    #(insert x (g.1.erase a)) = 3 := by
  have s := card_erase_add_one i
  rw [p.core] at s
  exact insert_face (by omega) (fun j => disjoint_left.mp p.apart.symm k (mem_erase.mp j).2)

theorem exact_quad (k : x ∈ g.2) (j : insert x (g.1.erase a) ∈ C) :
    Hits (pre S ∪ C) (quad g a) :=
  ⟨_,mem_union_right _ j,insert_subset (mem_union_right _ k) subset_union_left⟩

theorem ends_quad (i : a ∈ g.1) (k : insert a g.2 ∈ C)
    (n : a ≠ b) : Hits (pre S ∪ C) (quad g b) :=
  ⟨_,mem_union_right _ k,insert_subset (mem_union_left _ (mem_erase.mpr ⟨n,i⟩)) subset_union_right⟩

theorem Pair.both_faces (p : Pair F g) (i : a ∈ g.1) (k : x ∈ g.2) :
    Faces {insert x (g.1.erase a),insert a g.2} := by
  intro t l
  simp only [mem_insert,mem_singleton] at l
  rcases l with rfl | rfl
  · exact p.tip i k
  exact insert_face p.ends (disjoint_left.mp p.apart i)

theorem prescribed (S : Parts α) (i : a ∈ g.1) (k : x ∈ g.2) :
    Held S g {insert x (g.1.erase a),insert a g.2} := by
  intro b _
  by_cases n : a = b
  · subst b
    exact exact_quad k (mem_insert_self _ _)
  exact ends_quad i (by simp) n

theorem tips_buy (o : Product F S P) (m : i ∈ demand F S P g) :
    ∃ t, #t = 3 ∧ ∀ C, t ∈ C → Paid C i (g.1 \ i.1) := by
  have r := (mem_demand.mp m).2.1.size
  obtain ⟨a,l⟩ := card_pos.mp (by rw [r];decide : 0 < #(g.1 \ i.1))
  have s := members_sub _ _ (mem_heads.mp (mem_demand.mp m).1).1
  exact ⟨_,insert_face (o.single _ s).left (mem_sdiff.mp l).2,fun _ y => ⟨a,l,y⟩⟩

theorem buy_two (l : #t = 3) (m : #u = 3) :
    Faces {t,u} ∧ #({t,u} : Family α) ≤ 2 := by
  refine ⟨?_,card_le_two⟩
  intro v i
  simp only [mem_insert,mem_singleton] at i
  rcases i with rfl | rfl <;> assumption

theorem unique_base (o : Product F S P) (h : g ∈ P) (l : i ∈ S) (m : j ∈ S)
    (e : i.1 ⊆ g.1) (f : j.1 ⊆ g.1) : i = j := by
  by_contra ng
  have b := card_le_card (union_subset e f)
  rw [card_union_of_disjoint (o.reps _ l _ m ng),(o.single _ l).left,
    (o.single _ m).left,(o.pair _ h).core] at b
  omega

theorem exclude_both (o : Product F S P) (h : g ∈ P) (m : i ∈ S)
    (b : i.1 ⊆ g.1) (e : j ∈ heads S g) (k : a ∈ j.1) : a ∉ i.1 := by
  obtain ⟨f,u⟩ := mem_heads.mp e
  intro q
  have l := o.rep_unique (members_sub _ _ f) m k q
  subst j
  obtain ⟨x,a⟩ := (o.pair _ h).has_end
  apply (o.sp _ m _ h _ a).excludes
  exact touch_sub (insert_face (o.single _ m).left (disjoint_left.mp (o.single _ m).apart.symm (u.symm ▸ a)))
    (insert_subset (mem_union_right _ (u.symm ▸ a)) subset_union_left)
    (insert_subset_insert x b)

end Representatives.Full
