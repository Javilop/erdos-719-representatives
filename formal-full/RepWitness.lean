module

public import RepRequest

/-! The two forms of a witness. Each end must contain its tip and exactly two points of the single. -/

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

def FormI (g i : Part α) (T : Row α) := i.1 ⊆ g.1 ∧ T = g.2

def FormII (g i : Part α) (T : Row α) :=
  i.2 = g.2 ∧ (i.1 ∩ g.1).Nonempty ∧ T = g.1 \ i.1

theorem AtTip.footprint (p : AtTip F S P i x a) (l : Touch (spot i x a) t)
    (r : Avoid (owner i) t) :
    a ∈ t ∧ #(owner i ∩ t) = 2 ∧ owner i ∩ t ⊆ insert x i.1 := by
  have b : insert x i.1 ⊆ owner i := insert_subset (mem_union_right _ p.direction) subset_union_left
  have u : insert x i.1 ∩ t ⊆ owner i ∩ t := inter_subset_inter b (Subset.refl _)
  have f : a ∈ t := by
    by_contra ng
    apply r.excludes
    apply le_trans l
    apply card_le_card
    intro z j
    obtain ⟨m,n⟩ := mem_inter.mp j
    exact u (mem_inter.mpr ⟨(mem_insert.mp m).resolve_left (fun e => ng (e ▸ n)),n⟩)
  have g : spot i x a ∩ t ⊆ insert a (insert x i.1 ∩ t) := by
    intro z j
    simp only [spot,mem_inter,mem_insert] at j ⊢
    grind only
  have h := (le_trans l (card_le_card g)).trans (card_insert_le _ _)
  have k := card_le_card u
  unfold Avoid at r
  exact ⟨f,by omega,by rw [←eq_of_subset_of_card_le u (by omega)]; exact inter_subset_left⟩

theorem side_unique (l : Touch t (side g x)) (m : Avoid t (side g y)) (f : y ∉ g.1) :
    x ∈ t ∧ y ∉ t := by
  have a : x ∈ t := by
    by_contra ng
    apply m.excludes
    refine le_trans l (card_le_card ?_)
    intro z j
    obtain ⟨e,f⟩ := mem_inter.mp j
    exact mem_inter.mpr ⟨e,mem_insert_of_mem ((mem_insert.mp f).resolve_left
      (fun q => ng (q ▸ e)))⟩
  have b : 2 ≤ #(t ∩ g.1) := by
    have sub : t ∩ side g x ⊆ insert x (t ∩ g.1) := by
      intro z j
      simp only [side,mem_inter,mem_insert] at j ⊢
      grind only
    have := (le_trans l (card_le_card sub)).trans (card_insert_le _ _)
    omega
  refine ⟨a,fun e => ?_⟩
  have s : insert y (t ∩ g.1) ⊆ t ∩ side g y :=
    insert_subset (mem_inter.mpr ⟨e,mem_insert_self _ _⟩)
      (inter_subset_inter (Subset.refl _) (subset_insert _ _))
  have h := (card_le_card s).trans m
  rw [card_insert_of_notMem (fun y' => f (mem_inter.mp y').2)] at h
  omega

theorem tip_or_dir (l : Touch (spot i x a) (side g c)) (f : Avoid (spot i x a) (side g d))
    (r : Touch (spot i y b) (side g d)) (h : Avoid (spot i y b) (side g c))
    (u : d ∉ g.1) (v : c ∉ g.1) : c = a ∨ c = x := by
  have m := (side_unique l f u).1
  have n := (side_unique r h v).2
  simp only [spot,mem_insert] at m n
  grind only

theorem core_eq (m : x ∉ t) : t ∩ side g x = t ∩ g.1 := by
  ext a
  simp only [side,mem_inter,mem_insert]
  grind only

theorem other_external (h : Pair F g) (f : c ∈ g.2) (l : #(owner i ∩ g.1) = 2)
    (k : Avoid (owner i) (side g c)) : c ∉ owner i := by
  intro j
  have s : insert c (owner i ∩ g.1) ⊆ owner i ∩ side g c :=
    insert_subset (mem_inter.mpr ⟨j,mem_insert_self _ _⟩)
      (inter_subset_inter (Subset.refl _) (subset_insert _ _))
  have b := (card_le_card s).trans k
  rw [card_insert_of_notMem (fun m => disjoint_left.mp h.apart.symm f (mem_inter.mp m).2),l] at b
  omega

theorem external_base (l : AtTip F S P i x a) (m : AtTip F S P i y b) (s : Single F i)
    (v : Touch (spot i x a) (side g a)) (w : Touch (spot i y b) (side g b))
    (p : Avoid (owner i) (side g a)) (q : Avoid (owner i) (side g b))
    (n : x ≠ y) : i.1 ⊆ g.1 := by
  obtain ⟨_,e,f⟩ := l.footprint v p
  have r := (m.footprint w q).2.2
  rw [core_eq l.fresh] at e f
  rw [core_eq m.fresh] at r
  have sub : owner i ∩ g.1 ⊆ i.1 := by
    intro u j
    have k := mem_insert.mp (f j)
    have h := mem_insert.mp (r j)
    grind only
  rw [←eq_of_subset_of_card_le sub (by rw [e,s.left])]
  exact inter_subset_right

end Representatives.Full
