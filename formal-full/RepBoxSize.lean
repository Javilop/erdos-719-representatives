module

public import RepSmall

/-! Each three-owner class has at most four paired groups. The first two anchors determine a group uniquely. This also gives a uniform bound of eight faces per joint search. -/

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

theorem box_bound (o : Product F S P) (r : #J = 3) : #(box S P J) ≤ 4 := by
  by_cases n : (box S P J).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp n,card_empty]
    decide
  obtain ⟨g,y⟩ := n
  have sub : J ⊆ S := (mem_box.mp y).2 ▸ head_sub _ _
  obtain ⟨i,j,k,d,_,_,w⟩ := card_eq_three.mp r
  have u : i ∈ J := by rw [w];simp
  have v : j ∈ J := by rw [w];simp
  let G := {h // h ∈ box S P J}
  have first : ∀ h : G, i ∈ heads S h.val := fun h =>
    (mem_box.mp h.property).2.symm ▸ u
  have second : ∀ h : G, j ∈ heads S h.val := fun h =>
    (mem_box.mp h.property).2.symm ▸ v
  choose x p using fun h : G => anchor (mem_heads.mp (first h)).1
  choose z q using fun h : G => anchor (mem_heads.mp (second h)).1
  have b : #(box S P J).attach ≤ #(i.1 ×ˢ j.1) := by
    apply card_le_card_of_injOn (fun h : G => (x h,z h))
      (fun h _ => mem_product.mpr ⟨(p h).2,(q h).2⟩)
    intro h _ t _ e
    have a := congrArg Prod.fst e
    have c := congrArg Prod.snd e
    change x h = x t at a
    change z h = z t at c
    have m := (mem_heads.mp (first h)).2.symm.trans (mem_heads.mp (first t)).2
    exact Subtype.ext (o.common_end (mem_box.mp h.property).1 (mem_box.mp t.property).1 m
      (p h).1 (q h).1 (o.anchor_ne (sub u) (sub v) d (p h).2 (q h).2)
      (by rw [a];exact (p t).1) (by rw [c];exact (q t).1))
  rw [card_attach,card_product,(o.single _ (sub u)).left,(o.single _ (sub v)).left] at b
  exact b

def classes (S P : Parts α) := (crowded S P).image (heads S)

theorem classes_size (S P : Parts α) : #(classes S P) ≤ #P :=
  card_image_le.trans (card_le_card (filter_subset _ _))

theorem class_popular (m : J ∈ classes S P) : Popular S P J := by
  obtain ⟨g,u,rfl⟩ := mem_image.mp m
  exact (mem_crowded.mp u).2

theorem classes_sum (S P : Parts α) :
    (∑ J ∈ classes S P, 2 * #(box S P J)) = 2 * #(crowded S P) := by
  have e : (classes S P).biUnion (box S P) = crowded S P := by
    ext g
    constructor
    · intro l
      obtain ⟨J,u,m⟩ := mem_biUnion.mp l
      exact mem_crowded.mpr ⟨(mem_box.mp m).1,(mem_box.mp m).2.symm ▸ class_popular u⟩
    intro l
    exact mem_biUnion.mpr ⟨heads S g,mem_image_of_mem _ l,mem_box.mpr ⟨(mem_crowded.mp l).1,rfl⟩⟩
  have b : (classes S P : Set (Parts α)).PairwiseDisjoint (box S P) := by
    intro I _ J _ n
    exact disjoint_left.mpr fun _ l m => n ((mem_box.mp l).2.symm.trans (mem_box.mp m).2)
  rw [←e,card_biUnion b]
  simp only [Nat.two_mul,sum_add_distrib]

end Representatives.Full
