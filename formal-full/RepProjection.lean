module

public import RepPattern

/-! Lifting the finite test. Only the two extra ends must be among the seven named points. The projected core may lose points outside the chart. -/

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

namespace Pattern

variable {φ : Point ↪ α} {m n : Word} {d₁ d₂ : Point}

def projection (φ : Point ↪ α) (t : Row α) := univ.filter fun p => φ p ∈ t

theorem mem_projection : d₁ ∈ projection φ t ↔ φ d₁ ∈ t := by simp [projection]

theorem maps : m.map φ ⊆ t ↔ m ⊆ projection φ t := by
  constructor
  · intro l a e
    exact mem_projection.mpr (l (mem_map_of_mem φ e))
  intro l a e
  obtain ⟨p,h,rfl⟩ := mem_map.mp e
  exact mem_projection.mp (l h)

theorem projection_count (φ : Point ↪ α) (t : Row α) : #(projection φ t) ≤ #t :=
  (card_map (f := φ) (s := projection φ t)).ge.trans (card_le_card (maps.mpr (Subset.refl _)))

theorem projection_size (φ : Point ↪ α) (m : Word) (t : Row α) :
    #(m ∩ projection φ t) = #(m.map φ ∩ t) := by
  have e : (m ∩ projection φ t).map φ = m.map φ ∩ t := by
    ext x
    simp only [mem_map,mem_inter,mem_projection]
    grind only
  rw [←e,card_map]

theorem insert_project (φ : Point ↪ α) (p : Point) (t : Row α) :
    projection φ (insert (φ p) t) = insert p (projection φ t) := by
  ext a
  simp only [mem_projection,mem_insert,EmbeddingLike.apply_eq_iff_eq]

theorem size_side (φ : Point ↪ α) (p : Point) (m : Word) (g : Part α) :
    #(m ∩ insert p (projection φ g.1)) = #(m.map φ ∩ side g (φ p)) := by
  rw [←insert_project,projection_size]
  rfl

structure Foreign (φ : Point ↪ α) (g : Part α) : Prop where
  old_clear : ∀ a ∈ g.2, ∀ u ∈ old, Avoid (u.map φ) (side g a)
  raised : ∀ a ∈ g.2, ∃ t ∈ levers, Touch (t.map φ) (side g a)
  alone : ∀ t ∈ levers, ∃ a ∈ g.2, Avoid (t.map φ) (side g a)

theorem Foreign.end_named (r : Foreign φ g) (p : Pair F g) (l : a ∈ g.2) :
    ∃ d : Point, φ d = a := by
  obtain ⟨t,e,m⟩ := r.raised a l
  obtain ⟨b,k,v⟩ := r.alone t e
  have h := (side_unique m v (disjoint_left.mp p.apart.symm k)).1
  obtain ⟨d,_,z⟩ := mem_map.mp h
  exact ⟨_,z⟩

theorem Foreign.valid_tip (r : Foreign φ g) (p : Pair F g) (l : φ d₁ ∈ g.2) :
    d₁ ∈ tips (projection φ g.1) := by
  refine mem_filter.mpr ⟨mem_univ _,fun j => disjoint_left.mp p.apart.symm l
    (mem_projection.mp j),?_,?_⟩
  · intro v i
    rw [size_side]
    exact r.old_clear _ l v i
  obtain ⟨t,i,h⟩ := r.raised _ l
  exact ⟨t,i,by rw [size_side];exact h⟩

theorem Foreign.classify (r : Foreign φ g) (p : Pair F g) :
    ∃ d e, g.2 = ({d,e} : Word).map φ ∧ good (projection φ g.1) d e := by
  obtain ⟨a,b,n,y⟩ := card_eq_two.mp p.ends
  have f : a ∈ g.2 := by rw [y];simp
  have v : b ∈ g.2 := by rw [y];simp
  obtain ⟨d,rfl⟩ := r.end_named p f
  obtain ⟨e,rfl⟩ := r.end_named p v
  refine ⟨d,e,by simp [y],test _ (mem_powerset.mpr (subset_univ _))
    ((projection_count _ _).trans p.core.le) d (r.valid_tip p f) e (r.valid_tip p v)
    (fun q => n (congrArg φ q)) ?_⟩
  intro t i
  obtain ⟨c,m,h⟩ := r.alone t i
  rw [size_side,size_side]
  rw [y,mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · exact .inl h
  exact .inr h

end Pattern

end Representatives.Full
