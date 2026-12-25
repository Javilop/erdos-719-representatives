module

public import RepCriterion

/-! A row formulation. Here singles are the actual members of the input family. Assigning disjoint representative pairs gives the product used in the proof. -/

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

variable {mark : Row α → Row α}

structure Groups (F A : Family α) (P : Parts α) : Prop where
  size : ∀ t ∈ F, #t = 4
  subset : A ⊆ F
  pair : ∀ g ∈ P, Pair F g
  ss : Packing A
  sp : ∀ t ∈ A, ∀ g ∈ P, ∀ a ∈ g.2, Avoid t (side g a)
  pp : ∀ g ∈ P, ∀ h ∈ P, g ≠ h → ∀ a ∈ g.2, ∀ b ∈ h.2, Avoid (side g a) (side h b)

structure Marks (A : Family α) (mark : Row α → Row α) : Prop where
  subset : ∀ t ∈ A, mark t ⊆ t
  size : ∀ t ∈ A, #(mark t) = 2
  apart : ∀ t ∈ A, ∀ u ∈ A, t ≠ u → Disjoint (mark t) (mark u)

def NoRecip (A : Family α) (mark : Row α → Row α) :=
  ∀ t ∈ A, ∀ u ∈ A, t ≠ u → Disjoint (mark t) u ∨ Disjoint (mark u) t

def position (mark : Row α → Row α) (t : Row α) : Part α := (mark t,t \ mark t)

def marked (A : Family α) (mark : Row α → Row α) := A.image (position mark)

theorem Groups.four (g : Groups F A P) (h : t ∈ A) : #t = 4 := g.size _ (g.subset h)

theorem Marks.owner_eq (m : Marks A mark) (h : t ∈ A) : owner (position mark t) = t :=
  union_sdiff_of_subset (m.subset _ h)

theorem Marks.inject (m : Marks A mark) (a : t ∈ A) (b : u ∈ A)
    (e : position mark t = position mark u) : t = u := by
  rw [←m.owner_eq a,e,m.owner_eq b]

theorem Marks.count (m : Marks A mark) : #(marked A mark) = #A :=
  card_image_of_injOn fun _ a _ b e => m.inject a b e

theorem Groups.attach (g : Groups F A P) (m : Marks A mark) : Product F (marked A mark) P := by
  refine ⟨g.size,?_,g.pair,?_,?_,g.pp,?_⟩
  · intro i h
    obtain ⟨t,a,rfl⟩ := mem_image.mp h
    refine ⟨m.size _ a,?_,?_,by rw [m.owner_eq a];exact g.subset a⟩
    · change #(t \ mark t) = 2
      rw [card_sdiff_of_subset (m.subset _ a),g.four a,m.size _ a]
    exact disjoint_left.mpr fun _ l q => (mem_sdiff.mp q).2 l
  · intro i h j l n
    obtain ⟨t,a,rfl⟩ := mem_image.mp h
    obtain ⟨u,b,rfl⟩ := mem_image.mp l
    rw [m.owner_eq a,m.owner_eq b]
    exact g.ss _ a _ b (fun e => n (congrArg _ e))
  · intro i h
    obtain ⟨t,a,rfl⟩ := mem_image.mp h
    rw [m.owner_eq a]
    exact g.sp _ a
  intro i h j l n
  obtain ⟨t,a,rfl⟩ := mem_image.mp h
  obtain ⟨u,b,rfl⟩ := mem_image.mp l
  exact m.apart _ a _ b (fun e => n (congrArg _ e))

theorem NoRecip.clean (d : NoRecip A mark) (F : Family α) (P : Parts α) :
    Clean F (marked A mark) P := by
  rintro t _ ⟨⟨i,m,j,l,⟨n,⟨x,h⟩,⟨y,k⟩⟩,_⟩,_⟩
  obtain ⟨u,a,rfl⟩ := mem_image.mp m
  obtain ⟨v,b,rfl⟩ := mem_image.mp l
  rcases d _ a _ b (fun e => n (congrArg _ e)) with r | r
  · exact disjoint_left.mp r (mem_inter.mp k).2 (mem_sdiff.mp (mem_inter.mp k).1).1
  exact disjoint_left.mp r (mem_inter.mp h).2 (mem_sdiff.mp (mem_inter.mp h).1).1

theorem Groups.use_marks (g : Groups F A P) (m : Marks A mark) (d : NoRecip A mark) :
    FullOutcome F (#A + #P) := by
  have v := clean_criterion (g.attach m) (d.clean _ _)
  rw [m.count] at v
  exact v

end Representatives.Full
