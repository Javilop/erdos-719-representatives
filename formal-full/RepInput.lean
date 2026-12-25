module

public import RepTwin

/-! Input consists only of four-sets, a list of singles and a list of ordinary pairs of rows. Distinct groups avoid one another. The input need not partition the family. -/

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

structure Input (F A : Family α) (J : Parts α) : Prop where
  size : ∀ t ∈ F, #t = 4
  subset : A ⊆ F
  pair : ∀ g ∈ J, Twin F g
  ss : Packing A
  sp : ∀ t ∈ A, ∀ g ∈ J, ∀ u ∈ ({g.1,g.2} : Family α), Avoid t u
  pp : ∀ g ∈ J, ∀ h ∈ J, g ≠ h →
    ∀ t ∈ ({g.1,g.2} : Family α), ∀ u ∈ ({h.1,h.2} : Family α), Avoid t u

def foldAll (J : Parts α) := J.image foldPair

theorem Input.attach (p : Input F A J) : Groups F A (foldAll J) := by
  refine ⟨p.size,p.subset,?_,p.ss,?_,?_⟩
  · intro g m
    obtain ⟨h,i,rfl⟩ := mem_image.mp m
    exact (p.pair _ i).encode p.size
  · intro t a g m x d
    obtain ⟨h,i,rfl⟩ := mem_image.mp m
    exact p.sp _ a _ i _ (((p.pair _ i).sides p.size).mpr ⟨_,d,rfl⟩)
  intro g a h b n x d y e
  obtain ⟨i,u,rfl⟩ := mem_image.mp a
  obtain ⟨j,v,rfl⟩ := mem_image.mp b
  exact p.pp _ u _ v (fun r => n (congrArg _ r))
    _ (((p.pair _ u).sides p.size).mpr ⟨_,d,rfl⟩)
    _ (((p.pair _ v).sides p.size).mpr ⟨_,e,rfl⟩)

theorem Input.count (p : Input F A J) : #(foldAll J) = #J := by
  apply card_image_of_injOn
  intro g a h b e
  have v := p.pair _ b
  have l : h.1 ∈ ({g.1,g.2} : Family α) := by
    rw [(p.pair _ a).sides p.size,e,←v.sides p.size]
    simp
  by_contra ng
  exact (p.pp _ a _ b ng _ l h.1 (by simp)).ne (p.size _ v.1) rfl

theorem Input.blocked (p : Input F A J) :
    Blocked (foldAll J) t ↔ ∃ g ∈ J, Touch t g.1 ∧ Touch t g.2 := by
  constructor
  · rintro ⟨h,m,d⟩
    obtain ⟨g,i,rfl⟩ := mem_image.mp m
    exact ⟨g,i,((p.pair _ i).blocks p.size).mp d⟩
  rintro ⟨g,i,d⟩
  exact ⟨_,mem_image_of_mem _ i,((p.pair _ i).blocks p.size).mpr d⟩

def Excluded (A : Family α) (J : Parts α) (mark : Row α → Row α) (t : Row α) :=
  (∃ u ∈ A, ∃ v ∈ A, u ≠ v ∧ ((u \ mark u) ∩ mark v).Nonempty ∧
    ((v \ mark v) ∩ mark u).Nonempty ∧ t = mark u ∪ mark v) ∧
  ¬∃ g ∈ J, Touch t g.1 ∧ Touch t g.2

def rest (F A : Family α) (J : Parts α) (mark : Row α → Row α) :=
  F.filter fun t => ¬Excluded A J mark t

theorem Input.excluded (p : Input F A J) (m : Marks A mark) :
    Exceptional (marked A mark) (foldAll J) t ↔ Excluded A J mark t := by
  rw [Exceptional,Excluded,p.blocked]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨i,a,j,b,⟨n,d,e⟩,s⟩
    obtain ⟨u,l,rfl⟩ := mem_image.mp a
    obtain ⟨v,q,rfl⟩ := mem_image.mp b
    exact ⟨_,l,_,q,fun r => n (congrArg _ r),d,e,s⟩
  rintro ⟨u,l,v,q,n,d,e,s⟩
  exact ⟨_,mem_image_of_mem _ l,_,mem_image_of_mem _ q,⟨fun r => n (m.inject l q r),d,e⟩,s⟩

theorem Input.rest_eq (p : Input F A J) (m : Marks A mark) :
    target F (marked A mark) (foldAll J) = rest F A J mark := by
  ext t
  rw [mem_target,rest,mem_filter,p.excluded m]

end Representatives.Full
