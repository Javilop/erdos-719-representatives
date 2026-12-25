module

public import RepPieces

/-! The Erdős–Sauer application in Section 12, with the extremal number computed on the same vertex set. The decomposition needs only the supplied product and the emptiness test. -/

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

variable {V : Row α} {G M : Family α}

def admissible (V : Row α) :=
  (V.powersetCard 3).powerset.filter fun G => tetrahedra V G = ∅

def exThree (V : Row α) := (admissible V).sup card

def Decomposes (V : Row α) (G : Family α) :=
  ∃ C, Partition V G C ∧ #C + 3 * packingNumber (tetrahedra V G) = #G ∧ #C ≤ exThree V

theorem ex_attained (V : Row α) :
    ∃ G ⊆ V.powersetCard 3, tetrahedra V G = ∅ ∧ #G = exThree V := by
  have n : (admissible V).Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_⟩⟩
    apply eq_empty_of_forall_notMem
    intro t j
    obtain ⟨_,m,e⟩ := mem_tetra.mp j
    obtain ⟨q,a,b⟩ := exists_subset_card_eq (show 3 ≤ #t by omega)
    exact notMem_empty _ (e (mem_powersetCard.mpr ⟨a,b⟩))
  obtain ⟨G,i,f⟩ := exists_mem_eq_sup _ n card
  obtain ⟨s,h⟩ := mem_filter.mp i
  exact ⟨G,mem_powerset.mp s,h,f.symm⟩

theorem ex_le (h : G ⊆ V.powersetCard 3) (q : tetrahedra V G = ∅) : #G ≤ exThree V :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr h,q⟩)

theorem deletion (q : Covers (tetrahedra V G) C) : tetrahedra V (G \ C) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t i
  obtain ⟨s,m,k⟩ := mem_tetra.mp i
  have u := mem_tetra.mpr ⟨s,m,k.trans (sdiff_subset (t := C))⟩
  obtain ⟨a,j,l⟩ := q.2 _ u
  exact (mem_sdiff.mp (k (mem_powersetCard.mpr ⟨l,q.1 _ j⟩))).2 j

theorem deletion_bound (h : G ⊆ V.powersetCard 3) :
    #G ≤ exThree V + coverNumber (tetrahedra V G) := by
  obtain ⟨C,c,d⟩ := cover_attained (F := tetrahedra V G)
    (fun _ i => (mem_tetra.mp i).2.1)
  have x := ex_le (Subset.trans sdiff_subset h) (deletion c)
  have y := card_sdiff_add_card_inter G C
  have z : #(G ∩ C) ≤ #C := card_le_card inter_subset_right
  omega

theorem from_cover (h : G ⊆ V.powersetCard 3)
    (b : coverNumber (tetrahedra V G) ≤ 3 * packingNumber (tetrahedra V G)) :
    Decomposes V G := by
  obtain ⟨M,s,p,u⟩ := packing_attained (tetrahedra V G)
  have f := pieces_count h s p
  have d := deletion_bound h
  exact ⟨_,pieces_part h s p,by omega,by omega⟩

theorem erdos_sauer (h : G ⊆ V.powersetCard 3) (p : Input (tetrahedra V G) A J)
    (m : Marks A mark) (e : ∀ t ∈ tetrahedra V G, ¬Excluded A J mark t)
    (n : #A + #J = packingNumber (tetrahedra V G)) : Decomposes V G :=
  from_cover h (full_bound p m e n)

theorem erdos_three (h : G ⊆ V.powersetCard 3) (p : Input (tetrahedra V G) A J)
    (e : #A ≤ 3) (n : #A + #J = packingNumber (tetrahedra V G)) : Decomposes V G :=
  from_cover h (input_three_bound p e n)

theorem erdos_common (h : G ⊆ V.powersetCard 3) (p : Input (tetrahedra V G) A J)
    (c : #D = 2) (l : ∀ t ∈ A, D ⊆ t) (n : #A + #J = packingNumber (tetrahedra V G)) :
    Decomposes V G :=
  from_cover h (input_common_bound p c l n)

end Representatives.Full
