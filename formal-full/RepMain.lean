module

public import RepInput

/-! Main theorem in row coordinates. No choice of representatives is required as input for the two principal corollaries. -/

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

theorem Input.packing (p : Input F A J) :
    ∃ B ⊆ F, Packing B ∧ #B = #A + #J := by
  obtain ⟨u,v,w⟩ := append_rows (B := J) p.size p.subset p.ss Prod.fst
    (fun _ i => (p.pair _ i).1)
    (fun _ i _ j n => p.pp _ i _ j n _ (mem_insert_self _ _) _ (mem_insert_self _ _))
    (fun _ i _ l => p.sp _ l _ i _ (mem_insert_self _ _))
  exact ⟨_,u,v,w⟩

theorem Input.size_le (p : Input F A J) : #A + #J ≤ packingNumber F := by
  obtain ⟨_,u,v,w⟩ := p.packing
  exact w ▸ packing_le u v

/-- The exception-sensitive theorem for supplied disjoint representatives. -/
theorem disjoint_representatives (p : Input F A J) (m : Marks A mark) :
    (∃ B ⊆ F, Packing B ∧ #B = #A + #J + 1) ∨
    ∃ C, Covers (rest F A J mark) C ∧ #C ≤ 3 * (#A + #J) := by
  have v := criterion (p.attach.attach m)
  rw [Gain,m.count,p.count,p.rest_eq m] at v
  exact v.imp And.right id

/-- Section 2, maximum-product consequence. -/
theorem full_bound (p : Input F A J) (m : Marks A mark) (h : ∀ t ∈ F, ¬Excluded A J mark t)
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F := by
  apply representative_bound (p.attach.attach m)
  · intro t i
    rw [p.excluded m]
    exact h _ i
  rw [m.count,p.count,n]

theorem input_three (p : Input F A J) (h : #A ≤ 3) : FullOutcome F (#A + #J) := by
  have v := three_singles p.attach h
  rw [p.count] at v
  exact v

theorem input_common (p : Input F A J) (c : #D = 2) (l : ∀ t ∈ A, D ⊆ t) :
    FullOutcome F (#A + #J) := by
  have v := common_pair p.attach c l
  rw [p.count] at v
  exact v

theorem input_three_bound (p : Input F A J) (h : #A ≤ 3)
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  (input_three p h).bound n

theorem input_common_bound (p : Input F A J) (c : #D = 2) (l : ∀ t ∈ A, D ⊆ t)
    (n : #A + #J = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  (input_common p c l).bound n

end Representatives.Full
