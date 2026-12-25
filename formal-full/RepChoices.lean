module

public import RepGroups

/-! Two ways to choose representatives. Remove a common pair, or direct each intersecting pair of singles so each row points to at most one other. -/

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

omit [DecidableEq α] in
theorem one_way (s : ∀ t ∈ A, mark t ⊆ t) (k : ∀ t ∈ A, #(mark t) = 2)
    (n : NoRecip A mark) : Marks A mark := by
  refine ⟨s,k,?_⟩
  intro t a u b e
  rcases n _ a _ b e with l | l
  · exact Disjoint.mono_right (s _ b) l
  exact (Disjoint.mono_right (s _ a) l).symm

theorem common_marks (g : Groups F A P) (c : #D = 2) (l : ∀ t ∈ A, D ⊆ t) :
    ∃ mark, Marks A mark ∧ NoRecip A mark := by
  let f := fun t => t \ D
  have v : NoRecip A f := by
    intro t a u b n
    have d : D = t ∩ u := eq_of_subset_of_card_le (subset_inter (l _ a) (l _ b))
      ((g.ss _ a _ b n).trans c.ge)
    left
    apply disjoint_left.mpr
    intro x h j
    exact (mem_sdiff.mp h).2 (by rw [d];exact mem_inter.mpr ⟨(mem_sdiff.mp h).1,j⟩)
  refine ⟨f,one_way (fun _ _ => sdiff_subset) ?_ v,v⟩
  intro t a
  rw [show f t = t \ D from rfl,card_sdiff_of_subset (l _ a),g.four a,c]

def PointsTo (A : Family α) (next : Row α → Row α) :=
  (∀ t ∈ A, Avoid t (next t)) ∧ ∀ t ∈ A, ∀ u ∈ A, t ≠ u →
    next t = u ∨ next u = t ∨ Disjoint t u

theorem oriented_marks (g : Groups F A P) {next : Row α → Row α} (d : PointsTo A next) :
    ∃ mark, Marks A mark ∧ NoRecip A mark := by
  have v : ∀ t, ∃ E, t ∈ A → E ⊆ t \ next t ∧ #E = 2 := by
    intro t
    by_cases h : t ∈ A
    · have a := card_sdiff_add_card_inter t (next t)
      have b : #(t ∩ next t) ≤ 2 := d.1 _ h
      rw [g.four h] at a
      obtain ⟨E,s,u⟩ := exists_subset_card_eq (show 2 ≤ #(t \ next t) by omega)
      exact ⟨E,fun _ => ⟨s,u⟩⟩
    exact ⟨∅,fun x => False.elim (h x)⟩
  choose f q using v
  have z : ∀ t ∈ A, f t ⊆ t := fun _ h => (subset_sdiff.mp (q _ h).1).1
  have e : NoRecip A f := by
    intro t a u b n
    rcases d.2 _ a _ b n with l | l | l
    · exact .inl (l ▸ (subset_sdiff.mp (q _ a).1).2)
    · exact .inr (l ▸ (subset_sdiff.mp (q _ b).1).2)
    exact .inl (Disjoint.mono_left (z _ a) l)
  exact ⟨f,one_way z (fun _ m => (q _ m).2) e,e⟩

theorem common_pair (g : Groups F A P) (c : #D = 2) (l : ∀ t ∈ A, D ⊆ t) :
    FullOutcome F (#A + #P) := by
  obtain ⟨_,m,d⟩ := common_marks g c l
  exact g.use_marks m d

theorem common_pair_bound (g : Groups F A P) (c : #D = 2) (l : ∀ t ∈ A, D ⊆ t)
    (n : #A + #P = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  (common_pair g c l).bound n

end Representatives.Full
