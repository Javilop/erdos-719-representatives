module

public import RepChoices

/-! For three single positions take a directed cycle. This also covers zero, one, and two single positions. -/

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

theorem three_orient (s : Packing A) (d : #A ≤ 3) : ∃ f, PointsTo A f := by
  by_cases h : #A ≤ 1
  · exact ⟨fun _ => ∅,⟨by simp [Avoid],fun t a u b n => False.elim
      (n (card_le_one.mp h _ a _ b))⟩⟩
  by_cases e : #A = 2
  · obtain ⟨t,u,n,rfl⟩ := card_eq_two.mp e
    let f := fun w : Row α => if w = t then u else t
    have q : ∀ w ∈ ({t,u} : Family α), f w ∈ ({t,u} : Family α) ∧ w ≠ f w := by
      intro w m
      simp only [f,mem_insert,mem_singleton] at m ⊢
      grind only
    refine ⟨f,fun w m => s _ m _ (q _ m).1 (q _ m).2,?_⟩
    intro w a v b k
    simp only [f,mem_insert,mem_singleton] at a b ⊢
    grind only
  obtain ⟨t,u,v,m,n,l,rfl⟩ := card_eq_three.mp (by omega : #A = 3)
  let f := fun w : Row α => if w = t then u else if w = u then v else t
  have q : ∀ w ∈ ({t,u,v} : Family α), f w ∈ ({t,u,v} : Family α) ∧ w ≠ f w := by
    intro w i
    simp only [f,mem_insert,mem_singleton] at i ⊢
    grind only
  refine ⟨f,fun w i => s _ i _ (q _ i).1 (q _ i).2,?_⟩
  intro w a z b k
  simp only [f,mem_insert,mem_singleton] at a b ⊢
  grind only

theorem three_singles (g : Groups F A P) (d : #A ≤ 3) : FullOutcome F (#A + #P) := by
  obtain ⟨_,r⟩ := three_orient g.ss d
  obtain ⟨_,m,h⟩ := oriented_marks g r
  exact g.use_marks m h

theorem three_singles_bound (g : Groups F A P) (d : #A ≤ 3)
    (n : #A + #P = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  (three_singles g d).bound n

end Representatives.Full
