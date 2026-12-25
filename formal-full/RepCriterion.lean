module

public import RepLast

/-! The exception-sensitive alternative and the covering number. The finite family is given. Neither a maximum packing nor a successful absence-of-exceptions test is assumed by the alternative. -/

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

def packingNumber (F : Family α) := (F.powerset.filter Packing).sup card

def HasCover (F : Family α) (n : ℕ) := ∃ C, Covers F C ∧ #C = n

/-- On a non-coverable input the default value is zero. Every four-uniform input
has a cover, so the default branch never occurs in the conclusions. -/
def coverNumber (F : Family α) :=
  if h : ∃ n, HasCover F n then Nat.find h else 0

def Clean (F : Family α) (S P : Parts α) := ∀ t ∈ F, ¬Exceptional S P t

def FullOutcome (F : Family α) (n : ℕ) :=
  (∃ A ⊆ F, Packing A ∧ #A = n + 1) ∨ ∃ C, Covers F C ∧ #C ≤ 3 * n

theorem packing_le (u : A ⊆ F) (e : Packing A) : #A ≤ packingNumber F :=
  le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr u,e⟩)

theorem packing_attained (F : Family α) :
    ∃ A ⊆ F, Packing A ∧ #A = packingNumber F := by
  have a : (F.powerset.filter Packing).Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Packing]⟩⟩
  obtain ⟨A,b,e⟩ := exists_mem_eq_sup _ a card
  obtain ⟨c,d⟩ := mem_filter.mp b
  exact ⟨A,mem_powerset.mp c,d,e.symm⟩

omit [DecidableEq α] in
theorem cover_le (h : Covers F C) : coverNumber F ≤ #C := by
  have q : ∃ n, HasCover F n := ⟨_,C,h,rfl⟩
  rw [coverNumber,dite_eq_left q]
  exact Nat.find_min' q ⟨C,h,rfl⟩

theorem face_pool (o : ∀ t ∈ F, #t = 4) :
    Covers F (F.biUnion (powersetCard 3)) := by
  constructor
  · intro t h
    obtain ⟨_,_,u⟩ := mem_biUnion.mp h
    exact (mem_powersetCard.mp u).2
  intro t h
  obtain ⟨q,a,b⟩ := exists_subset_card_eq (show 3 ≤ #t by rw [o _ h];decide)
  exact ⟨q,mem_biUnion.mpr ⟨_,h,mem_powersetCard.mpr ⟨a,b⟩⟩,a⟩

theorem cover_attained (o : ∀ t ∈ F, #t = 4) :
    ∃ C, Covers F C ∧ #C = coverNumber F := by
  have q : ∃ n, HasCover F n := ⟨_,_,face_pool o,rfl⟩
  rw [coverNumber,dite_eq_left q]
  exact Nat.find_spec q

theorem FullOutcome.bound {n : ℕ} (a : FullOutcome F n) (m : n = packingNumber F) :
    coverNumber F ≤ 3 * packingNumber F := by
  rcases a with ⟨A,u,p,c⟩ | ⟨C,d,e⟩
  · have := packing_le u p
    omega
  exact (cover_le d).trans (m ▸ e)

theorem criterion (o : Product F S P) :
    ((∃ I J A, Trade F S P I J A) ∧ Gain F S P) ∨
    ∃ C, Covers (target F S P) C ∧ #C ≤ 3 * (#S + #P) := by
  by_cases s : Stable F S P
  · exact .inr (stable_cover o s)
  unfold Stable at s
  push Not at s
  obtain ⟨I,J,A,t⟩ := s
  exact .inl ⟨⟨I,J,A,t⟩,t.realize o⟩

theorem clean_criterion (o : Product F S P) (h : Clean F S P) : FullOutcome F (#S + #P) := by
  rcases criterion o with ⟨_,a⟩ | ⟨C,c,b⟩
  · exact .inl a
  exact .inr ⟨C,⟨c.1,fun t m => c.2 _ (mem_target.mpr ⟨m,h t m⟩)⟩,b⟩

theorem representative_bound (o : Product F S P) (h : Clean F S P)
    (m : #S + #P = packingNumber F) : coverNumber F ≤ 3 * packingNumber F :=
  (clean_criterion o h).bound m

end Representatives.Full
