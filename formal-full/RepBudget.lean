module

public import RepLabel

/-! Counting unions of face sets. Shared faces only reduce the total price. -/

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

def Budget (A : Family α) (m : ℕ) := Faces A ∧ #A ≤ m

variable {m n : ℕ}

theorem Budget.union (a : Budget A m) (b : Budget B n) : Budget (A ∪ B) (m+n) :=
  ⟨a.1.union b.1,card_union_le _ _ |>.trans (Nat.add_le_add a.2 b.2)⟩

omit [DecidableEq α] in
theorem Budget.grow (a : Budget A m) (b : m ≤ n) : Budget A n := ⟨a.1,a.2.trans b⟩

theorem Budget.two (l : #t = 3) (r : #u = 3) : Budget {t,u} 2 := buy_two l r

omit [DecidableEq α] in
theorem Budget.one (l : #t = 3) : Budget {t} 1 :=
  ⟨fun _ h => by rw [mem_singleton.mp h,l],(card_singleton _).le⟩

theorem Budget.image {β : Type*} {V : Finset β} {f : β → Row α}
    (h : ∀ i ∈ V, #(f i) = 3) : Budget (V.image f) #V := by
  refine ⟨?_,card_image_le⟩
  intro t i
  obtain ⟨x,b,rfl⟩ := mem_image.mp i
  exact h _ b

theorem Budget.collect {β : Type*} {V : Finset β} {f : β → Family α} {l : β → ℕ}
    (h : ∀ i ∈ V, Budget (f i) (l i)) : Budget (V.biUnion f) (∑ i ∈ V, l i) := by
  refine ⟨?_,card_biUnion_le.trans (sum_le_sum fun _ i => (h _ i).2)⟩
  intro t a
  obtain ⟨i,b,c⟩ := mem_biUnion.mp a
  exact (h _ b).1 _ c

theorem Budget.total {β : Type*} {V : Finset β} {f : β → Family α}
    (h : ∀ i ∈ V, Budget (f i) m) : Budget (V.biUnion f) (m * #V) := by
  have a := Budget.collect (l := fun _ => m) h
  rw [sum_const] at a
  rw [Nat.mul_comm]
  exact a

theorem Budget.buy {β : Type*} {V : Finset β} {f : β → Family α → Prop} {l : β → ℕ}
    (q : ∀ i ∈ V, ∃ A, Budget A (l i) ∧ f i A) :
    ∃ B, Budget B (∑ i ∈ V, l i) ∧ ∀ i ∈ V, ∃ A ⊆ B, f i A := by
  have g : ∀ i, ∃ A, i ∈ V → Budget A (l i) ∧ f i A := by
    intro i
    by_cases h : i ∈ V
    · obtain ⟨A,b⟩ := q _ h
      exact ⟨A,fun _ => b⟩
    exact ⟨∅,fun x => False.elim (h x)⟩
  choose a h using g
  exact ⟨_,Budget.collect (f := a) (l := l) (fun _ x => (h _ x).1),
    fun _ x => ⟨_,fun _ y => mem_biUnion.mpr ⟨_,x,y⟩,(h _ x).2⟩⟩

def stack (i : Part α) (T : Row α) := T.image fun x => insert x i.1

theorem stack_size (o : Product F S P) (m : i ∈ S) (e : j ∈ S)
    (n : j ≠ i) (l : T ⊆ j.1) : Budget (stack i T) #T :=
  Budget.image fun _ f => insert_face (o.single _ m).left (disjoint_left.mp (o.reps _ e _ m n) (l f))

theorem stack_pays (o : Product F S P) (m : i ∈ S) (e : j ∈ S) (n : j ≠ i)
    (a : j ∈ heads S g) (f : stack i j.1 ⊆ C) : Paid C i (g.1 \ i.1) := by
  obtain ⟨x,y,z⟩ := anchor (mem_heads.mp a).1
  exact pay_other o m e n y z (f (mem_image_of_mem _ z))

end Representatives.Full
