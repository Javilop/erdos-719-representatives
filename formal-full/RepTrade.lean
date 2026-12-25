module

public import RepBase

/-! An improving move discards at most three positions and inserts at most four named rows. The remaining paired positions can be chosen independently. -/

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

def Gain (F : Family α) (S P : Parts α) :=
  ∃ A ⊆ F, Packing A ∧ #A = #S + #P + 1

structure Trade (F : Family α) (S P I J : Parts α) (A : Family α) : Prop where
  singles : I ⊆ S
  pairs : J ⊆ P
  bound : #I + #J ≤ 3
  sub : A ⊆ F
  pk : Packing A
  gain : #A = #I + #J + 1
  ordinary : ∀ i ∈ S, i ∉ I → ∀ t ∈ A, Avoid t (owner i)
  choose : ∀ g ∈ P, g ∉ J → ∃ a ∈ g.2, ∀ t ∈ A, Avoid t (side g a)

def Stable (F : Family α) (S P : Parts α) :=
  ∀ I J A, ¬Trade F S P I J A

theorem append_rows {β : Type*} [DecidableEq β] {B : Finset β} (o : ∀ t ∈ F, #t = 4)
    (s : A ⊆ F) (p : Packing A) (u : β → Row α)
    (g : ∀ i ∈ B, u i ∈ F) (h : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → Avoid (u i) (u j))
    (l : ∀ i ∈ B, ∀ t ∈ A, Avoid t (u i)) :
    A ∪ B.image u ⊆ F ∧ Packing (A ∪ B.image u) ∧ #(A ∪ B.image u) = #A + #B := by
  have b : B.image u ⊆ F := by
    intro v j
    obtain ⟨i,k,rfl⟩ := mem_image.mp j
    exact g _ k
  have c : ∀ t ∈ A, ∀ v ∈ B.image u, Avoid t v := by
    intro t j v a
    obtain ⟨i,k,rfl⟩ := mem_image.mp a
    exact l _ k _ j
  refine ⟨union_subset s b,?_,?_⟩
  · intro t j v a n
    rcases mem_union.mp j with e | e <;> rcases mem_union.mp a with f | f
    · exact p _ e _ f n
    · exact c _ e _ f
    · exact (c _ f _ e).flip
    obtain ⟨i,k,rfl⟩ := mem_image.mp e
    obtain ⟨w,m,rfl⟩ := mem_image.mp f
    exact h _ k _ m (fun x => n (congrArg u x))
  have d : Disjoint A (B.image u) :=
    disjoint_left.mpr fun _ e f => (c _ e _ f).ne (o _ (s e)) rfl
  rw [card_union_of_disjoint d]
  exact congrArg (#A + ·) (card_image_of_injOn fun _ e _ f m => by_contra fun ng =>
    (h _ e _ f ng).ne (o _ (g _ e)) m)

theorem Trade.realize (a : Trade F S P I J A) (o : Product F S P) : Gain F S P := by
  obtain ⟨b,c,d⟩ := append_rows (B := S \ I) o.size a.sub a.pk owner
    (fun _ x => (o.single _ (mem_sdiff.mp x).1).present)
    (fun _ x _ y => o.ss _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1)
    (fun _ x => a.ordinary _ (mem_sdiff.mp x).1 (mem_sdiff.mp x).2)
  have pick : ∀ g : Part α, ∃ t, g ∈ P \ J →
      t ∈ g.2 ∧ ∀ u ∈ A, Avoid u (side g t) := by
    by_cases non : (P \ J).Nonempty
    swap
    · intro g
      obtain ⟨t,l⟩ := card_pos.mp (by have := a.gain;omega : 0 < #A)
      obtain ⟨x,_⟩ := card_pos.mp (by rw [o.size _ (a.sub l)];decide : 0 < #t)
      exact ⟨x,fun h => False.elim (non ⟨_,h⟩)⟩
    obtain ⟨w,m⟩ := non
    intro g
    by_cases i : g ∈ P \ J
    · obtain ⟨x,h⟩ := a.choose g (mem_sdiff.mp i).1 (mem_sdiff.mp i).2
      exact ⟨x,fun _ => h⟩
    obtain ⟨x,_⟩ := a.choose w (mem_sdiff.mp m).1 (mem_sdiff.mp m).2
    exact ⟨x,fun h => False.elim (i h)⟩
  choose v q using pick
  obtain ⟨e,f,h⟩ := append_rows (B := P \ J) o.size b c (fun g => side g (v g))
    (fun _ x => (o.pair _ (mem_sdiff.mp x).1).present _ (q _ x).1)
    (fun _ x _ y n => o.pp _ (mem_sdiff.mp x).1 _ (mem_sdiff.mp y).1 n _ (q _ x).1 _ (q _ y).1)
    (by
      intro g x t z
      rcases mem_union.mp z with i | i
      · exact (q _ x).2 _ i
      obtain ⟨u,j,rfl⟩ := mem_image.mp i
      exact o.sp _ (mem_sdiff.mp j).1 _ (mem_sdiff.mp x).1 _ (q _ x).1)
  have m := card_sdiff_add_card_eq_card a.singles
  have n := card_sdiff_add_card_eq_card a.pairs
  have l := a.gain
  exact ⟨_,e,f,by omega⟩

theorem stable_or_gain (o : Product F S P) : Stable F S P ∨ Gain F S P := by
  by_cases q : Stable F S P
  · exact .inl q
  exact .inr (by_contra fun ng => q (fun _ _ _ a => ng (a.realize o)))

end Representatives.Full
