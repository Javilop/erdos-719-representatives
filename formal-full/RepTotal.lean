module

public import RepRegular

/-! Global two-faces-per-pair budget, accounting for all requests, including those from isolated three-owner labels. -/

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

variable {v₁ v₂ v₃ : Job α}

variable {V : Finset (Job α)}

theorem Budget.fixed {β : Type*} {V : Finset β} {f : β → Family α → Prop} {n : ℕ}
    (q : ∀ i ∈ V, ∃ A, Budget A n ∧ f i A) :
    ∃ B, Budget B (n * #V) ∧ ∀ i ∈ V, ∃ A ⊆ B, f i A := by
  have b := Budget.buy (l := fun _ => n) q
  rw [sum_const] at b
  rw [Nat.mul_comm]
  exact b

theorem partition_size (F : Family α) (S P : Parts α) :
    #(regular F S P) + #(hardSet F S P) + #(crowded S P) = #P := by
  have a : crowded S P ⊆ P := filter_subset _ _
  have b : hardSet F S P ⊆ P \ crowded S P := by
    intro g i
    have d := mem_hard.mp i
    exact mem_sdiff.mpr ⟨d.1,fun e => d.2.2 (mem_crowded.mp e).2⟩
  rw [regular,card_sdiff_add_card_eq_card b,card_sdiff_add_card_eq_card a]

theorem Plan.supply (p : Plan F S P V) (o : Product F S P)
    (b : ∀ g ∈ regular F S P, ∃ A ⊆ B, Assists F S P V g A) (m : g ∈ hardSet F S P) :
    Done F S P g (B ∪ localFaces V) := by
  obtain ⟨w,i,rfl⟩ := p.full _ m
  have r := p.valid _ i
  obtain ⟨_,u,_,d⟩ := b _ (r.regular_helper o)
  exact r.source o (mem_union_left _ (u (d _ i rfl))) ((own_sub i).trans subset_union_right)

theorem Plan.settle (p : Plan F S P V) (o : Product F S P) :
    ∃ C, Budget C (2 * #P) ∧ ∀ g ∈ P, Done F S P g C := by
  obtain ⟨A,a,d⟩ := crowded_budget o
  obtain ⟨B,b,e⟩ := Budget.fixed (f := Assists F S P V) (V := regular F S P)
    (fun _ m => p.pay o m)
  have f := (b.union (p.local_budget o)).union a
  rw [←Nat.mul_add,←Nat.mul_add,partition_size] at f
  refine ⟨_,f,?_⟩
  intro g h
  by_cases k : g ∈ crowded S P
  · exact (d _ k).mono subset_union_right
  by_cases l : g ∈ hardSet F S P
  · exact (p.supply o e l).mono subset_union_left
  obtain ⟨_,u,r,_⟩ := e g (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,k⟩,l⟩)
  exact r.mono ((union_subset_union u (Subset.refl _)).trans subset_union_left)

theorem pair_budget (o : Product F S P) (s : Stable F S P) :
    ∃ C, Budget C (2 * #P) ∧ ∀ g ∈ P, Done F S P g C := by
  obtain ⟨_,p⟩ := plan_exists o s
  exact p.settle o

end Representatives.Full
