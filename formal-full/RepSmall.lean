module

public import RepApplication
public import RepMixed
public import Mathlib.Data.Nat.Choose.Bounds

/-! Finite searches for the construction. Enumerate fixed-cardinality subsets directly. The proofs bound the candidate sets, including the empty input. -/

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

variable {β : Type*} [DecidableEq β] {X Y : Finset β} {m n : ℕ}

def small (n : ℕ) (X : Finset β) := (range (n + 1)).biUnion fun k => X.powersetCard k

def volume (n m : ℕ) := (n + 1) * (m + 1)^n

theorem mem_small : Y ∈ small n X ↔ Y ⊆ X ∧ #Y ≤ n := by
  constructor
  · intro l
    obtain ⟨k,d,b⟩ := mem_biUnion.mp l
    obtain ⟨s,h⟩ := mem_powersetCard.mp b
    exact ⟨s,by rw [h];exact Nat.le_of_lt_succ (mem_range.mp d)⟩
  rintro ⟨s,h⟩
  exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),mem_powersetCard.mpr ⟨s,rfl⟩⟩

theorem small_bound (h : #X ≤ m) (n : ℕ) : #(small n X) ≤ volume n m := by
  refine card_biUnion_le.trans (le_trans (sum_le_sum (g := fun _ => (m + 1)^n) ?_) ?_)
  · intro i l
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (by omega : #X ≤ m + 1) i).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp l))))
  rw [sum_const,card_range]
  exact Nat.le_refl _

def support (F : Family α) := F.biUnion id

def pool (F : Family α) := (support F).powersetCard 3

theorem row_sub (m : t ∈ F) : t ⊆ support F := fun _ e => mem_biUnion.mpr ⟨_,m,e⟩

theorem support_size (r : ∀ t ∈ F, #t = 4) : #(support F) ≤ 4 * #F := by
  unfold support
  apply card_biUnion_le.trans
  change (∑ t ∈ F, #t) ≤ 4 * #F
  rw [sum_congr rfl r,sum_const,Nat.mul_comm]
  exact Nat.le_refl _

theorem pool_size (r : ∀ t ∈ F, #t = 4) : #(pool F) ≤ (4 * #F)^3 := by
  rw [pool,card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (support_size r) _)

theorem purchase_size (r : ∀ t ∈ F, #t = 4) (n : ℕ) :
    #(small n (pool F)) ≤ volume n ((4 * #F)^3) :=
  small_bound (pool_size r) n

theorem trade_search :
    (¬ Stable F S P) ↔ ∃ I ∈ small 3 S, ∃ J ∈ small 3 P, ∃ A ∈ small 4 F, Trade F S P I J A := by
  constructor
  · intro h
    unfold Stable at h
    push Not at h
    obtain ⟨I,J,A,t⟩ := h
    have := t.gain
    have := t.bound
    exact ⟨I,mem_small.mpr ⟨t.singles,by omega⟩,J,mem_small.mpr ⟨t.pairs,by omega⟩,
      A,mem_small.mpr ⟨t.sub,by omega⟩,t⟩
  rintro ⟨_,_,_,_,_,_,t⟩ s
  exact s _ _ _ t

theorem trade_size (F : Family α) (S P : Parts α) :
    #(small 3 S ×ˢ small 3 P ×ˢ small 4 F) ≤
      volume 3 #S * (volume 3 #P * volume 4 #F) := by
  rw [card_product,card_product]
  exact Nat.mul_le_mul (small_bound (Nat.le_refl _) _) (Nat.mul_le_mul
    (small_bound (Nat.le_refl _) _) (small_bound (Nat.le_refl _) _))

end Representatives.Full
