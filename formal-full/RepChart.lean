module

public import RepProjection

/-! A chart for the four local rows. Distinctness follows from disjoint representatives and the common pair of directions. -/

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

namespace Pattern

def names (x y a a' b b' c : α) : Point → α
  | 0 => x
  | 1 => y
  | 2 => a
  | 3 => a'
  | 4 => b
  | 5 => b'
  | _ => c

theorem point_table : (univ : Word) = {0,1,2,3,4,5,6} := by decide +kernel

theorem mate_in (r : #T = 2) (m : a ∈ T) : ∃ b, T = {a,b} := by
  obtain ⟨x,y,_,e⟩ := card_eq_two.mp r
  rw [e,mem_insert,mem_singleton] at m
  rcases m with rfl | rfl
  · exact ⟨_,e⟩
  exact ⟨_,e.trans (pair_comm _ _)⟩

theorem names_inj (o : Product F S P) (r : Arrows F S P g i j k a b c x y)
    (u : i.1 = {a,a'}) (v : j.1 = {b,b'}) : Function.Injective (names x y a a' b b' c) := by
  have t := r.trio
  have di := (o.single _ t.first).apart
  have dj := (o.single _ t.second).apart
  have dk := (o.single _ t.third).apart
  rw [t.di] at di
  rw [t.dj] at dj
  rw [t.dk] at dk
  have e : Disjoint (i.1 ∪ j.1) g.2 := disjoint_union_left.mpr ⟨di,dj⟩
  have f : c ∉ i.1 ∪ j.1 ∪ g.2 := by
    simp only [mem_union,not_or]
    exact ⟨⟨disjoint_left.mp (o.reps _ t.third _ t.first t.ik.symm) t.ck,
      disjoint_left.mp (o.reps _ t.third _ t.second t.jk.symm) t.ck⟩,disjoint_left.mp dk t.ck⟩
  have h : univ.image (names x y a a' b b' c) = insert c (i.1 ∪ j.1 ∪ g.2) := by
    rw [point_table,u,v,r.ends]
    simp only [image_insert,image_singleton,names]
    ext z
    simp only [mem_insert,mem_singleton,mem_union]
    tauto
  have count : #(univ.image (names x y a a' b b' c)) = #(univ : Word) := by
    rw [h,card_insert_of_notMem f,card_union_of_disjoint e,card_union_of_disjoint
      (o.reps _ t.first _ t.second t.ij),(o.single _ t.first).left,
      (o.single _ t.second).left,r.ends,card_pair_eq_two_iff.mpr r.diff,card_univ,Fintype.card_fin]
  exact fun _ _ q => card_image_iff.mp count (mem_univ _) (mem_univ _) q

structure Chart (F : Family α) (S P : Parts α) (g i j k : Part α) (φ : Point ↪ α) : Prop where
  arrows : Arrows F S P g i j k (φ 2) (φ 4) (φ 6) (φ 0) (φ 1)
  left : i.1 = {φ 2,φ 3}
  right : j.1 = {φ 4,φ 5}

theorem chart_exists (o : Product F S P) (m : g ∈ P) (d : Rich F S P g) :
    ∃ (i j k : Part α) (φ : Point ↪ α), Chart F S P g i j k φ := by
  obtain ⟨i,j,k,a,b,c,x,y,r⟩ := d.arrows o m
  obtain ⟨a',u⟩ := mate_in (o.single _ r.trio.first).left r.trio.ai
  obtain ⟨b',v⟩ := mate_in (o.single _ r.trio.second).left r.trio.bj
  exact ⟨i,j,k,⟨_,names_inj o r u v⟩,r,u,v⟩

end Pattern

end Representatives.Full
