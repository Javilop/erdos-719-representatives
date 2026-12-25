module

public import RepChart

/-! Delete the two designated singles and the original pair. The four projected rows are a packing. Stability forces a distinct paired group to obstruct the exchange. -/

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
variable {φ : Point ↪ α} {m n : Word} {d₁ d₂ : Point}

def inserted (φ : Point ↪ α) := levers.image fun m => m.map φ

theorem inserted_count (φ : Point ↪ α) : #(inserted φ) = 4 := by
  rw [inserted,card_image_of_injOn (fun _ _ _ _ h => map_injective φ h),four]

theorem inserted_pack (φ : Point ↪ α) : Packing (inserted φ) := by
  intro t i u j n
  obtain ⟨m,a,rfl⟩ := mem_image.mp i
  obtain ⟨d,b,rfl⟩ := mem_image.mp j
  rw [Avoid,←map_inter,card_map]
  exact packed m a d b (fun e => n (congrArg (map φ) e))

theorem Chart.locals (c : Chart F S P g i j k φ) (m : Word) (u : m ∈ levers) :
    Local F S P i (m.map φ) ∨ Local F S P j (m.map φ) := by
  simp only [levers,mem_insert,mem_singleton] at u
  rcases u with rfl | rfl | rfl | rfl
  · have e : l₁.map φ = spot i (φ 0) (φ 4) := by
      ext z;simp only [spot,c.left,l₁,map_insert,map_singleton,mem_insert,mem_singleton];tauto
    rw [e]
    exact .inl c.arrows.first.here
  · have e : l₂.map φ = spot i (φ 1) (φ 6) := by
      ext z;simp only [spot,c.left,l₂,map_insert,map_singleton,mem_insert,mem_singleton];tauto
    rw [e]
    exact .inl c.arrows.second.here
  · have e : l₃.map φ = spot j (φ 1) (φ 2) := by
      ext z;simp only [spot,c.right,l₃,map_insert,map_singleton,mem_insert,mem_singleton];tauto
    rw [e]
    exact .inr c.arrows.third.here
  have e : l₄.map φ = spot j (φ 0) (φ 6) := by
    ext z;simp only [spot,c.right,l₄,map_insert,map_singleton,mem_insert,mem_singleton];tauto
  rw [e]
  exact .inr c.arrows.fourth.here

theorem Chart.avoid_old (c : Chart F S P g i j k φ) (o : Product F S P)
    (p : g ∈ P) (r : h ∈ P) (n : g ≠ h) (a : x ∈ h.2) (m : Word) (b : m ∈ old) :
    Avoid (m.map φ) (side h x) := by
  have d := c.arrows.trio
  simp only [old,mem_insert,mem_singleton] at b
  rcases b with rfl | rfl | rfl | rfl
  · have e : s₁.map φ = owner i := by
      ext z
      simp only [owner,c.left,d.di,c.arrows.ends,s₁,map_insert,map_singleton,mem_union,mem_insert,mem_singleton]
      tauto
    rw [e]
    exact o.sp _ d.first _ r _ a
  · have e : s₂.map φ = owner j := by
      ext z
      simp only [owner,c.right,d.dj,c.arrows.ends,s₂,map_insert,map_singleton,mem_union,mem_insert,mem_singleton]
      tauto
    rw [e]
    exact o.sp _ d.second _ r _ a
  · have e : o₁.map φ = side g (φ 0) := by simp [o₁,side,d.core]
    rw [e]
    exact o.pp _ p _ r n _ (by rw [c.arrows.ends];simp) _ a
  have e : o₂.map φ = side g (φ 1) := by simp [o₂,side,d.core]
  rw [e]
  exact o.pp _ p _ r n _ (by rw [c.arrows.ends];simp) _ a

theorem Chart.foreign (c : Chart F S P g i j k φ) (o : Product F S P)
    (p : g ∈ P) (s : Stable F S P) : ∃ h ∈ P, g ≠ h ∧ Foreign φ h := by
  by_contra ng
  apply s {i,j} {g} (inserted φ)
  have d := c.arrows.trio
  refine ⟨insert_subset d.first (singleton_subset_iff.mpr d.second),
    singleton_subset_iff.mpr p,by rw [card_pair_eq_two_iff.mpr d.ij,card_singleton],
    ?_,inserted_pack _,by rw [inserted_count,card_pair_eq_two_iff.mpr d.ij,card_singleton],?_,?_⟩
  · intro t h
    obtain ⟨v,a,rfl⟩ := mem_image.mp h
    exact (c.locals _ a).elim Local.present Local.present
  · intro h a n t l
    obtain ⟨v,b,rfl⟩ := mem_image.mp l
    simp only [mem_insert,mem_singleton,not_or] at n
    exact (c.locals _ b).elim (fun y => y.avoids _ a n.1) (fun y => y.avoids _ a n.2)
  intro h a n
  have e : g ≠ h := fun y => n (mem_singleton.mpr y.symm)
  by_contra nq
  apply ng
  refine ⟨h,a,e,(fun _ => c.avoid_old o p a e),?_,?_⟩
  · intro x l
    by_contra f
    apply nq
    refine ⟨x,l,?_⟩
    intro t j
    obtain ⟨v,b,rfl⟩ := mem_image.mp j
    exact not_touch.mp fun k => f ⟨_,b,k⟩
  intro t j
  exact (c.locals _ j).elim (fun y => y.clear a) (fun y => y.clear a)

end Pattern

end Representatives.Full
