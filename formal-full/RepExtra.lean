module

public import RepJobs

/-! Use the projected classification. The first two cases would be preferred witnesses, and the same ends at the complementary core would give a second label sharing an anchor. -/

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

theorem build_job (o : Product F S P) (s : Stable F S P) (r : Hard F S P g) :
    ∃ w : Job α, w.src = g ∧ Valid F S P w := by
  obtain ⟨i,j,k,φ,e⟩ := chart_exists o r.1 r.2.1
  obtain ⟨h,p,n,z⟩ := e.foreign o r.1 s
  obtain ⟨v,u,d,f⟩ := z.classify (o.pair _ p)
  have t := e.arrows.trio
  rcases f with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩
  · have x := (t.requests o r.1 r.2.1).2
    exact False.elim (x ⟨h,p,by rw [e.left];simpa only [map_insert,map_singleton] using
      (maps.mpr a : (_ : Word).map φ ⊆ h.1),by rw [d,b];simp⟩)
  · have x := (t.swap.requests o r.1 r.2.1).2
    exact False.elim (x ⟨h,p,by rw [e.right];simpa only [map_insert,map_singleton] using
      (maps.mpr a : (_ : Word).map φ ⊆ h.1),by rw [d,b];simp⟩)
  · apply job_one r p t e.left e.right (by rw [d,b];simp)
    · exact mem_projection.mp (a (by simp))
    exact mem_projection.mp (a (by simp))
  have sub : ({3,5,6} : Word).map φ ⊆ h.1 := maps.mpr (by rw [a])
  have core : h.1 = {φ 3,φ 5,φ 6} := by
    have q := (eq_of_subset_of_card_le sub (by rw [card_map,(o.pair _ p).core];decide)).symm
    simpa only [map_insert,map_singleton] using q
  rcases b with b | b | b | b
  · rw [b,map_insert,map_singleton] at d
    exact job_two r p t e.left e.right core (by rw [d];simp)
      (fun _ x _ => by rwa [d,mem_insert,mem_singleton] at x)
  · rw [b,map_insert,map_singleton] at d
    refine job_two r p t e.left e.right core (by rw [d];simp) ?_
    intro x h l
    rw [d,mem_insert,mem_singleton] at h
    rw [e.arrows.ends,mem_insert,mem_singleton] at l
    exact .inl (h.resolve_right (fun k => l (.inl k)))
  · rw [b,map_insert,map_singleton] at d
    refine job_two r p t.swap e.right e.left (by rw [core,insert_comm]) (by rw [d];simp) ?_
    intro x h l
    rw [d,mem_insert,mem_singleton] at h
    rw [e.arrows.ends,mem_insert,mem_singleton] at l
    exact .inl (h.resolve_right (fun k => l (.inr k)))
  rw [b,map_insert,map_singleton] at d
  exact False.elim (n (t.companion o r p (by rw [e.left];simp) (by rw [e.right];simp)
    core (d.trans e.arrows.ends.symm)))

end Pattern

end Representatives.Full
