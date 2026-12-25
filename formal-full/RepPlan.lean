module

public import RepCombined

/-! Choose one job per hard source. No helper is a source or a member of a crowded class. -/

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

def hardSet (F : Family α) (S P : Parts α) := P.filter (Hard F S P)
def regular (F : Family α) (S P : Parts α) := (P \ crowded S P) \ hardSet F S P

theorem mem_hard : g ∈ hardSet F S P ↔ Hard F S P g :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1,h⟩⟩

theorem mem_regular : g ∈ regular F S P ↔
    g ∈ P ∧ ¬Popular S P (heads S g) ∧ ¬Rich F S P g := by
  rw [regular,mem_sdiff,mem_sdiff,mem_crowded,mem_hard,Hard]
  tauto

theorem Valid.regular_helper (p : Valid F S P v₁) (o : Product F S P) :
    v₁.help ∈ regular F S P := by
  have b := p.few_heads o
  refine mem_regular.mpr ⟨p.help,fun d => ?_,fun d => ?_⟩
  · rw [d.1] at b
    omega
  rw [d.three o p.help] at b
  omega

structure Plan (F : Family α) (S P : Parts α) (V : Finset (Job α)) : Prop where
  valid : ∀ w ∈ V, Valid F S P w
  unique : ∀ w ∈ V, ∀ v ∈ V, w.src = v.src → w = v
  full : ∀ g ∈ hardSet F S P, ∃ w ∈ V, w.src = g
  bound : #V ≤ #(hardSet F S P)

theorem plan_exists (o : Product F S P) (s : Stable F S P) : ∃ V, Plan F S P V := by
  let G := hardSet F S P
  have h : ∀ g : {g // g ∈ G}, ∃ w : Job α, w.src = g.val ∧ Valid F S P w :=
    fun g => Pattern.build_job o s (mem_hard.mp g.property)
  choose f d using h
  refine ⟨G.attach.image f,?_,?_,?_,card_image_le.trans card_attach.le⟩
  · intro w e
    obtain ⟨_,_,rfl⟩ := mem_image.mp e
    exact (d _).2
  · intro w a v b l
    obtain ⟨i,_,rfl⟩ := mem_image.mp a
    obtain ⟨j,_,rfl⟩ := mem_image.mp b
    rw [(d i).1,(d j).1] at l
    exact congrArg f (Subtype.ext l)
  intro g a
  exact ⟨_,mem_image_of_mem f (mem_attach _ ⟨g,a⟩),(d ⟨g,a⟩).1⟩

theorem Plan.sole (p : Plan F S P V) (o : Product F S P)
    (a : v₁ ∈ V) (b : v₂ ∈ V) (e : v₁.help = v₂.help) (k : v₁.kind = v₂.kind) : v₁ = v₂ := by
  have u := p.valid _ a
  have v := p.valid _ b
  apply p.unique _ a _ b
  cases l : v₁.kind with
  | false => exact single_type_one o u v (u.one l) (v.one (k.symm.trans l)) e
  | true => exact single_type_two o u v (u.two l) (v.two (k.symm.trans l)) e

def localFaces (V : Finset (Job α)) := V.biUnion own

theorem own_sub (e : v₁ ∈ V) : own v₁ ⊆ localFaces V :=
  fun _ m => mem_biUnion.mpr ⟨_,e,m⟩

theorem Plan.local_budget (p : Plan F S P V) (o : Product F S P) :
    Budget (localFaces V) (2 * #(hardSet F S P)) :=
  (Budget.total fun _ m => (p.valid _ m).own_size o).grow (Nat.mul_le_mul_left _ p.bound)

end Representatives.Full
