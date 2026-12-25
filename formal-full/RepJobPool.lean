module

public import RepBoxSize

/-! A finite list of candidate jobs for each hard source. Pick any valid job per source. No backtracking is needed. -/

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

theorem Single.rep_sub (r : Single F i) : i.1 ⊆ support F :=
  subset_union_left.trans (row_sub r.present)

theorem Pair.core_sub (r : Pair F g) : g.1 ⊆ support F := by
  obtain ⟨x,l⟩ := r.has_end
  exact (subset_insert _ _).trans (row_sub (r.present _ l))

theorem Pair.ends_sub (r : Pair F g) : g.2 ⊆ support F :=
  fun _ m => row_sub (r.present _ m) (mem_insert_self _ _)

def jobCandidates (F : Family α) (S P : Parts α) (g : Part α) :=
  let X := support F
  (P ×ˢ S ×ˢ S ×ˢ S ×ˢ X ×ˢ X ×ˢ X ×ˢ X ×ˢ X ×ˢ ({false,true} : Finset Bool)).image
    fun (h,i,j,k,a,b,c,A,B,d) => Job.mk g h i j k a b c A B d

theorem candidate_count (r : ∀ t ∈ F, #t = 4) (S P : Parts α) (g : Part α) :
    #(jobCandidates F S P g) ≤
    #P * (#S * (#S * (#S * ((4 * #F) * ((4 * #F) * ((4 * #F) * ((4 * #F) * ((4 * #F) * 2)))))))) := by
  unfold jobCandidates
  apply card_image_le.trans
  have b := support_size r
  simp only [card_product]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul b (Nat.mul_le_mul b (Nat.mul_le_mul b
      (Nat.mul_le_mul b (Nat.mul_le_mul b card_le_two))))))))

theorem Valid.listed (p : Valid F S P v₁) (o : Product F S P) :
    v₁ ∈ jobCandidates F S P v₁.src := by
  have f := (o.single _ p.trio.first).rep_sub
  have s := (o.single _ p.trio.second).rep_sub
  have t := (o.single _ p.trio.third).rep_sub
  have l : v₁.kind ∈ ({false,true} : Finset Bool) := by cases v₁.kind <;> simp
  refine mem_image.mpr ⟨(v₁.help,v₁.i,v₁.j,v₁.k,v₁.a,v₁.b,v₁.c,v₁.A,v₁.B,v₁.kind),?_,rfl⟩
  simp only [mem_product]
  exact ⟨p.help,p.trio.first,p.trio.second,p.trio.third,f p.trio.ai,s p.trio.bj,t p.trio.ck,
    f p.mateL,s p.mateR,l⟩

theorem pick_job (o : Product F S P) (s : Stable F S P) (m : g ∈ hardSet F S P) :
    ∃ w ∈ jobCandidates F S P g, w.src = g ∧ Valid F S P w := by
  obtain ⟨w,rfl,h⟩ := Pattern.build_job o s (mem_hard.mp m)
  exact ⟨_,h.listed o,rfl,h⟩

theorem assemble_jobs (f : {g // g ∈ hardSet F S P} → Job α)
    (d : ∀ g, (f g).src = g.val ∧ Valid F S P (f g)) :
    Plan F S P ((hardSet F S P).attach.image f) := by
  refine ⟨?_,?_,?_,card_image_le.trans card_attach.le⟩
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

end Representatives.Full
