module

public import RepBudget

/-! A class of at least three labels can buy both possible tips from one other owner for each of the three owners. For a two-label class a shared point saves two purchases. -/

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

def Done (F : Family α) (S P : Parts α) (g : Part α) (C : Family α) :=
  Held S g C ∧ Served F S P g C

theorem Done.mono (h : Done F S P g A) (s : A ⊆ B) : Done F S P g B :=
  ⟨h.1.mono s,h.2.mono s⟩

theorem head_triple (l : #J = 3) (a : i ∈ J) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ J = {i,j,k} := by
  have b := card_erase_add_one a
  obtain ⟨j,k,d,h⟩ := card_eq_two.mp (show #(J.erase i) = 2 by omega)
  have f : j ∈ J.erase i := by rw [h];simp
  have g : k ∈ J.erase i := by rw [h];simp
  exact ⟨_,_,(mem_erase.mp f).1.symm,(mem_erase.mp g).1.symm,d,
    (insert_erase a).symm.trans (congrArg (insert i) h)⟩

theorem box_budget (o : Product F S P) (r : Popular S P J) :
    ∃ C, Budget C (2 * #(box S P J)) ∧ ∀ g ∈ box S P J, Done F S P g C := by
  obtain ⟨v,g,p,h,q,n,a,d⟩ := r
  have l := (mem_box.mp p).2
  have m : Label S g := by rw [Label,l,v]
  obtain ⟨i,u,e⟩ := m.point o (mem_box.mp p).1 (mem_inter.mp d).1
  obtain ⟨j,k,ij,ik,jk,f⟩ := head_triple v (l ▸ u)
  have a₀ : J ⊆ S := l ▸ head_sub _ _
  have x := a₀ (show i ∈ J by rw [f];simp)
  have y := a₀ (show j ∈ J by rw [f];simp)
  have z := a₀ (show k ∈ J by rw [f];simp)
  obtain ⟨T,sub,hit,price⟩ :
      ∃ T ⊆ i.1, (∀ w ∈ box S P J, ∃ b ∈ T, b ∈ w.1) ∧
        #j.1 + #T + #T ≤ 2 * #(box S P J) := by
    have low := card_le_card (insert_subset p (singleton_subset_iff.mpr q))
    rw [card_pair_eq_two_iff.mpr n] at low
    by_cases small : #(box S P J) = 2
    · have eq := near_two p q n small
      refine ⟨{a},singleton_subset_iff.mpr e,?_,by rw [card_singleton,(o.single _ y).left];omega⟩
      intro w i'
      rw [eq,mem_insert,mem_singleton] at i'
      exact ⟨a,mem_singleton_self _,by rcases i' with rfl | rfl;exact (mem_inter.mp d).1;exact (mem_inter.mp d).2⟩
    refine ⟨i.1,Subset.refl _,?_,by rw [(o.single _ y).left,(o.single _ x).left];omega⟩
    intro w a'
    have r : i ∈ heads S w := by rw [(mem_box.mp a').2,f];simp
    obtain ⟨b,e',s'⟩ := anchor (mem_heads.mp r).1
    exact ⟨b,s',e'⟩
  have c := stack_size o x y ij.symm (Subset.refl _)
  have b := (c.union (stack_size o y x ij sub)).union (stack_size o z x ik sub)
  refine ⟨_,b.grow price,?_⟩
  intro w e'
  obtain ⟨h',m'⟩ := mem_box.mp e'
  have r : Label S w := by rw [Label,m',v]
  refine ⟨r.held o _,r.served o h' ?_⟩
  intro t j'
  obtain ⟨c',l',k'⟩ := hit _ e'
  rw [m',f,mem_insert,mem_insert,mem_singleton] at j'
  rcases j' with rfl | rfl | rfl
  · exact stack_pays o x y ij.symm (by rw [m',f];simp)
      (Subset.trans subset_union_left subset_union_left)
  · exact pay_other o y x ij k' (sub l') (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ l')))
  exact pay_other o z x ik k' (sub l') (mem_union_right _ (mem_image_of_mem _ l'))

def crowded (S P : Parts α) := P.filter fun g => Popular S P (heads S g)

theorem mem_crowded : g ∈ crowded S P ↔ g ∈ P ∧ Popular S P (heads S g) := mem_filter

theorem crowded_budget (o : Product F S P) :
    ∃ C, Budget C (2 * #(crowded S P)) ∧ ∀ g ∈ crowded S P, Done F S P g C := by
  let V := (crowded S P).image (heads S)
  have d : ∀ J ∈ V, Popular S P J := by
    intro J i
    obtain ⟨g,j,rfl⟩ := mem_image.mp i
    exact (mem_crowded.mp j).2
  have e : V.biUnion (box S P) = crowded S P := by
    ext g
    constructor
    · intro l
      obtain ⟨J,u,m⟩ := mem_biUnion.mp l
      exact mem_crowded.mpr ⟨(mem_box.mp m).1,(mem_box.mp m).2.symm ▸ d J u⟩
    intro l
    exact mem_biUnion.mpr ⟨heads S g,mem_image_of_mem _ l,mem_box.mpr ⟨(mem_crowded.mp l).1,rfl⟩⟩
  have b : (V : Set (Parts α)).PairwiseDisjoint (box S P) := by
    intro I _ J _ n
    exact disjoint_left.mpr fun _ l m => n ((mem_box.mp l).2.symm.trans (mem_box.mp m).2)
  obtain ⟨A,u,t⟩ := Budget.buy (V := V) (l := fun J => 2 * #(box S P J))
    (f := fun J C => ∀ g ∈ box S P J, Done F S P g C) (fun _ i => box_budget o (d _ i))
  refine ⟨A,?_,?_⟩
  · rw [←e,card_biUnion b,Nat.two_mul]
    simpa only [Nat.two_mul,sum_add_distrib] using u
  intro g a
  rw [←e] at a
  obtain ⟨J,j,r⟩ := mem_biUnion.mp a
  obtain ⟨_,s,v⟩ := t J j
  exact (v g r).mono s

end Representatives.Full
