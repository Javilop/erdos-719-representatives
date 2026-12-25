module

public import RepPurchase

/-! Ordinary paired groups cost at most two further faces. Groups with a full representative set in their core have at most one demand of the other form. -/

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

def BaseFree (S : Parts α) (g : Part α) := ∀ i ∈ S, ¬i.1 ⊆ g.1

def Offers (F : Family α) (S P : Parts α) (g : Part α) :=
  ∃ A, Faces A ∧ #A ≤ 2 ∧ Held S g A ∧ Served F S P g A

theorem served_from (l : ∀ i ∈ S, i.1 ⊆ g.1 → Paid C i g.2)
    (m : ∀ i ∈ demand F S P g, Paid C i (g.1 \ i.1)) : Served F S P g C := by
  intro i f T h
  rcases h with ⟨e,rfl⟩ | ⟨⟨a,b,rfl⟩,d⟩
  · exact l _ f e
  exact m i (mem_demand.mpr ⟨mem_heads.mpr ⟨mem_members.mpr ⟨f,b⟩,a⟩,d⟩)

theorem no_base (r : BaseFree S g) (m : ∀ i ∈ demand F S P g, Paid C i (g.1 \ i.1)) :
    Served F S P g C :=
  served_from (fun _ i j => False.elim (r _ i j)) m

theorem with_base (o : Product F S P) (h : g ∈ P) (m : i ∈ S)
    (s : i.1 ⊆ g.1) : Offers F S P g := by
  have p := o.pair _ h
  obtain ⟨a,e,v,q⟩ := p.omitted (o.single _ m).left s
  obtain ⟨x,k⟩ := p.has_end
  have base : ∀ C, insert x (g.1.erase a) ∈ C →
      ∀ j ∈ S, j.1 ⊆ g.1 → Paid C j g.2 := by
    intro C c j r f
    rw [←unique_base o h m r s f]
    exact ⟨x,k,by rwa [←q]⟩
  have mark : ∀ j ∈ demand F S P g, a ∈ j.1 := by
    intro j l
    have d := (mem_demand.mp l).1
    obtain ⟨b,t,u⟩ := anchor (mem_heads.mp d).1
    have w : b = a := by_contra fun ng =>
      exclude_both o h m s d u (q ▸ mem_erase.mpr ⟨ng,t⟩)
    exact w ▸ u
  by_cases r : (demand F S P g).Nonempty
  swap
  · exact ⟨_,p.both_faces e k,card_le_two,prescribed S e k,
      served_from (base _ (mem_insert_self _ _)) (fun _ l => False.elim (r ⟨_,l⟩))⟩
  obtain ⟨j,l⟩ := r
  obtain ⟨t,u,b⟩ := tips_buy o l
  obtain ⟨w,z⟩ := buy_two (p.tip e k) u
  have ss : demand F S P g ⊆ S :=
    (demand_sub _ _ _ _).trans ((heads_sub _ _).trans (members_sub _ _))
  refine ⟨_,w,z,?_,served_from (base _ (mem_insert_self _ _)) ?_⟩
  · intro c _
    by_cases n : a = c
    · subst c; exact exact_quad k (mem_insert_self _ _)
    exact head_payment (mem_demand.mp l).1 (mark j l) e c n
  intro f i
  rw [o.rep_unique (ss i) (ss l) (mark _ i) (mark _ l)]
  exact b _ (by simp)

theorem without_base (o : Product F S P) (h : g ∈ P) (s : BaseFree S g)
    (small : #(demand F S P g) ≤ 2) : Offers F S P g := by
  have p := o.pair _ h
  by_cases r : (demand F S P g).Nonempty
  swap
  · obtain ⟨a,e⟩ := p.has_core
    obtain ⟨x,k⟩ := p.has_end
    exact ⟨_,p.both_faces e k,card_le_two,prescribed S e k,
      no_base s (fun _ l => False.elim (r ⟨_,l⟩))⟩
  obtain ⟨i,m⟩ := r
  obtain ⟨t,u,b⟩ := tips_buy o m
  have v := (mem_demand.mp m).1
  by_cases q : ∀ j ∈ demand F S P g, j = i
  · obtain ⟨a,y,z⟩ := anchor (mem_heads.mp v).1
    obtain ⟨x,k⟩ := p.has_end
    obtain ⟨f,l⟩ := buy_two (p.tip y k) u
    refine ⟨_,f,l,?_,no_base s ?_⟩
    · intro c _
      by_cases n : a = c
      · subst c;exact exact_quad k (mem_insert_self _ _)
      exact head_payment v z y c n
    intro j e
    rw [q j e]
    exact b _ (by simp)
  push Not at q
  obtain ⟨j,e,n⟩ := q
  obtain ⟨r,a,c⟩ := tips_buy o e
  obtain ⟨f,l⟩ := buy_two u a
  refine ⟨_,f,l,two_heads o (mem_demand.mp e).1 v n _,no_base s ?_⟩
  have eq : demand F S P g = {j,i} :=
    (eq_of_subset_of_card_le (insert_subset e (singleton_subset_iff.mpr m))
      (small.trans (card_pair_eq_two_iff.mpr n).ge)).symm
  rw [eq]
  intro d k
  rcases (by simpa only [mem_insert,mem_singleton] using k : d = j ∨ d = i) with rfl | rfl
  · exact c _ (by simp)
  exact b _ (mem_insert_self _ _)

theorem ordinary (o : Product F S P) (h : g ∈ P) (small : ¬ Rich F S P g) : Offers F S P g := by
  by_cases a : BaseFree S g
  · exact without_base o h a (by unfold Rich at small;omega)
  unfold BaseFree at a
  push Not at a
  obtain ⟨i,m,l⟩ := a
  exact with_base o h m l

end Representatives.Full
