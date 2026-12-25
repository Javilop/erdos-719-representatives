module

public import RepBill

/-! First type of helper. Its two matched anchors exclude both bases and equal directions. Only the remaining point may support a request. -/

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

theorem matched_end (o : Product F S P) (m : g ∈ P) (p : i ∈ S)
    (q : j ∈ S) (u : a ∈ i.1) (v : a ∈ j.1) (e : x ∈ j.1) (h : x ∈ g.2) :
    ¬ (i.1 ⊆ g.1 ∨ i.2 = g.2) := by
  obtain rfl := o.rep_unique p q u v
  rintro (s | d)
  · exact disjoint_left.mp (o.pair _ m).apart (s e) h
  exact disjoint_left.mp (o.single _ p).apart e (by rw [d];exact h)

theorem Valid.primary_bound (p : Valid F S P v₁) (o : Product F S P)
    (r : One v₁) (f : v₁.help.1.erase z = {v₁.a,v₁.b}) (m : i ∈ S)
    (n : i.1 ⊆ v₁.help.1 ∨ i.2 = v₁.help.2)
    (l : x ∈ i.1) (e : x ∈ v₁.help.1) : x = z := by
  by_contra d
  have b := mem_erase.mpr ⟨d,e⟩
  rw [f,mem_insert,mem_singleton] at b
  rcases b with rfl | rfl
  · exact matched_end o p.help m p.trio.first l p.trio.ai p.mateL (by rw [r.1];simp) n
  exact matched_end o p.help m p.trio.second l p.trio.bj p.mateR (by rw [r.1];simp) n

theorem Valid.primary_data (p : Valid F S P v₁) (o : Product F S P)
    (r : One v₁) :
    ∃ z ∈ v₁.help.1, v₁.help.1.erase z = {v₁.a,v₁.b} ∧ BaseFree S v₁.help ∧
    ∀ i ∈ heads S v₁.help, z ∈ i.1 := by
  have a := (card_pair_eq_two_iff.mpr (p.trio.ab o))
  obtain ⟨z,m,_,f⟩ := (o.pair _ p.help).omitted a
    (insert_subset r.2.1 (singleton_subset_iff.mpr r.2.2))
  refine ⟨z,m,f,?_,?_⟩
  · intro i l s
    have d : i.1 ⊆ {z} := by
      intro x u
      exact mem_singleton.mpr (p.primary_bound o r f l (.inl s) u (s u))
    have c := card_le_card d
    rw [(o.single _ l).left,card_singleton] at c
    omega
  intro i e
  obtain ⟨u,v⟩ := mem_heads.mp e
  obtain ⟨x,g,h⟩ := anchor u
  exact p.primary_bound o r f (head_sub _ _ e) (.inr v) h g ▸ h

theorem Valid.primary_bill (p : Valid F S P v₁) (k : v₁.kind = false)
    (f : v₁.help.1.erase z = {v₁.a,v₁.b}) :
    bill v₁ = insert v₁.A (v₁.help.1.erase z) := by
  rw [bill_one k,f,p.first]
  ext x
  simp only [mem_insert,mem_singleton]
  tauto

theorem Valid.primary_size (p : Valid F S P v₁) (o : Product F S P)
    (r : One v₁) : #(heads S v₁.help) ≤ 1 := by
  obtain ⟨_,_,_,_,h⟩ := p.primary_data o r
  exact card_le_one.mpr fun _ l _ d =>
    o.rep_unique (head_sub _ _ l) (head_sub _ _ d) (h _ l) (h _ d)

theorem Valid.primary_done (p : Valid F S P v₁) (o : Product F S P)
    (k : v₁.kind = false) :
    ∃ C, Budget C 2 ∧ Done F S P v₁.help C ∧ bill v₁ ∈ C := by
  have r := p.one k
  obtain ⟨z,m,f,s,d⟩ := p.primary_data o r
  have e : v₁.A ∈ v₁.help.2 := by rw [r.1];simp
  have a := o.pair _ p.help
  by_cases q : (demand F S P v₁.help).Nonempty
  · obtain ⟨i,l⟩ := q
    obtain ⟨t,c,y⟩ := tips_buy o l
    have u := (mem_demand.mp l).1
    refine ⟨_,Budget.two (p.bill_size o) c,⟨?_,no_base s ?_⟩,mem_insert_self _ _⟩
    · intro b _
      by_cases n : z = b
      · subst b
        exact exact_quad e (by rw [←p.primary_bill k f];simp)
      exact head_payment u (d _ u) m _ n
    intro j h
    obtain rfl := card_le_one.mp (p.primary_size o r) i u j (mem_demand.mp h).1
    exact y _ (by simp)
  have w := prescribed S m e
  rw [←p.primary_bill k f] at w
  exact ⟨_,Budget.two (p.bill_size o) (insert_face a.ends (disjoint_left.mp a.apart m)),
    ⟨w,no_base s (fun _ l => False.elim (q ⟨_,l⟩))⟩,mem_insert_self _ _⟩

end Representatives.Full
