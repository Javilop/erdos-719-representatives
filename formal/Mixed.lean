import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
An independent proof of the mixed collision exclusion in §11 of
"Disjoint representatives in products of four-sets".
Each of the two proposed rows can individually replace the same position.
An eight-point certificate guarantees the simultaneous exchange, even when
the other positions are larger cliques. The universe may be infinite.
-/

namespace Representatives
open Finset

abbrev Row (α : Type*) := Finset α

/-- Fixed labels are 0=x, 1=y, 2=a, 3=A, 4=b, 5=t, 6=c, 7=t'.
Here {t,t'}={B,z}. We need only the face aAb of the first extra end. -/
def U : Row (Fin 8) := {0, 1, 2, 3}
def P : Row (Fin 8) := {0, 2, 4, 6}
def Q : Row (Fin 8) := {0, 3, 5, 7}
def E : Row (Fin 8) := {2, 3, 4}
def p' : Row (Fin 8) := {1, 2, 4, 6}
def e' : Row (Fin 8) := {2, 4, 5, 7}
def X : Row (Fin 8) := {0, 2, 3, 4}
def Y : Row (Fin 8) := {1, 2, 3, 5}
def M : Row (Fin 8) := {0, 3, 4}
def D : Finset (Row (Fin 8)) := {U, P, Q, E}

theorem shields : ∀ j ∈ M, ∃ d ∈ D, X.erase j ⊆ d := by decide
theorem guards : ∀ j ∈ Y.erase 3, ∃ d ∈ D, 3 ≤ ((insert j M) ∩ d).card := by decide
theorem knownEnds : ∀ d ∈ ({p', Q, e'} : Finset (Row (Fin 8))),
    (d ∩ X).card ≤ 2 ∧ (d ∩ Y).card ≤ 2 := by decide

variable {α : Type*} [DecidableEq α] (φ : Fin 8 ↪ α)

/-- Every foreign row contacting X intersects Y at most in A. -/
theorem onePoint {f : Row α}
    (outside : ∀ d ∈ D, (f ∩ d.map φ).card ≤ 2)
    (touch : 3 ≤ (f ∩ X.map φ).card) : (f ∩ Y.map φ).card ≤ 1 := by
  have hm : M.map φ ⊆ f := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hw
    by_contra h
    obtain ⟨d, hd, hs⟩ := shields j hj
    have hsub : f ∩ X.map φ ⊆ f ∩ d.map φ := by
      intro v hv
      obtain ⟨hf, hx⟩ := mem_inter.mp hv
      refine mem_inter.mpr ⟨hf, map_subset_map.mpr hs ?_⟩
      rw [map_erase]
      exact mem_erase.mpr ⟨fun hEq => h (hEq ▸ hf), hx⟩
    exact (by decide : ¬ (3 : ℕ) ≤ 2) (touch.trans ((card_le_card hsub).trans (outside d hd)))
  have hs : f ∩ Y.map φ ⊆ {φ 3} := by
    intro w hw
    obtain ⟨hf, hy⟩ := mem_inter.mp hw
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    apply mem_singleton.mpr
    by_cases h : j = 3
    · exact congrArg φ h
    obtain ⟨d, hd, hg⟩ := guards j (mem_erase.mpr ⟨h, hj⟩)
    have hi : (insert j M).map φ ⊆ f := by
      rw [map_insert]
      exact insert_subset hf hm
    have hl := card_le_card (inter_subset_inter_right (u := d.map φ) hi)
    rw [← map_inter, card_map] at hl
    exact False.elim ((by decide : ¬ (3 : ℕ) ≤ 2) (hg.trans (hl.trans (outside d hd))))
  simpa using card_le_card hs

/-- A touching change within a four-set clique adds at most one contact point. -/
theorem mate {f g y : Row α} (size : g.card = 4) (near : 3 ≤ (g ∩ f).card)
    (h : (f ∩ y).card ≤ 1) : (g ∩ y).card ≤ 2 := by
  have hs : g ∩ y ⊆ (g \ f) ∪ (f ∩ y) := by
    intro w hw
    obtain ⟨hg, hy⟩ := mem_inter.mp hw
    by_cases hf : w ∈ f
    · exact mem_union_right _ (mem_inter.mpr ⟨hf, hy⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hg, hf⟩)
  have hc := (card_le_card hs).trans (card_union_le _ _)
  have he := card_sdiff_add_card_inter g f
  omega

theorem simultaneous {G : Set (Row α)} (size : ∀ g ∈ G, g.card = 4)
    (near : ∀ g ∈ G, ∀ f ∈ G, 3 ≤ (g ∩ f).card)
    (outside : ∀ f ∈ G, ∀ d ∈ D, (f ∩ d.map φ).card ≤ 2)
    (first : ∃ f ∈ G, (f ∩ X.map φ).card ≤ 2)
    (second : ∃ f ∈ G, (f ∩ Y.map φ).card ≤ 2) :
    ∃ f ∈ G, (f ∩ X.map φ).card ≤ 2 ∧ (f ∩ Y.map φ).card ≤ 2 := by
  obtain ⟨f, hf, hy⟩ := second
  by_cases hx : (f ∩ X.map φ).card ≤ 2
  · exact ⟨f, hf, hx, hy⟩
  obtain ⟨g, hg, hx'⟩ := first
  exact ⟨g, hg, hx', mate (size g hg) (near g hg f hf)
    (onePoint φ (outside f hf) (by omega))⟩

/-- The two colliding uses of a third paired position give m+1 packing rows.
An individual substitution is required at ordinary positions only. -/
theorem mixedExchange {m : ℕ} (F : Set (Row α)) (G : Fin m → Set (Row α))
    (size : ∀ g ∈ F, g.card = 4) (sub : ∀ i, G i ⊆ F)
    (near : ∀ i, ∀ g ∈ G i, ∀ f ∈ G i, 3 ≤ (g ∩ f).card)
    (across : ∀ i j, i ≠ j → ∀ g ∈ G i, ∀ f ∈ G j, (g ∩ f).card ≤ 2)
    (u p q e : Fin m)
    (old : U.map φ ∈ G u)
    (orig : P.map φ ∈ G p) (orig' : p'.map φ ∈ G p)
    (other : Q.map φ ∈ G q)
    (extra : ∃ f ∈ G e, E.map φ ⊆ f) (extra' : e'.map φ ∈ G e)
    (xmem : X.map φ ∈ F) (ymem : Y.map φ ∈ F)
    (swap : ∀ i, i ≠ u → i ≠ p → i ≠ q → i ≠ e →
      (∃ f ∈ G i, (f ∩ X.map φ).card ≤ 2) ∧ (∃ f ∈ G i, (f ∩ Y.map φ).card ≤ 2)) :
    ∃ R : Finset (Row α), R.card = m + 1 ∧ (∀ r ∈ R, r ∈ F) ∧
      ∀ r ∈ R, ∀ s ∈ R, r ≠ s → (r ∩ s).card ≤ 2 := by
  have known : ∀ d ∈ ({p', Q, e'} : Finset (Row (Fin 8))),
      (d.map φ ∩ X.map φ).card ≤ 2 ∧ (d.map φ ∩ Y.map φ).card ≤ 2 := by
    intro d hd
    rw [← map_inter, ← map_inter, card_map, card_map]
    exact knownEnds d hd
  have chooseRows (i : Fin m) : ∃ f : Row α, f ∈ F ∧ (f ∩ Y.map φ).card ≤ 2 ∧
      (i = u ∧ f = X.map φ ∨ i ≠ u ∧ f ∈ G i ∧ (f ∩ X.map φ).card ≤ 2) := by
    by_cases hi : i = u
    · refine ⟨X.map φ, xmem, ?_, Or.inl ⟨hi, rfl⟩⟩
      rw [← map_inter, card_map]
      decide
    suffices ∃ f ∈ G i, (f ∩ X.map φ).card ≤ 2 ∧ (f ∩ Y.map φ).card ≤ 2 by
      obtain ⟨f, hf, hx, hy⟩ := this
      exact ⟨f, sub i hf, hy, Or.inr ⟨hi, hf, hx⟩⟩
    by_cases hp : i = p
    · subst i
      exact ⟨_, orig', known p' (by simp)⟩
    by_cases hq : i = q
    · subst i
      exact ⟨_, other, known Q (by simp)⟩
    by_cases he : i = e
    · subst i
      exact ⟨_, extra', known e' (by simp)⟩
    obtain ⟨hs, ht⟩ := swap i hi hp hq he
    refine simultaneous φ (fun g hg => size g (sub i hg)) (near i) ?_ hs ht
    intro f hf d hd
    simp only [D, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact across i u hi f hf _ old
    · exact across i p hp f hf _ orig
    · exact across i q hq f hf _ other
    · obtain ⟨g, hg, hsub⟩ := extra
      exact (card_le_card (inter_subset_inter_left hsub)).trans (across i e he f hf g hg)
  choose r hr hy hr' using chooseRows
  have sep (i j : Fin m) (hne : i ≠ j) : (r i ∩ r j).card ≤ 2 := by
    rcases hr' i with ⟨hi, hri⟩ | ⟨hi, hri, hix⟩ <;>
      rcases hr' j with ⟨hj, hrj⟩ | ⟨hj, hrj, hjx⟩
    · exact False.elim (hne (hi.trans hj.symm))
    · rw [hri, inter_comm]
      exact hjx
    · rw [hrj]
      exact hix
    · exact across i j hne _ hri _ hrj
  have distinct : Set.InjOn r (↑(univ : Finset (Fin m))) := by
    intro i _ j _ heq
    by_contra hn
    have hc := sep i j hn
    rw [heq, inter_self, size _ (hr j)] at hc
    omega
  have fresh : Y.map φ ∉ univ.image r := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.mp h
    have hc := hy i
    rw [← hi, inter_self, size _ (hr i)] at hc
    omega
  refine ⟨insert (Y.map φ) (univ.image r), ?_, ?_, ?_⟩
  · rw [card_insert_of_notMem fresh, card_image_iff.mpr distinct, card_univ, Fintype.card_fin]
  · intro f hf
    rcases mem_insert.mp hf with rfl | ha
    · exact ymem
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact hr i
  · intro f hf g hg hne
    rcases mem_insert.mp hf with rfl | ha <;> rcases mem_insert.mp hg with rfl | hb
    · exact False.elim (hne rfl)
    · obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      rw [inter_comm]
      exact hy j
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      exact hy i
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha
      obtain ⟨j, _, rfl⟩ := mem_image.mp hb
      exact sep i j (fun hij => hne (congrArg r hij))

#print axioms mixedExchange
end Representatives
