module

public import RepAssemble

/-! A polynomial bound on all candidates in the staged searches. It counts candidates once per applicable group, even when a search could terminate early. -/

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

def scans (F : Family α) (S P : Parts α) :=
  #(small 3 S ×ˢ small 3 P ×ˢ small 4 F) +
  (∑ g ∈ hardSet F S P, #(jobCandidates F S P g)) +
  #(classes S P) * #(small 8 (pool F)) +
  #(regular F S P) * #(small 2 (pool F)) +
  #S * #(small 1 (pool F))

def jobVolume (f s p : ℕ) :=
  let v := 4 * f
  p * (s * (s * (s * (v * (v * (v * (v * (v * 2))))))))

def scanVolume (f s p : ℕ) :=
  let q := (4 * f)^3
  volume 3 s * (volume 3 p * volume 4 f) +
  p * jobVolume f s p +
  p * volume 8 q +
  p * volume 2 q +
  s * volume 1 q

theorem scan_bound (o : Product F S P) : scans F S P ≤ scanVolume #F #S #P := by
  have b : #(hardSet F S P) ≤ #P := card_le_card (filter_subset _ _)
  have c : #(regular F S P) ≤ #P := card_le_card (sdiff_subset.trans sdiff_subset)
  have d : (∑ g ∈ hardSet F S P, #(jobCandidates F S P g)) ≤ #P * jobVolume #F #S #P := by
    refine le_trans (sum_le_sum (g := fun _ => jobVolume #F #S #P)
      (fun _ _ => candidate_count o.size S P _)) ?_
    rw [sum_const]
    exact Nat.mul_le_mul_right _ b
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (trade_size _ _ _) d)
    (Nat.mul_le_mul (classes_size _ _) (purchase_size o.size _)))
    (Nat.mul_le_mul c (purchase_size o.size _))) (Nat.mul_le_mul_left _ (purchase_size o.size _))

theorem input_scan_bound {mark : Row α → Row α} (p : Input F A J) (m : Marks A mark) :
    scans F (marked A mark) (foldAll J) ≤ scanVolume #F #A #J := by
  have h := scan_bound (p.attach.attach m)
  rwa [m.count,p.count] at h

end Representatives.Full
