module

public import RepArrows
public import Mathlib.Data.Fintype.Fin

/-! A kernel-checked seven-point projection for any obstructing pair. In order the coordinates are x, y, a, A, b, B, c. -/

@[expose] public section
noncomputable section
namespace Representatives.Full
open Finset
set_option autoImplicit false

variable {α : Type*} [DecidableEq α]

namespace Pattern
abbrev Point := Fin 7
abbrev Word := Row Point

def s₁ : Word := {0,1,2,3}
def s₂ : Word := {0,1,4,5}
def o₁ : Word := {0,2,4,6}
def o₂ : Word := {1,2,4,6}
def l₁ : Word := {0,2,3,4}
def l₂ : Word := {1,2,3,6}
def l₃ : Word := {1,2,4,5}
def l₄ : Word := {0,4,5,6}
def levers : Family Point := {l₁,l₂,l₃,l₄}
def old : Family Point := {s₁,s₂,o₁,o₂}

theorem four : #levers = 4 := by decide +kernel

theorem packed : ∀ t ∈ levers, ∀ u ∈ levers, t ≠ u → #(t ∩ u) ≤ 2 := by decide +kernel

def tips (H : Word) : Word :=
  univ.filter fun p => p ∉ H ∧ (∀ t ∈ old, #(t ∩ insert p H) ≤ 2) ∧
    ∃ t ∈ levers, 3 ≤ #(t ∩ insert p H)

def good (H : Word) (p q : Point) :=
  ({2,3} ⊆ H ∧ ({p,q} : Word) = {4,6}) ∨
  ({4,5} ⊆ H ∧ ({p,q} : Word) = {2,6}) ∨
  ({2,4} ⊆ H ∧ ({p,q} : Word) = {3,5}) ∨
  (H = {3,5,6} ∧ (({p,q} : Word) = {2,4} ∨ ({p,q} : Word) = {2,0} ∨
    ({p,q} : Word) = {4,1} ∨ ({p,q} : Word) = {0,1}))

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 8192 in
theorem test : ∀ H ∈ (univ : Word).powerset, #H ≤ 3 →
    ∀ p ∈ tips H, ∀ q ∈ tips H, p ≠ q →
    (∀ t ∈ levers, #(t ∩ insert p H) ≤ 2 ∨ #(t ∩ insert q H) ≤ 2) →
    good H p q := by
  unfold good
  decide +kernel

end Pattern

end Representatives.Full
