import Obstruction
namespace Stretch.Six
open Obstruction
deriving instance DecidableEq for Label
inductive J where | a | b | c deriving DecidableEq
inductive E where | p | q | r | t | u | w deriving DecidableEq
open J E Label
def jl : J → Label | a => A | b => B | c => C
def el : E → Label | p => P | q => Q | r => R | t => T | u => U | w => W
def src : E → J | p | t | w => a | q | u => b | r => c
def dst : E → J | p => a | q | t => b | r | u | w => c
def first : E → Nat | p | t | u => 0 | q | w => 1 | r => 2
def last : E → Nat | p | r => 1 | q | u => 2 | t | w => 0

structure Plan where
  k : E → Nat
  ink : E → Nat → Nat
  bottom : ∀ e, ink e 0 = last e
  turns : ∀ e i, i < k e → ink e (i+1) ≠ ink e i
  top : ∀ e, first e ≠ ink e (k e)
  three : ∀ e i, ink e i ≤ 2

-- Indices run backwards. The arc from interior vertex 0 finishes the chain.
inductive V (d : Plan) where
  | j (s : J)
  | m (e : E) (i : Nat) (h : i ≤ d.k e)
open V
variable {d : Plan}
def tag : V d → Label
  | j s => jl s
  | m e _ _ => el e
inductive Arc6 (d : Plan) : Graph (V d)
  | cb : Arc6 d (j c) (j b) 1
  | ba : Arc6 d (j b) (j a) 2
  | beginC (e : E) : Arc6 d (j (src e)) (m e (d.k e) (Nat.le_refl _)) (first e)
  | finish (e : E) : Arc6 d (m e 0 (Nat.zero_le _)) (j (dst e)) (last e)
  | next (e : E) (i : Nat) (h : i+1 ≤ d.k e) :
      Arc6 d (m e (i+1) h) (m e i (by omega)) (d.ink e (i+1))

def third (x y : Nat) := if x ≠ 0 ∧ y ≠ 0 then 0 else if x ≠ 1 ∧ y ≠ 1 then 1 else 2
theorem diff (x y) : third x y ≠ x ∧ third x y ≠ y ∧ third x y ≤ 2 := by
  unfold third
  split <;> first | omega | (split <;> omega)
def paint (e : E) : Nat → Nat
  | 0 => last e
  | i+1 => third (first e) (paint e i)
def offset : E → Nat | p | q | r => 2 | t | u => 3 | w => 4
def family (h : Nat) (hl : 4 ≤ h) : Plan where
  k e := h - offset e
  ink := paint
  bottom _ := rfl
  turns e i _ := (diff _ _).2.1
  top e := by
    cases he : h - offset e with
    | zero => cases e <;> simp [offset] at he <;> first | decide | omega
    | succ i => exact Ne.symm (diff (first e) (paint e i)).1
  three e i := by
    cases i with
    | zero => cases e <;> decide
    | succ i => exact (diff (first e) (paint e i)).2.2

theorem cycle_arithmetic (h) (hl : 4 ≤ h) (e : E) :
    (family h hl).k e + 2 + (offset e - 2) = h := by
  change h - offset e + 2 + (offset e - 2) = h
  cases e <;> simp [offset] <;> omega

theorem palette {x y : V d} {z} (e : Arc6 d x y z) : z ≤ 2 := by
  cases e with
  | cb | ba => decide
  | beginC i | finish i => cases i <;> decide
  | next i n _ => exact d.three i (n+1)
end Stretch.Six
