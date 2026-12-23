import Stronger
import Paper2Exact
import WalkCount

/- Full classification even at an unsafe attachment vertex. -/
namespace ExtensionLaw
open Sum Chain PeerReview
variable {X Y : Type} {R S : X → X → Prop} {v : X}

theorem classify (u : Y) (J : X ⊕ Y → Prop) :
    Kernel (extend R v) J ↔
    Punctured R v (fun x => J (inl x)) ∧
    Choice (J (inl v)) (fun y => J (inr y)) := by
  constructor
  · rintro ⟨ind,abs⟩
    refine ⟨⟨fun _ _ => ind _ _,?_⟩,?_⟩
    · intro x ne miss
      obtain ⟨y,jy,r⟩ := abs _ miss
      cases y with
      | inl y => exact ⟨y,jy,r⟩
      | inr => exact (ne r).elim
    · by_cases sel : J (inl v)
      · exact .inl ⟨sel,fun y jy => ind _ _ sel jy (show v = v from rfl)⟩
      have hit : ∃ y, J (inr y) := by
        by_cases a : J (inr u)
        · exact ⟨u,a⟩
        obtain ⟨y,jy,e⟩ := abs _ a
        cases y with
        | inr i => exact ⟨i,jy⟩
        | inl x => exact (sel ((show x = v from e) ▸ jy)).elim
      obtain ⟨z,jz⟩ := hit
      exact .inr ⟨sel,z,fun y => ⟨fun jy => Classical.byContradiction
        (fun ne => ind _ _ jy jz (show y ≠ z from ne)),fun e => e.symm ▸ jz⟩⟩
  · rintro ⟨⟨ind,abs⟩,choice⟩
    have exclude (y : Y) (jy : J (inr y)) : ¬J (inl v) := by
      rcases choice with ⟨_,none⟩|⟨miss,_⟩
      · exact (none y jy).elim
      · exact miss
    constructor
    · intro x y a b r
      cases x <;> cases y
      · exact ind _ _ a b r
      · simp only [extend] at r; subst_vars; exact exclude _ b a
      · simp only [extend] at r; subst_vars; exact exclude _ a b
      · rcases choice with ⟨_,none⟩|⟨_,i,h⟩
        · exact none _ a
        · exact r (((h _).mp a).trans ((h _).mp b).symm)
    · intro x miss
      cases x with
      | inl x =>
        by_cases eq : x = v
        · subst x
          rcases choice with ⟨jv,_⟩|⟨_,i,h⟩
          · contradiction
          · exact ⟨inr i,(h i).mpr rfl,show v = v from rfl⟩
        obtain ⟨y,jy,r⟩ := abs x eq miss
        exact ⟨inl y,jy,r⟩
      | inr x =>
        rcases choice with ⟨jv,_⟩|⟨_,i,h⟩
        · exact ⟨inl v,jv,show v = v from rfl⟩
        · exact ⟨inr i,(h i).mpr rfl,show x ≠ i from fun e => miss ((h x).mpr e)⟩

theorem safeStep (s : Safe R v) (u : Y) (J : X ⊕ Y → Prop) :
    Kernel (extend R v) J ↔
    Kernel R (fun x => J (inl x)) ∧ Choice (J (inl v)) (fun y => J (inr y)) := by
  constructor
  · intro k
    exact ⟨(exactRestriction u).mpr s _ k,((classify u _).mp k).2⟩
  · rintro ⟨⟨ind,abs⟩,ch⟩
    exact (classify u _).mpr ⟨⟨ind,fun x _ => abs x⟩,ch⟩

theorem preserveEquality (r : Safe R v) (s : Safe S v)
    (eq : ∀ K, Kernel R K ↔ Kernel S K) (u : Y) (J : X ⊕ Y → Prop) :
    Kernel (extend R v) J ↔ Kernel (extend S v) J := by
  rw [safeStep r u,safeStep s u,eq]

theorem preserveDisjoint (r : Safe R v) (s : Safe S v)
    (apart : ∀ K, Kernel R K → ¬Kernel S K) (u : Y) (J : X ⊕ Y → Prop) :
    Kernel (extend R v) J → ¬Kernel (extend S v) J := by
  intro a b
  exact apart _ ((safeStep r u _).mp a).1 ((safeStep s u _).mp b).1

open Amp
theorem betterBound (h : Nat) (_hh : 4 ≤ h) (k : Nat) :
    (h-1)^2 * (h-2)^k ≤ paperT h k := by
  induction k with
  | zero => simp [paperT]
  | succ k ih =>
    have step : (h-2)*paperT h k ≤ paperT h (k+1) := by
      cases k with
      | zero =>
        change (h-2)*(h-1)^2 ≤ (h-1)+(h-1)^2*(h-2)
        rw [Nat.mul_comm]
        exact Nat.le_add_left _ _
      | succ k =>
        change (h-2)*paperT h (k+1) ≤ (h-2)*paperT h (k+1)+paperT h k
        exact Nat.le_add_right _ _
    rw [Nat.pow_succ (h-2) k,← Nat.mul_assoc,Nat.mul_comm _ (h-2)]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) step

/-- An arithmetic consequence of the two-state update at h=3.
This statement does not construct a triangle graph. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

theorem triangleNumbers (k : Nat) : paperT 3 k = 2*fib (k+3) := by
  suffices p : paperT 3 k = 2*fib (k+3) ∧ paperT 3 (k+1) = 2*fib (k+4) from p.1
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨ih.2,?_⟩
    change 1*paperT 3 (k+1)+paperT 3 k = 2*(fib (k+4)+fib (k+3))
    rw [ih.1,ih.2,Nat.one_mul,Nat.mul_add]
end ExtensionLaw
#print axioms ExtensionLaw.classify
#print axioms ExtensionLaw.safeStep
#print axioms ExtensionLaw.preserveEquality
#print axioms ExtensionLaw.preserveDisjoint
#print axioms ExtensionLaw.betterBound
#print axioms ExtensionLaw.triangleNumbers
