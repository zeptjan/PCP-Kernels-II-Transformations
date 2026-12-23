import Std

/- Abstract reachability calculation. The graph-to-relation argument
   and its application to the base family are now formalised in ReachRing through Results. -/
namespace Chain
open Sum
variable {X Y : Type}
def Kernel (R : X → X → Prop) (K : X → Prop) :=
  (∀ x y, K x → K y → ¬R x y) ∧ (∀ x, ¬ K x → ∃ y, K y ∧ R x y)
def Guard (R : X → X → Prop) (v : X) :=
  ∃ w, w ≠ v ∧ R v w ∧ ∀ y, R w y → y = v ∨ R v y

def extend (R : X → X → Prop) (v : X) : X ⊕ Y → X ⊕ Y → Prop
  | inl x, inl y => R x y
  | inl x, inr _ => x = v
  | inr _, inl y => y = v
  | inr u, inr t => u ≠ t

def Choice (takeV : Prop) (L : Y → Prop) :=
  (takeV ∧ ∀ y, ¬ L y) ∨ (¬takeV ∧ ∃ u, ∀ y, L y ↔ y = u)

theorem step {R : X → X → Prop} {v : X} (w : Guard R v) (u₀ : Y)
    (J : X ⊕ Y → Prop) :
    Kernel (extend R v) J ↔
    Kernel R (fun x => J (inl x)) ∧ Choice (J (inl v)) (fun y => J (inr y)) := by
  constructor
  · rintro ⟨ind,abs⟩
    have old (x : X) (ne : x ≠ v) (miss : ¬J (inl x)) : ∃ y, J (inl y) ∧ R x y := by
      obtain ⟨y,jy,e⟩ := abs _ miss
      cases y with
      | inl t => exact ⟨t,jy,e⟩
      | inr _ => exact False.elim (ne e)
    refine ⟨⟨fun x y => ind (inl x) (inl y),?_⟩,?_⟩
    · intro x miss
      by_cases eq : x = v
      · subst x
        obtain ⟨t,ne,e,rest⟩ := w
        by_cases jt : J (inl t)
        · exact ⟨t,jt,e⟩
        obtain ⟨y,jy,f⟩ := old t ne jt
        exact ⟨y,jy,(rest y f).resolve_left (by rintro rfl; contradiction)⟩
      exact old x eq miss
    · by_cases jv : J (inl v)
      · exact .inl ⟨jv,fun y jy => ind (inl v) (inr y) jv jy (by exact (rfl : v = v))⟩
      have pick : ∃ u, J (inr u) := by
        by_cases hit : J (inr u₀)
        · exact ⟨_,hit⟩
        obtain ⟨t,jt,e⟩ := abs _ hit
        cases t with
        | inr u => exact ⟨u,jt⟩
        | inl x =>
          change x = v at e
          subst x; contradiction
      obtain ⟨u,ju⟩ := pick
      refine .inr ⟨jv,u,fun y => ⟨fun jy => ?_,fun eq => eq.symm ▸ ju⟩⟩
      exact Classical.byContradiction fun ne => ind _ _ jy ju (show y ≠ u from ne)
  · rintro ⟨⟨ind,abs⟩,ch⟩
    have exclude (y : Y) (jy : J (inr y)) : ¬J (inl v) := by
      rcases ch with ⟨_,none⟩|⟨miss,_⟩
      · exact (none y jy).elim
      · exact miss
    constructor
    · intro x y jx jy e
      cases x <;> cases y
      · exact ind _ _ jx jy e
      · simp only [extend] at e; subst_vars; exact exclude _ jy jx
      · simp only [extend] at e; subst_vars; exact exclude _ jx jy
      · rcases ch with ⟨_,none⟩|⟨_,u,h⟩
        · exact none _ jx
        · simp only [extend] at e
          exact e (((h _).mp jx).trans ((h _).mp jy).symm)
    · intro x miss
      cases x with
      | inl x =>
        obtain ⟨y,jy,f⟩ := abs x miss
        exact ⟨inl y,jy,f⟩
      | inr x =>
        rcases ch with ⟨jv,_⟩|⟨_,u,h⟩
        · exact ⟨inl v,jv,show v = v from rfl⟩
        · exact ⟨inr u,(h u).mpr rfl,show x ≠ u from fun eq => miss ((h x).mpr eq)⟩

theorem nextGuard (R : X → X → Prop) (v : X) (x y : Y) (ne : y ≠ x) :
    Guard (extend R v) (inr x) := by
  refine ⟨inr y,by simpa using ne,show x ≠ y from Ne.symm ne,?_⟩
  intro t h
  cases t with
  | inl => exact .inr h
  | inr z =>
    by_cases eq : z = x
    · exact .inl (by rw [eq])
    · exact .inr (show x ≠ z from Ne.symm eq)

-- b counts choices omitting the current attachment vertex.
def counts (h : Nat) : Nat → Nat × Nat
  | 0 => (h-1,(h-1)*(h-2))
  | n+1 => let (a,b) := counts h n; (b,a+(h-2)*b)

theorem lower (h k : Nat) : (h-1)*(h-2)*(h-2)^k ≤ (counts h k).2 := by
  induction k with
  | zero => simp [counts]
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc]
    simp only [counts]
    exact Nat.le_trans (Nat.mul_le_mul_right _ ih)
      (by rw [Nat.mul_comm (counts h k).2]; exact Nat.le_add_left _ _)

theorem exponential (k : Nat) : 6 * 2^k ≤ (counts 4 k).1 + (counts 4 k).2 :=
  Nat.le_trans (lower 4 k) (Nat.le_add_left _ _)
end Chain

#print axioms Chain.step
#print axioms Chain.nextGuard
#print axioms Chain.lower
#print axioms Chain.exponential
