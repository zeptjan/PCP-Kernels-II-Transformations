import Results

/- Paper II, review pass 2. Place beside Results.lean in Lean/Stage8.
   Run lake build Results, then lake env lean Paper2Exact.lean.
   No change to the original sources is necessary. -/
namespace Amp
open Stretch Stretch.Six Stretch.Pairs

/-- The scalar sequence in the manuscript, defined independently of Chain.counts. -/
def paperT (h : Nat) : Nat → Nat
  | 0 => (h - 1)^2
  | 1 => (h - 1) + (h - 1)^2 * (h - 2)
  | k+2 => (h - 2) * paperT h (k+1) + paperT h k

theorem paperBaseZero (h : Nat) (hh : 4 ≤ h) :
    total h 0 = (h - 1)^2 := by
  change (h-1) + (h-1)*(h-2) = (h-1)^2
  have gap : 1 + (h-2) = h-1 := by omega
  calc
    _ = (h-1)*(1+(h-2)) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := by rw [gap, Nat.pow_two]

theorem paperBaseOne (h : Nat) (hh : 4 ≤ h) :
    total h 1 = (h - 1) + (h - 1)^2 * (h - 2) := by
  have gap : 1 + (h-2) = h-1 := by omega
  let b := (h-1)*(h-2)
  change b + ((h-1) + (h-2)*b) = _
  calc
    _ = (h-1) + (1+(h-2))*b := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ = _ := by rw [gap, Nat.pow_two, Nat.mul_assoc]

/-- The sum in exponentialEdit equals the manuscript sequence at every index. -/
theorem totalIsPaperT (h : Nat) (hh : 4 ≤ h) (k : Nat) :
    total h k = paperT h k := by
  suffices p : total h k = paperT h k ∧ total h (k+1) = paperT h (k+1) from p.1
  induction k with
  | zero => exact ⟨paperBaseZero h hh, paperBaseOne h hh⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    change total h (k+2) = paperT h (k+2)
    rw [recurrence, ih.2, ih.1]
    rfl

/-- The two lists in the rectangle cannot share a vertex.
    A shared vertex would have gained a simple path to itself. -/
theorem localityDisjoint {X : Type} {G H : Graph X} {h : Nat}
    (loc : Locality G H h) :
    ∃ S R : List X, S.Nodup ∧ R.Nodup ∧ S.length = 2*h-3 ∧ R.length = h-1 ∧
      (∀ x, x ∈ S → x ∉ R) ∧
      ∀ x y, (Reach H PC x y ∧ ¬ Reach G PC x y) ↔ x ∈ S ∧ y ∈ R := by
  obtain ⟨_,S,R,ns,nr,ls,lr,rect⟩ := loc
  refine ⟨S,R,ns,nr,ls,lr,?_,rect⟩
  intro x xs xr
  exact Fibre.irreflexive ((rect x x).mpr ⟨xs,xr⟩).1

/-- Exact count and exponential lower bound in the notation of Theorem 1. -/
theorem paperExact (h : Nat) (hh : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 6*h-7+(h-1)*k ∧ Restricted G h ∧ Restricted H h ∧
      Edit G H ∧ Locality G H h ∧ Differences G H ((2*h-3)*(h-1)) ∧
      countK L G = 0 ∧ countK L H = paperT h k ∧
      (h-1)*(h-2)^(k+1) ≤ paperT h k := by
  obtain ⟨X,L,G,H,sz,g,d,e,loc,none,eq,lb⟩ := exponentialEdit h hh k
  have exactCount : countK L H = paperT h k :=
    Eq.trans (show countK L H = total h k from eq) (totalIsPaperT h hh k)
  refine ⟨X,L,G,H,sz,g,d,e,loc,exactDelta loc,none,exactCount,?_⟩
  rw [← exactCount, Nat.pow_succ, Nat.mul_comm ((h-2)^k), ← Nat.mul_assoc]
  exact lb

end Amp
#print axioms Amp.totalIsPaperT
#print axioms Amp.localityDisjoint
#print axioms Amp.paperExact
