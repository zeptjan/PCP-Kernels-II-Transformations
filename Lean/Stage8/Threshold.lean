import Width
import Small
namespace Stretch.Six
open Pairs Blocks
open scoped Classical
noncomputable section
variable {X : Type} {G : Graph X}
def Points (G : Graph X) (x y : X) := ∃ col, G x y col
variable (D : Cover G 1)

def score : Nat → X → Nat
  | 0, _ => 0
  | n+1,x => match D.up x with
    | [] => n+1
    | y::_ => score n y + (if Points G x y then 2 else 0)

theorem stableScore (n : Nat) (x : X) (bound : D.rank x ≤ n) :
    score D (n+1) x = score D n x + 1 := by
  induction n generalizing x with
  | zero =>
    cases eq : D.up x with
    | nil => simp [score,eq]
    | cons v vs =>
      have := D.down x v (by rw [eq]; simp)
      omega
  | succ n ih =>
    cases eq : D.up x with
    | nil => simp [score,eq]
    | cons v vs =>
      have := D.down x v (by rw [eq]; simp)
      simp only [score,eq]
      have h' := ih v (by omega)
      rw [score] at h'
      omega

theorem scoreBound (n : Nat) (x : X) : score D n x ≤ 2*n := by
  induction n generalizing x with
  | zero => simp [score]
  | succ n ih =>
    cases eq : D.up x with
    | nil => simp [score,eq]; omega
    | cons v vs =>
      have := ih v
      rw [score,eq]
      simp only
      split <;> omega

theorem scoreDiff (n : Nat) (x y) (mem : y ∈ D.up x) :
    score D (n+1) x = score D n y + (if Points G x y then 2 else 0) := by
  have sz := D.size x
  rw [score]
  generalize D.up x = l at sz mem ⊢
  cases l with
  | nil => contradiction
  | cons z zs =>
    have emp : zs = [] := by simpa using sz
    subst zs
    simp at mem
    subst z
    rfl

theorem widthOneKernel (L : Listing X) (one : twLE G 1)
    (oriented' : ∀ x y, Points G x y → ¬Points G y x) :
    ∃ K, Kernel G PC K := by
  obtain ⟨d⟩ := one
  by_cases emp : L.items = []
  · have none (x : X) : False := by have := L.full x; simp [emp] at this
    exact ⟨fun _ => False,fun x => (none x).elim,fun x => (none x).elim⟩
  obtain ⟨z,_,max'⟩ := maxRank L.items d.rank emp
  let n := d.rank z
  have bnd (x) : d.rank x ≤ n := max' x (L.full x)
  have fall (x y col) (e : G x y col) : score d (n+1) y < score d (n+1) x := by
    have xy : Points G x y := ⟨_,e⟩
    rcases d.edge x y (.inl xy) with m'|m'
    · rw [scoreDiff d n x y m',stableScore d n y (bnd y),if_pos xy]
      omega
    · rw [scoreDiff d n y x m',stableScore d n x (bnd x),if_neg (oriented' x y xy)]
      omega
  obtain ⟨K,k⟩ := ranked (Reach G PC) (score d (n+1)) (fun _ _ => descends fall) (2*(n+1)+1)
  exact ⟨K,k.indep,fun x => k.abs x (Nat.lt_succ_of_le (scoreBound d _ x))⟩
end
end Stretch.Six
