import Feedback
import Restored
import Plane
namespace Stretch.Six
open J E V

-- Edge count is for directed ordered pairs. No loops or opposite arcs
-- means there is exactly one such pair per underlying undirected edge.
def N (d : Plan) := (listAll d).items.length
def M (d : Plan) := (edgeList d).length
theorem density (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    0 < N d ∧ M d = N d + 5 ∧ 2*M d = 2*N d + 10 := by
  have arc : (edgeList (family h hl)).length = 6*h-2 := (arcCount h hl).2.2
  dsimp only [M,N]
  rw [arc,order]
  omega

-- Clearing the two positive denominators encodes
-- 2 < 2 M / N < 2 + 1 / k without rounded division.
def CloseToTwo (d : Plan) (k : Nat) :=
  0 < k ∧ 0 < N d ∧ 2*N d < 2*M d ∧ (2*M d)*k < (2*k+1)*N d

theorem sparse (k h : Nat) (hk : 0 < k) (hl : 4 ≤ h) (big : 2*k+4 ≤ h) :
    CloseToTwo (family h hl) k := by
  let d := family h hl
  obtain ⟨pos',_,eq⟩ := density h hl
  have sz : N d = 6*h-7 := order h hl
  have gap : 10*k < N d := by omega
  refine ⟨hk,pos',by omega,?_⟩
  change 2*M d = 2*N d + 10 at eq
  change (2*M d)*k < (2*k+1)*N d
  rw [eq,Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc,
    Nat.mul_comm (N d) k]
  exact Nat.add_lt_add_left gap _

-- The same examples witness all properties simultaneously, at even girth
-- beyond any requested lower bound b.
theorem simultaneous (k b : Nat) (hk : 0 < k) :
    ∃ h, ∃ hl : 4 ≤ h, b ≤ h ∧ h%2 = 0 ∧
      let d := family h hl
      CloseToTwo d k ∧ feedbackNumber (Arc6 d) 1 3 ∧
      feedbackNumber (symGraph (Arc6 d)) 3 3 ∧
      Wagner (Arc6 d) ∧ Bipartite (Arc6 d) ∧ Fibre.Strong (Arc6 d) ∧
      undirectedGirth (Arc6 d) h ∧ Good (Arc6 d) PC ∧ Good (changed d) PC ∧
      (¬ ∃ K, Kernel (Arc6 d) PC K) ∧ Kernel (changed d) PC (selected d) ∧
      (∀ x y col, (x,y) ≠ (pivot d,j c) → (changed d x y col ↔ Arc6 d x y col)) ∧
      (∀ col, Arc6 d (pivot d) (j c) col ↔ col = 2) ∧
      (∀ col, changed d (pivot d) (j c) col ↔ col = 0) := by
  let h := 2*(k+b)+4
  have hl : 4 ≤ h := by unfold h; omega
  have ev : h%2 = 0 := by unfold h; omega
  exact ⟨h,hl,by unfold h; omega,ev,sparse k h hk hl (by unfold h; omega),
    (feedback h hl).1,(feedback h hl).2,planarCertificate _,evenBipartite h hl ev,
    strong _,exactGirth h hl,proper h hl,(changedGood h hl).1,noKernel _,
    restored h hl,(oneArc _).2⟩
end Stretch.Six
