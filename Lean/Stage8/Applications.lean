import Masks
import Palettes
namespace Stretch.Blocks
open Fibre Pairs
variable {V W : Type} {G : Graph V} {H : Graph W} {f : W → V} {S : V → Prop}

-- Directly stated for coloured digraphs, allowing arbitrary turn rules.
theorem pcp_transfer {a b : Rule} (onto : ∀ i, ∃ x, f x = i)
    (row : Rows (Reach H b) f) (test : PairTest (Reach G a) (Reach H b) f)
    (J : W → Prop) :
    Kernel H b J ↔ Kernel G a (imageK f J) ∧ Valid (Reach H b) f J := by
  have irr (x : V) : ¬Reach G a x x := by
    rintro ⟨_,_,r,n,d⟩
    have h := (simple_end.mp d).2
    cases r with
    | nil => contradiction
    | step => exact h List.mem_cons_self
  have law := (two_block_criterion onto irr row).mpr test
  rw [← interpretation,← interpretation G]
  exact law (fun _ => True) J

theorem solutions_reach (L : Listing V) (G : Graph V) :
    solutions L (Reach G PC) = kernels L G := by
  unfold solutions kernels
  apply List.filter_congr
  intro K _
  simp [interpretation]

theorem pcp_weighted (onto : ∀ i, ∃ x, f x = i)
    (law : Law (Reach G PC) (Reach H PC) f) (L : Listing V) (M : Listing W) :
    countK M H = Multi.poly L (multiplicity M (Reach H PC) f) (kernels L G) := by
  simpa only [solutions_reach,countK] using weighted onto law L M

-- Reachability between different blocks factors through the repeated-vertex relation.
theorem clone_law (s : Multi.Copies f S) :
    Law (Multi.Via G S) (Reach (splitGraph G f) PC) f :=
  complete_cross s.onto (fun _ h => h.1 rfl) (fun _ _ => Multi.reach_iff s)

theorem clear_law (s : Multi.Copies f S) (ok : Multi.Clear G S) :
    Law (Reach G PC) (Reach (splitGraph G f) PC) f :=
  complete_cross s.onto (fun _ => irreflexive)
    (fun _ _ ne => (Multi.reach_iff s ne).trans (Multi.direct_iff ok _ _))

-- Combine an arbitrary exact block transformation with a private-sink expansion.
-- All kernels of the latter arise uniquely from the intermediate graph.
theorem with_sinks {m : Nat} {a b : Rule} (plan : Scheme b m)
    (law : Law (Reach G a) (Reach H b) f) (J : Node H m → Prop) :
    Kernel (Expand H plan) b J ↔
      ∃ P, J = extend P ∧ Kernel G a (imageK f P) ∧ Valid (Reach H b) f P := by
  have h (P : W → Prop) : Kernel H b P ↔
      Kernel G a (imageK f P) ∧ Valid (Reach H b) f P := by
    rw [← interpretation,← interpretation G]
    exact law (fun _ => True) P
  constructor
  · intro k
    have e := forced k
    exact ⟨_,e,(h _).mp ((kernel_transfer H plan _).mp (e ▸ k))⟩
  · rintro ⟨P,rfl,u⟩
    exact (kernel_transfer H plan P).mpr ((h P).mpr u)

-- An exact count for blocks even when the underlying graph has no
-- strong-connectivity or cycle assumptions.
theorem unrestricted_clone_count (s : Multi.Copies f S) (G : Graph V)
    (L : Listing V) (M : Listing W) :
    countK M (splitGraph G f) =
      Multi.poly L (multiplicity M (Reach (splitGraph G f) PC) f)
        (solutions L (Multi.Via G S)) := by
  simpa only [solutions_reach,countK] using weighted s.onto (clone_law (G := G) s) L M
end Stretch.Blocks
