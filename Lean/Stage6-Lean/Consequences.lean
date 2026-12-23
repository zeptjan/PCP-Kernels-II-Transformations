import Counting
import Cycles

namespace Stretch.Pairs
open Point
variable {V : Type} {G : Graph V} {a b : V → Nat}

theorem count_monotone (L : Listing V) (G : Graph V) (a b : V → Nat) :
    countK L G ≤ countK (joinedList L G) (Joined G a b) := by
  let t : Sink G → Prop := fun _ => False
  have eq : Cut G a t = G := by
    funext x y c
    simp [Cut,t,Swapped]
  have h := size_le (block_unique L a t) (ys := kernels (joinedList L G) (Joined G a b))
    (fun J hj => (kernels_mem _ _).mpr ((block_mem_iff L a b t J).mp hj).1)
  simpa [blockK,eq,countK] using h

theorem sum_const (l : List V) (m : Nat) :
    (l.map (fun _ => m)).sum = l.length * m := by
  induction l with
  | nil => simp
  | cons x l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem spare_colour (L : Listing V) (G : Graph V) (a b : V → Nat)
    (spare : ∀ x y c, G x y c → Terminal G y → c ≠ a y) :
    countK (joinedList L G) (Joined G a b) =
      2 ^ (sinks L G).items.length * countK L G := by
  have unchangedCut (T : Sink G → Prop) : Cut G a T = G := by
    funext x y c
    apply propext
    exact ⟨fun h => h.1,fun h => ⟨h,fun ⟨ht,_⟩ => spare x y c h ht⟩⟩
  rw [count_joined]
  simp only [unchangedCut,sum_const,subsets_length]

-- A walk ending at an original non-sink could never have entered a pair.
theorem stays_old {p u xs z q} (h : Run (Joined G a b) AnyTurn p u xs z q)
    {x : V} (e : z = old x) (hx : ¬ Terminal G x) :
    ∃ y ys, u = old y ∧ xs = ys.map old ∧ Run G AnyTurn p y ys x q ∧ ¬ Terminal G y := by
  induction h with
  | nil => exact ⟨x,[],e,rfl,.nil,hx⟩
  | step f ok _ ih =>
    obtain ⟨y,ys,eq,rfl,r,hy⟩ := ih e
    cases f with
    | keep g =>
      cases eq
      exact ⟨_,_,rfl,rfl,.step g ok r,fun ht => ht _ _ g⟩
    | out => contradiction
    | back s =>
      cases eq
      exact False.elim (hy s.property)

-- For proper colouring of cycles the two colours on each pair must differ.
theorem good_iff (G : Graph V) (a b : V → Nat) :
    Good (Joined G a b) PC ↔ Good G PC ∧ ∀ s : Sink G, a s.val ≠ b s.val := by
  constructor
  · intro h
    constructor
    · intro x y c xs q f r d
      have lift {p u us z k} (t : Run G AnyTurn p u us z k) :
          Run (Joined G a b) AnyTurn p (old u) (us.map old) (old z) k := by
        induction t with
        | nil => exact .nil
        | step g ok _ ih => exact .step (.keep g) ok ih
      exact h _ _ _ _ _ (.keep f) (lift r) ((old_simple (x::xs)).mpr d)
    · intro s
      exact h _ _ _ _ _ (.back s) (.step (.out s) trivial .nil) (by simp)
  · rintro ⟨hg,diff⟩ x y c xs q f r d
    cases f with
    | keep g =>
      obtain ⟨_,ys,e,rfl,t,_⟩ := stays_old r rfl (fun ht => ht _ _ g)
      cases e
      exact hg _ _ _ _ _ g t ((old_simple (_::ys)).mp d)
    | out s =>
      cases r with
      | step e _ t =>
        cases e with
        | back =>
          cases t with
          | nil => exact Ne.symm (diff s)
          | step => simp at d
    | back s =>
      obtain ⟨v,hv⟩ := s
      cases r with
      | step e _ t =>
        cases e with
        | keep g => exact False.elim (hv _ _ g)
        | out w =>
          cases t with
          | nil => exact diff w
          | step => simp at d
end Stretch.Pairs
