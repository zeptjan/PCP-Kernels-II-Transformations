import Girth
namespace Stretch.Six
open J E V
variable {X : Type} {G : Graph X}

-- Orientations are forgotten. Lengths 1 and 2 are excluded in the simple
-- undirected convention, since traversing one edge and back is not a cycle.
def symGraph (G : Graph X) : Graph X := fun x y _ => Adj G x y
def undirectedGirth (G : Graph X) (h : Nat) :=
  3 ≤ h ∧ (∃ x, Circuit (symGraph G) x h) ∧
  ∀ x n, 3 ≤ n → Circuit (symGraph G) x n → h ≤ n

theorem symmetricRun {x y l p q} (r : Run G AnyTurn p x l y q) :
    Run (symGraph G) AnyTurn p x l y q := by
  induction r with
  | nil => exact .nil
  | step e ok _ ih => exact .step (.inl ⟨_,e⟩) ok ih

theorem lastIn {x y l p q} (r : Run (symGraph G) AnyTurn p x l y q)
    (ne : l ≠ []) : ∃ z ∈ l, Adj G y z := by
  induction r with
  | nil => contradiction
  | @step a b col pc l z o edge _ rest ih =>
    by_cases empty : l = []
    · subst l; cases rest; exact ⟨a,List.mem_cons_self,Or.symm edge⟩
    obtain ⟨v,mv,av⟩ := ih empty
    exact ⟨_,List.mem_cons_of_mem _ mv,av⟩

theorem atStart {x l p q} (r : Run (symGraph G) AnyTurn p x l x q)
    (len : 3 ≤ l.length) (nd : l.Nodup) :
    ∃ y ∈ l, ∃ z ∈ l, y ≠ z ∧ Adj G x y ∧ Adj G x z := by
  cases r with
  | nil => simp at len
  | @step _ b' _ _ _ _ _ edge _ rest =>
    cases rest with
    | nil => simp at len
    | @step _ c' _ _ tail _ _ _ _ rr =>
      have ne : tail ≠ [] := by intro e; subst tail; simp at len
      obtain ⟨z,mz,az⟩ := lastIn rr ne
      have neq : b' ≠ z := by rintro rfl; exact (List.nodup_cons.mp
        (List.nodup_cons.mp nd).2).1 mz
      exact ⟨b',by simp,z,by simp [mz],neq,edge,az⟩

theorem cycleCore {x l p q} (r : Run (symGraph G) AnyTurn p x l x q)
    (len : 3 ≤ l.length) (nd : l.Nodup) : Core G l := by
  refine ⟨by intro e; subst l; simp at len,?_⟩
  intro v mv
  obtain ⟨a,b,eq⟩ := List.append_of_mem mv
  -- Rotate one step at a time until v is at the start.
  generalize he : v :: b = tail at eq
  subst l
  induction a generalizing x p q tail b with
  | nil =>
    subst tail
    cases r with
    | step edge ok rest =>
      exact atStart (.step edge ok rest) len nd
  | cons s a ih =>
    cases r with
    | step edge ok rest =>
      have rot := rotate_run rest edge none
      have nd' := Fibre.swap_nd (xs := [_]) (ys := a ++ tail) nd
      change Run _ _ _ _ ((a ++ tail) ++ [s]) _ _ at rot
      rw [List.append_assoc] at rot nd'
      have k : (v :: (b ++ [s])) = tail ++ [s] := by rw [← he]; rfl
      have sz : 3 ≤ (a ++ (tail ++ [s])).length := by simp at len ⊢; omega
      obtain ⟨y,my,z,mz,ne,ay,az⟩ := ih _ _ k rot sz nd' (by simp [← he])
      exact ⟨y,by simp at my ⊢; grind, z,by simp at mz ⊢; grind,ne,ay,az⟩

theorem exactGirth (h) (hl : 4 ≤ h) : undirectedGirth (Arc6 (family h hl)) h := by
  refine ⟨by omega,?_,?_⟩
  · obtain ⟨xs,q,run,nd,l,lt⟩ := hasCycle h hl
    exact ⟨_,xs,q,symmetricRun run,nd,l,lt⟩
  · rintro x n n3 ⟨xs,q,run,nd,rfl,_⟩
    exact girthBound h hl xs (cycleCore run n3 nd)
end Stretch.Six
