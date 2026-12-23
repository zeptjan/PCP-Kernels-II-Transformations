import Proper
namespace Stretch.Fibre
variable {V W : Type} {G : Graph V} {f : W → V} {v x z : V}

-- Discard a prefix without changing the final arc colour.
theorem later {p l q} (r : Run G AnyTurn p x l z q)
    (mem : v ∈ l) (b : Option Nat) :
    ∃ u, Run G AnyTurn b v u z q ∧ u.Sublist l := by
  induction r with
  | nil => simp at mem
  | step e _ t ih =>
    rcases List.mem_cons.mp mem with h|h
    · subst v
      exact ⟨_,.step e (by cases b <;> trivial) t,List.Sublist.refl _⟩
    · obtain ⟨_,k,s⟩ := ih h
      exact ⟨_,k,s.cons _⟩

theorem erase_returns {p l q} (r : Run G AnyTurn p x l z q) :
    ∃ u, Run G AnyTurn p x u z q ∧ u.Sublist l ∧ u.Nodup := by
  induction r with
  | nil => exact ⟨_,.nil,List.Sublist.refl _,.nil⟩
  | @step a y c p l z q e ok t ih =>
    obtain ⟨u,k,s,d⟩ := ih
    by_cases m : a ∈ u
    · obtain ⟨w,r',s'⟩ := later k m p
      exact ⟨_,r',(s'.trans s).cons _,d.sublist s'⟩
    · exact ⟨_,.step e ok k,s.cons₂ _,List.nodup_cons.mpr ⟨m,d⟩⟩

theorem final_arc {p l q} (r : Run G AnyTurn p x l z q) (n : l ≠ []) :
    ∃ w c, G w z c ∧ q = some c := by
  induction r with
  | nil => contradiction
  | @step a y c p l z q e ok t ih =>
    by_cases h : l = []
    · subst l
      cases t
      exact ⟨_,_,e,rfl⟩
    · exact ih h

-- At a noncopy vertex the projected cycle can be simplified with the
-- closing turn intact. At a copy the two palettes guarantee that turn.
theorem good_of_compatible (s : Split G f v) (h : Good G PC)
    (ok : Compatible G v) : Good (splitGraph G f) PC := by
  intro a b c l q e r d
  obtain ⟨miss,_⟩ := List.nodup_cons.mp d
  by_cases av : f a = v
  · have n : l ≠ [] := by
      rintro rfl
      cases r
      exact s.noLoop c (by simpa [splitGraph,av] using e)
    obtain ⟨w,i,g,rfl⟩ := final_arc r n
    exact ok (f w) (f b) i c (by simpa [splitGraph,av] using g)
      (by simpa [splitGraph,av] using e)
  · obtain ⟨u,t,sub,nd⟩ := erase_returns (mapped r)
    apply h (f a) (f b) c _ _ e t
    refine List.nodup_cons.mpr ⟨?_,nd⟩
    intro m
    obtain ⟨w,mem,eq⟩ := List.mem_map.mp (sub.subset m)
    exact miss (s.single a w eq.symm av ▸ mem)

theorem criterion (s : Split G f v) (two : Two f v) (st : Strong G)
    (h : Good G PC) : Good (splitGraph G f) PC ↔ Compatible G v :=
  ⟨forced_turns s two st,good_of_compatible s h⟩
end Stretch.Fibre
