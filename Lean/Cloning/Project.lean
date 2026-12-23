import Cycles
namespace Stretch.Clone
variable {V W : Type} {G : Graph V} {f : W → V} {v : V} {R : Rule}

-- A clone graph is the full pullback along a map with one nontrivial fibre.
def splitGraph (G : Graph V) (f : W → V) : Graph W :=
  fun x y c => G (f x) (f y) c

structure Split (G : Graph V) (f : W → V) (v : V) : Prop where
  onto : ∀ t, ∃ x, f x = t
  single : ∀ x y, f x = f y → f x ≠ v → x = y
  noLoop : ∀ c, ¬ G v v c
  oneIn : ∀ x y c d, G x v c → G y v d → x = y

theorem mapped {p x xs z q} (r : Run (splitGraph G f) R p x xs z q) :
    Run G R p (f x) (xs.map f) (f z) q := by
  induction r with
  | nil => exact .nil
  | step e ok _ ih => exact .step e ok ih

theorem incoming {p x xs z q} (r : Run G R p x xs z q)
    {w} (hw : w ∈ xs ++ [z]) (ne : w ≠ x) : ∃ t ∈ xs, ∃ c, G t w c := by
  induction r with
  | nil => simp [ne] at hw
  | @step x y c _ _ _ _ e _ _ ih =>
    by_cases h : w = y
    · exact ⟨x,List.mem_cons_self,c,h.symm ▸ e⟩
    · obtain ⟨t,m,g⟩ := ih ((List.mem_cons.mp hw).resolve_left ne) h
      exact ⟨t,List.mem_cons_of_mem _ m,g⟩

-- Excluding the starting point, all images on a path (or one lap of
-- a simple cycle) are different. Two repeated arrivals need two uses
-- of the same predecessor, forbidden by simplicity of the sources.
theorem tail_unique (s : Split G f v) {p x y c xs z q}
    (e : splitGraph G f x y c) (r : Run (splitGraph G f) R p y xs z q)
    (ds : (x::xs).Nodup) (dt : (xs ++ [z]).Nodup) :
    ((xs ++ [z]).map f).Nodup := by
  induction xs generalizing x y c p with
  | nil => simp
  | cons a l ih =>
    cases r with
    | step e' ok more =>
      obtain ⟨nx,d⟩ := List.nodup_cons.mp ds
      obtain ⟨ny,d'⟩ := List.nodup_cons.mp dt
      refine List.nodup_cons.mpr ⟨?_,ih e' more d d'⟩
      intro mem
      obtain ⟨w,m,eq⟩ := List.mem_map.mp mem
      have ne : w ≠ a := fun h => ny (h ▸ m)
      have fv : f w = v := Classical.byContradiction fun n => ne (s.single _ _ eq n)
      obtain ⟨u,mu,b,g⟩ := incoming (Run.step e' ok more) (List.mem_cons_of_mem _ m) ne
      change G (f x) (f a) _ at e
      change G (f u) (f w) b at g
      rw [fv] at g
      rw [← eq,fv] at e
      have ux := s.oneIn _ _ _ _ g e
      have un : f u ≠ v := fun h => s.noLoop b (h ▸ g)
      exact nx ((s.single u x ux un) ▸ mu)

-- Starting at a later occurrence discards the initial colour constraint.
theorem restart {p x xs z q} (r : Run G R p x xs z q)
    (d : (xs ++ [z]).Nodup) {w} (m : w ∈ xs ++ [z]) (ne : w ≠ z) :
    Reach G R w z := by
  induction r with
  | nil => simp [ne] at m
  | @step x y c _ _ _ _ e _ tail ih =>
    rcases List.mem_cons.mp m with eq|mem
    · subst w
      exact ⟨_,_,.step e trivial tail,by simp,d⟩
    · exact ih (List.nodup_cons.mp d).2 mem ne

theorem project (s : Split G f v) {x z} (ne : f x ≠ f z)
    (h : Reach (splitGraph G f) R x z) : Reach G R (f x) (f z) := by
  obtain ⟨_,_,r,n,d⟩ := h
  cases r with
  | nil => contradiction
  | @step _ y c _ l _ _ e ok t =>
    have dt := tail_unique s e t (simple_end.mp d).1 (List.nodup_cons.mp d).2
    rw [List.map_append,List.map_singleton] at dt
    by_cases m : f x ∈ l.map f ++ [f z]
    · exact restart (mapped t) dt m ne
    · exact ⟨_,_,.step e ok (mapped t),by simp,List.nodup_cons.mpr ⟨m,dt⟩⟩

theorem good (s : Split G f v) (h : Good G R) : Good (splitGraph G f) R := by
  intro x y c xs q e r d
  have dt := tail_unique s e r d (simple_end.mpr
    ⟨(List.nodup_cons.mp d).2,(List.nodup_cons.mp d).1⟩)
  rw [List.map_append,List.map_singleton] at dt
  exact h _ _ _ _ _ e (mapped r) (List.nodup_cons.mpr
    ⟨(simple_end.mp dt).2,(simple_end.mp dt).1⟩)
end Stretch.Clone
