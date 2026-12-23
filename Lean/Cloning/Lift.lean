import Project
namespace Stretch.Clone
open scoped Classical
variable {V W : Type} {G : Graph V} {f : W → V} {v : V} {R : Rule}

def Strong (G : Graph V) := ∀ x y, x ≠ y → Reach G AnyTurn x y

theorem sectionAt (s : Split G f v) (x : W) :
    ∃ g : V → W, (∀ a, f (g a) = a) ∧ g (f x) = x := by
  refine ⟨fun t => if t = f x then x else Classical.choose (s.onto t),?_,by simp⟩
  intro a
  dsimp only
  split
  · exact Eq.symm (by assumption)
  · exact Classical.choose_spec (s.onto a)

-- Choose representatives for the sources. The final target may be
-- another representative of the starting vertex.
theorem lift_run_to {g : V → W} (fg : ∀ a, f (g a) = a)
    {p x xs y q} (r : Run G R p x xs y q) (n : xs ≠ [])
    {z : W} (hz : f z = y) : Run (splitGraph G f) R p (g x) (xs.map g) z q := by
  induction r with
  | nil => contradiction
  | @step a b c _ l _ _ e ok t ih =>
    by_cases nl : l = []
    · subst l
      cases t
      exact .step (by simpa [splitGraph,fg,hz] using e) ok .nil
    · exact .step (by simpa [splitGraph,fg] using e) ok (ih nl hz)

theorem lift_simple (s : Split G f v) {x z : W} (ne : x ≠ z)
    {xs q} (r : Run G R none (f x) xs (f z) q)
    (n : xs ≠ []) (d : xs.Nodup) (endpt : f x = f z ∨ f z ∉ xs) :
    Reach (splitGraph G f) R x z := by
  obtain ⟨g,fg,sx⟩ := sectionAt s x
  have h := lift_run_to fg r n (z := z) rfl
  rw [sx] at h
  refine ⟨_,_,h,by simp [n],simple_end.mpr ⟨?_,?_⟩⟩
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun _ne e => _ne (by simpa only [fg] using congrArg f e)) d)
  · intro m
    obtain ⟨t,mt,eq⟩ := List.mem_map.mp m
    have ft : f z = t := eq ▸ fg t
    rcases endpt with same|miss
    · rw [← ft,← same,sx] at eq
      exact ne eq
    · exact miss (ft.symm ▸ mt)

theorem reach_iff (s : Split G f v) {x z} (ne : f x ≠ f z) :
    Reach (splitGraph G f) R x z ↔ Reach G R (f x) (f z) := by
  refine ⟨project s ne,?_⟩
  rintro ⟨xs,q,h,n,d⟩
  exact lift_simple s (fun e => ne (congrArg f e)) h n (simple_end.mp d).1
    (.inr (simple_end.mp d).2)

theorem splice {p x l y q z t k} (r : Run G AnyTurn p x l y q)
    (a : Run G AnyTurn none y t z k) (nt : t ≠ []) :
    Run G AnyTurn p x (l ++ t) z k := by
  induction r with
  | @nil p =>
    cases a with
    | nil => contradiction
    | step e _ rest => exact .step e (by cases p <;> trivial) rest
  | step e ok _ ih => exact .step e ok (ih a)

theorem swap_nd {xs ys : List V} (d : (xs ++ ys).Nodup) : (ys ++ xs).Nodup := by
  obtain ⟨a,b,h⟩ := List.nodup_append.mp d
  exact List.nodup_append.mpr ⟨b,a,fun _ m _ n => Ne.symm (h _ n _ m)⟩

-- Rotate the full simple cycle to check each transition as a closing turn.
theorem cycle_turns (h : Good G PC) {p x l z q}
    (r : Run G AnyTurn p x l z q) {ys}
    (back : Run G AnyTurn none z ys x p) (d : (ys ++ l).Nodup) :
    Run G PC p x l z q := by
  induction r generalizing ys with
  | nil => exact .nil
  | @step x y c p l z q e _ t ih =>
    refine .step e ?_ (ih (rotate_run back e none) (by simpa using d))
    by_cases empty : ys = []
    · subst ys
      cases back
      trivial
    · exact h x y c _ _ e (splice t back empty) (swap_nd d)

theorem round_trip (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t) :
    ∃ l q, Run G AnyTurn none v l v q ∧ l ≠ [] ∧ l.Nodup := by
  obtain ⟨t,ne⟩ := other
  obtain ⟨xs,_,r,_,_⟩ := st t v (Ne.symm ne)
  obtain ⟨u,_,c,e⟩ := incoming r (w := v) (by simp) ne
  have vu : v ≠ u := fun h => s.noLoop c (h.symm ▸ e)
  obtain ⟨l,_,t',_,d⟩ := st v u vu
  exact ⟨_,_,rotate_run t' e none,by simp,d⟩

theorem same_fibre (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) {x z} (ne : x ≠ z) (eq : f x = f z) :
    Reach (splitGraph G f) PC x z := by
  have hx : f x = v := Classical.byContradiction fun n => ne (s.single _ _ eq n)
  obtain ⟨l,q,r,n,d⟩ := round_trip s st other
  have a := cycle_turns h r (.nil (x := v)) d
  apply lift_simple s ne (xs := l) (q := q) _ n d (.inl eq)
  rwa [← eq,hx]

theorem strong (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t) :
    Strong (splitGraph G f) := by
  intro x z ne
  by_cases eq : f x = f z
  · have hx : f x = v := Classical.byContradiction fun n => ne (s.single _ _ eq n)
    obtain ⟨l,q,r,n,d⟩ := round_trip s st other
    apply lift_simple s ne (xs := l) (q := q) _ n d (.inl eq)
    rwa [← eq,hx]
  · exact (reach_iff s eq).mpr (st _ _ eq)
end Stretch.Clone
