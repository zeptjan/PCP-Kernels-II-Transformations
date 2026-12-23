import Criterion

/- A clone graph is a full pullback. The set S is exactly the set of
   vertices with more than one representative. -/
namespace Stretch.Multi
open Fibre
variable {V W U : Type} {G : Graph V} {f : W → V} {g : U → V}
  {S : V → Prop} {v x z : V}

structure Copies (f : W → V) (S : V → Prop) : Prop where
  onto : ∀ t, ∃ a, f a = t
  many : ∀ t, S t ↔ Two f t

def Allowed (S : V → Prop) (l : List V) :=
  l.Pairwise fun a b => a = b → S a

def Via (G : Graph V) (S : V → Prop) (x z : V) :=
  x ≠ z ∧ ∃ l q, Run G PC none x l z q ∧ Allowed S (l ++ [z])

-- Other vertices may still repeat. Only v is controlled by this lemma.
def Once (v : V) (l : List V) := l.Pairwise fun a b => a = v → b ≠ v

theorem later_once {p q l a} (r : Run G PC p x l z q) (m : Minimal G p x l z)
    (b : Blocked G a v l z) : Once v l := by
  induction r with
  | nil => exact .nil
  | @step w y c p l z q e ok t ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih (m.tail e ok) b.tail⟩
    rintro _ mem rfl rfl
    obtain ⟨_,_,_,g,k,s⟩ := departure t mem
    have same := (Blocked.clash b.tail g k s).trans (Blocked.clash m.block g k s).symm
    subst a
    exact b (.step e ok t) (List.Sublist.refl _)

theorem spare_rep (two : Two f v) {l : List W} (d : Once v (l.map f)) :
    ∃ a, f a = v ∧ a ∉ l := by
  obtain ⟨a,b,ha,hb,ne⟩ := two
  by_cases m : a ∈ l
  · refine ⟨b,hb,?_⟩
    intro n
    induction l with
    | nil => contradiction
    | cons t ts ih =>
      obtain ⟨h,d'⟩ := List.pairwise_cons.mp d
      rcases List.mem_cons.mp m with rfl|u <;> rcases List.mem_cons.mp n with rfl|w
      · exact ne rfl
      · exact h _ (List.mem_map_of_mem w) ha hb
      · exact h _ (List.mem_map_of_mem u) hb ha
      · exact ih d' u w
  · exact ⟨a,ha,m⟩

theorem lift_back (s : Copies f S)
    {p l q} (r : Run G PC p x l z q) (m : Minimal G p x l z)
    (d : Allowed S l) {b : W} (hb : f b = z) :
    ∃ a ws, f a = x ∧ ws.map f = l ∧ Run (splitGraph G f) PC p a ws b q ∧ ws.Nodup := by
  induction r with
  | nil => exact ⟨b,[],hb,rfl,.nil,.nil⟩
  | @step t u c p l z q e ok rest ih =>
    obtain ⟨h,d'⟩ := List.pairwise_cons.mp d
    obtain ⟨y,ws,fy,fw,k,nd⟩ := ih (m.tail e ok) d' hb
    have rep : ∃ a, f a = t ∧ a ∉ ws := by
      by_cases tv : S t
      · apply spare_rep ((s.many t).mp tv)
        rw [fw]
        exact later_once rest (m.tail e ok) m.block
      · obtain ⟨a,fa⟩ := s.onto t
        refine ⟨a,fa,fun i => tv (h _ ?_ rfl)⟩
        rw [← fw]
        exact List.mem_map.mpr ⟨a,i,fa⟩
    obtain ⟨a,fa,na⟩ := rep
    exact ⟨a,a::ws,fa,by simp [fa,fw],.step (by simpa [splitGraph,fa,fy] using e)
      ok k,List.nodup_cons.mpr ⟨na,nd⟩⟩

theorem Via.minimal (h : Via G S x z) :
    ∃ l q, Run G PC none x l z q ∧ Minimal G none x l z ∧ Allowed S l ∧ l ≠ [] := by
  obtain ⟨ne,l,q,r,d⟩ := h
  obtain ⟨u,b,t,s,m⟩ := shorten r
  refine ⟨u,b,t,m,List.Pairwise.sublist (s.trans ?_) d,?_⟩
  · exact List.sublist_append_left _ _
  · rintro rfl
    cases t
    exact ne rfl

theorem project (s : Copies f S) {a b} (ne : f a ≠ f b)
    (r : Reach (splitGraph G f) PC a b) : Via G S (f a) (f b) := by
  obtain ⟨l,q,t,_,d⟩ := r
  refine ⟨ne,_,_,mapped t,?_⟩
  unfold Allowed
  rw [← List.map_singleton (f := f),← List.map_append,List.pairwise_map]
  apply List.Pairwise.imp _ d
  intro i j n eq
  exact (s.many _).mpr ⟨i,j,rfl,eq.symm,n⟩

theorem reach_iff (s : Copies f S) {a b} (ne : f a ≠ f b) :
    Reach (splitGraph G f) PC a b ↔ Via G S (f a) (f b) := by
  refine ⟨project s ne,?_⟩
  intro h
  obtain ⟨l,q,r,m,d,n⟩ := h.minimal
  have miss := Minimal.end_miss r m
  generalize ha : f a = x at r m ne h d n miss
  cases r with
  | nil => contradiction
  | @step _ y c _ l _ _ e ok rest =>
    obtain ⟨u,ws,fu,fw,k,nd⟩ := lift_back s rest (m.tail e ok)
      (List.pairwise_cons.mp d).2 (b := b) rfl
    have na : a ∉ ws := by
      intro i
      apply Blocked.miss m.block rest
      rw [← fw]
      exact List.mem_map.mpr ⟨a,i,ha⟩
    refine ⟨_,_,.step (y := u) (c := c) (by simpa [splitGraph,fu,ha] using e) ok k,
      List.cons_ne_nil _ _,simple_end.mpr ⟨List.nodup_cons.mpr ⟨na,nd⟩,?_⟩⟩
    intro i
    apply miss
    simpa only [List.map_cons,fw,ha] using List.mem_map_of_mem (f := f) i

theorem stable_reach (s : Copies f S) (t : Copies g S) {a b c d}
    (ne : f a ≠ f b) (ac : f a = g c) (bd : f b = g d) :
    Reach (splitGraph G f) PC a b ↔ Reach (splitGraph G g) PC c d := by
  rw [reach_iff s ne,reach_iff t (by rwa [← ac,← bd]),ac,bd]

open scoped Classical
theorem sectionAt (s : Copies f S) (x : W) :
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

theorem lift_simple (s : Copies f S) {x z : W} (ne : x ≠ z)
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

theorem round_trip (noLoop : ∀ x c, ¬ G x x c) (st : Strong G) (other : ∃ t, v ≠ t) :
    ∃ l q, Run G AnyTurn none v l v q ∧ l ≠ [] ∧ l.Nodup := by
  obtain ⟨t,ne⟩ := other
  obtain ⟨xs,_,r,_,_⟩ := st t v (Ne.symm ne)
  obtain ⟨u,_,c,e⟩ := incoming r (w := v) (by simp) ne
  have vu : v ≠ u := fun h => noLoop v c (h.symm ▸ e)
  obtain ⟨l,_,t',_,d⟩ := st v u vu
  exact ⟨_,_,rotate_run t' e none,by simp,d⟩

theorem between (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c)
    (st : Strong G) (other : ∀ x : V, ∃ t, x ≠ t) (h : Good G PC) {x z}
    (ne : x ≠ z) (eq : f x = f z) : Reach (splitGraph G f) PC x z := by
  obtain ⟨l,q,r,n,d⟩ := round_trip noLoop st (other (f x))
  have a := cycle_turns h r (.nil (x := f x)) d
  apply lift_simple s ne (xs := l) (q := q) _ n d (.inl eq)
  rwa [← eq]

theorem strong (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c)
    (st : Strong G) (other : ∀ x : V, ∃ t, x ≠ t) : Strong (splitGraph G f) := by
  intro x z ne
  by_cases eq : f x = f z
  · obtain ⟨l,q,r,n,d⟩ := round_trip noLoop st (other (f x))
    apply lift_simple s ne (xs := l) (q := q) _ n d (.inl eq)
    rwa [← eq]
  obtain ⟨l,q,r,n,d⟩ := st _ _ eq
  exact lift_simple s ne r n (simple_end.mp d).1 (.inr (simple_end.mp d).2)

structure RK (G : Graph V) (S K : V → Prop) : Prop where
  independent : ∀ x y, K x → K y → ¬ Via G S x y
  absorbs : ∀ x, ¬ K x → ∃ y, K y ∧ Via G S x y

theorem kernel_iff (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c) (st : Strong G) (other : ∀ a : V, ∃ t, a ≠ t)
    (h : Good G PC) (J : W → Prop) :
    Kernel (splitGraph G f) PC J ↔ RK G S (imageK f J) ∧ AtMostOne f J := by
  constructor
  · intro k
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro _ _ ⟨x,i,rfl⟩ ⟨y,j,rfl⟩ r
      have ne : f x ≠ f y := r.1
      exact k.independent x y i j ((reach_iff s ne).mpr r)
    · intro a na
      obtain ⟨x,rfl⟩ := s.onto a
      obtain ⟨y,j,r⟩ := k.absorbs x (fun i => na ⟨x,i,rfl⟩)
      exact ⟨f y,⟨y,j,rfl⟩,project s (fun e => na ⟨y,j,e.symm⟩) r⟩
    · intro x y i j eq
      exact Classical.byContradiction fun ne =>
        k.independent x y i j (between s noLoop st other h ne eq)
  · rintro ⟨k,o⟩
    constructor
    · intro x y i j r
      by_cases e : f x = f y
      · have := o x y i j e
        subst y
        exact irreflexive r
      · exact k.independent _ _ ⟨x,i,rfl⟩ ⟨y,j,rfl⟩ (project s e r)
    · intro x nx
      by_cases m : imageK f J (f x)
      · obtain ⟨y,j,eq⟩ := m
        exact ⟨y,j,between s noLoop st other h (fun e => nx (e.symm ▸ j)) eq.symm⟩
      · obtain ⟨_,⟨y,j,rfl⟩,r⟩ := k.absorbs (f x) m
        exact ⟨y,j,(reach_iff s (fun e => m ⟨y,j,e.symm⟩)).mpr r⟩

end Stretch.Multi
