import Shorten
namespace Stretch.Fibre
variable {V W : Type} {G : Graph V} {f : W → V} {v x z : V}

def Two (f : W → V) (v : V) := ∃ a b, f a = v ∧ f b = v ∧ a ≠ b

theorem spare (two : Two f v) {l : List W} (d : (l.map f).Nodup) :
    ∃ a, f a = v ∧ a ∉ l := by
  obtain ⟨a,b,ha,hb,ne⟩ := two
  by_cases m : a ∈ l
  · refine ⟨b,hb,?_⟩
    intro n
    induction l with
    | nil => contradiction
    | cons t ts ih =>
      obtain ⟨h,d'⟩ := List.nodup_cons.mp d
      rcases List.mem_cons.mp m with rfl|u <;> rcases List.mem_cons.mp n with rfl|w
      · exact ne rfl
      · exact h (List.mem_map.mpr ⟨_,w,hb.trans ha.symm⟩)
      · exact h (List.mem_map.mpr ⟨_,u,ha.trans hb.symm⟩)
      · exact ih d' u w
  · exact ⟨a,ha,m⟩

-- Lift backwards, reserving a different representative for the first visit.
theorem lift_min (s : Split G f v) (two : Two f v)
    {p l q} (r : Run G PC p x l z q) (m : Minimal G p x l z)
    (d : Loose v l) {b : W} (hb : f b = z) :
    ∃ a ws, f a = x ∧ ws.map f = l ∧ Run (splitGraph G f) PC p a ws b q ∧ ws.Nodup := by
  induction r with
  | nil => exact ⟨b,[],hb,rfl,.nil,.nil⟩
  | @step t u c p l z q e ok rest ih =>
    obtain ⟨h,d'⟩ := List.pairwise_cons.mp d
    obtain ⟨y,ws,fy,fw,k,nd⟩ := ih (m.tail e ok) d' hb
    have rep : ∃ a, f a = t ∧ a ∉ ws := by
      by_cases tv : t = v
      · subst t
        apply spare two
        rw [fw]
        exact after_first rest (m.tail e ok) d' m.block
      · obtain ⟨a,fa⟩ := s.onto t
        refine ⟨a,fa,fun i => tv (h _ ?_ rfl)⟩
        rw [← fw]
        exact List.mem_map.mpr ⟨a,i,fa⟩
    obtain ⟨a,fa,na⟩ := rep
    exact ⟨a,a::ws,fa,by simp [fa,fw],.step (by simpa [splitGraph,fa,fy] using e)
      ok k,List.nodup_cons.mpr ⟨na,nd⟩⟩

theorem Route.minimal (h : Route G v x z) :
    ∃ l q, Run G PC none x l z q ∧ Minimal G none x l z ∧ Loose v l ∧ l ≠ [] := by
  obtain ⟨ne,l,q,r,d⟩ := h
  obtain ⟨u,b,t,s,m⟩ := shorten r
  refine ⟨u,b,t,m,List.Pairwise.sublist (s.trans ?_) d,?_⟩
  · exact List.sublist_append_left _ _
  · rintro rfl
    cases t
    exact ne rfl

theorem project_route (s : Split G f v) {a b} (ne : f a ≠ f b)
    (r : Reach (splitGraph G f) PC a b) : Route G v (f a) (f b) := by
  obtain ⟨l,q,t,_,d⟩ := r
  refine ⟨ne,_,_,mapped t,?_⟩
  unfold Loose
  rw [← List.map_singleton (f := f),← List.map_append,List.pairwise_map]
  exact List.Pairwise.imp (fun n eq => Classical.byContradiction fun h =>
    n (s.single _ _ eq h)) d

theorem reach_iff (s : Split G f v) (two : Two f v) {a b} (ne : f a ≠ f b) :
    Reach (splitGraph G f) PC a b ↔ Route G v (f a) (f b) := by
  refine ⟨project_route s ne,?_⟩
  intro h
  obtain ⟨l,q,r,m,d,n⟩ := h.minimal
  have miss := Minimal.end_miss r m
  by_cases av : f a = v
  · subst v
    exact lift_simple s (fun e => ne (congrArg f e)) r n
      (Minimal.start_simple r m d) (.inr miss)
  obtain ⟨t,ws,ft,fw,k,nd⟩ := lift_min s two r m d (b := b) rfl
  have eq := s.single a t ft.symm av
  subst t
  refine ⟨_,_,k,fun e => n (fw.symm.trans (by rw [e]; rfl)),simple_end.mpr ⟨nd,?_⟩⟩
  intro mem
  apply miss
  rw [← fw]
  exact List.mem_map_of_mem mem

-- Stop at the first visit to v. All earlier vertices are distinct.
theorem first_visit {p l q} (r : Run G PC p x l z q) (d : Loose v l) (i : v ∈ l) :
    ∃ u b, Run G PC p x u v b ∧ u.Sublist l ∧ u.Nodup ∧ v ∉ u := by
  induction r with
  | nil => simp at i
  | @step a y c p l z q e ok _ ih =>
    by_cases h : a = v
    · subst a
      exact ⟨[],_,.nil,List.nil_sublist _,.nil,by simp⟩
    obtain ⟨j,d'⟩ := List.pairwise_cons.mp d
    obtain ⟨u,b,t,s,nd,miss⟩ := ih d' ((List.mem_cons.mp i).resolve_left (Ne.symm h))
    exact ⟨_,_,.step e ok t,s.cons₂ _,List.nodup_cons.mpr
      ⟨fun m => h (j _ (s.subset m) rfl),nd⟩,fun m =>
      miss ((List.mem_cons.mp m).resolve_left (Ne.symm h))⟩

theorem Route.old_or_hits (h : Route G v x z) :
    Reach G PC x z ∨ Reach G PC x v := by
  obtain ⟨l,q,r,m,d,n⟩ := h.minimal
  by_cases nd : l.Nodup
  · exact .inl ⟨_,_,r,n,simple_end.mpr ⟨nd,Minimal.end_miss r m⟩⟩
  have i : v ∈ l := Classical.byContradiction fun no => nd (d.nodup no)
  obtain ⟨u,b,t,_,du,j⟩ := first_visit r d i
  refine .inr ⟨_,_,t,?_,simple_end.mpr ⟨du,j⟩⟩
  rintro rfl
  cases t
  exact nd (Minimal.start_simple r m d)

theorem old_route (h : Reach G PC x z) : Route G v x z := by
  have ne : x ≠ z := fun e => irreflexive (e ▸ h : Reach G PC z z)
  obtain ⟨_,_,r,_,d⟩ := h
  exact ⟨ne,_,_,r,List.Pairwise.imp (fun n e => False.elim (n e)) d⟩

structure RouteKernel (G : Graph V) (v : V) (K : V → Prop) : Prop where
  independent : ∀ x y, K x → K y → ¬ Route G v x y
  absorbs : ∀ x, ¬ K x → ∃ y, K y ∧ Route G v x y

theorem containing_iff {K : V → Prop} (kv : K v) :
    RouteKernel G v K ↔ Kernel G PC K := by
  constructor
  · intro k
    constructor
    · exact fun a b i j r => k.independent a b i j (old_route r)
    · intro a n
      obtain ⟨b,j,r⟩ := k.absorbs a n
      rcases r.old_or_hits with t|t
      · exact ⟨b,j,t⟩
      · exact ⟨v,kv,t⟩
  · intro k
    constructor
    · intro a b i j r
      rcases r.old_or_hits with t|t
      · exact k.independent a b i j t
      · exact k.independent a v i kv t
    · intro a n
      obtain ⟨b,j,r⟩ := k.absorbs a n
      exact ⟨b,j,old_route r⟩
end Stretch.Fibre
