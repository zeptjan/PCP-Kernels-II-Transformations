import Products
namespace Stretch.Multi
open Fibre Pairs
variable {V W : Type} {G : Graph V} {f : W → V} {S : V → Prop} {v : V}
def Clear (G : Graph V) (S : V → Prop) := ∀ v, S v → Compatible G v

-- A section using the spare copy avoids the first copy everywhere.
theorem forced_turns (s : Copies f S) (two : Two f v) (st : Strong G)
    (out : Good (splitGraph G f) PC) : Compatible G v := by
  obtain ⟨a,b,ha,hb,ne⟩ := two
  obtain ⟨g,fg,gb⟩ := sectionAt s b
  rw [hb] at gb
  intro x y c d i j
  have path : ∃ l q, Run G AnyTurn none y l x q ∧ (l ++ [x]).Nodup := by
    by_cases eq : y = x
    · subst y
      exact ⟨[],_,.nil,by simp⟩
    · obtain ⟨l,q,t,_,nd⟩ := st _ _ eq
      exact ⟨_,_,t,nd⟩
  obtain ⟨l,q,t,nd⟩ := path
  have e : splitGraph G f a (g y) d := by simpa [splitGraph,ha,fg] using j
  have rr := rotate_run t i (some d)
  have k := lift_run_to fg rr (by simp) ha
  apply out a (g y) d _ _ e k
  apply List.nodup_cons.mpr
  constructor
  · intro mem
    obtain ⟨w,_,gw⟩ := List.mem_map.mp mem
    have wv : w = v := (fg w).symm.trans ((congrArg f gw).trans ha)
    exact ne (gw.symm.trans (wv ▸ gb : g w = b))
  · exact List.pairwise_map.mpr (List.Pairwise.imp
      (fun n eq => n (by simpa only [fg] using congrArg f eq)) nd)

-- No detour through v is needed when the direct turn always works.
theorem direct {p x l z q} (ok : Clear G S)
    (r : Run G PC p x l z q) (m : Minimal G p x l z) (d : Allowed S l)
    (safe : S x → ∀ y c, G x y c → OK PC p c) : l.Nodup := by
  induction r with
  | nil => exact .nil
  | @step a y c p l z q e u t ih =>
    obtain ⟨h,dl⟩ := List.pairwise_cons.mp d
    apply List.nodup_cons.mpr
    constructor
    · intro mem
      obtain ⟨w,b,_,g,k,s⟩ := departure t mem
      exact m.block (.step g (safe (h _ mem rfl) _ _ g) k) s
    · apply ih (m.tail e u) dl
      intro sy w b g
      exact ok _ sy _ _ _ _ e g

theorem old_via {x z} (h : Reach G PC x z) : Via G S x z := by
  have ne : x ≠ z := fun e => irreflexive (e ▸ h : Reach G PC z z)
  obtain ⟨_,_,r,_,d⟩ := h
  exact ⟨ne,_,_,r,List.Pairwise.imp (fun n e => False.elim (n e)) d⟩

theorem direct_iff (ok : Clear G S) (x z : V) :
    Via G S x z ↔ Reach G PC x z := by
  refine ⟨?_,old_via⟩
  intro h
  obtain ⟨l,q,r,m,d,n⟩ := h.minimal
  exact ⟨_,_,r,n,simple_end.mpr ⟨direct ok r m d (by intros; trivial),Minimal.end_miss r m⟩⟩

theorem direct_kernel (ok : Clear G S) (K : V → Prop) :
    RK G S K ↔ Kernel G PC K := by
  constructor
  · intro h
    constructor
    · exact fun x y i j r => h.independent x y i j (old_via r)
    · intro x n
      obtain ⟨y,j,t⟩ := h.absorbs x n
      exact ⟨y,j,(direct_iff ok x y).mp t⟩
  · intro h
    constructor
    · exact fun x y i j r => h.independent x y i j ((direct_iff ok x y).mp r)
    · intro x n
      obtain ⟨y,j,t⟩ := h.absorbs x n
      exact ⟨y,j,old_via t⟩

-- At a noncopy vertex the projected cycle can be simplified with the
-- closing turn intact. At a copy the two palettes guarantee that turn.
theorem good_of_compatible (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c) (h : Good G PC)
    (ok : Clear G S) : Good (splitGraph G f) PC := by
  intro a b c l q e r d
  obtain ⟨miss,_⟩ := List.nodup_cons.mp d
  by_cases av : S (f a)
  · have n : l ≠ [] := by
      rintro rfl
      cases r
      exact noLoop (f a) c e
    obtain ⟨w,i,g,rfl⟩ := final_arc r n
    exact ok _ av (f w) (f b) i c g e
  · obtain ⟨u,t,sub,nd⟩ := erase_returns (mapped r)
    apply h (f a) (f b) c _ _ e t
    refine List.nodup_cons.mpr ⟨?_,nd⟩
    intro m
    obtain ⟨w,mem,eq⟩ := List.mem_map.mp (sub.subset m)
    exact av ((s.many _).mpr ⟨a,w,rfl,eq,fun h => miss (h.symm ▸ mem)⟩)


theorem criterion (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c)
    (st : Strong G) (h : Good G PC) :
    Good (splitGraph G f) PC ↔ Clear G S :=
  ⟨fun out v hv => forced_turns s ((s.many v).mp hv) st out,
    good_of_compatible s noLoop h⟩

theorem original_count (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c) (st : Strong G)
    (other : ∀ a : V, ∃ t, a ≠ t) (h : Good G PC) (ok : Clear G S)
    (L : Listing V) (M : Listing W) :
    countK M (splitGraph G f) = poly L (mult M f) (kernels L G) := by
  rw [count_multi s noLoop st other h L M]
  have eq : routes L G S = kernels L G := by
    unfold routes kernels
    apply List.filter_congr
    intro K _
    simp [direct_kernel ok]
  rw [eq]
end Stretch.Multi
