import Formula
namespace Stretch.Fibre
open Pairs
variable {V W : Type} {G : Graph V} {f : W → V} {v : V}

-- Every possible turn through v is allowed.
def Compatible (G : Graph V) (v : V) :=
  ∀ x y c d, G x v c → G v y d → c ≠ d

-- A section using the spare copy avoids the first copy everywhere.
theorem forced_turns (s : Split G f v) (two : Two f v) (st : Strong G)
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
theorem direct {p x l z q} (ok : Compatible G v)
    (r : Run G PC p x l z q) (m : Minimal G p x l z) (d : Loose v l)
    (safe : x = v → ∀ y c, G x y c → OK PC p c) : l.Nodup := by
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
      rintro rfl w b g
      exact ok _ _ _ _ e g

theorem direct_iff (ok : Compatible G v) (x z : V) :
    Route G v x z ↔ Reach G PC x z := by
  refine ⟨?_,old_route⟩
  intro h
  obtain ⟨l,q,r,m,d,n⟩ := h.minimal
  exact ⟨_,_,r,n,simple_end.mpr ⟨direct ok r m d (by intros; trivial),Minimal.end_miss r m⟩⟩

theorem direct_kernel (ok : Compatible G v) (K : V → Prop) :
    RouteKernel G v K ↔ Kernel G PC K := by
  constructor
  · intro h
    constructor
    · exact fun x y i j r => h.independent x y i j (old_route r)
    · intro x n
      obtain ⟨y,j,t⟩ := h.absorbs x n
      exact ⟨y,j,(direct_iff ok x y).mp t⟩
  · intro h
    constructor
    · exact fun x y i j r => h.independent x y i j ((direct_iff ok x y).mp r)
    · intro x n
      obtain ⟨y,j,t⟩ := h.absorbs x n
      exact ⟨y,j,old_route t⟩

-- Checking proper cycles in *one* clone graph (e.g. two copies)
-- is sufficient for the original count rule for all multiplicities >= 2.
theorem compatible_count (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) (ok : Compatible G v) (L : Listing V) (M : Listing W)
    (n : 2 ≤ (copies M f v).length) :
    countK M (splitGraph G f) =
      omitting (kernels L G) v + (copies M f v).length * contain (kernels L G) v := by
  rw [count_general s st other h L M n]
  congr 1
  apply size_eq ((stable_unique L G v).sublist List.filter_sublist)
    ((kernels_unique L G).sublist List.filter_sublist)
  intro K
  simp [stable_mem,kernels_mem,direct_kernel ok]

theorem proper_count (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) (out : Good (splitGraph G f) PC) (L : Listing V) (M : Listing W)
    (n : 2 ≤ (copies M f v).length) :
    countK M (splitGraph G f) =
      omitting (kernels L G) v + (copies M f v).length * contain (kernels L G) v :=
  compatible_count s st other h (forced_turns s (two_of_length M n) st out) L M n

theorem proper_still_none (s : Split G f v) (two : Two f v) (st : Strong G)
    (other : ∃ t, v ≠ t) (h : Good G PC) (out : Good (splitGraph G f) PC)
    (empty : ¬ ∃ K, Kernel G PC K) : ¬ ∃ J, Kernel (splitGraph G f) PC J := by
  rintro ⟨J,k⟩
  exact empty ⟨_,(direct_kernel (forced_turns s two st out) _).mp
    ((kernel_iff s two st other h J).mp k).1⟩
end Stretch.Fibre
