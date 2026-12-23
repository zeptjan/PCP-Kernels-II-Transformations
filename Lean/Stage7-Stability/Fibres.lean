import Cycles
import Counting
-- Adapted from Stage 7 Project, Lift and CloneCount. No neighbour bound.
namespace Stretch.Fibre
variable {V W : Type} {G : Graph V} {f : W → V} {v : V} {R : Rule}

-- A clone graph is the full pullback along a map with one nontrivial fibre.
def splitGraph (G : Graph V) (f : W → V) : Graph W :=
  fun x y c => G (f x) (f y) c

structure Split (G : Graph V) (f : W → V) (v : V) : Prop where
  onto : ∀ t, ∃ x, f x = t
  single : ∀ x y, f x = f y → f x ≠ v → x = y
  noLoop : ∀ c, ¬ G v v c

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


open scoped Classical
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

open Pairs
noncomputable section
def imageK (f : W → V) (J : W → Prop) (t : V) := ∃ x, J x ∧ f x = t

def AtMostOne (f : W → V) (J : W → Prop) :=
  ∀ x y, J x → J y → f x = f y → x = y

theorem irreflexive {x : V} : ¬ Reach G PC x x := by
  rintro ⟨xs,_,r,ne,d⟩
  have m := (simple_end.mp d).2
  cases r with
  | nil => contradiction
  | step => exact m List.mem_cons_self

def pick (f : W → V) (v : V) (K : V → Prop) (w x : W) :=
  K (f x) ∧ (f x = v → x = w)

def copies (M : Listing W) (f : W → V) (v : V) :=
  M.items.filter fun x => decide (f x = v)

theorem copies_mem (M : Listing W) (x : W) :
    x ∈ copies M f v ↔ f x = v := by simp [copies,M.full]

-- Each original subset gives one choice, or one choice per copy.
def choices (M : Listing W) (f : W → V) (v : V) (K : V → Prop) :=
  if K v then (copies M f v).map (pick f v K) else [fun x => K (f x)]

theorem choices_iff (s : Split G f v) (M : Listing W) (K : V → Prop) (J : W → Prop) :
    J ∈ choices M f v K ↔ imageK f J = K ∧ AtMostOne f J := by
  unfold choices
  split
  next kv =>
    rw [List.mem_map]
    constructor
    · rintro ⟨w,m,rfl⟩
      have fw := (copies_mem M w).mp m
      constructor
      · funext t
        apply propext
        constructor
        · rintro ⟨x,i,rfl⟩
          exact i.1
        · intro kt
          by_cases e : t = v
          · exact ⟨w,⟨fw.symm ▸ kv,fun _ => rfl⟩,fw.trans e.symm⟩
          · obtain ⟨x,rfl⟩ := s.onto t
            exact ⟨x,⟨kt,fun eq => False.elim (e eq)⟩,rfl⟩
      · intro x y i j e
        by_cases eq : f x = v
        · exact (i.2 eq).trans (j.2 (e.symm.trans eq)).symm
        · exact s.single x y e eq
    · rintro ⟨rfl,o⟩
      obtain ⟨w,j,fw⟩ := kv
      refine ⟨w,(copies_mem M w).mpr fw,?_⟩
      funext x
      apply propext
      constructor
      · rintro ⟨⟨y,i,e⟩,cond⟩
        by_cases eq : f x = v
        · exact (cond eq).symm ▸ j
        · exact (s.single x y e.symm eq).symm ▸ i
      · intro i
        exact ⟨⟨x,i,rfl⟩,fun eq => o x w i j (eq.trans fw.symm)⟩
  next nk =>
    rw [List.mem_singleton]
    constructor
    · rintro rfl
      constructor
      · funext t
        obtain ⟨x,rfl⟩ := s.onto t
        exact propext ⟨fun ⟨_,i,e⟩ => e ▸ i,fun i => ⟨x,i,rfl⟩⟩
      · exact fun x y i _ e => s.single x y e (fun eq => nk (eq ▸ i))
    · rintro ⟨rfl,_⟩
      funext x
      apply propext
      refine ⟨fun j => ⟨x,j,rfl⟩,?_⟩
      rintro ⟨y,i,e⟩
      exact (s.single x y e.symm (fun eq => nk ⟨y,i,e.trans eq⟩)).symm ▸ i

theorem choices_unique (M : Listing W) (K : V → Prop) :
    (choices M f v K).Nodup := by
  unfold choices
  split
  next kv =>
    apply map_unique (M.unique.sublist List.filter_sublist)
    intro x mx y _ eq
    have fx : f x = v := (copies_mem M _).mp mx
    have hx : pick f v K x x := ⟨fx.symm ▸ kv,fun _ => rfl⟩
    rw [eq] at hx
    exact hx.2 fx
  next => simp

theorem all_unique (s : Split G f v) (M : Listing W)
    {ks : List (V → Prop)} (d : ks.Nodup) :
    (ks.flatMap (choices M f v)).Nodup := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨n,d'⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨choices_unique M k,ih d',?_⟩
    intro j mj u mu
    rintro rfl
    obtain ⟨t,mt,m⟩ := List.mem_flatMap.mp mu
    have eq := ((choices_iff s M k j).mp mj).1.symm.trans ((choices_iff s M t j).mp m).1
    exact n (eq.symm ▸ mt)

def omitting (ks : List (V → Prop)) (v : V) := (ks.filter fun k => decide (¬ k v)).length
def contain (ks : List (V → Prop)) (v : V) := (ks.filter fun k => decide (k v)).length

theorem total (ks : List (V → Prop)) (M : Listing W) :
    (ks.flatMap (choices M f v)).length =
      omitting ks v + (copies M f v).length * contain ks v := by
  induction ks with
  | nil => simp [omitting,contain]
  | cons k ks ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    by_cases h : k v <;>
      simp [choices,omitting,contain,List.filter,h,Nat.mul_add] <;> omega

end
end Stretch.Fibre
