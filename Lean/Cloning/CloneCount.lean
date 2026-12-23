import Lift
import Counting

namespace Stretch.Clone
open Pairs
open scoped Classical
noncomputable section
variable {V W : Type} {G : Graph V} {f : W → V} {v : V}

def imageK (f : W → V) (J : W → Prop) (t : V) := ∃ x, J x ∧ f x = t

def AtMostOne (f : W → V) (J : W → Prop) :=
  ∀ x y, J x → J y → f x = f y → x = y

theorem irreflexive {x : V} : ¬ Reach G PC x x := by
  rintro ⟨xs,_,r,ne,d⟩
  have m := (simple_end.mp d).2
  cases r with
  | nil => contradiction
  | step => exact m List.mem_cons_self

theorem kernel_iff (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) (J : W → Prop) :
    Kernel (splitGraph G f) PC J ↔ Kernel G PC (imageK f J) ∧ AtMostOne f J := by
  constructor
  · intro k
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro _ _ ⟨x,i,rfl⟩ ⟨y,j,rfl⟩ r
      have ne : f x ≠ f y := fun e => irreflexive (e ▸ r : Reach G PC (f y) (f y))
      exact k.independent x y i j ((reach_iff s ne).mpr r)
    · intro a na
      obtain ⟨x,rfl⟩ := s.onto a
      obtain ⟨y,j,r⟩ := k.absorbs x (fun i => na ⟨x,i,rfl⟩)
      exact ⟨f y,⟨y,j,rfl⟩,project s (fun e => na ⟨y,j,e.symm⟩) r⟩
    · intro x y i j eq
      exact Classical.byContradiction fun ne =>
        k.independent x y i j (same_fibre s st other h ne eq)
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
        exact ⟨y,j,same_fibre s st other h (fun e => nx (e.symm ▸ j)) eq.symm⟩
      · obtain ⟨_,⟨y,j,rfl⟩,r⟩ := k.absorbs (f x) m
        exact ⟨y,j,(reach_iff s (fun e => m ⟨y,j,e.symm⟩)).mpr r⟩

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

theorem count_clones (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) (L : Listing V) (M : Listing W) :
    countK M (splitGraph G f) =
      omitting (kernels L G) v + (copies M f v).length * contain (kernels L G) v := by
  rw [← total]
  apply size_eq (kernels_unique _ _) (all_unique s M (kernels_unique L G))
  intro J
  rw [kernels_mem,kernel_iff s st other h,List.mem_flatMap]
  constructor
  · rintro ⟨k,o⟩
    exact ⟨_,(kernels_mem L _).mpr k,(choices_iff s M _ _).mpr ⟨rfl,o⟩⟩
  · rintro ⟨K,m,j⟩
    obtain ⟨rfl,o⟩ := (choices_iff s M K J).mp j
    exact ⟨(kernels_mem L _).mp m,o⟩
-- Direct form of the implication that the submitted example disputed.
theorem still_none (s : Split G f v) (st : Strong G) (other : ∃ t, v ≠ t)
    (h : Good G PC) (empty : ¬ ∃ K, Kernel G PC K) :
    ¬ ∃ J, Kernel (splitGraph G f) PC J := by
  rintro ⟨J,j⟩
  exact empty ⟨imageK f J,((kernel_iff s st other h J).mp j).1⟩

theorem circuit_projects (s : Split G f v) (x : W) (n : Nat)
    (h : Circuit (splitGraph G f) x n) : Circuit G (f x) n := by
  obtain ⟨xs,q,r,d,rfl,pos⟩ := h
  refine ⟨_,_,mapped r,?_,List.length_map f, pos⟩
  cases r with
  | nil => simp
  | step e _ t =>
    have dt := tail_unique s e t d (simple_end.mpr
      ⟨(List.nodup_cons.mp d).2,(List.nodup_cons.mp d).1⟩)
    rw [List.map_append,List.map_singleton] at dt
    exact List.nodup_cons.mpr ⟨(simple_end.mp dt).2,(simple_end.mp dt).1⟩
end
end Stretch.Clone
