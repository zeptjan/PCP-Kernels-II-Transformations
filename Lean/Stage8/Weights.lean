import Blocks
import Products
namespace Stretch.Blocks
open Pairs Multi Fibre
open scoped Classical
noncomputable section
variable {V W : Type} {R : Rel V} {T : Rel W} {f : W → V} {K : V → Prop}
  {J : W → Prop} {A : Type}

-- Cartesian products enumerated as functions, with a fixed default off the list.
def put (x : V) (a : A) (p : V → A) := fun i => if i = x then a else p i

def grid (d : A) (F : V → List A) : List V → List (V → A)
  | [] => [fun _ => d]
  | x::l => (F x).flatMap fun a => (grid d F l).map (put x a)

theorem grid_off {d : A} {F : V → List A} {l : List V} {p : V → A}
    (m : p ∈ grid d F l) {i} (n : i ∉ l) : p i = d := by
  induction l generalizing p with
  | nil =>
    simp [grid] at m
    rw [m]
  | cons x l ih =>
    obtain ⟨a,_,j⟩ := List.mem_flatMap.mp m
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp j
    simp only [List.mem_cons,not_or] at n
    simp [put,n.1,ih h n.2]

theorem grid_mem {d : A} {F : V → List A} {l : List V} {p : V → A} (nd : l.Nodup) :
    p ∈ grid d F l ↔ ∀ i, (i ∈ l → p i ∈ F i) ∧ (i ∉ l → p i = d) := by
  induction l generalizing p with
  | nil => simp [grid,funext_iff]
  | cons x l ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp nd
    simp only [grid,List.mem_flatMap,List.mem_map]
    constructor
    · rintro ⟨a,ma,q,mq,rfl⟩ i
      by_cases e : i = x
      · simp [put,e,ma]
      · simpa [put,e] using (ih h).mp mq i
    · intro m
      refine ⟨p x,(m x).1 List.mem_cons_self,put x d p,(ih h).mpr ?_,?_⟩
      · intro i
        by_cases e : i = x
        · simp [put,e,n]
        · simpa [put,e] using m i
      · funext i
        by_cases e : i = x <;> simp [put,e]

theorem grid_unique {d : A} {F : V → List A} {l : List V} (nd : l.Nodup)
    (u : ∀ i, (F i).Nodup) : (grid d F l).Nodup := by
  induction l with
  | nil => simp [grid]
  | cons x l ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp nd
    rw [grid]
    apply flat_unique (u x)
    · intro a _
      apply map_unique (ih h)
      intro p mp q mq e
      funext i
      by_cases ix : i = x
      · subst i
        rw [grid_off mp n,grid_off mq n]
      · simpa [put,ix] using congrFun e i
    · intro a _ b _ t ma mb
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp ma
      obtain ⟨q,_,e⟩ := List.mem_map.mp mb
      simpa [put] using congrFun e.symm x

def options (M : Listing W) (T : Rel W) (f : W → V) (i : V) :=
  (subsets M.items).filter fun P => decide (Local T f i P)

def multiplicity (M : Listing W) (T : Rel W) (f : W → V) (i : V) :=
  (options M T f i).length

def menu (M : Listing W) (T : Rel W) (f : W → V) (K : V → Prop) (i : V) :=
  if K i then options M T f i else [fun _ => False]

theorem option_mem (M : Listing W) {P : W → Prop} {i} :
    P ∈ options M T f i ↔ Local T f i P := by
  simp [options,subsets_mem,M.full]

theorem menu_unique (M : Listing W) (i : V) : (menu M T f K i).Nodup := by
  unfold menu
  split
  · exact (subsets_unique M.unique).sublist List.filter_sublist
  · simp

theorem grid_len (M : Listing W) (l : List V) :
    (grid (fun _ => False) (menu M T f K) l).length =
      weight (multiplicity M T f) K l := by
  induction l with
  | nil => simp [grid,weight]
  | cons x l ih =>
    simp only [grid,List.length_flatMap,List.length_map,ih]
    change ((menu M T f K x).map (Function.const (W → Prop)
      (weight (multiplicity M T f) K l))).sum = _
    rw [List.map_const,List.sum_replicate_nat]
    by_cases k : K x <;> simp [weight,menu,k,multiplicity]

def assemble (f : W → V) (p : V → W → Prop) (x : W) := p (f x) x

def selections (L : Listing V) (M : Listing W) (T : Rel W) (f : W → V) (K : V → Prop) :=
  (grid (fun _ => False) (menu M T f K) L.items).map (assemble f)

theorem full_grid (L : Listing V) (M : Listing W) {p} :
    p ∈ grid (fun _ => False) (menu M T f K) L.items ↔ ∀ i, p i ∈ menu M T f K i := by
  simp [grid_mem L.unique,L.full]

theorem row_eq (M : Listing W) {p} (e : ∀ i, p i ∈ menu M T f K i) :
    slice f (assemble f p) = p := by
  funext i x
  apply propext
  constructor
  · rintro ⟨h,rfl⟩
    exact h
  · intro m
    have a := e i
    unfold menu at a
    have fx : f x = i := by
      split at a
      · exact ((option_mem M).mp a).inside x m
      · rw [List.mem_singleton] at a
        rw [a] at m
        contradiction
    exact ⟨by simpa [assemble,fx] using m,fx⟩

theorem sel_unique (L : Listing V) (M : Listing W) : (selections L M T f K).Nodup := by
  apply map_unique (grid_unique L.unique (menu_unique M))
  intro p i q j e
  rw [← row_eq M ((full_grid L M).mp i),← row_eq M ((full_grid L M).mp j),e]

theorem sel_mem (onto : ∀ i, ∃ x, f x = i) (L : Listing V) (M : Listing W) :
    J ∈ selections L M T f K ↔ imageK f J = K ∧ Valid T f J := by
  rw [selections,List.mem_map]
  constructor
  · rintro ⟨p,m,rfl⟩
    have a := (full_grid L M).mp m
    have b := row_eq M a
    have eq : imageK f (assemble f p) = K := by
      funext i
      change (∃ x, slice f (assemble f p) i x) = K i
      rw [b]
      have h := a i
      unfold menu at h
      split at h
      next k =>
        exact propext ⟨fun _ => k,fun _ => Local.nonempty onto ((option_mem M).mp h)⟩
      next k =>
        rw [List.mem_singleton] at h
        simp [h,k]
    refine ⟨eq,?_⟩
    intro i hi
    rw [eq] at hi
    rw [b]
    exact (option_mem M).mp (by simpa [menu,hi] using a i)
  · rintro ⟨rfl,h⟩
    refine ⟨slice f J,(full_grid L M).mpr ?_,?_⟩
    · intro i
      by_cases a : imageK f J i
      · simpa [menu,a,option_mem] using h i a
      · simp only [menu,if_neg a,List.mem_singleton]
        funext x
        exact propext ⟨fun k => a ⟨x,k.1,k.2⟩,False.elim⟩
    · funext x
      simp [assemble,slice]

def solutions (L : Listing V) (R : Rel V) :=
  (subsets L.items).filter fun K => decide (All R K)

theorem sol_mem (L : Listing V) : K ∈ solutions L R ↔ All R K := by
  simp [solutions,subsets_mem,L.full]

theorem sol_unique (L : Listing V) (R : Rel V) : (solutions L R).Nodup :=
  (subsets_unique L.unique).sublist List.filter_sublist

theorem weighted (onto : ∀ i, ∃ x, f x = i) (law : Law R T f)
    (L : Listing V) (M : Listing W) :
    (solutions M T).length = poly L (multiplicity M T f) (solutions L R) := by
  let F := selections L M T f
  have d : ((solutions L R).flatMap F).Nodup := by
    apply flat_unique (sol_unique L R) (fun K _ => sel_unique L M)
    intro K _ P _ J i j
    exact ((sel_mem onto L M).mp i).1.symm.trans ((sel_mem onto L M).mp j).1
  have eq : ((solutions L R).flatMap F).length = poly L (multiplicity M T f) (solutions L R) := by
    simp only [List.length_flatMap,F,selections,List.length_map,grid_len,poly]
  rw [← eq]
  apply size_eq (sol_unique M T) d
  intro J
  rw [sol_mem,All,law (fun _ => True) J,List.mem_flatMap]
  constructor
  · rintro ⟨k,o⟩
    exact ⟨_,(sol_mem L).mpr k,(sel_mem onto L M).mpr ⟨rfl,o⟩⟩
  · rintro ⟨P,i,j⟩
    obtain ⟨rfl,o⟩ := (sel_mem onto L M).mp j
    exact ⟨(sol_mem L).mp i,o⟩
end
end Stretch.Blocks
