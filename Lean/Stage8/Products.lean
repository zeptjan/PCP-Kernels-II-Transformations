import Selections
namespace Stretch.Multi
open Fibre Pairs
open scoped Classical
noncomputable section
variable {V W U : Type} {G : Graph V} {f : W → V} {g : U → V} {S : V → Prop}

-- The product over the selected vertices. Unselected vertices contribute 1.
def weight (m : V → Nat) (K : V → Prop) : List V → Nat
  | [] => 1
  | v::vs => if K v then m v * weight m K vs else weight m K vs

def mult (M : Listing W) (f : W → V) (v : V) := (copies M f v).length

theorem choose_length (M : Listing W) (K : V → Prop) (vs : List V) :
    (chooseAll M f K vs).length = weight (mult M f) K vs := by
  induction vs with
  | nil => simp [chooseAll,weight]
  | cons x xs ih =>
    by_cases h : K x
    · simp only [chooseAll,weight,if_pos h,List.length_flatMap,List.length_map,ih]
      change ((copies M f x).map (Function.const W (weight (mult M f) K xs))).sum = _
      rw [List.map_const,List.sum_replicate_nat]
      rfl
    · simp [chooseAll,weight,h,ih]

def routes (L : Listing V) (G : Graph V) (S : V → Prop) :=
  (subsets L.items).filter (fun K => decide (RK G S K))

theorem routes_mem (L : Listing V) (K : V → Prop) :
    K ∈ routes L G S ↔ RK G S K := by simp [routes,subsets_mem,L.full]

theorem routes_unique (L : Listing V) (G : Graph V) (S : V → Prop) :
    (routes L G S).Nodup := (subsets_unique L.unique).sublist List.filter_sublist

def poly (L : Listing V) (m : V → Nat) (ks : List (V → Prop)) :=
  (ks.map (fun K => weight m K L.items)).sum

theorem count_multi (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c) (st : Strong G)
    (other : ∀ a : V, ∃ t, a ≠ t) (h : Good G PC) (L : Listing V) (M : Listing W) :
    countK M (splitGraph G f) = poly L (mult M f) (routes L G S) := by
  let F := fun K => chooseAll M f K L.items
  have d : ((routes L G S).flatMap F).Nodup := by
    apply flat_unique (routes_unique L G S) (fun K _ => choose_unique M L.unique)
    intro K _ P _ J i j
    exact ((full_choice L M).mp i).1.symm.trans ((full_choice L M).mp j).1
  have eq : ((routes L G S).flatMap F).length = poly L (mult M f) (routes L G S) := by
    simp only [List.length_flatMap,F,choose_length,poly]
  rw [← eq]
  apply size_eq (kernels_unique _ _) d
  intro J
  rw [kernels_mem,kernel_iff s noLoop st other h,List.mem_flatMap]
  constructor
  · rintro ⟨k,o⟩
    exact ⟨_,(routes_mem L _).mpr k,(full_choice L M).mpr ⟨rfl,o⟩⟩
  · rintro ⟨K,i,j⟩
    obtain ⟨rfl,o⟩ := (full_choice L M).mp j
    exact ⟨(routes_mem L _).mp i,o⟩

theorem exists_iff (s : Copies f S) (noLoop : ∀ x c, ¬ G x x c) (st : Strong G)
    (other : ∀ a : V, ∃ t, a ≠ t) (h : Good G PC) :
    (∃ J, Kernel (splitGraph G f) PC J) ↔ ∃ K, RK G S K := by
  constructor
  · rintro ⟨J,k⟩
    exact ⟨_,((kernel_iff s noLoop st other h J).mp k).1⟩
  · rintro ⟨K,k⟩
    let b := fun x => Classical.choose (s.onto x)
    have fb : ∀ x, f (b x) = x := fun x => Classical.choose_spec (s.onto x)
    let J := fun y => K (f y) ∧ b (f y) = y
    have im : imageK f J = K := by
      funext x
      apply propext
      constructor
      · rintro ⟨y,i,rfl⟩
        exact i.1
      · intro i
        exact ⟨b x,by simp [J,fb,i],fb x⟩
    refine ⟨J,(kernel_iff s noLoop st other h J).mpr ⟨by rwa [im],?_⟩⟩
    intro a c i j e
    exact i.2.symm.trans ((congrArg b e).trans j.2)

theorem existence_stable (s : Copies f S) (t : Copies g S) (noLoop : ∀ x c, ¬ G x x c)
    (st : Strong G) (other : ∀ a : V, ∃ u, a ≠ u) (h : Good G PC) :
    (∃ J, Kernel (splitGraph G f) PC J) ↔ ∃ T, Kernel (splitGraph G g) PC T :=
  (exists_iff s noLoop st other h).trans (exists_iff t noLoop st other h).symm
end
end Stretch.Multi
