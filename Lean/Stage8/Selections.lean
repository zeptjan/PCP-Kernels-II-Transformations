import Multi
namespace Stretch.Multi
open Fibre Pairs
open scoped Classical
noncomputable section
variable {V W : Type} {f : W → V} {vs : List V} {K : V → Prop} {J : W → Prop} {v : V}

-- Count choices of one representative for each selected vertex.
def chooseAll (M : Listing W) (f : W → V) (K : V → Prop) :
    List V → List (W → Prop)
  | [] => [fun _ => False]
  | v::vs =>
    let rest := chooseAll M f K vs
    if K v then (copies M f v).flatMap fun a => rest.map (addOne a)
    else rest

def Represents (f : W → V) (K : V → Prop) (vs : List V) (J : W → Prop) :=
  (∀ x, imageK f J x ↔ x ∈ vs ∧ K x) ∧ AtMostOne f J

theorem Represents.of_mem (r : Represents f K vs J) {x} (m : J x) : f x ∈ vs :=
  ((r.1 _).mp ⟨x,m,rfl⟩).1

theorem off_head (kv : ¬K v) :
    Represents f K (v::vs) J ↔ Represents f K vs J := by
  have e (x : V) : (x ∈ v::vs ∧ K x) ↔ x ∈ vs ∧ K x := by
    by_cases h : x = v
    · simp [h,kv]
    · simp [h]
  simp only [Represents,e]

theorem on_head (nv : v ∉ vs) (kv : K v) :
    Represents f K (v::vs) J ↔
    ∃ a, f a = v ∧ ∃ T, Represents f K vs T ∧ addOne a T = J := by
  constructor
  · rintro ⟨im,u⟩
    obtain ⟨a,j,fa⟩ := (im v).mpr ⟨List.mem_cons_self,kv⟩
    refine ⟨a,fa,fun x => J x ∧ f x ≠ v,⟨?_,?_⟩,?_⟩
    · intro x
      constructor
      · rintro ⟨y,⟨i,n⟩,rfl⟩
        obtain ⟨m,k⟩ := (im _).mp ⟨y,i,rfl⟩
        exact ⟨(List.mem_cons.mp m).resolve_left n,k⟩
      · rintro ⟨m,k⟩
        obtain ⟨y,i,rfl⟩ := (im _).mpr ⟨List.mem_cons_of_mem v m,k⟩
        exact ⟨y,⟨i,fun eq => nv (eq ▸ m)⟩,rfl⟩
    · exact fun x y i k e => u x y i.1 k.1 e
    · funext x
      apply propext
      constructor
      · rintro (rfl|⟨i,_⟩)
        · exact j
        · exact i
      · intro i
        by_cases e : f x = v
        · exact .inl (u _ _ i j (e.trans fa.symm))
        · exact .inr ⟨i,e⟩
  · rintro ⟨a,fa,T,r,rfl⟩
    constructor
    · intro x
      constructor
      · rintro ⟨y,(rfl|i),rfl⟩
        · rw [fa]
          exact ⟨List.mem_cons_self,kv⟩
        · obtain ⟨m,k⟩ := (r.1 _).mp ⟨y,i,rfl⟩
          exact ⟨List.mem_cons_of_mem _ m,k⟩
      · rintro ⟨m,k⟩
        rcases List.mem_cons.mp m with e|m
        · exact ⟨a,.inl rfl,fa.trans e.symm⟩
        · obtain ⟨y,j,fy⟩ := (r.1 _).mpr ⟨m,k⟩
          exact ⟨y,.inr j,fy⟩
    · rintro x y (rfl|i) (rfl|j) e
      · rfl
      · exact False.elim (nv ((e.symm.trans fa) ▸ r.of_mem j))
      · exact False.elim (nv ((e.trans fa) ▸ r.of_mem i))
      · exact r.2 _ _ i j e

theorem choose_mem (M : Listing W) (d : vs.Nodup) :
    J ∈ chooseAll M f K vs ↔ Represents f K vs J := by
  induction vs generalizing J with
  | nil =>
    rw [chooseAll,List.mem_singleton]
    constructor
    · rintro rfl
      simp [Represents,imageK,AtMostOne]
    · intro r
      funext x
      exact propext ⟨fun i => List.not_mem_nil (r.of_mem i),False.elim⟩
  | cons v vs ih =>
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp d
    by_cases kv : K v
    · simp only [chooseAll,if_pos kv,List.mem_flatMap,copies_mem,List.mem_map,ih nd,on_head nv kv]
    · simp only [chooseAll,if_neg kv,off_head kv,ih nd]

theorem flat_unique {A B : Type} {l : List A} {F : A → List B} (d : l.Nodup)
    (inside : ∀ a ∈ l, (F a).Nodup)
    (disj : ∀ a ∈ l, ∀ b ∈ l, ∀ t ∈ F a, t ∈ F b → a = b) :
    (l.flatMap F).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n,d'⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons,List.nodup_append]
    have tail := fun x (h : x ∈ l) => List.mem_cons_of_mem a h
    refine ⟨inside _ List.mem_cons_self,ih d' (fun x h => inside x (tail x h))
      (fun x h y k => disj x (tail x h) y (tail y k)),?_⟩
    rintro t i _ j rfl
    obtain ⟨b,m,k⟩ := List.mem_flatMap.mp j
    exact n ((disj _ List.mem_cons_self b (tail b m) _ i k).symm ▸ m)

theorem choose_unique (M : Listing W) (d : vs.Nodup) :
    (chooseAll M f K vs).Nodup := by
  induction vs with
  | nil => simp [chooseAll]
  | cons v vs ih =>
    obtain ⟨nv,nd⟩ := List.nodup_cons.mp d
    rw [chooseAll]
    split
    next kv =>
      apply flat_unique (M.unique.sublist List.filter_sublist)
      · intro a ha
        have fa : f a = v := (copies_mem M a).mp ha
        apply map_unique (ih nd)
        intro P hp Q hq e
        funext x
        by_cases eq : x = a
        · subst x
          have np : ¬P a := fun i => nv (fa ▸ ((choose_mem M nd).mp hp).of_mem i)
          have nq : ¬Q a := fun i => nv (fa ▸ ((choose_mem M nd).mp hq).of_mem i)
          simp [np,nq]
        · simpa [addOne,eq] using congrFun e x
      · intro a ha b hb T ta tb
        have fa : f a = v := (copies_mem M a).mp ha
        obtain ⟨P,_,ea⟩ := List.mem_map.mp ta
        obtain ⟨Q,m,eb⟩ := List.mem_map.mp tb
        have i : addOne a P a := .inl rfl
        rw [ea,← eb] at i
        exact i.resolve_right (fun j => nv (fa ▸ ((choose_mem M nd).mp m).of_mem j))
    next => exact ih nd

theorem full_choice (L : Listing V) (M : Listing W) :
    J ∈ chooseAll M f K L.items ↔ imageK f J = K ∧ AtMostOne f J := by
  rw [choose_mem M L.unique]
  simp only [Represents,L.full,true_and,funext_iff,eq_iff_iff]
end
end Stretch.Multi
