import Pairs
/- A finite type is presented by a complete list without duplicates.
   Count actual subsets satisfying Paper 1's Kernel predicate. -/
namespace Stretch.Pairs
open Point
open scoped Classical
noncomputable section
variable {V W : Type} {G : Graph V}

structure Listing (V : Type) where
  items : List V
  unique : items.Nodup
  full : ∀ x, x ∈ items

theorem map_unique {l : List V} (d : l.Nodup) (f : V → W)
    (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp_of_mem
    (fun hx hy ne eq => ne (inj _ hx _ hy eq)) d)

def sinks (L : Listing V) (G : Graph V) : Listing (Sink G) := by
  let vs := L.items.filter fun x => decide (Terminal G x)
  have ok : ∀ x ∈ vs, Terminal G x := by simp [vs]
  refine ⟨vs.attachWith _ ok,?_,?_⟩
  · have d : vs.Nodup := L.unique.sublist List.filter_sublist
    rw [← List.attachWith_map_subtype_val ok] at d
    exact (List.pairwise_map.mp d).imp (fun ne eq => ne (congrArg Subtype.val eq))
  · intro s
    rw [List.mem_attachWith]
    simp [vs,L.full,s.property]

def joinedList (L : Listing V) (G : Graph V) : Listing (Point G) where
  items := L.items.map old ++ (sinks L G).items.map mate
  unique := by
    refine List.nodup_append.mpr ⟨map_unique L.unique _ ?_,
      map_unique (sinks L G).unique _ ?_,?_⟩ <;> simp
    grind
  full := by
    intro z
    cases z <;> simp [L.full,(sinks L G).full]

def addOne (v : V) (P : V → Prop) (x : V) := x = v ∨ P x

def subsets : List V → List (V → Prop)
  | [] => [fun _ => False]
  | v :: vs => subsets vs ++ (subsets vs).map (addOne v)

theorem subsets_mem (vs : List V) (P : V → Prop) :
    P ∈ subsets vs ↔ ∀ x, P x → x ∈ vs := by
  induction vs generalizing P with
  | nil =>
    simp only [subsets,List.mem_singleton]
    constructor
    · rintro rfl x h
      contradiction
    · intro h
      funext x
      exact propext ⟨fun px => by simpa using h x px,False.elim⟩
  | cons v vs ih =>
    rw [subsets,List.mem_append,List.mem_map]
    constructor
    · rintro (m | ⟨Q,m,rfl⟩) x px
      · exact List.mem_cons_of_mem _ ((ih P).mp m x px)
      · exact List.mem_cons.mpr (Or.imp_right ((ih Q).mp m x) px)
    · intro h
      by_cases pv : P v
      · right
        refine ⟨fun x => P x ∧ x ≠ v,(ih _).mpr ?_,?_⟩
        · exact fun x e => (List.mem_cons.mp (h x e.1)).resolve_left e.2
        · funext x
          by_cases eq : x = v <;> simp [addOne,eq,pv]
      · left
        apply (ih _).mpr
        intro x px
        exact (List.mem_cons.mp (h x px)).resolve_left (fun e => pv (e ▸ px))

theorem subsets_unique {vs : List V} (d : vs.Nodup) : (subsets vs).Nodup := by
  induction vs with
  | nil => simp [subsets]
  | cons v vs ih =>
    obtain ⟨nv,d'⟩ := List.nodup_cons.mp d
    have miss : ∀ P ∈ subsets vs, ¬ P v :=
      fun P m h => nv ((subsets_mem vs P).mp m v h)
    rw [subsets,List.nodup_append]
    refine ⟨ih d',map_unique (ih d') _ ?_,?_⟩
    · intro P hp Q hq e
      funext x
      by_cases hx : x = v
      · simp [hx,miss P hp,miss Q hq]
      · simpa [addOne,hx] using congrFun e x
    · intro P hp Q hq
      obtain ⟨R,_,rfl⟩ := List.mem_map.mp hq
      rintro rfl
      exact miss _ hp (Or.inl rfl)

theorem subsets_length (vs : List V) : (subsets vs).length = 2 ^ vs.length := by
  induction vs with
  | nil => simp [subsets]
  | cons v vs ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

def kernels (L : Listing V) (G : Graph V) :=
  (subsets L.items).filter fun K => decide (Kernel G PC K)

def countK (L : Listing V) (G : Graph V) := (kernels L G).length

theorem kernels_mem (L : Listing V) (K : V → Prop) :
    K ∈ kernels L G ↔ Kernel G PC K := by simp [kernels,subsets_mem,L.full]

theorem kernels_unique (L : Listing V) (G : Graph V) : (kernels L G).Nodup :=
  (subsets_unique L.unique).sublist List.filter_sublist

theorem size_le {xs ys : List V} (d : xs.Nodup) (inc : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,du⟩ := List.nodup_cons.mp d
    have hm := inc x List.mem_cons_self
    have h := ih (ys := ys.erase x) du (by
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (inc y (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hm] at h
    have := List.length_pos_of_mem hm
    simp only [List.length_cons]
    omega

theorem size_eq {xs ys : List V} (dx : xs.Nodup) (dy : ys.Nodup)
    (same : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.length = ys.length :=
  Nat.le_antisymm (size_le dx (fun x => (same x).mp)) (size_le dy (fun x => (same x).mpr))

theorem listing_independent (L M : Listing V) (G : Graph V) :
    countK L G = countK M G := by
  apply size_eq (kernels_unique L G) (kernels_unique M G)
  intro x
  rw [kernels_mem,kernels_mem]

-- One block for each choice of fresh vertices.
def blockK (L : Listing V) (G : Graph V) (a : V → Nat) (T : Sink G → Prop) :=
  (kernels L (Cut G a T)).map (expandK T)

theorem block_unique (L : Listing V) (a : V → Nat) (T : Sink G → Prop) :
    (blockK L G a T).Nodup := by
  apply map_unique (kernels_unique _ _)
  intro K hk J hj eq
  have u := congrArg (collapse (G := G)) eq
  rwa [undo ((kernels_mem L K).mp hk),undo ((kernels_mem L J).mp hj)] at u

theorem block_mem_iff (L : Listing V) (a b : V → Nat) (T : Sink G → Prop)
    (J : Point G → Prop) :
    J ∈ blockK L G a T ↔ Kernel (Joined G a b) PC J ∧ pattern J = T := by
  rw [blockK,List.mem_map]
  constructor
  · rintro ⟨K,h,rfl⟩
    exact ⟨up b ((kernels_mem L K).mp h),rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨collapse J,(kernels_mem L _).mpr (down h),redo h⟩

theorem blocks_unique (L : Listing V) (a : V → Nat) {ts : List (Sink G → Prop)}
    (d : ts.Nodup) : (ts.flatMap (blockK L G a)).Nodup := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨nt,dt⟩ := List.nodup_cons.mp d
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨block_unique _ _ _,ih dt,?_⟩
    intro J hj K hk
    rintro rfl
    obtain ⟨u,hu,hb⟩ := List.mem_flatMap.mp hk
    have p := ((block_mem_iff L a a t J).mp hj).2
    have q := ((block_mem_iff L a a u J).mp hb).2
    exact nt ((q.symm.trans p) ▸ hu)

-- Main theorem. No restrictions on incoming colours or on the choice
-- of return colour are needed for the count.
theorem count_joined (L : Listing V) (G : Graph V) (a b : V → Nat) :
    countK (joinedList L G) (Joined G a b) =
      ((subsets (sinks L G).items).map (fun T => countK L (Cut G a T))).sum := by
  have d := blocks_unique L a (subsets_unique (sinks L G).unique)
  have same := size_eq (kernels_unique (joinedList L G) (Joined G a b)) d (by
    intro J
    rw [kernels_mem,List.mem_flatMap]
    constructor
    · intro h
      exact ⟨pattern J,(subsets_mem _ _).mpr (fun x _ => (sinks L G).full x),
        (block_mem_iff L a b _ _).mpr ⟨h,rfl⟩⟩
    · rintro ⟨T,_,m⟩
      exact ((block_mem_iff L a b T J).mp m).1)
  rw [List.length_flatMap] at same
  simpa [countK,blockK] using same
end
end Stretch.Pairs
