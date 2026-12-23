import ReachRing
namespace Amp
open Stretch Stretch.Pairs Sum
open scoped Classical
noncomputable section
variable {X : Type} {G : Graph X} {v : X} {b n : Nat}

theorem ndFin (m : Nat) : (List.finRange m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intros i j hi hj lt eq
  simp only [List.getElem_finRange] at eq
  have val : i = j := congrArg Fin.val eq
  omega

def larger (L : Listing X) (n : Nat) : Listing (Pt X n) where
  items := L.items.map inl ++ (List.finRange (n+1)).map inr
  unique := by
    refine List.nodup_append.mpr ⟨map_unique L.unique _ ?_,
      map_unique (ndFin _) _ ?_,?_⟩ <;> simp
  full := by intro z; cases z <;> simp [L.full]

theorem asRel {K : X → Prop} :
    Kernel G PC K ↔ Chain.Kernel (Reach G PC) K :=
  ⟨fun h => ⟨h.independent,h.absorbs⟩,fun h => ⟨h.1,h.2⟩⟩

theorem update (hn : 1 ≤ n) (port : Port G v b) (guard : Chain.Guard (Reach G PC) v)
    (J : Pt X n → Prop) :
    Kernel (Grow G v b n) PC J ↔
      Kernel G PC (fun x => J (inl x)) ∧ Chain.Choice (J (inl v)) (fun i => J (inr i)) := by
  rw [asRel,relation hn port,Chain.step guard 0,asRel]

def add (K : X → Prop) (i : Fin (n+1)) : Pt X n → Prop := Sum.elim K (· = i)
def lifts (n : Nat) (v : X) (K : X → Prop) : List (Pt X n → Prop) :=
  if K v then [Sum.elim K (fun _ => False)] else (List.finRange (n+1)).map (add K)
theorem liftSpec {J : Pt X n → Prop} {K : X → Prop} :
    J ∈ lifts n v K ↔ (fun x => J (inl x)) = K ∧
      Chain.Choice (J (inl v)) (fun i => J (inr i)) := by
  unfold lifts
  split
  · rename_i hit
    rw [List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl,.inl ⟨hit,fun _ => id⟩⟩
    · rintro ⟨rfl,⟨_,f⟩|⟨miss,_⟩⟩
      · funext x; cases x <;> simp [f]
      · contradiction
  · rename_i miss
    rw [List.mem_map]
    constructor
    · rintro ⟨i,_,rfl⟩; exact ⟨rfl,.inr ⟨miss,i,fun _ => Iff.rfl⟩⟩
    · rintro ⟨rfl,⟨hit,_⟩|⟨_,i,f⟩⟩
      · contradiction
      · exact ⟨i,List.mem_finRange _,by funext x; cases x <;> simp [add,f]⟩

theorem allUnique (n : Nat) (v : X) {l : List (X → Prop)} (nd : l.Nodup) :
    (l.flatMap (lifts n v)).Nodup := by
  induction l with
  | nil => simp
  | cons K ks ih =>
    obtain ⟨absent,d⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih d,?_⟩
    · unfold lifts
      split
      · simp
      · apply map_unique (ndFin _)
        intro i _ j _ eq
        exact (congrFun eq (inr i)).mp (show i = i from rfl)
    · rintro J hj _ hk rfl
      obtain ⟨L,hl,hj'⟩ := List.mem_flatMap.mp hk
      have eq := (liftSpec.mp hj).1.symm.trans (liftSpec.mp hj').1
      exact absent (eq.symm ▸ hl)

def yes (v : X) (l : List (X → Prop)) := l.filter (fun K => decide (K v))
def no (v : X) (l : List (X → Prop)) := l.filter (fun K => decide (¬K v))

theorem partition (v : X) (l : List (X → Prop)) :
    (yes v l).length + (no v l).length = l.length := by
  unfold yes no
  induction l with
  | nil => rfl
  | cons K ks ih => simp only [decide_not] at ih; by_cases h : K v <;> simp [h] <;> omega

theorem totals (v : X) (l : List (X → Prop)) (n : Nat) :
    (l.flatMap (lifts n v)).length =
      (yes v l).length + (n+1)*(no v l).length := by
  unfold yes no
  induction l with
  | nil => simp
  | cons K ks ih =>
    rw [List.flatMap_cons,List.length_append,ih]
    by_cases h : K v <;> simp [lifts,h,Nat.mul_add] <;> omega

def Tally (L : Listing X) (G : Graph X) (v : X) (p : Nat × Nat) :=
  (yes v (kernels L G)).length = p.1 ∧ countK L G = p.1 + p.2

theorem countStep (hn : 1 ≤ n) (port : Port G v b) (guard : Chain.Guard (Reach G PC) v)
    {L : Listing X} {p : Nat × Nat} (old : Tally L G v p) :
    Tally (larger L n) (Grow G v b n) (inr 0) (p.2,p.1+n*p.2) := by
  let M := larger L n
  let H := Grow G v b n
  let l := kernels L G
  have nd : l.Nodup := kernels_unique L G
  have tot : (yes v l).length = p.1 := old.1
  have rest : (no v l).length = p.2 := by
    have a : l.length = p.1 + p.2 := old.2
    have := partition v l
    omega
  constructor
  · have d : (yes (inr 0) (kernels M H)).Nodup :=
      (kernels_unique M H).sublist List.filter_sublist
    let f : (X → Prop) → Pt X n → Prop := fun K => add K 0
    have d' : ((no v l).map f).Nodup := map_unique (nd.sublist List.filter_sublist) _
      (fun _ _ _ _ eq => funext fun x => congrFun eq (inl x))
    have sz := size_eq d d' (by
      intro J
      simp only [yes,List.mem_filter,decide_eq_true_eq,kernels_mem,H,
        update hn port guard,List.mem_map,no,l]
      constructor
      · rintro ⟨⟨k,⟨_,a⟩|⟨miss,i,e⟩⟩,sel⟩
        · exact (a _ sel).elim
        · have eq := (e 0).mp sel
          subst i
          exact ⟨_,⟨k,miss⟩,by funext s; cases s <;> simp [f,add,e]⟩
      · rintro ⟨K,⟨k,miss⟩,rfl⟩
        exact ⟨⟨k,.inr ⟨miss,0,fun _ => Iff.rfl⟩⟩,rfl⟩)
    rw [List.length_map,rest] at sz
    exact sz
  · have sz := size_eq (kernels_unique M H) (allUnique n v nd) (by
      intro J
      simp only [kernels_mem,H,update hn port guard,List.mem_flatMap,l,liftSpec]
      constructor
      · rintro ⟨k,ch⟩; exact ⟨_,k,rfl,ch⟩
      · rintro ⟨_,k,rfl,ch⟩; exact ⟨k,ch⟩)
    rw [totals,tot,rest,Nat.add_mul,Nat.one_mul] at sz
    change (kernels M H).length = p.2 + (p.1+n*p.2)
    omega
end
end Amp
