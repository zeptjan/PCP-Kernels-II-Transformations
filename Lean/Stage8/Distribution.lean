import ExtensionLaw

/- Size-refined census of actual kernels. A size layer is indexed by the
   deficit j from t, using addition so that j > t never aliases size zero. -/
namespace Amp.Sizes
open Stretch Stretch.Pairs Stretch.Six Sum
open scoped Classical
noncomputable section
variable {X : Type} {L : Listing X} {G : Graph X} {v : X} {n b : Nat}

def card (L : Listing X) (K : X → Prop) :=
  (L.items.filter fun x => decide (K x)).length

def layer (L : Listing X) (t j : Nat) (l : List (X → Prop)) :=
  l.filter fun K => decide (card L K + j = t)

theorem cardLift {K : X → Prop} {J : Pt X n → Prop} (hj : J ∈ lifts n v K) :
    card (larger L n) J = card L K + if K v then 0 else 1 := by
  obtain ⟨rfl,ch⟩ := liftSpec.mp hj
  simp only [card, larger, List.filter_append, List.filter_map, List.length_append,
    List.length_map, Function.comp_def]
  congr 1
  rcases ch with ⟨hit,none⟩|⟨miss,i,eq⟩
  · simp [hit,none]
  · rw [if_neg miss]
    apply size_eq ((ndFin _).sublist List.filter_sublist) (show [i].Nodup by simp)
    intro x
    simp [eq]

theorem hitLift (l : List (X → Prop)) (v : X) (n : Nat) :
    (yes (inr 0) (l.flatMap (lifts n v))).length = (no v l).length := by
  unfold yes no
  induction l with
  | nil => rfl
  | cons K ks ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih]
    by_cases hit : K v
    · simp [lifts,hit]
    · have one : (((List.finRange (n+1)).map (add K)).filter
          fun J => decide (J (inr 0))).length = 1 := by
        rw [List.filter_map,List.length_map]
        apply size_eq ((ndFin _).sublist List.filter_sublist)
          (show [(0 : Fin (n+1))].Nodup by simp)
        intro x
        simp [add,eq_comm]
      rw [lifts,if_neg hit,one]
      simp [hit,Nat.add_comm]

theorem filtered {l r : List (X → Prop)}
    (d : l.Nodup) (e : r.Nodup) (mem : ∀ K, K ∈ l ↔ K ∈ r) :
    (yes v l).length = (yes v r).length := by
  apply size_eq (d.sublist List.filter_sublist) (e.sublist List.filter_sublist)
  simp [mem]

-- A parent contributes to this layer according to whether it adds a vertex.
theorem layerStep (hn : 1 ≤ n) (port : Port G v b) (safe : PeerReview.Safe (Reach G PC) v)
    (L : Listing X) (t j : Nat) :
    let old := kernels L G
    let new := layer (larger L n) (t+1) j (kernels (larger L n) (Grow G v b n))
    let a := (yes v (layer L (t+1) j old)).length
    let c := (no v (layer L t j old)).length
    (yes (inr 0) new).length = c ∧ (no (inr 0) new).length = a + n*c := by
  intro old new a c
  let ok := fun K => card L K + (if K v then 0 else 1) + j = t+1
  let parents := old.filter fun K => decide (ok K)
  let all := parents.flatMap (lifts n v)
  have step (J : Pt X n → Prop) :
      Kernel (Grow G v b n) PC J ↔ Kernel G PC (fun x => J (inl x)) ∧
        Chain.Choice (J (inl v)) (fun i => J (inr i)) := by
    rw [asRel,relation hn port,ExtensionLaw.safeStep safe 0,asRel]
  have mem (J) : J ∈ new ↔ J ∈ all := by
    simp only [new,layer,List.mem_filter,decide_eq_true_eq,kernels_mem,step,all,
      List.mem_flatMap,parents,old]
    constructor
    · rintro ⟨⟨k,ch⟩,sz⟩
      have m := (liftSpec (v := v) (J := J)).mpr ⟨rfl,ch⟩
      rw [cardLift m] at sz
      exact ⟨_,⟨k,sz⟩,m⟩
    · rintro ⟨K,⟨k,sz⟩,m⟩
      rw [cardLift m]
      obtain ⟨rfl,ch⟩ := liftSpec.mp m
      exact ⟨⟨k,ch⟩,sz⟩
  have ha : (yes v parents).length = a := by
    unfold a yes parents layer
    rw [List.filter_filter,List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro K _
    by_cases h : K v <;> simp [ok,h]
  have hc : (no v parents).length = c := by
    unfold c no parents layer
    rw [List.filter_filter,List.filter_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro K _
    by_cases h : K v <;> simp [ok,h,Nat.add_right_comm (card L K) 1 j]
  have d : new.Nodup := (kernels_unique _ _).sublist List.filter_sublist
  have e : all.Nodup := allUnique n v ((kernels_unique L G).sublist List.filter_sublist)
  have u := (filtered (v := inr 0) d e mem).trans ((hitLift parents v n).trans hc)
  have w := (size_eq d e mem).trans (totals v parents n)
  rw [ha,hc,Nat.succ_mul] at w
  have := partition (inr 0) new
  exact ⟨u,by omega⟩

-- Pascal's definition of binomial coefficients (no mathlib dependency).
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | r+1, j+1 => binom r j + binom r (j+1)

theorem vanish {r j : Nat} (lt : r < j) : binom r j = 0 := by
  induction r generalizing j with
  | zero => cases j <;> first | omega | rfl
  | succ r ih =>
    cases j with
    | zero => omega
    | succ j => rw [binom,ih (by omega),ih (by omega)]

def D (m r j : Nat) :=
  if 2*j ≤ r then binom (r-j) j * m^(r-2*j) else 0

@[simp] theorem Dzero (m r : Nat) : D m r 0 = m^r := by simp [D,binom]

theorem splitD (m r j : Nat) :
    D m (r+2) (j+1) = D m r j + m * D m (r+1) (j+1) := by
  by_cases big : 2*j ≤ r
  · unfold D
    rw [if_pos (by omega), if_pos big, show r+2-(j+1) = (r-j)+1 by omega,
        binom,show r+2-2*(j+1) = r-2*j by omega,Nat.add_mul]
    by_cases e : 2*(j+1) ≤ r+1
    · rw [if_pos e, show r+1-(j+1) = r-j by omega,
          show r-2*j = (r+1-2*(j+1))+1 by omega,Nat.pow_succ,
          ← Nat.mul_assoc (binom _ (j+1)),Nat.mul_comm (binom _ (j+1) * _) m]
    · rw [if_neg e,vanish (show r-j < j+1 by omega),Nat.zero_mul,Nat.mul_zero]
  · unfold D
    rw [if_neg (by omega),if_neg big,if_neg (by omega),Nat.mul_zero]

def number (h k j : Nat) :=
  (h-1)*(D (h-2) (k+1) j + D (h-2) k j)

theorem top (h k : Nat) (hh : 3 ≤ h) :
    number h k 0 = (h-1)^2 * (h-2)^k := by
  rw [number,Dzero,Dzero,Nat.pow_succ,← Nat.mul_succ,
      show (h-2).succ = h-1 by omega,Nat.mul_comm ((h-2)^k),← Nat.mul_assoc,Nat.pow_two]

structure Census (L : Listing X) (G : Graph X) (v : X) (h k : Nat) : Prop where
  bound : ∀ K, Kernel G PC K → card L K ≤ k+2
  levels : ∀ j, let l := layer L (k+2) j (kernels L G)
                (yes v l).length = (h-1)*D (h-2) k j ∧
                (no v l).length = (h-1)*D (h-2) (k+1) j

theorem base (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    Census (listAll d) (changed d) (anchor d) h 0 := by
  let d := family h hl
  let L := listAll d
  let H := changed d
  have two (K) (hk : Kernel H PC K) : card L K = 2 := by
    obtain ⟨x,y,xp,yr,rfl⟩ := (Six.classify _).mp hk
    have ne : x ≠ y := by rintro rfl; rw [xp] at yr; contradiction
    apply size_eq (L.unique.sublist List.filter_sublist) (show [x,y].Nodup by simp [ne])
    intro z
    simp [pair,L.full]
  constructor
  · exact fun K hk => Nat.le_of_eq (two K hk)
  · intro j
    change (yes (anchor d) (layer L 2 j (kernels L H))).length = _ ∧
           (no (anchor d) (layer L 2 j (kernels L H))).length = _
    cases j with
    | zero =>
      have all : layer L 2 0 (kernels L H) = kernels L H := by
        apply List.filter_eq_self.mpr
        exact fun K hk => decide_eq_true (two K ((kernels_mem L K).mp hk))
      rw [all,Dzero,Dzero,Nat.pow_zero,Nat.mul_one,Nat.pow_one]
      have a : (yes (anchor d) (kernels L H)).length = h-1 := (seedTally h hl).1
      have t : (kernels L H).length = (h-1)+(h-1)*(h-2) := (seedTally h hl).2
      have := partition (anchor d) (kernels L H)
      exact ⟨a,by omega⟩
    | succ j =>
      have empty : layer L 2 (j+1) (kernels L H) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro K hk
        simp only [decide_eq_true_eq,two K ((kernels_mem L K).mp hk)]
        omega
      simp [empty,yes,no,D,show ¬ 2*(j+1) ≤ 1 by omega,show ¬ 2*(j+1) ≤ 0 by omega]

theorem grow {k : Nat} (hn : 1 ≤ n) (port : Port G v b)
    (safe : PeerReview.Safe (Reach G PC) v) (s : Census L G v (n+2) k) :
    Census (larger L n) (Grow G v b n) (inr 0) (n+2) (k+1) := by
  constructor
  · intro J hj
    rw [asRel,relation hn port,ExtensionLaw.safeStep safe 0,← asRel] at hj
    have m := (liftSpec (v := v) (J := J)).mpr ⟨rfl,hj.2⟩
    rw [cardLift m]
    have := s.bound _ hj.1
    split <;> omega
  · intro j
    have step := layerStep hn port safe L (k+2) j
    obtain ⟨a,c⟩ := step
    rw [(s.levels j).2] at a c
    refine ⟨a,?_⟩
    rw [c]
    cases j with
    | zero =>
      have empty : layer L (k+2+1) 0 (kernels L G) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro K hk
        have := s.bound K ((kernels_mem L K).mp hk)
        simp only [decide_eq_true_eq]
        omega
      rw [empty,Dzero,Dzero,show (n+2)-2 = n by omega,Nat.pow_succ n (k+1)]
      change 0 + _ = _
      rw [Nat.zero_add,Nat.mul_comm n, Nat.mul_assoc]
    | succ j =>
      have eq : layer L (k+2+1) (j+1) (kernels L G) = layer L (k+2) j (kernels L G) := by
        apply List.filter_congr
        intro K _
        simp [← Nat.add_assoc]
      rw [eq,(s.levels j).1,splitD,show n+2-2=n by omega,Nat.mul_add (n+2-1),
          Nat.mul_left_comm n]

theorem buildSizes (h : Nat) (hl : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X) (v : X) (b : Nat),
      Stage L G H v b h k ∧ Census L H v h k := by
  induction k with
  | zero => exact ⟨_,_,_,_,_,_,start h hl,base h hl⟩
  | succ k ih =>
    obtain ⟨X,L,G,H,v,b,s,t⟩ := ih
    obtain ⟨n,rfl⟩ : ∃ n, h = n+2 := ⟨h-2,by omega⟩
    exact ⟨_,_,_,_,_,_,advance (by omega) s,
      grow (by omega) s.newPort (PeerReview.guardSafe s.newGuard) t⟩

def countAt (L : Listing X) (G : Graph X) (r : Nat) :=
  ((kernels L G).filter fun K => decide (card L K = r)).length

theorem censusAt {h k : Nat} (s : Census L G v h k) (j : Nat) :
    (layer L (k+2) j (kernels L G)).length = number h k j := by
  rw [← partition v,(s.levels j).1,(s.levels j).2,number,Nat.mul_add,Nat.add_comm]

theorem exactAt {h k : Nat} (s : Census L G v h k) (r : Nat) :
    countAt L G r = if r ≤ k+2 then number h k (k+2-r) else 0 := by
  unfold countAt
  split
  · rw [← censusAt s]
    apply congrArg List.length
    apply List.filter_congr
    intro K _
    simp only [decide_eq_decide]
    omega
  · rw [List.filter_eq_nil_iff.mpr (by
      intro K hk
      have := s.bound K ((kernels_mem L K).mp hk)
      simp only [decide_eq_true_eq]
      omega)]
    rfl

theorem occurs (r : Nat) : 0 < countAt L G r ↔ ∃ K, Kernel G PC K ∧ card L K = r := by
  simp [countAt,List.length_pos_iff_exists_mem,kernels_mem]

theorem binomPos {r j : Nat} (le : j ≤ r) : 0 < binom r j := by
  induction r generalizing j with
  | zero =>
    obtain rfl : j = 0 := by omega
    decide
  | succ r ih =>
    cases j with
    | zero => simp [binom]
    | succ j => rw [binom]; exact Nat.add_pos_left (ih (by omega)) _

theorem support {h k : Nat} (hh : 3 ≤ h) (s : Census L G v h k) (r : Nat) :
    (∃ K, Kernel G PC K ∧ card L K = r) ↔ 1+(k+2)/2 ≤ r ∧ r ≤ k+2 := by
  rw [← occurs,exactAt s,number]
  split
  · by_cases small : 2*(k+2-r) ≤ k+1
    · have p : 0 < D (h-2) (k+1) (k+2-r) := by
        rw [D,if_pos small]
        exact Nat.mul_pos (binomPos (by omega)) (Nat.pow_pos (by omega))
      exact iff_of_true (Nat.mul_pos (by omega) (Nat.add_pos_left p _)) (by omega)
    · rw [D,if_neg small,D,if_neg (by omega),Nat.add_zero,Nat.mul_zero]
      omega
  · omega

def Maximum (L : Listing X) (G : Graph X) (K : X → Prop) :=
  Kernel G PC K ∧ ∀ J, Kernel G PC J → card L J ≤ card L K

theorem distribution (h : Nat) (hh : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 6*h-7+(h-1)*k ∧ Restricted G h ∧ Restricted H h ∧
      Edit G H ∧ Locality G H h ∧ Differences G H ((2*h-3)*(h-1)) ∧
      countK L G = 0 ∧ countK L H = paperT h k ∧
      (∀ r, countAt L H r = if r ≤ k+2 then number h k (k+2-r) else 0) ∧
      (∀ r, (∃ K, Kernel H PC K ∧ card L K = r) ↔ 1+(k+2)/2 ≤ r ∧ r ≤ k+2) ∧
      (∀ K, Maximum L H K ↔ Kernel H PC K ∧ card L K = k+2) ∧
      countAt L H (k+2) = (h-1)^2*(h-2)^k := by
  obtain ⟨X,L,G,H,v,b,s,t⟩ := buildSizes h hh k
  refine ⟨X,L,G,H,s.size,s.shape.finish hh L s.unique s.pal s.good,
    (s.shape.copy s.edited).finish hh L (editedUnique s.edited s.unique) s.newPal s.newGood,
    s.edited,s.delta,exactDelta s.delta,?_,s.tally.2.trans (totalIsPaperT h hh k),
    exactAt t,support (by omega) t,?_,?_⟩
  · have empty : kernels L G = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun K m => s.absent ⟨K,(kernels_mem L K).mp m⟩)
    exact congrArg List.length empty
  · obtain ⟨J,u,eq⟩ := (support (by omega) t (k+2)).mpr (by omega)
    intro K
    constructor
    · rintro ⟨a,f⟩
      have := f J u
      exact ⟨a,Nat.le_antisymm (t.bound K a) (by omega)⟩
    · rintro ⟨a,e⟩
      exact ⟨a,fun I i => e.symm ▸ t.bound I i⟩
  · rw [exactAt t,if_pos (Nat.le_refl _),Nat.sub_self,top h k (by omega)]

theorem census77 :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
    L.items.length = 77 ∧ Restricted G 4 ∧ Restricted H 4 ∧ Edit G H ∧
    Differences G H 15 ∧ countK L G = 0 ∧ countK L H = 395508969 ∧
    countAt L H 12 = 69 ∧ countAt L H 22 = 9437184 ∧
    (∀ r, (∃ K, Kernel H PC K ∧ card L K = r) ↔ 12 ≤ r ∧ r ≤ 22) := by
  obtain ⟨X,L,G,H,sz,rg,rh,ed,_,d,g,t,num,ran,_,u⟩ := distribution 4 (by decide) 20
  refine ⟨X,L,G,H,sz,rg,rh,ed,d,g,t.trans ?_,(num 12).trans ?_,u.trans ?_,ran⟩
  · rw [← totalIsPaperT 4 (by decide)]
    decide +kernel
  · decide +kernel
  · decide +kernel
end
end Amp.Sizes
#print axioms Amp.Sizes.layerStep
#print axioms Amp.Sizes.distribution
#print axioms Amp.Sizes.census77
