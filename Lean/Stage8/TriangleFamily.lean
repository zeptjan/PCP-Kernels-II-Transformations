import TriangleLists

namespace Tri
open Stretch Stretch.Pairs Amp Sum ExtensionLaw
open scoped Classical

theorem compare (l : List (V → Prop)) (d : l.Nodup) (a : List (List V))
    (spec : ∀ K, K ∈ l ↔ code K ∈ a) (nd : a.Nodup)
    (canonical : ∀ s ∈ a, L.items.filter (fun x => s.contains x) = s) :
    l.length = a.length ∧ (yes 6 l).length = (a.filter fun s => s.contains 6).length := by
  have dm : (l.map code).Nodup := by
    apply map_unique d
    intro K _ J _ h
    funext x
    exact propext ((codeMem K x).symm.trans (h ▸ codeMem J x))
  have mem (s : List V) : s ∈ l.map code ↔ s ∈ a := by
    rw [List.mem_map]
    constructor
    · rintro ⟨K,hk,rfl⟩; exact (spec _).mp hk
    · intro h
      have e : code (fun x => x ∈ s) = s := by
        rw [code,← canonical s h] -- compare the two membership tests
        simp [L.full]
      exact ⟨_,(spec _).mpr (e.symm ▸ h),e⟩
  have len := size_eq dm nd mem
  rw [List.length_map] at len
  refine ⟨len,?_⟩
  have sy : ((l.map code).filter fun s => s.contains 6).length =
      (a.filter fun s => s.contains 6).length :=
    size_eq (dm.sublist List.filter_sublist) (nd.sublist List.filter_sublist)
      (by simp [mem])
  rw [← sy,List.filter_map,List.length_map]
  apply congrArg List.length
  apply List.filter_congr
  intro K _
  exact Bool.eq_iff_iff.mpr (by simp [codeMem])

theorem initPath : Tally L (seed true) 6 (2,2) := by
  obtain ⟨size,hits⟩ := compare _ (kernels_unique L (seed true)) _
    (fun K => (kernels_mem L K).trans (edited K)) (by decide) (by decide)
  exact ⟨hits,size⟩

theorem initWalk : WTally L (seed false) 6 (1,2) := by
  obtain ⟨size,hits⟩ := compare _ (listUnique L (seed false)) _
    (fun K => (listMem L K).trans (walked K)) (by decide) (by decide)
  exact ⟨hits,size⟩

theorem apart (K) (p : Kernel (seed true) PC K) (w : WKernel (seed false) K) : False := by
  have r := (edited K).mp p
  have s := (walked K).mp w
  simp only [List.mem_cons,List.not_mem_nil,or_false] at r s
  rcases r with a|a|a|a <;> rw [a] at s <;> revert s <;> decide

theorem port (e : Bool) : Port (seed e) 6 0 := by
  have p : ∀ (e : Bool) (i : V), (row e i).all (fun a => a.1 != 6 || a.2 == 2) = true := by decide
  refine ⟨by decide,fun x c a => by simpa using List.all_eq_true.mp (p e x) (6,c) a,?_⟩
  intro y c a
  simp [seed,row] at a
  exact a.2

theorem guard (e : Bool) : Chain.Guard (Reach (seed e) PC) 6 := by
  simp only [Chain.Guard,table]
  exact ⟨10,by decide,by cases e <;> decide,by cases e <;> decide⟩

theorem wguard : Chain.Guard (WR (seed false)) 6 := by
  simp only [Chain.Guard,WR,walkTable]
  exact ⟨10,by decide,by decide,by decide⟩

variable {X : Type} {G H : Graph X} {v : X} {b k : Nat}

def Grid (G H : Graph X) :=
  (∀ x y, Reach G PC x y → Reach H PC x y) ∧
  ∃ S T : List X, S.Nodup ∧ T.Nodup ∧ S.length = 2 ∧ T.length = 2 ∧
    ∀ x y, (Reach H PC x y ∧ ¬Reach G PC x y) ↔ x ∈ S ∧ y ∈ T

theorem square : Grid (seed false) (seed true) := by
  simp only [Grid,table]
  exact ⟨by decide +kernel,[2,5],[1,8],by decide,by decide,rfl,rfl,by decide +kernel⟩

def Change (G H : Graph X) := ∃ s t,
  (∀ x y k, (x,y) ≠ (s,t) → (H x y k ↔ G x y k)) ∧
  (∀ k, G s t k ↔ k = 1) ∧ (∀ k, H s t k ↔ k = 3)

theorem edit : Change (seed false) (seed true) := by
  have m : ∀ (x y : V), (x,y) ≠ (3,1) →
      (row true x).filter (fun a => a.1 == y) = (row false x).filter (fun a => a.1 == y) := by
    decide +kernel
  refine ⟨3,1,?_,by simp [seed,row],by simp [seed,row]⟩
  intro x y c off
  have := congrArg (fun l => (y,c) ∈ l) (m x y off)
  simpa [seed] using this

theorem colours (e : Bool) : UniqueColour (seed e) ∧ Palette (seed e) 4 := by
  have a : ∀ (e : Bool) (x : V), (row e x).all (fun z =>
    z.2 < 4 && (row e x).all fun w => z.1 != w.1 || z.2 == w.2) = true := by decide
  constructor
  · intro x y c d h f
    have z := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp (a e x) (y,c) h)
    simpa using List.all_eq_true.mp z.2 (y,d) f
  · intro x y c h
    simpa using ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp (a e x) (y,c) h)).1

theorem next (hb : b < 2) : Port (Grow G v b 1) (inr 0) (1-b) := by
  refine ⟨by omega,?_,?_⟩
  · intro x c e
    generalize eq : (0 : Fin (1+1)) = i at e
    cases e <;> simp_all [Fin.ext_iff]
  · intro y c e
    generalize eq : (0 : Fin (1+1)) = i at e
    cases e <;> simp [Fin.ext_iff] at eq
    subst_vars
    rfl

theorem palette (p : Palette G 4) (hb : b < 2) : Palette (Grow G v b 1) 4 := by
  intro x y c e
  cases e with
  | old a => exact p _ _ _ a
  | start => decide
  | back => omega
  | next i hi => simp [ink,show i ≠ 1 by omega]; omega

theorem copyGrid (g : Grid G H) (p : Port G v b) (q : Port H v b) :
    Grid (Grow G v b 1) (Grow H v b 1) := by
  obtain ⟨mono,S,T,ds,dt,ls,lt,rect⟩ := g
  unfold Grid
  rw [relation (by decide : 1 ≤ 1) p,relation (by decide : 1 ≤ 1) q]
  refine ⟨?_,S.map inl,T.map inl,map_unique ds _ (by simp),map_unique dt _ (by simp),
    by simpa,by simpa,?_⟩
  · intro x y
    cases x <;> cases y <;> first | exact mono _ _ | exact id
  · intro x y
    cases x <;> cases y <;> simp [Chain.extend,rect]

theorem copyEdit (e : Change G H) : Change (Grow G v b 1) (Grow H v b 1) := by
  obtain ⟨s,t,off,old,new⟩ := e
  refine ⟨inl s,inl t,?_,fun k => growOld.trans (old k),fun k => growOld.trans (new k)⟩
  intro x y k ne
  cases x <;> cases y
  · exact growOld.trans ((off _ _ k (by rintro eq; simp at eq; simp [eq.1,eq.2] at ne)).trans growOld.symm)
  all_goals exact ⟨growOther (by simp),growOther (by simp)⟩

-- Explicit width-two completion of the seed.
def up (x : V) : List V :=
  match x.val with
  | 0 => [3,5]
  | 1 => [3]
  | 2 => [3,5]
  | 3 => []
  | 4 => [0]
  | 5 => [3]
  | 6 => [5]
  | 7 => [0,3]
  | 8 => [1,3]
  | 9 => [0,4]
  | _ => [5,6]

def rank (x : V) := [2,1,3,0,3,1,2,3,2,4,3][x.val]?.getD 0

theorem width (e : Bool) : Six.twLE (seed e) 2 := by
  have cs : ∀ x y z : V, y ∈ up x → z ∈ up x → y ≠ z → y ∈ up z ∨ z ∈ up y := by
    decide +kernel
  have edges : ∀ (e : Bool) (x : V), (row e x).all (fun a =>
    (up x).contains a.1 || (up a.1).contains x) = true := by decide
  refine ⟨⟨rank,up,by decide,by decide,?_,?_⟩⟩
  · rintro x y (⟨c,a⟩|⟨c,a⟩)
    · simpa [Six.Join] using List.all_eq_true.mp (edges e x) (y,c) a
    · simpa [Six.Join,or_comm] using List.all_eq_true.mp (edges e y) (x,c) a
  · exact fun x y z hy hz ne => (cs x y z hy hz ne).symm

theorem triangle (e : Bool) : ∃ x, Circuit (seed e) x 3 := by
  refine ⟨5,[5,6,10],some 1,?_,by decide,rfl,by decide⟩
  exact .step (c := 2) (by simp [seed,row]) trivial
    (.step (c := 0) (by simp [seed,row]) trivial (.step (by simp [seed,row]) trivial .nil))

theorem initialSize : Sizes.Census L (seed true) 6 3 0 := by
  have two (K) (hk : Kernel (seed true) PC K) : Sizes.card L K = 2 := by
    change (code K).length = 2
    have m := (edited K).mp hk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with a|a|a|a <;> rw [a] <;> rfl
  constructor
  · exact fun K hk => Nat.le_of_eq (two K hk)
  · intro j
    cases j with
    | zero =>
      have all : Sizes.layer L 2 0 (kernels L (seed true)) = kernels L (seed true) := by
        apply List.filter_eq_self.mpr
        exact fun K hk => decide_eq_true (two K ((kernels_mem L K).mp hk))
      change (yes 6 (Sizes.layer L 2 0 _)).length = _ ∧ (no 6 (Sizes.layer L 2 0 _)).length = _
      rw [all]
      have t : (kernels L (seed true)).length = 4 := initPath.2
      have a : (yes 6 (kernels L (seed true))).length = 2 := initPath.1
      have := partition 6 (kernels L (seed true))
      exact ⟨a,show (no 6 (kernels L (seed true))).length = 2 by omega⟩
    | succ j =>
      have emp : Sizes.layer L (0+2) (j+1) (kernels L (seed true)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro K hk
        simp only [decide_eq_true_eq,two K ((kernels_mem L K).mp hk)]
        omega
      simp [emp,yes,no,Sizes.D,show ¬ 2*(j+1) ≤ 1 by omega,show ¬ 2*(j+1) ≤ 0 by omega]

structure Valid (G : Graph X) : Prop where
  strong : Fibre.Strong G
  length : Uniform G 3
  proper : Good G PC
  unique : UniqueColour G
  pal : Palette G 4
  width : Six.twLE G 2
  tri : ∃ x, Circuit G x 3

theorem valid (e : Bool) : Valid (seed e) :=
  ⟨strong e,uniform e,proper e,(colours e).1,(colours e).2,width e,triangle e⟩

theorem Valid.step (g : Valid G) (hb : b < 2) : Valid (Grow G v b 1) := by
  obtain ⟨x,l,_,r,nd,len,pos⟩ := g.tri
  exact ⟨connect g.strong,keepLength g.length,keepGood (by decide) hb g.proper,
    keepUnique g.unique,palette g.pal hb,keepWidth g.width,
    inl x,_,_,liftRun inl Grow.old r,map_unique nd _ (by simp),by simpa,pos⟩

theorem Valid.self (g : Valid G) (x : X) (other : ∃ y, y ≠ x) : WReach G x x := by
  obtain ⟨y,ne⟩ := other
  obtain ⟨l,q,r,pos,_⟩ := g.strong x y ne.symm
  cases r with
  | nil => contradiction
  | @step a z c _ _ _ _ edge _ _ =>
    have nz : z ≠ x := by rintro rfl; exact asymmetric (by decide) g.length edge edge
    obtain ⟨l,p,s,_,nd⟩ := g.strong z x nz
    -- only this self-walk lemma needs the three-cycle bound
    have simple := simple_end.mp nd
    have len := g.length x _ ⟨x::l,_,.step edge trivial (by
      cases s with
      | nil => contradiction
      | step f _ t => exact .step f trivial t),
      List.nodup_cons.mpr ⟨simple.2,simple.1⟩,rfl,by simp⟩
    cases s with
    | nil => contradiction
    | @step _ w d _ l _ _ f _ t =>
      cases t with
      | nil => simp at len
      | @step _ u j _ l _ _ a3 _ t =>
        cases l with
        | cons => simp at len
        | nil =>
          cases t
          have cd := g.proper _ _ _ _ _ f (.step a3 trivial (.step edge trivial .nil)) nd
          have dj := g.proper _ _ _ _ _ a3 (.step edge trivial (.step f trivial .nil))
            (by simp_all; exact Ne.symm nd.1)
          exact ⟨[_,_,_],_,.step edge trivial (.step f cd (.step a3 dj .nil)),by simp⟩

structure Stage (M : Listing X) (G H : Graph X) (v : X) (b k : Nat) : Prop where
  size : M.items.length = 11+2*k
  before : Valid G
  after : Valid H
  recolour : Change G H
  gain : Grid G H
  same : WR G = WR H
  p : Port G v b
  q : Port H v b
  gp : Chain.Guard (Reach G PC) v
  gq : Chain.Guard (Reach H PC) v
  gw : Chain.Guard (WR G) v
  none : ∀ K, ¬ Kernel G PC K
  different : ∀ K, Kernel H PC K → ¬ WKernel G K
  paths : Tally M H v (Chain.counts 3 k)
  sizes : Sizes.Census M H v 3 k
  walks : WTally M G v (wc 3 k)

theorem start : Stage L (seed false) (seed true) 6 0 0 := by
  refine ⟨rfl,valid _,valid _,edit,square,?_,port _,port _,guard _,guard _,wguard,
    old,apart,initPath,initialSize,initWalk⟩
  funext x y
  apply propext
  simp [WR,walkTable]

theorem advance {M : Listing X} (s : Stage M G H v b k) :
    Stage (larger M 1) (Grow G v b 1) (Grow H v b 1) (inr 0) (1-b) (k+1) := by
  have hn : 1 ≤ 1 := by decide
  have nextG (R : X → X → Prop) :
      Chain.Guard (Chain.extend (Y := Fin 2) R v) (inr 0) :=
    Chain.nextGuard R v 0 1 (by decide)
  refine ⟨?_,s.before.step s.p.small,s.after.step s.q.small,copyEdit s.recolour,
    copyGrid s.gain s.p s.q,?_,next s.p.small,next s.q.small,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [larger,s.size,Nat.mul_succ,Nat.add_assoc]
  · rw [walkRelation hn s.p,walkRelation hn s.q,s.same]
  · rw [relation hn s.p]; exact nextG _
  · rw [relation hn s.q]; exact nextG _
  · rw [walkRelation hn s.p]; exact nextG _
  · exact fun J a => s.none _ ((update hn s.p s.gp J).mp a).1
  · exact fun J a w => s.different _ ((update hn s.q s.gq J).mp a).1
      ((walkUpdate hn s.p s.gw J).mp w).1
  · rw [Chain.counts]
    exact countStep hn s.q s.gq s.paths
  · exact Sizes.grow hn s.q (PeerReview.guardSafe s.gq) s.sizes
  · rw [wc]
    exact walkStep hn s.p s.gw s.walks

theorem build (k : Nat) :
    ∃ (X : Type) (M : Listing X) (G H : Graph X) (v : X) (b : Nat), Stage M G H v b k := by
  induction k with
  | zero => exact ⟨_,_,_,_,_,_,start⟩
  | succ k ih =>
    obtain ⟨X,M,G,H,v,b,s⟩ := ih
    exact ⟨_,_,_,_,_,_,advance s⟩

theorem numbers (k : Nat) : total 3 k = 2*fib (k+3) ∧ wt 3 k = fib (k+4) := by
  suffices t : total 3 k = 2*fib (k+3) ∧ wt 3 k = fib (k+4) ∧
      total 3 (k+1) = 2*fib (k+4) ∧ wt 3 (k+1) = fib (k+5) from ⟨t.1,t.2.1⟩
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨a,d,e,f⟩ := ih
    refine ⟨e,f,?_,?_⟩
    · change total 3 (k+2) = 2*(fib (k+4)+fib (k+3))
      rw [recurrence,e,a,show 3-2=1 by decide,Nat.one_mul,Nat.mul_add]
    · change wt 3 (k+2) = fib (k+5)+fib (k+4)
      rw [walkRecurrence,f,d,show 3-2=1 by decide,Nat.one_mul]

theorem family (k : Nat) :
    ∃ (X : Type) (M : Listing X) (G H : Graph X),
      M.items.length = 11+2*k ∧ Valid G ∧ Valid H ∧ Change G H ∧
      Grid G H ∧ Differences G H 4 ∧ WReach G = WReach H ∧
      countK M G = 0 ∧ countK M H = 2*fib (k+3) ∧
      walkCount M G = fib (k+4) ∧ walkCount M H = fib (k+4) ∧
      (∀ r, Sizes.countAt M H r = if r ≤ k+2 then Sizes.number 3 k (k+2-r) else 0) ∧
      (∀ r, (∃ K, Kernel H PC K ∧ Sizes.card M K = r) ↔ 1+(k+2)/2 ≤ r ∧ r ≤ k+2) ∧
      Sizes.countAt M H (k+2) = 4 ∧
      ∀ K, Kernel H PC K → ¬ WKernel G K := by
  obtain ⟨X,M,G,H,v,b,s⟩ := build k
  have we : WKernel G = WKernel H := congrArg Blocks.All s.same
  have w := s.walks.2.trans (numbers k).2
  refine ⟨X,M,G,H,s.size,s.before,s.after,s.recolour,s.gain,?_,?_,?_,
    s.paths.2.trans (numbers k).1,w,?_,Sizes.exactAt s.sizes,Sizes.support (by decide) s.sizes,?_,s.different⟩
  · obtain ⟨_,S,T,ds,dt,ls,lt,rect⟩ := s.gain
    obtain ⟨nd,len,mem⟩ := gridSpec S T ds dt
    exact ⟨_,nd,by rw [len,ls,lt],fun x y => (mem x y).trans (rect x y).symm⟩
  · funext x y
    apply propext
    by_cases h : x = y
    · subst y
      have ex : ∃ z, z ≠ x := by
        obtain ⟨z,ne,_⟩ := s.gp
        by_cases hx : x = v
        · exact ⟨z,by rwa [hx]⟩
        exact ⟨v,Ne.symm hx⟩
      exact iff_of_true (s.before.self _ ex) (s.after.self _ ex)
    · have e := congrFun (congrFun s.same x) y
      simpa [WR,h] using (Iff.of_eq e)
  · have empty : kernels M G = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun K m => s.none K ((kernels_mem M K).mp m))
    exact congrArg List.length empty
  · unfold walkCount walkList
    rw [← we]
    exact w
  · rw [Sizes.exactAt s.sizes,if_pos (Nat.le_refl _),Nat.sub_self,Sizes.top 3 k (by decide)]
    change 4*1^k = 4
    simp

theorem Valid.geometry (g : Valid G) (M : Listing X) :
    Six.undirectedGirth G 3 ∧ Six.Wagner G ∧ ¬ Six.twLE G 1 ∧
    ∀ x y i j, G x y i → ¬G y x j := by
  obtain ⟨x,l,q,r,nd,len,pos⟩ := g.tri
  have a := Six.symmetricRun r
  exact ⟨⟨by decide,⟨x,l,q,a,nd,len,pos⟩,fun _ _ le _ => le⟩,
    planeCert M x g.width,lowerWidth (Six.cycleCore a (by omega) nd),
    fun _ _ _ _ => asymmetric (by decide) g.length⟩
end Tri
#print axioms Tri.family
