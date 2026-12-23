import WalkEdit
namespace Amp
open Stretch Stretch.Pairs Stretch.Six Stretch.Obstruction Sum J E V Label
open scoped Classical
noncomputable section
variable {X : Type} {G H : Graph X} {v : X} {b' n h k : Nat} {hl : 4 ≤ h}

def WR (G : Graph X) (x y : X) := x ≠ y ∧ WReach G x y
theorem viaPath {x y : X} (p : Reach G PC x y) : WR G x y := by
  have ne : x ≠ y := by rintro rfl; exact Fibre.irreflexive p
  obtain ⟨l,q,r,n,_⟩ := p
  exact ⟨ne,l,q,r,n⟩

theorem walkRelation (hn : 1 ≤ n) (port : Port G v b') :
    WR (Grow G v b' n) = Chain.extend (Y := Fin (n+1)) (WR G) v := by
  funext i j
  apply propext
  constructor
  · rintro ⟨neq,l,q,run,pos⟩
    cases run with
    | nil => contradiction
    | step e ok tail =>
      cases e with
      | old f =>
        obtain ⟨ys,y,rfl,rfl,r⟩ := project port tail (by rintro rfl; rw [port.into _ _ f])
        exact ⟨by simpa using neq, _::ys,q,.step f ok r,by simp⟩
      | start =>
        cases j with
        | inl y => have eq := blocked port tail; subst y; contradiction
        | inr => exact (show v = v from rfl)
      | next i hi =>
        cases j with
        | inl => exact blocked port tail
        | inr => exact fun eq => neq (congrArg inr eq)
      | back =>
        cases j with
        | inl => exact blocked port (Run.step Grow.back ok tail)
        | inr => exact fun eq => neq (congrArg inr eq)
  · cases i <;> cases j
    · rintro ⟨ne,l,q,r,pos⟩
      exact ⟨by simpa using ne,_,q,liftRun inl Grow.old r,by simpa⟩
    all_goals intro h'; apply viaPath; rw [relation hn port]; exact h'

theorem walkAsRel {K : X → Prop} :
    WKernel G K ↔ Chain.Kernel (WR G) K :=
  ⟨fun w => ⟨w.indep,fun x => w.abs x trivial⟩,
   fun w => ⟨fun _ _ => trivial,w.1,fun x _ => w.2 x⟩⟩

theorem walkUpdate (hn : 1 ≤ n) (port : Port G v b') (guard : Chain.Guard (WR G) v)
    (J : Pt X n → Prop) :
    WKernel (Grow G v b' n) J ↔ WKernel G (fun x => J (inl x)) ∧
      Chain.Choice (J (inl v)) (fun i => J (inr i)) := by
  rw [walkAsRel,walkRelation hn port,Chain.step guard 0,walkAsRel]

def walkList (L : Listing X) (G : Graph X) :=
  (subsets L.items).filter fun K => decide (WKernel G K)
def walkCount (L : Listing X) (G : Graph X) := (walkList L G).length
theorem listMem (L : Listing X) (K : X → Prop) :
    K ∈ walkList L G ↔ WKernel G K := by simp [walkList,subsets_mem,L.full]
theorem listUnique (L : Listing X) (G : Graph X) : (walkList L G).Nodup :=
  (subsets_unique L.unique).sublist List.filter_sublist

def wc (h : Nat) : Nat → Nat × Nat
 | 0 => (1,h-1)
 | k+1 => ((wc h k).2,(wc h k).1 + (h-2)*(wc h k).2)
def wt (h k : Nat) := (wc h k).1 + (wc h k).2
theorem walkRecurrence (h k : Nat) : wt h (k+2) = (h-2)*wt h (k+1)+wt h k := by
  simp only [wt,wc,Nat.mul_add]
  omega

def WTally (L : Listing X) (G : Graph X) (v : X) (p : Nat × Nat) :=
  (yes v (walkList L G)).length = p.1 ∧ walkCount L G = p.1 + p.2

theorem walkStep (hn : 1 ≤ n) (port : Port G v b') (guard : Chain.Guard (WR G) v)
    {L : Listing X} {p : Nat × Nat} (old : WTally L G v p) :
    WTally (larger L n) (Grow G v b' n) (inr 0) (p.2,p.1+n*p.2) := by
  let M := larger L n
  let H := Grow G v b' n
  let l := walkList L G
  have nd : l.Nodup := listUnique L G
  have tot : (yes v l).length = p.1 := old.1
  have rest : (no v l).length = p.2 := by
    have a : l.length = p.1 + p.2 := old.2
    have := partition v l
    omega
  constructor
  · have d : (yes (inr 0) (walkList M H)).Nodup :=
      (listUnique M H).sublist List.filter_sublist
    let f : (X → Prop) → Pt X n → Prop := fun K => add K 0
    have d' : ((no v l).map f).Nodup := map_unique (nd.sublist List.filter_sublist) _
      (fun _ _ _ _ eq => funext fun x => congrFun eq (inl x))
    have sz := size_eq d d' (by
      intro J
      simp only [yes,List.mem_filter,decide_eq_true_eq,listMem,H,
        walkUpdate hn port guard,List.mem_map,no,l]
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
  · have sz := size_eq (listUnique M H) (allUnique n v nd) (by
      intro J
      simp only [listMem,H,walkUpdate hn port guard,List.mem_flatMap,l,liftSpec]
      constructor
      · rintro ⟨k,ch⟩; exact ⟨_,k,rfl,ch⟩
      · rintro ⟨_,k,rfl,ch⟩; exact ⟨k,ch⟩)
    rw [totals,tot,rest,Nat.add_mul,Nat.one_mul] at sz
    change (walkList M H).length = p.2 + (p.1+n*p.2)
    omega

variable {d : Plan}
def target (x : V d) := x = j c ∨ tag x = R
def confined (x : V d) (prev : Option Nat) :=
  tag x = R ∨ (x = j c ∧ prev = some 1)
theorem trap {x z : V d} {l p' o} (run : Run (Arc6 d) PC p' x l z o)
    (inR : confined x p') : target z := by
  induction run with
  | nil => exact inR.elim Or.inr (fun e => .inl e.1)
  | step e ok _ ih =>
    apply ih
    cases e with
    | cb =>
      rcases inR with h|⟨_,rfl⟩
      · contradiction
      · exact (ok rfl).elim
    | ba => simp [confined,tag,jl] at inR
    | beginC f => cases f <;> simp [confined,tag,src,el,jl] at inR ⊢
    | next f i hi => exact .inl (inR.resolve_right (by simp))
    | finish f =>
      cases f <;> simp [confined,tag,el,jl,dst,last] at inR ⊢

theorem everyone {x y : V (family h hl)} (ty : target y) (ne : x ≠ y) :
    WR (Arc6 _) x y := by
  rcases ty with rfl|yr
  · exact ⟨ne,toC _ x ne⟩
  by_cases xp : tag x = P
  · obtain ⟨i,hi,rfl⟩ := tagM x p xp
    obtain ⟨l,hl',rfl⟩ := tagM y r yr
    let d := family h hl
    have L := ((suffixLeg p i hi).trip.add (fullLeg d t (by decide)).trip (by decide))
    have B' := (ba (d := d)).trip.add (fullLeg d w (by decide)).trip (by decide)
    obtain ⟨_,lastPart⟩ := headLeg r l hl'
    exact ⟨ne,((L.add B' (by decide)).add lastPart.trip (by decide)).walk⟩
  have wp := viaPath (reachR yr xp ne)
  unfold WR at wp
  rw [← (initialEdit h hl).walks] at wp
  exact wp

def single (x : X) := fun y => y = x

theorem initialKernels (K : V (family h hl) → Prop) :
    WKernel (Arc6 _) K ↔ ∃ y, target y ∧ single y = K := by
  constructor
  · intro wk
    have hit : ∃ y, K y ∧ target y := by
      by_cases sel : K (anchor _)
      · exact ⟨_,sel,.inr rfl⟩
      obtain ⟨y,ky,_,_,_,run,_⟩ := wk.abs _ trivial sel
      exact ⟨_,ky,trap run (.inl rfl)⟩
    obtain ⟨y,ky,ty⟩ := hit
    refine ⟨_,ty,?_⟩
    funext x
    apply propext
    exact ⟨by rintro rfl; exact ky,fun kx => Classical.byContradiction fun ne =>
      wk.indep x y kx ky (everyone ty ne)⟩
  · rintro ⟨y,ty,rfl⟩
    refine ⟨fun _ _ => trivial,?_,fun _ _ ne => ⟨y,rfl,everyone ty ne⟩⟩
    rintro _ _ rfl rfl e
    exact e.1 rfl

theorem walkGuard (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    Chain.Guard (WR (Arc6 d)) (anchor d) := by
  let d := family h hl
  have ne : d.k r ≠ 0 := by simp [d,family,offset]; omega
  have dif : endOf d r ≠ anchor d := by simp [anchor,endOf]; exact Ne.symm ne
  refine ⟨_,dif,everyone (.inr rfl) dif.symm,?_⟩
  rintro y ⟨_,l,q,run,pos⟩
  by_cases eq : y = anchor d
  · exact .inl eq
  · exact .inr (everyone (trap run (.inl rfl)) (Ne.symm eq))

theorem firstCount (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    WTally (listAll d) (Arc6 d) (anchor d) (wc h 0) := by
  let d := family h hl
  let L := listAll d
  let v := anchor d
  let Z := walkList L (Arc6 d)
  have nd := listUnique L (Arc6 d)
  constructor
  · have uniq : (yes v Z).Nodup := nd.sublist List.filter_sublist
    have len := size_eq uniq (show [single v].Nodup by simp) (by
      intro K
      simp only [yes,Z,List.mem_filter,listMem,decide_eq_true_eq,List.mem_singleton]
      rw [show WKernel (Arc6 d) K ↔ _ from initialKernels (h := h) (hl := hl) K]
      constructor
      · rintro ⟨⟨y,_,rfl⟩,eq⟩
        change v = y at eq
        rw [eq]
      · rintro rfl
        exact ⟨⟨v,.inr rfl,rfl⟩,rfl⟩)
    exact len
  · let menu : List (V d) := j c :: row d r
    have spec := sectionSpec (d := d) r (d.k r+1) (Nat.le_refl _)
    have un : menu.Nodup := List.nodup_cons.mpr ⟨spec.2.2.1 c,spec.2.1⟩
    have uniq : (menu.map single).Nodup := map_unique un _ (by
      intro x _ y _ eq
      exact (congrFun eq x).mp rfl)
    have len := size_eq nd uniq (by
      intro K
      simp only [listMem,List.mem_map,menu,List.mem_cons,rowTag]
      rw [show WKernel (Arc6 d) K ↔ _ from initialKernels (h := h) (hl := hl) K]
      exact Iff.rfl)
    rw [List.length_map,List.length_cons,show (row d r).length = d.k r+1 from spec.1] at len
    change Z.length = 1 + (h-1)
    change Z.length = h-2+1+1 at len
    omega

theorem countBuild (h : Nat) (hl : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X) (v : X) (b : Nat) (s t : X),
      Stage L G H v b h k ∧ DetourEdit G H s t ∧ s ≠ v ∧ t ≠ v ∧
      Clash G H ∧ Free G v ∧ Chain.Guard (WR G) v ∧ WTally L G v (wc h k) := by
  induction k with
  | zero =>
    let d := family h hl
    refine ⟨_,_,_,_,_,_,_,_,start h hl,initialEdit h hl,?_,?_,initialClash h hl,?_,
      walkGuard h hl,firstCount h hl⟩
    · simp [pivot,endOf,anchor]
    · simp [anchor]
    · exact ⟨_,walkKernel d,by simp [anchor]⟩
  | succ k ih =>
    obtain ⟨X,L,G,H,v,b,s,t,stage,ed,sv,tv,cl,fr,guard,cnt⟩ := ih
    obtain ⟨n,rfl⟩ : ∃ n, h = n+2 := ⟨h-2,by omega⟩
    have hn : 2 ≤ n := by omega
    refine ⟨_,_,_,_,_,_,_,_,advance hn stage,ed.grow sv tv,by simp,by simp,
      cl.more hn stage.newPort stage.newGuard,fr.more hn stage.port,?_,?_⟩
    · rw [walkRelation (Nat.le_trans (by decide : 1 ≤ 2) hn) stage.port]
      exact Chain.nextGuard _ _ _ ⟨1,by omega⟩ (by simp [Fin.ext_iff])
    · exact walkStep (Nat.le_trans (by decide : 1 ≤ 2) hn) stage.port guard cnt

theorem exactBoth (h : Nat) (hl : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 6*h-7+(h-1)*k ∧ Restricted G h ∧ Restricted H h ∧
      Edit G H ∧ Locality G H h ∧ Differences G H ((2*h-3)*(h-1)) ∧
      countK L G = 0 ∧ countK L H = total h k ∧
      (h-1)*(h-2)*(h-2)^k ≤ countK L H ∧ WalkStable G H ∧
      walkCount L G = wt h k ∧ walkCount L H = wt h k := by
  obtain ⟨X,L,G,H,v,b,s,t,a,d,_,_,cl,⟨K,wk,_⟩,_,tally⟩ := countBuild h hl k
  refine ⟨X,L,G,H,a.size,a.shape.finish hl L a.unique a.pal a.good,
    (a.shape.copy a.edited).finish hl L (editedUnique a.edited a.unique) a.newPal a.newGood,
    a.edited,a.delta,exactDelta a.delta,?_,a.tally.2,?_,⟨d.walks,d.kernels,⟨K,wk⟩,?_⟩,tally.2,?_⟩
  · have empty : kernels L G = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun J m => a.absent ⟨J,(kernels_mem L J).mp m⟩)
    exact congrArg List.length empty
  · rw [a.tally.2]
    exact Nat.le_trans (Chain.lower h k) (Nat.le_add_left _ _)
  · intro J valid both
    obtain ⟨x,y,jx,jy,ne,r⟩ := cl J valid
    rw [d.walks] at r
    exact both.indep x y jx jy ⟨ne,r⟩
  · have eq := size_eq (listUnique L H) (listUnique L G) (by
      intro J; rw [listMem,listMem,d.kernels])
    exact eq.trans tally.2

theorem both77 :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 77 ∧ Restricted G 4 ∧ Restricted H 4 ∧
      Edit G H ∧ Differences G H 15 ∧ countK L G = 0 ∧
      countK L H = 395508969 ∧ WalkStable G H ∧
      walkCount L G = 186444716 ∧ walkCount L H = 186444716 := by
  obtain ⟨X,L,G,H,sz,g,f,e,_,delta,a,b,_,st,c,d⟩ := exactBoth 4 (by decide) 20
  have num : total 4 20 = 395508969 := by decide +kernel
  have walks : wt 4 20 = 186444716 := by decide +kernel
  exact ⟨X,L,G,H,sz,g,f,e,delta,a,b.trans num,st,c.trans walks,d.trans walks⟩
end
end Amp

#print axioms Amp.initialKernels
#print axioms Amp.walkRecurrence
#print axioms Amp.exactBoth
#print axioms Amp.both77
