import Results

/- Positive walks keep the colour condition of Stretch.Reach but omit Nodup.
Independence is tested only between distinct selected vertices. -/
namespace Amp
open Stretch Stretch.Pairs Stretch.Six Sum
variable {X : Type} {G H : Graph X} {s t v x y z : X} {b n h k : Nat}

def WReach (G : Graph X) (x y : X) :=
  ∃ xs q, Run G PC none x xs y q ∧ xs ≠ []

def WKernel (G : Graph X) := Blocks.All (fun x y => x ≠ y ∧ WReach G x y)

-- The recoloured arc s -> t changes from 2 to 0. The return at t is
-- allowed after a 2 and ends in 0. Its two ends are not compared.
structure DetourEdit (G H : Graph X) (s t : X) : Prop where
  ne : s ≠ t
  off : ∀ x y c, (x,y) ≠ (s,t) → (H x y c ↔ G x y c)
  old : ∀ c, G s t c ↔ c = 2
  new : ∀ c, H s t c ↔ c = 0
  entry : ∀ u c, G u s c → c ≠ 0 ∧ c ≠ 2
  exit : ∀ w c, G t w c → c ≠ 0
  back : ∃ l, Run G PC (some 2) t l t (some 0)

namespace DetourEdit
variable {l : List X} {p q : Option Nat}

theorem appendRun {l' r} (f : Run G PC p x l y q) (g : Run G PC q y l' z r) :
    Run G PC p x (l ++ l') z r := by
  induction f with
  | nil => exact g
  | step e fit _ ih => exact .step e fit (ih g)

def Ready (s x : X) (p : Option Nat) :=
  x = s → OK PC p 0 ∧ OK PC p 2

theorem ready (d : DetourEdit G H s t) {c} (e : G x y c) : Ready s y (some c) := by
  rintro rfl
  exact d.entry _ _ e

theorem keep (d : DetourEdit G H s t) (r : Run G PC p x l z q) {p'}
    (inOK : Ready s x p') (atT : p = p' ∨ (x = t ∧ p' = some 0)) :
    ∃ q', Run H PC p' x l z q' := by
  induction r generalizing p' with
  | nil => exact ⟨_,.nil⟩
  | @step x y c prev l z q e fit _ ih =>
    by_cases same : (x,y) = (s,t)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      obtain ⟨_,tail⟩ := ih (p' := some 0) (fun eq => (d.ne eq.symm).elim) (.inr ⟨rfl,rfl⟩)
      exact ⟨_,.step ((d.new 0).mpr rfl) (inOK rfl).1 tail⟩
    · obtain ⟨_,tail⟩ := ih (d.ready e) (.inl rfl)
      refine ⟨_,.step ((d.off _ _ _ same).mpr e) ?_ tail⟩
      rcases atT with rfl|⟨rfl,rfl⟩
      · exact fit
      · exact Ne.symm (d.exit _ _ e)

-- Replacing every occurrence, even in walks using the edit more than once.
theorem restore (d : DetourEdit G H s t) (r : Run H PC p x l z q) (ok : Ready s x p) :
    ∃ l', Run G PC p x l' z q ∧ (l ≠ [] → l' ≠ []) := by
  induction r with
  | nil => exact ⟨[],.nil,id⟩
  | @step x y c prev l z q e fit _ ih =>
    by_cases same : (x,y) = (s,t)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      obtain rfl := (d.new _).mp e
      obtain ⟨_,tail,_⟩ := ih (fun eq => (d.ne eq.symm).elim)
      obtain ⟨_,back⟩ := d.back
      exact ⟨_,.step ((d.old 2).mpr rfl) (ok rfl).2 (appendRun back tail),by simp⟩
    · have f := (d.off _ _ _ same).mp e
      obtain ⟨_,tail,_⟩ := ih (d.ready f)
      exact ⟨_,.step f fit tail,by simp⟩

theorem walks (d : DetourEdit G H s t) : WReach G = WReach H := by
  funext a b
  apply propext
  constructor
  · rintro ⟨_,_,run,pos⟩
    obtain ⟨_,r⟩ := d.keep run (p' := none) (fun _ => ⟨trivial,trivial⟩) (.inl rfl)
    exact ⟨_,_,r,pos⟩
  · rintro ⟨_,_,run,pos⟩
    obtain ⟨_,r,n⟩ := d.restore run (fun _ => ⟨trivial,trivial⟩)
    exact ⟨_,_,r,n pos⟩

theorem kernels (d : DetourEdit G H s t) : WKernel G = WKernel H := by
  unfold WKernel
  rw [d.walks]

theorem grow (d : DetourEdit G H s t) (sv : s ≠ v) (tv : t ≠ v) :
    DetourEdit (Grow G v b n) (Grow H v b n) (inl s) (inl t) := by
  refine ⟨by simpa using d.ne,?_,fun c => growOld.trans (d.old c),fun c => growOld.trans (d.new c),
    ?_,?_,?_⟩
  · intro x y c neq
    cases x <;> cases y
    · exact growOld.trans ((d.off _ _ c (by rintro eq; simp at eq; simp [eq.1,eq.2] at neq)).trans growOld.symm)
    all_goals exact ⟨growOther (by simp),growOther (by simp)⟩
  · intro x c e
    cases e with
    | old a => exact d.entry _ _ a
    | back => exact (sv rfl).elim
  · intro y c e
    cases e with
    | old a => exact d.exit _ _ a
    | start => exact (tv rfl).elim
  · obtain ⟨_,r⟩ := d.back
    exact ⟨_,liftRun inl Grow.old r⟩
end DetourEdit
end Amp

namespace Amp
open Stretch Stretch.Pairs Stretch.Six Stretch.Obstruction Sum
open J E V Label
variable {X : Type} {G H : Graph X} {v : X} {b' n h k : Nat}

theorem initialEdit (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    DetourEdit (Arc6 d) (changed d) (pivot d) (j c) := by
  let d := family h hl
  obtain ⟨_,off,old,new⟩ := oneArc d
  refine ⟨by simp [pivot,endOf],off,old,new,?_,fun _ _ => exitC,?_⟩
  · intro x col e
    rw [pivotIncoming e]
    decide
  · have T := ((cb (d := d)).trip.add ba.trip (by decide)).add
      (fullLeg d w (by decide)).trip (by decide)
    obtain ⟨_,run,_⟩ := T (some 2) (by exact (show (2:Nat) ≠ 1 by decide))
    exact ⟨_,run⟩

-- Even after the edit, every simple-path kernel contains two members
-- connected by a proper walk in the old graph.
def Clash (G H : Graph X) :=
  ∀ K, Kernel H PC K → ∃ x y, K x ∧ K y ∧ x ≠ y ∧ WReach G x y

theorem initialClash (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    Clash (Arc6 d) (changed d) := by
  let d := family h hl
  dsimp only
  intro K hK
  obtain ⟨x,y,hx,hy,rfl⟩ := (classify K).mp hK
  refine ⟨x,y,.inl rfl,.inr rfl,by intro eq; rw [eq,hy] at hx; contradiction,?_⟩
  obtain ⟨i,hi,rfl⟩ := tagM x p hx
  obtain ⟨l,hl',rfl⟩ := tagM y r hy
  have L := ((suffixLeg p i hi).trip.add (fullLeg d t (by decide)).trip (by decide))
  have R' := (ba (d := d)).trip.add (fullLeg d w (by decide)).trip (by decide)
  obtain ⟨_,lastPart⟩ := headLeg r l hl'
  exact ((L.add R' (by decide)).add lastPart.trip (by decide)).walk

theorem Clash.more (conflict : Clash G H) (hn : 2 ≤ n) (port : Port H v b')
    (guard : Chain.Guard (Reach H PC) v) :
    Clash (Grow G v b' n) (Grow H v b' n) := by
  intro J K
  obtain ⟨x,y,hx,hy,ne,l,o,run,pos⟩ := conflict _ ((update (Nat.le_trans (by decide : 1 ≤ 2) hn) port guard J).mp K).1
  exact ⟨inl x,inl y,hx,hy,by simpa using ne,_,o,liftRun inl Grow.old run,by simpa⟩

-- A walk kernel omitting the next port can always be extended to
-- another one omitting the following port.
def Free (G : Graph X) (v : X) := ∃ K, WKernel G K ∧ ¬K v

theorem Free.more (fr : Free G v) (hn : 2 ≤ n) (port : Port G v b') :
    Free (Grow G v b' n) (inr 0) := by
  obtain ⟨K,wk,miss⟩ := fr
  let i : Fin (n+1) := ⟨1,by omega⟩
  refine ⟨add K i,⟨fun _ _ => trivial,?_,?_⟩,by simp [add,i,Fin.ext_iff]⟩
  · rintro a' d' ka kd ⟨ne,l,o,run,pos⟩
    cases a' with
    | inl u' =>
      have nv : u' ≠ v := by rintro rfl; exact miss ka
      obtain ⟨ys,y,rfl,rfl,r'⟩ := project port run (fun eq => (nv eq).elim)
      exact wk.indep u' y ka kd ⟨by simpa using ne,ys,o,r',by simpa using pos⟩
    | inr j' =>
      cases d' with
      | inl y =>
        have eq := blocked port run
        subst y; exact miss kd
      | inr l' =>
        change j' = i at ka
        change l' = i at kd
        exact ne (congrArg inr (ka.trans kd.symm))
  · intro x _ hx
    cases x with
    | inl a' =>
      obtain ⟨y,ky,ne,l,o,run,pos⟩ := wk.abs a' trivial hx
      exact ⟨inl y,ky,by simpa using ne,_,o,liftRun inl Grow.old run,by simpa⟩
    | inr j' =>
      have ne : j' ≠ i := hx
      have path : Reach (Grow G v b' n) PC (inr j') (inr i) := by
        rw [relation (Nat.le_trans (by decide : 1 ≤ 2) hn) port]
        exact ne
      obtain ⟨l,o,run,pos,_⟩ := path
      exact ⟨inr i,rfl,by simpa using ne,l,o,run,pos⟩
end Amp

namespace Amp
open Stretch Stretch.Pairs Stretch.Six Sum
theorem walkBuild (h : Nat) (hl : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X) (v : X) (b : Nat) (s t : X),
      Stage L G H v b h k ∧ DetourEdit G H s t ∧ s ≠ v ∧ t ≠ v ∧
      Clash G H ∧ Free G v := by
  induction k with
  | zero =>
    let d := family h hl
    refine ⟨_,_,_,_,_,_,_,_,start h hl,initialEdit h hl,?_,?_,initialClash h hl,?_⟩
    · simp [pivot,endOf,anchor]
    · simp [anchor]
    · exact ⟨_,walkKernel d,by simp [anchor]⟩
  | succ k ih =>
    obtain ⟨X,L,G,H,v,b,s,t,stage,ed,sv,tv,cl,fr⟩ := ih
    obtain ⟨n,rfl⟩ : ∃ n, h = n+2 := ⟨h-2,by omega⟩
    have hn : 2 ≤ n := by omega
    exact ⟨_,_,_,_,_,_,_,_,advance hn stage,ed.grow sv tv,by simp,by simp,
      cl.more hn stage.newPort stage.newGuard,fr.more hn stage.port⟩

def WalkStable (G H : Graph X) : Prop :=
    WReach G = WReach H ∧ WKernel G = WKernel H ∧ (∃ K, WKernel G K) ∧
      ∀ K, Kernel H PC K → ¬WKernel H K

theorem exponentialWalkStable (h : Nat) (hl : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 6*h-7+(h-1)*k ∧ Restricted G h ∧ Restricted H h ∧
      Edit G H ∧ Locality G H h ∧ Differences G H ((2*h-3)*(h-1)) ∧
      countK L G = 0 ∧ countK L H = total h k ∧
      (h-1)*(h-2)*(h-2)^k ≤ countK L H ∧ WalkStable G H := by
  obtain ⟨X,L,G,H,v,b,s,t,a,d,_,_,cl,K,wk,_⟩ := walkBuild h hl k
  refine ⟨X,L,G,H,a.size,a.shape.finish hl L a.unique a.pal a.good,
    (a.shape.copy a.edited).finish hl L (editedUnique a.edited a.unique) a.newPal a.newGood,
    a.edited,a.delta,exactDelta a.delta,?_,a.tally.2,?_,d.walks,d.kernels,⟨K,wk⟩,?_⟩
  · have empty : kernels L G = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun J m => a.absent ⟨J,(kernels_mem L J).mp m⟩)
    exact congrArg List.length empty
  · rw [a.tally.2]
    exact Nat.le_trans (Chain.lower h k) (Nat.le_add_left _ _)
  · intro J valid both
    obtain ⟨x,y,jx,jy,ne,r⟩ := cl J valid
    rw [d.walks] at r
    exact both.indep x y jx jy ⟨ne,r⟩

theorem stable77 :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 77 ∧ Restricted G 4 ∧ Restricted H 4 ∧
      Edit G H ∧ Differences G H 15 ∧ countK L G = 0 ∧
      countK L H = 395508969 ∧ WalkStable G H := by
  obtain ⟨X,L,G,H,sz,g,f,e,_,delta,a,b,_,st⟩ := exponentialWalkStable 4 (by decide) 20
  have num : total 4 20 = 395508969 := by decide +kernel
  exact ⟨X,L,G,H,sz,g,f,e,delta,a,b.trans num,st⟩
end Amp

#print axioms Amp.DetourEdit.walks
#print axioms Amp.DetourEdit.kernels
#print axioms Amp.exponentialWalkStable
#print axioms Amp.stable77
