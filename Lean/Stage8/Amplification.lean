import Local
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum
variable {X : Type} {G H : Graph X} {v : X} {b n h k : Nat}

structure Shape (G : Graph X) (h : Nat) : Prop where
  strong : Fibre.Strong G
  existsCycle : ∃ x, Circuit G x h
  uniform : Uniform G h
  bipartite : h%2=0 → Bipartite G
  cores : MinCore G h
  width : twLE G 2

theorem Shape.copy (s : Shape G h) (e : Edit G H) : Shape H h := by
  have same := sameArcs e
  have adj := sameAdj e
  constructor
  · intro x y ne
    obtain ⟨l,_,r,pos,nd⟩ := s.strong x y ne
    obtain ⟨_,r'⟩ := recode same r none
    exact ⟨_,_,r',pos,nd⟩
  · obtain ⟨x,l,_,r,nd,len,pos⟩ := s.existsCycle
    obtain ⟨_,r'⟩ := recode same r none
    exact ⟨_,_,_,r',nd,len,pos⟩
  · rintro x m ⟨l,_,r,nd,len,pos⟩
    obtain ⟨_,r'⟩ := recode (fun a b => (same a b).symm) r none
    exact s.uniform x m ⟨_,_,r',nd,len,pos⟩
  · intro ev
    obtain ⟨f,ok⟩ := s.bipartite ev
    refine ⟨f,fun x y c a => ?_⟩
    obtain ⟨_,g⟩ := (same _ _).mpr ⟨_,a⟩
    exact ok _ _ _ g
  · have old := s.cores
    unfold MinCore Core at old ⊢
    rwa [← adj]
  · obtain ⟨D⟩ := s.width
    exact ⟨⟨D.rank,D.up,D.size,D.down,by rw [← adj]; exact D.edge,D.clique⟩⟩

theorem Shape.grow (s : Shape G (n+2)) : Shape (Grow G v b n) (n+2) := by
  refine ⟨connect s.strong,?_,keepLength s.uniform,fun ev => keepSide ev (s.bipartite ev),
    stepCore s.cores,keepWidth s.width⟩
  obtain ⟨x,l,_,r,nd,len,pos⟩ := s.existsCycle
  exact ⟨inl x,_,_,liftRun inl Grow.old r,map_unique nd _ (by simp),by simpa,pos⟩

structure Restricted (G : Graph X) (h : Nat) : Prop extends Shape G h where
  unique : UniqueColour G
  palette : Palette G 3
  proper : Good G PC
  oriented : ∀ x y i j, G x y i → ¬G y x j
  girth : undirectedGirth G h
  planar : Wagner G
  widthExact : ¬twLE G 1

theorem Shape.finish (s : Shape G h) (hl : 4 ≤ h) (L : Listing X)
    (uniq : UniqueColour G) (pal : Palette G 3) (good : Good G PC) : Restricted G h := by
  obtain ⟨x,c⟩ := s.existsCycle
  obtain ⟨l,_,r,nd,len,pos⟩ := c
  have sym := symmetricRun r
  refine ⟨s,uniq,pal,good,fun _ _ _ _ => asymmetric (by omega) s.uniform,
    ⟨by omega,⟨_,_,_,sym,nd,len,pos⟩,?_⟩,planeCert L x s.width,
    lowerWidth (cycleCore sym (by omega) nd)⟩
  rintro y m hm ⟨ys,_,run,dy,rfl,_⟩
  exact s.cores ys (cycleCore run hm dy)

structure Stage (L : Listing X) (G H : Graph X) (v : X) (b h k : Nat) : Prop where
  size : L.items.length = 6*h-7+(h-1)*k
  shape : Shape G h
  unique : UniqueColour G
  pal : Palette G 3
  good : Good G PC
  edited : Edit G H
  newPal : Palette H 3
  newGood : Good H PC
  delta : Locality G H h
  port : Port G v b
  newPort : Port H v b
  guard : Chain.Guard (Reach G PC) v
  newGuard : Chain.Guard (Reach H PC) v
  absent : ¬∃ K, Kernel G PC K
  tally : Tally L H v (Chain.counts h k)

theorem start (h : Nat) (hl : 4 ≤ h) :
    let d := family h hl
    Stage (listAll d) (Arc6 d) (changed d) (anchor d) (beta d) h 0 := by
  let d := family h hl
  have a := result h hl
  have shp : Shape (Arc6 d) h := ⟨strong d,⟨_,hasCycle h hl⟩,
    fun x _ => uniform h hl x,evenBipartite h hl,girthBound h hl,(widthTwo h hl).1⟩
  refine ⟨by simpa using order h hl,shp,unique d,a.1,proper h hl,
    ⟨pivot d,V.j J.c,(oneArc d).2⟩,(changedGood h hl).2,(changedGood h hl).1,
    startLocal h hl,initialPort d,editedPort d,?_,?_,noKernel d,seedTally h hl⟩
  · exact seedGuard (fun _ _ => id) (fun _ => bound)
  · exact seedGuard (fun _ _ => increased)
      (fun _ path => unchangedBound (e := E.r) (.inr rfl) rfl path)

theorem advance {L : Listing X} (hn : 2 ≤ n) (s : Stage L G H v b (n+2) k) :
    Stage (larger L n) (Grow G v b n) (Grow H v b n) (inr 0) b (n+2) (k+1) := by
  have hb := s.port.small
  have g (D : Graph X) (p : Port D v b) :
      Chain.Guard (Reach (Grow D v b n) PC) (inr 0) := by
    rw [relation (Nat.le_trans (by decide : 1 ≤ 2) hn) p]
    exact Chain.nextGuard _ _ _ ⟨1,by omega⟩ (by simp [Fin.ext_iff])
  refine ⟨?_,s.shape.grow,keepUnique s.unique,keepPalette hb s.pal,keepGood (Nat.le_trans (by decide : 1 ≤ 2) hn) hb s.good,
    keepEdit s.edited,keepPalette hb s.newPal,keepGood (Nat.le_trans (by decide : 1 ≤ 2) hn) hb s.newGood,
    keepLocal hn s.port s.newPort s.delta,nextPort hn hb,nextPort hn hb,
    g G s.port,g H s.newPort,?_,?_⟩
  · simp only [larger,List.length_append,List.length_map,List.length_finRange,s.size,
      Nat.mul_succ]
    omega
  · rintro ⟨J,k'⟩
    exact s.absent ⟨_,((update (Nat.le_trans (by decide : 1 ≤ 2) hn) s.port s.guard J).mp k').1⟩
  · rw [Chain.counts]
    exact countStep (Nat.le_trans (by decide : 1 ≤ 2) hn) s.newPort s.newGuard s.tally

theorem build (h : Nat) (hl : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X) (v : X) (b : Nat), Stage L G H v b h k := by
  induction k with
  | zero => exact ⟨_,_,_,_,_,_,start h hl⟩
  | succ k ih =>
    obtain ⟨X,L,G,H,v,b,s⟩ := ih
    obtain ⟨n,rfl⟩ : ∃ n, h = n+2 := ⟨h-2,by omega⟩
    exact ⟨_,_,_,_,_,_,advance (by omega) s⟩

theorem exponentialEdit (h : Nat) (hl : 4 ≤ h) (k : Nat) :
    ∃ (X : Type) (L : Listing X) (G H : Graph X),
      L.items.length = 6*h-7+(h-1)*k ∧ Restricted G h ∧ Restricted H h ∧
      Edit G H ∧ Locality G H h ∧ countK L G = 0 ∧
      countK L H = (Chain.counts h k).1 + (Chain.counts h k).2 ∧
      (h-1)*(h-2)*(h-2)^k ≤ countK L H := by
  obtain ⟨X,L,G,H,v,b,s⟩ := build h hl k
  refine ⟨X,L,G,H,s.size,s.shape.finish hl L s.unique s.pal s.good,
    (s.shape.copy s.edited).finish hl L (editedUnique s.edited s.unique) s.newPal s.newGood,
    s.edited,s.delta,?_,s.tally.2,?_⟩
  · have empty : kernels L G = [] := List.eq_nil_iff_forall_not_mem.mpr
      (fun K m => s.absent ⟨K,(kernels_mem L K).mp m⟩)
    exact congrArg List.length empty
  · rw [s.tally.2]
    exact Nat.le_trans (Chain.lower h k) (Nat.le_add_left _ _)
end Amp
#print axioms Amp.exponentialEdit
