import Circuits
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum
variable {X : Type} {G : Graph X} {v : X} {b n : Nat}

def prev (v : X) (i : Fin (n+1)) : Pt X n :=
  if h : 0 < i.val then inr ⟨i.val-1,by omega⟩ else inl v
def afterV (v : X) (i : Fin (n+1)) : Pt X n :=
  if h : i.val < n then inr ⟨i.val+1,by omega⟩ else inl v

theorem ringNear {i : Fin (n+1)} {y} (e : Adj (Grow G v b n) (inr i) y) :
    y = prev v i ∨ y = afterV v i := by
  rcases e with ⟨_,a⟩|⟨_,a⟩
  · right; cases a with
    | next j lt => simp [afterV,lt]
    | back => simp [afterV]
  · left; cases a <;> simp [prev]

theorem ringBoth {l} (core : Core (Grow G v b n) l) {i : Fin (n+1)}
    (hi : inr i ∈ l) : prev v i ∈ l ∧ afterV v i ∈ l := by
  obtain ⟨y,my,z,mz,ne,ey,ez⟩ := core.2 _ hi
  have := ringNear ey
  have := ringNear ez
  grind

theorem entire {l} (core : Core (Grow G v b n) l) {i : Fin (n+1)}
    (hi : inr i ∈ l) : inl v ∈ l ∧ ∀ j, inr j ∈ l := by
  have low : ∀ t ht, (inr ⟨t,ht⟩ : Pt X n) ∈ l → (inr 0 : Pt X n) ∈ l := by
    intro t
    induction t with
    | zero => intro ht m; exact m
    | succ t ih =>
      intro ht m
      have := (ringBoth core m).1
      apply ih (by omega)
      simpa [prev] using this
  have zero := low _ _ hi
  refine ⟨by simpa [prev] using (ringBoth core zero).1,?_⟩
  rintro ⟨j,hj⟩
  induction j with
  | zero => exact zero
  | succ j ih =>
    simpa [afterV,show j<n by omega] using (ringBoth core (ih (by omega))).2

def MinCore (G : Graph X) (h : Nat) := ∀ l, Core G l → h ≤ l.length

theorem stepCore (old : MinCore G (n+2)) : MinCore (Grow G v b n) (n+2) := by
  intro l core
  by_cases fresh : ∃ i, inr i ∈ l
  · obtain ⟨_,hi⟩ := fresh
    obtain ⟨mem,all⟩ := entire core hi
    let row : List (Pt X n) := inl v :: (List.finRange (n+1)).map inr
    have nd : row.Nodup := List.nodup_cons.mpr ⟨by simp,map_unique (ndFin _) _ (by simp)⟩
    have inc : ∀ x ∈ row, x ∈ l := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · exact mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
      exact all _
    simpa [row] using size_le nd inc
  let f : Pt X n → X := Sum.elim id (fun _ => v)
  have keep (x) (m : x ∈ l) : x = inl (f x) := by
    cases x with
    | inl => rfl
    | inr i => exact (fresh ⟨i,m⟩).elim
  have adj {x y} (hx : x ∈ l) (hy : y ∈ l) (a : Adj (Grow G v b n) x y) :
      Adj G (f x) (f y) := by
    rw [keep x hx,keep y hy] at a
    generalize f x = s, f y = t at a ⊢
    rcases a with ⟨_,e⟩|⟨_,e⟩
    · cases e with | old g => exact .inl ⟨_,g⟩
    · cases e with | old g => exact .inr ⟨_,g⟩
  rw [← List.length_map (f := f) (as := l)]
  apply old
  refine ⟨by simpa using core.1,?_⟩
  intro x m
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,my,z,mz,ne,ey,ez⟩ := core.2 _ hu
  exact ⟨_,List.mem_map_of_mem my,_,List.mem_map_of_mem mz,
    fun e => ne ((keep y my).trans ((congrArg inl e).trans (keep z mz).symm)),
    adj hu my ey,adj hu mz ez⟩

def parents (D : Cover G 2) (v : X) : Pt X n → List (Pt X n)
  | inl x => (D.up x).map inl
  | inr i => [inl v,prev v i]
def lev (D : Cover G 2) (v : X) : Pt X n → Nat
  | inl x => D.rank x
  | inr i => D.rank v + i.val + 1

theorem oldJoin {x y} {D : Cover G 2} (j : Join D.up x y) :
    Join (parents (n := n) D v) (inl x) (inl y) := by
  simpa [Join,parents] using j

theorem keepWidth (old : twLE G 2) : twLE (Grow G v b n) 2 := by
  obtain ⟨D⟩ := old
  have root (i : Fin (n+1)) : Join (parents D v) (inr i) (inl v) :=
    .inl List.mem_cons_self
  have edge {x y c} (e : Grow G v b n x y c) : Join (parents D v) x y := by
    cases e with
    | old f => exact oldJoin (D := D) (D.edge _ _ (.inl ⟨_,f⟩))
    | start => exact Or.symm (root _)
    | back => exact root _
    | next => right; simp [parents,prev]
  refine ⟨⟨lev D v,parents D v,?_,?_,?_,?_⟩⟩
  · intro x
    cases x with
    | inl x => simpa [parents] using D.size x
    | inr => simp [parents]
  · intro x y m
    cases x with
    | inl x =>
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      exact D.down _ _ mz
    | inr i =>
      simp [parents] at m
      rcases m with rfl|rfl
      · simp [lev]; omega
      · unfold prev; split <;> simp [lev] <;> omega
  · intro x y a
    rcases a with ⟨_,e⟩|⟨_,e⟩
    · exact edge e
    · exact Or.symm (edge e)
  · intro x y z my mz ne
    cases x with
    | inl x =>
      obtain ⟨u,mu,rfl⟩ := List.mem_map.mp my
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mz
      exact oldJoin (D := D) (D.clique x u w mu mw (fun e => ne (congrArg inl e)))
    | inr i =>
      simp [parents] at my mz
      unfold prev at my mz
      split at my <;> simp_all only [dif_pos] <;>
        rcases my with rfl|rfl <;> rcases mz with rfl|rfl <;>
          first | exact (ne rfl).elim | exact root _ | exact Or.symm (root _)

theorem planeCert (L : Listing X) (v : X) (w : twLE G 2) : Wagner G := by
  obtain ⟨D⟩ := w
  obtain ⟨x,_,best⟩ := maxRank L.items D.rank (by intro eq; have := L.full v; simp [eq] at this)
  have bound (y) := Nat.lt_succ_of_le (best y (L.full y))
  exact ⟨noModel 0 (fun _ z => z rfl) richFive D _ bound,
    noModel (false,0) (fun _ z => z rfl) richBipartite D _ bound⟩

theorem lowerWidth {l} (core : Core G l) : ¬twLE G 1 := by
  rintro ⟨D⟩
  obtain ⟨x,hx,best⟩ := maxRank l D.rank core.1
  obtain ⟨y,my,z,mz,ne,xy,xz⟩ := core.2 x hx
  have mem (u) (m : u ∈ l) (e : Adj G x u) : u ∈ D.up x :=
    (D.edge x u e).resolve_right (fun rev => Nat.not_lt_of_ge (best _ m) (D.down u x rev))
  have sz := D.size x
  have a := mem y my xy
  have b' := mem z mz xz
  generalize D.up x = xs at sz a b'
  cases xs with
  | nil => contradiction
  | cons v vs =>
    have ev : vs = [] := by simpa using sz
    subst vs; simp at a b'; exact ne (a.trans b'.symm)
end Amp
