import Distribution

/- A second, self-contained certificate for the triangle seed. Here the
   computations are proved directly against the Stage 8 Run predicate. -/
namespace Tri
open Stretch Stretch.Pairs Amp
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

abbrev V := Fin 11
def row (e : Bool) (x : V) : List (V × Nat) :=
  match x.val with
  | 0 => [(5,0),(4,1),(7,1)]
  | 1 => [(8,0)]
  | 2 => [(5,2)]
  | 3 => [(2,0),(1,if e then 3 else 1),(0,2)]
  | 4 => [(9,2)]
  | 5 => [(3,1),(6,2)]
  | 6 => [(10,0)]
  | 7 => [(3,0)]
  | 8 => [(3,2)]
  | 9 => [(0,0)]
  | _ => [(5,1)]

def seed (e : Bool) : Graph V := fun x y c => (y,c) ∈ row e x
def L : Listing V := ⟨List.finRange _,ndFin _,List.mem_finRange⟩
def rule (pc : Bool) : Rule := if pc then PC else AnyTurn
def allow (pc : Bool) (p : Option Nat) (c : Nat) : Bool :=
  !pc || p != some c

theorem allow_ok (pc : Bool) (p : Option Nat) (c : Nat) :
    allow pc p c ↔ OK (rule pc) p c := by
  cases pc <;> cases p <;> simp [allow,rule,OK,AnyTurn,PC]

-- Store the vertices used as sources and the final colour. A length bound
-- is complete for simple paths. For walks it is only used to exhibit witnesses.
def runs (e pc : Bool) (y : V) : Nat → V → Option Nat → List (List V × Option Nat)
  | 0,x,p => if x = y then [([],p)] else []
  | n+1,x,p => (if x = y then [([],p)] else []) ++
    (row e x).flatMap fun a =>
      if allow pc p a.2 then
        (runs e pc y n a.1 (some a.2)).map fun z => (x::z.1,z.2)
      else []

theorem runs_iff (e pc : Bool) (x y : V) (p q : Option Nat) (l : List V) (n : Nat) :
    (l,q) ∈ runs e pc y n x p ↔
      Run (seed e) (rule pc) p x l y q ∧ l.length ≤ n := by
  induction n generalizing p x l with
  | zero =>
    simp only [runs,Nat.le_zero,List.length_eq_zero_iff]
    split
    · subst x
      constructor
      · simp only [List.mem_singleton,Prod.mk.injEq]; rintro ⟨rfl,rfl⟩; exact ⟨.nil,rfl⟩
      · rintro ⟨h,rfl⟩; cases h; simp
    · constructor
      · simp
      · rintro ⟨h,rfl⟩; cases h; contradiction
  | succ n ih =>
    rw [runs,List.mem_append,List.mem_flatMap]
    constructor
    · rintro (a|⟨⟨z,c⟩,edge,a⟩)
      · split at a
        · subst x
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp a)
          exact ⟨.nil,by simp⟩
        · contradiction
      · split at a
        · rename_i ok
          obtain ⟨⟨t,w⟩,m,eq⟩ := List.mem_map.mp a
          cases eq
          obtain ⟨r,le⟩ := (ih _ _ _).mp m
          exact ⟨.step edge ((allow_ok _ _ _).mp ok) r,by simpa⟩
        · contradiction
    · rintro ⟨r,le⟩
      cases r with
      | nil => left; simp
      | @step x z c p l _ _ edge ok tail =>
        right
        refine ⟨(z,c),edge,?_⟩
        simp only [if_pos ((allow_ok _ _ _).mpr ok)]
        exact List.mem_map.mpr ⟨(l,q),(ih _ _ _).mpr ⟨tail,by simpa using le⟩,rfl⟩

theorem bound {l : List V} (h : l.Nodup) : l.length ≤ 11 := by
  have := size_le h (ys := L.items) (fun x _ => L.full x)
  exact this

def path (e pc : Bool) (x y : V) :=
  (runs e pc y 10 x none).any fun z => decide (z.1 ≠ []) && decide ((z.1 ++ [y]).Nodup)

theorem path_iff (e pc : Bool) (x y : V) :
    path e pc x y ↔ Reach (seed e) (rule pc) x y := by
  simp only [path,List.any_eq_true,Prod.exists,runs_iff,Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨l,q,⟨r,_⟩,p,d⟩; exact ⟨l,q,r,p,d⟩
  · rintro ⟨l,q,r,p,d⟩
    have := bound d
    simp at this
    exact ⟨l,q,⟨r,by omega⟩,p,d⟩

def cycleCheck (e : Bool) (x : V) :=
  (row e x).all fun a =>
    (runs e false x 10 a.1 (some a.2)).all fun z =>
      !(decide (x::z.1).Nodup) || (allow true z.2 a.2 && z.1.length == 2)

theorem cycles : ∀ (e : Bool) (x : V), cycleCheck e x = true := by decide +kernel

theorem cycleInfo {e x y c l q} (a : seed e x y c)
    (r : Run (seed e) AnyTurn (some c) y l x q) (d : (x::l).Nodup) :
    OK PC q c ∧ l.length = 2 := by
  have t := bound d
  simp at t
  have m := (runs_iff e false y x (some c) q l 10).mpr ⟨r,by omega⟩
  have ok := List.all_eq_true.mp (List.all_eq_true.mp (cycles e x) (y,c) a) (l,q) m
  simpa [d,allow_ok,rule] using ok

theorem proper (e : Bool) : Good (seed e) PC :=
  fun _ _ _ _ _ a r d => (cycleInfo a r d).1

theorem uniform (e : Bool) : Uniform (seed e) 3 := by
  rintro x n ⟨l,q,r,d,rfl,p⟩
  cases r with
  | nil => simp at p
  | step a _ r => simp [(cycleInfo a r d).2]

def rows (e : Bool) (x : V) : List V :=
  match x.val with
  | 0 => [1,2,3,4,5,6,7,8,9,10]
  | 1 => [2,3,5,8]
  | 2 => [0,3,4,5,7,9] ++ if e then [1,8] else []
  | 3 => [0,1,2,4,5,6,7,8,9,10]
  | 4 => [0,1,3,7,8,9]
  | 5 => [0,2,3,4,6,7,9,10] ++ if e then [1,8] else []
  | 6 => [5,10]
  | 7 => [0,1,3,4,5,6,8,9,10]
  | 8 => [1,2,3,5]
  | 9 => [0,1,3,4,7,8]
  | _ => [5,6]

theorem tableCheck : ∀ (e : Bool) (x y : V), path e true x y = (rows e x).contains y := by
  decide +kernel
theorem table (e : Bool) (x y : V) : Reach (seed e) PC x y ↔ y ∈ rows e x := by
  rw [← show path e true x y ↔ Reach (seed e) PC x y from path_iff _ _ _ _,tableCheck]
  simp

theorem hub : ∀ (e : Bool) (x : V), x ≠ 0 →
    path e false 0 x = true ∧ path e false x 0 = true := by decide +kernel

theorem strong (e : Bool) : Fibre.Strong (seed e) := by
  have h (x : V) : Link (seed e) 0 x ∧ Link (seed e) x 0 := by
    by_cases a : x = 0
    · subst x; exact ⟨.same _,.same _⟩
    obtain ⟨l,o,r,_,d⟩ := (path_iff _ _ _ _).mp (hub e x a).1
    obtain ⟨m,p,s,_,f⟩ := (path_iff _ _ _ _).mp (hub e x a).2
    exact ⟨⟨l,o,r,d⟩,⟨m,p,s,f⟩⟩
  exact fun x y ne => ((h x).2.trans (h y).1).path ne

def locked (x : V) (p : Option Nat) := x = 6 ∨ x = 10 ∨ (x = 5 ∧ p = some 1)
def inside (x : V) := x = 6 ∨ x = 10 ∨ x = 5

theorem trap {e x p l y q} (r : Run (seed e) PC p x l y q)
    (h : locked x p) : inside y := by
  induction r with
  | nil => unfold locked at h; unfold inside; grind
  | @step x z c p l y q a ok _ ih =>
    apply ih
    rcases h with rfl|rfl|⟨rfl,rfl⟩
    · simp [seed,row] at a; simp [locked,a]
    · simp [seed,row] at a; simp [locked,a]
    · simp [seed,row] at a
      rcases a with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact (ok rfl).elim
      · exact .inl rfl

def can (x y : V) : Bool :=
  !(x == 6 || x == 10) || y == 6 || y == 10 || y == 5

theorem witnesses : ∀ (e : Bool) (x y : V), can x y = true →
    (runs e true y 9 x none).any (fun z => decide (z.1 ≠ [])) = true := by
  decide +kernel

theorem walkTable (e : Bool) (x y : V) : WReach (seed e) x y ↔ can x y = true := by
  constructor
  · rintro ⟨l,q,r,_⟩
    by_cases h : x = 6 ∨ x = 10
    · have t := trap r (by rcases h with a|a; exact .inl a; exact .inr (.inl a))
      unfold inside at t
      rcases t with a|a|a <;> simp [can,a]
    · simp [can,not_or.mp h |>.1,not_or.mp h |>.2]
  · intro ok
    obtain ⟨⟨l,q⟩,m,s⟩ := List.any_eq_true.mp (witnesses e x y ok)
    exact ⟨l,q,((runs_iff _ _ _ _ _ _ _ _).mp m).1,of_decide_eq_true s⟩

end Tri
