import Std

/-! Loopless arc-coloured digraphs, using vertices 0 through n-1.
Only distinct endpoints are queried. Colours are arbitrary natural numbers. -/
namespace PCP
abbrev V (n : Nat) := Fin n
abbrev Graph (n : Nat) := V n → V n → Option Nat
variable {n : Nat}
def verts (n : Nat) := List.finRange n
def arc (g : Graph n) (i j : V n) := (g i j).isSome

-- All simple sequences of at most k vertices, including the empty list.
-- The predicate d permits early pruning by adjacency.
def seqs (d : V n → V n → Bool) : Nat → List (List (V n))
  | 0 => [[]]
  | k+1 => [] :: (seqs d k).flatMap fun xs =>
      ((verts n).filter fun x => !(xs.contains x) &&
        (xs.head?.all (d x))).map (· :: xs)

def linked (d : V n → V n → Bool) : List (V n) → Bool
  | a :: b :: xs => d a b && linked d (b :: xs)
  | _ => true

theorem mem_seqs (d : V n → V n → Bool) (k : Nat) (xs : List (V n)) :
    xs ∈ seqs d k ↔ xs.length ≤ k ∧ xs.Nodup ∧ linked d xs = true := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [seqs, linked]
  | succ k ih =>
    cases xs with
    | nil => simp [seqs, linked]
    | cons a t =>
      simp only [seqs,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map,
        List.cons.injEq,List.mem_filter, Bool.and_eq_true,verts,List.mem_finRange,true_and,
        Bool.not_eq_true']
      constructor
      · rintro ⟨ys,hy,x,⟨hx,hx'⟩,rfl,rfl⟩
        obtain ⟨hl,hd,hp⟩ := (ih _).mp hy
        cases ys <;> simp_all [linked,Option.all]
      · intro h
        refine ⟨t, (ih t).mpr ?_, a, ⟨?_,?_⟩,rfl,rfl⟩ <;>
          cases t <;> simp_all [linked,Option.all]
def turns (g : Graph n) : List (V n) → Bool
  | a :: b :: c :: xs => (g a b != g b c) && turns g (b :: c :: xs)
  | _ => true

def startsEnds (u v : V n) (p : List (V n)) :=
  (u != v) && (p.head? == some u) && (p.getLast? == some v)

def directed (g : Graph n) := seqs (arc g) n
def reach (g : Graph n) (u v : V n) :=
  (directed g).any fun p => startsEnds u v p && turns g p

-- Check the turn at the second vertex. Every rotation is enumerated.
def cycleTest (g : Graph n) : List (V n) → Bool
  | a :: b :: t => !arc g (t.getLast?.getD b) a || (g a b != g b (t.headD a))
  | _ => true

def cycles (g : Graph n) := (directed g).all (cycleTest g)
def IsKernel (g : Graph n) (s : V n → Bool) : Prop :=
  ∀ i, s i = !((verts n).any fun j => s j && reach g i j)
def Counterexample (g : Graph n) : Prop :=
  cycles g = true ∧ ¬ ∃ s, IsKernel g s

-- All subsets, listed by their elements.
def sets {α} : List α → List (List α)
  | [] => [[]]
  | x::xs => let ss := sets xs; ss ++ ss.map (x :: ·)

def candidates (n : Nat) := sets (verts n)
def inSet (S : List (V n)) (x : V n) := S.contains x

def obstruction (r : V n → V n → Bool) (S : List (V n)) :=
  (verts n).any fun i => inSet S i == (S.any fun j => r i j)

def check (g : Graph n) : Bool :=
  let ps := (directed g).filter (turns g)
  cycles g && (candidates n).all (obstruction (fun i j => ps.any (startsEnds i j)))

theorem filter_mem {α} (s : α → Bool) (xs : List α) :
    xs.filter s ∈ sets xs := by
  induction xs with
  | nil => simp [sets]
  | cons a t ih => cases h : s a <;> simp [List.filter,sets,h,ih]

theorem check_sound (g : Graph n) (h : check g) : Counterexample g := by
  obtain ⟨hc,hk⟩ := Bool.and_eq_true _ _ |>.mp h
  refine ⟨hc, ?_⟩
  rintro ⟨s,hs⟩
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp (List.all_eq_true.mp hk _ (filter_mem s (verts n)))
  have mem : inSet ((verts n).filter s) i = s i := by
    apply Bool.eq_iff_iff.mpr; simp [inSet,verts]
  have e : (((verts n).filter s).any (fun j =>
      ((directed g).filter (turns g)).any (startsEnds i j))) =
      ((verts n).any fun j => s j && reach g i j) := by
    apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true, reach,verts,and_comm]
  change (inSet ((verts n).filter s) i == _) = true at hi
  rw [mem,e,hs i] at hi
  simp at hi
end PCP
