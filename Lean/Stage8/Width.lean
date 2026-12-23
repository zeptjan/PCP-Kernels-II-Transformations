import Edges
namespace Stretch.Six
open J E V Fibre
variable {X : Type} {d : Plan}
def Adj (G : Graph X) (x y : X) := (∃ col, G x y col) ∨ (∃ col, G y x col)

-- Elimination characterization of treewidth. Vertices at the same rank
-- are nonadjacent in the completion, so ties can be broken arbitrarily.
def Join (up : X → List X) (x y : X) := y ∈ up x ∨ x ∈ up y
structure Cover (G : Graph X) (k : Nat) where
  rank : X → Nat
  up : X → List X
  size : ∀ x, (up x).length ≤ k
  down : ∀ x y, y ∈ up x → rank y < rank x
  edge : ∀ x y, Adj G x y → Join up x y
  clique : ∀ x y z, y ∈ up x → z ∈ up x → y ≠ z → Join up y z

def twLE (G : Graph X) (k : Nat) := Nonempty (Cover G k)

def height : V d → Nat
  | j a => 0
  | j b => 1
  | j c => 2
  | m _ i _ => i+3
def parents : V d → List (V d)
  | j a => []
  | j b => [j a]
  | j c => [j a,j b]
  | m e i hi => [j (src e),pos d e i (by omega)]

theorem coverArc {x y : V d} {col} (edge : Arc6 d x y col) :
    Join parents x y := by
  cases edge with
  | cb | ba => left; simp [parents]
  | beginC => right; exact List.mem_cons_self
  | finish | next => left; exact List.mem_cons_of_mem _ List.mem_cons_self

def cover (d : Plan) : Cover (Arc6 d) 2 where
  rank := height
  up := parents
  size := by
    intro x; cases x with
    | j s => cases s <;> simp [parents]
    | m => simp [parents]
  down := by
    intro x y mem
    cases x with
    | j s =>
      cases s <;> simp [parents] at mem
      · subst y; simp [height]
      · rcases mem with rfl|rfl <;> simp [height]
    | m e i hi =>
      rcases List.mem_cons.mp mem with rfl|mem
      · cases e <;> simp [height,src]
      · have eq := List.mem_singleton.mp mem
        subst y
        cases i with
        | zero => cases e <;> simp [height,pos,dst]
        | succ n => simp [height,pos]
  edge := by
    rintro x y (⟨_,e⟩|⟨_,e⟩)
    · exact coverArc e
    · exact (coverArc e).symm
  clique := by
    intro x y z hy hz ne
    cases x with
    | j s => cases s <;> simp [parents] at hy hz <;> grind [Join,parents]
    | m e i hi =>
      have pair : Join (parents (d := d)) (j (src e)) (pos d e i (by omega)) ∨
          j (src e) = pos d e i (by omega) := by
        cases i with
        | zero => cases e <;> simp [Join,parents,pos,src,dst]
        | succ n => exact .inl (.inr List.mem_cons_self)
      simp only [parents,List.mem_cons,List.not_mem_nil,or_false] at hy hz
      rcases hy with rfl|rfl <;> rcases hz with rfl|rfl
      · contradiction
      · exact pair.resolve_right ne
      · exact (pair.resolve_right (Ne.symm ne)).symm
      · contradiction

theorem maxRank (l : List X) (r : X → Nat) (ne : l ≠ []) :
    ∃ x ∈ l, ∀ y ∈ l, r y ≤ r x := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
    by_cases hz : xs = []
    · subst xs; exact ⟨x,by simp,by simp⟩
    obtain ⟨y,m',best⟩ := ih hz
    by_cases le : r x ≤ r y
    · refine ⟨y,List.mem_cons_of_mem _ m',?_⟩
      intro z mz; rcases List.mem_cons.mp mz with rfl|mz
      · exact le
      · exact best _ mz
    refine ⟨x,List.mem_cons_self,?_⟩
    intro z mz; rcases List.mem_cons.mp mz with rfl|mz
    · exact Nat.le_refl _
    · exact Nat.le_trans (best _ mz) (Nat.le_of_not_ge le)

theorem twin (h : Nat) (hl : 4 ≤ h) (x : V (family h hl)) :
    ∃ y z, y ≠ z ∧ Adj (Arc6 _) x y ∧ Adj (Arc6 _) x z := by
  have other : ∃ y, x ≠ y := by
    by_cases eq : x = j a
    · exact ⟨j b,by simp [eq]⟩
    · exact ⟨j a,eq⟩
  obtain ⟨y,ne⟩ := other
  obtain ⟨_,_,r',_,_⟩ := strong _ y x ne.symm
  obtain ⟨z,_,_,in'⟩ := incoming r' (w := x) (by simp) ne
  obtain ⟨_,_,r'',_,_⟩ := strong _ x y ne
  cases r'' with
  | nil => contradiction
  | step e _ _ => exact ⟨_,z,by rintro rfl; exact oriented h hl e in',.inl ⟨_,e⟩,.inr ⟨_,in'⟩⟩

theorem widthTwo (h : Nat) (hl : 4 ≤ h) :
    twLE (Arc6 (family h hl)) 2 ∧ ¬twLE (Arc6 (family h hl)) 1 := by
  refine ⟨⟨cover _⟩,?_⟩
  rintro ⟨D⟩
  let l := listAll (family h hl)
  obtain ⟨x,_,best⟩ := maxRank l.items D.rank (by intro eq; have := l.full (j a); simp [eq] at this)
  obtain ⟨y,z,ne,xy,xz⟩ := twin h hl x
  have mem (v) (e : Adj (Arc6 _) x v) : v ∈ D.up x :=
    (D.edge x v e).resolve_right (fun rev => Nat.not_lt_of_ge (best _ (l.full _)) (D.down v x rev))
  have sz := D.size x
  have my := mem y xy
  have mz := mem z xz
  generalize D.up x = xs at sz my mz
  cases xs with
  | nil => contradiction
  | cons v vs =>
    have ev : vs = [] := by simpa using sz
    subst vs; simp at my mz; exact ne (my.trans mz.symm)
end Stretch.Six
