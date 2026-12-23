import Meaning

namespace PCP.Stage7
set_option maxHeartbeats 12000000
set_option maxRecDepth 50000

variable {n : Nat}

-- Ordinary strong connectivity. The path need not change colours.
def Strong (g : Graph n) : Prop :=
  ∀ u v : V n, u ≠ v → ∃ p : List (V n), p.Nodup ∧
    linked (arc g) p = true ∧ p.head? = some u ∧ p.getLast? = some v

def strongTest (g : Graph n) : Bool :=
  let paths := directed g
  (verts n).all fun u => (verts n).all fun v =>
    (u == v) || paths.any (startsEnds u v)

theorem strong_sound (g : Graph n) (h : strongTest g = true) : Strong g := by
  intro u v ne
  have a := List.all_eq_true.mp h u (List.mem_finRange _)
  have b := List.all_eq_true.mp a v (List.mem_finRange _)
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp
    ((Bool.or_eq_true _ _).mp b |>.resolve_left (by simpa using ne))
  obtain ⟨d,l⟩ := (directed_iff _ _).mp hp
  exact ⟨p,d,l,by simpa [startsEnds,ne] using e⟩

def Stage7Graph (g : Graph n) : Prop :=
  0 < n ∧ (∀ i, g i i = none) ∧ (∀ i j, (g i j).all (· < 3) = true) ∧
  (∀ i, ∃ j, arc g i j = true) ∧ Strong g ∧ Counterexample g

-- Paper 1's eight with 7 -> 6 replaced by 6 -> 5, both of colour 1.
def eight : Graph 8 := fun i j => match i.val, j.val with
  | 0,3 | 0,4 | 3,2 | 7,5 => some 0
  | 0,7 | 6,5 | 3,1 | 5,3 | 4,0 => some 1
  | 1,3 | 2,5 | 3,0 | 5,6 => some 2
  | _,_ => none

theorem eight_witness : Stage7Graph eight := by
  refine ⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,
          strong_sound _ (by decide +kernel),check_sound _ (by decide +kernel)⟩

theorem six_stops (v : V 8) : reach eight 6 v = true ↔ v = 5 := by
  revert v
  decide +kernel

theorem no_candidate {g : Graph n} (h : Stage7Graph g) :
    ¬ ∃ s : V n → Bool,
    (∀ i j, s i = true → s j = true → reach g i j = false) ∧
    (∀ i, s i = false → ∃ j, s j = true ∧ reach g i j = true) := by
  rintro ⟨s,hs⟩
  exact h.2.2.2.2.2.2 ⟨s,(kernel_iff g s).mpr hs⟩

-- A stronger example with no opposite arcs. The six cycles are triangles.
def eleven : Graph 11 := fun i j => match i.val, j.val with
  | 0,5 | 1,8 | 3,2 | 7,3 | 9,0 | 6,10 => some 0
  | 0,4 | 0,7 | 3,1 | 5,3 | 10,5 => some 1
  | 2,5 | 3,0 | 4,9 | 8,3 | 5,6 => some 2
  | _,_ => none

def Oriented (g : Graph n) : Prop :=
  ∀ x y, ¬ (arc g x y = true ∧ arc g y x = true)

set_option maxHeartbeats 60000000
theorem eleven_witness : Stage7Graph eleven ∧ Oriented eleven := by
  refine ⟨⟨by decide,by decide +kernel,by decide +kernel,by decide +kernel,
          strong_sound _ (by decide +kernel),check_sound _ (by decide +kernel)⟩,?_⟩
  unfold Oriented
  decide +kernel

def triangles (g : Graph n) : Bool :=
  (directed g).all fun p => match p with
  | x :: y :: t => !(arc g (t.getLast?.getD y) x) || (t.length == 1)
  | _ => true

theorem only_triangles (x y : V 11) (t : List (V 11)) (d : (x::y::t).Nodup)
    (l : linked (arc eleven) (x::y::t) = true)
    (r : arc eleven (t.getLast?.getD y) x = true) : (x::y::t).length = 3 := by
  have h : triangles eleven = true := by decide +kernel
  have w := List.all_eq_true.mp h _ ((directed_iff _ (x::y::t)).mpr ⟨d,l⟩)
  simpa [r] using w

-- A separate four-colour comparison, outside the Stage 7 palette.
-- Add the return arc 6 -> 5 to the seven-vertex example of Hughes.
def sevenFour : Graph 7 := fun i j => match i.val, j.val with
  | 0,3 | 0,4 | 3,2 => some 0
  | 3,1 | 5,3 | 6,5 => some 1
  | 1,3 | 2,5 | 3,0 | 5,6 => some 2
  | 0,5 | 4,0 => some 3
  | _,_ => none

theorem four_colour_comparison : Strong sevenFour ∧ Counterexample sevenFour ∧
    (∀ i, sevenFour i i = none) ∧ (∀ i j, (sevenFour i j).all (· < 4) = true) ∧
    sevenFour 0 5 = some 3 := by
  refine ⟨strong_sound _ (by decide +kernel),check_sound _ (by decide +kernel),?_⟩
  decide +kernel

theorem stage7_exists : ∃ n, ∃ g : Graph n, Stage7Graph g ∧ Oriented g :=
  ⟨11, eleven, eleven_witness⟩
end PCP.Stage7
