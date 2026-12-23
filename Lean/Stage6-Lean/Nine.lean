import Meaning

namespace PCP.Stage6
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000

-- Source, destination and colour as in Stage6-9-vertices.json.
def nine : Graph 9 := fun i j => match i.val, j.val with
  | 0,3 | 0,4 | 3,2 | 7,5 | 6,8 => some 0
  | 0,7 | 7,6 | 3,1 | 5,3 | 4,0 | 8,6 => some 1
  | 1,3 | 2,5 | 3,0 | 5,6 => some 2
  | _,_ => none

theorem witness : Counterexample nine ∧
    (∀ i, nine i i = none) ∧
    (∀ i j, (nine i j).all (· < 3) = true) ∧
    (∀ i, ∃ j, arc nine i j = true) := by
  refine ⟨check_sound nine (by decide +kernel),?_⟩
  decide +kernel

-- Unpacked statement using independence and absorption.
theorem no_candidate : ¬ ∃ s : V 9 → Bool,
    (∀ i j, s i = true → s j = true → reach nine i j = false) ∧
    (∀ i, s i = false → ∃ j, s j = true ∧ reach nine i j = true) := by
  rintro ⟨s,h⟩
  exact witness.1.2 ⟨s,(kernel_iff nine s).mpr h⟩
end PCP.Stage6
