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
end PCP.Stage7
