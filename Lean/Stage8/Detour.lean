import Small
namespace Stretch.Six
open J E V Obstruction Label
variable {d : Plan} {x y : V d}

-- Two simple pieces with at most A in common. The first list excludes
-- the join vertex, the second includes it and the final destination.
def OneRepeat (d : Plan) (x y : V d) :=
  x ≠ y ∧ ∃ xs ys out, Run (Arc6 d) PC none x (xs ++ ys) y out ∧
    xs.Nodup ∧ (ys ++ [y]).Nodup ∧ ∀ z ∈ xs, z ∈ ys ++ [y] → z = j a

theorem simpleRep (path : Reach (Arc6 d) PC x y) : OneRepeat d x y := by
  have ne : x ≠ y := by rintro rfl; exact Fibre.irreflexive path
  obtain ⟨xs,out,run,_,nd⟩ := path
  exact ⟨ne,[],xs,out,run,by simp,nd,by simp⟩

theorem detour (i) (hi : i ≤ d.k p) :
    OneRepeat d (m p i hi) (j c) := by
  have left := (suffixLeg p i hi).add (fullLeg d t (by decide)) (by decide)
    (by simp only [tag]; decide)
  have right := (ba (d := d)).add (fullLeg d w (by decide)) (by decide)
    (by simp only [tag]; decide)
  obtain ⟨xs,rx,_,nx,lx⟩ := left none trivial
  obtain ⟨ys,ry,_,ny,ly⟩ := right (some (last t)) (by exact (show (0:Nat) ≠ 2 by decide))
  refine ⟨by simp,_,_,_,joinRun rx ry,(simple_end.mp nx).1,ny,?_⟩
  intro z hz hy
  have L : tag z ∈ [P,A,T] := lx z hz
  have H : tag z ∈ [B,A,W,C] := by
    rcases List.mem_append.mp hy with h'|h'
    · have k : tag z ∈ [B,A,W] := ly z h'
      simp at k ⊢; grind
    · simp at h'; simp [h',tag,jl]
  apply tagJ _ a
  change tag z = A
  simp at L H
  grind

theorem intoC (x : V d) (ne : x ≠ j c) : OneRepeat d x (j c) := by
  have W' := fullLeg d w (by decide)
  have U' := fullLeg d u (by decide)
  cases x with
  | j s =>
    cases s
    · exact simpleRep W'.path
    · exact simpleRep U'.path
    · contradiction
  | m e i hi =>
    have L := suffixLeg e i hi
    cases e
    · exact detour i hi
    · exact simpleRep (L.add U' (by decide) (by simp only [tag]; decide)).path
    · exact simpleRep L.path
    · exact simpleRep ((L.add ba (by decide) (by simp only [tag]; decide)).add W'
        (by decide) (by simp only [tag]; decide)).path
    · exact simpleRep L.path
    · exact simpleRep L.path

theorem sharpRepeat (d : Plan) :
    Blocks.All (OneRepeat d) (fun x => x = j c) ∧ ¬ ∃ K, Kernel (Arc6 d) PC K := by
  refine ⟨⟨fun _ _ => trivial,?_,fun x _ ne => ⟨j c,rfl,intoC x ne⟩⟩,noKernel d⟩
  rintro _ _ rfl rfl h
  exact h.1 rfl

theorem missesC (i) (hi : i ≤ d.k p) : ¬ Reach (Arc6 d) PC (m p i hi) (j c) := by
  intro k
  have := bound k
  simp [bounds,tag,jl] at this
end Stretch.Six
