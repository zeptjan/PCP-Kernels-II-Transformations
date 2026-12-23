import Connectivity
namespace PCP.Creation
open Stage7
set_option maxHeartbeats 32000000
set_option maxRecDepth 60000
def eight : Graph 8 := fun i j => match i.val,j.val with
  | 0,3 | 0,4 | 3,2 | 7,5 => some 0
  | 0,7 | 3,1 | 4,0 | 5,3 | 6,5 => some 1
  | 2,5 | 3,0 | 1,3 | 5,6 => some 2
  | _,_ => none

-- Vertex 8 is the second representative of v.
def project (v : V 8) (x : V 9) : V 8 := if h : x.val < 8 then ⟨x.val,h⟩ else v
def doubled (v : V 8) : Graph 9 := fun x y => eight (project v x) (project v y)

theorem original : Strong eight ∧ Counterexample eight ∧ (∀ x, eight x x = none) := by
  exact ⟨strong_sound _ (by decide +kernel),check_sound _ (by decide +kernel),by decide +kernel⟩

theorem copies_correct (v : V 8) :
    (∀ i : V 8, project v ⟨i.val,by omega⟩ = i) ∧ project v 8 = v := by
  constructor
  · intro i
    simp [project,i.isLt]
  · rfl

variable {n : Nat}
def validSets (g : Graph n) :=
  let ps := (directed g).filter (turns g)
  (candidates n).filter fun s => !(obstruction (fun i j => ps.any (startsEnds i j)) s)

theorem valid_iff (g : Graph n) (s : V n → Bool) :
    IsKernel g s ↔ (verts n).filter s ∈ validSets g := by
  have mem (i : V n) : inSet ((verts n).filter s) i = s i := by
    apply Bool.eq_iff_iff.mpr
    simp [inSet,verts]
  have e (i : V n) : (((verts n).filter s).any (fun j =>
      ((directed g).filter (turns g)).any (startsEnds i j))) =
      ((verts n).any fun j => s j && reach g i j) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,reach,verts,and_comm]
  simp only [validSets,List.mem_filter,candidates,filter_mem,true_and,Bool.not_eq_true',obstruction,List.any_eq_false,mem,e,IsKernel]
  simp only [verts,List.mem_finRange,forall_const]
  grind

theorem lists :
    validSets (doubled 0) = [[5],[2,6]] ∧
    validSets (doubled 3) = [[5],[4,6],[2,6],[1,6]] ∧
    validSets (doubled 5) = [[1,6]] := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem created :
    (¬ ∃ s, IsKernel eight s) ∧ IsKernel (doubled 0) (inSet [5]) ∧
    IsKernel (doubled 0) (inSet [2,6]) ∧ IsKernel (doubled 3) (inSet [5]) ∧
    IsKernel (doubled 3) (inSet [4,6]) ∧ IsKernel (doubled 3) (inSet [2,6]) ∧
    IsKernel (doubled 3) (inSet [1,6]) ∧ IsKernel (doubled 5) (inSet [1,6]) := by
  refine ⟨original.2.1.2,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals rw [valid_iff]
  all_goals first | rw [lists.1] | rw [lists.2.1] | rw [lists.2.2]
  all_goals decide +kernel

theorem outputs :
    Strong (doubled 0) ∧ Strong (doubled 3) ∧ Strong (doubled 5) ∧
    cycles (doubled 0) = false ∧ cycles (doubled 3) = false ∧ cycles (doubled 5) = false := by
  refine ⟨strong_sound _ ?_,strong_sound _ ?_,strong_sound _ ?_,?_,?_,?_⟩
  all_goals decide +kernel
end PCP.Creation
