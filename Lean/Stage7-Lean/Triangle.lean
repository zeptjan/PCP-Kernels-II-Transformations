import Strong

/- Run with lake env lean Triangle.lean in Stage7-Lean.
   The change at (3,1) uses a fourth colour. -/
namespace TriangleReview
open PCP PCP.Stage7
set_option maxHeartbeats 150000000
set_option maxRecDepth 60000

def edited : Graph 11 := fun x y =>
  if x = 3 ∧ y = 1 then some 3 else eleven x y

theorem sameArcs : (∀ i j, arc edited i j = arc eleven i j) ∧
    eleven 3 1 = some 1 ∧ edited 3 1 = some 3 := by decide +kernel

theorem good : cycles edited = true := by decide +kernel

def fresh (x y : V 11) : Bool := (x == 2 || x == 5) && (y == 1 || y == 8)
theorem exactGrid : ∀ x y, reach edited x y = (reach eleven x y || fresh x y) ∧
    (fresh x y = true → reach eleven x y = false) := by decide +kernel

def winners (g : Graph 11) :=
  let ps := (directed g).filter (turns g)
  (candidates 11).filter fun S => !obstruction (fun i j => ps.any (startsEnds i j)) S

theorem spec (g : Graph 11) (s : V 11 → Bool) :
    IsKernel g s ↔ (verts 11).filter s ∈ winners g := by
  have eq : inSet ((verts 11).filter s) = s := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp [inSet,verts]
  have hits (i : V 11) :
      ((verts 11).filter s).any (fun j =>
        ((directed g).filter (turns g)).any (startsEnds i j)) =
      (verts 11).any (fun j => s j && reach g i j) := by
    apply Bool.eq_iff_iff.mpr
    simp [List.any_eq_true,reach,verts,and_comm]
  simp only [winners,List.mem_filter,candidates,filter_mem,true_and,obstruction,
    Bool.not_eq_true',List.any_eq_false,eq,hits]
  unfold IsKernel
  constructor
  · intro h i _
    rw [h i]
    simp
  · intro h i
    have k := h i (List.mem_finRange _)
    cases a : s i <;> simp [a] at k ⊢ <;> simp_all

theorem computed : winners edited = [[8,10],[6,8],[1,10],[1,6]] := by
  decide +kernel

theorem classification (s : V 11 → Bool) :
    IsKernel edited s ↔ (verts 11).filter s ∈ [[8,10],[6,8],[1,10],[1,6]] := by
  rw [spec,computed]

theorem portRows : ∀ g ∈ [eleven,edited], ∀ j,
    reach g 6 j = (j == 5 || j == 10) ∧ reach g 10 j = (j == 5 || j == 6) := by
  decide +kernel
/- At a different vertex, even perfect separation can create kernels. -/
def rescued : Graph 13 := fun x y =>
  if hx : x.val < 11 then
    if hy : y.val < 11 then eleven ⟨x.val,hx⟩ ⟨y.val,hy⟩
    else if x.val = 2 ∧ y.val = 11 then some 0
    else none
  else if x.val = 11 ∧ y.val = 12 then some 1
  else if x.val = 12 ∧ y.val = 2 then some 2 else none

theorem rescue : cycles rescued = true ∧ IsKernel rescued (inSet [1,6,11]) := by
  unfold IsKernel
  decide +kernel
end TriangleReview
#print axioms TriangleReview.rescue
#print axioms TriangleReview.sameArcs
#print axioms TriangleReview.good
#print axioms TriangleReview.exactGrid
#print axioms TriangleReview.classification
#print axioms TriangleReview.portRows
