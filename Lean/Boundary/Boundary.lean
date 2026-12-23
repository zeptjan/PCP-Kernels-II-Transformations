import Connectivity
namespace PCP.Boundary
open Stage7
set_option maxHeartbeats 8000000
set_option maxRecDepth 50000
variable {n : Nat}

-- Compute complete lists of kernels. Each list of labels denotes its membership predicate.
def accepts (g : Graph n) (s : List (V n)) := (verts n).all fun i =>
  inSet s i == !((verts n).any fun j => inSet s j && reach g i j)
def ks (g : Graph n) := (candidates n).filter (accepts g)

theorem accepts_iff (g : Graph n) (s : List (V n)) :
    accepts g s = true ↔ IsKernel g (inSet s) := by
  simp [accepts,IsKernel,List.all_eq_true,verts]

theorem enumerate (g : Graph n) (p : V n → Bool) :
    IsKernel g p ↔ ∃ s ∈ ks g, inSet s = p := by
  constructor
  · intro h
    have e : inSet ((verts n).filter p) = p := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [inSet,verts]
    refine ⟨_,List.mem_filter.mpr ⟨filter_mem _ _,(accepts_iff _ _).mpr ?_⟩,e⟩
    rwa [e]
  · rintro ⟨s,m,rfl⟩
    exact (accepts_iff _ _).mp (List.mem_filter.mp m).2

-- v=0, w1=1, w2=2, u=3, y=4. Only the colour v -> y varies.
def seed (c : Nat) : Graph 5 := fun i j => match i.val,j.val with
  | 0,1 | 2,3 => some 0
  | 0,2 | 1,3 | 4,0 => some 1
  | 3,0 => some 2
  | 0,4 => some c
  | _,_ => none

-- 0 and 5 both represent v. They are nonadjacent since seed has no loops.
def forget (i : V 6) : V 5 := ⟨i.val % 5,by omega⟩
def cloned (c : Nat) : Graph 6 := fun i j => seed c (forget i) (forget j)

def InputOK (g : Graph 5) : Prop :=
  Strong g ∧ cycles g = true ∧ (∀ i, g i i = none) ∧
  (∀ i j, (g i j).all (· < 3) = true) ∧
  (∀ i, arc g i 0 = true ↔ i = 3 ∨ i = 4) ∧
  (∀ i, arc g 0 i = true ↔ i = 1 ∨ i = 2 ∨ i = 4)

theorem valid_inputs : InputOK (seed 0) ∧ InputOK (seed 2) := by
  constructor <;> refine ⟨strong_sound _ (by decide +kernel),?_⟩ <;> decide +kernel

theorem strong_outputs : Strong (cloned 0) ∧ Strong (cloned 2) := by
  constructor <;> apply strong_sound <;> decide +kernel

def A (g : Graph 5) := ((ks g).filter (fun s => !(inSet s 0))).length
def B (g : Graph 5) := ((ks g).filter (fun s => inSet s 0)).length

theorem counts :
    (A (seed 0), B (seed 0), (ks (cloned 0)).length) = (3,1,6) ∧
    (A (seed 2), B (seed 2), (ks (cloned 2)).length) = (3,1,5) := by decide +kernel

theorem no_count_rule : ¬ ∃ F : Nat → Nat → Nat → Nat,
    ∀ c, InputOK (seed c) → F (A (seed c)) (B (seed c)) 2 = (ks (cloned c)).length := by
  rintro ⟨F,h⟩
  have h0 := h 0 valid_inputs.1
  have h2 := h 2 valid_inputs.2
  obtain ⟨a,b,c⟩ := Prod.mk.inj counts.1 |>.imp_right Prod.mk.inj
  obtain ⟨d,e,f⟩ := Prod.mk.inj counts.2 |>.imp_right Prod.mk.inj
  rw [a,b,c] at h0
  rw [d,e,f] at h2
  omega

theorem bad_outputs : cycles (cloned 0) = false ∧ cycles (cloned 2) = false := by
  decide +kernel

theorem new_reach : reach (seed 0) 4 2 = false ∧ reach (cloned 0) 4 2 = true := by
  decide +kernel

-- Qwen's final six vertices are ordered v,a,b,c,d,e.
def finalSix : Graph 6 := fun i j => match i.val,j.val with
  | 0,1 | 2,3 | 3,4 | 5,0 | 4,1 => some 0
  | 0,2 | 1,3 | 4,5 | 3,5 => some 1
  | _,_ => none

theorem last_attempt : cycles finalSix = false ∧ accepts finalSix [0] = true ∧
    (ks finalSix).length = 4 := by decide +kernel
-- The candidates used here are distinct, canonical encodings, so the
-- computed lengths count actual predicates without multiplicity.
def Canonical (n : Nat) : Prop :=
  (candidates n).Nodup ∧ ∀ s ∈ candidates n, (verts n).filter (inSet s) = s

theorem canonical : Canonical 5 ∧ Canonical 6 := by
  unfold Canonical
  decide +kernel

theorem once (g : Graph n) (h : Canonical n) :
    ((ks g).map inSet).Nodup := by
  have d : (ks g).Nodup := h.1.sublist List.filter_sublist
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp_of_mem _ d
  intro s t hs ht ne eq
  apply ne
  have a := h.2 s (List.mem_filter.mp hs).1
  have b := h.2 t (List.mem_filter.mp ht).1
  exact a.symm.trans ((congrArg (List.filter · (verts n)) eq).trans b)

theorem last_has_kernel : IsKernel finalSix (inSet [0]) :=
  (accepts_iff _ _).mp last_attempt.2.1

#print axioms enumerate
#print axioms canonical
#print axioms once
#print axioms valid_inputs
#print axioms strong_outputs
#print axioms counts
#print axioms no_count_rule
#print axioms bad_outputs
#print axioms new_reach
#print axioms last_attempt
#print axioms last_has_kernel
#eval ks (seed 0)
#eval ks (cloned 0)
#eval ks (seed 2)
#eval ks (cloned 2)
#eval ks finalSix
end PCP.Boundary
