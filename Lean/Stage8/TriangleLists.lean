import TriangleSeed
namespace Tri
open Stretch Stretch.Pairs Amp
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000

def allSets : List V → List (List V)
 | [] => [[]]
 | x::xs => let ss := allSets xs; ss ++ ss.map (x :: ·)

theorem filt (s : V → Bool) (xs : List V) : xs.filter s ∈ allSets xs := by
  induction xs with
  | nil => simp [allSets]
  | cons a t ih => cases h : s a <;> simp [List.filter,allSets,h,ih]

def solutions (r : V → V → Bool) :=
  (allSets L.items).filter fun S => L.items.all fun x =>
    S.contains x != S.any (r x)

def r0 (x y : V) := (rows false x).contains y
def r1 (x y : V) := (rows true x).contains y
def wr (x y : V) := x != y && can x y

theorem sol0 : solutions r0 = [] := by decide +kernel
theorem sol1 : solutions r1 = [[8,10],[6,8],[1,10],[1,6]] := by decide +kernel
theorem solW : solutions wr = [[10],[6],[5]] := by decide +kernel

noncomputable def code (K : V → Prop) := L.items.filter fun x => decide (K x)
theorem codeMem (K : V → Prop) (x : V) : x ∈ code K ↔ K x := by
  simp [code,L.full]

theorem spec {R : V → V → Prop} {r : V → V → Bool}
    (eq : ∀ x y, R x y ↔ r x y = true) (K : V → Prop) :
    Chain.Kernel R K ↔ code K ∈ solutions r := by
  have valid := filt (fun x => decide (K x)) L.items
  change code K ∈ allSets L.items at valid
  simp only [solutions,List.mem_filter,valid,true_and,List.all_eq_true,L.full,forall_const,
    bne_iff_ne]
  have ok (x : V) : (code K).contains x = true ↔ K x := by simp [codeMem]
  have hit (x : V) : (code K).any (r x) = true ↔ ∃ y, K y ∧ R x y := by
    simp [List.any_eq_true,codeMem,eq]
  constructor
  · rintro ⟨a,b⟩ x e
    by_cases h : K x
    · obtain ⟨y,k,t⟩ := (hit x).mp (e ▸ (ok x).mpr h)
      exact a _ _ h k t
    · exact h ((ok x).mp (e.trans ((hit x).mpr (b x h))))
  · intro f
    constructor
    · exact fun x y a b t => f x (((ok x).mpr a).trans ((hit x).mpr ⟨y,b,t⟩).symm)
    · intro x miss
      apply (hit x).mp
      have := f x
      have := mt (ok x).mp miss
      grind

theorem old (K) : ¬ Kernel (seed false) PC K := by
  rw [asRel,spec (r := r0) (fun x y => by simp [table,r0]),sol0]
  simp
theorem edited (K) : Kernel (seed true) PC K ↔ code K ∈ [[8,10],[6,8],[1,10],[1,6]] := by
  rw [asRel,spec (r := r1) (fun x y => by simp [table,r1]),sol1]
theorem walked (K) : WKernel (seed false) K ↔ code K ∈ [[10],[6],[5]] := by
  rw [walkAsRel,spec (r := wr) (fun x y => by simp [WR,walkTable,wr]),solW]
