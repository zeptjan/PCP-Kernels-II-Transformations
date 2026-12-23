import ExtensionLaw

/- Direct counts of all kernels of the extended relation, including the
   additional kernels whose restrictions fail to absorb the junction. -/
namespace Amp.Attach
open Stretch.Pairs PeerReview Chain Sum
open scoped Classical
noncomputable section
variable {X : Type}

def sets (L : Listing X) (p : (X → Prop) → Prop) :=
  (subsets L.items).filter fun K => decide (p K)

theorem mem (L : Listing X) (p : (X → Prop) → Prop) (K : X → Prop) :
    K ∈ sets L p ↔ p K := by simp [sets,subsets_mem,L.full]

theorem nd (L : Listing X) (p : (X → Prop) → Prop) : (sets L p).Nodup :=
  (subsets_unique L.unique).sublist List.filter_sublist

def defect (R : X → X → Prop) (v : X) (K : X → Prop) :=
  Punctured R v K ∧ ¬ K v ∧ ¬∃ y, K y ∧ R v y

theorem zeroIff (L : Listing X) (R : X → X → Prop) (v : X) :
    (sets L (defect R v)).length = 0 ↔ Safe R v := by
  rw [List.length_eq_zero_iff,List.eq_nil_iff_forall_not_mem]
  simp [mem,defect,Safe]

theorem divide (R : X → X → Prop) (v : X) (K : X → Prop) :
    Punctured R v K ↔ Kernel R K ∨ defect R v K := by
  constructor
  · intro p
    by_cases d : ¬ K v ∧ ¬∃ y, K y ∧ R v y
    · exact .inr ⟨p,d⟩
    left
    refine ⟨p.1,fun x miss => ?_⟩
    by_cases e : x = v
    · subst x
      exact Classical.byContradiction fun fail => d ⟨miss,fail⟩
    exact p.2 x e miss
  · rintro (⟨i,a⟩|d)
    · exact ⟨i,fun x _ => a x⟩
    · exact d.1

-- Every nonempty finite set of q new vertices can be indexed by Fin (n+1).
theorem count (L : Listing X) (R : X → X → Prop) (v : X) (n : Nat) :
    let old := sets L (Kernel R)
    let extra := sets L (defect R v)
    let new := sets (larger L n) (Kernel (extend R v))
    new.length = (yes v old).length + (n+1)*((no v old).length + extra.length) := by
  intro old extra new
  let p := sets L (Punctured R v)
  have size := size_eq (nd (larger L n) (Kernel (extend R v)))
      (allUnique n v (nd L (Punctured R v))) (by
    intro J
    simp only [mem,List.mem_flatMap,liftSpec,ExtensionLaw.classify (Y := Fin (n+1)) 0]
    constructor
    · rintro ⟨u,ch⟩; exact ⟨_,u,rfl,ch⟩
    · rintro ⟨_,u,rfl,ch⟩; exact ⟨u,ch⟩)
  have a : (yes v p).length = (yes v old).length := by
    apply size_eq ((nd _ _).sublist List.filter_sublist) ((nd _ _).sublist List.filter_sublist)
    intro K
    simp only [List.mem_filter,mem,decide_eq_true_eq,divide]
    exact ⟨fun ⟨d,h⟩ => ⟨d.resolve_right (fun e => e.2.1 h),h⟩,fun ⟨d,h⟩ => ⟨.inl d,h⟩⟩
  have all : p.length = old.length + extra.length := by
    rw [← List.length_append]
    apply size_eq (nd _ _) (List.nodup_append.mpr ⟨nd _ _,nd _ _,?_⟩)
    · simp [mem,divide]
    · rintro K hk _ he rfl
      have k := (mem _ _ _).mp hk
      have e := (mem _ _ _).mp he
      exact e.2.2 (k.2 v e.2.1)
  have c : (no v p).length = (no v old).length + extra.length := by
    have := partition v p
    have := partition v old
    omega
  exact size.trans ((totals v p n).trans (by rw [a,c]))
end
end Amp.Attach
#print axioms Amp.Attach.zeroIff
#print axioms Amp.Attach.count
