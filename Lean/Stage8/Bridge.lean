import Alternating
import Blocks

/- Theorem 7 as an actual application to the counterexamples. -/
namespace QuotientFamily
open Family Repair Stretch.Blocks
def cycle (i j : B) : Prop := j = i + 1

theorem reduction (m : Mask) : Law cycle (P m allV) Prod.fst := by
  apply complete_cross (fun i => ⟨(i,0),rfl⟩)
  · exact (show ∀ i : B, i ≠ i+1 by decide)
  · intro x y ne
    rw [closure]
    exact ⟨fun h => h.2.resolve_left (Ne.symm ne),
      fun h => ⟨fun e => ne (congrArg Prod.fst e),.inr h⟩⟩

theorem triangle : ¬∃ J, All cycle J := by
  rintro ⟨J,k⟩
  have alt (i : B) : J i ↔ ¬ J (i+1) := by
    refine ⟨fun h n => k.indep _ _ h n rfl, fun h => ?_⟩
    apply Classical.byContradiction
    intro no
    obtain ⟨j,m,e⟩ := k.abs i trivial no
    exact h ((show j=i+1 from e) ▸ m)
  have a : J 0 ↔ ¬J 1 := alt 0
  have b : J 1 ↔ ¬J 2 := alt 1
  have c : J 2 ↔ ¬J 0 := alt 2
  grind

theorem fullFailure (m : Mask) : ¬∃ J, Kernel allV (P m allV) J := by
  rintro ⟨J,k⟩
  have x : All (P m allV) J :=
    ⟨k.inside,fun a b h g p => k.independent a b p.ends.2.2 h g p,k.absorbs⟩
  exact triangle ⟨_,((reduction m (fun _ => True) J).mp x).1⟩

-- If one computes reachability only once and then removes an endpoint,
-- the odd quotient survives. This is the opposite of induced deletion.
theorem frozen (m : Mask) (U : Part V) (meet : ∀ i, ∃ t, U (i,t)) :
    ¬∃ K, Kernel U (P m allV) K := by
  rintro ⟨K,k⟩
  let J : Part B := fun i => ∃ t, K (i,t)
  apply triangle
  refine ⟨J,fun _ _ => trivial,?_,?_⟩
  · rintro i j ⟨s,a⟩ ⟨t,b⟩ e
    have h : i ≠ j := by
      rw [show j=i+1 from e]
      exact (show ∀ z : B, z ≠ z+1 by decide) i
    exact k.independent _ _ (fun eq => h (congrArg Prod.fst eq)) a b
      ((closure m _ _).mpr ⟨fun eq => h (congrArg Prod.fst eq),.inr e⟩)
  · intro i _ no
    obtain ⟨s,h⟩ := meet i
    obtain ⟨⟨j,t⟩,a,p⟩ := k.absorbs _ h (fun k' => no ⟨s,k'⟩)
    refine ⟨j,⟨t,a⟩,?_⟩
    rcases ((closure m _ _).mp p).2 with e|e
    · exact False.elim (no ⟨t,(show j=i from e) ▸ a⟩)
    · exact e

theorem contrast (m : Mask) (U : Part V) (meet : ∀ i, ∃ t, U (i,t))
    (proper : ∃ v, ¬ U v) :
    (¬∃ K, Kernel U (P m allV) K) ∧ (∃ K, Kernel U (P m U) K) :=
  ⟨frozen m U meet, minimal m proper⟩

#print axioms reduction
#print axioms fullFailure
#print axioms contrast
end QuotientFamily
