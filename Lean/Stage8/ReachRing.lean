import Ring
namespace Amp
open Stretch Stretch.Six Stretch.Pairs Sum
variable {X : Type} {G : Graph X} {x y z v : X} {b n : Nat}
theorem project (port : Port G v b) {l p t q}
    (run : Run (Grow G v b n) PC p (inl x) l t q) (safe : x = v → p = some 2) :
    ∃ ys y, t = inl y ∧ l = ys.map inl ∧ Run G PC p x ys y q := by
  induction l generalizing x p with
  | nil => cases run; exact ⟨[],_,rfl,rfl,.nil⟩
  | cons a l ih =>
    cases run with
    | step e ok tail =>
      cases e with
      | old f =>
        obtain ⟨ys,y,rfl,rfl,r⟩ := ih tail (by rintro rfl; rw [port.into _ _ f])
        exact ⟨_::ys,y,rfl,rfl,.step f ok r⟩
      | start => rw [safe rfl] at ok; exact False.elim (ok rfl)

theorem blocked (port : Port G v b) {l p q i}
    (run : Run (Grow G v b n) PC p (inr i) l (inl x) q) : x = v := by
  cases l with
  | nil => cases run
  | cons a l =>
    cases run with
    | step e _ tail =>
      cases e with
      | next => exact blocked port tail
      | back =>
        cases tail with
        | nil => rfl
        | step e ok tail =>
          cases e with
          | old f => exact False.elim (ok (port.out _ _ f).symm)
          | start => exact blocked port tail
termination_by l.length
decreasing_by all_goals simp_wf; subst_vars; simp <;> omega

theorem relation (hn : 1 ≤ n) (port : Port G v b) :
    Reach (Grow G v b n) PC = Chain.extend (Y := Fin (n+1)) (Reach G PC) v := by
  funext s t
  apply propext
  constructor
  · intro path
    obtain ⟨l,q,r,pos,nd⟩ := path
    cases r with
    | nil => contradiction
    | step e ok tail =>
      cases e with
      | old f =>
        obtain ⟨ys,y,rfl,rfl,r⟩ := project port tail (by rintro rfl; rw [port.into _ _ f])
        refine ⟨_::ys,q,.step f ok r,by simp,?_⟩
        apply List.Pairwise.imp (R := fun a d => (inl a : Pt X n) ≠ inl d)
          (fun h eq => h (congrArg inl eq))
        apply List.pairwise_map.mp
        simp only [List.map_append,List.map_cons,List.map_nil]; exact nd
      | start =>
        cases t with
        | inl y =>
          have := blocked port tail
          subst y
          simp at nd
        | inr => exact (show v = v from rfl)
      | next i hi =>
        cases t with
        | inl => exact blocked port tail
        | inr j =>
          change (⟨i,_⟩ : Fin (n+1)) ≠ j
          rintro rfl
          simp at nd
      | back =>
        cases t with
        | inl y => exact blocked port (Run.step Grow.back ok tail)
        | inr j =>
          change (⟨n,_⟩ : Fin (n+1)) ≠ j
          rintro rfl
          simp at nd
  · cases s with
    | inl x =>
      cases t with
      | inl y => exact liftReach inl (fun _ _ => inl.inj) Grow.old
      | inr i =>
        intro eq; change x = v at eq; subst x
        exact ringPC hn port.small (around v b n i).1 (by simp)
    | inr i =>
      cases t with
      | inl y =>
        intro eq; change y = v at eq; subst y
        exact ringPC hn port.small (around v b n i).2 (by simp)
      | inr j =>
        intro ne
        exact ringPC hn port.small ((around v b n i).2.trans (around v b n j).1)
          (fun e => ne (inr.inj e))

theorem connect (st : Fibre.Strong G) : Fibre.Strong (Grow G v b n) := by
  have outer (x y) (l : Link (Ring v b n) x y) :
      Link (Grow G v b n) x y := by
    obtain ⟨xs,q,r,nd⟩ := l
    refine ⟨xs,q,?_,nd⟩
    clear nd
    generalize eq : (none : Option Nat) = p at r ⊢
    clear eq
    induction r with
    | nil => exact .nil
    | step e ok _ ih =>
      refine .step ?_ ok ih
      cases e with
      | old h => exact False.elim h
      | start => exact .start
      | next i lt => exact .next i lt
      | back => exact .back
  have base (x y : X) : Link (Grow G v b n) (inl x) (inl y) := by
    by_cases eq : x = y
    · subst y; exact .same _
    obtain ⟨l,q,r,_,nd⟩ := liftReach (H := Grow G v b n) inl
      (fun _ _ => inl.inj) Grow.old (st x y eq)
    exact ⟨_,_,r,nd⟩
  intro s t ne
  apply Link.path _ ne
  cases s <;> cases t
  · exact base _ _
  · exact (base _ v).trans (outer _ _ (around v b n _).1)
  · exact (outer _ _ (around v b n _).2).trans (base v _)
  · exact outer _ _ ((around v b n _).2.trans (around v b n _).1)
end Amp
