import Detour
namespace Stretch.Six
open J E V
variable {d : Plan} {h : Nat} {hl : 4 ≤ h}

def costJ (h : Nat) (proper : Bool) (prev : Option Nat) : J → Nat
  | a => if proper = true ∧ prev = some 1 then 2*h-2 else h-2
  | b => h-1
  | c => 0
def cost (h : Nat) {hl : 4 ≤ h} (proper : Bool) (prev : Option Nat) : V (family h hl) → Nat
  | j s => costJ h proper prev s
  | m e i _ => i+1+costJ h proper (some (last e)) (dst e)
def mode (b' : Bool) := if b' then PC else AnyTurn

theorem lowerStep {x y : V (family h hl)} {col prev} (flag : Bool)
    (edge : Arc6 _ x y col) (ok : OK (mode flag) prev col) :
    cost h flag prev x ≤ 1 + cost h flag (some col) y := by
  cases edge with
  | cb | ba => simp [cost,costJ] <;> omega
  | next => simp only [cost]; omega
  | finish => simp only [cost] <;> omega
  | beginC e =>
    cases e <;> cases flag <;> cases prev <;>
      simp [cost,costJ,last,first,src,dst,mode,OK,PC,AnyTurn,family,offset] at ok ⊢ <;>
      (try split) <;> omega

theorem potential {x y : V (family h hl)} {prev out xs} (flag : Bool)
    (run : Run (Arc6 _) (mode flag) prev x xs y out) :
    cost h flag prev x ≤ xs.length + cost h flag out y := by
  induction run with
  | nil => simp
  | step edge ok _ ih =>
    have k := lowerStep flag edge ok
    rw [List.length_cons]; omega

-- At a prescribed final junction a simple path cannot leave and return.
theorem remaining {e i} {hi : i ≤ d.k e} {prev out xs}
    (run : Run (Arc6 d) PC prev (m e i hi) xs (j (dst e)) out)
    (nd : (xs ++ [j (dst e)]).Nodup) : xs.length = i+1 := by
  induction i generalizing prev xs with
  | zero =>
    cases run with
    | step edge _ rest =>
      cases edge
      cases rest with
      | nil => rfl
      | step => simp at nd
  | succ i ih =>
    cases run with
    | step edge _ rest =>
      cases edge
      rw [List.length_cons,ih rest (List.nodup_cons.mp nd).2]

theorem lengthFull (d : Plan) (e : E) (pc)
    (ok : OK PC pc (first e)) : ∃ xs, Run (Arc6 d) PC pc (j (src e)) xs
      (j (dst e)) (some (last e)) ∧ xs.length = d.k e + 2 := by
  obtain ⟨_,o,run,nd,len,_,_⟩ := through e (Nat.le_refl (d.k e+1)) (n := 0) (by omega)
    (some (first e)) (by intro n eq; cases eq; exact d.top e)
  obtain ⟨_,eq⟩ := len (by omega)
  rw [eq,d.bottom] at run
  exact ⟨_,.step (.beginC e) ok run,by rw [List.length_cons,remaining run nd]⟩

def tip (d : Plan) : V d := m p 0 (Nat.zero_le _)
def Shortest (d : Plan) (rule : Rule) (n : Nat) :=
  (∃ xs o, Run (Arc6 d) rule none (tip d) xs (j c) o ∧ xs.length = n) ∧
  ∀ xs o, Run (Arc6 d) rule none (tip d) xs (j c) o → n ≤ xs.length

theorem forgetTurns {x y : V d} {xs prev out}
    (r' : Run (Arc6 d) PC prev x xs y out) : Run (Arc6 d) AnyTurn prev x xs y out := by
  induction r' with
  | nil => exact .nil
  | @step _ _ _ pc _ _ _ e _ _ ih => exact .step e (by cases pc <;> trivial) ih

theorem distances (h : Nat) (hl : 4 ≤ h) :
    Shortest (family h hl) AnyTurn (h-1) ∧ Shortest (family h hl) PC (2*h-1) := by
  let d := family h hl
  obtain ⟨ws,rw',nw⟩ := lengthFull d w (some 2) (show (2:Nat) ≠ 1 by decide)
  obtain ⟨ts,rt,nt⟩ := lengthFull d t (some 1) (show (1:Nat) ≠ 0 by decide)
  have ew : ws.length = h-4+2 := nw
  have et : ts.length = h-3+2 := nt
  obtain ⟨ws',rw'',nw'⟩ := lengthFull d w none trivial
  have ew' : ws'.length = h-4+2 := nw'
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have tail := forgetTurns rw''
    cases tail with
    | step e _ rest =>
      refine ⟨_,_,.step (.finish p) trivial (.step e trivial rest),?_⟩
      simp only [List.length_cons] at ew' ⊢
      omega
  · intro xs o run
    have lo := potential false run
    simp [cost,costJ,tip,dst] at lo
    omega
  · have back : Run (Arc6 d) PC (some (last t)) (j b) (j b :: ws) (j c) (some (last w)) :=
      .step .ba (show (0:Nat) ≠ 2 by decide) rw'
    refine ⟨_,_,.step (.finish p) trivial (joinRun rt back),?_⟩
    simp only [List.length_cons,List.length_append]
    omega
  · intro xs o run
    have lo := potential true run
    simp [cost,costJ,tip,dst,last] at lo
    omega
end Stretch.Six
